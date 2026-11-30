#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace body {
using Int = std::int64_t;
using Wide = __int128_t;
struct Cell {
  Int phase{}, momentum{};
  auto operator<=>(const Cell&) const = default;
};
using Field = std::vector<Cell>;
using Neighbors = std::array<std::size_t, 12>;

inline Int narrow(Wide value) {
  if (value < std::numeric_limits<Int>::min() || value > std::numeric_limits<Int>::max())
    throw std::overflow_error("integer register overflow");
  return static_cast<Int>(value);
}
inline Int rounded(Wide value, Wide divisor) {
  return narrow(value >= 0 ? (value + divisor / 2) / divisor : -((-value + divisor / 2) / divisor));
}
struct Law {
  int side{5};
  Int couplingDivisor{128}, step{52428};
  bool periodic{true};
  static constexpr Int Q = 1048576, piQ = 3294199;
  Int restore(Int phase) const {
    if (!periodic) return phase;
    Int a = phase % (2 * piQ);
    if (a > piQ) a -= 2 * piQ;
    if (a < -piQ) a += 2 * piQ;
    Int term = a, sum = a;
    for (Int degree = 1; degree < 17; degree += 2) {
      term = rounded(-Wide(term) * a * a, Wide(Q) * Q * (degree + 1) * (degree + 2));
      sum = narrow(Wide(sum) + term);
    }
    return sum;
  }
  std::size_t sites() const { return std::size_t(side) * side * side; }
  std::size_t center() const { return std::size_t((side - 1) / 2) * (1 + side + side * side); }
  std::vector<Neighbors> adjacency() const {
    if (side < 3 || side % 2 != 1 || side > 31 || couplingDivisor <= 0 || step < -Q || step > Q)
      throw std::invalid_argument("require odd side in [3,31], positive coupling divisor and |step| <= Q");
    static constexpr int delta[12][3] = {
      {1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1},
      {1,-1,0},{-1,1,0},{1,0,-1},{-1,0,1},{0,1,-1},{0,-1,1}
    };
    std::vector<Neighbors> graph(sites());
    for (std::size_t i = 0; i < sites(); ++i)
      for (int k = 0; k < 12; ++k) {
        int x = (int(i % side) + side + delta[k][0]) % side;
        int y = (int((i / side) % side) + side + delta[k][1]) % side;
        int z = (int(i / (side * side)) + side + delta[k][2]) % side;
        graph[i][k] = x + side * y + side * side * z;
      }
    return graph;
  }
  void kick(Field& result, const Field& input, const std::vector<Neighbors>& graph) const {
    result = input;
    for (std::size_t i = 0; i < input.size(); ++i) {
      Wide sum = 0;
      for (auto neighbor : graph[i]) sum += input[neighbor].phase;
      Int force = narrow(-Wide(restore(input[i].phase)) + rounded(sum - Wide(12) * input[i].phase, couplingDivisor));
      result[i].momentum = narrow(Wide(input[i].momentum) + rounded(Wide(step) * force, 2 * Q));
    }
  }
  Field next(const Field& input, const std::vector<Neighbors>& graph) const {
    Field half, output;
    kick(half, input, graph);
    for (auto& cell : half) cell.phase = narrow(Wide(cell.phase) + rounded(Wide(step) * cell.momentum, Q));
    kick(output, half, graph);
    return output;
  }
};

struct Form {
  std::vector<std::size_t> owner;
  std::vector<std::size_t> representatives;
  std::vector<Neighbors> adjacency;
  static Form build(const Law& law, const Field& full) {
    if (full.size() != law.sites()) throw std::invalid_argument("field size disagrees with law");
    auto graph = law.adjacency();
    std::vector<std::size_t> colors(full.size(), 0), next(full.size());
    using Key = std::tuple<Cell, std::size_t, Neighbors>;
    for (;;) {
      std::map<Key, std::size_t> dictionary;
      for (std::size_t i = 0; i < full.size(); ++i) {
        Neighbors neighbors;
        std::transform(graph[i].begin(), graph[i].end(), neighbors.begin(), [&](auto j) { return colors[j]; });
        std::sort(neighbors.begin(), neighbors.end());
        auto [entry, inserted] = dictionary.try_emplace(Key(full[i], colors[i], neighbors), dictionary.size());
        next[i] = entry->second;
      }
      if (next == colors) break;
      colors.swap(next);
    }
    Form form;
    form.owner = colors;
    auto count = *std::max_element(colors.begin(), colors.end()) + 1;
    form.representatives.assign(count, full.size());
    form.adjacency.resize(count);
    for (std::size_t i = 0; i < full.size(); ++i) {
      auto group = colors[i];
      if (form.representatives[group] != full.size()) continue;
      form.representatives[group] = i;
      std::transform(graph[i].begin(), graph[i].end(), form.adjacency[group].begin(), [&](auto j) { return colors[j]; });
      std::sort(form.adjacency[group].begin(), form.adjacency[group].end());
    }
    return form;
  }
  Field compress(const Field& full) const {
    Field values;
    for (auto i : representatives) values.push_back(full.at(i));
    return values;
  }
  Field expand(const Field& values) const {
    Field full;
    for (auto i : owner) full.push_back(values.at(i));
    return full;
  }
};
}

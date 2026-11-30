#pragma once
#include "body.hpp"
#include <fstream>
#include <memory>

namespace body {
struct WorkBudget { std::uint64_t remaining{100000}; };
class Continuation {
 public:
  Law law;
  Form form;
  std::uint64_t origin{}, cursor{}, period{}, calculatedSteps{}, groupUpdates{};
  std::vector<Field> frames;
  std::shared_ptr<Continuation> parent;

  Continuation(Law rule, const Field& initial, std::uint64_t tick = 0)
      : law(rule), form(Form::build(rule, initial)), origin(tick), cursor(tick), frames{form.compress(initial)} {}

  Field at(std::uint64_t tick, WorkBudget& budget) {
    cursor = tick;
    if (tick < origin) {
      if (!parent) throw std::out_of_range("requested time precedes this continuation");
      return parent->at(tick,budget);
    }
    std::uint64_t offset = tick - origin;
    while (!period && frames.size() <= offset) {
      if (!budget.remaining) throw std::runtime_error("new-step budget exhausted; no complete return found; increase --max-new-steps");
      --budget.remaining;
      auto values = law.next(frames.back(), form.adjacency);
      ++calculatedSteps;
      groupUpdates += values.size();
      if (values == frames.front()) period = frames.size();
      frames.push_back(std::move(values));
    }
    return form.expand(frames.at(period ? offset % period : offset));
  }
  const Continuation& ownerAt(std::uint64_t tick) const {
    if (tick >= origin) return *this;
    if (!parent) throw std::out_of_range("requested time precedes this continuation");
    return parent->ownerAt(tick);
  }
  std::uint64_t totalSteps() const { return calculatedSteps + (parent ? parent->totalSteps() : 0); }
  std::uint64_t totalUpdates() const { return groupUpdates + (parent ? parent->totalUpdates() : 0); }
  std::size_t retainedBytes() const {
    return frames.size() * form.representatives.size() * sizeof(Cell) +
           form.owner.size() * sizeof(std::size_t) + form.adjacency.size() * sizeof(Neighbors) +
           (parent ? parent->retainedBytes() : 0);
  }
  static std::shared_ptr<Continuation> hit(std::shared_ptr<Continuation> old,
                                          std::uint64_t tick, std::size_t site, Int impulse, WorkBudget& budget) {
    if (tick < old->origin)
      throw std::invalid_argument("impact precedes the current branch; load its earlier continuation");
    auto full = old->at(tick,budget);
    full.at(site).momentum = narrow(Wide(full.at(site).momentum) + impulse);
    auto child = std::make_shared<Continuation>(old->law, full, tick);
    child->parent = std::move(old);
    return child;
  }
  void save(std::ostream& out) const {
    out << "body-continuation-1\n" << law.side << ' ' << law.couplingDivisor << ' ' << law.step << ' ' << law.periodic
        << ' ' << origin << ' ' << cursor << ' ' << period << ' ' << calculatedSteps << ' ' << groupUpdates
        << ' ' << frames.size() << ' ' << form.representatives.size() << '\n';
    for (auto cell : form.expand(frames.front())) out << cell.phase << ' ' << cell.momentum << ' ';
    out << '\n';
    for (const auto& values : frames) {
      for (auto cell : values) out << cell.phase << ' ' << cell.momentum << ' ';
      out << '\n';
    }
    out << bool(parent) << '\n';
    if (parent) parent->save(out);
    if (!out) throw std::runtime_error("could not save continuation");
  }
  static std::shared_ptr<Continuation> load(std::istream& in) {
    std::string magic; Law law; std::uint64_t origin, cursor, period, steps, updates;
    std::size_t count, groups; bool hasParent;
    if (!(in >> magic) || magic != "body-continuation-1") throw std::runtime_error("unknown continuation format");
    if (!(in >> law.side >> law.couplingDivisor >> law.step >> law.periodic >> origin >> cursor >> period >> steps >> updates >> count >> groups))
      throw std::runtime_error("truncated continuation header");
    law.adjacency();
    if (!count || !groups || groups > law.sites() || period >= count)
      throw std::runtime_error("invalid continuation dimensions");
    Field full(law.sites());
    for (auto& cell : full) if (!(in >> cell.phase >> cell.momentum)) throw std::runtime_error("truncated initial field");
    auto result = std::make_shared<Continuation>(law, full, origin);
    if (result->form.representatives.size() != groups) throw std::runtime_error("partition changed");
    auto first = result->frames.front();
    result->frames.clear();
    for (std::size_t n = 0; n < count; ++n) {
      Field values(groups);
      for (auto& cell : values) if (!(in >> cell.phase >> cell.momentum)) throw std::runtime_error("truncated frame");
      result->frames.push_back(std::move(values));
    }
    if (first != result->frames.front() || (period && result->frames[period] != first))
      throw std::runtime_error("return certificate disagrees with frames");
    if (!period && cursor >= origin && cursor - origin >= count) throw std::runtime_error("cursor outside retained frames");
    result->cursor = cursor; result->period = period; result->calculatedSteps = steps; result->groupUpdates = updates;
    if (!(in >> hasParent)) throw std::runtime_error("truncated branch history");
    if (hasParent) result->parent = load(in);
    if (cursor < origin && !result->parent) throw std::runtime_error("missing past branch");
    return result;
  }
};
}

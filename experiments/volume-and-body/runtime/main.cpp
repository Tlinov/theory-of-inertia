#include "continuation.hpp"
#include <chrono>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <string>

using namespace body;
using Clock = std::chrono::steady_clock;
struct Impact { std::uint64_t tick; std::size_t site; Int impulse; };

int main(int argc, char** argv) try {
  Law law; Int momentum = 1887437; bool uniform = false, dump = false, denseCheck = false, initialOptions = false;
  std::vector<std::uint64_t> targets; std::vector<Impact> impacts;
  std::string savePath, loadPath;
  WorkBudget budget;
  for (int a = 1; a < argc; ++a) {
    std::string arg = argv[a];
    auto value = [&]() { if (++a == argc) throw std::invalid_argument("missing value for " + arg); return std::string(argv[a]); };
    if (arg == "--size") { law.side = std::stoi(value()); initialOptions = true; }
    else if (arg == "--step") { law.step = std::stoll(value()); initialOptions = true; }
    else if (arg == "--momentum") { momentum = std::stoll(value()); initialOptions = true; }
    else if (arg == "--linear") { law.periodic = false; initialOptions = true; }
    else if (arg == "--uniform") { uniform = true; initialOptions = true; }
    else if (arg == "--target") targets.push_back(std::stoull(value()));
    else if (arg == "--dump") dump = true;
    else if (arg == "--dense-check") denseCheck = true;
    else if (arg == "--save") savePath = value();
    else if (arg == "--load") loadPath = value();
    else if (arg == "--max-new-steps") budget.remaining = std::stoull(value());
    else if (arg == "--tap") {
      auto text = value(); std::replace(text.begin(), text.end(), ':', ' ');
      std::istringstream input(text); Impact hit;
      if (!(input >> hit.tick >> hit.site >> hit.impulse)) throw std::invalid_argument("tap format: tick:site:impulse");
      impacts.push_back(hit);
    } else throw std::invalid_argument("unknown argument " + arg);
  }
  if (targets.empty()) targets = {4000, 173, 4000};
  if (denseCheck && !loadPath.empty()) throw std::invalid_argument("dense check starts from an initial state; omit --load");
  if (initialOptions && !loadPath.empty()) throw std::invalid_argument("a saved continuation owns its law and initial state");
  std::stable_sort(impacts.begin(), impacts.end(), [](auto a, auto b) { return a.tick < b.tick; });
  auto begin = Clock::now();
  std::shared_ptr<Continuation> memory;
  Field initial;
  if (!loadPath.empty()) {
    std::ifstream input(loadPath); memory = Continuation::load(input); law = memory->law;
  } else {
    law.adjacency();
    initial.resize(law.sites());
    if (uniform) for (auto& cell : initial) cell.momentum = momentum;
    else initial.at(law.center()).momentum = momentum;
    memory = std::make_shared<Continuation>(law, initial);
  }
  double setupMs = std::chrono::duration<double, std::milli>(Clock::now() - begin).count();
  std::size_t event = 0;
  std::ostringstream json;
  json << "{\"setup_ms\":" << setupMs << ",\"queries\":[";
  bool first = true;
  for (auto target : targets) {
    auto beforeSteps = memory->totalSteps(), beforeUpdates = memory->totalUpdates();
    auto started = Clock::now();
    while (event < impacts.size() && impacts[event].tick <= target) {
      const auto& hit = impacts[event++];
      memory = Continuation::hit(memory, hit.tick, hit.site, hit.impulse,budget);
    }
    auto full = memory->at(target,budget);
    const auto& owner = memory->ownerAt(target);
    double elapsed = std::chrono::duration<double, std::milli>(Clock::now() - started).count();
    bool equal = true; double denseMs = 0;
    if (denseCheck) {
      if (target > 100000) throw std::invalid_argument("dense comparison is limited to 100000 passages");
      auto dense = initial; auto graph = law.adjacency(); std::size_t next = 0;
      started = Clock::now();
      for (std::uint64_t tick = 0;; ++tick) {
        while (next < impacts.size() && impacts[next].tick == tick) {
          const auto& hit = impacts[next++];
          dense.at(hit.site).momentum = narrow(Wide(dense.at(hit.site).momentum) + hit.impulse);
        }
        if (tick == target) break;
        dense = law.next(dense, graph);
      }
      denseMs = std::chrono::duration<double, std::milli>(Clock::now() - started).count();
      equal = full == dense;
      if (!equal) throw std::runtime_error("dense and compact states differ");
    }
    if (!first) json << ',';
    first = false;
    json << "{\"tick\":" << target << ",\"sites\":" << full.size()
      << ",\"groups\":" << owner.form.representatives.size() << ",\"period\":" << owner.period
      << ",\"new_steps\":" << memory->totalSteps() - beforeSteps
      << ",\"new_group_updates\":" << memory->totalUpdates() - beforeUpdates
      << ",\"ms\":" << elapsed << ",\"retained_payload_bytes\":" << memory->retainedBytes();
    if (denseCheck) json << ",\"dense_equal\":true,\"dense_ms\":" << denseMs;
    if (dump) {
      json << ",\"full\":[";
      for (std::size_t i = 0; i < full.size(); ++i) {
        if (i) json << ',';
        json << '[' << full[i].phase << ',' << full[i].momentum << ']';
      }
      json << ']';
    }
    json << '}';
  }
  json << "]}";
  if (!savePath.empty()) {
    auto temporary = savePath + ".tmp";
    { std::ofstream output(temporary); memory->save(output); }
    std::filesystem::rename(temporary, savePath);
  }
  std::cout << json.str() << std::endl;
  return 0;
} catch (const std::exception& error) {
  std::cerr << error.what() << '\n';
  return 1;
}

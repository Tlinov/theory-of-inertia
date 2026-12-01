#!/usr/bin/env python3
"""Build the actual Lean executor, audit proof assumptions and replay native cases.

Python orchestrates tools and checks their outputs; the mathematical state law,
certificate checkers, fast executor and general proofs are all in Lean.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "checks/evidence"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_manifest() -> dict[str, str]:
    sources = list((FORMAL / "Distinguishability").glob("*.lean")) + [
        FORMAL / "Distinguishability.lean", FORMAL / "Main.lean", FORMAL / "PhaseBridgeMain.lean",
        FORMAL / "MutualReturnMain.lean", FORMAL / "ReturnGeometryMain.lean", FORMAL / "Audit.lean",
        FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "lake-manifest.json",
        ROOT / "verify.py", ROOT / "verify_phase_dimension.py",
        ROOT / "physics/derive_fundamental_ratios.py", ROOT / "physics/echo_impedance.py",
        ROOT / "physics/helical_shells.py", ROOT / "physics/coulomb_shells.py",
        ROOT / "physics/echo_contacts.py", ROOT / "physics/nucleon_holds.py", ROOT / "physics/reciprocal_clocks.py",
        ROOT / "checks/models/relational-exchange.maude",
    ]
    sources += list((ROOT / "tests").glob("*.py"))
    sources += [ROOT / name for name in (
        "physics/__init__.py", "physics/period_fabric.py", "physics/return_geometry.py",
        "physics/collective_period.py", "physics/collective_experiment.py", "physics/seam_returns.py",
        "physics/energy_period.py", "physics/energy_observer.py", "physics/energy_network.py",
        "physics/work_experiment.py", "physics/run_contact_gravity.py", "physics/run_scale_closure.py",
        "checks/verify_compiled_returns.py",
        "physics/continuation_core.py", "physics/return_forms.py", "physics/continuation_clocks.py",
        "physics/active_returns.py", "physics/active_return_forms.py", "physics/active_return_clocks.py",
        "physics/active_return_experiments.py", "checks/models/oriented-return.maude",
        "physics/return_formation.py", "physics/return_formation_experiment.py", "checks/models/return-formation.maude",
        "physics/incidence_returns.py", "physics/compiled_incidence.py", "physics/private_incidence.py", "physics/causal_ports.py", "physics/cyclic_ports.py", "physics/incidence_body.py", "physics/incidence_experiment.py", "physics/run_incidence.py",
        "physics/return_work.py", "physics/clock_comparison.py", "physics/motion_returns.py",
        "checks/models/incidence-cut.maude", "checks/models/compiled-incidence.maude", "checks/models/motion-returns.maude",
        "checks/models/return-source.maude",
        "physics/contact_motion.py", "physics/return_weave.py", "physics/period_body.py", "physics/return_particles.py",
        "physics/native_ports.py", "physics/native_ports.c",
        "physics/spatial_energy.py", "physics/radial_experiment.py", "checks/models/radial-returns.maude",
        "checks/models/scale-closure.maude", "checks/models/continuation-ownership.maude")]
    return {str(p.relative_to(ROOT)): sha256(p) for p in sorted(sources)}


def require_same_manifest(before: dict[str, str], after: dict[str, str]) -> None:
    changed = sorted(p for p in set(before) | set(after) if before.get(p) != after.get(p))
    if changed:
        raise RuntimeError(f"Sources changed during verification: {changed}")


def invoke(argv: list[str], *, cwd: Path = FORMAL, expected: int = 0, stdin: str | None = None):
    result = subprocess.run(argv, cwd=cwd, input=stdin, capture_output=True, text=True, timeout=180)
    if result.returncode != expected:
        raise RuntimeError(f"{argv!r}: exit {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


def theorem_names() -> list[str]:
    names = []
    for source in sorted((FORMAL / "Distinguishability").glob("*.lean")):
        text = source.read_text()
        # This also prevents admitting an unproved result that is not reached
        # from one of the public theorems in the audit below.
        forbidden = re.search(r"sorry|admit|axiom|native_decide|unsafe|Float", text)
        if forbidden:
            raise RuntimeError(f"Forbidden proof shortcut in {source.name}: {forbidden.group()}")
        namespace = "Distinguishability.Examples" if source.stem == "Examples" else "Distinguishability"
        names += [f"{namespace}.{name}" for name in re.findall(
            r"^\s*(?:@\[[^\n]*\]\s*)?theorem\s+([A-Za-z0-9_]+)", text, re.M)]
    return names


def check_proofs(report):
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("Lean/lake is required; formal/lean-toolchain pins the version")
    print("Building the proved executor...", flush=True)
    build = invoke([lake, "--wfail", "build"])
    (EVIDENCE / "lean-build.txt").write_text(build.stdout + build.stderr)
    names = theorem_names()
    audit_path = FORMAL / "Audit.lean"
    expected_audit = "import Distinguishability\n\n" + "\n".join(
        f"#print axioms {name}" for name in names) + "\n"
    if audit_path.read_text() != expected_audit:
        raise RuntimeError("Audit.lean does not cover exactly the current theorem declarations")
    print("Checking the complete theorem dependency audit...", flush=True)
    audit = invoke([lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"])
    (EVIDENCE / "lean-axioms.txt").write_text(audit.stdout + audit.stderr)
    entries = re.findall(
        r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        audit.stdout, re.S)
    actual = {name: [a.strip() for a in axioms.split(",") if a.strip()]
              for name, _, axioms in entries}
    if set(actual) != set(names):
        raise RuntimeError("Incomplete axiom audit output")
    unexpected = {a for axioms in actual.values() for a in axioms} - ALLOWED_AXIOMS
    if unexpected:
        raise RuntimeError(f"Unapproved proof dependencies: {sorted(unexpected)}")
    report["proofs"] = {
        "toolchain": invoke([lake, "env", "lean", "--version"]).stdout.strip(),
        "theorems": actual,
        "custom_axioms": [],
        "native_proof_shortcuts": False,
        "scope": "The theorem statements in formal/Distinguishability; includes helper lemmas and counterexamples",
    }
    print(f"PASS: {len(actual)} theorem declarations; no domain axioms or admitted proofs", flush=True)


def check_native(report):
    executable = FORMAL / ".lake/build/bin/distinguishability_core"
    binary_before = sha256(executable)
    print("Running contact, retention, quotient, hierarchy and billion-round examples...", flush=True)
    demo = json.loads(invoke([str(executable), "demo"]).stdout)
    if demo["status"] != "passed" or len(demo["cases"]) != 5:
        raise RuntimeError("Native demonstration incomplete")
    large = next(c for c in demo["cases"] if c["kind"] == "compiled-relay")
    if large["output"] != [20, 30, 40, 50, 60, 70, 10] or large["table_compositions"] != 43:
        raise RuntimeError("Billion-round native result differs from the known seven-member return")
    zero = json.loads(invoke([str(executable), "advance", "0", "11", "29"]).stdout)
    singleton = json.loads(invoke([str(executable), "advance", "1000000000", "37"]).stdout)
    if zero["output"] != [11, 29] or singleton["output"] != [37]:
        raise RuntimeError("Boundary input failed")
    invoke([str(executable), "advance", "4"], expected=1)
    if sha256(executable) != binary_before:
        raise RuntimeError("Native executable changed during verification")
    report["native_binary_sha256"] = binary_before
    report["native"] = demo
    report["cli_boundaries"] = ["zero rounds", "singleton", "empty input rejected"]
    (EVIDENCE / "native-demo.json").write_text(json.dumps(demo, indent=2) + "\n")
    print("PASS: native end-to-end examples and negative controls", flush=True)


def check_maude(report):
    calc = os.environ.get("CALC_BIN") or shutil.which("calc")
    if not calc:
        candidate = Path.home() / ".local/bin/calc"
        calc = str(candidate) if candidate.is_file() else None
    if not calc:
        raise RuntimeError("calc with Maude is required; set CALC_BIN if it is not on PATH")
    argv = [calc, "--workspace", str(ROOT / "checks"), "run", "--source",
            "models/relational-exchange.maude", "--transitions", "6", "--observe", "physical", "--brief"]
    for name, term in [
        ("zero-diagnostics", "world(a,b,c,left,0)"),
        ("changed-diagnostics", "world(a,b,c,left,1000000000)"),
        ("opposite-phase", "world(a,b,c,right,0)"),
    ]:
        argv += ["--case", f"{name}={term}"]
    print("Replaying independent Maude root transitions...", flush=True)
    result = invoke(argv, cwd=ROOT, expected=3)  # Six requested transitions: documented limit exit.
    data = json.loads(result.stdout)
    expected = {
        "zero-diagnostics": ("world(a, b, c, left, 6)", "picture(a, b, c, left)"),
        "changed-diagnostics": ("world(a, b, c, left, 1000000006)", "picture(a, b, c, left)"),
        "opposite-phase": ("world(a, b, c, right, 6)", "picture(a, b, c, right)"),
    }
    if {case["id"] for case in data["cases"]} != set(expected):
        raise RuntimeError("Missing Maude case")
    for case in data["cases"]:
        outcome = case["outcome"]
        observed = case["observation"]["outcome"]
        state, picture = expected[case["id"]]
        if not (case["exit_code"] == 3 and outcome["status"] == "limit"
                and outcome["provenance"]["transitions_committed"] == 6
                and outcome["preview"]["last_state"]["text"] == state
                and observed["status"] == "value"
                and observed["preview"]["term"]["text"] == picture):
            raise RuntimeError(f"Maude mismatch: {case['id']}")
    report["maude"] = data
    print("PASS: diagnostic changes leave the causal state unchanged", flush=True)


def check_fundamental_ratios(report):
    from fractions import Fraction
    from physics.derive_fundamental_ratios import REFERENCES

    measured = invoke(["lake", "env", "lean", "--stdin"], stdin="""
import Distinguishability.EchoImpedance
import Distinguishability.NucleonExchange
import Distinguishability.ReciprocalClock
import Distinguishability.CoulombShells
import Distinguishability.HelicalShells
import Lean.Data.Json
open Distinguishability
#eval IO.println (Lean.toJson (measuredRatios.map fun v => Lean.Json.arr #[
  Lean.toJson v.label, Lean.toJson v.numerator, Lean.toJson v.denominator,
  Lean.toJson v.uncertainty, Lean.toJson v.centralPrefix, Lean.toJson v.intervalPrefix])).compress
#eval IO.println (Lean.Json.arr #[Lean.toJson (toString (mixedPortZ 0 16)),
  Lean.toJson (toString ((threeSlotMoment 2 (-1) 1 (-2) : Rat) / threeSlotNorm 1 (-2) / 3)),
  Lean.toJson (toString ((threeSlotMoment (-1) 2 1 (-2) : Rat) / threeSlotNorm 1 (-2) / 3)),
  Lean.toJson (cyclicSpinCurrent (1,1,-2) (-2,1,1)),
  Lean.toJson (cyclicSpinCurrent (1,1,-2) (1,-2,1))]).compress
#eval IO.println (Id.run do
  let samples := [3,9].map fun half =>
    let shifted := movePairsRight 1 (List.replicate half [false,true]).flatten
    [sharedClockInterval (ownerLoads false shifted), sharedClockInterval (ownerLoads true shifted)]
  let debts := branchPortDebts 0 0 (branchCascadeWord 24)
  let intervals := [3*debts.length, 3*sharedClockInterval (debts.map fun d => if d=0 then 0 else 1),
    3*sharedClockInterval debts]
  let jet := reciprocalClockJet 1
  return (Lean.Json.arr #[Lean.toJson samples, Lean.toJson intervals,
    Lean.toJson ([jet.1,jet.2.1,jet.2.2].map toString), Lean.toJson (toString (3+4-2*jet.2.2))]).compress)
#eval IO.println (Lean.Json.arr #[
  Lean.toJson ([false,true].map fun b => toString (preparedShellEscape (false,true,false) (false,false,true) b)),
  Lean.toJson ([1,2,3,4].map fun n => 2 * orbitalCount n),
  Lean.toJson ([0,1,2].map fun j => toString (coulombCoefficient 3 0 j)),
  Lean.toJson ([0,1,2].map fun j => toString (polarCoefficient 0 2 j)),
  Lean.toJson ([3,9].map fun half =>
    let moved := movePairsRight half (List.replicate half [false,true]).flatten
    [sharedClockInterval (ownerLoads false moved), sharedClockInterval (ownerLoads true moved)])]).compress
""")
    readings, mechanical, clock_results, shell_results = map(json.loads, measured.stdout.splitlines())
    test = json.loads(invoke([sys.executable, "physics/derive_fundamental_ratios.py", "--json"], cwd=ROOT).stdout)
    if {r[0] for r in readings} != set(REFERENCES):
        raise RuntimeError("Lean and the comparator cover different measurements")
    for label, n, d, u, central, stable in readings:
        digits = test["reference_digits"][label]
        if ((n, d, u) != REFERENCES[label] or digits["central"][:len(central)] != central
                or digits["stable"] != stable):
            raise RuntimeError(f"Exact reference or continued fraction differs: {label}")
    shell, p, n, forward, reverse = mechanical
    baryon = test["nucleon_exchange"]
    if (Fraction(shell) != Fraction(test["shell_exchange"]["finite"])
            or Fraction(p) != Fraction(baryon["p"]["tree_moment"])
            or Fraction(n) != Fraction(baryon["n"]["tree_moment"])
            or any(baryon[k]["cyclic_spin_currents"] != [forward, reverse] for k in ("p","n"))):
        raise RuntimeError("The Lean and Python shell or three-contact readouts differ")
    samples, periods, jet, coefficient = clock_results
    clock = test["reciprocal_clocks"]
    feedback = baryon["live_port_feedback"]
    if (samples != [row["forward"] for row in clock["layer_readings"]]
            or periods != [feedback[mode]["p"]["period"] for mode in ("independent","one_berth","all_pairs")]
            or list(map(Fraction, jet)) != list(map(Fraction, clock["measured_clock_coefficients"]))
            or Fraction(coefficient) != Fraction(test["isotropic_orbits"]["balanced_ports_linear_hop"]["rest_radial"][2])):
        raise RuntimeError("Bilateral clock counts, orbital coefficient, or port-loaded periods differ")
    escape_shares, capacities, radial, polar, limits = shell_results
    atom = test["coulomb_shells"]
    if (list(map(Fraction, escape_shares)) != [Fraction(test["helical_shells"]["1"][rule]["escape"])
                                               for rule in ("reoffer", "both_faces")]
            or capacities != atom["capacities"]
            or list(map(Fraction, radial)) != list(map(Fraction, atom["radial_3s"]))
            or list(map(Fraction, polar)) != list(map(Fraction, atom["polar_3d_m0"]))
            or limits != [row["saturated"] for row in clock["layer_readings"]]):
        raise RuntimeError("The transported sheet, orbital coefficients or clock endpoints differ")
    report["fundamental_ratios"] = test
    print("PASS: exact shell routing, Coulomb modes, clock and nucleon readouts agree with Lean; CODATA intervals cross-checked", flush=True)


def main():
    EVIDENCE.mkdir(exist_ok=True)
    report = {"status": "running"}
    try:
        before = source_manifest()
        report["source_sha256_before"] = before
        invoke([sys.executable, "-m", "unittest", "discover", "-s", "tests"], cwd=ROOT)
        report["provenance_regressions"] = "passed"
        invoke([sys.executable, "verify_phase_dimension.py"], cwd=ROOT)
        report["phase_dimension_suites"] = "passed"
        check_proofs(report)
        check_fundamental_ratios(report)
        check_native(report)
        check_maude(report)
        after = source_manifest()
        report["source_sha256_after"] = after
        require_same_manifest(before, after)
        report["source_sha256"] = before
        report["status"] = "passed"
    except (RuntimeError, OSError, subprocess.TimeoutExpired, ValueError, KeyError) as error:
        report["status"] = "failed"
        report["error"] = str(error)
        print(str(error), file=sys.stderr)
    (EVIDENCE / "formal-results.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())

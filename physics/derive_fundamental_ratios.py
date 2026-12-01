#!/usr/bin/env python3
"""Replay the integer period experiments, then compare their readouts to CODATA 2022."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from physics.coulomb_shells import coulomb_experiment
from physics.helical_shells import helical_experiment
from physics.echo_impedance import radial_experiment
from physics.echo_contacts import contact_experiment
from physics.reciprocal_clocks import reciprocal_clock_experiment
from physics.nucleon_holds import nucleon_experiment

Q = Fraction

# NIST allascii.txt, 2022 adjustment: signed central numerator, denominator,
# one standard uncertainty in numerator shares. Verified against Lean on audit.
REFERENCES = {
    "alpha_inverse": (137035999177, 10**9, 21),
    "proton_electron": (1836152673426, 10**9, 32),
    "neutron_electron": (183868366200, 10**8, 74),
    "muon_electron": (2067682827, 10**7, 46),
    "tau_electron": (347723, 100, 23),
    "electron_g": (-200231930436092, 10**14, 36),
    "proton_g": (55856946893, 10**10, 16),
    "neutron_g": (-382608552, 10**8, 90),
    "muon_g": (-200233184123, 10**11, 82),
    "proton_neutron_moment": (-145989802, 10**8, 34),
}


def reference(name):
    n, d, u = REFERENCES[name]
    return Q(n,d), Q(n-u,d), Q(n+u,d)


def continued(value):
    a, b = abs(value).as_integer_ratio()
    digits = []
    while b:
        d, residue = divmod(a,b)
        digits.append(d)
        a, b = b, residue
    return digits


def common_digits(lo, hi):
    if hi < lo or lo*hi < 0:
        raise ValueError("the signed interval must have a single magnitude branch")
    lo, hi = sorted((abs(lo), abs(hi)))
    digits = []
    while (a := lo//1) == hi//1:
        digits.append(a)
        if lo == a:
            break
        lo, hi = 1/(hi-a), 1/(lo-a)
    return digits


def outward(lo, hi, places):
    unit = 10**places
    return Q((lo*unit)//1,unit), Q(-((-hi*unit)//1),unit)


def residual(predicted, measured):
    """Signed deviation divided by |reference|, enclosing every endpoint."""
    lo, hi = predicted
    center, lower, upper = measured
    errors = [(p-r)/abs(r) for p in (lo,hi) for r in (lower,upper)]
    return dict(predicted=predicted, standard_interval=(lower,upper),
                relative_to_center=((lo-center)/abs(center), (hi-center)/abs(center)),
                relative_to_interval=(min(errors),max(errors)),
                intersects=(lo <= upper and lower <= hi))


def atan_inverse(q, terms):
    terms_ = [Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(terms+1)]
    lower, upper = sorted((sum(terms_[:-1]), sum(terms_)))
    return lower, upper


def geometry_bounds():
    # Machin's identity follows by composing rational tangent additions until tan=1.
    a,b = atan_inverse(5,12)
    c,d = atan_inverse(239,4)
    return outward(16*a-4*d,16*b-4*c,16)


def qed_comparison(alpha_inv):
    """External one- and two-loop universal QED terms; alpha is a measured input."""
    pi_lo, pi_hi = geometry_bounds()
    _, a_lo, a_hi = alpha_inv
    xlo, xhi = 1/(a_hi*pi_hi), 1/(a_lo*pi_lo)
    one = outward(2+xlo,2+xhi,14)
    # Mass-independent A1(4). Bound log(2) by atanh(1/3), and zeta(3)
    # by its integral-test tail. The order and precision cannot select a model.
    t, n = Q(1,3), 16
    loglo = 2*sum(t**(2*k+1)/(2*k+1) for k in range(n))
    loghi = loglo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    n = 96
    partial = sum(Q(1,j**3) for j in range(1,n+1))
    zl, zh = partial+Q(1,2*(n+1)**2), partial+Q(1,2*n*n)
    cl = Q(197,144) + pi_lo**2/12 + 3*zl/4 - pi_hi**2*loghi/2
    ch = Q(197,144) + pi_hi**2/12 + 3*zh/4 - pi_lo**2*loglo/2
    assert cl <= ch < 0
    two = outward(2+xlo+2*cl*xhi**2, 2+xhi+2*ch*xlo**2, 14)
    return dict(pi_bounds=(pi_lo,pi_hi), one_loop=one, two_loop=two,
                one_loop_cf=common_digits(*one), two_loop_cf=common_digits(*two))


def run():
    # Complete the mechanical runs before opening any measured ratios.
    echo = radial_experiment()
    contacts = contact_experiment()
    helical = helical_experiment()
    atomic = coulomb_experiment()
    baryon = nucleon_experiment()
    orbits, clocks = reciprocal_clock_experiment()
    checks = {}
    def compare(key, value, root):
        checks[key] = residual((value,value), reference(root))

    checks["echo_as_alpha_inverse"] = residual(echo["infinite_bounds"],reference("alpha_inverse"))
    for depth, sample in helical.items():
        z = sample["reoffer"]["launches_per_escape"]
        compare(f"helical_depth_{depth}_as_alpha_inverse", z, "alpha_inverse")
        sample["reoffer"]["continued_fraction"] = continued(z)
    echo["infinite_cf"] = common_digits(*echo["infinite_bounds"])
    fine_bounds = tuple(Q(n,10**9) for n in echo["depth_512_limit_billionths"])
    echo["depth_512_limit_cf"] = common_digits(*fine_bounds)
    for member, root in (("p","proton"),("n","neutron")):
        compare(root, baryon[member]["mass"],root+"_electron")
        compare(root+"_g", baryon[member]["g"],root+"_g")
    compare("tree_moment_ratio", baryon["equal_inertia_ratio"],"proton_neutron_moment")
    compare("bare_period_proton", baryon["bare_Te_Tp"], "proton_electron")
    compare("bare_period_neutron", baryon["bare_Te_Tn"], "neutron_electron")
    compare("cascade_moment_ratio", baryon["unequal_inertia_ratio"],"proton_neutron_moment")
    nc,nlo,nhi = reference("neutron_electron")
    pc,plo,phi = reference("proton_electron")
    split = baryon["splitting"]
    checks["mass_difference"] = residual((split,split),(nc-pc,nlo-phi,nhi-plo))
    # These are conditional numerical comparisons; no mass mode is assigned by index.
    ac,alo,ahi = reference("alpha_inverse")
    muon_trial = residual((1+3*alo/2,1+3*ahi/2),reference("muon_electron"))
    qed = qed_comparison((ac,alo,ahi))
    for label in ("one_loop","two_loop"):
        lo,hi = qed[label]
        qed[label+"_residual"] = residual((-hi,-lo),reference("electron_g"))
    assert orbits["echo"]["rest_radial"][2] == 7 and orbits["Schwarzschild"]["rest_radial"][2] == 6
    assert qed["one_loop_cf"][:2] == [2,430] and qed["two_loop_cf"][:2] == [2,431]
    assert baryon["equal_inertia_ratio"] == Q(-3,2)
    return {"shell_exchange": echo, "history_routing": contacts,
            "helical_shells": helical, "coulomb_shells": atomic,
            "nucleon_exchange": baryon, "comparisons": checks,
            "isotropic_orbits": orbits, "reciprocal_clocks": clocks,
            "external_QED_with_measured_alpha": qed,
            "muon_trial_with_measured_alpha": muon_trial,
            "reference_digits": {key: {"central": continued(reference(key)[0]),
                                        "stable": common_digits(*reference(key)[1:])}
                                 for key in REFERENCES}}


def serialize(obj):
    if isinstance(obj, Fraction):
        return str(obj)
    raise TypeError(type(obj).__name__)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="machine-readable full report")
    args = parser.parse_args()
    result = run()
    if args.json:
        print(json.dumps(result, default=serialize, indent=2))
    else:
        e, b = result["shell_exchange"], result["nucleon_exchange"]
        print("Coulomb capacities:", result["coulomb_shells"]["capacities"])
        for depth, modes in result["helical_shells"].items():
            print("Helical launches per escape, depth", depth, modes["reoffer"]["launches_per_escape"])
        print("Shell limit:", *outward(*e["infinite_bounds"],5), "CF", e["infinite_cf"])
        print("Shell limit at depth 512, billionths:", *e["depth_512_limit_billionths"])
        print("p/e, n/e, (n-p)/e:", b["p"]["mass"], b["n"]["mass"], b["splitting"])
        print("Moment ratios:", b["equal_inertia_ratio"], b["unequal_inertia_ratio"])
        print("History-matched contact offers:", result["history_routing"]["offers_on_2_3_local_returns"])
        for gate in result["history_routing"]["closed_gate_cycles"]:
            if gate["shells"] == 2 and gate["retains_sheet"]:
                print("Signed gate, reversed order =", gate["reversed_service"],
                      "offers/escape", gate["offers_per_escape"],
                      "launches/escape", gate["launched_per_escape"],
                      "rotor homes/escape", gate["mean_escape_period_over_rotor_period"])
        for mode, clocks in b["live_port_feedback"].items():
            print(mode, "first rotor home", clocks["p"]["rotor_homes"][0],
                  "complete period", clocks["p"]["period"], "Te/Tp", clocks["Te_Tp_full"])
        for name, check in result["comparisons"].items():
            print(name, "relative error interval", *outward(*check["relative_to_interval"],7))
        for name, metric in result["isotropic_orbits"].items():
            print(name, "radial second coefficient", metric["rest_radial"][2])
        for order in ("one_loop","two_loop"):
            print(order, "external QED magnitude CF", result["external_QED_with_measured_alpha"][order+"_cf"])

"""Reproduce phase-independent mutual-return dynamics and its clock probes."""

from datetime import datetime, timezone
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import platform

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
import sympy

from .retained_period import RetainedPeriod
from .period_relations import MutualReturn, simulate, clock_gradient_probe
from .return_symbolic import verify as verify_symbolic
from .run_ensembles import verify as verify_ensembles

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"checks/evidence/returns"


def native_batch(budgets):
    arguments=[str(value) for budget in budgets for value in budget]
    raw=subprocess.run([str(ROOT/"formal/.lake/build/bin/mutual_return"),*arguments],
                       check=True,text=True,capture_output=True)
    cases=json.loads(raw.stdout)
    if len(cases)!=len(budgets) or not all(c["passed"] for c in cases):
        raise AssertionError("Incomplete native return batch")
    return cases


def native_returns():
    budgets=[]
    alpha=Fraction(1,50000)*Fraction(1,5)*Fraction(64,5)
    for held,free in ((3,7),(0,11),(alpha.numerator,alpha.denominator-alpha.numerator)):
        for phase in (0,(held+free)//4,(held+free)//2):
            budgets.append((held,free,phase))
    cases=native_batch(budgets)
    if not all(c["passed"] and c["expanded_contacts"]==2*(c["held"]+c["released"]) for c in cases):
        raise AssertionError("Native mutual return mismatch")
    return dict(cases=cases,physical_retained_fraction=str(alpha),
                physical_clock_rate=str(1-alpha))


def changing_return_clocks(model,data):
    """Replay changing budgets along the solved trajectory, including dt/gamma.

    This checks the clock coarse-graining for that trajectory. The Hamiltonian
    governing participation remains a separate stated constitutive extension.
    """
    result=[]
    duration=float(data["times"][-1])
    frequencies=np.array([model.left.frequency,model.right.frequency])
    rest=np.array([model.left.energy,model.right.energy])
    observed=data["states"][2:4,-1]-data["states"][2:4,0]
    for blocks in (16,32,64):
        dt=duration/blocks
        total=10**10*(blocks//16)**2
        budgets=[]
        weights=[]
        rates=[]
        for index in range(blocks):
            middle=(index+.5)*dt
            state=np.array([np.interp(middle,data["times"],row) for row in data["states"]])
            _,energies,lapse,_,_=model.quantities(*state[:2])
            inverse_gamma=rest/energies
            for side in (0,1):
                held=round((1-lapse[side])*total)
                phase=int((state[2+side]%(2*np.pi))/(2*np.pi)*total)
                budgets.append((held,total-held,phase))
                weights.append(frequencies[side]*dt*inverse_gamma[side])
                rates.append(lapse[side])
        executed=native_batch(budgets)
        native_rates=np.array([c["rate_numerator"]/c["rate_denominator"] for c in executed])
        weights=np.array(weights).reshape(-1,2)
        native_phase=np.sum(weights*native_rates.reshape(-1,2),axis=0)
        midpoint_phase=np.sum(weights*np.array(rates).reshape(-1,2),axis=0)
        bound=frequencies*duration/(2*total)
        result.append(dict(blocks=blocks,block_interval=dt,denominator=total,
                           phase_error=float(np.max(abs(native_phase-observed))),
                           midpoint_error=float(np.max(abs(midpoint_phase-observed))),
                           rationalization_error=float(np.max(abs(native_phase-midpoint_phase))),
                           rationalization_bound=float(np.max(bound)),
                           native_budgets=executed))
    return result


def summarize(model,data,phase,probes):
    predictions=np.array([p["acceleration_from_clocks"] for p in probes])
    measured=np.array(data["initial_accelerations"])
    row=dict(relative_phase=float(phase),actions=[model.left.action,model.right.action],
             isolated_energies=[model.left.energy,model.right.energy],
             isolated_frequencies=[model.left.frequency,model.right.frequency],
             initial_participation=float(data["states"][0,0]),
             final_participation=float(data["states"][0,-1]),
             initial_return_separation=float(model.separation(data["states"][0,0])),
             final_return_separation=float(model.separation(data["states"][0,-1])),
             measured_force_left=data["measured_initial_force_left"],
             minimum_interval_force_left=float(np.min(-np.diff(data["momenta"])/np.diff(data["times"]))),
             initial_accelerations=data["initial_accelerations"],
             clock_probes=probes,clocks=data["clocks"],
             acceleration_clock_relative_error=float(np.max(abs(measured/predictions-1))),
             energy_drift=data["energy_drift"],minimum_clock_rate=float(np.min(data["lapse"])),
             minimum_relative_kinetic_convexity=data["minimum_relative_kinetic_convexity"],
             termination=data["termination"],
             observer_separation_error=data["observer_separation_error"])
    return row


def figures(model,series,universality):
    fig,ax=plt.subplots(2,2,figsize=(11,7.5),layout="constrained")
    colors=("#22654d","#b8752f","#3d6092")
    for phase,data,color in zip((0,np.pi/2,np.pi),series,colors,strict=True):
        label=f"phase {phase/np.pi:g} pi"
        t=data["times"]
        ax[0,0].plot(t,data["states"][0],color=color,label=label,lw=1.2,ls=("-","--",":")[list(colors).index(color)])
        ax[0,1].plot(t,model.separation(data["states"][0]),color=color,label=label,lw=1.2)
        ax[1,0].plot(t,1-data["lapse"][:,0],color=color,label=label,lw=1.2)
    ax[0,0].set(xlabel="Reference period returns",ylabel="Mutual participation w",title="Shared participation grows in every phase")
    ax[0,0].legend()
    ax[0,1].set(xlabel="Reference period returns",ylabel="Return separation -log(w)",title="Relational separation decreases")
    ax[1,0].set(xlabel="Reference period returns",ylabel="Fractional clock slowing 1-N",title="The same return burden slows clocks")
    energies=[r["isolated_energies"][0] for r in universality]
    ax[1,1].plot(energies,[r["initial_accelerations"][0] for r in universality],"o",label="Measured from centers")
    ax[1,1].plot(energies,[r["clock_probes"][0]["acceleration_from_clocks"] for r in universality],"--",label="Measured clock gradient")
    ax[1,1].set(xlabel="Energy of the left period",ylabel="Initial acceleration",title="Energy-independent fall toward one source")
    ax[1,1].set_ylim(0,1.2*max(r["initial_accelerations"][0] for r in universality))
    ax[1,1].ticklabel_format(axis="y",style="sci",scilimits=(0,0),useOffset=False)
    ax[1,1].legend()
    for a in ax.flat: a.grid(alpha=.2)
    for extension in ("pdf","png"):
        fig.savefig(OUT/f"mutual-returns.{extension}",dpi=180)
    plt.close(fig)


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    period=RetainedPeriod.from_frequency(.6)
    model=MutualReturn(period,period)
    native=native_returns()
    symbolic=verify_symbolic()
    ensemble=verify_ensembles()
    series=[]
    rows=[]
    for phase in (0,np.pi/2,np.pi):
        data=simulate(model,relative_phase=phase)
        rows.append(summarize(model,data,phase,clock_gradient_probe(model,relative_phase=phase)))
        series.append(data)
    universality=[]
    for frequency in (.4,.6,.8,.95):
        changed=MutualReturn(RetainedPeriod.from_frequency(frequency),period)
        data=simulate(changed)
        universality.append(summarize(changed,data,0,clock_gradient_probe(changed)))
    zero=simulate(MutualReturn(period,period,coupling=0))
    refined=simulate(model,tolerance=1e-13,sample_step=.0125)
    # Changing the reference length unit changes both c and lambda. Physical
    # participation, phases and energy must remain identical.
    scaled=simulate(MutualReturn(period,period,return_scale=13,transfer_unit=13))
    base=series[0]
    changing=changing_return_clocks(model,base)
    changing_orders=[float(np.log2(a["phase_error"]/b["phase_error"])) for a,b in zip(changing[:-1],changing[1:],strict=True)]
    phase_error=max(float(np.max(abs(s["states"][:2]-base["states"][:2]))) for s in series)
    phase_clock_error=max(float(np.max(abs((s["states"][2:4]-s["states"][2:4,0,None])-
                        (base["states"][2:4]-base["states"][2:4,0,None])))) for s in series)
    unit_error=float(np.max(abs(scaled["states"][:6]-base["states"][:6])))
    refined_error=float(np.max(abs(refined["states"][:6,::2]-base["states"][:6])))
    a=np.array([r["initial_accelerations"][0] for r in universality])
    universality_spread=float(np.ptp(a)/np.mean(a))
    # Exercise the actual encounter boundary. At w=1 this two-period sector
    # ends; it cannot silently continue through a negative return separation.
    encounter=simulate(model,duration=300)
    bad_domain_rejected=False
    try:
        simulate(MutualReturn(period,period,coupling=.05))
    except ValueError as error:
        bad_domain_rejected="total_energy" in str(error)
    checks=dict(
        native_returns_and_compilation=all(c["passed"] for c in native["cases"]),
        multiple_periods_verified=ensemble["passed"],
        changing_native_budgets_converge=all(order>1.7 for order in changing_orders),
        changing_budget_rationalization_bounded=all(r["rationalization_error"]<=r["rationalization_bound"]+2e-13 for r in changing),
        attraction_in_all_three_phases=all(r["minimum_interval_force_left"]>0 and r["measured_force_left"]>0 and r["initial_accelerations"][0]>0 and r["initial_accelerations"][1]<0 for r in rows),
        clocks_slow_in_all_three_phases=all(c["frequency_shift"]<0 for r in rows for c in r["clocks"]),
        phase_independent_participation=phase_error<1e-9,
        phase_independent_accumulated_clocks=phase_clock_error<1e-10,
        clocks_predict_measured_acceleration=all(r["acceleration_clock_relative_error"]<5e-6 for r in rows+universality),
        different_period_energies_fall_equally=universality_spread<5e-6,
        energy_conservation=all(r["energy_drift"]<1e-10 for r in rows+universality),
        positive_return_rates=all(r["minimum_clock_rate"]>0 for r in rows+universality),
        convex_kinetics=all(r["minimum_relative_kinetic_convexity"]>0 for r in rows+universality),
        separation_observer_consistent=all(r["observer_separation_error"]<1e-9 for r in rows+universality),
        uncoupled_control_stationary=bool(np.max(abs(zero["states"][0]-.2))<1e-13 and abs(zero["measured_initial_force_left"])<1e-13),
        uncoupled_clocks_unshifted=all(abs(c["frequency_shift"])<1e-11 for c in zero["clocks"]),
        reference_unit_covariance=unit_error<1e-9,
        integration_refinement=refined_error<1e-9,
        encounter_ends_resolved_pair=encounter["termination"]=="encounter" and abs(encounter["states"][0,-1]-1)<1e-10,
        invalid_positive_clock_sector_rejected=bad_domain_rejected)
    checks={name:bool(passed) for name,passed in checks.items()}
    figures(model,series,universality)
    report=dict(created_utc=datetime.now(timezone.utc).isoformat(),
                python=platform.python_version(),
                libraries=dict(numpy=np.__version__,scipy=scipy.__version__,sympy=sympy.__version__,matplotlib=matplotlib.__version__),
                model="Mutual recursive retention; action-angle two-period Hamiltonian",
                scope="New constitutive closure with multiplicative participation kinematics; no spatial mesh; no claim of derived 3D geometry or retarded field",
                parameters=dict(coupling=model.coupling,return_scale=model.return_scale,transfer_unit=model.transfer_unit),
                symbolic_checks=symbolic,native_returns=native,phase_cases=rows,
                ensemble=ensemble,
                changing_return_clocks=changing,changing_clock_orders=changing_orders,
                universality_cases=universality,
                controls=dict(phase_state_error=phase_error,phase_accumulated_clock_error=phase_clock_error,
                              reference_unit_error=unit_error,refinement_error=refined_error,
                              universality_acceleration_spread=universality_spread,
                              encounter_reference_time=float(encounter["times"][-1])),
                series=[dict(relative_phase=r["relative_phase"],reference_returns=s["times"][::20].tolist(),
                             participation=s["states"][0,::20].tolist(),
                             return_separation=model.separation(s["states"][0,::20]).tolist(),
                             left_clock_rate=s["lapse"][::20,0].tolist()) for r,s in zip(rows,series,strict=True)],
                checks=checks,passed=all(checks.values()))
    (OUT/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    if not report["passed"]:
        raise AssertionError({k:v for k,v in checks.items() if not v})
    print(f"PASS: {len(symbolic)} pair + {len(ensemble['symbolic_checks'])} ensemble identities; "
          f"{len(checks)} return + {len(ensemble['checks'])} ensemble checks",flush=True)


if __name__=="__main__":
    main()

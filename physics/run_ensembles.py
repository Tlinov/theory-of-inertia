"""Several participating periods, cycle closure and mediated response."""

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from .period_ensemble import PeriodEnsemble,simulate_ensemble,ensemble_clock_probe
from .retained_period import RetainedPeriod
from .ensemble_symbolic import verify as verify_symbolic

OUT=Path(__file__).resolve().parents[1]/"checks/evidence/returns"


def summary(model,values,data):
    probes=[ensemble_clock_probe(model,values,i) for i in range(model.count)]
    predicted=np.array([p["acceleration"] for p in probes])
    measured=data["initial_accelerations"]
    error=float(np.max(abs(predicted-measured))/max(float(np.max(abs(measured))),1e-30))
    return dict(periods=model.count,participations=[list(pair) for pair in model.participations],
                initial_participation=list(values),energy_drift=data["energy_drift"],
                total_momentum_error=data["momentum_total_error"],separation_error=data["separation_error"],
                minimum_kinetic_eigenvalue=data["minimum_kinetic_eigenvalue"],
                minimum_clock_rate=float(np.min(data["lapse"])),
                initial_accelerations=measured.tolist(),clock_probes=probes,
                clock_gradient_relative_error=error,
                accumulated_clock_shifts=data["accumulated_clock_shifts"].tolist())


def verify():
    period=RetainedPeriod.from_frequency(.6)
    triangle=PeriodEnsemble((period,)*3,((0,1),(1,2),(0,2)))
    values=[.2,.2,.04]
    data=simulate_ensemble(triangle,values)
    shifted=simulate_ensemble(triangle,values,phases=[0,np.pi/2,np.pi])
    row=summary(triangle,values,data)
    tree=PeriodEnsemble(tuple(RetainedPeriod.from_frequency(w) for w in (.6,.4,.8,.7,.5)),
                        ((0,1),(0,2),(2,3),(2,4)))
    tree_values=[.15,.22,.18,.16]
    branching=simulate_ensemble(tree,tree_values)
    branching_row=summary(tree,tree_values,branching)
    # Node renaming and edge reordering must not change the physical state.
    permutation=np.array([2,0,4,1,3])  # old index -> new index
    edge_order=np.array([2,0,3,1])
    renamed_periods=tuple(tree.periods[int(np.where(permutation==i)[0][0])] for i in range(5))
    renamed_edges=tuple((int(permutation[tree.participations[e][0]]),int(permutation[tree.participations[e][1]])) for e in edge_order)
    renamed=PeriodEnsemble(renamed_periods,renamed_edges)
    renamed_data=simulate_ensemble(renamed,np.array(tree_values)[edge_order])
    node_rename_error=float(np.max(abs(renamed_data["lapse"][:,permutation]-branching["lapse"])))
    # Cyclic edge momenta have a gauge direction. The node momenta and energy
    # see Bp; changing p by ker(B) is an alternative representation.
    cycle=np.array([-1.,-1.,1.])
    base=triangle.quantities(values,np.zeros(3))
    gauged=triangle.quantities(values,-cycle/np.array(values))
    gauge_error=max(float(abs(base["total"]-gauged["total"])),float(np.max(abs(base["momentum"]-gauged["momentum"]))))
    # Verify the implemented moving-state vector field against numerical
    # derivatives of its independently evaluated scalar Hamiltonian.
    moving=np.r_[values,[.4,-.2,.1],np.zeros(9)]
    numerical_gradient=[]
    def hamiltonian(s): return triangle.quantities(s[:3],s[3:6])["total"]
    for index in range(6):
        direction=np.zeros_like(moving)
        direction[index]=1e-4
        numerical_gradient.append((hamiltonian(moving-2*direction)-8*hamiltonian(moving-direction)+
                                    8*hamiltonian(moving+direction)-hamiltonian(moving+2*direction))/(12e-4))
    numerical_gradient=np.array(numerical_gradient)
    canonical=np.r_[numerical_gradient[3:],-numerical_gradient[:3]]
    vector_field=triangle.derivative(0,moving)[:6]
    moving_hamiltonian_error=float(np.max(abs(canonical-vector_field)))
    closed_error=float(np.max(abs(data["state"][2]-data["state"][0]*data["state"][1])))
    # A changed source participates directly in node 1; node 2 responds through
    # node 1's changed motion/energy. A separate pair has no participating path.
    mediator=PeriodEnsemble((period,)*5,((0,1),(1,2),(3,4)))
    perturbed=PeriodEnsemble((RetainedPeriod.from_frequency(.4),)+(period,)*4,
                            mediator.participations)
    mediator_values=[.2,.2,.2]
    reference=simulate_ensemble(mediator,mediator_values,duration=80)
    changed=simulate_ensemble(perturbed,mediator_values,duration=80)
    delta=changed["lapse"]-reference["lapse"]
    disconnected_error=float(np.max(abs(delta[:,3:])))
    delayed=float(delta[-1,2])
    phase_error=float(np.max(abs(data["state"][:6]-shifted["state"][:6])))
    old_phase=data["state"][6:9]-data["state"][6:9,0,None]
    new_phase=shifted["state"][6:9]-shifted["state"][6:9,0,None]
    phase_clock_error=float(np.max(abs(old_phase-new_phase)))
    cycle_rejected=False
    try:
        triangle.center_readout([.2,.2,.1])
    except ValueError:
        cycle_rejected=True
    rows=[row,branching_row]
    checks=dict(
        ensemble_energy_conserved=all(r["energy_drift"]<1e-10 for r in rows),
        ensemble_internal_momentum_balance=all(r["total_momentum_error"]<1e-12 for r in rows),
        ensemble_clock_gradient_agrees=all(r["clock_gradient_relative_error"]<5e-6 for r in rows),
        central_clock_slows_without_net_acceleration=abs(row["initial_accelerations"][1])<1e-12 and row["accumulated_clock_shifts"][1]<row["accumulated_clock_shifts"][0]<0,
        ensemble_phase_independence=phase_error<1e-10 and phase_clock_error<1e-10,
        cycle_closure_preserved=closed_error<1e-10 and row["separation_error"]<1e-10,
        inconsistent_cycle_rejected=cycle_rejected,
        cyclic_momentum_gauge_invariant=gauge_error<1e-12,
        moving_hamiltonian_vector_field=moving_hamiltonian_error<1e-8,
        participant_renaming_invariant=node_rename_error<1e-10,
        distant_source_has_no_direct_clock_term=abs(delta[0,2])<1e-15,
        mediated_response_present=abs(delayed)>1e-10,
        disconnected_periods_unaffected=disconnected_error<1e-12,
        ensemble_positive_clock_sector=all(r["minimum_clock_rate"]>0 and r["minimum_kinetic_eigenvalue"]>0 for r in rows))
    checks={k:bool(v) for k,v in checks.items()}
    fig,ax=plt.subplots(1,3,figsize=(14,4),layout="constrained")
    for i in range(3):
        ax[0].plot(data["time"],data["state"][12+i],label=f"Period {i}")
        ax[1].plot(data["time"],1-data["lapse"][:,i],label=f"Period {i}")
    ax[0].set(title="Three periods: motion from participation",xlabel="Reference returns",ylabel="Relational center readout")
    ax[1].set(title="Central clock: strongest delay, zero drift",xlabel="Reference returns",ylabel="Clock slowing 1-N")
    ax[0].legend()
    ax[1].legend()
    ax[2].plot(reference["time"],delta[:,2],label="Through a participating period")
    ax[2].plot(reference["time"],delta[:,3],"--",label="Separate component")
    ax[2].set(title="Response to changing one source",xlabel="Reference returns",ylabel="Change of remote clock rate")
    ax[2].legend(fontsize=8)
    for a in ax: a.grid(alpha=.2)
    for ext in ("png","pdf"): fig.savefig(OUT/f"period-ensemble.{ext}",dpi=180)
    plt.close(fig)
    result=dict(symbolic_checks=verify_symbolic(),cases=rows,
                controls=dict(cycle_closure_error=closed_error,cyclic_gauge_error=gauge_error,
                              moving_hamiltonian_error=moving_hamiltonian_error,
                              participant_rename_error=node_rename_error,
                              phase_error=phase_error,phase_clock_error=phase_clock_error,
                              distant_initial_clock_difference=float(delta[0,2]),
                              distant_final_clock_difference=delayed,
                              disconnected_clock_error=disconnected_error),
                checks=checks,passed=all(checks.values()))
    if not result["passed"]: raise AssertionError(result)
    return result

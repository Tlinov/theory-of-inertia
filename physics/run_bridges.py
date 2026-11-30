"""Reproduce the A/B-to-phase construction and two-breather force/clock tests."""

from datetime import datetime,timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

import numpy as np
import scipy

from .discrete_bridge import (ContactTable,IntegerPhaseMemory,binary_packet,folded_branch_average,
    literal_branch_average,simulate_integer)
from .phase_field import Grid,breather,measured_period
from .pair import pair_evolve,summarize_pair
from .bridge_symbolic import verify as symbolic_verify

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"checks/evidence/bridges"


def binary_witnesses():
    rows=[]
    for size,start,goal in ((13,2,10),(17,14,2),(7,3,3),(31,0,30)):
        process=subprocess.run([str(ROOT/"formal/.lake/build/bin/phase_bridge"),
            str(size),str(start),str(goal)],capture_output=True,text=True,check=True)
        rows.append(json.loads(process.stdout))
    bits=np.array([1,1,1,0,0,0,0],dtype=np.int64)
    literal=literal_branch_average(bits,4)
    folded=folded_branch_average(bits,4)
    memory=IntegerPhaseMemory(np.array([0,0,0,4,0,0,0],dtype=np.int64),
        np.array([0,0,0,5,0,0,0],dtype=np.int64),.125,.25,.1,
        ContactTable.from_binary_returns(15))
    next_slice=memory.next_slice()
    real_transfers=[]
    for layer,before,after in (("previous",memory.previous,memory.current),
                               ("current",memory.current,next_slice)):
        for site,(old,new) in enumerate(zip(before,after,strict=True)):
            output=subprocess.run([str(ROOT/"formal/.lake/build/bin/phase_bridge"),
                "31",str(int(old)+12),str(int(new)+12)],capture_output=True,text=True,check=True)
            real_transfers.append(dict(layer=layer,site=site,**json.loads(output.stdout)))
    witness=dict(previous=memory.previous.tolist(),current=memory.current.tolist(),
        kick=memory.kick(memory.current).tolist(),next=next_slice.tolist(),
        epsilon=.125,dx=.25,dt=.1,origin=12,carrier_size=31,native_transfers=real_transfers)
    return dict(native_markers=rows,real_phase_step=witness,retained_branches=4**4,
        branch_average_error=float(np.max(abs(literal-folded))),
        branch_average=literal.tolist())


def table_study():
    rows=[]
    phases=np.linspace(0,2*np.pi,20001)
    for size in (15,31,62,124,248):
        table=ContactTable.from_binary_returns(size)
        angle=2*np.pi*np.arange(size)/size
        spectrum=abs(np.fft.fft(table.coarse))**2
        others=np.ones(size,dtype=bool);others[[0,1,size-1]]=False
        residual_ratio=float(spectrum[others].sum()/(spectrum[1]+spectrum[-1]))
        delta=2*np.pi/size
        bound=7*delta**2/24+2*residual_ratio/delta
        rows.append(dict(size=size,depth=table.depth,
            higher_mode_energy_ratio=residual_ratio,force_error_bound=bound,
            potential_error=float(np.max(abs(table.potential-(1-np.cos(angle))))),
            force_error=float(np.max(abs(table.force(phases)-np.sin(phases))))))
    return rows


def discrete_case(dx,size,duration=48.):
    grid=Grid(half_width=50,dx=dx)
    dt=.2*dx
    phase_steps=int(np.ceil(2*np.pi/(dt**4/32)))
    epsilon=2*np.pi/phase_steps
    initial,_,_=breather(grid.x,0,.6,.3)
    previous,_,_=breather(grid.x,-dt,.6,.3)
    table=ContactTable.from_binary_returns(size)
    data=simulate_integer(grid,initial,previous,duration,table,epsilon)
    target,target_rate,_=breather(grid.x,duration,.6,.3)
    field_error=np.sqrt(np.sum((data["final_phi"]-target)**2+(data["final_rate"]-target_rate)**2)/
                        np.sum(target**2+target_rate**2))
    period=measured_period(data["time"],data["central_phase"])
    return dict(dx=dx,dt=dt,phase_steps_per_turn=phase_steps,epsilon=epsilon,
        force_table_size=size,filter_depth=table.depth,duration=duration,
        acceleration_rounding_bound=epsilon/(2*dt**2),field_error=float(field_error),
        measured_period=period,predicted_period=2*np.pi/.6/np.sqrt(1-.3**2),
        energy_drift=float(np.max(abs(data["energy"]-data["energy"][0]))/data["energy"][0]),
        exact_reverse=data["exact_reverse"])


def emergent_packet():
    grid=Grid(half_width=80,dx=.04)
    dt=.2*grid.dx
    phase_steps=int(np.ceil(2*np.pi/(dt**4/32)))
    epsilon=2*np.pi/phase_steps
    rate=binary_packet(grid.x,grid.dx)
    initial=np.zeros_like(rate)
    previous=-dt*rate
    data=simulate_integer(grid,initial,previous,80.,ContactTable.from_binary_returns(248),
                          epsilon,record_field=True)
    period=measured_period(data["time"],data["central_phase"],start=32)
    late=data["time"]>=64
    core_energy=float(np.mean(data["core_energy"][late]))
    predicted=16*np.sqrt(1-(2*np.pi/period)**2)
    row=dict(initial_law="folded binary path packet; phi=0; rate_max=3.2",
        dx=grid.dx,dt=dt,epsilon=epsilon,phase_steps_per_turn=phase_steps,
        duration=80,measured_return_period=period,late_core_energy=core_energy,
        breather_energy_from_period=float(predicted),
        period_energy_relative_difference=abs(core_energy-predicted)/core_energy,
        retained_energy_fraction=float(np.mean(data["core_energy"][late]/data["energy"][late])),
        exact_reverse=data["exact_reverse"])
    return row,data,grid


def pair_study():
    rows=[];baselines={};examples=[]
    cases=[(d,p,.6,.04) for d in (12.,14.,16.,18.) for p in (0.,np.pi)]
    cases +=[(14.,np.pi/2,.6,.04),(14.,0.,.8,.04),
            (12.,0.,.6,.02),(14.,0.,.6,.02),(14.,np.pi,.6,.02),(16.,0.,.6,.02)]
    for distance,phase,omega,dx in cases:
        key=(distance,omega,dx)
        if key not in baselines:
            baselines[key],_=pair_evolve(distance,0,omega,dx,isolated=True)
        record=distance==12 and dx==.04 and phase in (0.,np.pi)
        data,grid=pair_evolve(distance,phase,omega,dx,record=record)
        energy_matched_omega=np.sqrt(1-(data["energy"][0]/32)**2)
        matched,_=pair_evolve(distance,0,energy_matched_omega,dx,isolated=True)
        row=summarize_pair(data,baselines[key],matched,distance,phase,omega,dx)
        row["energy_matched_omega"]=float(energy_matched_omega)
        rows.append(row)
        if record: examples.append((row,data,grid))
        print(f"Pair d={distance} phase/pi={phase/np.pi:g} omega={omega} dx={dx}: "
            f"F={row['average_force_first_period']:.7g}, clock={row['clock_fractional_shift']:+.7g}, "
            f"energy-matched={row['energy_matched_clock_shift']:+.7g}",flush=True)
    same=[r for r in rows if r["omega"]==.6 and r["dx"]==.04 and r["relative_phase"]==0]
    fit=np.polyfit([r["distance"] for r in same],
        np.log([r["average_force_first_period"] for r in same]),1)
    convergence=[]
    for fine in (r for r in rows if r["dx"]==.02):
        coarse=next(r for r in rows if r["dx"]==.04 and
            all(r[k]==fine[k] for k in ("distance","relative_phase","omega")))
        convergence.append(dict(distance=fine["distance"],phase=fine["relative_phase"],
            force_relative_change=abs(fine["average_force_first_period"]-coarse["average_force_first_period"])/abs(fine["average_force_first_period"]),
            clock_shift_absolute_change=abs(fine["clock_fractional_shift"]-coarse["clock_fractional_shift"]),
            energy_matched_shift_absolute_change=abs(fine["energy_matched_clock_shift"]-coarse["energy_matched_clock_shift"])))
    return rows,dict(measured_decay_exponent=float(-fit[0]),predicted_decay_exponent=.8,
                     grid_comparisons=convergence),examples


def plot_results(result,packet,pairs):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size":10,"axes.spines.top":False,"axes.spines.right":False})
    fig,axes=plt.subplots(2,2,figsize=(11,8),layout="constrained")
    table=ContactTable.from_binary_returns(31)
    phase=2*np.pi*np.arange(31)/31
    axes[0,0].step(phase,table.binary,where="mid",label="A/B carrier")
    axes[0,0].plot(phase,table.coarse/max(abs(table.coarse)),label="Observed retained routes")
    axes[0,0].set(xlabel="Phase",title="Cyclic exchanges and coarse observation")
    axes[0,0].legend()
    axes[0,1].plot(phase,table.potential,"o",label="Correlation contact table")
    smooth=np.linspace(0,2*np.pi,300)
    axes[0,1].plot(smooth,1-np.cos(smooth),label="Continuum 1-cos(phi)")
    axes[0,1].set(xlabel="Relative phase",title="Periodic coupling from A/B correlations")
    axes[0,1].legend()
    rows=result["discrete_convergence"]
    axes[1,0].loglog([r["dx"] for r in rows],[r["field_error"] for r in rows],"o-")
    axes[1,0].set(xlabel="Spatial step",ylabel="Full state error",title="Integer exchange realization -> smooth breather")
    data,grid=packet
    mask=abs(grid.x)<25
    axes[1,1].imshow(data["field"][:,mask],origin="lower",aspect="auto",
        extent=[-25,25,0,data["time"][-1]],cmap="RdBu_r",vmin=-4,vmax=4)
    axes[1,1].set(xlabel="x",ylabel="t",title="A localized return forms from a binary-path packet")
    fig.savefig(OUT/"binary-to-phase.png",dpi=180)
    fig.savefig(OUT/"binary-to-phase.pdf")
    plt.close(fig)
    fig,axes=plt.subplots(2,2,figsize=(11,8),layout="constrained")
    for ax,(row,data,grid) in zip(axes[0],pairs):
        mask=abs(grid.x)<15
        ax.imshow(data["field"][:,mask],origin="lower",aspect="auto",
            extent=[-15,15,0,data["time"][-1]],cmap="RdBu_r",vmin=-4,vmax=4)
        ax.plot(data["left_center"],data["time"],color="black",linewidth=.7)
        ax.plot(data["right_center"],data["time"],color="black",linewidth=.7)
        ax.set(xlabel="x",ylabel="t",title=f"Relative phase = {row['relative_phase']/np.pi:g} pi")
    for phase,label in ((0.,"same phase"),(np.pi,"opposite phase")):
        rows=[r for r in result["pairs"] if r["dx"]==.04 and r["omega"]==.6 and r["relative_phase"]==phase]
        ds=[r["distance"] for r in rows]
        axes[1,0].plot(ds,[r["average_force_first_period"] for r in rows],"o-",label=label)
        if phase==0:
            axes[1,1].plot(ds,[r["clock_fractional_shift"] for r in rows],"o-",label="Original isolated control")
            axes[1,1].plot(ds,[r["energy_matched_clock_shift"] for r in rows],"s-",label="Half-total-energy reference")
            axes[1,1].plot(ds,[r["force_potential_mean_over_clock"] for r in rows],"x--",label="Potential inferred from force")
    axes[1,0].axhline(0,color="gray",linewidth=.6)
    axes[1,0].set(xlabel="Initial separation",ylabel="Mean force on left core",title="Force changes sign with internal phase")
    axes[1,1].axhline(0,color="gray",linewidth=.6)
    axes[1,1].set(xlabel="Initial separation",ylabel="Fractional proper-clock shift",title="Clock shift depends on internal-state preparation")
    axes[1,0].legend();axes[1,1].legend()
    fig.savefig(OUT/"two-periods.png",dpi=180)
    fig.savefig(OUT/"two-periods.pdf")
    plt.close(fig)


def main():
    started=time.monotonic()
    OUT.mkdir(parents=True,exist_ok=True)
    result=dict(created_utc=datetime.now(timezone.utc).isoformat(),libraries=dict(numpy=np.__version__,scipy=scipy.__version__))
    result["symbolic_checks"]=symbolic_verify()
    result["binary_witnesses"]=binary_witnesses()
    result["contact_tables"]=table_study()
    result["discrete_convergence"]=[]
    for dx,size in ((.08,62),(.04,124),(.02,248)):
        row=discrete_case(dx,size)
        result["discrete_convergence"].append(row)
        print(f"Discrete dx={dx} table={size}: field error={row['field_error']:.6g}, exact reverse={row['exact_reverse']}",flush=True)
    errors=[r["field_error"] for r in result["discrete_convergence"]]
    result["discrete_orders"]=[float(np.log2(errors[i]/errors[i+1])) for i in (0,1)]
    result["emergent_packet"],data,grid=emergent_packet()
    packet=(data,grid)
    print("Localized packet:",result["emergent_packet"],flush=True)
    result["pairs"],result["pair_scaling"],pairs=pair_study()
    same=[r for r in result["pairs"] if r["omega"]==.6 and r["relative_phase"]==0]
    opposite=[r for r in result["pairs"] if r["omega"]==.6 and r["relative_phase"]==np.pi]
    checks=dict(
        binary_routes_match_folded_observer=result["binary_witnesses"]["branch_average_error"]<1e-12,
        contact_error_within_derived_bound=all(r["force_error"]<=r["force_error_bound"]+1e-12
            for r in result["contact_tables"]),
        integer_state_exactly_reversible=all(r["exact_reverse"] for r in result["discrete_convergence"])
            and result["emergent_packet"]["exact_reverse"],
        discrete_field_converges=min(result["discrete_orders"])>1.7,
        binary_packet_retains_localized_energy=result["emergent_packet"]["retained_energy_fraction"]>.9,
        emergent_period_predicts_energy=result["emergent_packet"]["period_energy_relative_difference"]<.03,
        same_phase_attracts=all(r["average_force_first_period"]>0 for r in same),
        opposite_phase_repels=all(r["average_force_first_period"]<0 for r in opposite),
        same_phase_clock_slower_than_original=all(r["clock_fractional_shift"]<0 for r in same),
        opposite_phase_clock_faster_than_original=all(r["clock_fractional_shift"]>0 for r in opposite),
        exponential_tail_slope=abs(result["pair_scaling"]["measured_decay_exponent"]-.8)<.03,
        pair_energy_conserved=max(r["energy_drift"] for r in result["pairs"])<.001,
        pair_stress_matches_momentum=all(r["force_balance_absolute_error"]<
            2e-7+.001*abs(r["average_force_first_period"]) for r in result["pairs"]),
        pair_force_grid_agreement=max(r["force_relative_change"] for r in result["pair_scaling"]["grid_comparisons"])<.005,
        pair_clock_difference_grid_agreement=max(r["clock_shift_absolute_change"] for r in result["pair_scaling"]["grid_comparisons"])<5e-6,
    )
    result["checks"]={k:bool(v) for k,v in checks.items()}
    result["hypothesis_outcomes"]=dict(
        binary_refinement_constructed=True,
        attraction_and_slower_cycles_observed=checks["same_phase_attracts"] and checks["same_phase_clock_slower_than_original"],
        phase_independent_attraction_in_tested_pairs=all(r["average_force_first_period"]>0
            for r in same+opposite),
        half_total_energy_reference_matches_force_potential=all(abs(r["energy_matched_potential_mean_mismatch"])<1e-5
            for r in same if r["distance"]>=14),
        reason="Force changes sign with phase; the initial superposition changes internal energy and the energy-matched clock shift differs.")
    result["passed"]=all(checks.values())
    result["elapsed_seconds"]=time.monotonic()-started
    plot_results(result,packet,pairs)
    (OUT/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(dict(passed=result["passed"],checks=result["checks"],outcomes=result["hypothesis_outcomes"]),indent=2),flush=True)
    if not result["passed"]: raise SystemExit(1)


if __name__=="__main__": main()

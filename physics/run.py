"""Reproduce a physical realization of periodic inertia, in normalized units.

The exact solution supplies initial conditions and predictions. Independent
nearest-neighbor evolution supplies trajectories, clocks and impulse responses.
No trajectory, frequency or object mass is supplied to that evolution.
"""

from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
import sympy
from scipy.integrate import quad

from .phase_field import (Grid, breather, gradient, measure,
                          measured_period, recurrence_velocity, simulate)
from .symbolic import verify as symbolic_verify
from .interactions import phase_impulses,strong_impulse
from .physical_units import from_config


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "checks" / "evidence" / "physics"


def manifest():
    sources = sorted((ROOT / "physics").glob("*.py"))
    sources += sorted((ROOT / "physics").glob("*.json"))
    sources.append(ROOT / "physics" / "requirements.txt")
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sources}


def relative(actual, expected):
    return abs(actual - expected) / abs(expected)


def exact_charge(omega, velocity, phase):
    def integrands(x):
        phi, rate, grad = breather(x, 0, omega, velocity, phase)
        return 0.5*(rate**2+grad**2)+1-np.cos(phi), -rate*grad
    # Finite tails are < 1e-36 for these parameters; quadrature error is reported.
    energy, e_error = quad(lambda x: integrands(x)[0], -80, 80, epsabs=2e-10)
    momentum, p_error = quad(lambda x: integrands(x)[1], -80, 80, epsabs=2e-10)
    E0 = 16*np.sqrt(1-omega**2)
    gamma = 1/np.sqrt(1-velocity**2)
    return dict(omega=omega, velocity=velocity, phase=phase,
                energy=energy, momentum=momentum, predicted_energy=gamma*E0,
                predicted_momentum=gamma*E0*velocity,
                energy_error=relative(energy, gamma*E0),
                momentum_absolute_error=abs(momentum-gamma*E0*velocity),
                quadrature_error_estimates=[e_error,p_error])


def action_integral(omega):
    period = 2*np.pi/omega
    def time_density(t):
        value, error = quad(lambda x: breather(x,t,omega)[1]**2, -60,60,
                            epsabs=2e-9)
        return value
    value, error = quad(time_density,0,period,epsabs=2e-8)
    action = value/(2*np.pi)
    predicted = 16*np.arccos(omega)
    return dict(omega=omega, action=action, predicted=predicted,
                relative_error=relative(action,predicted),
                outer_quadrature_error=error/(2*np.pi))


def trajectory(omega, velocity, dx, duration=80.0, record=False):
    grid = Grid(dx=dx)
    phi, rate, _ = breather(grid.x,0,omega,velocity)
    data = simulate(grid,phi,rate,duration,record_field=record)
    exact_phi,exact_rate,_ = breather(grid.x,duration,omega,velocity)
    E0=16*np.sqrt(1-omega**2)
    gamma=1/np.sqrt(1-velocity**2)
    clock=measured_period(data["time"],data["central_phase"],start=4)
    motion=recurrence_velocity(data,start=4)
    predicted_period=2*np.pi/omega*gamma
    result=dict(omega=omega, requested_velocity=velocity, dx=dx,
        dt=0.2*dx, duration=duration, **motion,
        energy_initial=float(data["energy"][0]), momentum_initial=float(data["momentum"][0]),
        rest_energy=E0, predicted_energy=gamma*E0,
        energy_initial_error=relative(data["energy"][0],gamma*E0),
        energy_drift=float(np.max(np.abs(data["energy"]-data["energy"][0]))/data["energy"][0]),
        momentum_drift=float(np.max(np.abs(data["momentum"]-data["momentum"][0]))/E0),
        measured_period=clock,predicted_period=predicted_period,
        period_error=relative(clock,predicted_period),
        velocity_absolute_error=abs(motion["velocity"]-velocity),
        min_core_fraction=float(np.min(data["core_energy"]/data["energy"])),
        final_field_relative_l2=float(np.sqrt(np.sum((data["final_phi"]-exact_phi)**2
            +(data["final_rate"]-exact_rate)**2)/np.sum(exact_phi**2+exact_rate**2))))
    return result,data,grid


def impulse_response(omega,kick,dx,duration=96.0):
    grid=Grid(dx=dx)
    # At the turning phase pi/2 the profile gradient is nonzero. This kick is a
    # real perturbation, not an exact boost: radiation/internal adjustment allowed.
    phi,rate,_=breather(grid.x,0,omega,phase=np.pi/2)
    before=measure(grid.x,phi,rate,dx)
    rate=rate-kick*gradient(phi,dx)
    after=measure(grid.x,phi,rate,dx)
    data=simulate(grid,phi,rate,duration)
    motion=recurrence_velocity(data,start=24)
    late=data["time"]>=duration-16
    p_total=float(np.mean(data["momentum"][late]))
    p_core=float(np.mean(data["core_momentum"][late]))
    energy_core=float(np.mean(data["core_energy"][late]))
    injected=after["momentum"]-before["momentum"]
    velocity=motion["velocity"]
    mass=injected/velocity
    core_mass=p_core/velocity
    E0=16*np.sqrt(1-omega**2)
    result=dict(omega=omega,kick_parameter=kick,dx=dx,dt=0.2*dx,duration=duration,
        **motion,injected_momentum=injected,injected_energy=after["energy"]-before["energy"],
        total_momentum_late=p_total,core_momentum_late=p_core,
        outside_core_momentum_fraction=(p_total-p_core)/injected,
        total_momentum_relative_drift=(p_total-injected)/injected,
        energy_core_late=energy_core,energy_total_late=float(np.mean(data["energy"][late])),
        min_core_fraction=float(np.min(data["core_energy"]/data["energy"])),
        response_mass=mass,core_response_mass=core_mass,predicted_rest_mass=E0,
        core_rest_mass=core_mass*np.sqrt(1-velocity**2),
        core_energy_rest=energy_core*np.sqrt(1-velocity**2),
        mass_error=relative(mass,E0),core_mass_error=relative(core_mass,E0),
        energy_drift=float(np.max(np.abs(data["energy"]-data["energy"][0]))/data["energy"][0]))
    return result,data,grid


def plots(result,example,control,strong_examples):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size":10,"axes.spines.top":False,"axes.spines.right":False})
    fig,axes=plt.subplots(2,2,figsize=(11,8),layout="constrained")
    data,grid=example
    xmask=np.abs(grid.x)<60
    axes[0,0].imshow(data["field"][:,xmask],origin="lower",aspect="auto",
        extent=[grid.x[xmask][0],grid.x[xmask][-1],data["time"][0],data["time"][-1]],
        cmap="RdBu_r",vmin=-4,vmax=4)
    axes[0,0].set(xlabel="x",ylabel="t",title="Local evolution: moving periodic core")
    rows=[r for r in result["trajectories"] if r["omega"]==0.6 and r["dx"]==0.04]
    speeds=np.linspace(0,0.65,200)
    axes[0,1].plot(speeds,1/np.sqrt(1-speeds**2),color="#355f50",label="gamma(v)")
    axes[0,1].scatter([r["velocity"] for r in rows],
        [r["measured_period"]/(2*np.pi/0.6) for r in rows],label="Signed return clock",marker="o")
    axes[0,1].scatter([r["velocity"] for r in rows],
        [r["energy_initial"]/r["rest_energy"] for r in rows],label="Field energy",marker="x")
    axes[0,1].set(xlabel="Measured core velocity",ylabel="Ratio to rest",title="Clock and energy from the same field")
    axes[0,1].legend()
    periods=np.linspace(6.4,20,300)
    axes[1,0].plot(periods,16*np.sqrt(1-(2*np.pi/periods)**2),color="#355f50",label="16 sqrt(1-(2pi/T)^2)")
    kicks=[r for r in result["impulses"] if r["kick_parameter"]==0.02 and r["dx"]==0.04]
    axes[1,0].scatter([2*np.pi/r["omega"] for r in kicks],[r["response_mass"] for r in kicks],
        color="#b9693e",label="Impulse / core velocity")
    axes[1,0].set(xlabel="Rest period T",ylabel="Inertial mass",title="Mass measured by a weak impulse")
    axes[1,0].legend()
    bound,free=control
    axes[1,1].plot(bound["time"],bound["core_fraction"],label="Coupled phase field",color="#355f50")
    axes[1,1].plot(free["time"],free["core_fraction"],label="Restoring coupling removed",color="#b9693e")
    axes[1,1].set(xlabel="t",ylabel="Energy within |x-X_energy| < 12",
        title="Holding the pattern requires the return coupling",ylim=(-0.03,1.05))
    axes[1,1].legend()
    fig.savefig(OUT/"period-mass-energy.png",dpi=180)
    fig.savefig(OUT/"period-mass-energy.pdf")
    plt.close(fig)
    fig,ax=plt.subplots(figsize=(7,4),layout="constrained")
    rows=result["phase_impulses"]
    ax.plot([r["phase"]/np.pi for r in rows],[r["energy_transfer"] for r in rows],"o-",color="#355f50")
    ax.axhline(0,color="gray",linewidth=.7)
    ax.set(xlabel="Internal phase / pi",ylabel="Energy delivered by the same impulse",
           title="Phase-sensitive work from the explicit coupling law")
    fig.savefig(OUT/"phase-response.png",dpi=180)
    plt.close(fig)
    fig,axes=plt.subplots(1,3,figsize=(12,4.6),layout="constrained",sharey=True)
    for ax,(row,data,grid) in zip(axes,strong_examples):
        selected=np.abs(grid.x)<45
        im=ax.imshow(data["field"][:,selected],origin="lower",aspect="auto",
            extent=[grid.x[selected][0],grid.x[selected][-1],0,row["duration"]],
            cmap="RdBu_r",vmin=-2*np.pi,vmax=2*np.pi)
        ax.set(xlabel="x",title=f"phase={row['phase']/np.pi:g} pi, E={row['initial_energy']:.4f}")
    axes[0].set_ylabel("t after the same impulse")
    fig.colorbar(im,ax=axes,label="Relative phase",shrink=.8)
    fig.suptitle("The same impulse opens or retains the core depending on internal phase")
    fig.savefig(OUT/"phase-dependent-breakup.png",dpi=180)
    fig.savefig(OUT/"phase-dependent-breakup.pdf")
    plt.close(fig)


def main():
    started=time.monotonic()
    before=manifest()
    OUT.mkdir(parents=True,exist_ok=True)
    result=dict(units="c=Omega_*=E_*=1",source_sha256=before,
                python=platform.python_version(),
                libraries=dict(numpy=np.__version__,scipy=scipy.__version__,sympy=sympy.__version__),
                created_utc=datetime.now(timezone.utc).isoformat())
    result["symbolic_checks"]=symbolic_verify()
    print("Exact algebra checked",flush=True)
    result["charge_integrals"]=[exact_charge(w,v,p) for w in (0.4,0.6,0.8)
        for v in (0.0,0.2,0.6) for p in (0.0,0.7,np.pi/2)]
    result["action_integrals"]=[action_integral(w) for w in (0.4,0.6,0.8)]
    print("Independent continuous charge and action integrals checked",flush=True)
    result["trajectories"]=[]
    example=None
    bound=None
    configurations=[(0.6,0.0,.04),(0.6,.2,.04),(0.6,.6,.04),
                    (.4,0.0,.04),(.8,0.0,.04),(.6,.6,.08),(.6,.6,.02)]
    for w,v,dx in configurations:
        record=w==.6 and v==.6 and dx==.04
        row,data,grid=trajectory(w,v,dx,record=record)
        result["trajectories"].append(row)
        if record: example=(data,grid)
        if w==.6 and v==0: bound=data
        print(f"Trajectory w={w} v={v} dx={dx}: clock error={row['period_error']:.3g}, "
              f"velocity error={row['velocity_absolute_error']:.3g}",flush=True)
    result["impulses"]=[]
    for w,k,dx in ((.4,.02,.04),(.6,.02,.04),(.8,.02,.04),
                   (.6,-.02,.04),(.6,.01,.04),(.6,.02,.08),(.6,.02,.02)):
        row,_,_=impulse_response(w,k,dx)
        result["impulses"].append(row)
        print(f"Impulse w={w} k={k} dx={dx}: mass={row['response_mass']:.8f}, "
              f"relative error={row['mass_error']:.3g}, outside-core P fraction="
              f"{row['outside_core_momentum_fraction']:.3g}",flush=True)
    result["phase_impulses"]=phase_impulses()
    result["strong_impulses"]=[]
    strong_examples=[]
    for phase,dx in ((0.,.04),(np.pi/2,.04),(np.pi,.04),(0.,.02)):
        row,data,grid=strong_impulse(phase,dx)
        result["strong_impulses"].append(row)
        if dx==.04: strong_examples.append((row,data,grid))
        print(f"Strong impulse phase={phase/np.pi:.1f}pi dx={dx}: E={row['initial_energy']:.6f}, "
              f"late separation rate={row['late_separation_rate']:.6f}",flush=True)
    result["calibration_example"]=from_config(ROOT/"physics"/"calibration-example.json")
    grid=Grid(dx=.04)
    phi,rate,_=breather(grid.x,0,.6)
    free=simulate(grid,phi,rate,64,restoring=False)
    result["uncoupled_control"]=dict(duration=64,final_central_fraction=float(free["core_fraction"][-1]),
        final_energy=float(free["energy"][-1]),initial_energy=float(free["energy"][0]))
    # Fixed tolerances validate the claimed accuracy, not machine precision.
    checks={
        "exact_charges":max(r["energy_error"] for r in result["charge_integrals"])<1e-9,
        "exact_momenta":max(r["momentum_absolute_error"] for r in result["charge_integrals"])<1e-8,
        "action_integral":max(r["relative_error"] for r in result["action_integrals"])<1e-8,
        "local_clock":max(r["period_error"] for r in result["trajectories"])<.003,
        "local_trajectory":max(r["velocity_absolute_error"] for r in result["trajectories"])<.003,
        "local_energy_conservation":max(r["energy_drift"] for r in result["trajectories"]+result["impulses"])<.001,
        "localized_form_retained":min(r["min_core_fraction"] for r in result["trajectories"]+result["impulses"])>.995,
        "inertial_mass_from_applied_impulse":max(r["mass_error"] for r in result["impulses"])<.001,
        "inertial_mass_from_core_momentum":max(r["core_mass_error"] for r in result["impulses"])<.001,
        "outside_core_momentum_accounted":max(abs(r["outside_core_momentum_fraction"]) for r in result["impulses"])<.001,
        "total_impulse_momentum_conserved":max(abs(r["total_momentum_relative_drift"]) for r in result["impulses"])<.001,
        "phase_work_balance":max(r["energy_balance_error"] for r in result["phase_impulses"])<1e-10,
        "uncoupled_form_spreads":result["uncoupled_control"]["final_central_fraction"]<.01,
        "strong_impulse_energy_conservation":max(r["energy_drift"] for r in result["strong_impulses"])<.001,
        "phase_zero_opens_pair":all(r["late_separation_rate"]>.4 and r["final_pi_plateau_width"]>30
            and r["final_plateau_center_error"]<.2
            for r in result["strong_impulses"] if r["phase"]==0),
        "opposite_phases_retain_core":all(r["final_central_energy_fraction"]>.95
            for r in result["strong_impulses"] if r["phase"]!=0),
    }
    convergent=sorted([r for r in result["trajectories"] if r["requested_velocity"]==.6],key=lambda r:-r["dx"])
    errors=[r["final_field_relative_l2"] for r in convergent]
    result["grid_convergence"]=dict(dx=[r["dx"] for r in convergent],field_errors=errors,
        observed_orders=[float(np.log2(errors[i]/errors[i+1])) for i in range(len(errors)-1)])
    checks["second_order_grid_convergence"]=min(result["grid_convergence"]["observed_orders"])>1.8
    after=manifest()
    checks["sources_unchanged_during_run"]=before==after
    checks={name:bool(value) for name,value in checks.items()}
    result["checks"]=checks
    result["elapsed_seconds"]=time.monotonic()-started
    result["passed"]=all(checks.values())
    plots(result,example,(bound,free),strong_examples)
    (OUT/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(dict(passed=result["passed"],checks=checks,elapsed=result["elapsed_seconds"]),indent=2),flush=True)
    if not result["passed"]: raise SystemExit(1)


if __name__=="__main__":
    main()

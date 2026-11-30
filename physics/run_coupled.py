"""Local common return, 3D phase encounter and accounted outgoing waves."""
import json
from pathlib import Path
import time

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

from .coupled_returns import CoupledReturns,phase_addresses,pair_preparation,collision_observation
from .continuum_geometry import recurrent_orbit
from .coupled_checks import verify as verify_controls
from .coupled_symbolic import verify as verify_symbolic

OUT=Path(__file__).resolve().parents[1]/'checks/evidence/coupled'


def clock(trace,start=140,signal='center_phase'):
    selected=[r for r in trace if r['time']>=start]
    crossings=[]
    for a,b in zip(selected,selected[1:]):
        if a[signal]<=0<b[signal]:
            crossings.append(a['time']-a[signal]*(b['time']-a['time'])/(b[signal]-a[signal]))
    intervals=np.diff(crossings)
    return dict(returns=len(crossings),period=float(np.mean(intervals)) if len(intervals) else None,
                relative_interval_spread=float(np.std(intervals)/np.mean(intervals)) if len(intervals) else None)


def encounter_window(case,start=90,end=120):
    """Compare both phases over the same observation interval."""
    selected=[r for r in case['trace'] if start<=r['time']<=end]
    if len(selected)<2 or case['duration']<end:
        raise ValueError('Encounter control does not cover its observation window')
    return dict(start=start,end=end,
                ball_fraction=float(np.mean([r['central_ball_fraction'] for r in selected])),
                centroid_gap_slope=float(np.polyfit([r['time'] for r in selected],
                    [r['half_energy_centroid_gap'] for r in selected],1)[0]))


def run_case(*,phase=0,velocity=.1,radius=32,dt=.06,duration=220.02,single=False):
    domain=recurrent_orbit((1009,)*3,radius)
    model=CoupledReturns(domain,coupling=.04,absorber_width=6)
    state=pair_preparation(model,amplitude=4,width=3,separation=14,velocity=velocity,relative_phase=phase)
    if single:
        x=phase_addresses(domain)
        packet=4*np.exp(-np.sum((x-np.array([-7,0,0]))**2,axis=1)/9)
        packet[domain.boundary]=0
        state.phase=packet
        state.momentum=velocity*2*(x[:,0]+7)*packet/9
    initial=model.energy(state)
    core=domain.arrivals<=20
    first_core=float(np.sum(model.density(state)[core]))
    previous_flux=np.array(model.flux(state,core));integral=np.zeros(2)
    trace=[]
    steps=round(duration/dt);stride=round(.6/dt)
    for n in range(steps+1):
        if n%stride==0 or n==steps:
            row=collision_observation(model,state,core_depth=20)
            row.update(time=n*dt,net_phase_wave=float(integral[0]),net_delay_wave=float(integral[1]))
            trace.append(row)
        if n<steps:
            model.step(state,dt)
            new_flux=np.array(model.flux(state,core))
            integral+=dt*(previous_flux+new_flux)/2
            previous_flux=new_flux
    energy_error=max(abs((r['energy']+r['escaped'])/initial-1) for r in trace)
    balance=abs(first_core-trace[-1]['core_energy']-float(np.sum(integral)))/initial
    late=[r for r in trace if r['time']>=min(140,.75*duration)]
    report=dict(phase=phase,velocity=velocity,radius=radius,dt=dt,duration=steps*dt,single=single,
                initial_energy=initial,trace=trace,energy_relative_error=energy_error,
                integrated_core_flux_relative_error=balance,common_clock=clock(trace),
                outgoing_clocks=[clock(trace,signal=side+'_core_signal') for side in ('left','right')],
                late_ball_fraction=float(np.mean([r['central_ball_fraction'] for r in late])),
                late_ball_initial_energy_fraction=float(np.mean([r['central_ball_energy'] for r in late])/initial),
                late_outgoing_core_initial_fractions=[float(np.mean([r[side+'_core_energy'] for r in late])/initial) for side in ('left','right')],
                late_centroid_gap_slope=float(np.polyfit([r['time'] for r in late],[r['half_energy_centroid_gap'] for r in late],1)[0]))
    print('case',phase,velocity,radius,dt,'ball',round(report['late_ball_fraction'],4),
          'gap slope',round(report['late_centroid_gap_slope'],5),'energy error',round(energy_error,6),flush=True)
    return report


def verify():
    started=time.monotonic();OUT.mkdir(parents=True,exist_ok=True)
    symbolic=verify_symbolic();controls=verify_controls()
    primary=[run_case(phase=p) for p in (0,np.pi)]
    isolated=run_case(single=True)
    refined=[run_case(phase=p,dt=.03,duration=220.02 if p==0 else 120) for p in (0,np.pi)]
    wider=[run_case(phase=p,radius=36,duration=220.02 if p==0 else 120) for p in (0,np.pi)]
    faster=[run_case(phase=p,velocity=.16,duration=120) for p in (0,np.pi)]
    cases=primary+[isolated]+refined+wider+faster
    matches=[]
    for base,fine in zip(primary,refined,strict=True):
        reference=min(base['trace'],key=lambda r:abs(r['time']-fine['duration']))
        final=fine['trace'][-1]
        matches.append(dict(phase=base['phase'],time=fine['duration'],ball_fraction_difference=abs(reference['central_ball_fraction']-final['central_ball_fraction']),
                            core_energy_relative_difference=abs(reference['core_energy']-final['core_energy'])/base['initial_energy']))
    extra_radiation=sum(primary[0]['trace'][-1][key]-2*isolated['trace'][-1][key] for key in ('net_phase_wave','net_delay_wave'))
    encounter_controls={name:[encounter_window(case) for case in pair]
                        for name,pair in (('refined',refined),('wider',wider),('faster',faster))}
    checks=dict(controls['checks'])
    checks.update({
        'same_phase_compact_shared_period':primary[0]['late_ball_fraction']>.5 and primary[0]['late_ball_initial_energy_fraction']>.35 and primary[0]['common_clock']['returns']>=6
            and primary[0]['common_clock']['relative_interval_spread']<.1,
        'opposite_phase_rebounds':primary[1]['late_ball_fraction']<.1 and primary[1]['late_centroid_gap_slope']>.01
            and min(primary[1]['late_outgoing_core_initial_fractions'])>.2
            and all(c['returns']>=6 and c['relative_interval_spread']<.15 for c in primary[1]['outgoing_clocks']),
        'isolated_preparation_retains_energy':isolated['trace'][-1]['core_energy']/isolated['initial_energy']>.7,
        'capture_has_excess_outgoing_wave':extra_radiation>0,
        'energy_includes_open_boundary_ledger':max(c['energy_relative_error'] for c in cases)<.005,
        'outgoing_wave_matches_core_energy':max(c['integrated_core_flux_relative_error'] for c in cases)<.005,
        'refinement_preserves_late_capture':refined[0]['late_ball_initial_energy_fraction']>.35 and refined[0]['common_clock']['returns']>=6
            and abs(refined[0]['common_clock']['period']/primary[0]['common_clock']['period']-1)<.05
            and refined[0]['common_clock']['relative_interval_spread']<.1,
        'refinement_matches_equal_time_observations':max(m['core_energy_relative_difference'] for m in matches)<.03
            and max(m['ball_fraction_difference'] for m in matches)<.05,
        'larger_domain_preserves_late_capture':wider[0]['late_ball_initial_energy_fraction']>.35 and wider[0]['common_clock']['returns']>=6
            and abs(wider[0]['common_clock']['period']/primary[0]['common_clock']['period']-1)<.05
            and wider[0]['common_clock']['relative_interval_spread']<.1,
        'early_phase_contrast_in_controls':all(pair[0]['ball_fraction']>2*pair[1]['ball_fraction']
            and pair[1]['centroid_gap_slope']>.01 for pair in encounter_controls.values()),
    })
    report=dict(passed=all(checks.values()),checks=checks,symbolic=symbolic,controls=controls,
                primary=primary,isolated=isolated,refined=refined,wider=wider,faster=faster,
                refinement_comparison=matches,encounter_controls=encounter_controls,
                excess_net_radiation_over_two_isolated=extra_radiation,
                elapsed_seconds=time.monotonic()-started,
                scope=dict(three_independent_returns_are_input=True,constitutive_lapse='exp(-g*u)',delay_kinetic_mass='identity',
                    cone='Two local contacts per fixed split step; not a finite-front theorem for the continuum graph ODE',
                    inverse_square='Weak-field shell-mean gradient of the same stationary Green operator',
                    encounter='Finite observation window for prepared 3D oscillon packets; no phase-conditioned event rule',
                    topology_creation_derived=False,all_physical_laws_derived_from_four_labels=False))
    plot(report)
    (OUT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    if not report['passed']:raise AssertionError([k for k,v in checks.items() if not v])


def plot(report):
    fig,axes=plt.subplots(2,2,figsize=(11,8),layout='constrained')
    for case,label in zip(report['primary'],('phase 0','phase pi'),strict=True):
        rows=case['trace'];t=[r['time'] for r in rows]
        axes[0,0].plot(t,[r['half_energy_centroid_gap'] for r in rows],label=label)
        axes[0,1].plot(t,[r['central_ball_fraction'] for r in rows],label=label)
        axes[1,0].plot(t,[r['net_phase_wave']+r['net_delay_wave'] for r in rows],label=label)
    rows=report['primary'][0]['trace']
    axes[1,1].plot([r['time'] for r in rows],[r['center_phase'] for r in rows])
    for ax,title,ylabel in zip(axes.flat,('Energy centroid gap','Compact central participation','Net outward wave','Shared central return'),
                              ('Half-space centroid gap','Energy fraction in return ball R<=6','Integrated energy current','Central phase'),strict=True):
        ax.set(title=title,xlabel='Return time units',ylabel=ylabel);ax.grid(alpha=.2)
    for ax in (axes[0,0],axes[0,1],axes[1,0]):ax.legend()
    for suffix in ('pdf','png'):fig.savefig(OUT/f'coupled-returns.{suffix}',dpi=160)
    plt.close(fig)


if __name__=='__main__':verify()

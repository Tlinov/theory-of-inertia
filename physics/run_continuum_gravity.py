"""Four-contact geometry and self-consistent moving two/three-period trials."""
import json
from pathlib import Path
import time

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import curve_fit

from .continuum_geometry import (contact_return_orbit,contact_algebra,dimension_observation,
                              solve_delay,flux_observation,propagate_return_wave,contact_metric)
from .continuum_particle_checks import verify as verify_controls,symbolic
from .continuum_particles import ReturnParticles,run
from .retained_period import RetainedPeriod

OUT=Path(__file__).resolve().parents[1]/'checks/evidence/contact-gravity'
PERIOD=RetainedPeriod.from_frequency(.6)


def geometry():
    domain=contact_return_orbit(32)
    field,residual=solve_delay(domain)
    growth=dimension_observation(domain)
    flux=flux_observation(domain,field)
    labels=domain.phase_states.copy()
    labels[labels>1009//2]-=1009
    wave=propagate_return_wave(contact_return_orbit(8),1500,impulse=True,abel=.98)
    return dict(algebra=contact_algebra(),states=len(labels),root_ports=int(domain.adjacency[0].count_nonzero()),
                conservation_error=int(np.max(abs(labels.sum(axis=1)))),
                inventory_capacity=64,minimum_inventory=int(np.min(64+labels)),
                signed_distance_error=int(np.max(abs(np.sum(abs(labels),axis=1)//2-domain.arrivals))),
                stationary_residual=residual,metric=contact_metric(domain).tolist(),wave=wave,**growth,**flux)


def released_scaling(radius,separations):
    domain=contact_return_orbit(radius)
    records=[]
    coupling=.12
    for separation in separations:
        positions=np.array([[-separation/2,0,0],[separation/2,0,0]])
        pair=ReturnParticles(domain,[PERIOD]*2,coupling=coupling)
        state=pair.initial(positions)
        single=ReturnParticles(domain,[PERIOD],coupling=coupling)
        isolated=single.initial(positions[:1])
        initial_distance=float(pair.distances(state)[0,1])
        initial_pair_q=pair.particle_quantities(state.position,state.momentum,state.delay)
        own_q=single.particle_quantities(isolated.position,isolated.momentum,isolated.delay)
        # Finite difference of the clock multiplier in the same frozen field.
        # The released run below independently measures phase and momentum.
        external=state.delay-isolated.delay
        delta=1e-3
        clock_gradient=[]
        for axis in range(pair.metric.shape[0]):
            read=[]
            for sign in (-1,1):
                location=positions[:1].copy();location[0,axis]+=sign*delta
                ids,weights,_=single.shape.at(location)
                read.append(float(1-coupling*np.sum(weights*external[ids])))
            clock_gradient.append((read[1]-read[0])/(2*delta))
        for _ in range(10):pair.step(state,.12);single.step(isolated,.12)
        force=(state.momentum[0]-isolated.momentum[0])/1.2
        observed_clock=(state.phase[0]/(PERIOD.frequency*state.kinematic_time[0])-
                        isolated.phase[0]/(PERIOD.frequency*isolated.kinematic_time[0]))
        predicted_force=-PERIOD.energy*np.array(clock_gradient)
        acceleration=2*(state.position[0]-isolated.position[0])/1.2**2
        expected_acceleration=(initial_pair_q['lapse'][0]*(pair.metric@predicted_force)+
            (initial_pair_q['lapse'][0]-own_q['lapse'][0])*(pair.metric@own_q['force'][0]))/PERIOD.energy
        item=dict(separation_returns=separation,distance=initial_distance,
                  radial_force=float(force[0]*np.sqrt(2)),clock_shift=float(observed_clock),
                  momentum_change=state.momentum[0].tolist(),isolated_momentum_change=isolated.momentum[0].tolist(),
                  final_distance=float(pair.distances(state)[0,1]),
                  measured_force=force.tolist(),clock_gradient_force=predicted_force.tolist(),
                  clock_gradient_force_relative_error=float(np.linalg.norm(force-predicted_force)/np.linalg.norm(predicted_force)),
                  measured_mutual_acceleration=acceleration.tolist(),clock_gradient_acceleration=expected_acceleration.tolist(),
                  clock_gradient_acceleration_relative_error=float(np.linalg.norm(acceleration-expected_acceleration)/np.linalg.norm(expected_acceleration)),
                  initial_self_force=own_q['force'][0].tolist(),
                  initial_total_force=initial_pair_q['force'][0].tolist())
        records.append(item)
        print('released pair',radius,separation,'force',item['radial_force'],'clock',item['clock_shift'],flush=True)
    distance=np.array([r['distance'] for r in records]);force=np.array([r['radial_force'] for r in records])
    slowing=-np.array([r['clock_shift'] for r in records])
    force_exponent=float(-np.polyfit(np.log(distance),np.log(force),1)[0])
    determinant=float(np.linalg.det(contact_metric(domain)))
    coefficient=coupling**2/(4*np.pi*np.sqrt(determinant))
    # Both coefficients are fixed by the kinetic metric, energy and coupling.
    # Only the grounded finite-domain constant is fitted for the clock shift.
    predicted_force=coefficient*PERIOD.energy**2/distance**2
    clock_amplitude=coefficient*PERIOD.energy
    offset=float(np.mean(slowing-clock_amplitude/distance))
    residual=float(np.max(abs(slowing-(clock_amplitude/distance+offset)))/np.max(slowing))
    free_clock_fit=None
    if len(records)>=4:
        fitted,_=curve_fit(lambda x,a,b,p:a/x**p+b,distance,slowing,p0=(clock_amplitude,offset,1))
        free_clock_fit=dict(amplitude=float(fitted[0]),boundary_offset=float(fitted[1]),exponent=float(fitted[2]))
    return dict(radius=radius,states=len(domain.arrivals),coupling=coupling,records=records,
                force_exponent=force_exponent,
                predicted_force_coefficient=coefficient*PERIOD.energy**2,
                maximum_inverse_square_relative_error=float(np.max(abs(force/predicted_force-1))),
                predicted_clock_coefficient=clock_amplitude,finite_boundary_clock_offset=offset,
                inverse_distance_clock_relative_residual=residual,free_clock_fit=free_clock_fit)


def dynamic_case(domain,positions,*,dt=.12,phases=None,duration=48):
    model=ReturnParticles(domain,[PERIOD]*len(positions),coupling=.4)
    state=model.initial(positions,phases=phases)
    report=run(model,state,duration,dt=dt)
    report.update(radius=int(max(domain.arrivals)),period_energy=PERIOD.energy,
                  period_action=PERIOD.action,coupling=model.g,positions=positions)
    return report


def moving_periods():
    domain=contact_return_orbit(36)
    pair_positions=[[-6,0,0],[6,0,0]]
    triple_positions=[[8,-4,-4],[-4,8,-4],[-4,-4,8]]
    pair=dynamic_case(domain,pair_positions)
    triple=dynamic_case(domain,triple_positions)
    singles=[dynamic_case(domain,[positions[0]]) for positions in (pair_positions,triple_positions)]
    refined=dynamic_case(domain,pair_positions,dt=.06)
    refined_isolated=dynamic_case(domain,[pair_positions[0]],dt=.06)
    phase_shift=dynamic_case(domain,triple_positions,phases=[0,np.pi/2,np.pi])
    wider=dynamic_case(contact_return_orbit(48),pair_positions)
    self_forces=[]
    for shift in (0,.25,.5):
        m=ReturnParticles(domain,[PERIOD],coupling=.4)
        st=m.initial([[shift,0,0]])
        q=m.particle_quantities(st.position,st.momentum,st.delay)
        self_forces.append(dict(fractional_shift=shift,force=q['force'][0].tolist(),lapse=float(q['lapse'][0])))
    return dict(pair=pair,triple=triple,isolated=singles,refined=refined,refined_isolated=refined_isolated,
                phase_shift=phase_shift,wider=wider,self_forces=self_forces)


def verify():
    started=time.monotonic();OUT.mkdir(parents=True,exist_ok=True)
    algebra=symbolic();controls=verify_controls();network=geometry()
    scaling_small=released_scaling(48,(12,20,28))
    scaling=released_scaling(64,(12,16,20,24,28))
    common_separations={r['separation_returns'] for r in scaling_small['records']}
    common=[r for r in scaling['records'] if r['separation_returns'] in common_separations]
    common_exponent=float(-np.polyfit(np.log([r['distance'] for r in common]),
                                     np.log([r['radial_force'] for r in common]),1)[0])
    dynamics=moving_periods()
    pair,triple=dynamics['pair'],dynamics['triple']
    pair_iso,triple_iso=dynamics['isolated']
    phase_difference=max(np.max(abs(np.array(a['positions'])-b['positions'])) for a,b in
                         zip(triple['trace'],dynamics['phase_shift']['trace'],strict=True))
    final=pair['trace'][-1]
    refinement=float(np.max(abs(np.array(final['positions'])-dynamics['refined']['trace'][-1]['positions'])))
    wider_difference=abs(final['distances'][0][1]-dynamics['wider']['trace'][-1]['distances'][0][1])
    mutual_clock=pair['clocks'][0]['mean_lapse_from_returns']-pair_iso['clocks'][0]['mean_lapse_from_returns']
    refined_mutual_clock=dynamics['refined']['clocks'][0]['mean_lapse_from_returns']-dynamics['refined_isolated']['clocks'][0]['mean_lapse_from_returns']
    cases=[pair,triple,*dynamics['isolated'],dynamics['refined'],dynamics['refined_isolated'],dynamics['phase_shift'],dynamics['wider']]
    checks=dict(controls['checks'])
    checks.update({
        'four_contact_exact_rank':network['algebra']['free_rank']==network['algebra']['quotient_rank']==3,
        'closure_restrictions_preserved':network['algebra']['closed_path_rank']==2 and network['algebra']['fixed_population_closed_path_rank']==1,
        'contact_orbit_has_cubic_growth':network['polynomial_growth_dimension']==3 and network['root_ports']==12,
        'conservative_inventory_and_distance':network['conservation_error']==network['signed_distance_error']==0 and network['minimum_inventory']>=0,
        'exact_contact_shells':all(v==10*r*r+2 for r,v in enumerate(network['shells']) if r),
        'exact_contact_cuts':all(c['channels']==12*(3*c['radius']**2+3*c['radius']+1) for c in network['cuts']),
        'contact_inverse_square_flux':network['max_flux_balance_error']<1e-8 and abs(network['measured_gradient_decay_exponent']-2)<.01,
        'retarded_contact_response':network['wave']['outside_causal_cone_max']==0 and network['wave']['retarded_sum_resolvent_error']<1e-10,
        'moving_pair_attracts':final['distances'][0][1]<pair['trace'][0]['distances'][0][1]-.5,
        'three_periods_attract':max(triple['trace'][-1]['distances'][0][1:])<triple['trace'][0]['distances'][0][1]-.5,
        'complete_returns_slow_relative_to_isolated':all(len(case['clocks'][0]['returns'])>=4 and
            case['clocks'][0]['mean_lapse_from_returns']<alone['clocks'][0]['mean_lapse_from_returns'] for case,alone in ((pair,pair_iso),(triple,triple_iso))),
        'phase_independent_retained_channel':phase_difference<1e-12,
        'live_energy_and_clock_sector':max(c['relative_energy_error'] for c in cases)<1e-5 and min(c['minimum_lapse'] for c in cases)>.9,
        'live_timestep_refinement':refinement<.001,
        'mutual_clock_timestep_refinement':abs(mutual_clock-refined_mutual_clock)<1e-5,
        'live_domain_control':wider_difference<.08,
        'measured_forces_positive':all(r['radial_force']>0 for r in scaling['records']),
        'measured_clock_shifts_negative':all(r['clock_shift']<0 for r in scaling['records']),
        'predicted_inverse_square_coefficient':scaling['maximum_inverse_square_relative_error']<.08,
        'force_exponent_converges_with_domain':abs(scaling['force_exponent']-2)<.13 and abs(common_exponent-2)<abs(scaling_small['force_exponent']-2),
        'predicted_inverse_distance_clock_coefficient':scaling['inverse_distance_clock_relative_residual']<.01,
        'clock_gradient_matches_momentum_change':max(r['clock_gradient_force_relative_error'] for r in scaling['records'])<.005,
        'clock_gradient_matches_acceleration':max(r['clock_gradient_acceleration_relative_error'] for r in scaling['records'])<.005,
    })
    report=dict(passed=all(checks.values()),checks={k:bool(v) for k,v in checks.items()},symbolic=algebra,controls=controls,
                geometry=network,scaling=scaling,smaller_domain_scaling=scaling_small,dynamics=dynamics,
                domain_exponent_comparison=dict(separations=sorted(common_separations),
                    smaller=scaling_small['force_exponent'],larger=common_exponent),
                phase_position_difference=float(phase_difference),refinement_position_difference=refinement,
                mutual_clock_refinement_difference=abs(mutual_clock-refined_mutual_clock),
                larger_domain_final_separation_difference=wider_difference,elapsed_seconds=time.monotonic()-started,
                scope=dict(geometry='Reachable inventories of open contact participations under all conservative pair exchanges',
                    closed_single_path_has_additional_constraints=True,physical_space_identification_is_assumption=True,
                    constitutive_coupling='H=sum (1-g*S(X)*u)*sqrt(E(I)^2+P*C*P)+p_u^2/2+kappa*u*L*u/2',
                    particle_shape='Finite compact collective-body approximation; not microscopic internal propagation',
                    continuum_causal_speed_proved=False,stationary_solve='Initial preparation only',
                    inverse_power_scope='Bulk weak-field asymptotics; finite grounded boundary and source width are measured'))
    (OUT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    plot(report)
    if not report['passed']:raise AssertionError([name for name,passed in checks.items() if not passed])


def plot(report):
    fig,axes=plt.subplots(2,2,figsize=(11,8),layout='constrained')
    scale=report['scaling'];rows=scale['records'];r=np.array([p['distance'] for p in rows])
    axes[0,0].loglog(r,[p['radial_force'] for p in rows],'o-',label='measured momentum change')
    axes[0,0].loglog(r,scale['predicted_force_coefficient']/r**2,'--',label='derived coefficient / r^2')
    axes[0,1].plot(1/r,[-p['clock_shift'] for p in rows],'o',label='measured phase rate')
    axes[0,1].plot(1/r,scale['predicted_clock_coefficient']/r+scale['finite_boundary_clock_offset'],'--',label='derived coefficient / r + boundary offset')
    for name in ('pair','triple'):
        case=report['dynamics'][name];trace=case['trace'];t=[x['time'] for x in trace]
        axes[1,0].plot(t,[x['distances'][0][1] for x in trace],label=name)
        axes[1,1].plot(t,[(x['phases'][0]-.6*x['kinematic_times'][0])/(2*np.pi) for x in trace],label=name)
    for ax,title,xlabel,ylabel in zip(axes.flat,('Released-period force','Mutual clock slowing','Live separations','Accumulated clock delay'),
            ('Propagation distance r','1/r','Return time','Return time'),('Force','Relative clock shift','Distance','Return deficit'),strict=True):
        ax.set(title=title,xlabel=xlabel,ylabel=ylabel);ax.grid(alpha=.2);ax.legend()
    for suffix in ('pdf','png'):fig.savefig(OUT/f'contact-gravity.{suffix}',dpi=160)
    plt.close(fig)


if __name__=='__main__':verify()

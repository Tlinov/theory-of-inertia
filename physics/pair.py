"""Two-core force and clock experiment, using the unchanged local field step."""

import numpy as np
from scipy.interpolate import CubicSpline

from .phase_field import Grid,breather,density,gradient,returns,step


def observe_half(x,phi,rate,dx,left):
    half=x<0 if left else x>=0
    weight=(phi**2+rate**2)[half]
    positions=x[half]
    center=float(np.dot(positions,weight)/weight.sum())
    energy=float(np.sum(density(phi,rate,dx)[half])*dx)
    momentum=float(-np.sum((rate*gradient(phi,dx))[half])*dx)
    return center,float(np.interp(center,x,phi)),energy,momentum


def pair_evolve(distance,relative_phase,omega=.6,dx=.04,duration=64.,
                isolated=False,record=False):
    grid=Grid(half_width=80,dx=dx)
    x=grid.x;dt=.2*dx
    phi,rate,_=breather(x,0,omega,center=-distance/2)
    if not isolated:
        p,r,_=breather(x,0,omega,phase=relative_phase,center=distance/2)
        phi+=p;rate+=r
    rows=[];fields=[]
    mid=int(np.argmin(abs(x)))
    count=round(duration/dt)
    for i in range(count+1):
        if i%5==0 or i==count:
            lc,lp,le,lm=observe_half(x,phi,rate,dx,True)
            if isolated:
                rc=rp=re=rm=0.
            else:
                rc,rp,re,rm=observe_half(x,phi,rate,dx,False)
            q=gradient(phi,dx)[mid]
            stress=.5*rate[mid]**2+.5*q*q-(1-np.cos(phi[mid]))
            rows.append(dict(time=i*dt,left_center=lc,right_center=rc,
                left_phase=lp,right_phase=rp,left_energy=le,right_energy=re,
                left_momentum=lm,right_momentum=rm,mid_force=-stress,
                energy=float(np.sum(density(phi,rate,dx))*dx)))
            if record: fields.append(phi.copy())
        if i<count: phi,rate=step(phi,rate,dx,dt)
    data={key:np.array([r[key] for r in rows]) for key in rows[0]}
    if record: data["field"]=np.array(fields)
    return data,grid


def clock(data,side="left",start=4.,end=60.):
    times,indices,fractions=returns(data["time"],data[f"{side}_phase"],start)
    selected=times<=end
    times,indices,fractions=times[selected],indices[selected],fractions[selected]
    if len(times)<3: raise ValueError("Fewer than three unmerged signed returns")
    locations=data[f"{side}_center"][indices]+fractions*(
        data[f"{side}_center"][indices+1]-data[f"{side}_center"][indices])
    trajectory=CubicSpline(times,locations)
    velocities=trajectory.derivative()
    proper=[]
    for begin,finish in zip(times[:-1],times[1:]):
        points=np.linspace(begin,finish,101)
        speed=velocities(points)
        if np.max(abs(speed))>=1: raise ValueError("Core tracking failed: apparent superluminal trajectory")
        proper.append(float(np.trapezoid(np.sqrt(1-speed**2),points)))
    fit=np.polyfit(times,locations,2)
    return dict(period=float(np.mean(np.diff(times))),proper_period=float(np.mean(proper)),
        periods=np.diff(times).tolist(),proper_periods=proper,
        return_times=times.tolist(),return_centers=locations.tolist(),
        fitted_acceleration=float(2*fit[0]),
        mean_velocity=float((locations[-1]-locations[0])/(times[-1]-times[0])))


def interval_average(time,values,end):
    chosen=time<end
    ts=np.r_[time[chosen],end]
    vs=np.r_[values[chosen],np.interp(end,time,values)]
    return float(np.trapezoid(vs,ts)/end)


def tail_force(distance,phase,omega):
    eta=np.sqrt(1-omega**2)
    return 64*eta**4/omega**2*np.exp(-eta*distance)*np.cos(phase)


def summarize_pair(data,baseline,matched,distance,phase,omega,dx):
    T=2*np.pi/omega
    E0=16*np.sqrt(1-omega**2)
    eta=np.sqrt(1-omega**2)
    force=interval_average(data["time"],data["mid_force"],T)
    actual_dp=float(np.interp(T,data["time"],data["left_momentum"])-data["left_momentum"][0])
    clocks=clock(data)
    control=clock(baseline)
    energy_control=clock(matched)
    measured_shift=control["proper_period"]/clocks["proper_period"]-1
    matched_shift=energy_control["proper_period"]/clocks["proper_period"]-1
    potential_from_force=-force/(E0*eta)
    clock_start,clock_end=clocks["return_times"][0],clocks["return_times"][-1]
    selected=(data["time"]>=clock_start)&(data["time"]<=clock_end)
    distance_series=data["right_center"]-data["left_center"]
    potential_series=potential_from_force*np.exp(-eta*(distance_series-distance))
    potential_mean=float(np.trapezoid(potential_series[selected],data["time"][selected])/
                         (data["time"][selected][-1]-data["time"][selected][0]))
    return dict(distance=distance,relative_phase=phase,omega=omega,dx=dx,
        energy_reference_definition="Isolated total energy = half the initial pair total energy; internal canonical action is not matched",
        initial_energy=float(data["energy"][0]),initial_excess_energy=float(data["energy"][0]-2*E0),
        initial_total_momentum=float(data["left_momentum"][0]+data["right_momentum"][0]),
        average_force_first_period=force,predicted_tail_force=tail_force(distance,phase,omega),
        momentum_change_per_period=actual_dp/T,
        force_balance_absolute_error=abs(actual_dp/T-force),
        clock=clocks,right_clock=clock(data,"right"),isolated_clock=control,energy_matched_clock=energy_control,
        clock_fractional_shift=measured_shift,energy_matched_clock_shift=matched_shift,
        kinetic_clock_correction=clocks["proper_period"]/clocks["period"]-1,
        force_potential_per_mass=potential_from_force,
        force_potential_mean_over_clock=potential_mean,
        clock_force_potential_mismatch=measured_shift-potential_from_force,
        energy_matched_potential_mismatch=matched_shift-potential_from_force,
        energy_matched_potential_mean_mismatch=matched_shift-potential_mean,
        final_separation=float(data["right_center"][-1]-data["left_center"][-1]),
        energy_drift=float(np.max(abs(data["energy"]-data["energy"][0]))/data["energy"][0]))

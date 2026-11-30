"""Phase-sensitive energy exchange and breakup under a specified local impulse."""

import numpy as np

from .phase_field import Grid,breather,gradient,measure,simulate


def phase_impulses(omega=0.6,strength=0.1,dx=0.02):
    grid=Grid(dx=dx)
    shape=1/np.cosh(np.sqrt(1-omega**2)*grid.x)
    rows=[]
    for phase in np.linspace(0,2*np.pi,17):
        phi,rate,_=breather(grid.x,0,omega,phase=phase)
        before=measure(grid.x,phi,rate,dx)
        after=measure(grid.x,phi,rate+strength*shape,dx)
        predicted=np.sum(strength*shape*rate+0.5*strength**2*shape**2)*dx
        predicted_p=-strength*np.sum(shape*gradient(phi,dx))*dx
        rows.append(dict(phase=float(phase),energy_transfer=after["energy"]-before["energy"],
            predicted_energy_transfer=float(predicted),
            momentum_transfer=after["momentum"]-before["momentum"],
            predicted_momentum_transfer=float(predicted_p),
            energy_balance_error=abs(after["energy"]-before["energy"]-predicted)))
    return rows


def strong_impulse(phase,dx=0.04,duration=64.0):
    grid=Grid(dx=dx)
    phi,rate,_=breather(grid.x,0,0.6,phase=phase)
    rate=rate+0.5/np.cosh(0.8*grid.x)
    data=simulate(grid,phi,rate,duration,record_field=True)
    # A separated kink/antikink encloses a +/-2pi plateau. Bound breathing
    # profiles may cross pi too; separation must grow persistently at late times.
    widths=[]
    middle=int(np.argmin(np.abs(grid.x)))
    for field in data["field"]:
        above=np.abs(field)>np.pi
        if not above[middle]:
            widths.append(0.)
            continue
        # Only the connected phase domain containing the center counts. Two
        # separated radiation packets cannot masquerade as an enclosed plateau.
        left_fail=np.flatnonzero(~above[:middle+1])
        right_fail=np.flatnonzero(~above[middle:])
        left=int(left_fail[-1]+1) if len(left_fail) else 0
        right=int(middle+right_fail[0]-1) if len(right_fail) else len(field)-1
        widths.append(float(grid.x[right]-grid.x[left]))
    widths=np.asarray(widths)
    late=data["time"]>=40
    separation_rate=float(np.polyfit(data["time"][late],widths[late],1)[0])
    row=dict(phase=phase,dx=dx,dt=.2*dx,duration=duration,
        impulse_strength=.5,initial_energy=float(data["energy"][0]),
        final_energy=float(data["energy"][-1]),pair_energy_lower_bound=16.,
        energy_drift=float(np.max(np.abs(data["energy"]-data["energy"][0]))/data["energy"][0]),
        final_central_energy_fraction=float(data["core_fraction"][-1]),
        final_pi_plateau_width=float(widths[-1]),late_separation_rate=separation_rate,
        final_plateau_center_error=abs(abs(float(data["final_phi"][middle]))-2*np.pi),
        final_center_phase=float(np.interp(0,grid.x,data["final_phi"])))
    # Plotting/downstream diagnostics get actual states, not a fitted trajectory.
    data["plateau_width"]=widths
    return row,data,grid

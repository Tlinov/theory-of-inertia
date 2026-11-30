"""A causal collision retains both center transport and relative return work."""
from .return_geometry import contact_return_orbit
from .return_particles import DirectReturnParticles as ReturnParticles,run


def collective_experiment(*,order='fifo',folded=True):
    graph=contact_return_orbit(8)
    placements={name:graph.locate(address) for name,address in
        {'A':(-1,1,0,0),'B':(1,-1,0,0),'D':(0,-2,2,0),'C':(0,0,-7,7)}.items()}
    program=[('A',(1,0)),('B',(0,1)),('A',(1,0)),('A',(1,0))]
    world=ReturnParticles(graph,placements,reference_returns=32,
        cores={'A':8,'B':8,'D':64,'C':8},field=False,impacts={'D':program},
        order=order,folded=folded)
    result=run(world)
    group=result['collective_work'].get('A+B')
    transfers=[row for row in result['movements'] if 'collective' in row]
    capture=next((row for row in result['meetings'] if row['outcome']=='common_return'),None)
    checks=dict(
        causal_capture_and_clock_replies=group is not None and result['clocks']['completed'],
        moving_parent_retains_both_children=bool(transfers) and result['pair_distances']['A:B']==0,
        whole_work_survives_capture=group is not None and group['retained_work']=='5/8',
        center_and_internal_work_separate=group is not None and
            group['translation_work']=='1/8' and group['internal_work']=='1/2' and group['decomposition_exact'],
        free_parent_work_stays_constant=capture is not None and
            capture['retained_work']['retained_work']==group['retained_work'],
        all_identified_participants_survive=result['participants_conserved'],
        directed_exchange_balance=result['directed_exchange_charge']==[0]*4)
    return dict(checks=checks,result=result)

"""Newtonian mixed-action audit, not a replacement prediction method.

The rational jets expose which effects a joint return must preserve. The
existing validated Newtonian solver is used only as an independent control.
No acceleration or gravity derivation is attributed to this audit.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTROL = ROOT/'experiments/three-body-closure'
sys.path.insert(0, str(CONTROL))


def coefficients(position, masses, order, edges):
    """Exact local Newton coefficients while the three ordered points differ.

    This is ordinary formal-series arithmetic used as a closure oracle.
    A body's current coefficient is shared by all its incident relations.
    """
    q = [[Q(x), Q(0)] for x in position]
    for n in range(order-1):
        acceleration = [Q(0)]*3
        for i, j in edges:
            difference = [(q[j][k] if k < len(q[j]) else Q(0))
                          - (q[i][k] if k < len(q[i]) else Q(0)) for k in range(n+1)]
            assert difference[0] > 0
            inverse = [1/difference[0]]
            for k in range(1, n+1):
                inverse.append(-sum(difference[l]*inverse[k-l] for l in range(1, k+1))/difference[0])
            inverse_square = sum(inverse[k]*inverse[n-k] for k in range(n+1))
            acceleration[i] += masses[j]*inverse_square
            acceleration[j] -= masses[i]*inverse_square
        for i in range(3):
            q[i].append(acceleration[i]/((n+1)*(n+2)))
    return q


def row_at(series, time, derivative=0):
    if derivative:
        return [sum(n*c*time**(n-1) for n,c in enumerate(row) if n) for row in series]
    return [sum(c*time**n for n,c in enumerate(row)) for row in series]


def algebraic_audit(position, masses, order=14):
    edges = ((0,1),(0,2),(1,2))
    joint = coefficients(position,masses,order,edges)
    isolated = [coefficients(position,masses,order,(edge,)) for edge in edges]
    separate = [[Q(position[i])]+[sum(part[i][n] for part in isolated)
                                 for n in range(1,order+1)] for i in range(3)]
    mixed = [[joint[i][n]-separate[i][n] for i in range(3)] for n in range(order+1)]
    for n in range(1,order+1):
        assert sum(masses[i]*joint[i][n] for i in range(3)) == 0
        assert sum(masses[i]*mixed[n][i] for i in range(3)) == 0
    # Independent directional derivative of the complete instantaneous force.
    forces = []
    for i,j in edges:
        a=[Q(0)]*3; distance=position[j]-position[i]
        a[i]=masses[j]/distance**2; a[j]=-masses[i]/distance**2
        forces.append(a)
    total=[sum(a[i] for a in forces) for i in range(3)]
    def tangent(edge, variation):
        i,j=edge; r=position[j]-position[i]; a=[Q(0)]*3
        a[i]=2*masses[j]*(variation[i]-variation[j])/r**3
        a[j]=2*masses[i]*(variation[j]-variation[i])/r**3
        return a
    crossed=[tangent(e,forces[f]) for k,e in enumerate(edges) for f in range(3) if f!=k]
    explicit=[sum(a[i] for a in crossed) for i in range(3)]
    shared=[sum(tangent(e,total)[i]-tangent(e,forces[k])[i] for k,e in enumerate(edges)) for i in range(3)]
    assert explicit == shared == [24*c for c in mixed[4]]
    return dict(position=list(map(str,position)), masses=list(map(str,masses)),
        first_mixed_order=next(n for n,row in enumerate(mixed) if any(row)),
        mixed_derivative_order4=list(map(str,explicit)),
        mixed_coefficients={str(n):list(map(str,row)) for n,row in enumerate(mixed) if any(row)},
        all_mixed_terms_through_order=order, mass_weighted_balance_exact=True,
        shared_context_matches_six_cross_actions=True), joint, separate


def numerical_counterexample(joint, mixed_derivative):
    from flint import arb, ctx
    from threebody.model import ball
    from threebody.validated import ValidatedTaylor
    from threebody.fold import CertificationFailure
    from physics.motion_returns import MotionAction, MotionState, ReachedMotion
    with ctx.workprec(192):
        horizon=Q(1,10)
        position=[[str(x),'0','0'] for x in (0,1,3)]
        control=ValidatedTaylor(['1']*3,position,[['0']*3 for _ in range(3)])
        truth=control.predict([str(horizon)],tolerance='1e-12')[0]
        q=[ball(x) for x in (0,1,3)]; v=[arb(0)]*3
        for i,j in ((0,1),(0,2),(1,2)):
            r0=ball((0,1,3)[j]-(0,1,3)[i]); mu=arb(2)
            factor=(r0**3/(2*mu)).sqrt()
            lo,hi=Q(0),Q(1,4)
            def elapsed(eta):
                return factor*(eta+eta.sin()*eta.cos())
            assert elapsed(ball(hi)).lower()>ball(horizon)
            for _ in range(140):
                mid=(lo+hi)/2; t=elapsed(ball(mid))
                if t.upper()<ball(horizon): lo=mid
                elif t.lower()>ball(horizon): hi=mid
                else: raise CertificationFailure('The independent radial root needs more precision')
            eta=arb(ball((lo+hi)/2),ball((hi-lo)/2))
            displacement=r0*eta.sin()**2/2
            speed=(2*mu/r0).sqrt()*eta.tan()/2
            q[i]+=displacement; q[j]-=displacement
            v[i]+=speed; v[j]-=speed
        def errors(positions,velocities):
            return dict(position_lower=[str(abs(positions[i]-truth.position[i][0]).lower()) for i in range(3)],
                        position_upper=[str(abs(positions[i]-truth.position[i][0]).upper()) for i in range(3)],
                        velocity_lower=[str(abs(velocities[i]-truth.velocity[i][0]).lower()) for i in range(3)],
                        velocity_upper=[str(abs(velocities[i]-truth.velocity[i][0]).upper()) for i in range(3)])
        separate_errors=errors(q,v)
        correction=[Q(x)/24 for x in mixed_derivative]
        corrected_q=[q[i]+ball(correction[i]*horizon**4) for i in range(3)]
        corrected_v=[v[i]+ball(4*correction[i]*horizon**3) for i in range(3)]
        poly_q=list(map(ball,row_at(joint,horizon)))
        poly_v=list(map(ball,row_at(joint,horizon,1)))
        assert abs(q[0]-truth.position[0][0]).lower()>ball('1e-7')
        # Use Newtonian series only to supply test data for the new summary
        # algebra. This reconstruction is explicitly not a first forecast.
        keys=('A.x','B.x','C.x')
        start=MotionState(keys,tuple(map(Q,(0,1,3))),(Q(0),)*3)
        middle=MotionState(keys,tuple(row_at(joint,horizon)),tuple(row_at(joint,horizon,1)))
        end=MotionState(keys,tuple(row_at(joint,2*horizon)),tuple(row_at(joint,2*horizon,1)))
        def resolved(origin,target):
            action=MotionAction(keys,horizon,
                tuple(b-a for a,b in zip(origin.velocity,target.velocity)),
                tuple(b-a-horizon*v for a,b,v in zip(origin.position,target.position,origin.velocity)))
            return ReachedMotion(origin,action)
        first=resolved(start,middle); second=resolved(middle,end)
        assert first.then(second).apply(start)==end
        changed_cut_refused=False
        try: first.apply(middle)
        except ValueError: changed_cut_refused=True
        assert changed_cut_refused
        repeated=first.action.repeated_affine_action(2).apply(start)
        later_control=ValidatedTaylor(['1']*3,position,[['0']*3 for _ in range(3)])
        later=later_control.predict([str(2*horizon)],tolerance='1e-12')[0]
        def later_errors(state):
            return dict(position_upper=[str(abs(ball(state.position[i])-later.position[i][0]).upper()) for i in range(3)],
                        velocity_upper=[str(abs(ball(state.velocity[i])-later.velocity[i][0]).upper()) for i in range(3)])
        wrong_lower=abs(ball(repeated.position[0])-later.position[0][0]).lower()
        assert wrong_lower>ball('1e-4')
        motion=dict(time=str(2*horizon),
            shared_changed_response= later_errors(first.then(second).apply(start)),
            repeated_fixed_moments=later_errors(repeated),
            fixed_repeat_position_error_lower_body_A=str(wrong_lower),
            changed_cut_refuses_cached_effect=changed_cut_refused,
            scope='summary reconstruction from precomputed control jets; no new prediction or speedup')
        return dict(time=str(horizon),control='independent validated Newtonian integration',
            control_steps=control.steps,control_tolerance='1e-12',
            exact_isolated_pair_controls=separate_errors,
            isolated_pairs_plus_first_mixed_term=errors(corrected_q,corrected_v),
            joint_degree14_series_control=errors(poly_q,poly_v),
            motion_return_composition=motion,
            scope='pointwise certified differences at the indicated time; no first-forecast speedup claimed')


def main():
    out=ROOT/'checks/evidence/three-body-bridge';out.mkdir(parents=True,exist_ok=True)
    cases=[((0,1,3),(1,1,1)),((0,1,3),(1,2,5)),
           ((Q(0),Q(1,10),Q(2)),(1,3,2)),((0,2,5),(3,1,7))]
    reports=[]
    for position,masses in cases:
        report,joint,_=algebraic_audit(tuple(map(Q,position)),tuple(map(Q,masses)))
        reports.append(report)
        if len(reports)==1:
            control=numerical_counterexample(joint,report['mixed_derivative_order4'])
    calc=subprocess.run(['/Users/amir/.local/bin/calc','--workspace','checks','eval',
        '--source','models/three-body-mixed-return.maude',
        '--case','separate_is_exact=joint == separate',
        '--case','missing=mixed',
        '--case','shared_context_recovers_all_crosses=mixed == sixCrossed','--brief'],
        cwd=ROOT,capture_output=True,text=True,check=True)
    native=json.loads(calc.stdout)
    assert [c['outcome']['preview']['term']['text'] for c in native['cases']]==[
        'false','vec(-5/27, 1/18, 7/54)','true']
    motion_calc=subprocess.run(['/Users/amir/.local/bin/calc','--workspace','checks','eval',
        '--source','models/motion-returns.maude',
        '--case','transport=apply(transported,state(0,0))',
        '--case','composition=apply(then(first,second),state(7/5,-3/8)) == apply(second,apply(first,state(7/5,-3/8)))',
        '--case','associative=then(then(first,second),third) == then(first,then(second,third))','--brief'],
        cwd=ROOT,capture_output=True,text=True,check=True)
    motion_native=json.loads(motion_calc.stdout)
    assert [c['outcome']['preview']['term']['text'] for c in motion_native['cases']]==[
        'state(1, 0)','true','true']
    source_paths=[Path(__file__),ROOT/'checks/models/three-body-mixed-return.maude',
                  ROOT/'physics/motion_returns.py',ROOT/'checks/models/motion-returns.maude',
                  ROOT/'formal/Distinguishability/MotionReturns.lean',
                  CONTROL/'threebody/validated.py',CONTROL/'threebody/model.py',CONTROL/'threebody/fold.py']
    result=dict(passed=True,solver_created=False,newtonian_gravity_derived_from_periods=False,
        three_body_goal_complete=False,cases=reports,numerical=control,calc=native,motion_calc=motion_native,
        source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in source_paths})
    (out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(exact_mixed_derivative=reports[0]['mixed_derivative_order4'],numerical=control),indent=2))


if __name__=='__main__':main()

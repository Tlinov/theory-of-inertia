"""Test the return-based source coupling inside the live owned-return world.

This measures sources, incoming participations and actual transfers. It does
not identify them with a Newtonian force or substitute a Newtonian integrator.
"""
from fractions import Fraction
from hashlib import sha256
import gzip
import json
from itertools import permutations
from pathlib import Path
import random
import subprocess
from time import perf_counter

from physics.incidence_body import IncidenceBody
from physics.incidence_experiment import distant_trial
from physics.return_geometry import contact_return_orbit
from physics.return_particles import ReturnParticles, run
from physics.incidence_returns import Participation, incidence_roles
from physics.spatial_energy import spatial_reading
from physics.run_incidence import compact_world, manifest
from checks.verify_compiled_returns import normalize

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'checks/evidence/return-source'


def intrinsic_sources():
    rows=[]
    for cores in (1,2,3,4):
        body=IncidenceBody.make('A',cores=cores,folded=True)
        elapsed=0; encounters=[]
        while True:
            returned=body.advance(expose_closed_encounters=True)
            encounters.extend(body.last_closed_encounters)
            elapsed+=1
            if returned=='return':break
        n=len(body.base_word)
        assert elapsed==4*n and len(encounters)==len(set(encounters))==2*n*n
        rows.append(dict(rest_word=n,return_depth=elapsed,closed_named_encounters=len(encounters),
            whole_body_return_rate=str(Fraction(1,elapsed)),
            named_encounter_rate=str(Fraction(len(encounters),elapsed)),
            scope='isolated return; available encounter rate before resource or medium constraints',
            trace_sha256=sha256(repr(encounters).encode()).hexdigest()))
    return rows


def three_body_inputs():
    path=OUT/'three-body-inputs.json'
    if path.exists():return json.loads(path.read_text())
    seed=random.SystemRandom().getrandbits(48)
    rng=random.Random(seed)
    cases=[dict(id='different-masses-and-phases',
        addresses={'A':(-1,1,0,0),'B':(1,-1,0,0),'C':(0,1,-1,0)},
        cores={'A':1,'B':2,'C':1},phases={'A':1,'B':4,'C':6},window=8)]
    graph=contact_return_orbit(3)
    inner=[p for p,d in zip(graph.addresses,graph.shells) if d<=2]
    for k in range(3):
        cases.append(dict(id=f'unseen-{k}',addresses=dict(zip('ABC',rng.sample(inner,3))),
            cores={n:rng.randrange(1,4) for n in 'ABC'},
            phases={n:rng.randrange(8) for n in 'ABC'},window=4))
    data=dict(seed=seed,generated_before_execution=True,cases=cases)
    path.write_text(json.dumps(data,indent=2)+'\n')
    return data


def live_three_body(case):
    graph=contact_return_orbit(3)
    addresses=case['addresses']
    places={name:graph.locate(address) for name,address in addresses.items()}
    reports=[]
    for folded,native in ((False,False),(True,True)):
        world=ReturnParticles(graph,places,source_rule='named_return',field_carriers=16,
            cores=case['cores'],phases=case['phases'],
            reference_returns=case['window'],folded=folded,native=native)
        result=run(world,event_budget=2_000_000)
        assert result['clocks']['completed'] and not result['budget_exhausted']
        assert result['participants_conserved'] and result['directed_exchange_charge']==[0]*4
        assert result['source_emissions']
        reports.append(result)
    assert normalize(reports[0])==normalize(reports[1])
    return dict(input=case,literal_and_compiled_equal=True,
        observer_is_body_C=True,body_count=3,world=compact_world(reports[1]),
        source_emissions=reports[1]['source_emissions'],
        requested_newtonian_trajectory=False)


def contact_balance():
    """Check a necessary exchange condition on actual named port inventories.

    This observer constructs no scattering event and chooses no output port.
    Released owners are selected from the present word, never manufactured.
    """
    checked=0
    for cores in (1,2,3):
        word=IncidenceBody.make('A',cores=cores).base_word
        original=spatial_reading(q.port for q in word)['retained_incidence']
        for p in permutations(range(4),2):
            u=sum(len(incidence_roles(p,q.port)) for q in word)
            for s in (1,2,3,4):
                arrived=tuple(Participation(('incoming',i),p) for i in range(s))
                extended=word+arrived
                for q in permutations(range(4),2):
                    available=[x.owner for x in extended if x.port==q]
                    gate=sum(len(incidence_roles(q,x.port)) for x in extended)
                    for r in range(min(3,len(available))+1):
                        released=set(available[:r])
                        remaining=[x for x in extended if x.owner not in released]
                        after=spatial_reading(x.port for x in remaining)['retained_incidence']
                        assert after-original==s*u-r*gate
                        checked+=1
    return dict(checked_named_inventories=checked,
        identity='Delta L = s*U(p,W) - r*U(q,W+s*p)',
        scope='necessary and sufficient count balance; no scattering dynamics inferred')


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    cases=[dict(id='fixed-r4-late',distance=4,window=1024,source_rule='body_return'),
           dict(id='fixed-r6-late',distance=6,window=1024,source_rule='body_return',event_budget=75_000_000),
           dict(id='named-r2',distance=2,window=32,source_rule='named_return'),
           dict(id='named-r3',distance=3,window=32,source_rule='named_return'),
           dict(id='named-source-double',distance=2,window=32,source_rule='named_return',cores={'B':2}),
           dict(id='named-receiver-double',distance=2,window=32,source_rule='named_return',cores={'A':2}),
           dict(id='named-phase',distance=2,window=32,source_rule='named_return',phases={'B':2})]
    (OUT/'inputs.json').write_text(json.dumps(cases,indent=2)+'\n')
    three_body_cases=three_body_inputs()
    before=manifest() | {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in (
        Path(__file__),ROOT/'checks/models/return-source.maude',ROOT/'tests/test_incidence_returns.py')}
    structural=intrinsic_sources()
    balance=contact_balance()
    live=[]
    for case in three_body_cases['cases']:
        trial=live_three_body(case)
        live.append(trial)
        print(json.dumps(dict(id=case['id'],literal_and_compiled_equal=True,
            movements=trial['world']['movements'])),flush=True)
    trials=[]
    for case in cases:
        start=perf_counter(); options={k:v for k,v in case.items() if k!='id'}
        data=distant_trial(**options)
        result=data['result']
        # Preserve an unfinished run too: missing delivered marks are evidence
        # of a budget limit, never a measured zero response.
        trace=OUT/(case['id']+'.json.gz')
        with gzip.open(trace,'wt',encoding='utf-8',compresslevel=3) as stream:
            json.dump(dict(input=case,positions_fixed=data['positions_fixed'],
                rows=data['rows'],result=result),stream,ensure_ascii=False,default=str)
        assert data['positions_fixed'] and result['clocks']['completed'] and not result['budget_exhausted']
        assert result['participants_conserved'] and result['directed_exchange_charge']==[0]*4
        row=dict(input=case,rows=data['rows'],positions_fixed=True,
            source_emissions=result['source_emissions'],
            source_closed_encounters=result['source_closed_encounters'],
            source_origins=result['source_origins'],world=compact_world(result),
            executed_local_returns=result['executed_local_returns'],
            trace_file=str(trace.relative_to(ROOT)),trace_sha256=sha256(trace.read_bytes()).hexdigest(),
            first_admission=next((r for r in result['radial_events'] if r['kind']=='admitted'),None),
            elapsed_seconds=perf_counter()-start)
        trials.append(row)
        print(json.dumps(dict(id=case['id'],seconds=row['elapsed_seconds'],
            responses=[r['within_delivered_marks'] for r in row['rows']]),ensure_ascii=False),flush=True)
    invocation=subprocess.run(['/Users/amir/.local/bin/calc','--workspace','checks','eval',
        '--source','models/return-source.maude',
        '--case','body_rate_ratio=bodyRate(w8) / bodyRate(w4)',
        '--case','named_rate_ratio=encounterRate(w8) / encounterRate(w4)',
        '--case','depth_ratio=period(w8) / period(w4)',
        '--case','admitted_retention=allClosed(w4 p(0,2),w4 p(0,2)) / 2',
        '--case','incoming_links=4 * orbit(p(0,2),w4 w4 w4)',
        '--case','outgoing_links=3 * orbit(p(1,3),w4 w4 w4 p(0,2) p(0,2) p(0,2) p(0,2))',
        '--brief'],
        cwd=ROOT,text=True,capture_output=True,check=True)
    calc=json.loads(invocation.stdout)
    assert [c['outcome']['preview']['term']['text'] for c in calc['cases']]==['1/2','2','2','24','96','96']
    assert before=={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in before}
    data=dict(passed=True,gravity_derived=False,three_body_goal_complete=False,
        source_coupling='explicit candidate: reached named encounter permits one available external pair',
        structural=structural,contact_balance=balance,three_body=live,
        three_body_inputs_sha256=sha256((OUT/'three-body-inputs.json').read_bytes()).hexdigest(),
        trials=trials,calc=calc,source_sha256=before,
        force_warning='incoming counts and pending claims have not been calibrated as mechanical force',
        timing_scope='research-run duration; no Newtonian speedup benchmark')
    (OUT/'results.json').write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
    print('PASS: fixed geometry, actual named sources, conserved owners, literal/compiled three-body agreement')


if __name__=='__main__':main()

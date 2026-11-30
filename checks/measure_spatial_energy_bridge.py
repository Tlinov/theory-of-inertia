"""Execute the microscopic closure and test the 3D energetic compatibility gap.

The missing transfer is a diagnostic. It is never used as an invented
potential, and this report does not claim a completed gravity energy law.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import isqrt
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.energy_period import EnergyPeriod,ReturnUnit
from physics.return_weave import ReturnWeave
from physics.return_particles import DirectReturnParticles as ReturnParticles,run
from physics.return_geometry import contact_return_orbit,growth_observation,exchange_address
from physics.period_body import ContactCycle
from physics.return_work import inventory
from physics.spatial_energy import spatial_reading,spatial_work
from physics.run_energy_returns import manifest as energy_manifest
from physics.run_contact_gravity import manifest as gravity_manifest


def sources():
    return energy_manifest() | gravity_manifest() | {
        str(Path(__file__).relative_to(ROOT)):sha256(Path(__file__).read_bytes()).hexdigest()}


def microscopic_case():
    body=EnergyPeriod.make('A',12,12)
    incoming=[ReturnUnit.make('S',i,1) for i in range(6)]
    before={link.identity for link in body.links}
    process=ReturnWeave(body.links,body.positive+incoming,list(reversed(body.negative)))
    conserved=[]
    while not process.finished:
        process.advance();conserved.append(process.inventory())
    return dict(handover_count=len(process.trace),closed=process.closed,
        internal_links_preserved=all(conserved),rows=len(process.rows),
        returned_owners=len(body.positive+incoming),outward=len(process.opposed),
        actual_link_identities=before=={link.identity for _,row in process.rows for link in row},
        trace=process.trace,organization='An outer owner waits for a complete inner owner word')


def word_execution(ports):
    address=(0,0,0,0);closed=True
    for index,port in enumerate(ports):
        unit=ContactCycle.make(('spatial-word',index));before=unit.state()
        for _ in range(8):unit.advance()
        closed=closed and before==unit.state()
        address=exchange_address(address,*port)
    return dict(tagged_internal_returns=closed,actual_passages=len(ports),reached_address=address,
        reading=spatial_reading(ports))


def spatial_case():
    rest=[(0,1)]*4+[(1,0)]*4+[(0,2),(2,0),(0,3),(3,0)]
    moving=[(0,1)]*10+[(1,0)]+[(0,2),(2,0),(0,3),(3,0)]
    turning=[(0,1),(1,0)]+[(0,2)]*10+[(2,0),(0,3),(3,0)]
    return dict(words=[word_execution(word) for word in (rest,moving,turning)],
        changes=[spatial_work(rest,moving),spatial_work(moving,turning)],
        scope='Executed internal/transport words and their incidence identity; encounter selection is not derived here')


def gravity_compatibility():
    graph=contact_return_orbit(16)
    sites={name:graph.locate(p) for name,p in
        {'A':(0,0,0,0),'B':(0,-2,2,0),'C':(0,0,-7,7)}.items()}
    rows=[]
    for amount in (5,9):
        world=ReturnParticles(graph,sites,reference_returns=18,cores={'A':12,'B':12,'C':8},
            field=False,impacts={'B':[('A',(1,0))]*amount},observe_work=True)
        initial_stock=2*sum(len(pool) for pool in world.field_free.values())
        result=run(world,event_budget=20_000_000)
        readings=[]
        for name in ('A','B','C'):
            body=world.bodies[name]
            p=inventory(Counter(credit.port for credit in body.open_steps))
            norm=Fraction(sum(v*v for v in p),2)
            square=len(body.cores)**2+norm
            if square.denominator!=1:raise AssertionError('Nonintegral squared energy')
            energy=isqrt(square.numerator)
            if energy*energy!=square:raise AssertionError('This exact control requires integer energies')
            readings.append(dict(body=name,momentum=p,rest_energy=len(body.cores),energy=energy))
        supplied=initial_stock-2*sum(len(pool) for pool in world.field_free.values())
        needed=sum(r['energy']-r['rest_energy'] for r in readings)
        reached=max([graph.shells[site] for site in sites.values()]+
                    [graph.shells[event['after']] for event in result['movements']])
        rows.append(dict(impulse=amount,readings=readings,consumed_field_participants=supplied,
            required_relativistic_energy=needed,required_price=str(Fraction(needed,supplied)),
            maximum_reached_shell=reached,cutoff_clear=reached<max(graph.shells),
            participants_conserved=result['participants_conserved'],clocks=result['clocks'],
            old_counted_work=result['return_work'],
            interpretation='Necessary transfer under E^2=m0^2+P^2/2; no potential is assigned'))
    return dict(geometry=growth_observation(graph),cases=rows,
        fixed_carrier_energy_compatible=len({row['required_price'] for row in rows})==1)


def main():
    before=sources();micro=microscopic_case();spatial=spatial_case();compatibility=gravity_compatibility()
    checks=dict(each_micro_handover_conserves=micro['internal_links_preserved'],
        complete_owner_words=micro['closed'] and (micro['rows'],micro['returned_owners'],micro['outward'])==(8,18,4),
        exact_tags=micro['actual_link_identities'],
        spatial_identity=all(w['reading']['identity_holds'] for w in spatial['words']),
        spatial_elastic_work=all(c['elastic'] and c['balance'] for c in spatial['changes']),
        actual_internal_returns=all(w['tagged_internal_returns'] for w in spatial['words']),
        three_dimensional_ensemble=compatibility['geometry']['growth_degree']==3,
        actual_source_recoil=all(row['participants_conserved'] and row['clocks']['completed'] and row['cutoff_clear']
                                for row in compatibility['cases']),
        incompatible_constant_price_exposed=not compatibility['fixed_carrier_energy_compatible'],
        unchanged_inputs=before==sources())
    report=dict(passed=all(checks.values()),checks=checks,source_sha256=before,source_sha256_after=sources(),
        microscopic=micro,spatial=spatial,gravity_compatibility=compatibility,
        scope=dict(rectangle_from_four_contact_labels_alone=False,
            rectangle_from_conserved_links_and_complete_returns=True,
            spatial_mass_identity=True,gravity_binding_energy_implemented=False,
            inverse_square_flux_is_not_an_energy_transfer_law=True))
    path=ROOT/'checks/evidence/energy-returns/spatial-bridge.json'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('PASS' if report['passed'] else 'FAIL',checks)
    print('Required field unit prices:',[row['required_price'] for row in compatibility['cases']])
    if not report['passed']:raise SystemExit(1)


if __name__=='__main__':main()

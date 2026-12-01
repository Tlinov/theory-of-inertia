"""Replay the owned period law, including real arrivals, then measure cold runs.

Run from the research root: python3 -m checks.verify_compiled_returns
All timings use this law's literal executor as the control. They are not
Newtonian trajectory benchmarks. Inputs are persisted before either run.
"""
from collections import deque
from dataclasses import fields, is_dataclass
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import random
import resource
import subprocess
import sys
from time import perf_counter
import tracemalloc

from physics.compiled_incidence import return_form
from physics.incidence_body import IncidenceBody
from physics.return_geometry import contact_return_orbit
from physics.return_particles import ReturnParticles, run

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'checks/evidence/compiled-returns'


def normalize(value):
    if isinstance(value, IncidenceBody):
        # Representation-independent physical state plus the remaining
        # source/mailbox registers which Body.state does not serialize.
        return ('body', normalize(value.state()), normalize({key: getattr(value, key) for key in (
            'probes', 'emission_ports', 'emission_seam', 'known_word',
            'orbit_passages', 'orbit_closures', 'closed_ports')}))
    if is_dataclass(value):
        return (type(value).__name__, tuple((f.name, normalize(getattr(value, f.name))) for f in fields(value)))
    if isinstance(value, dict):
        return tuple(sorted(((normalize(k), normalize(v)) for k, v in value.items()), key=repr))
    if isinstance(value, (list, tuple, deque)):
        return tuple(normalize(v) for v in value)
    if isinstance(value, (set, frozenset)):
        return tuple(sorted((normalize(v) for v in value), key=repr))
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    raise TypeError(type(value))


def world_for(case, folded):
    graph = contact_return_orbit(case['radius'])
    placements = {name: graph.locate(tuple(at)) for name, at in case['places'].items()}
    return ReturnParticles(graph, placements, reference='C', reference_returns=case['window'],
        prepare_returns=case['prepare'], folded=folded, native=case.get('native', False),
        order=case.get('order', 'fifo'),
        world_folding=case.get('world_folding', True),
        cores=case['cores'], phases=case['phases'], field=case['field'],
        field_carriers=case.get('field_carriers', 16), radial_rings={k: tuple(v) for k, v in case['rings'].items()},
        impacts={k: tuple((name, tuple(port)) for name, port in v) for k, v in case['impacts'].items()})


def replay_coupled(case):
    return_form.cache_clear()
    a, b = world_for(case, False), world_for(case, True)
    checked = actions = 0
    while not a.reader.complete and actions < 300_000:
        at, other = a.advance(), b.advance()
        assert at == other, (case['id'], actions, 'causal order')
        assert a.reader.complete == b.reader.complete
        # Check every just-produced envelope, including travelling owners,
        # cut fragments, receipt identities and bodies in transit.
        for neighbor in a.graph.neighbors[at]:
            left = normalize(a.network.channels[at, neighbor][-1])
            right = normalize(b.network.channels[at, neighbor][-1])
            assert left == right, (case['id'], actions, 'outgoing envelope', at, neighbor)
        if a.at[at] or a.work[at] or actions % 257 == 0:
            assert normalize(a.bodies) == normalize(b.bodies), (case['id'], actions, 'owned state')
            assert normalize(a.work[at]) == normalize(b.work[at])
            assert normalize(a.local_mail[at]) == normalize(b.local_mail[at])
            checked += 1
        actions += 1
    assert a.reader.complete and b.reader.complete, (case['id'], 'observation incomplete')
    assert normalize(a.network.channels) == normalize(b.network.channels)
    assert a.network.residents == b.network.residents
    assert a.network.ready == b.network.ready
    left, right = a.report(), b.report()
    assert normalize(left) == normalize(right), case['id']
    assert left['participants_conserved'] and left['directed_exchange_charge'] == [0] * 4
    return dict(id=case['id'], local_actions=actions, full_body_checks=checked,
        every_outgoing_envelope_checked=True, final_report_equal=True,
        movements=len(left['movements']), meetings=len(left['meetings']),
        return_receipts=len(left['return_debt_events']),
        trace_sha256=sha256(repr(normalize(left)).encode()).hexdigest())


def input_cases():
    path = OUT / 'inputs.json'
    if path.exists():
        return json.loads(path.read_text())
    seed = random.SystemRandom().getrandbits(48)
    rng = random.Random(seed)
    names = ('A', 'B', 'C')
    candidates = [(0, 0, 0, 0), (1, -1, 0, 0), (0, 1, -1, 0),
                  (0, 0, 1, -1), (-1, 1, 0, 0), (0, -1, 0, 1)]
    coupled = []
    for i in range(3):
        coupled.append(dict(id=f'coupled-{i}', radius=2, window=8, prepare=8,
            places=dict(zip(names, rng.sample(candidates, 3))),
            cores={n: rng.randrange(1, 4) for n in names},
            phases={n: rng.randrange(8) for n in names}, field=bool(i % 2),
            rings={'A': ['11', '00'], 'B': ['11', '11'], 'C': ['11', '11']},
            impacts={'B': [('A', [1, 0]), ('A', [0, 1]), ('A', [1, 0])]}))
    private = [dict(id=f'private-{n}', cores=3, phase=rng.randrange(8), steps=n)
               for n in (1_000, 10_000, 100_000)]
    private.append(dict(id='private-billion', cores=3, phase=rng.randrange(8), steps=1_000_000_000))
    data = dict(seed=seed, generated=datetime.now(timezone.utc).isoformat(),
                generated_before_execution=True, coupled=coupled, private=private)
    path.write_text(json.dumps(data, indent=2) + '\n')
    return data


def worker(case, folded, memory=False):
    return_form.cache_clear()
    if memory:
        tracemalloc.start()
    start = perf_counter()
    if case['id'].startswith('private'):
        body = IncidenceBody.make('A', cores=case['cores'], phase=case['phase'], folded=folded)
        prepared = perf_counter()
        if folded:
            result = body.advance_private(case['steps'])
            returns, contacts = result.complete_returns, result.microcontacts
        else:
            returns = contacts = 0
            for _ in range(case['steps']):
                returns += body.advance() == 'return'
                contacts += body.last_microcontacts
        state = body.state()
        details = dict(returns=returns, literal_microcontacts=contacts,
                       final_state_sha256=sha256(repr(state).encode()).hexdigest())
    else:
        world = world_for(case, folded)
        prepared = perf_counter()
        result = run(world, event_budget=case.get('budget', 300_000))
        assert not result['budget_exhausted']
        result.pop('evaluated_body_contacts')
        details = dict(local_actions=result['executed_local_returns'],
                       evaluated_local_actions=result['executed_local_returns']-world.folded_world_actions,
                       world_folds=world.world_folds,
                       movements=len(result['movements']), radiation_emitted=result['radiation_emitted'],
                       field_crossings=sum(entry[3] for entry in result['field_crossings']),
                       return_debt_events=len(result['return_debt_events']),
                       final_state_sha256=sha256(repr(normalize(result)).encode()).hexdigest())
    end = perf_counter()
    peak = tracemalloc.get_traced_memory()[1] if memory else None
    if memory:
        tracemalloc.stop()
    return dict(mode='compiled' if folded else 'literal',
        preparation_seconds=prepared-start, prediction_and_readback_seconds=end-prepared,
        total_seconds=end-start, python_peak_bytes=peak,
        process_peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024),
        **details)


def subprocess_measure(case, folded, memory=False):
    command = [sys.executable, '-m', 'checks.verify_compiled_returns', '--worker',
               json.dumps(case), str(int(folded)), str(int(memory))]
    started = perf_counter()
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=True)
    wall = perf_counter() - started
    row = json.loads(result.stdout)
    row['fresh_process_seconds'] = wall
    return row


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--worker':
        print(json.dumps(worker(json.loads(sys.argv[2]), bool(int(sys.argv[3])), bool(int(sys.argv[4])))))
        return
    OUT.mkdir(parents=True, exist_ok=True)
    inputs = input_cases()
    source_paths = [*sorted((ROOT/'physics').glob('*.py')), ROOT/'physics/native_ports.c', Path(__file__),
                    ROOT/'formal/Distinguishability/CompiledReturns.lean',
                    ROOT/'checks/models/compiled-incidence.maude']
    manifest = lambda: {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in source_paths}
    before = manifest()
    evidence = dict(scope='same owned period law; no Newtonian equations substituted',
        first_prediction=True, inputs_sha256=sha256((OUT/'inputs.json').read_bytes()).hexdigest(),
        source_sha256=before, coupled_replays=[], measurements=[], complete=False)
    for case in inputs['coupled']:
        print('Replaying', case['id'], flush=True)
        evidence['coupled_replays'].append(replay_coupled(case))
    for case in inputs['private'] + inputs['coupled']:
        print('Measuring', case['id'], flush=True)
        modes = (True,) if case['id'] == 'private-billion' else (False, True)
        row = dict(id=case['id'], timing=[], memory=[])
        for mode in modes:
            row['timing'].append(subprocess_measure(case, mode))
            if case['id'] in ('private-100000', 'private-billion', 'coupled-1'):
                row['memory'].append(subprocess_measure(case, mode, True))
        if len(modes) == 2:
            assert row['timing'][0]['final_state_sha256'] == row['timing'][1]['final_state_sha256']
            row['total_speedup'] = row['timing'][0]['total_seconds'] / row['timing'][1]['total_seconds']
            row['fresh_process_speedup'] = row['timing'][0]['fresh_process_seconds'] / row['timing'][1]['fresh_process_seconds']
        evidence['measurements'].append(row)
        (OUT/'results.json').write_text(json.dumps(evidence, indent=2) + '\n')
    assert before == manifest(), 'Sources changed during comparison'
    evidence['complete'] = True
    evidence['finished'] = datetime.now(timezone.utc).isoformat()
    (OUT/'results.json').write_text(json.dumps(evidence, indent=2) + '\n')
    print('PASS: exact owned states and causal outputs; timings saved in', OUT, flush=True)


if __name__ == '__main__':
    main()

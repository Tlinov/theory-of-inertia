"""Observe the complete owned inventory after each enabled local action."""
from collections import Counter

from physics.return_geometry import contact_return_orbit
from physics.return_particles import ReturnParticles


def local_balance_trials():
    results = []
    cases = (
        ('capture', ('11', '00'), False, 16, 4),
        ('release', ('11', '11'), False, 16, 4),
        ('mediators', ('11', '00'), True, 24, 24),
    )
    for name, rings, field, prepare, stock in cases:
        graph = contact_return_orbit(2)
        placements = {name: graph.locate(address) for name, address in {
            'A': (0, 0, 0, 0), 'B': (1, -1, 0, 0), 'C': (0, 0, -2, 2),
        }.items()}
        world = ReturnParticles(graph, placements, reference_returns=8,
            prepare_returns=prepare, field=field, native=False, field_carriers=stock,
            cores={'A': 1, 'B': 2, 'C': 1},
            radial_rings={'A': rings, 'B': ('11', '11'), 'C': ('11', '11')},
            impacts={'B': (('A', (1, 0)), ('A', (0, 1)))})
        actions = 0
        observed = Counter()
        while not world.reader.complete and actions < 200_000:
            world.advance()
            actions += 1
            balance = world.participation_balance()
            if not world.inventory_conserved() or balance['directed_charge'] != [0] * 4:
                raise AssertionError((name, actions, balance))
            observed.update(k for k, count in balance['by_ownership'].items() if count)
        if not world.reader.complete:
            raise AssertionError((name, 'C did not receive all completed comparisons'))
        receipts = Counter(event['kind'] for event in world.return_debt_events)
        if not receipts['receipt_delivered']:
            raise AssertionError((name, 'remote return was not exercised'))
        if field and not observed['mediator_held']:
            raise AssertionError('No mediator retained an actual participant')
        results.append(dict(case=name, local_actions_checked=actions,
            initial_exchange_participants=6 * stock,
            observed_ownership=dict(observed), return_receipts=dict(receipts),
            every_action_conserves_owners_and_charge=True,
            causal_comparison_completed=True))
    return results


if __name__ == '__main__':
    import json
    print(json.dumps(local_balance_trials(), indent=2))

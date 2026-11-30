"""Read counts, work and inertia; these observations never select exchanges."""
from fractions import Fraction
from math import isqrt
from .spatial_energy import spatial_reading


def reading(period):
    plus,minus=len(period.positive),len(period.negative)
    total=plus+minus;directed=plus-minus
    closure=len(period.links)
    spatial=spatial_reading([(0,1)]*plus+[(1,0)]*minus)
    if spatial['rest_energy_squared']!=4*closure:
        raise AssertionError('Counter-return links do not match their spatial incidences')
    root=isqrt(closure)
    rest=2*root if root*root==closure else None
    return dict(positive=plus,negative=minus,energy_units=total,momentum_units=directed,
        mutual_returns=closure,rest_energy_squared=spatial['rest_energy_squared'],
        rest_energy=rest,kinetic_energy=None if rest is None else total-rest,
        velocity_over_transport=str(Fraction(directed,total)),
        return_word_length=total)


def encounter(before,after,incoming,outgoing):
    impulse=after['momentum_units']-before['momentum_units']
    passages=before['momentum_units']+after['momentum_units']
    complete_words=before['return_word_length']+after['return_word_length']
    work=Fraction(impulse*passages,complete_words)
    supplied=len(incoming)-len(outgoing)
    return dict(before=before,after=after,incoming=len(incoming),outgoing=len(outgoing),
        impulse=impulse,oriented_passages=passages,completed_word_span=complete_words,
        contact_velocity=str(Fraction(passages,complete_words)),counted_work=str(work),
        transferred_energy=supplied,work_agrees_with_transfer=work==supplied,
        energy_balance=before['energy_units']+len(incoming)==after['energy_units']+len(outgoing),
        momentum_balance=before['momentum_units']+sum(u.direction for u in incoming)==
            after['momentum_units']+sum(u.direction for u in outgoing),
        retained_mutual_return=before['mutual_returns']==after['mutual_returns'])

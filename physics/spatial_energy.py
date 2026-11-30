"""Read energy geometry from the endpoints of actual A3 continuations.

No tensor, inverse matrix or field solve is used. A pair's unshared return
incidences are 2 minus its signed endpoint matches. Conservation of these
incidences would be the elastic closure condition in the full port ensemble.
This observer does not supply that condition to the gravity executor.
"""
from itertools import combinations
from fractions import Fraction
from .return_work import endpoint_incidence


def endpoints(port):
    give,receive=port
    if give==receive or not (0<=give<4 and 0<=receive<4):
        raise ValueError('A continuation joins two distinct contact inventories')
    return tuple(int(i==receive)-int(i==give) for i in range(4))


def unshared_returns(first,second):
    endpoints(first);endpoints(second)
    return 2-endpoint_incidence(first,second)


def spatial_reading(ports):
    ports=tuple(ports)
    directed=tuple(sum(endpoints(port)[i] for port in ports) for i in range(4))
    retained=sum(unshared_returns(first,second) for first,second in combinations(ports,2))
    norm=Fraction(sum(p*p for p in directed),2)
    return dict(energy_units=len(ports),momentum=directed,momentum_squared=str(norm),
        retained_incidence=retained,rest_energy_squared=retained,
        identity_holds=Fraction(len(ports)**2)-norm==retained,
        velocity=tuple(str(Fraction(p,len(ports))) for p in directed) if ports else (0,)*4)


def spatial_work(before,after):
    first,last=spatial_reading(before),spatial_reading(after)
    impulse=[q-p for p,q in zip(first['momentum'],last['momentum'])]
    passages=[q+p for p,q in zip(first['momentum'],last['momentum'])]
    word_span=first['energy_units']+last['energy_units']
    work=Fraction(sum(p*q for p,q in zip(impulse,passages)),2*word_span)
    change=last['energy_units']-first['energy_units']
    retained_change=last['retained_incidence']-first['retained_incidence']
    return dict(before=first,after=last,counted_work=str(work),energy_change=change,
        retained_incidence_change=retained_change,
        balance=Fraction(change)==work+Fraction(retained_change,word_span),
        elastic=retained_change==0)

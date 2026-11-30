"""Read work from the two actual transport halves around an encounter.

The executor never reads this observer. It counts incidences of received
directed continuations with the child passages on the two sides of their
meeting. The square is a checked consequence, not an input to transport.
"""
from collections import Counter
from fractions import Fraction


def inventory(word):
    result=[0]*4
    for (give,receive),amount in word.items():
        result[give]-=amount
        result[receive]+=amount
    return result


def endpoint_incidence(first,second):
    a,b=first;c,d=second
    return int(a==c)+int(b==d)-int(a==d)-int(b==c)


def counted_work(before,after,*,folded=True):
    change={port:after[port]-before[port] for port in before.keys()|after.keys()}
    swept=before+after
    if folded:
        return sum(j*s*endpoint_incidence(impulse,passage)
                   for impulse,j in change.items() for passage,s in swept.items())
    incoming=[(port,1 if amount>0 else -1) for port,amount in change.items() for _ in range(abs(amount))]
    passages=[port for port,amount in swept.items() for _ in range(amount)]
    return sum(sign*endpoint_incidence(impulse,passage) for impulse,sign in incoming for passage in passages)


class ReturnWork:
    def __init__(self, *, measured=False):
        self.measured=measured
        self.open={}
        self.rows=[]

    def begin(self,body,own_returns):
        if self.measured:
            self.open[body.name]=(body.retention_reading(),body.orbit_reading(),own_returns)
            return
        self.open[body.name]=(Counter(c.port for c in body.open_steps),own_returns)

    def close(self,body):
        previous=self.open.pop(body.name,None)
        if previous is None:return
        if self.measured:
            before,orbits,own=previous
            after=body.retention_reading()
            if before==after:return
            self.rows.append(dict(body=body.name,own_return=own,before=before,after=after,
                before_orbits=orbits,after_orbits=body.orbit_reading(),
                received_impulse=[q-p for p,q in zip(before['momentum'],after['momentum'])],
                transferred_participations=after['energy_units']-before['energy_units']))
            return
        before,own=previous
        after=Counter(c.port for c in body.open_steps)
        p0,p1=inventory(before),inventory(after)
        impulse=[b-a for a,b in zip(p0,p1)]
        passages=[a+b for a,b in zip(p0,p1)]
        crossings=counted_work(before,after)
        mass=len(body.cores)
        squared_difference=sum(b*b-a*a for a,b in zip(p0,p1))
        self.rows.append(dict(body=body.name,own_return=own,
            before=p0,after=p1,received_impulse=impulse,child_passages=passages,
            paired_incidences=crossings,work=str(Fraction(crossings,4*mass)),
            inertia=mass,velocity_before=[str(Fraction(x,mass)) for x in p0],
            velocity_after=[str(Fraction(x,mass)) for x in p1],
            counted_work_equals_square_difference=crossings==squared_difference))

    def reading(self,body):
        """Local readout, attached only when a causal clock mark reaches it."""
        if self.measured:
            return dict(retention=body.retention_reading(),orbits=body.orbit_reading(),
                transferred_participations=sum(r['transferred_participations'] for r in self.rows if r['body']==body.name))
        return dict(momentum=inventory(Counter(c.port for c in body.open_steps)),
                    completed_work=str(sum((Fraction(r['work']) for r in self.rows
                                            if r['body']==body.name),Fraction())))

    def report(self):
        if self.measured:
            return dict(rows=self.rows,mode='causal-orbit-readings',
                energy_unit='conserved-participation count; mechanical calibration is measured separately')
        totals={name:sum((Fraction(r['work']) for r in self.rows if r['body']==name),Fraction())
                for name in {r['body'] for r in self.rows}}
        return dict(rows=self.rows,work_by_body={name:str(value) for name,value in totals.items()},
                    every_closed_comparison_agrees=all(r['counted_work_equals_square_difference'] for r in self.rows))


def measured_orbit_response(reading, reference_window, signal_speed):
    """Resolve a moving receiver's interval using delivered paths and echoes.

    The correction uses the measured propagation speed. Integer displacement
    and the exact unfinished cut remain separately visible.
    """
    begin,end=reading['begin'],reading['end']
    first,last=begin['return_orbits']['directed'],end['return_orbits']['directed']
    if len(first)!=1 or len(last)!=1 or first[0]['caller']!=last[0]['caller']:
        raise ValueError('This calibration requires one preserved probe continuation')
    a,b=first[0],last[0]
    if a['incidences']!=b['incidences']:
        raise ValueError('A changing word requires separately segmented causal intervals')
    u=a['incidences']
    path_change=len(end['path'])-len(begin['path'])
    elapsed=Fraction(reference_window)+Fraction(path_change,signal_speed)
    crossed=b['microsteps']-a['microsteps']
    transfers=b['transfers']-a['transfers']
    phase=lambda r:2*len(r['crossed'])+int(bool(r['pending']) and r['pending'][0][3])
    residual=phase(b)-phase(a)
    if crossed != 2*u*transfers+residual:
        raise AssertionError('The actual cut lost a half-return')
    velocity=Fraction(crossed,2*u)/elapsed
    return dict(actual_transfers=transfers,cut_microsteps=residual,
        elapsed_reference_returns=str(elapsed),signal_path_change=path_change,
        velocity=str(velocity),inertial_mass=str(1/velocity),
        counted_impulse=1,exact_cut_balance=True,
        actual_integer_velocity=str(Fraction(transfers)/elapsed),
        work_calibrated=False)

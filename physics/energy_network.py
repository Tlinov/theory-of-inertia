"""Causal delivery for the collinear counter-return energy experiment.

It shares the actual conservative mediator executor with ReturnParticles.
The finite collinear sector is an explicit control, not a gravity simulation.
Each mediator return transmits at most one adjacent continuation; a body
transmits after a private complete ContactCycle of its next retained unit.
"""
from collections import defaultdict,deque,Counter
from dataclasses import dataclass,field
from fractions import Fraction

from .causal_ports import CausalPorts
from .native_ports import NativePorts
from .return_geometry import ContactGraph
from .energy_observer import reading,encounter


def collinear_periods(radius):
    positions=tuple(range(-radius,radius+1))
    return ContactGraph(tuple((x,-x,0,0) for x in positions),
        tuple(tuple(j for j in (i-1,i+1) if 0<=j<len(positions)) for i in range(len(positions))),
        tuple(abs(x) for x in positions),frozenset((0,len(positions)-1)))


@dataclass
class Message:
    kind:str
    source:str
    target:str
    goal:int
    path:list=field(default_factory=list)
    back:deque=field(default_factory=deque)
    units:list=field(default_factory=list)
    label:str=''
    payload:object=None


class EnergyNetwork:
    def __init__(self,periods,positions,*,window=32,radius=800,programs=None,
                 order='fifo',folded=True,native=True):
        self.graph=collinear_periods(radius)
        self.bodies=dict(periods)
        self.initial={name:self.graph.locate((x,-x,0,0)) for name,x in positions.items()}
        self.at=[[] for _ in self.graph.addresses]
        for name,site in self.initial.items():self.at[site].append(name)
        self.forwarding=[{} for _ in self.graph.addresses]
        self.network=(NativePorts(self.graph,self.initial.values()) if native and order=='fifo'
                      else CausalPorts(self.graph,order=order))
        self.folded=folded
        self.programs={name:deque((programs or {}).get(name,())) for name in self.bodies}
        self.comparison=deque(['begin',*['wait']*(window-1),'end'])
        self.window=window
        self.targets=tuple(name for name in self.bodies if name!='C')
        self.initial_units={u.identity:u.direction for body in self.bodies.values() for u in body.units}
        self.outside=[]
        self.sent={}
        self.replies={name:{} for name in self.targets}
        self.returns=Counter();self.unit_passages=Counter()
        self.moves=[];self.exchanges=[];self.emissions=[];self.signals=[]
        self.boundary_contacts=[]

    @property
    def complete(self):return all('begin' in r and 'end' in r for r in self.replies.values())

    def _send(self,site,message,outgoing,other=None):
        if other is None:
            if message.back:other=message.back.popleft()
            elif site!=message.goal:other=site+(1 if message.goal>site else -1)
            else:
                other=self.forwarding[site].get(message.target)
                if other is None:raise RuntimeError('A causal probe lost its reached continuation')
                message.goal=other
        if not self.graph.adjacent(site,other):raise AssertionError('Skipped mediator return')
        outgoing[other].append(message)

    def _close(self,site,name,outgoing):
        self.returns[name]+=1
        body=self.bodies[name]
        if self.programs[name]:
            command=self.programs[name].popleft()
            if command is not None:
                target,direction,amount=command
                before=reading(body)
                units=body.emit(direction,amount)
                self.emissions.append(dict(source=name,before=before,after=reading(body),
                    units=[u.identity for u in units],direction=direction))
                self._send(site,Message('wave',name,target,self.initial[target],[site],units=units),
                           outgoing,site+direction)
        if name=='C' and self.comparison:
            label=self.comparison.popleft()
            if label!='wait':
                self.sent[label]=self.returns['C']
                for target in self.targets:
                    message=Message('read','C',target,self.initial[target],[site],label=label)
                    self._send(site,message,outgoing)

    def _arrive(self,site,message,outgoing):
        message.path.append(site)
        if message.kind=='body':
            name,closed=message.payload
            self.at[site].append(name);self.forwarding[site].pop(name,None)
            if closed:self._close(site,name,outgoing)
            return
        if message.kind=='wave':
            if message.target in self.at[site]:
                self.bodies[message.target].admit(message.units)
            else:
                other=site+message.units[0].direction
                if other in self.graph.neighbors[site]:self._send(site,message,outgoing,other)
                else:self.outside.append(message)
            return
        if message.back or message.target not in self.at[site]:
            self._send(site,message,outgoing)
            return
        if message.kind=='read':
            name=message.target;body=self.bodies[name]
            message.payload=dict(returns=self.returns[name],passages=self.unit_passages[name],
                site=self.graph.addresses[site],energy=reading(body),path=list(message.path))
            self.signals.append(dict(kind='read',target=name,label=message.label,path=list(message.path)))
            message.kind='reply';message.target='C';message.source=name
            message.back=deque(reversed(message.path[:-1]));message.goal=message.path[0]
            self._send(site,message,outgoing)
        elif message.kind=='reply':
            self.replies[message.source][message.label]=dict(reading=message.payload,
                received_by_C=self.returns['C'],path=list(message.path))

    def exchange(self,site,incoming):
        outgoing=defaultdict(list)
        # Arrival of a retained period precedes its local messages at this
        # same participation. The choice is part of the contact gate.
        for previous,message in sorted(incoming,key=lambda row:row[1].kind!='body'):
            self._arrive(site,message,outgoing)
        for name in list(self.at[site]):
            body=self.bodies[name]
            if body.at_seam:
                for direction in (1,-1):
                    units=list(body.pending[direction])
                    if not units:continue
                    before=reading(body);released=body.scatter(direction)
                    if released is not None:
                        row=encounter(before,reading(body),units,released)
                        row.update(body=name,arrived_units=[u.identity for u in units],
                                   released_units=[u.identity for u in released],at_return=self.returns[name])
                        self.exchanges.append(row)
                        if released:
                            self._send(site,Message('wave',name,'outside',site,[site],units=released),
                                       outgoing,site+released[0].direction)
            direction=body.word[0].direction
            other=site+direction
            if other not in self.graph.neighbors[site]:
                self.boundary_contacts.append((name,site))
                continue
            actual,closed=body.advance(folded=self.folded)
            if actual!=direction:raise AssertionError('Return changed its directed continuation')
            self.unit_passages[name]+=1
            self.at[site].remove(name);self.forwarding[site][name]=other
            self.moves.append(dict(body=name,before=site,after=other,direction=direction,
                                   own_return=self.returns[name],complete=closed))
            self._send(site,Message('body',name,name,other,[site],payload=(name,closed)),outgoing,other)
        return outgoing

    def native_exchange(self,site,incoming):
        outgoing=self.exchange(site,incoming)
        return outgoing,bool(self.at[site]),self.complete

    def inventory(self):
        units=[u for body in self.bodies.values() for u in body.units]
        units.extend(u for body in self.bodies.values() for pending in body.pending.values() for u in pending)
        units.extend(u for message in self.outside for u in message.units)
        units.extend(u for queue in self.network.channels.values() for envelope in queue
                     for message in envelope.continuations for u in message.units)
        identities=[u.identity for u in units]
        return dict(energy_units=len(units),initial_energy_units=len(self.initial_units),
            momentum_units=sum(u.direction for u in units),
            initial_momentum_units=sum(self.initial_units.values()),
            identities_preserved=len(identities)==len(set(identities)) and
                {u.identity:u.direction for u in units}==self.initial_units,
            mediator_identities_preserved=self.network.inventory())

    def run(self,budget=100000000):
        if isinstance(self.network,NativePorts):self.network.run(self.native_exchange,budget)
        else:
            for _ in range(budget):
                if self.complete:break
                self.network.act(self.exchange)
        readings=[]
        if self.complete:
            for name,replies in self.replies.items():
                first,last=replies['begin'],replies['end']
                own=last['reading']['returns']-first['reading']['returns']
                radar_span=Fraction(self.sent['end']-self.sent['begin']+
                    last['received_by_C']-first['received_by_C'],2)
                readings.append(dict(period=name,own_returns=own,
                    reference_window=self.sent['end']-self.sent['begin'],
                    radar_return_span=str(radar_span),radar_return_ratio=str(Fraction(own)/radar_span),
                    reference_bounds=[self.sent['end']-first['received_by_C'],
                                      last['received_by_C']-self.sent['begin']],
                    begin=first,end=last))
        return dict(completed=self.complete,clocks=readings,inventory=self.inventory(),
            bodies={name:reading(body) for name,body in self.bodies.items()},
            exchanges=self.exchanges,emissions=self.emissions,movements=self.moves,signals=self.signals,
            body_reached_boundary=bool(self.boundary_contacts),
            outside=[dict(units=[u.identity for u in m.units],direction=m.units[0].direction,path=m.path) for m in self.outside])

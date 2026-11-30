"""Local periods, retained requests, and causal body transport.

Only local return words act. At a foreign boundary, a circulating pair
opens into two actual participants: one retained directed continuation and
its outgoing partner. The source can release that pair again only after
both participants return. The body's child word determines its transport.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from itertools import permutations

from .causal_ports import CausalPorts
from .cyclic_ports import CyclicPorts
from .period_body import Body, OpenReturn
from .incidence_body import IncidenceBody
from .clock_comparison import ClockComparison
from .return_geometry import distribute_word
from .native_ports import NativePorts
from .return_work import ReturnWork
from .collective_period import CollectivePeriod


@dataclass
class Continuation:
    kind: str
    source: str
    target: str | None
    label: object
    goal: int
    trail: list = field(default_factory=list)
    back: deque = field(default_factory=deque)
    payload: object = None
    port: tuple | None = None
    cargo: list | None = None
    boundary_visits: deque = field(default_factory=deque)
    resume: int | None = None
    resume_index: int = 0


@dataclass
class LocalReturn:
    continuation: Continuation
    contacts: deque = field(default_factory=lambda: deque(((0, 1), (0, 1))))
    closed: bool = False
    residents: list = field(default_factory=lambda: [0,1])


class ReturnParticles:
    continuation = Continuation

    def __init__(self, graph, placements, *, reference='C', reference_returns=64,
                 phases=None, cores=None, order='fifo', seed=0, field=True,
                 motion=True, field_carriers=128, folded=True, impacts=None, native=True, observe_work=False,
                 prepare_returns=0, contact_rule='incidence', radial_rings=None, world_folding=True,
                 source_rule='body_return'):
        if contact_rule not in ('incidence', 'radial', 'direct'):
            raise ValueError('Unknown return organization')
        self.contact_rule = contact_rule
        if source_rule not in ('body_return','named_return') or (source_rule=='named_return' and contact_rule!='incidence'):
            raise ValueError('A named source requires the incidence return law')
        self.source_rule = source_rule
        self.graph = graph
        self.network = (NativePorts(graph,placements.values(),cyclic=True) if order=='cyclic' and native else
                        CyclicPorts(graph) if order=='cyclic' else
                        NativePorts(graph,placements.values()) if native and order=='fifo'
                        else CausalPorts(graph, order=order, seed=seed))
        self.sectors = tuple(permutations(range(4)))
        self.sector_ports = {}
        self.initial_sites = dict(placements)
        if len(set(placements.values())) != len(placements):
            raise ValueError('Initial retained bodies must have distinct participations')
        self.at = [[] for _ in graph.addresses]
        self.bodies = {}
        for name, site in placements.items():
            body = (IncidenceBody if contact_rule == 'incidence' else Body).make(name, (cores or {}).get(name, 1), (phases or {}).get(name, 0), folded=folded)
            if contact_rule in ('incidence', 'radial'):
                body.enable_radial_return((radial_rings or {}).get(name, ('11', '00')))
            self.bodies[name] = body
            self.at[site].append(body)
        self.original_identities = {name: body.identity() for name, body in self.bodies.items()}
        self.forwarding = [dict() for _ in graph.addresses]
        self.boundaries = [dict() for _ in graph.addresses]
        self.unregistered = set(placements)
        self.work = [deque() for _ in graph.addresses]
        self.local_mail = [deque() for _ in graph.addresses]
        self.field_free = {name: deque((name, k) for k in range(field_carriers)) for name in placements}
        self.field_inventory = sorted(label for free in self.field_free.values() for label in free)
        self.returned_participants = defaultdict(list)
        self.settled_return_receipts = set()
        self.pair_owners = {label:name for name,labels in self.field_free.items() for label in labels}
        self.emission_gates = {name: deque(self.sectors) for name in placements}
        self.impacts = {name:deque((impacts or {}).get(name,())) for name in placements}
        self.reader = ClockComparison(reference, [name for name in placements if name != reference],
                                      reference_returns,prepare_returns)
        self.field_enabled, self.motion_enabled = field, motion
        # Observations below are never used to schedule a physical transition.
        self.returns = Counter()
        self.contacts = Counter()
        self.evaluated_body_contacts = Counter()
        self.transport_passages = Counter()
        self.folded = folded
        self.world_folding = world_folding
        self.field_visits = Counter()
        self.source_emissions = Counter()
        self.source_origins = Counter()
        self.source_closed_encounters = Counter()
        self.foreign_holds = Counter()
        self.movements = []
        self.meetings = []
        self.signals = []
        self.radiation = []
        self.outside = []
        self.external_remainders = []
        self.common = {}
        self.collectives = {}
        self.common_returns = Counter()
        self.work_observer=ReturnWork(measured=contact_rule=='incidence') if observe_work else None
        self.radial_events = []
        self.field_crossings = Counter()
        self.received_directions = Counter()
        self.return_debt_events = []
        self.folded_world_actions = 0
        self.world_folds = 0

    def _next(self, site, goal):
        before, after = self.graph.addresses[site], self.graph.addresses[goal]
        for give in range(4):
            for receive in range(4):
                if before[give] > after[give] and before[receive] < after[receive]:
                    other = self.graph.through(site, (give, receive))
                    if other is not None:
                        return other
        raise AssertionError('No conservative contact towards the addressee')

    def send(self, site, signal, outgoing, other=None):
        if other is None:
            if signal.back:
                other = signal.back.popleft()
            elif site != signal.goal:
                other = self._next(site, signal.goal)
            else:
                # A moving addressee leaves its next reached participation.
                owner = signal.source if signal.kind.endswith('_reply') else signal.target
                if self._resident(site, owner) is not None:
                    self.local_mail[site].append(signal)
                    return
                other = self.forwarding[site].get(owner)
                if other is None:
                    raise RuntimeError(f'Continuation {signal.kind} has no local recipient at {site}')
                signal.goal = other
        if not self.graph.adjacent(site, other):
            raise AssertionError('A continuation skipped an intermediate return')
        if signal.kind == 'field':
            self.field_crossings[signal.source,site,other]+=1
        outgoing[other].append(signal)

    def _reply(self, site, signal, outgoing, kind):
        signal.kind = kind
        signal.back = deque(reversed(signal.trail[:-1]))
        signal.goal = signal.trail[0]
        self.send(site, signal, outgoing)

    def _field_word(self, site, signal):
        key = signal.source, signal.payload, site
        if key not in self.sector_ports:
            permutation = signal.payload
            self.sector_ports[key] = deque(other for a in range(4) for b in range(4) if a != b
                if (other := self.graph.through(site, (permutation[a], permutation[b]))) is not None)
        return self.sector_ports[key]

    def _resident(self, site, name):
        return next((body for body in self.at[site] if body.name == name), None)

    def _radiate(self, site, body, ports, outgoing, cause):
        for index, item in enumerate(ports):
            credit=item if isinstance(item,OpenReturn) else OpenReturn(item,cause)
            port=credit.port
            signal = Continuation('radiation', body.name, None, (cause, index), site, [site],
                                  port=port,payload=credit)
            self.radiation.append(dict(source=body.name, port=port, participant=credit.participant,
                                       cause=cause))
            other = self.graph.through(site, port)
            if other is None:
                self._return_radiation(site, signal, outgoing)
            else:
                self.send(site, signal, outgoing, other)

    def _return_radiation(self, site, signal, outgoing):
        self.outside.append(dict(port=signal.port, participant=signal.payload.participant,
                                 path=tuple(signal.trail)))
        participant = signal.payload.participant
        if participant is None:
            # Prepared external impulses are retained explicitly at the cut.
            self.external_remainders.append(signal)
            return
        label, _ = participant
        signal.kind = 'resource_reply'
        owner=self.pair_owners[label]
        signal.source = owner
        signal.target = owner
        signal.goal = self.initial_sites[owner]
        signal.back.clear()
        self.send(site, signal, outgoing)

    def _accept_participant(self, body, credit):
        label, _ = credit.participant
        self.returned_participants[label].append(credit)
        self._close_resource_pair(body,label)

    def _close_resource_pair(self,body,label):
        waiting=self.returned_participants.get(label,())
        if len(waiting) != 2:
            return
        if ({c.participant for c in waiting} != {(label,0),(label,1)} or
            waiting[0].port != tuple(reversed(waiting[1].port))):
            raise AssertionError('A source pair failed its tagged, oriented return')
        receipts={(d.issuer,d.owner) for c in waiting for d in c.debts}
        if not receipts <= self.settled_return_receipts:
            return
        self.settled_return_receipts.difference_update(receipts)
        del self.returned_participants[label]
        self.field_free[body.name].append(label)

    def _continue_field(self, site, signal, outgoing, returning=None):
        if signal.boundary_visits:
            name,center=signal.boundary_visits.popleft()
            signal.kind,signal.target,signal.goal='boundary',name,center
            signal.port=self.graph.port(center,site)
            signal.resume,signal.resume_index=site,len(signal.trail)-1
            self.send(site,signal,outgoing,center)
        elif site in self.graph.boundary:
            self._reply(site,signal,outgoing,'field_reply')
        else:
            signal.kind,signal.target='field',None
            if returning is not None:
                returning[signal.source,signal.payload].append(signal)
            else:
                for other,branch in distribute_word(self._field_word(site,signal),[signal]).items():
                    self.send(site,branch[0],outgoing,other)

    def _arrive(self, site, previous, signal, outgoing):
        if signal.kind == 'subscribe':
            self.boundaries[site][signal.source] = previous
            return
        if signal.kind == 'unsubscribe':
            if self.boundaries[site].get(signal.source) == previous:
                del self.boundaries[site][signal.source]
            return
        if signal.kind in ('body','collective'):
            arrivals=(signal.payload,) if signal.kind=='body' else signal.payload.children
            for body in arrivals:
                if isinstance(body,IncidenceBody):body.complete_transport(signal.label)
                for encounter in body.encounters:
                    if encounter.trail[-1]!=site:encounter.trail.append(site)
                self.forwarding[site].pop(body.name, None)
                for resident in self.at[site]:
                    self._meet(site, resident, body, outgoing)
                self.at[site].append(body)
                self.unregistered.add(body.name)
            return
        if signal.kind in ('radiation','resource_reply') and any(not d.complete for d in signal.payload.debts):
            debt = next(d for d in signal.payload.debts if not d.complete)
            event=debt.advance()
            self.return_debt_events.append(dict(kind='remote_half',issuer=debt.issuer,owner=debt.owner,site=site,event=event))
            # The same continuation remains at the reached participation.
            self.local_mail[site].append(signal)
            return
        if signal.kind in ('radiation','resource_reply'):
            for debt in signal.payload.debts:
                if debt.complete and not debt.dispatched:
                    debt.dispatched=True
                    self.return_debt_events.append(dict(kind='receipt_sent',issuer=debt.issuer,owner=debt.owner,site=site))
                    receipt=Continuation('return_receipt',signal.source,debt.issuer,
                        ('debt',debt.owner),self.initial_sites[debt.issuer],[site],
                        payload=(debt,self.pair_owners[signal.payload.participant[0]]))
                    self.send(site,receipt,outgoing)
        signal.trail.append(site)
        if signal.kind == 'field_resume':
            if signal.back or site != signal.resume:
                self.send(site,signal,outgoing)
            else:
                self._continue_field(site,signal,outgoing)
            return
        if signal.kind == 'radiation':
            other = self.graph.through(site, signal.port)
            if other is None:
                self._return_radiation(site, signal, outgoing)
            else:
                self.send(site, signal, outgoing, other)
            return
        if signal.kind == 'field':
            self.field_visits[signal.source, site] += 1
            self.work[site].append(LocalReturn(signal, residents=signal.cargo))
            for body in self.at[site]:
                if body.name != signal.source:
                    self.foreign_holds[body.name, signal.source] += 1
            return
        recipient = signal.source if signal.kind.endswith('_reply') else signal.target
        body = self._resident(site, recipient)
        if body is None or signal.back:
            self.send(site, signal, outgoing)
            return
        if signal.kind == 'read':
            signal.payload = dict(returns=self.returns[body.name], contacts=self.contacts[body.name],
                                  site=self.graph.addresses[site], signature=body.cores[0].signature(),
                                  path=signal.trail[:],
                                  gate_residues={f'{a}>{b}':(-list(gate).index(body.gate_seam))%len(gate)
                                                 for (a,b),gate in body.motion_gate.items()},
                                  transport_passages={f'{a}>{b}':self.transport_passages[body.name,(a,b)]
                                                       for a,b in body.motion_gate},
                                  pending_transfers=[getattr(p,'port',p) for p in body.pending_steps])
            signal.payload['source_emissions']=self.source_emissions[body.name]
            signal.payload['received_directions']=[(source,port,n)
                for (target,source,port),n in sorted(self.received_directions.items())
                if target==body.name]
            if isinstance(body, IncidenceBody):
                signal.payload['return_orbits']=body.orbit_reading()
                signal.payload['pending_return_claims']=[dict(owner=p.owner,port=p.port,returned_cut=p.returned_cut) for p in body.pending_steps]
            if self.work_observer is not None:
                signal.payload['work_reading']=self.work_observer.reading(body)
            if body.radial is not None:
                signal.payload['retention_reading'] = body.retention_reading()
            self.signals.append(dict(kind='received', source=signal.source, target=body.name,
                                     label=signal.label, path=signal.trail[:], reading=signal.payload))
            self._reply(site, signal, outgoing, 'read_reply')
        elif signal.kind == 'read_reply':
            self.reader.receive(self, signal)
            self.signals.append(dict(kind='replied', source=signal.source, target=signal.target,
                                     label=signal.label, path=signal.trail[:],
                                     reference_returns=self.returns[body.name]))
        elif signal.kind == 'field_reply':
            self.field_free[body.name].append(signal.label)
        elif signal.kind == 'resource_reply':
            self._accept_participant(body,signal.payload)
        elif signal.kind == 'return_receipt':
            debt,source_owner=signal.payload
            debt.acknowledge()
            self.return_debt_events.append(dict(kind='receipt_delivered',issuer=debt.issuer,owner=debt.owner,
                path=tuple(signal.trail),half_returns=len(debt.trace)))
            if isinstance(body,IncidenceBody):
                for caller,_ in debt.trace:
                    if caller in body.open_orbits:
                        body.orbit_passages[caller]=body.orbit_passages.get(caller,0)+1
            confirmation=Continuation('debt_settled',body.name,source_owner,
                ('debt',debt.owner),self.initial_sites[source_owner],[site],
                payload=(debt.issuer,debt.owner))
            self.send(site,confirmation,outgoing)
        elif signal.kind == 'debt_settled':
            self.return_debt_events.append(dict(kind='source_receipt_delivered',owner=signal.payload,path=tuple(signal.trail)))
            self.settled_return_receipts.add(signal.payload)
            _,participant=signal.payload
            self._close_resource_pair(body,participant[0])
        elif signal.kind in ('boundary','impact'):
            body.encounters.append(signal)

    def _encounter(self,site,body,signal,outgoing):
        if signal.kind == 'boundary':
            # Incoming pair occupies the body participation; its previous
            # resident pair continues the source's unfinished return.
            if self.field_free[body.name]:
                replacement=self.field_free[body.name].popleft()
                origin = (signal.source, signal.label, tuple(signal.trail))
                if body.radial is None:
                    body.hold((signal.source, signal.label, signal.port))
                    cancelled = body.retain(signal.port, origin, signal.cargo[0])
                else:
                    self._admit_radial(body, OpenReturn(signal.port, origin, signal.cargo[0]))
                    cancelled = ()
                inverse = (signal.port[1], signal.port[0])
                partner = OpenReturn(inverse,('boundary_return',signal.source),signal.cargo[1])
                self._radiate(site, body, (partner, *cancelled), outgoing, 'boundary_return')
                self.foreign_holds[body.name, signal.source] += 1
                self.pair_owners[replacement]=signal.source
                signal.label=replacement
                signal.cargo=[(replacement,0),(replacement,1)]
            signal.kind='field_resume'
            signal.goal=signal.resume
            signal.back=deque(reversed(signal.trail[signal.resume_index:-1]))
            self.send(site,signal,outgoing)
        elif signal.kind == 'impact':
            origin = (signal.source, signal.label, tuple(signal.trail))
            if body.radial is None:
                cancelled=body.retain(signal.port,origin,signal.cargo[0])
                self._radiate(site,body,cancelled,outgoing,'impact_cancelled')
            else:
                self._admit_radial(body, OpenReturn(signal.port, origin, signal.cargo[0]))

    def _admit_radial(self, body, credit):
        if any(c.participant == credit.participant for c in body.open_steps):
            raise ValueError('An already retained continuation cannot arrive twice')
        before = body.retained_ports()
        body.radial.admit(credit)
        if isinstance(credit.origin,tuple):
            self.received_directions[body.name,credit.origin[0],credit.port]+=1
        if isinstance(body, IncidenceBody):body.synchronize()
        from .spatial_energy import spatial_work
        self.radial_events.append(dict(kind='admitted', body=body.name,
            participant=credit.participant, port=credit.port,
            balance=spatial_work(before, body.retained_ports())))

    def _radial_step(self, site, body, outgoing):
        event = body.radial.advance()
        self.contacts[body.name] += 1
        self.evaluated_body_contacts[body.name] += 1
        before = body.retained_ports() + tuple(c.port for c in event.emitted)
        if isinstance(body,IncidenceBody):
            cancelled = body.accept_radial_release(event.emitted)
            self._radiate(site,body,cancelled,outgoing,'radial_return')
        else:
            for credit in event.emitted:
                cancelled = body.retain(credit.port, credit.origin, credit.participant)
                self._radiate(site, body, cancelled, outgoing, 'radial_return')
        from .spatial_energy import spatial_work
        self.radial_events.append(dict(kind='turned', body=body.name, ring=event.ring,
            before=event.before, after=event.after, settled=event.settled, outer_return=bool(event.emitted),
            emitted=[c.participant for c in event.emitted],
            balance=spatial_work(before,body.retained_ports())))

    def _meet(self, site, resident, arrived, outgoing):
        if resident.parent is not None and resident.parent == arrived.parent:
            return
        if isinstance(resident,IncidenceBody):
            # A phase label alone cannot discharge an actual outstanding cut.
            # Preserve both organisms and their orbits through this contact.
            # Capture/scattering of the whole organisms requires an additional
            # shared-return construction, kept separate from radial admission.
            self.meetings.append(dict(first=resident.name,second=arrived.name,
                site=self.graph.addresses[site],outcome='preserved_unfinished_returns',
                first_signature=resident.cores[0].signature(),
                second_signature=arrived.cores[0].signature()))
            return
        same = resident.cores[0].signature() == arrived.cores[0].signature()
        exchangeable=(len(resident.cores)==len(arrived.cores)
                      and resident.parent is None and arrived.parent is None)
        event = dict(first=resident.name, second=arrived.name, site=self.graph.addresses[site],
                     first_signature=resident.cores[0].signature(),
                     second_signature=arrived.cores[0].signature(),
                     outcome='common_return' if same else
                         ('exchange_open_continuations' if exchangeable else 'distinct_return_rates_pass'))
        self.meetings.append(event)
        if same:
            # Retain every child occurrence in a FIFO, including several
            # returns of the same child before its partner returns.
            names = {resident.name, arrived.name}
            for body in (resident, arrived):
                if body.parent is not None:
                    names.update(body.parent)
            parent = tuple(sorted(names))
            predecessors=tuple(self.collectives[old] for old in sorted({body.parent for body in
                (resident,arrived) if body.parent is not None}) if old in self.collectives)
            queues = self.common.setdefault(parent, {name: deque() for name in parent})
            for body in (resident, arrived):
                old = body.parent
                if old is not None and old != parent:
                    self.collectives.pop(old,None)
                    previous = self.common.pop(old, {})
                    for name, waiting in previous.items():
                        queues[name].extend(waiting)
                body.parent = parent
            for name in parent:
                self.bodies[name].parent = parent
            self.collectives[parent]=CollectivePeriod([self.bodies[name] for name in parent],predecessors)
            event['retained_work']=self.collectives[parent].energy_reading()
        elif exchangeable:
            resident.open_steps, arrived.open_steps = arrived.open_steps, resident.open_steps
        # A contact is a handover of retained continuations. Tagged internal
        # cycles keep their own residents; there is no bitwise identity test.

    def _emit_field_sector(self, site, body, sector, outgoing, origin):
        if not self.field_free[body.name]:
            return
        port = sector[0], sector[1]
        other = self.graph.through(site, port)
        if other is None:
            return
        label = self.field_free[body.name].popleft()
        signal = Continuation('field', body.name, None, label, site, [site], payload=sector,
                              cargo=[(label,0),(label,1)])
        self.send(site, signal, outgoing, other)
        self.source_emissions[body.name] += 1
        self.source_origins[body.name,origin] += 1

    def _named_source_returns(self, site, body, outgoing):
        # Candidate coupling: each reached named encounter can hand an actual
        # available pair to the next sector of the external return word.
        # The source reads the closure event, never a work/count threshold.
        gate = self.emission_gates[body.name]
        for caller,key in body.last_closed_encounters:
            self.source_closed_encounters[body.name] += 1
            sector=gate[0]
            gate.rotate(-1)
            self._emit_field_sector(site,body,sector,outgoing,'named_return')

    def _body_return(self, site, body, outgoing):
        transfer=self._transport_half(body)
        if self.work_observer is not None and body.parent is None and self.motion_enabled:
            self.work_observer.close(body)
        self.returns[body.name] += 1
        self.reader.returned(self, body, site, outgoing)
        if self.impacts[body.name] and self.field_free[body.name]:
            target,port=self.impacts[body.name].popleft()
            label = self.field_free[body.name].popleft()
            signal=Continuation('impact',body.name,target,label,self.initial_sites[target],
                                [site],port=port,cargo=[(label,1)])
            body.encounters.append(Continuation('impact',body.name,body.name,label,site,[site],
                                    port=(port[1],port[0]),cargo=[(label,0)]))
            self.send(site,signal,outgoing)
        if body.parent is not None:
            parent = body.parent
            self.collectives[parent].receive(body,'return')
            self.common[parent][body.name].append((body.name, tuple(body.cores[0].word)))
            while all(self.common[parent][name] for name in parent):
                for name in parent:
                    self.common[parent][name].popleft()
                self.common_returns[parent] += 1
        if self.source_rule=='body_return':
            gate = self.emission_gates[body.name]
            gate.rotate(-1)
            if self.field_enabled and gate[0] == self.sectors[0] and len(self.field_free[body.name]) >= len(gate):
                for sector in gate:
                    self._emit_field_sector(site,body,sector,outgoing,'body_return')
        self._release_transfer(site,body,transfer,outgoing)

    def _transport_half(self,body):
        if not self.motion_enabled or body.parent is not None:return None
        if not isinstance(body, IncidenceBody):
            for credit in body.open_steps:self.transport_passages[body.name,credit.port]+=1
        return body.transport_half()

    def _release_transfer(self,site,body,claim,outgoing):
        if claim is not None:
            port=getattr(claim,'port',claim)
            other=self.graph.through(site,port)
            if other is not None:self._transfer(site,other,body,port,outgoing,claim)
            else:body.pending_steps.appendleft(claim)

    def _half_return(self,site,body,outgoing):
        if self.work_observer is not None and body.parent is None and self.motion_enabled:
            self.work_observer.begin(body,self.returns[body.name])
        port=None if isinstance(body,IncidenceBody) else self._transport_half(body)
        while body.encounters:
            self._encounter(site,body,body.encounters.popleft(),outgoing)
        if isinstance(body,IncidenceBody):port=self._transport_half(body)
        if body.parent is not None:self.collectives[body.parent].receive(body,'half')
        self._release_transfer(site,body,port,outgoing)

    def _transfer_collective(self,site,other,group,port,outgoing):
        for body in group.children:
            for neighbor in self.graph.neighbors[site]:
                outgoing[neighbor].append(Continuation('unsubscribe',body.name,None,'',neighbor))
            self.at[site].remove(body)
            self.forwarding[site][body.name]=other
            self.movements.append(dict(body=body.name,before=site,after=other,port=port,
                                       own_returns=self.returns[body.name],collective=group.names))
        signal=Continuation('collective',group.names[0],group.names[0],'transfer',other,
                            [site],payload=group,port=port)
        self.send(site,signal,outgoing,other)

    def _transfer(self, site, other, body, port, outgoing, claim=None):
        for neighbor in self.graph.neighbors[site]:
            outgoing[neighbor].append(Continuation('unsubscribe', body.name, None, '', neighbor))
        self.at[site].remove(body)
        self.forwarding[site][body.name] = other
        signal = Continuation('body', body.name, body.name, claim if isinstance(body,IncidenceBody) else 'transfer', other,
                              [site], payload=body, port=port)
        self.send(site, signal, outgoing, other)
        event=dict(body=body.name,before=site,after=other,port=port,own_returns=self.returns[body.name])
        if hasattr(claim,'owner'):
            event.update(continuation=claim.owner,returned_cut=claim.returned_cut)
        self.movements.append(event)

    def exchange(self, site, incoming):
        outgoing = defaultdict(list)
        local = tuple(self.local_mail[site])
        self.local_mail[site].clear()
        for signal in local:
            self._arrive(site, site, signal, outgoing)
        for previous, signal in incoming:
            self._arrive(site, previous, signal, outgoing)
        for body in self.at[site]:
            if body.name in self.unregistered:
                for neighbor in self.graph.neighbors[site]:
                    outgoing[neighbor].append(Continuation('subscribe', body.name, None, '', neighbor))
                self.unregistered.remove(body.name)
        blocked_by = set()
        returning = defaultdict(list)
        for task in list(self.work[site]):
            blocked_by.add(task.continuation.source)
            a, b = task.contacts.popleft()
            task.residents[a], task.residents[b] = task.residents[b], task.residents[a]
            if not task.contacts:
                self.work[site].remove(task)
                task.closed = True
                signal = task.continuation
                # Shared boundaries are visited successively by the actual
                # resident pair. Its oriented word fixes the encounter order.
                targets = [(tuple(signal.payload.index(axis) for axis in self.graph.port(site,center)), name, center)
                           for name, center in self.boundaries[site].items()
                           if name != signal.source]
                signal.boundary_visits=deque((name,center) for _,name,center in sorted(targets))
                self._continue_field(site,signal,outgoing,returning)
        for signals in returning.values():
            branches=distribute_word(self._field_word(site,signals[0]),signals,folded=self.folded)
            for other,branch in branches.items():
                for signal in branch:
                    self.send(site,signal,outgoing,other)
        for body in self.at[site][:]:
            if not blocked_by - {body.name}:
                if body.radial is not None and body.radial.busy:
                    # The enclosing body waits for the reached child's actual
                    # quarter turn. Host counters never authorize this action.
                    self._radial_step(site, body, outgoing)
                    continue
                if self.motion_enabled and body.pending_steps and body.parent is None:
                    claim = body.pending_steps.popleft()
                    port = getattr(claim,'port',claim)
                    other = self.graph.through(site, port)
                    if other is not None:
                        self._transfer(site, other, body, port, outgoing,claim)
                        continue
                    body.pending_steps.appendleft(claim)
                circulating = body.radial is not None and body.radial.returning is not None
                named_source=self.field_enabled and self.source_rule=='named_return'
                event=(body.advance(expose_closed_encounters=named_source)
                       if isinstance(body,IncidenceBody) else body.advance())
                if named_source:
                    self._named_source_returns(site,body,outgoing)
                if isinstance(body, IncidenceBody):
                    self.contacts[body.name] += body.last_microcontacts
                    self.evaluated_body_contacts[body.name] += body.last_microcontacts
                else:
                    self.contacts[body.name] += 1 if circulating else len(body.cores)
                    self.evaluated_body_contacts[body.name] += 1 if self.folded or circulating else len(body.cores)
                if event=='half':
                    self._half_return(site,body,outgoing)
                elif event=='return':
                    self._body_return(site, body, outgoing)
                elif isinstance(body, IncidenceBody):
                    self._release_transfer(site,body,self._transport_half(body),outgoing)
        # A parent relocates once, only after all participating children have
        # supplied their return. None of the children is copied or left behind.
        for parent in sorted({body.parent for body in self.at[site] if body.parent is not None}):
            group=self.collectives[parent]
            if self.motion_enabled and group.pending and all(body in self.at[site] for body in group.children):
                port=group.pending[0]
                other=self.graph.through(site,port)
                if other is not None:
                    group.pending.popleft()
                    self._transfer_collective(site,other,group,port,outgoing)
        return outgoing

    def advance(self):
        return self.network.act(self.native_exchange if isinstance(self.network,NativePorts) else self.exchange)

    def fold_quiet_rounds(self, action_budget):
        """Continue the coupled world up to, strictly before, its next event.

        Body clocks and carrier routing are composed from their current words.
        Every external encounter and every enclosing-body event still passes
        through exchange. No future arrival is supplied as an input schedule.
        """
        cyclic = isinstance(self.network,CyclicPorts) or (isinstance(self.network,NativePorts) and self.network.cyclic)
        if (not self.folded or not self.world_folding or not cyclic
                or (self.field_enabled and self.source_rule=='named_return')
                or self.contact_rule!='incidence' or self.work_observer is not None
                or self.unregistered or any(self.work) or any(self.local_mail)
                or not self.network.quiet_seam()):
            return 0
        from .private_incidence import next_causal_event, advance_before_event
        try:
            bounds = [next_causal_event(body) for body in self.bodies.values()]
        except ValueError:
            return 0
        rounds = min(action_budget // len(self.graph.addresses), min(bounds)-1)
        if rounds <= 0:
            return 0
        # Read all bounds before mutating any component of the joint state.
        actions = self.network.advance_quiet_rounds(rounds)
        for body in self.bodies.values():
            self.contacts[body.name] += advance_before_event(body,rounds)
        self.folded_world_actions += actions
        self.world_folds += 1
        return actions

    def native_exchange(self,site,incoming):
        outgoing=self.exchange(site,incoming)
        active=bool(self.at[site] or self.work[site] or self.local_mail[site])
        return outgoing,active,self.reader.complete

    def locations(self):
        found = {body.name: site for site, bodies in enumerate(self.at) for body in bodies}
        for queue in self.network.channels.values():
            for envelope in queue:
                for signal in envelope.continuations:
                    if signal.kind == 'body':
                        found[signal.payload.name] = signal.goal
                    elif signal.kind=='collective':
                        found.update({body.name:signal.goal for body in signal.payload.children})
        return found

    def inventory_conserved(self):
        locations = [body.name for bodies in self.at for body in bodies]
        locations.extend(signal.payload.name for queue in self.network.channels.values() for e in queue
                         for signal in e.continuations if signal.kind == 'body')
        locations.extend(body.name for queue in self.network.channels.values() for e in queue
                         for signal in e.continuations if signal.kind=='collective' for body in signal.payload.children)
        measure = self.participation_balance()
        return (sorted(locations) == sorted(self.bodies) and self.network.inventory()
                and measure['identities_conserved']
                and all(body.identity() == self.original_identities[name] for name, body in self.bodies.items()))

    def participation_balance(self):
        """Read actual ownership, including partial pair returns and transit.

        The positive measure counts participants; it is not identified with
        a mechanical energy until a work/transport relation is established.
        """
        units = defaultdict(list)
        units['source_closed'] = [(label,member) for free in self.field_free.values()
                                  for label in free for member in (0,1)]
        credits = []
        for body in self.bodies.values():
            for credit in getattr(body,'bound_steps',()):
                credits.append(credit)
                units['body_bound'].append(credit.participant)
            for credit in body.open_steps:
                credits.append(credit)
                if credit.participant is not None:
                    units['body_directed'].append(credit.participant)
            if body.radial is not None:
                held = body.radial.inventory()
                credits.extend(held)
                units['body_radial'].extend(c.participant for c in held)
        for waiting in self.returned_participants.values():
            credits.extend(waiting)
            units['source_waiting'].extend(c.participant for c in waiting)
        all_signals=[signal for queue in self.network.channels.values() for e in queue
                     for signal in e.continuations]+[signal for mail in self.local_mail for signal in mail]
        all_signals += [signal for body in self.bodies.values() for signal in body.encounters]
        for signal in all_signals:
            if signal.kind in ('field','field_reply','field_resume','boundary','impact'):
                units['in_transfer'].extend(signal.cargo)
                if signal.kind == 'impact':
                    credits.append(OpenReturn(signal.port,'in_transfer',signal.cargo[0]))
            elif signal.kind in ('radiation','resource_reply'):
                credits.append(signal.payload)
                units['outgoing'].append(signal.payload.participant)
        for work in self.work:
            for task in work:
                units['mediator_held'].extend(task.residents)
        credits.extend(signal.payload for signal in self.external_remainders)
        actual = [participant for group in units.values() for participant in group]
        expected = [(label,member) for label in self.field_inventory for member in (0,1)]
        charge = [0]*4
        for credit in credits:
            give,receive = credit.port
            charge[give] -= 1
            charge[receive] += 1
        return dict(by_ownership={kind:len(group) for kind,group in units.items()},
                    total=len(actual),initial=len(expected),
                    identities_conserved=Counter(actual)==Counter(expected),
                    directed_charge=charge)

    def report(self):
        locations = self.locations()
        balance = self.participation_balance()
        return dict(contact_rule=self.contact_rule, source_rule=self.source_rule,
            clocks=self.reader.report(), returns=dict(self.returns), contacts=dict(self.contacts),
            sites={name: self.graph.addresses[site] for name, site in locations.items()},
            initial_sites={name: self.graph.addresses[site] for name, site in self.initial_sites.items()},
            movements=self.movements, meetings=self.meetings,
            open_steps={name: [dict(port=c.port,origin=c.origin,participant=c.participant) for c in body.open_steps] for name, body in self.bodies.items()},
            evaluated_body_contacts=dict(self.evaluated_body_contacts),
            common_returns={'+'.join(names): count for names, count in self.common_returns.items()},
            radiation_emitted=len(self.radiation), radiation_reached_cut=len(self.outside),
            foreign_holds={f'{name}<-{other}': n for (name, other), n in self.foreign_holds.items()},
            source_emissions=dict(self.source_emissions),
            source_closed_encounters=dict(self.source_closed_encounters),
            source_origins={f'{name}:{origin}':n for (name,origin),n in self.source_origins.items()},
            participants_conserved=self.inventory_conserved(), signals=self.signals,
            directed_exchange_charge=balance['directed_charge'],
            positive_participation_balance=balance,
            return_work=self.work_observer.report() if self.work_observer is not None else None,
            radial_events=self.radial_events,return_debt_events=self.return_debt_events,
            retention={name:body.retention_reading() for name,body in self.bodies.items()} if self.contact_rule in ('incidence','radial') else {},
            received_directions=[(target,source,port,n) for (target,source,port),n in sorted(self.received_directions.items())],
            field_crossings=[(source,a,b,n) for (source,a,b),n in sorted(self.field_crossings.items())],
            return_orbits={name:body.orbit_reading() for name,body in self.bodies.items()} if self.contact_rule=='incidence' else {},
            collective_work={'+'.join(names):group.energy_reading() for names,group in self.collectives.items()},
            retained_internal_participants={name:len(body.identity()) for name,body in self.bodies.items()},
            pair_distances={f'{a}:{b}': self.graph.separation(locations[a], locations[b])
                            for a in self.bodies for b in self.bodies if a < b})


class RadialReturnParticles(ReturnParticles):
    """Earlier radial admission with the fixed transport gate, as a control."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs, contact_rule='radial')


class DirectReturnParticles(ReturnParticles):
    """Fixed-internal-word recoil control used by the earlier measurements."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs, contact_rule='direct')


def run(world, event_budget=2_000_000):
    events = 0
    if (isinstance(world.network,NativePorts) and world.network.cyclic
            and world.folded and world.world_folding):
        while not world.reader.complete and events < event_budget:
            folded=world.fold_quiet_rounds(event_budget-events)
            if folded:
                events += folded
                continue
            remaining=len(world.graph.addresses)-world.network.phase
            events+=world.network.run(world.native_exchange,min(remaining,event_budget-events))
    elif isinstance(world.network,NativePorts):
        if not world.reader.complete:
            events=world.network.run(world.native_exchange,event_budget)
    else:
        while not world.reader.complete and events < event_budget:
            folded=world.fold_quiet_rounds(event_budget-events)
            if folded:
                events += folded
                continue
            world.advance()
            events += 1
    result = world.report()
    result['executed_local_returns'] = events
    result['budget_exhausted'] = not world.reader.complete
    return result

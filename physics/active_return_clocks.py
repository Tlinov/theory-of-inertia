"""Clock readouts routed through the executed handovers of active wholes.

A signal is an observing mark on a real continuation. At an actual meeting
the incoming mark passes to the displaced owner. Reading and replying require
that meeting, including every intermediate owner. Marks never choose a route,
create an arrival or resume a held child. This is a causal measuring protocol,
not yet a model of a separately constituted light pulse.
"""
from collections import Counter
from dataclasses import dataclass, field

from .active_returns import Exchange, Returned


@dataclass
class Signal:
    name: str
    target: str
    carrier: str
    reply: bool = False
    path: list = field(default_factory=list)
    reading: dict | None = None


class ActiveClockComparison:
    def __init__(self, reference, targets, count):
        if type(count) is not int or count < 1:
            raise ValueError('The comparison spans positive whole reference returns')
        self.reference, self.targets, self.count = reference, tuple(targets), count
        if reference in targets or len(set(targets)) != len(targets) or not targets:
            raise ValueError('Compare distinct participants with one reference')
        self.returns, self.contacts = Counter(), Counter()
        self.pending, self.sent, self.received = [], {}, {}
        self.transmissions = []
        self.observed_events = 0

    @property
    def completed(self):
        return all((name, target) in self.received
                   for name in ('begin', 'end') for target in self.targets)

    def _send(self, name):
        self.sent[name] = self.returns[self.reference]
        self.transmissions.append(dict(name=name, sender=self.reference,
            own_return=self.sent[name], event=self.observed_events))
        self.pending.extend(Signal(name, target, self.reference) for target in self.targets)

    def observe(self, events):
        for event in events:
            self.observed_events += 1
            if isinstance(event, Returned):
                self.returns[event.owner] += 1
                if event.owner == self.reference:
                    if 'begin' not in self.sent:
                        self._send('begin')
                    elif 'end' not in self.sent and self.returns[self.reference] == self.sent['begin']+self.count:
                        self._send('end')
            if not isinstance(event, Exchange):
                continue
            self.contacts[event.owner] += 1
            previous, self.pending = self.pending, []
            for signal in previous:
                if signal.carrier != event.arrived:
                    self.pending.append(signal)
                    continue
                signal.path.append(dict(owner=event.owner, participation=event.participation,
                    arrived=event.arrived, displaced=event.displaced, event=self.observed_events))
                destination = self.reference if signal.reply else signal.target
                # The mark continues on the actual resident displaced here.
                signal.carrier = event.displaced
                if event.displaced != destination:
                    self.pending.append(signal)
                elif signal.reply:
                    self.received[signal.name, signal.target] = dict(reading=signal.reading,
                        reply_path=signal.path, received_at_reference_return=self.returns[self.reference])
                else:
                    reading = dict(own_returns=self.returns[signal.target],
                        contacts=self.contacts[signal.target], outward_path=signal.path)
                    self.pending.append(Signal(signal.name, signal.target, event.displaced,
                                               reply=True, reading=reading))

    def report(self):
        readings = []
        if self.completed:
            for target in self.targets:
                begin, end = (self.received[name, target] for name in ('begin', 'end'))
                readings.append(dict(period=target,
                    own_returns=end['reading']['own_returns']-begin['reading']['own_returns'],
                    contacts=end['reading']['contacts']-begin['reading']['contacts'],
                    reference_returns=self.sent['end']-self.sent['begin'], begin=begin, end=end))
        return dict(completed=self.completed, transmissions=self.transmissions,
                    readings=readings, pending=len(self.pending),
                    scope='Actual relay paths and intrinsic return events; observational marks do not drive contacts')

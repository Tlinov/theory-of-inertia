"""Causal marks carried by actual conserved participants in the same run.

This is an observing protocol, not a controller of the continuation law.
The metadata rides the named participant through actual arrivals. Replies
attach to the displaced resident and can be read only when it reaches C.
"""
from dataclasses import dataclass, field

from .return_forms import ReturnObserver


@dataclass
class Mark:
    name: str
    target: str
    carrier: str
    path: list = field(default_factory=list)
    reply: bool = False
    reading: dict | None = None


class CausalComparison:
    def __init__(self, world, reference, targets, count):
        if type(count) is not int or count < 1:
            raise ValueError('The comparison spans a positive number of reference returns')
        self.reference, self.targets, self.count = reference, tuple(targets), count
        self.observers = {name: ReturnObserver(world, name) for name in (reference, *targets)}
        self.sites = {name: frozenset(o.sites) for name, o in self.observers.items()}
        self.pending, self.received, self.sent = [], {}, {}
        self.transmissions = []

    @property
    def completed(self):
        return all((mark, target) in self.received for mark in ('begin', 'end') for target in self.targets)

    def _send(self, world, mark):
        owner = self.reference
        carrier = world.passages[owner].resident.identity
        self.sent[mark] = self.observers[owner].returns
        for target in self.targets:
            self.pending.append(Mark(mark, target, carrier))
        self.transmissions.append(dict(mark=mark, sender=owner, carrier=carrier,
                                       own_return=self.sent[mark]))

    def observe(self, world, event):
        old_reference = self.observers[self.reference].returns
        for observer in self.observers.values():
            observer.observe(world, event)
        # Deliver only envelopes present before this event. A reply belongs to
        # the actually released participant; it cannot arrive in the same event.
        previous, self.pending = self.pending, []
        for message in previous:
            delivered = False
            for site, arrived, released in zip(event.sites, event.arrived, event.released):
                if arrived.identity != message.carrier:
                    continue
                message.path.append(dict(site=site, carrier=arrived.identity))
                destination = self.reference if message.reply else message.target
                if site in self.sites[destination]:
                    delivered = True
                    if message.reply:
                        self.received[message.name, message.target] = dict(
                            reading=message.reading, reply_path=message.path,
                            received_at_reference_return=self.observers[self.reference].returns)
                    else:
                        observer = self.observers[message.target]
                        reading = dict(own_returns=observer.returns, contacts=observer.contacts,
                                       reached=site, outward_path=message.path)
                        self.pending.append(Mark(message.name, message.target, released.identity,
                                                 reply=True, reading=reading))
                    break
            if not delivered:
                self.pending.append(message)
        current = self.observers[self.reference].returns
        if current != old_reference:
            if 'begin' not in self.sent:
                self._send(world, 'begin')
            elif 'end' not in self.sent and current == self.sent['begin'] + self.count:
                self._send(world, 'end')

    def report(self):
        readings = []
        if self.completed:
            for name in self.targets:
                begin = self.received['begin', name]
                end = self.received['end', name]
                readings.append(dict(period=name,
                    own_returns=end['reading']['own_returns']-begin['reading']['own_returns'],
                    contacts=end['reading']['contacts']-begin['reading']['contacts'],
                    reference_returns=self.sent['end']-self.sent['begin'],
                    begin=begin, end=end))
        return dict(completed=self.completed, transmissions=self.transmissions, readings=readings,
                    pending=len(self.pending),
                    interpretation='Signal-defined return ratios in this executed causal history; no universal lapse law')

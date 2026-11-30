"""Clock marks and replies are continuations between periods in one world."""
from collections import deque


class ClockComparison:
    def __init__(self, reference, targets, returns, prepare_returns=0):
        if returns < 1:
            raise ValueError('A comparison needs a positive reference return word')
        self.reference, self.targets = reference, tuple(targets)
        self.word = deque(['continue']*(returns-1)+['end'])
        if prepare_returns<0:raise ValueError('Preparation must be an owned nonnegative return word')
        self.preparation=deque(['wait']*prepare_returns)
        self.stage = 'new'
        self.sent = {}
        self.readings = {}
        self.replies = {}
        self.reply_cuts = {}

    @property
    def complete(self):
        return all((mark, name) in self.readings for mark in ('begin', 'end') for name in self.targets)

    def returned(self, world, body, site, outgoing):
        if body.name != self.reference:
            return
        if self.stage=='new' and self.preparation:
            self.preparation.popleft()
            return
        mark = None
        if self.stage == 'new':
            mark, self.stage = 'begin', 'between'
        elif self.stage == 'between' and self.word.popleft() == 'end':
            mark, self.stage = 'end', 'waiting'
        if mark is not None:
            self.sent[mark] = world.returns[body.name]
            for target in self.targets:
                signal = world.continuation('read', body.name, target, mark,
                                      world.initial_sites[target], [site])
                world.send(site, signal, outgoing)

    def receive(self, world, signal):
        key = signal.label, signal.target
        self.readings[key] = signal.payload
        self.replies[key] = world.returns[self.reference]
        reference=world.bodies[self.reference]
        if hasattr(reference,'clock_cut'):
            self.reply_cuts[key]=reference.clock_cut()

    def report(self):
        rows = []
        if self.complete:
            for name in self.targets:
                begin, end = self.readings['begin', name], self.readings['end', name]
                rows.append(dict(period=name, own_returns=end['returns']-begin['returns'],
                    internal_contacts=end['contacts']-begin['contacts'],
                    begin=begin, end=end,
                    reference_interval_bounds=[self.sent['end']-self.replies['begin', name],
                                               self.replies['end', name]-self.sent['begin']],
                    replies_at_reference=[self.replies['begin', name], self.replies['end', name]]))
        if self.reply_cuts:
            for row in rows:
                row['reply_reference_cuts']=[self.reply_cuts[mark,row['period']] for mark in ('begin','end')]
        return dict(completed=self.complete, reference=self.reference,
                    sent_at_own_returns=self.sent,
                    reference_window=self.sent.get('end', 0)-self.sent.get('begin', 0), readings=rows)



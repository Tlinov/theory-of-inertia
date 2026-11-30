"""Learned private return actions, cut at every exposed constituent."""
from dataclasses import dataclass, replace

from .active_returns import ActivePeriod, Returned


def descendants(period):
    yield period
    for member in period.members():
        if isinstance(member, ActivePeriod):
            yield from descendants(member)


@dataclass(frozen=True)
class RetainedReturn:
    owner: str
    boundary: tuple
    events: tuple
    participating_periods: frozenset

    def applicable(self, period, exposed=()):
        return (period.identity == self.owner and period.formed and period.closed and
                period.physical() == self.boundary and
                all(p.formed for p in descendants(period)) and
                self.participating_periods.isdisjoint(exposed))

    def apply(self, period, exposed=()):
        if not self.applicable(period, exposed):
            raise ValueError('An open, changed or exposed return must execute its reached contacts')
        return self.events


def reach_return(period, *, limit=100000):
    """Observer horizon only: the period itself emits its return."""
    events = []
    for _ in range(limit):
        reached = period.step()
        events.extend(reached)
        if any(isinstance(e, Returned) and e.owner == period.identity for e in reached):
            return tuple(events)
    raise RuntimeError('The observation horizon ended with an unresolved continuation')


def retain_return(period):
    """Record an actually closed action; never assume a width from a template.

A first arrival may settle a constituent that was already inside its own
return. Only the next identical intrinsic boundary can certify a reusable
whole-state return. This observation does not choose any contact or exit.
"""
    if not period.closed or not period.formed:
        reach_return(period)
    boundary = period.physical()
    events = reach_return(period)
    if period.physical() != boundary or not all(p.formed for p in descendants(period)):
        raise ValueError('This owned return has not restored a repeatable intrinsic organization')
    stable_events = tuple(replace(e, first_formation=False) if isinstance(e, Returned) else e for e in events)
    return RetainedReturn(period.identity, boundary, stable_events,
                          frozenset(p.identity for p in descendants(period)))


def learn_returns(period, *, limit=100000):
    """Learn child actions only from contacts allowed by the containing period.

No resident child is advanced separately for training. Its reached caller
permits every observed exchange. Recording begins at its first actual return;
the next identical boundary supplies a reusable, ordered action.
"""
    periods = {p.identity:p for p in descendants(period)}
    contents = {name:frozenset(p.identity for p in descendants(p)) for name,p in periods.items()}
    boundaries, traces, retained = {}, {name:[] for name in periods}, {}
    for _ in range(limit):
        for event in period.step():
            for name, contained in contents.items():
                if event.owner in contained:
                    traces[name].append(event)
            if isinstance(event, Returned):
                name = event.owner
                boundary = periods[name].physical()
                if boundaries.get(name) == boundary and all(periods[p].formed for p in contents[name]):
                    retained[name] = RetainedReturn(name, boundary, tuple(traces[name]), contents[name])
                boundaries[name] = boundary
                traces[name] = []
        if set(retained)==set(periods):
            return retained
    raise RuntimeError('Not every participating period has demonstrated a repeatable return')


def advance(period, retained=None, *, exposed=()):
    """One reached contact or a certified private child return.

Even an atomic child return resumes the actual waiting owner through the
returned side. Intermediate events remain ordered in the returned trace.
Expose a constituent whenever an outside contact or intermediate read may
occur there; that cut propagates through every containing retained action.
"""
    if period.departure is None:
        return period.step()
    child = period.carrier
    form = (retained or {}).get(child.identity)
    if form is not None and form.applicable(child, exposed):
        events = form.apply(child, exposed)
    else:
        events = advance(child, retained, exposed=exposed)
    returned = next((e for e in events if isinstance(e, Returned) and e.owner == child.identity), None)
    return events + (period._resume(returned) if returned is not None else ())

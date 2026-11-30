"""Composition of the translational effect carried by a return.

The two moments are supplied by the interaction law. This module does not
compute a Newtonian force integral or infer a new encounter. In particular,
an action measured on one trajectory is not automatically a repeatable law.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Callable


@dataclass(frozen=True)
class MotionState:
    coordinates: tuple[str, ...]
    position: tuple[Q, ...]
    velocity: tuple[Q, ...]

    def __post_init__(self):
        object.__setattr__(self, 'coordinates', tuple(self.coordinates))
        if (not self.coordinates or len(set(self.coordinates)) != len(self.coordinates)
                or len(self.position) != len(self.coordinates)
                or len(self.velocity) != len(self.coordinates)):
            raise ValueError('A motion cut retains every named coordinate and velocity')
        object.__setattr__(self, 'position', tuple(map(Q, self.position)))
        object.__setattr__(self, 'velocity', tuple(map(Q, self.velocity)))


@dataclass(frozen=True)
class MotionAction:
    coordinates: tuple[str, ...]
    duration: Q
    velocity_change: tuple[Q, ...]
    displacement: tuple[Q, ...]

    def __post_init__(self):
        object.__setattr__(self, 'coordinates', tuple(self.coordinates))
        if (not self.coordinates or len(set(self.coordinates)) != len(self.coordinates)
                or len(self.velocity_change) != len(self.coordinates)
                or len(self.displacement) != len(self.coordinates)):
            raise ValueError('Every moment has one entry per named coordinate')
        object.__setattr__(self, 'duration', Q(self.duration))
        object.__setattr__(self, 'velocity_change', tuple(map(Q, self.velocity_change)))
        object.__setattr__(self, 'displacement', tuple(map(Q, self.displacement)))
        if self.duration < 0:
            raise ValueError('A forward return has nonnegative duration')

    @classmethod
    def identity(cls, coordinates):
        return cls(coordinates, 0, (Q(0),)*len(coordinates), (Q(0),)*len(coordinates))

    def apply(self, state: MotionState) -> MotionState:
        if state.coordinates != self.coordinates:
            raise ValueError('The action must preserve the coordinate owners')
        return MotionState(self.coordinates,
            tuple(q+self.duration*v+k for q,v,k in zip(
                state.position, state.velocity, self.displacement)),
            tuple(v+j for v,j in zip(state.velocity, self.velocity_change)))

    def then(self, following: 'MotionAction') -> 'MotionAction':
        if self.coordinates != following.coordinates:
            raise ValueError('Composed actions must preserve the coordinate owners')
        return MotionAction(self.coordinates, self.duration+following.duration,
            tuple(a+b for a,b in zip(self.velocity_change, following.velocity_change)),
            tuple(a+following.duration*j+b for a,j,b in zip(
                self.displacement, self.velocity_change, following.displacement)))

    def repeated_affine_action(self, count: int) -> 'MotionAction':
        """Power of this SAME affine action; physical repeatability is not inferred.

        The formula assumes that every occurrence has the same two moments.
        A ReachedMotion has no such method: its effect belongs to its input cut.
        """
        if type(count) is not int or count < 0:
            raise ValueError('The repetition count must be a nonnegative integer')
        triangular = count*(count-1)//2
        return MotionAction(self.coordinates, count*self.duration,
            tuple(count*j for j in self.velocity_change),
            tuple(count*k+self.duration*j*triangular for k,j in zip(
                self.displacement, self.velocity_change)))


@dataclass(frozen=True)
class ReachedMotion:
    """A resolved effect at one particular cut, not a response to every input."""
    origin: MotionState
    action: MotionAction

    def __post_init__(self):
        if self.origin.coordinates != self.action.coordinates:
            raise ValueError('The resolved action belongs to these coordinate owners')

    def apply(self, state: MotionState) -> MotionState:
        if state != self.origin:
            raise ValueError('A changed input cut requires its own response')
        return self.action.apply(state)

    def then(self, following: 'ReachedMotion') -> 'ReachedMotion':
        following.apply(self.apply(self.origin))
        return ReachedMotion(self.origin, self.action.then(following.action))


Response = Callable[[MotionState], ReachedMotion]


def compose_responses(first: Response, second: Response) -> Response:
    """Reuse forms while feeding the second the actual shared resulting state.

    This exact composition does not reduce the cost of evaluating the leaves.
    A compact materialized response law would be needed for that reduction.
    """
    def response(state):
        left = first(state)
        reached = left.apply(state)
        right = second(reached)
        return left.then(right)
    return response

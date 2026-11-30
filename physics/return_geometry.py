"""Finite contact addresses and port periods. No metric or field solve.

An address is the difference of four contact inventories. A neighbor is an
actual transfer of one participation between two distinct contact types.
Distances and growth below are observations of reachable addresses.
"""
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property

CONTACT_TYPES = ('11', '00', '10', '01')
ORIGIN = (0,) * len(CONTACT_TYPES)


def contact_generators():
    return tuple(tuple((k == i) - (k == j) for k in range(len(CONTACT_TYPES)))
                 for i in range(len(CONTACT_TYPES))
                 for j in range(len(CONTACT_TYPES)) if i != j)


def exchange_address(address, give, receive):
    if give == receive or not 0 <= give < len(CONTACT_TYPES) or not 0 <= receive < len(CONTACT_TYPES):
        raise ValueError('A contact exchange needs two different channels')
    out = list(address)
    out[give] -= 1
    out[receive] += 1
    return tuple(out)


@dataclass(frozen=True)
class ContactGraph:
    addresses: tuple
    neighbors: tuple
    shells: tuple
    boundary: frozenset

    @cached_property
    def labels(self):
        return {address: i for i, address in enumerate(self.addresses)}

    def locate(self, address):
        return self.labels[tuple(address)]

    def port(self, first, second):
        if not self.adjacent(first, second):
            raise ValueError('A port must be a reached contact')
        before, after = self.addresses[first], self.addresses[second]
        give = next(i for i, (a, b) in enumerate(zip(before, after)) if b == a-1)
        receive = next(i for i, (a, b) in enumerate(zip(before, after)) if b == a+1)
        return give, receive

    def through(self, at, port):
        return self.labels.get(exchange_address(self.addresses[at], *port))

    def adjacent(self, first, second):
        return second in self.neighbors[first]

    def route(self, first, second):
        """Observer/readout route; the physical carrier uses local port words."""
        parents = {first: None}
        pending = deque([first])
        while pending:
            at = pending.popleft()
            if at == second:
                path = []
                while at is not None:
                    path.append(at)
                    at = parents[at]
                return tuple(reversed(path))
            for other in self.neighbors[at]:
                if other not in parents:
                    parents[other] = at
                    pending.append(other)
        raise ValueError('Disconnected contact addresses')

    def separation(self, first, second):
        return len(self.route(first, second)) - 1


def contact_return_orbit(radius):
    if type(radius) is not int or radius < 2:
        raise ValueError('At least two contact shells are required')
    addresses = [ORIGIN]
    labels = {ORIGIN: 0}
    depths = [0]
    pending = deque([0])
    generators = contact_generators()
    while pending:
        at = pending.popleft()
        if depths[at] == radius:
            continue
        for change in generators:
            address = tuple(a+b for a, b in zip(addresses[at], change, strict=True))
            if address not in labels:
                labels[address] = len(addresses)
                addresses.append(address)
                depths.append(depths[at]+1)
                pending.append(labels[address])
    neighbors = tuple(tuple(labels[other] for change in generators
                            if (other := tuple(a+b for a, b in zip(address, change, strict=True))) in labels)
                      for address in addresses)
    return ContactGraph(tuple(addresses), neighbors, tuple(depths),
                        frozenset(i for i, depth in enumerate(depths) if depth == radius))


def growth_observation(graph):
    shells = Counter(graph.shells)
    counts = [shells[i] for i in range(max(shells)+1)]
    differences = counts[1:]
    degree = 0
    while len(set(differences)) > 1 and len(differences) > 1:
        differences = [b-a for a, b in zip(differences, differences[1:])]
        degree += 1
    cuts = [sum(1 for i, depth in enumerate(graph.shells) if depth == radius
                for j in graph.neighbors[i] if graph.shells[j] == radius+1)
            for radius in range(max(shells))]
    return dict(states=len(graph.addresses), shells=counts, cuts=cuts,
                growth_degree=degree+1 if len(set(differences)) == 1 else None,
                conserved=all(sum(address) == 0 for address in graph.addresses))


def distribute_word(word, participants, *, folded=True):
    if not participants:
        return {}
    if not folded:
        branches = {}
        for participant in participants:
            other=word[0]
            word.rotate(-1)
            branches.setdefault(other, []).append(participant)
        return branches
    degree = len(word)
    branches = {other: participants[offset::degree]
                for offset,other in enumerate(word) if offset < len(participants)}
    word.rotate(-(len(participants) % degree))
    return branches


class PortPeriods:
    """The phase is a finite cyclic word of actual neighboring participants."""
    def __init__(self, graph, cut=0):
        self.words = [deque(neighbors) for neighbors in graph.neighbors]
        for word in self.words:
            word.rotate(-cut)

    def release(self, at):
        word = self.words[at]
        other = word[0]
        word.rotate(-1)
        return other

    def distribute(self, at, participants, *, folded=True):
        """Disjoint branches of one real incoming word, with no replication.

        A full local word sends one distinct participant to each neighbor.
        Slices compose those complete words and leave the same port phase as
        individual releases. Empty branches carry no participant or action.
        """
        return distribute_word(self.words[at],participants,folded=folded)


def returned_flux(graph, returns, cut=0):
    """One carrier leaves C, reaches the cut and retraces its actual route.

    C closes only when that carrier returns. Counts are taken on the outgoing
    leg and distinguish net cut flux from gross traffic. Nothing solves a
    stationary equation, initializes a radial profile, or supplies a clock.
    """
    if returns < 1:
        raise ValueError('At least one return of the source period is required')
    ports = PortPeriods(graph, cut)
    visits = Counter()
    crossings = Counter()
    gross = Counter()
    first_routes = {}
    causal = True
    contacts = 0
    longest_route = 0
    completed = 0
    carrier, residents = len(graph.addresses), list(range(len(graph.addresses)))
    while completed < returns:
        at = 0
        route = [at]
        while at not in graph.boundary:
            visits[at] += 1
            other = ports.release(at)
            carrier, residents[at] = residents[at], carrier
            before, after = graph.shells[at], graph.shells[other]
            if after != before:
                crossings[min(before, after)] += 1 if after > before else -1
                gross[min(before, after)] += 1
            at = other
            route.append(at)
            first_routes.setdefault(at, len(route)-1)
            causal = causal and graph.adjacent(route[-2], at)
            contacts += 1
        # A return is a real reversed continuation, including the boundary.
        for at in reversed(route[:-1]):
            carrier, residents[at] = residents[at], carrier
            contacts += 1
        if carrier != len(residents) or residents != list(range(len(residents))):
            raise AssertionError('The source carrier did not close its actual return')
        longest_route = max(longest_route, len(route)-1)
        completed += 1
    growth = growth_observation(graph)
    potential = [Fraction(visits[i], completed*len(graph.neighbors[i]))
                 for i in range(len(graph.addresses))]
    shell_potential = [sum((potential[i] for i, depth in enumerate(graph.shells) if depth == r), Fraction())
                       / growth['shells'][r] for r in range(len(growth['shells']))]
    gradient = [sum((potential[i]-potential[j] for i, depth in enumerate(graph.shells) if depth == r
                    for j in graph.neighbors[i] if graph.shells[j] == r+1), Fraction()) / edges
                for r, edges in enumerate(growth['cuts'])]
    return dict(completed_reference_returns=completed,
                cut_net_crossings=[crossings[i] for i in range(len(growth['cuts']))],
                cut_gross_crossings=[gross[i] for i in range(len(growth['cuts']))],
                mean_flux=[str(Fraction(crossings[i], completed*edges))
                           for i, edges in enumerate(growth['cuts'])],
                mean_holding=[str(value) for value in shell_potential],
                mean_neighbor_difference=[str(value) for value in gradient],
                shell_visits=[sum(visits[i] for i, r in enumerate(graph.shells) if r == k)
                              for k in range(max(graph.shells)+1)],
                first_arrivals_respect_contacts=causal and all(length >= graph.shells[at]
                    for at, length in first_routes.items()),
                participants_conserved=sorted([carrier, *residents]) == list(range(len(residents)+1)),
                contacts_observed=contacts, longest_outgoing_route=longest_route)

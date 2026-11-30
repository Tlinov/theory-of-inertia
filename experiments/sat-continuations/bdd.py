"""Reduced ordered decision DAG: exact equality of residual Boolean functions.

This is the standard ROBDD control, not a claim of a new representation.
No complete table of assignments is constructed before compilation.
"""
from cnf import components, local_form, normalize, restrict, variables


class Diagram:
    def __init__(self, cnf, order):
        self.order = tuple(order)
        if len(set(self.order)) != len(self.order) or set(variables(cnf)) - set(self.order):
            raise ValueError("Order must contain every variable exactly once")
        self.rank = {v: i for i, v in enumerate(self.order)}
        self.nodes = {0: None, 1: None}
        self.unique = {}
        self.memo = {}
        self.root = self._build(normalize(cnf))

    def _build(self, cnf):
        if () in cnf:
            return 0
        if not cnf:
            return 1
        if cnf in self.memo:
            return self.memo[cnf]
        variable = min(variables(cnf), key=self.rank.__getitem__)
        low = self._build(restrict(cnf, {variable: False}))
        high = self._build(restrict(cnf, {variable: True}))
        if low == high:
            node = low
        else:
            key = variable, low, high
            if key not in self.unique:
                node = len(self.nodes)
                self.unique[key] = node
                self.nodes[node] = key
            node = self.unique[key]
        self.memo[cnf] = node
        return node

    def evaluate(self, assignment):
        node = self.root
        while node > 1:
            variable, low, high = self.nodes[node]
            node = high if assignment[variable] else low
        return bool(node)

    def reachable(self):
        reached, pending = set(), [self.root]
        while pending:
            node = pending.pop()
            if node <= 1 or node in reached:
                continue
            reached.add(node)
            pending.extend(self.nodes[node][1:])
        return reached

    def frontier(self, assigned_variables):
        """Reachable residual functions after consuming these leading variables."""
        pending, finished, visited = [self.root], set(), set()
        assigned = set(assigned_variables)
        while pending:
            node = pending.pop()
            if node in visited:
                continue
            visited.add(node)
            if node <= 1 or self.nodes[node][0] not in assigned:
                finished.add(node)
            else:
                pending.extend(self.nodes[node][1:])
        return finished


class FactoredDiagram:
    """The complete Boolean function as AND of independently bound shared forms.

    Each child is a full ROBDD, not merely a remembered satisfying assignment.
    Connected components can still require exponentially large child diagrams.
    """
    def __init__(self, cnf):
        cnf = normalize(cnf)
        self.forms = {}
        self.participations = []
        for part in components(cnf):
            form, owners = local_form(part)
            if form not in self.forms:
                self.forms[form] = Diagram(form, variables(form))
            self.participations.append((form, owners))

    def evaluate(self, assignment):
        for form, owners in self.participations:
            local = {i: assignment[owner] for i, owner in enumerate(owners, 1)}
            if not self.forms[form].evaluate(local):
                return False
        return True

    def stats(self):
        return dict(shared_forms=len(self.forms), participations=len(self.participations),
                    shared_nodes=sum(len(graph.reachable()) for graph in self.forms.values()),
                    binding_entries=sum(len(owners) for _, owners in self.participations))

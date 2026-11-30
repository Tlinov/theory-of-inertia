"""Own experiments on a private copy of the 'direct' executor (project untouched).

(1) Reverse the single line that orients a received continuation
    (port from body to visited neighbour -> port from neighbour to body).
(2) Vary inertia M of receiver and source: does the delivered impulse or the
    acceleration in a given source field depend on M?
"""
import sys, time, json
from fractions import Fraction
sys.dont_write_bytecode = True
from physics.return_geometry import contact_return_orbit
from physics import return_particles as rp
from physics.return_particles import DirectReturnParticles, run


class Flipped(DirectReturnParticles):
    def _continue_field(self, site, signal, outgoing, returning=None):
        if signal.boundary_visits:
            name, center = signal.boundary_visits.popleft()
            signal.kind, signal.target, signal.goal = 'boundary', name, center
            signal.port = self.graph.port(site, center)   # <- reversed orientation
            signal.resume, signal.resume_index = site, len(signal.trail) - 1
            self.send(site, signal, outgoing, center)
        else:
            super()._continue_field(site, signal, outgoing, returning)


def world(cls, sep, MA, MB, MC, window, motion=True, carriers=2048, radius=8, phaseB=0):
    graph = contact_return_orbit(radius)
    h = sep // 2
    places = {n: graph.locate(a) for n, a in {'A': (-h, h, 0, 0), 'B': (h, -h, 0, 0), 'C': (0, 0, 1 - radius, radius - 1)}.items()}
    w = cls(graph, places, reference_returns=window, cores={'A': MA, 'B': MB, 'C': MC}, motion=motion,
            field_carriers=carriers, phases={'B': phaseB})
    return graph, w


def charge(body):
    c = [0] * 4
    for credit in body.open_steps:
        g, r = credit.port
        c[g] -= 1
        c[r] += 1
    return c


def go(cls, sep, MA, MB, MC, window, motion):
    g, w = world(cls, sep, MA, MB, MC, window, motion)
    t = time.time()
    rep = run(w, event_budget=len(g.addresses) * (window + 32) * 64)
    A, B = w.bodies['A'], w.bodies['B']
    cA, cB = charge(A), charge(B)
    return dict(rule=cls.__name__, sep=sep, MA=MA, MB=MB, window=window, motion=motion,
                done=rep['clocks']['completed'], dist=rep['pair_distances'].get('A:B'),
                pA=cA, pB=cB, inwardA=(cA[0] - cA[1]) / 2, inwardB=(cB[1] - cB[0]) / 2,
                movesA=sum(1 for m in rep['movements'] if m['body'] == 'A'),
                movesB=sum(1 for m in rep['movements'] if m['body'] == 'B'),
                returnsA=rep['returns'].get('A'), returnsB=rep['returns'].get('B'), returnsC=rep['returns'].get('C'),
                labels_ok=rep['participants_conserved'], charge=rep['directed_exchange_charge'],
                bal=rep['positive_participation_balance']['identities_conserved'],
                holdsA=rep['foreign_holds'].get('A<-B'), secs=round(time.time() - t, 1))


if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'sign':
        for cls in (DirectReturnParticles, Flipped):
            print(json.dumps(go(cls, 6, 16, 16, 16, 512, True)), flush=True)
    if what == 'mass':
        for MA, MB in ((4, 16), (16, 16), (64, 16), (256, 16), (16, 4), (16, 64), (16, 256)):
            print(json.dumps(go(DirectReturnParticles, 4, MA, MB, 16, 1024, False)), flush=True)
    if what == 'free':
        for MA in (4, 16, 64, 256):
            print(json.dumps(go(DirectReturnParticles, 6, MA, 256, 16, 1024, True)), flush=True)

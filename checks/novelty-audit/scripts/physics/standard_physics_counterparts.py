"""Published numbers of the manuscript, recomputed from textbook formulas only.

Nothing here imports project code. Each value on the left is quoted from
publication/manuscript.md or energy-returns.md / radial-returns.md.
"""
import json
import math
import random
from fractions import Fraction as F
from itertools import permutations


def boost(a, b):
    """a, b are light-cone components: E = a + b, cp = a - b, a*b = (E^2 - c^2 p^2)/4."""
    return dict(beta=F(a - b, a + b), inverse_gamma=F(2 * math.isqrt(a * b), a + b))


report = {}

# Sec. 10.4: (12,12) -> (18,8) -> (24,6). Elastic rule a*b = const is a Lorentz boost,
# a -> k a, b -> b / k, with k the relativistic Doppler factor.
rows = []
for a, b, quoted_beta, quoted_rate in [(18, 8, F(5, 13), F(12, 13)), (24, 6, F(3, 5), F(4, 5))]:
    k = F(a, 12)
    assert F(12, 1) / k == b  # the "rebinding" is exactly a -> k a, b -> b/k
    doppler_beta = (k * k - 1) / (k * k + 1)
    doppler_rate = 2 * k / (k * k + 1)
    rows.append(dict(body=[a, b], doppler_k=str(k), beta=str(doppler_beta), clock_rate=str(doppler_rate),
                     matches_project=doppler_beta == quoted_beta and doppler_rate == quoted_rate,
                     work=a + b - 24))
report["elastic_rebinding_is_boost"] = rows

# Sec. 10.3 series: n = k(k+1), (n,n) -> ((k+1)^2, k^2) is Euclid's parametrisation.
report["series_is_euclid_triple"] = all(
    (2 * k + 1) ** 2 + (2 * k * (k + 1)) ** 2 == ((k + 1) ** 2 + k ** 2) ** 2 for k in range(1, 2000)
)

# Theorem 8 and the 5/8 = 1/8 + 1/2 capture: Koenig split of kinetic energy.
m1, m2, p1, p2 = 8, 8, 3, -1
K_children = F(p1 * p1, 2 * m1) + F(p2 * p2, 2 * m2)
K_parent = F((p1 + p2) ** 2, 2 * (m1 + m2))
mu = F(m1 * m2, m1 + m2)
v_rel = F(p1, m1) - F(p2, m2)
report["capture_koenig"] = dict(children=str(K_children), centre_of_mass=str(K_parent), internal=str(mu * v_rel ** 2 / 2),
                                matches_project=(K_children, K_parent, mu * v_rel ** 2 / 2) == (F(5, 8), F(1, 8), F(1, 2)))

# Claim 11: W^2 - sum(J^2)/2 = L is the invariant mass of massless four-vectors p = (1, r/sqrt 2),
# r running over the 12 root vectors of A3, i.e. the FCC nearest-neighbour directions.
roots = [tuple((1 if k == i else -1 if k == j else 0) for k in range(4)) for i, j in permutations(range(4), 2)]
rng = random.Random(1)
ok = True
for _ in range(2000):
    word = [rng.choice(roots) for _ in range(rng.randrange(2, 40))]
    W = len(word)
    J = [sum(r[k] for r in word) for k in range(4)]
    lhs = W * W - F(sum(j * j for j in J), 2)
    # (sum p)^2 = 2 * sum_{u<v} p_u.p_v, with p_u.p_v = 1 - r_u.r_v / 2 in units where E = 1 per port
    rhs = sum(2 - sum(x * y for x, y in zip(word[u], word[v])) for u in range(W) for v in range(u + 1, W))
    ok = ok and lhs == rhs
report["port_identity_is_invariant_mass_of_null_vectors"] = ok
report["radial_returns_L"] = [dict(W=W, J=J, L=W * W - sum(j * j for j in J) // 2) for W, J in [(33, (1, -1, 0, 0)), (34, (2, -2, 0, 0))]]

# Sec. 2 of mutual-returns: with r = -lambda log w the force is exponential, not inverse square.
report["mutual_returns_force_in_r"] = "F(r) = g e1 e2 / lambda * exp(-r/lambda)"

# Breather family: omega = cos(I/16), E = 16 sin(I/16) are one line from E = 16 sqrt(1 - omega^2), dE/dI = omega.
I = 7.3
report["breather_dE_dI_equals_omega"] = abs((16 * math.sin((I + 1e-6) / 16) - 16 * math.sin((I - 1e-6) / 16)) / 2e-6 - math.cos(I / 16)) < 1e-8

print(json.dumps(report, ensure_ascii=False, indent=1))

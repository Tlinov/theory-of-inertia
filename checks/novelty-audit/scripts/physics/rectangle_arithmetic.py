"""Section 10 'rectangle' rule: restatement and its only non-SR consequence.

(a) (a+r)(b-s)=ab is exact elastic backscattering of a massless quantum (Compton at 180 deg).
(b) Elastic states of (n,n) are the divisors d of n^2; boost factor k=d/n=x/y with x,y|n.
    Hence the smallest elastic boost of a rest body is the closest ratio of two divisors of n.
(c) Statistics of that ratio: how generic is the weak-impulse limit used to 'derive' E0=m0 c^2?
"""
import math
import sympy as sp
import numpy as np

# ---------- (a) symbolic: rectangle <=> Compton backscatter
a, b, r, s = sp.symbols('a b r s', positive=True)
P = sp.Matrix([a + b, a - b])            # (E, p) of body, c=eps=1
k_in = sp.Matrix([r, r])                 # massless, moving +x
k_out = sp.Matrix([s, -s])               # massless, moving -x
Pp = P + k_in - k_out
mink = lambda v: v[0] ** 2 - v[1] ** 2
print('M^2 before', sp.factor(mink(P)))
print('M^2 after ', sp.factor(mink(Pp)))
sol = sp.solve(sp.Eq(mink(Pp), mink(P)), s)
print('elastic s =', sol)
n = sp.symbols('n', positive=True)
s_rest = sp.simplify([x for x in sol if x != 0][0].subs({a: n, b: n}))
print('rest body s =', s_rest, ' 1/s-1/r =', sp.simplify(1 / s_rest - 1 / r), ' Compton 2/m =', sp.simplify(2 / (2 * n)))
print('(12,12)+6 -> s=', s_rest.subs({n: 12, r: 6}), ' series n=k(k+1), r=k+1 -> s=',
      sp.simplify(s_rest.subs({n: sp.Symbol('k') * (sp.Symbol('k') + 1), r: sp.Symbol('k') + 1})))

# ---------- (a') Statement 11 vs invariant mass of N massless quanta
# unit-energy null vectors with direction r/sqrt2, |r|^2=2 : 2-r.r' = 2(1-cos theta)
print('kappa(u,v)=2-r.r\' =2(1-cos theta) since cos theta = r.r\'/2; L = sum_{u<v} 2 E_u E_v (1-cos theta)')


# ---------- (b,c) divisor statistics
def min_ratio_table(N):
    """closest ratio of two divisors for each n<=N (consecutive divisors suffice)."""
    last = np.zeros(N + 1, dtype=np.int64)     # last divisor seen
    best = np.full(N + 1, np.inf)              # minimal ratio
    for d in range(1, N + 1):
        idx = np.arange(d, N + 1, d)
        prev = last[idx]
        mask = prev > 0
        ratio = d / prev[mask].astype(float)
        sub = idx[mask]
        best[sub] = np.minimum(best[sub], ratio)
        last[idx] = d
    return best


N = 4_000_000
best = min_ratio_table(N)
eta = np.log(best)
eta[:2] = np.nan
print('\nclosest-divisor rapidity eta_min(n)=ln(min d\'/d):  [window of n] median  frac(eta<0.1)  frac(eta<0.01)  frac(eta<0.001)  frac(prime-like eta>1)')
for lo, hi in ((10 ** 3, 10 ** 4), (10 ** 4, 10 ** 5), (10 ** 5, 10 ** 6), (10 ** 6, 4 * 10 ** 6)):
    w = eta[lo:hi]
    print(lo, hi, round(float(np.median(w)), 4), round(float((w < 0.1).mean()), 4), round(float((w < 0.01).mean()), 4),
          round(float((w < 0.001).mean()), 5), round(float((w > 1).mean()), 4))

# fraction of arrivals r in [1,n] admitted elastically by a rest body (n,n)
for n0 in (12, 360, 720720, 3603600, 999983, 1000000):
    divs = sp.divisors(n0 * n0)
    allowed = [d - n0 for d in divs if d > n0 and d - n0 <= n0]
    print('n=%d d(n^2)=%d admitted r<=n: %d fraction=%.2e smallest r=%s' % (n0, len(divs), len(allowed), len(allowed) / n0, allowed[0] if allowed else None))

# inertial estimate Delta p/Delta v = W = n(k+1/k) for the smallest elastic boost, relative to 2n
for n0 in (12, 13, 30, 97, 110, 1000, 1009, 1001000):
    k = float(best[n0]) if n0 <= N else None
    if k is None:
        ds = sp.divisors(n0)
        k = min(q / p for p, q in zip(ds, ds[1:]))
    print('n=%d min k=%.5f  v/c=%.5f  (dp/dv)/(2n)=%.5f' % (n0, k, (k * k - 1) / (k * k + 1), (k + 1 / k) / 2))

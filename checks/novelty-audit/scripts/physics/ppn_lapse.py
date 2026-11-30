"""H = N(x) sqrt(E^2+c^2 P^2), the coupling used in continuum-gravity.md, mutual-returns.md,
bridges.md (eq.18) and, with N=exp(-g u), coupled-returns.md.

This is the geodesic Hamiltonian of ds^2=-N^2 c^2 dt^2+dx^2 (flat space sections).
Check numerically the two classical solar-system observables against the PPN values
gamma=0, beta=1/2 (N=1-U) or beta=1 (N=exp(-U)).
Units c=1, U=GM/r with GM=mu small.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

mu = 1e-4


def N_lin(r):
    return 1 - mu / r


def dN_lin(r):
    return mu / r ** 2


def N_exp(r):
    return np.exp(-mu / r)


def dN_exp(r):
    return mu / r ** 2 * np.exp(-mu / r)


def rhs(t, y, m, dN, N):
    x, yy, px, py = y
    r = np.hypot(x, yy)
    eps = np.sqrt(m * m + px * px + py * py)
    n = N(r)
    d = dN(r)
    return [n * px / eps, n * py / eps, -eps * d * x / r, -eps * d * yy / r]


def deflection(b, N, dN):
    L = 2e6 * b
    y0 = [-L, b, 1.0, 0.0]
    sol = solve_ivp(rhs, [0, 2 * L * 1.01], y0, args=(0.0, dN, N), method='DOP853', rtol=1e-12, atol=1e-14)
    px, py = sol.y[2][-1], sol.y[3][-1]
    return -np.arctan2(py, px)


b = 1.0
for name, N, dN in (('N=1-U', N_lin, dN_lin), ('N=exp(-U)', N_exp, dN_exp)):
    d = deflection(b, N, dN)
    print(name, 'light deflection / (4GM/b) =', d / (4 * mu / b), ' (GR=1, gamma=0 => 0.5)')


def perihelion(N, dN, a=1.0, e=0.3):
    # bound orbit, measure angle between successive perihelia
    rp = a * (1 - e)
    v = np.sqrt(mu * (1 + e) / (a * (1 - e)))
    y0 = [rp, 0.0, 0.0, v]
    T = 2 * np.pi * np.sqrt(a ** 3 / mu)

    def ev(t, y, m, dN_, N_):
        return y[0] * y[2] + y[1] * y[3]
    ev.direction = 1
    sol = solve_ivp(rhs, [0, 2.5 * T], y0, args=(1.0, dN, N), method='DOP853', rtol=1e-13, atol=1e-16, events=ev)
    ts = sol.t_events[0]
    ys = sol.y_events[0]
    ts_ok = [i for i, t in enumerate(ts) if t > 0.5 * T]
    angles = [np.arctan2(ys[i][1], ys[i][0]) for i in ts_ok]
    return angles[0], a, e


for name, N, dN, expect in (('N=1-U', N_lin, dN_lin, (2 + 0 - 0.5) / 3), ('N=exp(-U)', N_exp, dN_exp, (2 + 0 - 1) / 3)):
    ang, a, e = perihelion(N, dN)
    gr = 6 * np.pi * mu / (a * (1 - e * e))
    print(name, 'perihelion advance per orbit / GR value =', ang / gr, ' PPN (2+2g-b)/3 =', expect)

print('Mercury: GR 42.98"/cy -> N=1-U:', round(42.98 * 0.5, 2), '  N=exp(-U):', round(42.98 / 3, 2))
print('Solar limb deflection: GR 1.75" -> this coupling 0.875"; Cassini: gamma-1=(2.1+-2.3)e-5 vs gamma-1=-1 here')

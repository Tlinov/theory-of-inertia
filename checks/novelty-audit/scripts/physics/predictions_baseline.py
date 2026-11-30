"""03_*.md predictions vs what ordinary classical models already give.

P1: two impulses on a damped oscillator -> amplitude and energy are periodic in dt, maxima at kT, minima at (k+1/2)T.
P2a: two linearly coupled resonators with periods 31 and 37 -> exchange spectrum (beat 6/1147, not one burst per 1147).
P2b: narrow-gate (pulse) contact between two pulse trains -> exchange exactly on CRT coincidences,
     exactly zero for gcd-incompatible phases: same arithmetic, from standard overlap.
P3: a conical helix continued through the apex keeps the sign of its torsion.
"""
import numpy as np
import sympy as sp

# ---- P1
w = 2 * np.pi
gam = 0.05


def two_impulse_energy(dt, J=1.0):
    # x''+2 gam x'+w^2 x = J delta(t)+J delta(t-dt); energy right after 2nd impulse
    wd = np.sqrt(w * w - gam * gam)
    x = J * np.exp(-gam * dt) * np.sin(wd * dt) / wd
    v = J * np.exp(-gam * dt) * (np.cos(wd * dt) - gam * np.sin(wd * dt) / wd) + J
    return 0.5 * v * v + 0.5 * w * w * x * x


dts = np.linspace(0, 6, 601)
E = np.array([two_impulse_energy(d) for d in dts])
mx = dts[1:-1][(E[1:-1] > E[:-2]) & (E[1:-1] > E[2:])]
mn = dts[1:-1][(E[1:-1] < E[:-2]) & (E[1:-1] < E[2:])]
print('P1 linear oscillator T=1: energy maxima at dt=', np.round(mx, 2), ' minima at dt=', np.round(mn, 2))
print('   contrast E_max/E_min near dt~1: ', round(float(E[np.argmin(abs(dts - 1))] / E[np.argmin(abs(dts - 0.5))]), 1))

# ---- P2a linear coupled resonators
T1, T2 = 31.0, 37.0
w1, w2 = 2 * np.pi / T1, 2 * np.pi / T2
kc = 0.002
A = np.array([[w1 ** 2 + kc, -kc], [-kc, w2 ** 2 + kc]])
vals, vecs = np.linalg.eigh(A)
Om = np.sqrt(vals)
ts = np.arange(0, 1147 * 8, 0.5)
x0 = np.array([1.0, 0.0])
c = vecs.T @ x0
x = np.array([(vecs[i, 0] * c[0] * np.cos(Om[0] * ts) + vecs[i, 1] * c[1] * np.cos(Om[1] * ts)) for i in range(2)])
v = np.array([(-vecs[i, 0] * c[0] * Om[0] * np.sin(Om[0] * ts) - vecs[i, 1] * c[1] * Om[1] * np.sin(Om[1] * ts)) for i in range(2)])
E2 = 0.5 * v[1] ** 2 + 0.5 * w2 ** 2 * x[1] ** 2
freq = np.fft.rfftfreq(len(ts), 0.5)
sp_ = abs(np.fft.rfft(E2 - E2.mean()))
slow = freq < 0.03
top = freq[slow][np.argmax(sp_[slow])]
print('P2a linear coupling: oscillator-2 energy varies continuously; dominant slow period', round(1 / top, 1),
      '(|f1-f2|^-1 =', round(1 / (1 / T1 - 1 / T2), 1), '), not a burst every 1147')

# ---- P2b gated contact: resonators meet only when both pulse phases are in a narrow gate
def coincidences(W1, W2, a1, a2, horizon):
    return [t for t in range(horizon) if t % W1 == a1 and t % W2 == a2]


print('P2b pulse-train coincidences (31,37, phases 30,36):', coincidences(31, 37, 30, 36, 3000))
print('    (6,9) phases (0,1):', coincidences(6, 9, 0, 1, 2000), ' phases (0,3):', coincidences(6, 9, 0, 3, 60))

# ---- P3 torsion of conical helix through the apex
t, om, h = sp.symbols('t omega h', positive=True)
tt = sp.symbols('tt', real=True)
r = sp.Matrix([tt * sp.cos(om * tt), tt * sp.sin(om * tt), h * tt])
r1, r2, r3 = r.diff(tt), r.diff(tt, 2), r.diff(tt, 3)
cr = r1.cross(r2)
tor = sp.simplify(cr.dot(r3) / cr.dot(cr))
print('P3 conical helix torsion:', tor)
for val in (-3, -1, -0.2, 0.2, 1, 3):
    print('   t=%5.1f torsion=%.5f' % (val, float(tor.subs({om: 1, h: 1, tt: val}))))

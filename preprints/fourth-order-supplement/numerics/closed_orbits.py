import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def W(x, y, b): return np.exp(b * (np.cos(x) + np.cos(y)))

def flow(t, z, b):
    w = W(z[0], z[1], b)
    return [2 * z[2], 2 * z[3], -b * np.sin(z[0]) * w, -b * np.sin(z[1]) * w]

def flow_full(t, z, b):
    w = W(z[0], z[1], b); s1, s2 = np.sin(z[0]), np.sin(z[1])
    a = np.zeros((4, 4)); a[0, 2] = a[1, 3] = 2
    a[2, 0] = (-b * np.cos(z[0]) + (b * s1) ** 2) * w; a[3, 1] = (-b * np.cos(z[1]) + (b * s2) ** 2) * w
    a[2, 1] = a[3, 0] = b * b * s1 * s2 * w
    return np.concatenate([flow(t, z, b), [2 * (z[2] ** 2 + z[3] ** 2)], (a @ z[5:].reshape(4, 4)).ravel()])

def start(r, diagonal, b):
    s = 2 ** -.5
    x, y, u, v = (r * s, r * s, -s, s) if diagonal else (r, 0., 0., 1.)
    q = np.sqrt(W(x, y, b)); return [x, y, q * u, q * v]

def back(r, diagonal, b):
    s = 2 ** -.5; n, e = ((-s, s), (s, s)) if diagonal else ((0., 1.), (1., 0.))
    ev = lambda t, z, b: z[0] * n[0] + z[1] * n[1]
    S = solve_ivp(flow, (0, 14), start(r, diagonal, b), args=(b,), events=ev, rtol=1e-10, atol=1e-12, method='DOP853')
    for t, z in zip(S.t_events[0], S.y_events[0]):
        if t > 1e-6: return (z[2] * e[0] + z[3] * e[1]) / np.hypot(z[2], z[3]), t
    return np.nan, np.nan

def symmetric(r, b):
    ev = lambda t, z, b: z[1] - z[0]
    ev.terminal = True; ev.direction = 1
    S = solve_ivp(flow, (0, 200), start(r, False, b), args=(b,), events=ev, rtol=1e-11, atol=1e-12, method='DOP853')
    if len(S.t_events[0]) == 0: return np.nan
    z = S.y_events[0][0]; return (z[2] + z[3]) / np.hypot(z[2], z[3])

print("1. Closed orbits with the symmetries of the square (sign change of the shooting function on 0.05 < r < 3.1)")
grid = np.linspace(.05, 3.1, 245)
for b in (.5, .7, .8, .82, .85, .9, 1., 1.1, 1.5, 2., 3., 5., 10.):
    v = np.array([symmetric(r, b) for r in grid]); print("   b = %5.2f: %d" % (b, np.sum(v[1:] * v[:-1] < 0)))
lo, hi = .8, .82
for _ in range(12):
    b = (lo + hi) / 2; v = np.array([symmetric(r, b) for r in np.linspace(1.9, 2.7, 60)]); v = v[np.isfinite(v)]
    lo, hi = (lo, b) if v.min() * v.max() < 0 else (b, hi)
print("   smallest value: b = %.4f, that is alpha = %.4f for d = 2 and alpha = %.4f for d = 3" % (hi, hi, 1.5 * hi))

r = 2.03; print("2. r sin r = %.6f at r = %.2f: alpha > %.5f for d = 2, alpha > %.5f for d = 3" % (r * np.sin(r), r, 2 / (r * np.sin(r)), 3 / (r * np.sin(r))))

print("3. Shortest closed orbits for b = 1.1, with W0 = 4 pi (d = 2, alpha = 1.1).")
print("   amplitude = 2/(pi T sqrt|2 - trace|): coefficient of h^3 from both directions of one orbit (trace formula, d = 2)")
b, found = 1.1, []
for diagonal in (False, True):
    rs = np.linspace(.02, 4.4 if diagonal else 3.13, 1200); v = [back(r, diagonal, b)[0] for r in rs]
    for i in range(len(rs) - 1):
        if v[i] * v[i + 1] < 0 and abs(v[i] - v[i + 1]) < .5:
            r = brentq(lambda r: back(r, diagonal, b)[0], rs[i], rs[i + 1], xtol=1e-13); c, t = back(r, diagonal, b)
            if abs(c) > 1e-6: continue
            z0 = np.concatenate([start(r, diagonal, b), [0], np.eye(4).ravel()])
            z = solve_ivp(flow_full, (0, 2 * t), z0, args=(b,), rtol=1e-12, atol=1e-13, method='DOP853').y[:, -1]
            if np.abs(z[:4] - z0[:4]).max() > 1e-3: continue
            T, tr = 2 * t / np.sqrt(4 * np.pi), np.trace(z[5:].reshape(4, 4)) - 2
            found.append((z[4] * np.sqrt(4 * np.pi), "diagonal" if diagonal else "axis", r, T, tr, 2 / (np.pi * T * abs(2 - tr) ** .5)))
for f in sorted(found):
    if f[0] < 100: print("   action %.4f  starts on the %-8s at r = %.5f  period %.4f  trace %.4f  amplitude %.5f" % f)

from math import exp, pi, sin, sinh, sqrt

g = lambda v: 5 * exp(-1 / v) * (1 - v - v * v) / v**2
dg = lambda v: 5 * exp(-1 / v) * (1 - 3 * v) / v**4


def root(a, b):
    s = g(a) - 1
    for _ in range(200):
        m = (a + b) / 2
        a, b = (m, b) if (g(m) - 1) * s > 0 else (a, m)
    return (a + b) / 2


for v in (root(1e-3, 1 / 3), root(1 / 3, 0.999)):
    r = 1 - v
    F = r * (1 + 5 * exp(-1 / v))
    S, tau, F2 = 2 * pi * sqrt(F), pi * r / sqrt(F), dg(v)
    x = tau * sqrt(8 * abs(F2)) / 2
    c2 = 1 / (2 * pi * tau * abs(sinh(x) if F2 > 0 else sin(x)))
    c3 = c2 * 6 / (2 * pi) * sqrt(pi / tau)
    print(f"r = {r:.6f}  F'' = {F2:.4f}  S = {S:.5f}  tau = {tau:.5f}  size d=2: {c2:.4e}  d=3: {c3:.4e}")

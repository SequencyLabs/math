import numpy as np
from math import gcd, pi, sqrt

n = 4000
TH = (np.arange(n) + .5) * pi / n


def G(r):
    return 1 + 5 * np.exp(-1 / (1 - r))


def bisect(f, a, b):
    s = f(a) > 0
    for _ in range(200):
        m = (a + b) / 2
        a, b = (m, b) if (f(m) > 0) == s else (a, m)
    return (a + b) / 2


def periods(G, L, lo, top, hi):
    f = lambda r: r * G(r) - L * L
    a, b = bisect(f, lo, top), bisect(f, top, hi)
    r = (a + b) / 2 + (b - a) / 2 * np.cos(TH)
    q = f(r) / ((r - a) * (b - r))
    root = np.sqrt(q)
    return (np.sum(root * (r - a) * (b - r) / (2 * r)) / n, np.sum(L / (2 * r * root)) / n, np.sum(1 / (4 * root)) / n)


def family(G, j, k, L0, L1, *br):
    a = lambda L: periods(G, L, *br)[1] - j / k
    L = bisect(a, L0 + 1e-7 * (L1 - L0), L1 - 1e-3 * (L1 - L0))
    e = 1e-4 * min(L - L0, L1 - L)
    ILL = (a(L + e) - a(L - e)) / (2 * e)
    I, _, IE = periods(G, L, *br)
    tau = 2 * pi * k * IE
    A2 = 1 / (pi**2 * k**2 * IE * sqrt(k * abs(ILL)))
    return L, 2 * pi * (k * I + j * L), tau, A2, A2 * 6 / (2 * pi) * sqrt(pi / tau)


g = lambda v: 5 * np.exp(-1 / v) * (1 - v - v * v) / v**2 - 1
r0, r1 = 1 - bisect(g, .1, 1 / 3), 1 - bisect(g, 1 / 3, .9)
L0, L1 = sqrt(r0 * G(r0)), sqrt(r1 * G(r1))
print(f"r1 = {r1:.6f}  r0 = {r0:.6f}   L between {L0:.6f} and {L1:.6f}")
for t in (.001, .1, .5, .9, .99, .9999):
    L = L1 - t * (L1 - L0)
    print(f"  L = {L:.6f}  turns per radial oscillation {periods(G, L, .05, r1, r0)[1]:.4f}")
fam = [(family(G, j, k, L0, L1, .05, r1, r0), j, k) for k in range(1, 13) for j in range(1, 2 * k + 1) if gcd(j, k) == 1 and .5585 < j / k < 1.1]
fam.sort(key=lambda t: -t[0][3])
print(f"{len(fam)} families with at most 12 radial oscillations and .5585 < j/k < 1.1; the largest:")
for (L, S, tau, A2, A3), j, k in fam[:6]:
    print(f"  turns {j}  radial oscillations {k}:  L = {L:.5f}  S = {S:.4f}  tau = {tau:.4f}  A2 = {A2:.5f}  A3 = {A3:.5f}")
A2, A3 = fam[0][0][3:]
print(f"equal to the term of the stable circles (rods_two_circles.out: 2*0.13553 h^3, 2*0.16514 h^(7/2)) at 1/h = {(2 * .13553 / A2)**2:.0f} (d = 2), {(2 * .16514 / A3)**2:.0f} (d = 3)")
W = lambda r: 4 * pi * np.exp(-r)
L, S, tau, A2, _ = family(W, 2, 3, 0, sqrt(4 * pi / np.e), 0, 1, 60)
print(f"test, Gaussian well d = 2, turns 2, radial oscillations 3:  S = {S:.3f}  A2 = {A2:.4f}")

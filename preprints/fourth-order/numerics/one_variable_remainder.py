import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '4')
from fractions import Fraction
from math import gamma, pi
import numpy as np

M = 512
t = np.arange(M) * 2 * pi / M
freq = np.fft.fftfreq(M, 1 / M)
W = 1.3 + 0.55 * np.cos(t) + 0.25 * np.sin(2 * t)
mean = lambda f: f.mean() * 2 * pi
ball = lambda n: pi**(n / 2) / gamma(n / 2 + 1)

def D(f):
    c = np.fft.fft(f)
    c[np.abs(freq) > 100] = 0
    return np.real(np.fft.ifft(1j * freq * c))

class Data:
    def __init__(self, d):
        self.d, self.L0, a = d, ball(d) / (2 * pi)**d, d / 2
        self.n = lambda k, v: self.L0 * np.prod([a - i for i in range(k)]) * v**(a - k)
        self.e = lambda k, v: 2 / (d + 2) * self.L0 * np.prod([a + 1 - i for i in range(k)]) * v**(a + 1 - k)
        n, W1 = self.n, D(W)
        W2 = D(W1)
        self.rho = r = n(0, W)
        self.U = -(n(2, W) * W2 / 6 + n(3, W) * W1**2 / 12) / n(1, W)
        r1 = D(r)
        r2 = D(r1)
        self.B = d / (d + 2) * mean(W * r)
        self.bP = (d - 2) / (3 * d) * mean(r1**2 / (4 * r))
        self.T4 = (d - 2) * (d + 1) / (360 * d) * self.L0**(2 / d) * mean(r**(1 - 2 / d) * (
            (r2 / r)**2 - (d + 6) / (2 * (d + 1)) * (r2 / r) * (r1 / r)**2 + (r1 / r)**4 / d))

def F(data, h, nodes=30, extra=35):
    d, V = data.d, W + h * h * data.U
    s = (d + 1) / 2
    m = int(np.ceil(np.sqrt(V.max()) / h)) + extra
    G = np.arange(-m, m + 1)
    c = np.fft.fft(V) / M
    H0 = -c[(G[:, None] - G[None, :]) % M]
    def E(k):
        A = np.broadcast_to(H0, (len(k),) + H0.shape).copy()
        A[:, G + m, G + m] += (h * (G[None, :] + k[:, None]))**2
        return np.linalg.eigvalsh(A)
    count = lambda k: int((E(np.array([k]))[0] < 0).sum())
    cuts, grid = [0, 0.5], np.linspace(0, 0.5, 101)
    N = (E(grid) < 0).sum(1)
    for j in np.nonzero(np.diff(N))[0]:
        lo, hi = grid[j], grid[j + 1]
        for _ in range(48):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if count(mid) == N[j] else (lo, mid)
        cuts.append((lo + hi) / 2)
    cuts = np.array(sorted(cuts))
    cuts = np.concatenate([np.linspace(a, b, 5)[:-1] for a, b in zip(cuts[:-1], cuts[1:])] + [[0.5]])
    x, w = np.polynomial.legendre.leggauss(nodes)
    total = 0
    for a, b in zip(cuts[:-1], cuts[1:]):
        total += (b - a) * np.dot(w, (np.maximum(-E((a + b) / 2 + (b - a) / 2 * x), 0)**s).sum(1))
    alpha = ball(d - 1) / (2 * pi)**(d - 1)
    return mean(V * data.rho) - alpha / s * h * total

K = 8
def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}
def mul(p, q):
    r = {}
    for k, v in p.items():
        for l, w in q.items():
            m = tuple(x + y for x, y in zip(k, l))
            r[m] = r.get(m, 0) + v * w
    return r
def der(p):
    r = {}
    for k, v in p.items():
        new = [((k[0] + 2, k[1] + 1) + k[2:], v * Fraction(k[0], 2))]
        for j in range(1, K):
            if k[j]:
                m = list(k)
                m[j] -= 1
                m[j + 1] += 1
                new.append((tuple(m), v * k[j]))
        for m, c in new:
            r[m] = r.get(m, 0) + c
    return {k: v for k, v in r.items() if v}
power = lambda j, c=1: {(j,) + (0,) * K: Fraction(c)}
chi = [power(1)]
for m in range(1, 4):
    s = {}
    for i in range(m):
        s = add(s, mul(chi[i], der(der(chi[m - 1 - i]))), Fraction(1, 2))
        s = add(s, mul(der(chi[i]), der(chi[m - 1 - i])), Fraction(-1, 4))
    for i in range(1, m):
        s = add(s, mul(power(-2), mul(chi[i], chi[m - i])), -1)
    chi.append(mul(s, power(1, Fraction(1, 2))))
def a_(k):
    r = Fraction(2)**k
    for j in range(1, k + 1):
        r /= 2 * j - 1
    return r
terms = [[((k[0] - 1) // 2, k[1:], float(c * a_((k[0] - 1) // 2))) for k, c in p.items()] for p in chi]

def expansion(data):
    w, u = [W], [data.U]
    for _ in range(K):
        w.append(D(w[-1]))
        u.append(D(u[-1]))
    R, Q, val = 0.05, 16, []
    for q in range(Q):
        eps = R * np.exp(2j * pi * q / Q)
        V = [x + eps * y for x, y in zip(w, u)]
        f = V[0] * data.rho
        for j, p in enumerate(terms):
            for k, powers, c in p:
                g = c * data.e(k, V[0])
                for i, m in enumerate(powers):
                    if m: g = g * V[i + 1]**m
                f = f - eps**j * g
        val.append(mean(f))
    return [np.mean([v * np.exp(-2j * pi * q * j / Q) for q, v in enumerate(val)]).real / R**j for j in range(4)]

if __name__ == "__main__":
    print("number of terms of chi_0, chi_2, chi_4, chi_6:", [len(p) for p in chi])
    for d in (3, 4):
        data = Data(d)
        c = expansion(data)
        print(f"d = {d}: B = {data.B:.10f}  beta_d P = {data.bP:.10e}  T_4 = {data.T4:.6e}")
        print(f"  expansion of F_h by the recursion: {c[0]:.10f}  {c[1]:.10e}  {c[2]:.6e}  coefficient of h^6: {c[3]:.4e}")
        for q in (5, 7, 9, 12, 16):
            h = 1 / q
            v = [(F(data, h, *p) - data.B - h**2 * data.bP - h**4 * data.T4) / h**6 for p in ((30, 35), (20, 45))]
            print(f"  1/h = {q:2d}: (F_h - B - h^2 beta_d P - h^4 T_4)/h^6 = {v[0]:.4e}   (second quadrature {v[1]:.4e})")

import numpy as np


def normalised_legendre(l, x):
    out = np.empty((l + 1, x.size))
    diag = np.full(x.size, np.sqrt(0.5))
    s = np.sqrt(1 - x * x)
    for m in range(l + 1):
        if m > 0:
            diag = diag * s * np.sqrt((2 * m + 1) / (2 * m))
        prev, cur = np.zeros_like(x), diag
        for k in range(m + 1, l + 1):
            a = np.sqrt((4 * k * k - 1) / (k * k - m * m))
            b = np.sqrt(((k - 1) ** 2 - m * m) / (4 * (k - 1) ** 2 - 1)) if k > 1 else 0.0
            prev, cur = cur, a * (x * cur - b * prev)
        out[m] = cur
    return out


for l in (20, 40, 80, 160):
    x, w = np.polynomial.legendre.leggauss(2 * l + 5)
    dens = normalised_legendre(l, x) ** 2
    best = 0.0
    p0, p1 = np.ones_like(x), x
    legendre = [p0, p1]
    for k in range(2, 2 * l + 1):
        legendre.append(((2 * k - 1) * x * legendre[-1] - (k - 1) * legendre[-2]) / k)
    for L in range(2, 2 * l + 1, 2):
        g = np.sqrt((2 * L + 1) / (4 * np.pi)) * legendre[L]
        elements = np.abs((dens * (g * w)).sum(axis=1))
        total = (elements[0] + 2 * elements[1:].sum()) / l
        best = max(best, total * np.sqrt(L))
    print(f"l = {l:4d}   max over even L of  value * sqrt(L) = {best:.4f}")

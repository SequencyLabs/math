from math import cos, exp, factorial, pi, sin, sqrt

LMAX = exp(-0.5)


def turning_points(L):
    out = []
    for a, b in ((0.0, 1.0), (1.0, 60.0)):
        rising = a == 0.0
        for _ in range(200):
            m = (a + b) / 2
            if (m * exp(-m) < L * L) == rising:
                a = m
            else:
                b = m
        out.append((a + b) / 2)
    return out


def integral(f, L, n=4000):
    x1, x2 = turning_points(L)
    mid, half = (x1 + x2) / 2, (x2 - x1) / 2
    s = 0.0
    for i in range(n):
        u = (i + 0.5) * pi / n
        x = mid - half * cos(u)
        s += f(x, max(x * exp(-x) - L * L, 1e-300)) * half * sin(u)
    return s * pi / n


def theta(L):
    return integral(lambda x, g: L / sqrt(g) / (2 * x), L)


def action(L):
    return integral(lambda x, g: sqrt(g) / (2 * x), L) / pi


def jac(L):
    return integral(lambda x, g: 1 / sqrt(g), L) / (4 * pi)


a, b = 0.01, LMAX - 1e-6
for _ in range(60):
    m = (a + b) / 2
    if theta(m) < 2 * pi / 3:
        a = m
    else:
        b = m
L = (a + b) / 2
alpha = 3 * action(L) + 2 * L
e = 1e-4
slope = (theta(L + e) - theta(L - e)) / (2 * e)
print(f"L_* = {L:.4f}   2 pi alpha_* = {2*pi*alpha:.4f}   J(L_*) = {jac(L):.4f}   Theta'(L_*) = {slope:.4f}")
d = 3
v0 = (6 * pi**2) ** (2 / 3)
sigma = sqrt(d / 2 * v0)
A = 2 * v0 * sigma ** (d - 2.5) * L ** (d - 2) / (18 * pi**2 * factorial(d - 2) * jac(L)) * sqrt(pi / (3 * slope))
S = 2 * pi * alpha * sigma
print(f"d = 3: A = {A:.5f}   S = {S:.4f}")
t = 0.5 * pi**-1.5
print(f"atomic units: {t ** (5/3 - 2.5/3) * A:.5f} N^(1/6) cos({S * t ** (1/3):.3f} N^(1/3) - pi/4)")

import numpy as np
from math import exp, pi, sqrt

W = (6 * pi**2) ** (2 / 3) * exp(-1)
L = sqrt(1.5 * W)
omega = sqrt(16 / 3 * W)
k = np.arange(1, 2000001, dtype=float)
sign = np.where(k % 2 == 0, 1.0, -1.0)


def A(j):
    s = np.sum(sign / k**2 * (1 / (j - k / sqrt(2)) + 1 / (j + k / sqrt(2)))) / (4 * pi**3)
    return 2 * (-1) ** j * L * omega * (s + 1 / (24 * pi * j) + 1 / (8 * pi**3 * j**3))


print(f"2 pi L_max = {2*pi*L:.4f}   A_1, A_2, A_3 = {A(1):.4f}, {A(2):.4f}, {A(3):.4f}")
h = (0.13528 / A(1)) ** 2
print(f"0.13528 h^(5/2) = A_1 h^3 at 1/h = {1/h:.1f}, that is for {h**-3 * pi**1.5:.2e} particles")
t = 0.5 * pi**-1.5
a = t ** (2 / 3) * A(1)
print(f"atomic units: {a:.4f} sin({2*pi*L*t**(1/3):.3f} N^(1/3)); equal to 0.018152 N^(1/6) at N = {(a/0.018152)**6:.2e}")

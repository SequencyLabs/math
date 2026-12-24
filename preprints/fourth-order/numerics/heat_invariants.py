import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '4')
from math import pi
import numpy as np

coeff = {(1, 0): .3, (0, 1): .25 - .1j, (1, 1): .2 + .1j, (1, -1): -.15j, (2, 1): .05}
N = 128
x = np.arange(N) * 2 * pi / N
X, Y = np.meshgrid(x, x, indexing='ij')
KX, KY = np.meshgrid(*2 * (np.fft.fftfreq(N, 1 / N),), indexing='ij')
D = lambda f, a, b: np.real(np.fft.ifft2((1j * KX)**a * (1j * KY)**b * np.fft.fft2(f)))
I = lambda f: f.mean() * (2 * pi)**2

u = sum(2 * np.real(c * np.exp(1j * (k[0] * X + k[1] * Y))) for k, c in coeff.items())
ux, uy, uxx, uxy, uyy = D(u, 1, 0), D(u, 0, 1), D(u, 2, 0), D(u, 1, 1), D(u, 0, 2)
L, G, e = uxx + uyy, ux**2 + uy**2, np.exp(u)
p0, p2 = I(e), -I(e * G) / 12
p4 = I(e * ((D(L, 2, 0) + D(L, 0, 2)) / 60 + (ux * D(L, 1, 0) + uy * D(L, 0, 1)) / 30 + L**2 / 72 + (uxx**2 + 2 * uxy**2 + uyy**2) / 90
            + G * L / 72 + (ux**2 * uxx + 2 * ux * uy * uxy + uy**2 * uyy) / 60 + G**2 / 288))
p4_parts = I(e * (L**2 / 120 + G * L / 180 + G**2 / 1440))

def trace(h):
    K = int(6.6 / h) + 2
    r = np.arange(-K, K + 1)
    A, B = (z.ravel() for z in np.meshgrid(r, r, indexing='ij'))
    keep = A**2 + B**2 <= K * K
    A, B = A[keep], B[keep]
    H = np.diag(-h * h * (A**2 + B**2)).astype(complex)
    dA, dB = A[:, None] - A[None, :], B[:, None] - B[None, :]
    for k, c in coeff.items():
        H += c * ((dA == k[0]) & (dB == k[1])) + np.conj(c) * ((dA == -k[0]) & (dB == -k[1]))
    return 4 * pi * h * h * np.exp(np.linalg.eigvalsh(H)).sum()

h = np.array([.34, .38, .42, .46, .5, .54, .58])
fit = np.linalg.solve(np.vander(h**2, len(h), increasing=True), (np.array([trace(q) for q in h]) - p0) / h**2)
print(f"p_2: formula {p2:.10f}   from the traces {fit[0]:.10f}   relative difference {abs(fit[0] / p2 - 1):.1e}")
print(f"p_4: first formula {p4:.10f}   second formula {p4_parts:.10f}")
print(f"     from the traces {fit[1]:.10f}   relative difference {abs(fit[1] / p4 - 1):.1e}")

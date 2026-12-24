from mpmath import mp, mpf, matrix, exp, sqrt, pi, sinh, findroot, expm, det, inverse, eye, zeros, nstr
mp.dps = 50

g = lambda v: 5 * exp(-1 / v) * (1 - v - v * v) / v**2
v0, v1 = findroot(lambda v: g(v) - 1, mpf('0.25')), findroot(lambda v: g(v) - 1, mpf('0.43'))
r0, e = 1 - v0, 5 * exp(-1 / v0)
G, G1, G2 = 1 + e, -e / v0**2, e * (1 - 2 * v0) / v0**4
F, F2 = r0 * G, e * (1 - 3 * v0) / v0**4
S, tau = 2 * pi * sqrt(F), pi * r0 / sqrt(F)
print("r0 =", nstr(r0, 6), " r1 =", nstr(1 - v1, 6), " F(r0) =", nstr(F, 6), " F''(r0) =", nstr(F2, 6),
      " S =", nstr(S, 6), " tau0 =", nstr(tau, 6), " exp(tau0 sqrt(8 F''(r0))) =", nstr(exp(tau * sqrt(8 * F2)), 4))

def amplitude(d):
    n, N = 2 * d, 2 * d + 2
    X = lambda a: a[0:d, 0:N]
    P = lambda a: a[d:n, 0:N]
    A = zeros(n)
    for i in range(d): A[i, d + i] = 2
    A[d, 0], A[d + 1, 1] = 2 * G1 + 4 * r0 * G2, 2 * G1
    for i in (0, d): A[i, i + 1] += 2 * pi / tau; A[i + 1, i] -= 2 * pi / tau
    M = expm(tau * A, method='taylor')
    Pi, Rho = M[0:d, 0:d] + 1j * M[0:d, d:n], M[d:n, 0:d] + 1j * M[d:n, d:n]
    Theta = Rho * inverse(Pi)
    y, zeta, uX = zeros(d, N), zeros(n, N), zeros(n, N)
    zeta[0, d] = 1
    for i in range(d): y[i, i] = 1; zeta[d + i, d + 1 + i] = 1
    uX[1, N - 1], uX[d, N - 1] = 2 * sqrt(G), 2 * G1 * sqrt(r0)
    Mz = M * zeta
    phase = lambda a, b: (P(a).T * X(b) - X(a).T * P(b)) / 2
    w = Mz - zeta + uX
    D = y - X(w)
    Q = -y.T * y / 2 + 1j * P(w).T * (y - X(w) / 2) + 0.5j * (D.T * Theta * D)
    Q = Q + 1j * phase(uX, Mz) + 1j * phase(-zeta, uX + Mz)
    integral = pi**(-mpf(d) / 2) / sqrt(abs(det(Pi))) * pi**(mpf(N) / 2) / sqrt(abs(det(-(Q + Q.T) / 2)))
    a = 4 * pi * mpf(6)**(d - 2) * sqrt(r0) * integral
    return a / ((2 * pi)**(d + 1) * tau**2)

def trace_formula(d):
    c = 1 / (2 * pi * tau * sinh(tau * sqrt(8 * F2) / 2))
    return c if d == 2 else c * 6 / (2 * pi) * sqrt(pi / tau)

for d in (2, 3):
    a, b = amplitude(d), trace_formula(d)
    print(f"d = {d}:  c_* =", nstr(a, 20), "  trace formula", nstr(b, 20), "  relative difference", nstr(abs(a / b - 1), 2))

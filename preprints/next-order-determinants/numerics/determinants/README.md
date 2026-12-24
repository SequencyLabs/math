# Determinants with exactly the Gaussian density, d = 3

Programs written on 24 December 2026 by an AI system that checked the main theorem numerically. They are the source of Table 1 in Section 1.5 of the paper. Nothing here is a proof.

* `rad.py`: the radial problem `u = sqrt(rho) g(r) Y`. For mixed states a lower and an upper value of `T`; for determinants the best potential for given whole occupation numbers.
* `transport.py`: a radial change of variables that makes the density equal to `rho` at every point; the energy after this step. Every integral is computed in two ways, and the larger value is used.
* `det.py`: the choice of the occupation numbers (full angular shells only). `sweep.py`: many particle numbers.
* `gauss3.txt`: output for `n = 200, ..., 605` and `n = 1000, ..., 2005`. `low`, `up`: the two values of `(T-B)/P`; `TS`: `(E-B)/P` for the determinant; `D = TS - low`.

The energies `E` are upper bounds for `T_S`, up to quadrature errors. The restriction to full shells is strong, so `D` is not an estimate of `T_S - T` from below.

| `n` | 200-205 | 300-305 | 400-405 | 600-605 | 1000-1005 | 2000-2005 |
|---|---|---|---|---|---|---|
| largest `D` | 0.076 | 0.048 | 0.043 | 0.017 | 0.018 | 0.009 |

To repeat a part: `python3 sweep.py gauss 3 - 1 out 200,201,202,203,204,205 6` (NumPy and SciPy; about 7 s for each `n`).

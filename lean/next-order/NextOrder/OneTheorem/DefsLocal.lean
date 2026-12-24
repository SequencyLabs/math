module

public import NextOrder.OneTheorem.Defs
public import NextOrder.Profile.Smoother

/-!
# Definitions for the local comparison (Section 6) and for Fourier series on the cell

* `pw`, `fco`, `nsq`, `wn`: plane waves, Fourier coefficients and weights on the torus of side `ℓ`;
* `LFrame`: bounds, cut-offs and a time `t₀` for the operators `m(hD) - U` on `ℝ^d`;
* `cb`: a fixed cut-off function, `1` for `|x| ≤ 1/2` and `0` for `|x| ≥ 3/4`;
* `LocalAt`: the setting of Lemma 4 in local units: a torus operator `K = -k²Δ - u` whose potential
  is equal to a good potential `u'` on the unit ball around `z`, and arbitrary elsewhere;
* `wker`: the kernel of `χ(kD) F(K'/k) χ(kD)`, `K' = m(kD) - u'` on `L²(ℝ^d)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## 1. Fourier series on the cell -/

/-- The plane wave `e^{2πi n·x/ℓ}`, `n ∈ ℤ^d`.  It is `PerDet.chr ℓ n x` by `rfl`. -/
def pw (ℓ : ℝ) (n : Fin d → ℤ) (x : Pos d) : ℂ :=
  cexp (2 * Real.pi * I * ((∑ i, (n i : ℝ) * (x i / ℓ) : ℝ) : ℂ))

/-- The Fourier coefficient `ℓ^{-d} ∫_cell conj(e^{2πi n·x/ℓ}) f(x) dx`. -/
def fco (ℓ : ℝ) (f : Pos d → ℂ) (n : Fin d → ℤ) : ℂ :=
  (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∫ x in tcell d ℓ, conj (pw ℓ n x) * f x

/-- `|2πn/ℓ|²`, the eigenvalue of `-Δ` for the plane wave `pw ℓ n`. -/
def nsq (ℓ : ℝ) (n : Fin d → ℤ) : ℝ := (2 * Real.pi / ℓ) ^ 2 * ∑ i, (n i : ℝ) ^ 2

/-- The weight `1 + ∑ |n_i|`. -/
def wn (n : Fin d → ℤ) : ℝ := 1 + ∑ i, |(n i : ℝ)|

/-- Rapidly decreasing coefficients. -/
def RapidCo (c : (Fin d → ℤ) → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ n, wn n ^ N * ‖c n‖ ≤ C

/-- The weighted norms `∑_n (1+∑|n_i|)^{2s} |c_n|²` (Sobolev norms of a torus). -/
def wnorm (s : ℕ) (c : (Fin d → ℤ) → ℂ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (wn n ^ (2 * s) * ‖c n‖ ^ 2)

/-! ## 2. The frame on `ℝ^d` -/

/-- **The frame for the comparison.**  `IsFrame` is the setting of `Op.density_formula`: bounds `B`,
the radius `K` in which `m(p) = |p|²` and `χ(p) = 1`, a lower bound `v₀` for the potentials, a time
`t₀` in which no orbit near the energy surface returns, and the Fourier transform `κ` of a smoothing
kernel.  In addition: `χ` vanishes for `|p| ≥ K+1`, and `m(p) = |p|²` for `|p| ≤ K+2`; in the time
`t₀` positions and momenta change by at most `1/64`; and the kernel `kapOf κ = κ^` is `≥ 0`, and
bounded from below on `[-1,1]`. -/
structure LFrame (B : ℕ → ℝ) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    Prop where
  frame : IsFrame B K v₀ t₀ m χ κ
  supp : ∀ p, K + 1 ≤ ‖p‖ → χ p = 0
  wide : ∀ p, ‖p‖ ≤ K + 2 → m p = ‖p‖ ^ 2
  slow : B 1 * t₀ ≤ 1 / 64
  kap_nonneg : ∀ e, 0 ≤ Op.kapOf κ e
  kap_pos : ∃ c, 0 < c ∧ ∀ e, |e| ≤ 1 → c ≤ Op.kapOf κ e

/-- The kernel of `χ(hD) F(H/h) χ(hD)`, `H = m(hD) - U` on `L²(ℝ^d)`.  On the diagonal its real part
is `dens h m U χ F x`. -/
def wker (h : ℝ) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (F : ℝ → ℝ) (x y : Pos d) : ℂ :=
  ⟪pt h x χ, fcal F (hamh h m U) (pt h y χ)⟫_ℂ

/-- A cut-off function: `1` for `|x| ≤ 1/2`, `0` for `|x| ≥ 3/4`. -/
def cb (x : Pos d) : ℝ := Real.smoothTransition ((9 - 16 * ‖x‖ ^ 2) / 5)

theorem contDiff_cb : ContDiff ℝ ∞ (cb : Pos d → ℝ) := by
  unfold cb
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const _)

theorem cb_eq_one {x : Pos d} (h : ‖x‖ ≤ 1 / 2) : cb x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖x‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

theorem cb_eq_zero {x : Pos d} (h : 3 / 4 ≤ ‖x‖) : cb x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (3 / 4 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  linarith

theorem cb_mem (x : Pos d) : cb x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The smoothed value `⟨χ(kD)δ_y, cb(·-z)φ⟩ = (χ(kD) cb(·-z)φ)(y)`. -/
def smv (k : ℝ) (χ : 𝓢(Pos d, ℂ)) (z : Pos d) (φ : Pos d → ℂ) (y : Pos d) : ℂ :=
  ∫ x, conj ((pt k y χ : Pos d → ℂ) x) * (cb (x - z) * φ x)

/-! ## 3. The setting of Lemma 4 -/

/-- **The setting of Lemma 4** in local units, with the centre `z`.  `u` is the potential on the
torus of side `ℓ`, `u'` a potential on `ℝ^d` in the class `IsPot B K v₀`, with some room at both
ends (so that `u' + c` stays in the class for small `c`); `u = u'` on the closed unit ball around
`z`.  About `u` elsewhere nothing is assumed except `u ≤ k^{-q}`; also `ℓ ≤ k^{-q}`. -/
structure LocalAt (B : ℕ → ℝ) (K v₀ : ℝ) (q : ℕ) (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ)
    (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) : Prop where
  side : 4 ≤ ℓ
  side_le : ℓ ≤ (k ^ q)⁻¹
  smooth : ContDiff ℝ ∞ u
  per : Geom.Invariant u (.periodic ℓ)
  up : ∀ x, u x ≤ (k ^ q)⁻¹
  pot : IsPot B K v₀ u'
  low : ∀ x, 2 * v₀ ≤ u' x
  high : ∀ x, u' x ≤ K ^ 2 - 2
  eq : ∀ x, ‖x - z‖ ≤ 1 → u x = u' x
  eig : Eig ℓ k u e φ

/-- A bound for `lam` on every interval `[n,n+1]`, with a finite sum: the right side of (6.5). -/
structure IsWindow (lam : ℝ → ℝ) (a : ℤ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ lam s
  rapid : Rapid lam
  summable : Summable a
  le : ∀ n : ℤ, ∀ s ∈ Icc (n : ℝ) (n + 1), lam s ≤ a n

end NextOrder.OneTheorem.Upper

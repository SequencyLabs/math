/-
Kinetic energy at prescribed density: the weights, the constants and the closed chains.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Patch
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weights, constants, closed chains

This file follows `notes/proof/LOWER.md`, Section 2 and Lemmas 1 and 7.

* Exponents: `expM d = d + 2` is `m₀`, `expN d = 2 + 2 m₀` is `N`, `expK d = 2 N + 1` is `κ`.
* Weights: `slowW k r = (1+r²)^{-k}` is `ϖ`, `slowG k r = ∫_r^∞ ϖ` is `G`,
  `polyT k z = 2^k (1+|z|²)^k` is `T` for `k = κ` and `T₁` for `k = κ + 1`,
  `vecW m z = (1+|z|²)^{-m}` is `W` for `m = m₀`.
* `linkX n a t = max(0, t - n·a, |a| - 3t)` is `X` of Lemma 6, and
  `linkW N n a t = (1 + X²)^{-N}`.  `linkW_chain` and `linkW_chain_two` are Lemma 7.
* Constants: `constC1 d`, `constC2 d`, `fermiLam d = Λ`, `potB d = b`, with (2.1) in
  `two_pi_mul_le_one`.  All four are given by the formulas of `LOWER.md`; no numerical value may be
  put in their place.
* Cutoffs: `cutR` is `R`, and `patchR c` is the Schwartz function `ξ ↦ R(ξ - c)`.
* Weighted norm: `wSq f = Q(f)² ∈ [0,∞]` and `wNorm f = Q(f)` as a real number, which is
  meaningful if `wSq f ≠ ⊤`.  `constQ0 d = Q(σ_n)` and `constQ1 d = Q(φ_c)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

/-! ## The weights on the line -/

section Line

/-- `ϖ(r) = (1+r²)^{-k}`. -/
def slowW (k : ℕ) (r : ℝ) : ℝ := ((1 + r ^ 2) ^ k)⁻¹

/-- The bounded decreasing weight `G(r) = ∫_r^∞ ϖ = ∫_0^∞ ϖ(r+t) dt`. -/
def slowG (k : ℕ) (r : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), slowW k (r + t)

theorem slowW_pos (k : ℕ) (r : ℝ) : 0 < slowW k r := by unfold slowW; positivity

theorem slowW_le_one (k : ℕ) (r : ℝ) : slowW k r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg r]))

theorem continuous_slowW (k : ℕ) : Continuous (slowW k) := by
  unfold slowW
  exact Continuous.inv₀ (by fun_prop) fun r => by positivity

/-- Lemma 1 (a): slow variation of `ϖ`. -/
theorem slowW_le_mul (k : ℕ) (r s : ℝ) :
    slowW k r ≤ 2 ^ k * (1 + (r - s) ^ 2) ^ k * slowW k s := by
  unfold slowW
  rw [← mul_pow, ← inv_pow, ← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (r + (r - s)), sq_nonneg r, sq_nonneg (r - s),
    mul_nonneg (sq_nonneg r) (sq_nonneg (r - s))]

theorem slowW_le_inv {k : ℕ} (hk : 1 ≤ k) (r : ℝ) : slowW k r ≤ (1 + r ^ 2)⁻¹ := by
  refine inv_anti₀ (by positivity) ?_
  calc 1 + r ^ 2 = (1 + r ^ 2) ^ 1 := (pow_one _).symm
    _ ≤ (1 + r ^ 2) ^ k := pow_le_pow_right₀ (by nlinarith [sq_nonneg r]) hk

theorem integrable_slowW {k : ℕ} (hk : 1 ≤ k) : Integrable (slowW k) := by
  refine integrable_inv_one_add_sq.mono' (continuous_slowW k).aestronglyMeasurable
    (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (slowW_pos k r)]
  exact slowW_le_inv hk r

theorem integrableOn_slowW {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    IntegrableOn (fun t => slowW k (r + t)) (Ioi 0) :=
  ((integrable_slowW hk).comp_add_left r).integrableOn

theorem slowG_eq (k : ℕ) (r : ℝ) : slowG k r = ∫ t in Ioi r, slowW k t := by
  rw [slowG, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi r).indicator (slowW k)) r]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [indicator]

/-- Lemma 1 (a): slow variation of `G`. -/
theorem slowG_le_mul {k : ℕ} (hk : 1 ≤ k) (r s : ℝ) :
    slowG k r ≤ 2 ^ k * (1 + (r - s) ^ 2) ^ k * slowG k s := by
  unfold slowG
  rw [← integral_const_mul]
  refine integral_mono (integrableOn_slowW hk r) ((integrableOn_slowW hk s).const_mul _)
    fun t => ?_
  simpa using slowW_le_mul k (r + t) (s + t)

/-- Lemma 1 (b): `G' = -ϖ`. -/
theorem hasDerivAt_slowG {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    HasDerivAt (slowG k) (-slowW k r) r := by
  have h1 : ∀ s, slowG k s = slowG k 0 - ∫ t in (0 : ℝ)..s, slowW k t := fun s => by
    rw [slowG_eq, slowG_eq, intervalIntegral.integral_Ioi_sub_Ioi'
      (integrable_slowW hk).integrableOn (integrable_slowW hk).integrableOn |>.symm]
    ring
  have h2 := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := r)
    ((continuous_slowW k).intervalIntegrable _ _)
    ((continuous_slowW k).stronglyMeasurableAtFilter _ _)
    (continuous_slowW k).continuousAt).const_sub (slowG k 0)
  exact h2.congr_of_eventuallyEq (.of_forall h1)

theorem continuous_slowG {k : ℕ} (hk : 1 ≤ k) : Continuous (slowG k) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_slowG hk r).continuousAt

theorem slowG_pos {k : ℕ} (hk : 1 ≤ k) (r : ℝ) : 0 < slowG k r := by
  rw [slowG, setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun t => (slowW_pos k _).le) (integrableOn_slowW hk r)]
  have : Function.support (fun t => slowW k (r + t)) = univ := by
    ext t
    simp [(slowW_pos k _).ne']
  simp [this]

/-- Lemma 1 (c), with the value of `ϖ` at the first point. -/
theorem abs_slowG_sub_le {k : ℕ} (hk : 1 ≤ k) (r r' : ℝ) :
    |slowG k r - slowG k r'| ≤ 2 ^ k * (1 + (r - r') ^ 2) ^ k * slowW k r * |r - r'| := by
  have hb : ∀ s ∈ uIcc r r', ‖-slowW k s‖ ≤ 2 ^ k * (1 + (r - r') ^ 2) ^ k * slowW k r := by
    intro s hs
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (slowW_pos k s)]
    refine (slowW_le_mul k s r).trans ?_
    have h1 : (s - r) ^ 2 ≤ (r - r') ^ 2 := by
      have := abs_sub_left_of_mem_uIcc hs
      rw [sq_le_sq, abs_sub_comm r r']
      exact this
    have := (slowW_pos k r).le
    gcongr
  have := (convex_uIcc r r').norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_slowG hk s).hasDerivWithinAt) hb right_mem_uIcc left_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- Lemma 1 (d): decay of `G` on the right. -/
theorem slowG_succ_le {j : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    slowG (j + 1) r ≤ Real.pi * ((1 + r ^ 2) ^ j)⁻¹ := by
  have h1 : slowG (j + 1) r ≤ ∫ t in Ioi (0 : ℝ), (1 + (r + t) ^ 2)⁻¹ * ((1 + r ^ 2) ^ j)⁻¹ := by
    refine setIntegral_mono_on (integrableOn_slowW (by omega) r)
      ((integrable_inv_one_add_sq.comp_add_left r).integrableOn.mul_const _) measurableSet_Ioi
        fun t ht => ?_
    have ht : 0 < t := ht
    rw [slowW, pow_succ', mul_inv]
    gcongr
    nlinarith
  refine h1.trans ?_
  rw [integral_mul_const]
  gcongr
  have h2 : ∫ t in Ioi (0 : ℝ), (1 + (r + t) ^ 2)⁻¹ ≤ ∫ t, (1 + (r + t) ^ 2)⁻¹ :=
    setIntegral_le_integral (integrable_inv_one_add_sq.comp_add_left r)
      (.of_forall fun t => by positivity)
  refine h2.trans (le_of_eq ?_)
  rw [integral_add_left_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) r]
  exact integral_univ_inv_one_add_sq

/-- Lemma 1 (b): `G` is decreasing. -/
theorem slowG_anti {k : ℕ} (hk : 1 ≤ k) : Antitone (slowG k) :=
  antitone_of_deriv_nonpos (fun r => (hasDerivAt_slowG hk r).differentiableAt) fun r => by
    rw [(hasDerivAt_slowG hk r).deriv]
    linarith [slowW_pos k r]

/-- Lemma 1 (b): `G ≤ π`. -/
theorem slowG_le_pi {k : ℕ} (hk : 1 ≤ k) (r : ℝ) : slowG k r ≤ Real.pi := by
  rw [slowG_eq]
  refine (setIntegral_le_integral (integrable_slowW hk)
    (.of_forall fun t => (slowW_pos k t).le)).trans ?_
  rw [← integral_univ_inv_one_add_sq]
  exact integral_mono (integrable_slowW hk) integrable_inv_one_add_sq fun r => slowW_le_inv hk r

theorem abs_slowG_le {k : ℕ} (hk : 1 ≤ k) (r : ℝ) : |slowG k r| ≤ Real.pi := by
  rw [abs_of_pos (slowG_pos hk r)]
  exact slowG_le_pi hk r

theorem abs_slowW_le (k : ℕ) (r : ℝ) : |slowW k r| ≤ 1 := by
  rw [abs_of_pos (slowW_pos k r)]
  exact slowW_le_one k r

theorem hasDerivAt_slowW (k : ℕ) (r : ℝ) :
    HasDerivAt (slowW k) (-(2 * k * r * slowW (k + 1) r)) r := by
  rcases k with _ | k
  · have h : slowW 0 = fun _ => (1 : ℝ) := by ext r; simp [slowW]
    rw [h]
    simpa using hasDerivAt_const r (1 : ℝ)
  · have h0 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    have h := (((hasDerivAt_pow 2 r).const_add 1).pow (k + 1)).inv (pow_ne_zero (k + 1) h0)
    refine h.congr_deriv ?_
    simp only [slowW, Pi.pow_apply]
    push_cast
    field_simp
    ring

/-- Lemma 1 (e): `|ϖ'| ≤ k`. -/
theorem abs_deriv_slowW_le (k : ℕ) (r : ℝ) : |-(2 * k * r * slowW (k + 1) r)| ≤ k := by
  have h1 : |2 * r| ≤ 1 + r ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r + 1), sq_nonneg (r - 1)]
  have h2 : slowW (k + 1) r ≤ (1 + r ^ 2)⁻¹ := slowW_le_inv (by omega) r
  rw [abs_neg, show 2 * (k : ℝ) * r * slowW (k + 1) r = k * (2 * r * slowW (k + 1) r) by ring,
    abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (slowW_pos (k + 1) r)]
  refine mul_le_of_le_one_right k.cast_nonneg ?_
  calc |2 * r| * slowW (k + 1) r ≤ (1 + r ^ 2) * (1 + r ^ 2)⁻¹ := by
        have := (slowW_pos (k + 1) r).le
        gcongr
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- `ϖ` is Lipschitz with the constant `k`. -/
theorem abs_slowW_sub_le (k : ℕ) (r s : ℝ) : |slowW k r - slowW k s| ≤ k * |r - s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := slowW k) (C := (k : ℝ))
    (fun x _ => (hasDerivAt_slowW k x).hasDerivWithinAt) (fun x _ => abs_deriv_slowW_le k x)
    (mem_univ s) (mem_univ r)
  simpa [Real.norm_eq_abs] using h

/-- Lemma 1 (e): `|G(r+h) - G(r) + h ϖ(r)| ≤ (k/2) h²`; here with the constant `k`, which is
enough. -/
theorem abs_slowG_add_sub_le {k : ℕ} (hk : 1 ≤ k) (r h : ℝ) :
    |slowG k (r + h) - slowG k r + h * slowW k r| ≤ k * h ^ 2 := by
  have hd : ∀ s ∈ uIcc r (r + h), HasDerivWithinAt (fun s => slowG k s + (s - r) * slowW k r)
      (-slowW k s + slowW k r) (uIcc r (r + h)) s := fun s _ => by
    have h1 := (hasDerivAt_slowG hk s).add (((hasDerivAt_id s).sub_const r).mul_const (slowW k r))
    rw [one_mul] at h1
    exact h1.hasDerivWithinAt
  have hb : ∀ s ∈ uIcc r (r + h), ‖-slowW k s + slowW k r‖ ≤ k * |h| := fun s hs => by
    have h1 := abs_sub_left_of_mem_uIcc hs
    rw [add_sub_cancel_left] at h1
    rw [Real.norm_eq_abs, neg_add_eq_sub]
    refine (abs_slowW_sub_le k r s).trans ?_
    rw [abs_sub_comm]
    gcongr
  have h2 := (convex_uIcc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_self, zero_mul, add_zero] at h2
  rw [show slowG k (r + h) - slowG k r + h * slowW k r
    = slowG k (r + h) + h * slowW k r - slowG k r by ring]
  refine h2.trans (le_of_eq ?_)
  rw [mul_assoc, abs_mul_abs_self, sq]

end Line

/-! ## The weights in space -/

section Space

variable {E : Type*} [NormedAddCommGroup E]

/-- `2^k (1+|z|²)^k`.  This is `T` for `k = κ` and `T₁` for `k = κ + 1`. -/
def polyT (k : ℕ) (z : E) : ℝ := 2 ^ k * (1 + ‖z‖ ^ 2) ^ k

/-- `(1+|z|²)^{-m}`.  This is `W` for `m = m₀`. -/
def vecW (m : ℕ) (z : E) : ℝ := ((1 + ‖z‖ ^ 2) ^ m)⁻¹

theorem continuous_polyT (k : ℕ) : Continuous (polyT k : E → ℝ) := by unfold polyT; fun_prop

theorem polyT_pos (k : ℕ) (z : E) : 0 < polyT k z := by unfold polyT; positivity

theorem one_le_polyT (k : ℕ) (z : E) : 1 ≤ polyT k z := by
  rw [polyT, ← mul_pow]
  exact one_le_pow₀ (by nlinarith [sq_nonneg ‖z‖])

theorem polyT_neg (k : ℕ) (z : E) : polyT k (-z) = polyT k z := by rw [polyT, polyT, norm_neg]

theorem polyT_succ (k : ℕ) (z : E) : polyT (k + 1) z = polyT k z * (2 * (1 + ‖z‖ ^ 2)) := by
  rw [polyT, polyT]
  ring

/-- Lemma 1 (f): `T ≤ T₁`. -/
theorem polyT_le_succ (k : ℕ) (z : E) : polyT k z ≤ polyT (k + 1) z := by
  rw [polyT_succ]
  exact le_mul_of_one_le_right (polyT_pos k z).le (by nlinarith [sq_nonneg ‖z‖])

/-- Lemma 1 (f): `|z| T(z) ≤ T₁(z)`. -/
theorem norm_mul_polyT_le (k : ℕ) (z : E) : ‖z‖ * polyT k z ≤ polyT (k + 1) z := by
  rw [polyT_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg ‖z‖])
    (polyT_pos k z).le

theorem norm_sq_le_polyT {k : ℕ} (hk : 1 ≤ k) (z : E) : ‖z‖ ^ 2 ≤ polyT k z := by
  rw [polyT, ← mul_pow]
  calc ‖z‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖]
    _ = (2 * (1 + ‖z‖ ^ 2)) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖]) hk

/-- Lemma 1 (f): `T₁(z+y) ≤ T₁(z) T₁(y)`. -/
theorem polyT_add_le (k : ℕ) (z y : E) : polyT k (z + y) ≤ polyT k z * polyT k y := by
  rw [polyT, polyT, polyT, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have h1 : ‖z + y‖ ^ 2 ≤ (‖z‖ + ‖y‖) ^ 2 := by gcongr; exact norm_add_le z y
  nlinarith [sq_nonneg (‖z‖ - ‖y‖), sq_nonneg ‖z‖, sq_nonneg ‖y‖,
    mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖y‖)]

theorem continuous_vecW (m : ℕ) : Continuous (vecW m : E → ℝ) := by
  unfold vecW
  exact Continuous.inv₀ (by fun_prop) fun z => by positivity

theorem vecW_pos (m : ℕ) (z : E) : 0 < vecW m z := by unfold vecW; positivity

theorem vecW_le_one (m : ℕ) (z : E) : vecW m z ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖z‖]))

theorem vecW_neg (m : ℕ) (z : E) : vecW m (-z) = vecW m z := by rw [vecW, vecW, norm_neg]

variable [InnerProductSpace ℝ E]

theorem abs_inner_le_norm_of_le_one {e : E} (he : ‖e‖ ≤ 1) (z : E) : |inner ℝ e z| ≤ ‖z‖ :=
  (abs_real_inner_le_norm e z).trans (mul_le_of_le_one_left (norm_nonneg z) he)

/-- The factor of slow variation, for two points whose arguments differ by `e·z`. -/
theorem slowFactor_le {e : E} (he : ‖e‖ ≤ 1) (k : ℕ) {r s : ℝ} {z : E}
    (h : r - s = inner ℝ e z) : 2 ^ k * (1 + (r - s) ^ 2) ^ k ≤ polyT k z := by
  have h1 : (r - s) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h, ← sq_abs]
    gcongr
    exact abs_inner_le_norm_of_le_one he z
  rw [polyT]
  gcongr

/-- Lemma 1 (a) in space: `G(r) ≤ T(z) G(s)` if `r - s = e·z`, `|e| ≤ 1`. -/
theorem slowG_le_polyT_mul {k : ℕ} (hk : 1 ≤ k) {e : E} (he : ‖e‖ ≤ 1) {r s : ℝ} {z : E}
    (h : r - s = inner ℝ e z) : slowG k r ≤ polyT k z * slowG k s :=
  (slowG_le_mul hk r s).trans
    (mul_le_mul_of_nonneg_right (slowFactor_le he k h) (slowG_pos hk s).le)

/-- Lemma 1 (c) in space: `|G(r) - G(s)| ≤ T₁(z) min(ϖ(r), ϖ(s))` if `r - s = e·z`. -/
theorem abs_slowG_sub_le_polyT {k : ℕ} (hk : 1 ≤ k) {e : E} (he : ‖e‖ ≤ 1) {r s : ℝ} {z : E}
    (h : r - s = inner ℝ e z) :
    |slowG k r - slowG k s| ≤ polyT (k + 1) z * min (slowW k r) (slowW k s) := by
  have h1 : |r - s| ≤ ‖z‖ := h ▸ abs_inner_le_norm_of_le_one he z
  have h2 := slowFactor_le he k h
  have key : ∀ x : ℝ, 0 ≤ x → 2 ^ k * (1 + (r - s) ^ 2) ^ k * x * |r - s| ≤
      polyT (k + 1) z * x := fun x hx => by
    calc _ = |r - s| * (2 ^ k * (1 + (r - s) ^ 2) ^ k) * x := by ring
      _ ≤ ‖z‖ * polyT k z * x := by gcongr
      _ ≤ _ := by gcongr; exact norm_mul_polyT_le k z
  rcases min_choice (slowW k r) (slowW k s) with h3 | h3 <;> rw [h3]
  · exact (abs_slowG_sub_le hk r s).trans (key _ (slowW_pos k r).le)
  · rw [abs_sub_comm]
    refine (abs_slowG_sub_le hk s r).trans ?_
    rw [abs_sub_comm s r, show (s - r) ^ 2 = (r - s) ^ 2 by ring]
    exact key _ (slowW_pos k s).le

end Space

/-! ## Closed chains -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma 7 for general bounds `Y` of the links.  Displacements `a₀ + a₁ + a₂ = 0`, times
`t₀ + t₁ + t₂ = τ`; one of the links is long. -/
theorem chain {n : E} (m : ℕ) {a : Fin 3 → E} {t : Fin 3 → ℝ} {τ : ℝ} {Y : Fin 3 → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hτ : ∑ i, t i = τ) (ha : ∑ i, a i = 0)
    (h1 : ∀ i, t i - inner ℝ n (a i) ≤ Y i) (h2 : ∀ i, ‖a i‖ - 3 * t i ≤ Y i) :
    ∏ i, ((1 + Y i ^ 2) ^ (2 + 2 * m))⁻¹ ≤ 100 ^ (2 + 2 * m) * (((1 + τ ^ 2) ^ 2)⁻¹ *
      (((1 + ‖a 0‖ ^ 2) ^ m)⁻¹ * ((1 + ‖a 2‖ ^ 2) ^ m)⁻¹)) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) Y
    ⟨0, Finset.mem_univ _⟩
  have hj' : ∀ i, Y i ≤ Y j := fun i => hj i (Finset.mem_univ i)
  have hτ0 : 0 ≤ τ := hτ ▸ Finset.sum_nonneg fun i _ => ht i
  have hτ1 : τ ≤ 3 * Y j := by
    have h3 : ∑ i, (t i - inner ℝ n (a i)) = τ := by
      rw [Finset.sum_sub_distrib, hτ, ← inner_sum, ha, inner_zero_right, sub_zero]
    calc τ = ∑ i, (t i - inner ℝ n (a i)) := h3.symm
      _ ≤ ∑ _i : Fin 3, Y j := Finset.sum_le_sum fun i _ => (h1 i).trans (hj' i)
      _ = 3 * Y j := by simp
  have hY0 : 0 ≤ Y j := by linarith
  have hti : ∀ i, t i ≤ τ := fun i =>
    hτ ▸ Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)
  have hai : ∀ i, ‖a i‖ ≤ 10 * Y j := fun i => by
    have := h2 i
    have := hti i
    have := hj' i
    linarith
  have key : ∀ b : ℝ, 0 ≤ b → b ≤ 10 * Y j → (1 + Y j ^ 2)⁻¹ ≤ 100 * (1 + b ^ 2)⁻¹ := by
    intro b hb hb'
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hY0]
  have hone : ∀ i, ((1 + Y i ^ 2) ^ (2 + 2 * m))⁻¹ ≤ 1 := fun i =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (Y i)]))
  calc ∏ i, ((1 + Y i ^ 2) ^ (2 + 2 * m))⁻¹ ≤ ((1 + Y j ^ 2) ^ (2 + 2 * m))⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        refine mul_le_of_le_one_right (by positivity) ?_
        exact Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ => hone i
    _ = (1 + Y j ^ 2)⁻¹ ^ 2 * ((1 + Y j ^ 2)⁻¹ ^ m * (1 + Y j ^ 2)⁻¹ ^ m) := by
        rw [← inv_pow]; ring
    _ ≤ (100 * (1 + τ ^ 2)⁻¹) ^ 2 * ((100 * (1 + ‖a 0‖ ^ 2)⁻¹) ^ m *
          (100 * (1 + ‖a 2‖ ^ 2)⁻¹) ^ m) := by
        have k1 := key τ hτ0 (by linarith [hY0])
        have k2 := key _ (norm_nonneg _) (hai 0)
        have k3 := key _ (norm_nonneg _) (hai 2)
        gcongr
    _ = _ := by simp only [mul_pow, inv_pow]; ring

/-- `X = max(0, t - n·a, |a| - 3t)`, for a link with displacement `a` and time `t`. -/
def linkX (n a : E) (t : ℝ) : ℝ := max 0 (max (t - inner ℝ n a) (‖a‖ - 3 * t))

/-- The bound `(1 + X²)^{-N}` of one link. -/
def linkW (N : ℕ) (n a : E) (t : ℝ) : ℝ := ((1 + linkX n a t ^ 2) ^ N)⁻¹

theorem linkX_nonneg (n a : E) (t : ℝ) : 0 ≤ linkX n a t := le_max_left _ _

theorem le_linkX₁ (n a : E) (t : ℝ) : t - inner ℝ n a ≤ linkX n a t :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem le_linkX₂ (n a : E) (t : ℝ) : ‖a‖ - 3 * t ≤ linkX n a t :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem linkW_pos (N : ℕ) (n a : E) (t : ℝ) : 0 < linkW N n a t := by unfold linkW; positivity

theorem linkW_le_one (N : ℕ) (n a : E) (t : ℝ) : linkW N n a t ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (linkX n a t)]))

theorem linkW_zero (N : ℕ) (n : E) : linkW N n 0 0 = 1 := by simp [linkW, linkX]

/-- **Closed chains with three links** (Lemma 7): displacements `a₁ + a₂ + a₃ = 0`, times
`t₁ + t₂ + t₃ = τ`. -/
theorem linkW_chain (n : E) (m : ℕ) {a₁ a₂ a₃ : E} {t₁ t₂ t₃ τ : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂)
    (h3 : 0 ≤ t₃) (hτ : t₁ + t₂ + t₃ = τ) (ha : a₁ + a₂ + a₃ = 0) :
    linkW (2 + 2 * m) n a₁ t₁ * linkW (2 + 2 * m) n a₂ t₂ * linkW (2 + 2 * m) n a₃ t₃ ≤
      100 ^ (2 + 2 * m) * (((1 + τ ^ 2) ^ 2)⁻¹ * (vecW m a₁ * vecW m a₃)) := by
  have h := chain (n := n) m (a := ![a₁, a₂, a₃]) (t := ![t₁, t₂, t₃]) (τ := τ)
    (Y := ![linkX n a₁ t₁, linkX n a₂ t₂, linkX n a₃ t₃]) (by simp [Fin.forall_fin_succ, *])
    (by simp [Fin.sum_univ_succ, ← hτ]; ring) (by simp [Fin.sum_univ_succ, ← ha]; abel)
    (Fin.forall_fin_succ.2 ⟨le_linkX₁ n a₁ t₁, Fin.forall_fin_two.2
      ⟨le_linkX₁ n a₂ t₂, le_linkX₁ n a₃ t₃⟩⟩)
    (Fin.forall_fin_succ.2 ⟨le_linkX₂ n a₁ t₁, Fin.forall_fin_two.2
      ⟨le_linkX₂ n a₂ t₂, le_linkX₂ n a₃ t₃⟩⟩)
  rw [Fin.prod_univ_three] at h
  exact h

/-- **Closed chains with two links**: displacements `z`, `-z`, times `r + r' = τ`. -/
theorem linkW_chain_two (n : E) (m : ℕ) {z : E} {r r' τ : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hτ : r + r' = τ) : linkW (2 + 2 * m) n z r * linkW (2 + 2 * m) n (-z) r' ≤
      100 ^ (2 + 2 * m) * (((1 + τ ^ 2) ^ 2)⁻¹ * vecW m z) := by
  have h := linkW_chain n m (a₁ := z) (a₂ := 0) (a₃ := -z) hr le_rfl hr' (by simpa using hτ)
    (by simp)
  rw [linkW_zero, mul_one] at h
  refine h.trans ?_
  have h1 := vecW_pos m z
  gcongr
  exact mul_le_of_le_one_right h1.le (vecW_le_one m _)

end Chain

/-! ## The cutoff `R` -/

section CutR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth bump that vanishes on `|ζ| ≥ 1/4`, before the normalisation. -/
def cutRaw : E → ℝ := (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : E))

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_cutRaw : ContDiff ℝ ∞ (cutRaw : E → ℝ) := ContDiffBump.contDiff _

omit [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_cutRaw : HasCompactSupport (cutRaw : E → ℝ) :=
  ContDiffBump.hasCompactSupport _

omit [MeasurableSpace E] [BorelSpace E] in
theorem cutRaw_eq_zero {ζ : E} (h : 1 / 4 ≤ ‖ζ‖) : cutRaw ζ = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa using h)

theorem integral_cutRaw_sq_pos : 0 < ∫ ξ : E, cutRaw ξ ^ 2 := by
  have h1 : Continuous fun ξ : E => cutRaw ξ ^ 2 := contDiff_cutRaw.continuous.pow 2
  refine h1.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_cutRaw.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
    (fun ξ => sq_nonneg _) (x := 0) ?_
  have h2 : cutRaw (0 : E) = 1 := ContDiffBump.one_of_mem_closedBall _ (by simp)
  rw [h2]
  norm_num

/-- The cutoff `R`: smooth, `R = 0` on `|ζ| ≥ 1/4`, and `∫ R² = 1`. -/
def cutR (ζ : E) : ℝ := (√(∫ ξ : E, cutRaw ξ ^ 2))⁻¹ * cutRaw ζ

theorem contDiff_cutR : ContDiff ℝ ∞ (cutR : E → ℝ) := contDiff_const.mul contDiff_cutRaw

theorem hasCompactSupport_cutR : HasCompactSupport (cutR : E → ℝ) :=
  hasCompactSupport_cutRaw.mul_left

theorem cutR_eq_zero {ζ : E} (h : 1 / 4 ≤ ‖ζ‖) : cutR ζ = 0 := by
  rw [cutR, cutRaw_eq_zero h, mul_zero]

theorem integral_cutR_sq : ∫ ζ : E, cutR ζ ^ 2 = 1 := by
  simp only [cutR, mul_pow]
  rw [integral_const_mul, inv_pow, Real.sq_sqrt integral_cutRaw_sq_pos.le,
    inv_mul_cancel₀ integral_cutRaw_sq_pos.ne']

theorem integrable_cutR_sq : Integrable fun ζ : E => cutR ζ ^ 2 :=
  (contDiff_cutR.continuous.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_cutR.comp_left (g := fun t : ℝ => t ^ 2) (by simp))

/-- `R_c(ξ) = R(ξ - c)`, as a Schwartz function. -/
def patchR (c : E) : 𝓢(E, ℂ) := testC (fun ξ => cutR (ξ - c))
  (contDiff_cutR.comp (contDiff_id.sub contDiff_const))
  (hasCompactSupport_cutR.comp_homeomorph (Homeomorph.subRight c))

theorem patchR_apply (c ξ : E) : patchR c ξ = (cutR (ξ - c) : ℂ) := rfl

theorem conj_patchR (c ξ : E) : conj (patchR c ξ) = patchR c ξ := conj_testC _ _ _ ξ

theorem patchR_eq_zero {c ξ : E} (h : 1 / 4 ≤ ‖ξ - c‖) : patchR c ξ = 0 := by
  rw [patchR_apply, cutR_eq_zero h, Complex.ofReal_zero]

theorem enorm_patchR_sq (c ξ : E) : ‖patchR c ξ‖ₑ ^ 2 = ENNReal.ofReal (cutR (ξ - c) ^ 2) := by
  rw [patchR_apply, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `∫ R_c(ξ)² dc = 1` for every `ξ`. -/
theorem lintegral_enorm_patchR_center (ξ : E) : ∫⁻ c, ‖patchR c ξ‖ₑ ^ 2 = 1 := by
  simp only [enorm_patchR_sq]
  rw [lintegral_sub_left_eq_self (fun ζ : E => ENNReal.ofReal (cutR ζ ^ 2)) ξ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_cutR_sq (.of_forall fun ζ => sq_nonneg _),
    integral_cutR_sq, ENNReal.ofReal_one]

/-- `∫ R_c(ξ)² dξ = 1` for every `c`. -/
theorem lintegral_enorm_patchR (c : E) : ∫⁻ ξ, ‖patchR c ξ‖ₑ ^ 2 = 1 := by
  simp only [enorm_patchR_sq]
  rw [lintegral_sub_right_eq_self (fun ζ : E => ENNReal.ofReal (cutR ζ ^ 2)) c,
    ← ofReal_integral_eq_lintegral_ofReal integrable_cutR_sq (.of_forall fun ζ => sq_nonneg _),
    integral_cutR_sq, ENNReal.ofReal_one]

/-- `φ_c(z) = e(c·z) Ř(z)`. -/
theorem fourierInv_patchR (c z : E) : (𝓕⁻ (patchR c)) z =
    (Real.fourierChar (inner ℝ c z) : ℂ) * (𝓕⁻ (patchR (0 : E))) z :=
  fourierInv_of_translate (fun ξ => by simp [patchR_apply]) z

/-- `|φ_c| = |Ř|`. -/
theorem norm_fourierInv_patchR (c z : E) :
    ‖(𝓕⁻ (patchR c)) z‖ = ‖(𝓕⁻ (patchR (0 : E))) z‖ := by
  rw [fourierInv_patchR, norm_mul, Circle.norm_coe, one_mul]

/-- `∫ |Ř|² = 1`. -/
theorem lintegral_enorm_fourierInv_patchR :
    ∫⁻ z : E, ‖(𝓕⁻ (patchR (0 : E))) z‖ₑ ^ 2 = 1 := by
  have h1 : ∫⁻ z : E, ‖(𝓕⁻ (patchR (0 : E))) z‖ₑ ^ 2 = ‖checkLp (patchR (0 : E))‖ₑ ^ 2 := by
    rw [lp_enorm_sq]
    exact lintegral_congr_ae ((checkLp_ae (patchR (0 : E))).mono fun z hz => by simp only [hz])
  have h2 : ‖(𝓕 (checkLp (patchR (0 : E))) : Lp ℂ 2 (volume : Measure E))‖ₑ ^ 2 =
      ‖checkLp (patchR (0 : E))‖ₑ ^ 2 := by
    rw [← ofReal_norm_sq, ← ofReal_norm_sq]
    congr 2
    exact (Lp.fourierTransformₗᵢ E ℂ).norm_map _
  rw [h1, ← h2, lp_enorm_sq, ← lintegral_enorm_patchR (0 : E)]
  exact lintegral_congr_ae ((fourier_checkLp_ae (patchR (0 : E))).mono fun z hz => by
    simp only [hz])

/-- **The cutoffs near the Fermi sphere are patch symbols**: if `| |c| - Λ | ≤ 3/4`, `c ≠ 0` and
`n = c/|c|`, then `R_c` is real and vanishes on `|ξ - Λ n| ≥ 1`. -/
theorem isPatchSymbol_patchR {Λ : ℝ} {c : E} (hc : c ≠ 0) (h : |‖c‖ - Λ| ≤ 3 / 4) :
    IsPatchSymbol Λ (‖c‖⁻¹ • c) (patchR c) where
  conj_eq := conj_patchR c
  eq_zero ξ hξ := by
    refine patchR_eq_zero ?_
    have h0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    have h1 : c - Λ • (‖c‖⁻¹ • c) = (‖c‖ - Λ) • (‖c‖⁻¹ • c) := by
      rw [sub_smul, smul_inv_smul₀ h0]
    have h2 : ‖c - Λ • (‖c‖⁻¹ • c)‖ ≤ 3 / 4 := by
      rw [h1, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0, mul_one]
      exact h
    have h3 : ‖ξ - Λ • (‖c‖⁻¹ • c)‖ ≤ ‖ξ - c‖ + ‖c - Λ • (‖c‖⁻¹ • c)‖ := by
      rw [← sub_add_sub_cancel ξ c]
      exact norm_add_le _ _
    linarith

end CutR

/-! ## The constants -/

section Constants

/-- `m₀ = d + 2`. -/
def expM (d : ℕ) : ℕ := d + 2

/-- `N = 2 m₀ + 2 = 2d + 6`. -/
def expN (d : ℕ) : ℕ := 2 + 2 * expM d

/-- `κ = 2 N + 1`. -/
def expK (d : ℕ) : ℕ := 2 * expN d + 1

theorem one_le_expK (d : ℕ) : 1 ≤ expK d := Nat.le_add_left 1 _

/-- `C₁ = ∫ |(|ζ|² S)ˇ| T₁`. -/
def constC1 (d : ℕ) : ℝ :=
  ∫ z : Pos d, ‖(𝓕⁻ (patchQC (0 : ℝ) (0 : Pos d))) z‖ * polyT (expK d + 1) z

/-- `C₂ = (∫ |Š| T₁)²`. -/
def constC2 (d : ℕ) : ℝ :=
  (∫ z : Pos d, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) z‖ * polyT (expK d + 1) z) ^ 2

/-- The radius of the Fermi ball, `Λ = 1 + 4π C₁`. -/
def fermiLam (d : ℕ) : ℝ := 1 + 4 * Real.pi * constC1 d

/-- The bound of the potential, `b = 1/(2 + 4π C₂)`. -/
def potB (d : ℕ) : ℝ := (2 + 4 * Real.pi * constC2 d)⁻¹

variable {d : ℕ}

theorem constC1_nonneg (d : ℕ) : 0 ≤ constC1 d :=
  integral_nonneg fun z => mul_nonneg (norm_nonneg _) (polyT_pos _ z).le

theorem constC2_nonneg (d : ℕ) : 0 ≤ constC2 d := sq_nonneg _

theorem one_le_fermiLam (d : ℕ) : 1 ≤ fermiLam d := by
  have := mul_nonneg (mul_nonneg zero_le_four Real.pi_pos.le) (constC1_nonneg d)
  rw [fermiLam]
  linarith

theorem fermiLam_pos (d : ℕ) : 0 < fermiLam d := one_pos.trans_le (one_le_fermiLam d)

theorem potB_pos (d : ℕ) : 0 < potB d := by
  have := mul_nonneg (mul_nonneg zero_le_four Real.pi_pos.le) (constC2_nonneg d)
  rw [potB]
  positivity

theorem potB_le_half (d : ℕ) : potB d ≤ 1 / 2 := by
  have := mul_nonneg (mul_nonneg zero_le_four Real.pi_pos.le) (constC2_nonneg d)
  rw [potB, one_div]
  exact inv_anti₀ two_pos (by linarith)

/-- **(2.1)**: `2π (C₁/Λ + b C₂) ≤ 1`. -/
theorem two_pi_mul_le_one (d : ℕ) :
    2 * Real.pi * ((fermiLam d)⁻¹ * constC1 d + potB d * constC2 d) ≤ 1 := by
  have h1 := constC1_nonneg d
  have h2 := constC2_nonneg d
  have hp := Real.pi_pos
  have h3 : 2 * Real.pi * ((fermiLam d)⁻¹ * constC1 d) ≤ 1 / 2 := by
    rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (fermiLam_pos d), fermiLam]
    linarith
  have h4 : 2 * Real.pi * (potB d * constC2 d) ≤ 1 / 2 := by
    rw [mul_left_comm, potB, inv_mul_le_iff₀ (by positivity)]
    linarith
  linarith

/-- `|z|^j (1+|z|²)^k |m(z)|` is integrable for a Schwartz function `m`; here with `polyT`. -/
theorem integrable_norm_mul_polyT (k : ℕ) (m : 𝓢(Pos d, ℂ)) :
    Integrable fun z => ‖m z‖ * polyT k z := by
  have h1 := m.integrable_pow_mul (volume : Measure (Pos d)) 0
  have h2 := m.integrable_pow_mul (volume : Measure (Pos d)) (2 * k)
  refine ((h1.add h2).const_mul (2 ^ k * 2 ^ (k - 1))).mono'
    (m.continuous.norm.mul (continuous_polyT k)).aestronglyMeasurable (.of_forall fun z => ?_)
  have h3 : (1 + ‖z‖ ^ 2) ^ k ≤ 2 ^ (k - 1) * (1 ^ k + (‖z‖ ^ 2) ^ k) :=
    add_pow_le zero_le_one (sq_nonneg _) k
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (polyT_pos k z).le), polyT]
  simp only [Pi.add_apply, pow_zero, one_mul]
  calc ‖m z‖ * (2 ^ k * (1 + ‖z‖ ^ 2) ^ k)
      ≤ ‖m z‖ * (2 ^ k * (2 ^ (k - 1) * (1 ^ k + (‖z‖ ^ 2) ^ k))) := by gcongr
    _ = _ := by rw [one_pow, ← pow_mul]; ring

/-- `|m|² T` is integrable for a Schwartz function `m`. -/
theorem integrable_norm_sq_mul_polyT (k : ℕ) (m : 𝓢(Pos d, ℂ)) :
    Integrable fun z => polyT k z * ‖m z‖ ^ 2 := by
  refine ((integrable_norm_mul_polyT k m).mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 m)
    m.continuous.norm.aestronglyMeasurable (.of_forall fun z => ?_)).congr
      (.of_forall fun z => by simp only; ring)
  rw [norm_norm]
  exact m.norm_le_seminorm ℝ z

theorem integrable_vecW_of_lt {m : ℕ} (h : d < 2 * m) : Integrable (vecW m : Pos d → ℝ) := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := Pos d) (μ := volume) (r := 2 * m)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast h)
  refine h1.congr (.of_forall fun z => ?_)
  simp only
  rw [show (-(2 * (m : ℝ)) / 2) = -(m : ℝ) by ring, Real.rpow_neg (by positivity),
    Real.rpow_natCast, vecW]

/-- `W` is integrable, `W₀ < ∞`. -/
theorem integrable_vecW (d : ℕ) : Integrable (vecW (expM d) : Pos d → ℝ) := by
  refine (integrable_vecW_of_lt (d := d) (m := d + 1) (by omega)).mono'
    (continuous_vecW _).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (vecW_pos _ z).le]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖])
    (Nat.le_succ _))

/-- `|z|² W` is integrable, `W₂ < ∞`. -/
theorem integrable_norm_sq_mul_vecW (d : ℕ) :
    Integrable fun z : Pos d => ‖z‖ ^ 2 * vecW (expM d) z := by
  refine (integrable_vecW_of_lt (d := d) (m := d + 1) (by omega)).mono'
    ((continuous_norm.pow 2).mul (continuous_vecW _)).aestronglyMeasurable
      (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (vecW_pos _ z).le), vecW, vecW, expM,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ (1 + ‖z‖ ^ 2) (d + 1),
    inv_mul_cancel_left₀ (by positivity)]
  linarith

/-- `W₀ = ∫ W`. -/
def constW0 (d : ℕ) : ℝ := ∫ z : Pos d, vecW (expM d) z

/-- `W₂ = ∫ |z|² W`. -/
def constW2 (d : ℕ) : ℝ := ∫ z : Pos d, ‖z‖ ^ 2 * vecW (expM d) z

theorem constW0_nonneg (d : ℕ) : 0 ≤ constW0 d := integral_nonneg fun z => (vecW_pos _ z).le

theorem constW2_nonneg (d : ℕ) : 0 ≤ constW2 d :=
  integral_nonneg fun z => mul_nonneg (sq_nonneg _) (vecW_pos _ z).le

theorem lintegral_vecW (d : ℕ) :
    ∫⁻ z : Pos d, ENNReal.ofReal (vecW (expM d) z) = ENNReal.ofReal (constW0 d) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_vecW d)
    (.of_forall fun z => (vecW_pos _ z).le)).symm

theorem lintegral_enorm_sq_mul_vecW (d : ℕ) :
    ∫⁻ z : Pos d, ‖z‖ₑ ^ 2 * ENNReal.ofReal (vecW (expM d) z) = ENNReal.ofReal (constW2 d) := by
  rw [constW2, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_mul_vecW d)
    (.of_forall fun z => mul_nonneg (sq_nonneg _) (vecW_pos _ z).le)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_sq]

end Constants

/-! ## The weighted norm -/

section WeightedNorm

variable {d : ℕ}

/-- `Q(f)² = ∫ T |f|² ∈ [0,∞]`. -/
def wSq (f : Pos d → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (polyT (expK d) z) * ‖f z‖ₑ ^ 2

/-- `Q(f) = (∫ T |f|²)^{1/2}` as a real number.  The value is `0` if the integral diverges, so the
lemmas ask for `wSq f ≠ ⊤` where it matters. -/
def wNorm (f : Pos d → ℂ) : ℝ := √(wSq f).toReal

theorem wNorm_nonneg (f : Pos d → ℂ) : 0 ≤ wNorm f := Real.sqrt_nonneg _

/-- `Q(f)` depends on `|f|` only, almost everywhere. -/
theorem wSq_congr_norm {f g : Pos d → ℂ} (h : ∀ᵐ z, ‖f z‖ = ‖g z‖) : wSq f = wSq g :=
  lintegral_congr_ae (h.mono fun z hz => by
    simp only
    rw [← ofReal_norm_sq, ← ofReal_norm_sq, hz])

theorem wNorm_congr_norm {f g : Pos d → ℂ} (h : ∀ᵐ z, ‖f z‖ = ‖g z‖) : wNorm f = wNorm g := by
  rw [wNorm, wNorm, wSq_congr_norm h]

theorem ofReal_wNorm_sq {f : Pos d → ℂ} (h : wSq f ≠ ⊤) :
    ENNReal.ofReal (wNorm f ^ 2) = wSq f := by
  rw [wNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]

/-- (2.2): `‖f‖² ≤ Q(f)²`. -/
theorem lintegral_enorm_sq_le_wSq (f : Pos d → ℂ) : ∫⁻ z, ‖f z‖ₑ ^ 2 ≤ wSq f :=
  lintegral_mono fun z => le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.2 (one_le_polyT _ z))

/-- (2.2): `∫ |z|² |f(z)|² dz ≤ Q(f)²`. -/
theorem lintegral_enorm_sq_mul_le_wSq (f : Pos d → ℂ) :
    ∫⁻ z, ‖z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 ≤ wSq f :=
  lintegral_mono fun z => mul_le_mul_left (by
    rw [← ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal (norm_sq_le_polyT (one_le_expK d) z)) _

/-- (2.2): `‖f‖ ≤ Q(f)`. -/
theorem norm_le_wNorm {f : Lp ℂ 2 (volume : Measure (Pos d))} (h : wSq f ≠ ⊤) :
    ‖f‖ ≤ wNorm f := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal h, ofReal_norm_sq, lp_enorm_sq]
  exact lintegral_enorm_sq_le_wSq f

/-- `Q` is finite for Schwartz functions. -/
theorem wSq_schwartz_ne_top (m : 𝓢(Pos d, ℂ)) : wSq m ≠ ⊤ := by
  have h := integrable_norm_sq_mul_polyT (expK d) m
  have h1 : wSq m = ∫⁻ z, ENNReal.ofReal (polyT (expK d) z * ‖m z‖ ^ 2) :=
    lintegral_congr fun z => by rw [ENNReal.ofReal_mul (polyT_pos _ z).le, ofReal_norm_sq]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h
    (.of_forall fun z => mul_nonneg (polyT_pos _ z).le (sq_nonneg _))]
  exact ENNReal.ofReal_ne_top

/-- `Q(φ) < ∞` for the functions `φ = checkLp m`. -/
theorem wSq_checkLp_ne_top (m : 𝓢(Pos d, ℂ)) : wSq (checkLp m) ≠ ⊤ := by
  rw [wSq_congr_norm ((checkLp_ae m).mono fun z hz => by rw [hz])]
  exact wSq_schwartz_ne_top _

/-- `q₀ = Q(σ_n)`, which does not depend on `n`. -/
def constQ0 (d : ℕ) : ℝ :=
  wNorm fun z : Pos d => (𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) z

/-- `q₁ = Q(φ_c)`, which does not depend on `c`. -/
def constQ1 (d : ℕ) : ℝ := wNorm fun z : Pos d => (𝓕⁻ (patchR (0 : Pos d))) z

theorem constQ0_nonneg (d : ℕ) : 0 ≤ constQ0 d := wNorm_nonneg _

theorem constQ1_nonneg (d : ℕ) : 0 ≤ constQ1 d := wNorm_nonneg _

theorem wSq_patchSigma_ne_top (Λ : ℝ) (n : Pos d) : wSq (patchSigma Λ n) ≠ ⊤ :=
  wSq_checkLp_ne_top _

/-- `Q(σ_n) = q₀`. -/
theorem wNorm_patchSigma (Λ : ℝ) (n : Pos d) : wNorm (patchSigma Λ n) = constQ0 d :=
  wNorm_congr_norm ((checkLp_ae (patchSC Λ n)).mono fun z hz =>
    (congrArg norm hz).trans (norm_fourierInv_patchSC Λ n z))

/-- `Q(φ_c) = q₁`. -/
theorem wNorm_checkLp_patchR (c : Pos d) : wNorm (checkLp (patchR c)) = constQ1 d :=
  wNorm_congr_norm ((checkLp_ae (patchR c)).mono fun z hz =>
    (congrArg norm hz).trans (norm_fourierInv_patchR c z))

end WeightedNorm

end Kinetic

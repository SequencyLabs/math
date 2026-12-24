module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Op.Classes

/-!
# Interpolation between the size of a function and a high derivative (package B8)

`G` is a smooth function on `ℝ^d` that is close to `F` near `z`: `|G - F| ≤ ε`.  `F` is a function
with small differences, about the derivatives of `G` of high order only crude bounds are known.

* `gradient_le`: the symmetric difference quotient with the step `a`,
  `|∂_vG(z)| ≤ ε/a + D + M a²`, `M` a bound for the third derivative;
* `second_le`: the five-point formula
  `12a²f''(0) = -f(2a)+16f(a)-30f(0)+16f(-a)-f(-2a) + O(a⁶)`,
  `|∂_v²G(z)| ≤ 6ε/a² + 2D + 14 M a⁴`, `M` a bound for the sixth derivative.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff Nat

namespace NextOrder.OneTheorem.B8

variable {d : ℕ}

/-! ## Functions of one variable -/

/-- Taylor's formula at `0`, for both signs of `t`. -/
theorem taylor_line {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) {M t : ℝ}
    (hM : ∀ s, |s| ≤ |t| → |iteratedDeriv (n + 1) f s| ≤ M) :
    |f t - ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f 0 * t ^ j / j !| ≤ M * |t| ^ (n + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Finset.sum_range_succ']
    simp
  obtain ⟨s, hs, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) (x₀ := 0) (x := t)
    ht.symm ((contDiff_infty.1 hf (n + 1)).contDiffOn)
  have hu : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc ht.symm
  have e : taylorWithinEval f n (uIcc 0 t) 0 t =
      ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f 0 * t ^ j / j ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((contDiff_infty.1 hf j).contDiffAt) left_mem_uIcc,
      smul_eq_mul, sub_zero]
    ring
  rw [e] at h
  rw [h, sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have h1 : |s| ≤ |t| := by
    have := abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self hs)
    simpa using this
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have h2 : (1 : ℝ) ≤ ((n + 1)! : ℕ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  refine (mul_le_mul_of_nonneg_right (hM s h1) (by positivity)).trans ?_
  exact le_mul_of_one_le_right (by positivity) h2

/-- The symmetric difference quotient. -/
theorem deriv_line_le {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a ε D M : ℝ} (ha : 0 < a)
    (hM : ∀ s, |s| ≤ a → |iteratedDeriv 3 f s| ≤ M) (hF : ∀ s, |s| ≤ a → |f s - F s| ≤ ε)
    (hD : |F a - F (-a)| ≤ 2 * a * D) :
    |iteratedDeriv 1 f 0| ≤ ε / a + D + M * a ^ 2 := by
  have h1 := taylor_line hf 2 (t := a) (M := M) (by simpa [abs_of_pos ha] using hM)
  have h2 := taylor_line hf 2 (t := -a) (M := M) (by simpa [abs_of_pos ha] using hM)
  have h3 := hF a (abs_of_pos ha).le
  have h4 := hF (-a) (by rw [abs_neg, abs_of_pos ha])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_pos ha] at h1 h2
  norm_num at h1 h2
  have h5 : |2 * a * iteratedDeriv 1 f 0| ≤ 2 * a * (ε / a + D + M * a ^ 2) := by
    have e : 2 * a * (ε / a + D + M * a ^ 2) = 2 * ε + 2 * a * D + 2 * (M * a ^ 3) := by
      field_simp
    rw [e, iteratedDeriv_one]
    rw [abs_le] at h1 h2 h3 h4 hD ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hD.1, hD.2]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a)] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- The five-point formula for the second derivative. -/
theorem second_line_le {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a ε D M : ℝ} (ha : 0 < a)
    (hM : ∀ s, |s| ≤ 2 * a → |iteratedDeriv 6 f s| ≤ M) (hF : ∀ s, |s| ≤ 2 * a → |f s - F s| ≤ ε)
    (hD : ∀ s, |s| ≤ 2 * a → |F s + F (-s) - 2 * F 0| ≤ D * s ^ 2) :
    |iteratedDeriv 2 f 0| ≤ 6 * ε / a ^ 2 + 2 * D + 14 * M * a ^ 4 := by
  have a1 : |a| ≤ 2 * a := by rw [abs_of_pos ha]; linarith
  have a2 : |2 * a| ≤ 2 * a := (abs_of_pos (by positivity)).le
  have h1 := taylor_line hf 5 (t := a) (M := M) fun s hs => hM s (hs.trans a1)
  have h2 := taylor_line hf 5 (t := -a) (M := M) fun s hs => hM s (hs.trans (by rwa [abs_neg]))
  have h3 := taylor_line hf 5 (t := 2 * a) (M := M) fun s hs => hM s (hs.trans a2)
  have h4 := taylor_line hf 5 (t := -(2 * a)) (M := M) fun s hs =>
    hM s (hs.trans (by rwa [abs_neg]))
  have f0 := hF 0 (by simpa using ha.le)
  have f1 := hF a a1
  have f2 := hF (-a) (by rwa [abs_neg])
  have f3 := hF (2 * a) a2
  have f4 := hF (-(2 * a)) (by rwa [abs_neg])
  have d1 := hD a a1
  have d2 := hD (2 * a) a2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg, abs_of_pos ha,
    abs_of_pos (by positivity : 0 < 2 * a)] at h1 h2 h3 h4
  have e0 : iteratedDeriv 0 f 0 = f 0 := by simp
  rw [e0] at h1 h2 h3 h4
  generalize iteratedDeriv 1 f 0 = c1 at *
  generalize iteratedDeriv 2 f 0 = c2 at *
  generalize iteratedDeriv 3 f 0 = c3 at *
  generalize iteratedDeriv 4 f 0 = c4 at *
  generalize iteratedDeriv 5 f 0 = c5 at *
  norm_num at h1 h2 h3 h4
  have h5 : |12 * a ^ 2 * c2| ≤ 12 * a ^ 2 * (6 * ε / a ^ 2 + 2 * D + 14 * M * a ^ 4) := by
    have e : 12 * a ^ 2 * (6 * ε / a ^ 2 + 2 * D + 14 * M * a ^ 4) =
        72 * ε + 24 * (D * a ^ 2) + 168 * (M * a ^ 6) := by
      field_simp
      ring
    rw [e]
    have hD0 : 0 ≤ D * a ^ 2 := (abs_nonneg _).trans d1
    have e2 : D * (2 * a) ^ 2 = 4 * (D * a ^ 2) := by ring
    have e3 : M * (2 * a) ^ 6 = 64 * (M * a ^ 6) := by ring
    have hM0 : 0 ≤ M * a ^ 6 := (abs_nonneg _).trans h1
    have hε : 0 ≤ ε := (abs_nonneg _).trans f0
    rw [e2] at d2
    rw [e3] at h3 h4
    rw [abs_le] at h1 h2 h3 h4 f0 f1 f2 f3 f4 d1 d2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, d1.1, d1.2, d2.1,
      d2.2, f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 12 * a ^ 2)] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-! ## Functions on `ℝ^d` -/

section Line

variable {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (z v : Pos d)

include hG

theorem contDiff_line : ContDiff ℝ ∞ fun t : ℝ => G (z + t • v) :=
  hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem hasDerivAt_line (t : ℝ) :
    HasDerivAt (fun t : ℝ => G (z + t • v)) (fderiv ℝ G (z + t • v) v) t := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add z
  exact ((hG.differentiable (by simp)) (z + t • v)).hasFDerivAt.comp_hasDerivAt t h1

theorem iteratedDeriv_one_line :
    iteratedDeriv 1 (fun t : ℝ => G (z + t • v)) 0 = fderiv ℝ G z v := by
  rw [iteratedDeriv_one, (hasDerivAt_line hG z v 0).deriv, zero_smul, add_zero]

theorem iteratedDeriv_two_line :
    iteratedDeriv 2 (fun t : ℝ => G (z + t • v)) 0 = fderiv ℝ (fderiv ℝ G) z v v := by
  have e : deriv (fun t : ℝ => G (z + t • v)) = fun t => fderiv ℝ G (z + t • v) v :=
    funext fun t => (hasDerivAt_line hG z v t).deriv
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have h0 : ContDiff ℝ 1 (fderiv ℝ G) := (contDiff_infty.1 hG 2).fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((h0.differentiable (by norm_num)) z).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ G (z + t • v)) (fderiv ℝ (fderiv ℝ G) z v) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ G (z + t • v) v)
      (fderiv ℝ (fderiv ℝ G) z v v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h3
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, e]
  exact h4.deriv

theorem abs_iteratedDeriv_line (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun t : ℝ => G (z + t • v)) t| ≤
      ‖iteratedFDeriv ℝ n G (z + t • v)‖ * ‖v‖ ^ n := by
  let L : ℝ →L[ℝ] Pos d := ContinuousLinearMap.toSpanSingleton ℝ v
  have h0 : ContDiff ℝ n fun x => G (z + x) :=
    (contDiff_infty.1 hG n).comp (contDiff_const.add contDiff_id)
  have h1 : iteratedFDeriv ℝ n (fun t : ℝ => G (z + t • v)) t =
      (iteratedFDeriv ℝ n G (z + t • v)).compContinuousLinearMap fun _ => L := by
    have := L.iteratedFDeriv_comp_right h0 t (i := n) le_rfl
    rw [iteratedFDeriv_comp_add_left] at this
    exact this
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [L]

end Line

/-- **The symmetric difference quotient for the gradient.** -/
theorem gradient_le {G F : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) {z v : Pos d} (hv : ‖v‖ = 1)
    {a ε D M : ℝ} (ha : 0 < a)
    (hM : ∀ x, ‖x - z‖ ≤ a → ‖iteratedFDeriv ℝ 3 G x‖ ≤ M) (hF : ∀ x, ‖x - z‖ ≤ a → |G x - F x| ≤ ε)
    (hD : |F (z + a • v) - F (z + (-a) • v)| ≤ 2 * a * D) :
    |fderiv ℝ G z v| ≤ ε / a + D + M * a ^ 2 := by
  have hn : ∀ s : ℝ, ‖z + s • v - z‖ = |s| := fun s => by
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
  rw [← iteratedDeriv_one_line hG]
  refine deriv_line_le (F := fun s => F (z + s • v)) (contDiff_line hG z v) ha (fun s hs => ?_)
    (fun s hs => hF _ ((hn s).trans_le hs)) hD
  refine (abs_iteratedDeriv_line hG z v 3 s).trans ?_
  rw [hv, one_pow, mul_one]
  exact hM _ ((hn s).trans_le hs)

/-- **The five-point formula for the second derivatives.** -/
theorem second_le {G F : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) {z v : Pos d} (hv : ‖v‖ = 1)
    {a ε D M : ℝ} (ha : 0 < a) (hM : ∀ x, ‖x - z‖ ≤ 2 * a → ‖iteratedFDeriv ℝ 6 G x‖ ≤ M)
    (hF : ∀ x, ‖x - z‖ ≤ 2 * a → |G x - F x| ≤ ε)
    (hD : ∀ s : ℝ, |s| ≤ 2 * a → |F (z + s • v) + F (z + (-s) • v) - 2 * F z| ≤ D * s ^ 2) :
    |fderiv ℝ (fderiv ℝ G) z v v| ≤ 6 * ε / a ^ 2 + 2 * D + 14 * M * a ^ 4 := by
  have hn : ∀ s : ℝ, ‖z + s • v - z‖ = |s| := fun s => by
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
  rw [← iteratedDeriv_two_line hG]
  refine second_line_le (F := fun s => F (z + s • v)) (contDiff_line hG z v) ha (fun s hs => ?_)
    (fun s hs => hF _ ((hn s).trans_le hs)) fun s hs => by simpa using hD s hs
  refine (abs_iteratedDeriv_line hG z v 6 s).trans ?_
  rw [hv, one_pow, mul_one]
  exact hM _ ((hn s).trans_le hs)

end NextOrder.OneTheorem.B8

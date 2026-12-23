module

public import NextOrder.Class.Decay

/-!
# The benchmark class of the public problem (text after Theorem 1.2 of the paper)

The public problem asks for smooth, strictly positive densities with Gaussian decay.  Theorem 1.2
has the assumption `√ρ ∈ H¹(ℝ^d)`.  It is satisfied if `ρ` and its second derivatives have Gaussian
decay, because every smooth `ρ ≥ 0` satisfies

`|∇ρ(x)|² ≤ 4 ρ(x) (ρ(x) + sup_{|y-x| ≤ 1} |D²ρ(y)|)`.

* `norm_fderiv_sq_le_of_forall`: the inequality with any upper bound `M` of `|D²ρ|` on the ball, and
  with the better right side `4 ρ(x)² + 2 M ρ(x)`;
* `norm_fderiv_sq_le`: the inequality of the paper, with the supremum;
* `inClass_of_gaussian_bounds`: if `ρ` is smooth, `0 < ρ(x) ≤ c e^{-b|x|²}` and
  `|D²ρ(x)| ≤ C e^{-b|x|²}`, `b > 0`, then `ρ` belongs to the class of Theorem 1.2.

`|D²ρ(y)|` is the norm of the bilinear form `D²ρ(y)`, `‖iteratedFDeriv ℝ 2 ρ y‖`.  No bound from
below and no bound on the gradient is needed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Metric
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ}

/-- Taylor's formula for a `C²` function on a segment: if `|D²ρ| ≤ M` on the ball with centre `x`
and radius `1`, then `ρ(x + v) ≤ ρ(x) + Dρ(x) v + M |v|²/2` for `|v| ≤ 1`. -/
theorem le_taylor_two (hρ : ContDiff ℝ 2 ρ) {x : Pos d} {M : ℝ}
    (hM : ∀ y ∈ closedBall x 1, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ M) {v : Pos d} (hv : ‖v‖ ≤ 1) :
    ρ (x + v) ≤ ρ x + fderiv ℝ ρ x v + M * ‖v‖ ^ 2 / 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hD : ∀ y ∈ closedBall x 1, ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ M := fun y hy => by
    have := hM y hy
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  -- the gradient is Lipschitz continuous on the ball
  have hL : ∀ y ∈ closedBall x 1, ‖fderiv ℝ ρ y - fderiv ℝ ρ x‖ ≤ M * ‖y - x‖ := fun y hy =>
    (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => h1.differentiable one_ne_zero z) hD (mem_closedBall_self zero_le_one) hy
  -- the function `t ↦ M t²|v|²/2 + t Dρ(x)v - ρ(x + tv)` is increasing on `[0,1]`
  let f : ℝ → ℝ := fun t => M * ‖v‖ ^ 2 / 2 * t ^ 2 + t * fderiv ℝ ρ x v - ρ (x + t • v)
  have hf : ∀ t, HasDerivAt f (M * ‖v‖ ^ 2 * t + fderiv ℝ ρ x v - fderiv ℝ ρ (x + t • v) v) t :=
    fun t => by
      have e1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have e2 := (hρ.differentiable two_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t e1
      have e3 := (((hasDerivAt_pow 2 t).const_mul (M * ‖v‖ ^ 2 / 2)).add
        ((hasDerivAt_id t).mul_const (fderiv ℝ ρ x v))).sub e2
      refine e3.congr_deriv ?_
      norm_num; ring
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    have h2 : ‖x + t • v - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have h3 : x + t • v ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, h2]
      nlinarith [norm_nonneg v, ht.1, ht.2]
    have h4 := ((fderiv ℝ ρ (x + t • v) - fderiv ℝ ρ x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hL _ h3) (norm_nonneg v))
    rw [h2, Real.norm_eq_abs, sub_apply] at h4
    nlinarith [(abs_le.1 h4).2]
  have h5 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, zero_smul, add_zero, one_smul] at h5
  linarith

/-- If `ρ ≥ 0` is `C²` and `|D²ρ| ≤ M` on the ball with centre `x` and radius `1`, then
`|∇ρ(x)|² ≤ 4 ρ(x)² + 2 M ρ(x)`. -/
theorem norm_fderiv_sq_le_of_forall (hρ : ContDiff ℝ 2 ρ) (h0 : ∀ y, 0 ≤ ρ y) {x : Pos d} {M : ℝ}
    (hM : ∀ y ∈ closedBall x 1, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ M) :
    ‖fderiv ℝ ρ x‖ ^ 2 ≤ 4 * ρ x ^ 2 + 2 * M * ρ x := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self zero_le_one))
  set G := ‖fderiv ℝ ρ x‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  -- a step of length `t` against the gradient
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * G ≤ ρ x + M * t ^ 2 / 2 := fun t ht0 ht1 => by
    let w : Pos d := gradient ρ x
    have hw : ‖w‖ = G := by simp [w, gradient, hG]
    rcases hG0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      have : 0 ≤ M * t ^ 2 / 2 := by positivity
      linarith [h0 x]
    · have e1 : ‖-(t / G) • w‖ = t := by
        rw [norm_smul, hw, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        field_simp
      have e2 := le_taylor_two hρ hM (v := -(t / G) • w) (e1.trans_le ht1)
      have e3 : fderiv ℝ ρ x w = G ^ 2 := by
        rw [← hw, ← real_inner_self_eq_norm_sq]
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
      rw [map_smul, e3, e1, smul_eq_mul] at e2
      have e4 : -(t / G) * G ^ 2 = -(t * G) := by field_simp
      rw [e4] at e2
      linarith [h0 (x + -(t / G) • w)]
  have hx := h0 x
  rcases le_or_gt G M with h | h
  · rcases hM0.eq_or_lt with h1 | h1
    · have : G = 0 := le_antisymm (h.trans h1.ge) hG0
      rw [this, zero_pow two_ne_zero]; positivity
    · have e1 := key (G / M) (by positivity) (by rw [div_le_one h1]; exact h)
      have e2 : G / M * G = G ^ 2 / M := by ring
      have e3 : M * (G / M) ^ 2 / 2 = G ^ 2 / M / 2 := by field_simp
      rw [e2, e3] at e1
      have e4 : G ^ 2 / M ≤ 2 * ρ x := by linarith
      rw [div_le_iff₀ h1] at e4
      nlinarith [sq_nonneg (ρ x)]
  · have e1 := key 1 zero_le_one le_rfl
    have e2 : G ≤ 2 * ρ x := by linarith
    nlinarith [mul_nonneg hM0 hx]

/-- **The inequality after Theorem 1.2.**  Every smooth `ρ ≥ 0` on `ℝ^d` satisfies
`|∇ρ(x)|² ≤ 4 ρ(x) (ρ(x) + sup_{|y-x| ≤ 1} |D²ρ(y)|)`. -/
theorem norm_fderiv_sq_le (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ y, 0 ≤ ρ y) (x : Pos d) :
    ‖fderiv ℝ ρ x‖ ^ 2 ≤
      4 * ρ x * (ρ x + sSup ((fun y => ‖iteratedFDeriv ℝ 2 ρ y‖) '' closedBall x 1)) := by
  have h2 : ContDiff ℝ 2 ρ := contDiff_infty.1 hρ 2
  have hb : BddAbove ((fun y => ‖iteratedFDeriv ℝ 2 ρ y‖) '' closedBall x 1) :=
    (isCompact_closedBall x 1).bddAbove_image
      (h2.continuous_iteratedFDeriv (by norm_num)).norm.continuousOn
  have h3 := norm_fderiv_sq_le_of_forall h2 h0 (x := x) fun y hy => le_csSup hb ⟨y, hy, rfl⟩
  have h4 := (norm_nonneg _).trans (le_csSup hb ⟨x, mem_closedBall_self zero_le_one, rfl⟩)
  nlinarith [mul_nonneg h4 (h0 x)]

/-- **The benchmark class.**  Let `ρ` be a smooth, strictly positive function on `ℝ^d` such that `ρ`
and its second derivatives have Gaussian decay: `ρ(x) ≤ c e^{-b|x|²}` and `|D²ρ(x)| ≤ C e^{-b|x|²}`
with `b > 0`.  Then `ρ` is bounded and `√ρ ∈ H¹(ℝ^d)`; so `ρ` belongs to the class of
Theorem 1.2. -/
theorem inClass_of_gaussian_bounds (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) {b c C : ℝ}
    (hb : 0 < b) (h1 : ∀ x, ρ x ≤ c * Real.exp (-b * ‖x‖ ^ 2))
    (h2 : ∀ x, ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2)) : InClass .whole ρ := by
  have hc : 0 < c := by
    have := (h0 0).trans_le (h1 0)
    simpa using this
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h2 0)
    simpa using this
  have hi := Kinetic.Consequences.integrable_gaussian d hb
  have hi2 := Kinetic.Consequences.integrable_gaussian d (b := b / 2) (by positivity)
  refine inClass_whole_of_integrable hρ h0 (M := c) (fun x => ?_)
    ((hi.const_mul c).mono' hρ.continuous.aestronglyMeasurable (.of_forall fun x => ?_))
    ((hi.const_mul (4 * c)).add (hi2.const_mul (2 * (C * Real.exp b)))) fun x => ?_
  · refine (h1 x).trans (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ b * ‖x‖ ^ 2 := by positivity
    linarith
  · rw [Real.norm_of_nonneg (h0 x).le]; exact h1 x
  · have h3 : ∀ y ∈ closedBall x 1, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤
        C * Real.exp b * Real.exp (-(b / 2) * ‖x‖ ^ 2) := fun y hy => by
      refine (h2 y).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      -- `|x|² ≤ (|y| + 1)² ≤ 2|y|² + 2`
      have h4 : ‖x‖ ≤ ‖y‖ + 1 := by
        have h5 : ‖y - x‖ ≤ 1 := by rwa [mem_closedBall, dist_eq_norm] at hy
        linarith [norm_sub_norm_le x y, norm_sub_rev x y]
      have h6 : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg (‖y‖ - 1)]
      nlinarith
    have h4 := norm_fderiv_sq_le_of_forall (contDiff_infty.1 hρ 2)
      (fun y => (h0 y).le) h3
    refine h4.trans ?_
    have h5 := h0 x
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left (h1 x) h5.le]

/-- The conclusion in the words of the paper: `√ρ ∈ H¹(ℝ^d)`. -/
theorem memH1_sqrt_of_gaussian_bounds (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) {b c C : ℝ}
    (hb : 0 < b) (h1 : ∀ x, ρ x ≤ c * Real.exp (-b * ‖x‖ ^ 2))
    (h2 : ∀ x, ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2)) :
    Kinetic.MemH1 fun x => √(ρ x) :=
  (inClass_of_gaussian_bounds hρ h0 hb h1 h2).geom.2

end NextOrder

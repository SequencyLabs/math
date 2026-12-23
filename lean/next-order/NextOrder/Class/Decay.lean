module

public import NextOrder.Defs
public import NextOrder.Dynamics.GradientTerm
public import Kinetic.Consequences

/-!
# Densities with decay are in the class (node X35)

* `inClass_whole_of_integrable`: a smooth, positive, bounded and integrable `ρ` with
  `|∇ρ|² ≤ F ρ`, `F` integrable, is in the class on the whole space, because
  `|∇√ρ|² = |∇ρ|²/(4ρ) ≤ F/4`;
* `inClass_densityOf` (C8): `ρ = L₀ W^{d/2}` for a smooth `W > 0` with `W ≤ A (1+|x|)^{-3}` and
  `|∇W| ≤ A W`;
* `inClass_gauss` (C9): `e^{-a|x|²}`, `a > 0`;
* `inClass_power` (C10): `(1+|x|²)^{-s}`, `s > d/2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open Kinetic (Pos MemH1)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {W ρ : Pos d → ℝ}

/-- A criterion for the class on the whole space.  If `ρ > 0` is smooth, bounded and integrable, and
`|∇ρ|² ≤ F ρ` with an integrable `F`, then `√ρ ∈ H¹(ℝ^d)`, because `|∇√ρ|² = |∇ρ|²/(4ρ)`. -/
theorem inClass_whole_of_integrable (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x) {M : ℝ}
    (hM : ∀ x, ρ x ≤ M) (hi : Integrable ρ) {F : Pos d → ℝ} (hF : Integrable F)
    (h3 : ∀ x, ‖fderiv ℝ ρ x‖ ^ 2 ≤ F x * ρ x) : InClass .whole ρ := by
  have hs : ContDiff ℝ ∞ fun x => √(ρ x) := h1.sqrt fun x => (h2 x).ne'
  refine ⟨h1, h2, ⟨M, hM⟩, _, Kinetic.Consequences.isWeakGradient_of_memLp hs ?_ fun j => ?_⟩
  · rw [memLp_two_iff_integrable_sq hs.continuous.aestronglyMeasurable]
    exact hi.congr (.of_forall fun x => (Real.sq_sqrt (h2 x).le).symm)
  · have hc : Continuous fun x =>
        fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1) :=
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    refine (hF.div_const 4).mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have h0 := h2 x
    have hd : fderiv ℝ (fun y => √(ρ y)) x = (1 / (2 * √(ρ x))) • fderiv ℝ ρ x :=
      ((h1.differentiable (by simp) x).hasFDerivAt.sqrt h0.ne').fderiv
    have h4 : ‖fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1)‖ ≤
        1 / (2 * √(ρ x)) * ‖fderiv ℝ ρ x‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
      rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h0.le, one_pow, one_div_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [h3 x]

/-- C8.  From a potential to a density of the class on the whole space.  This covers the potentials
of Section 10. -/
theorem inClass_densityOf (hd : 2 ≤ d) (h1 : ContDiff ℝ ∞ W) (h2 : ∀ x, 0 < W x) {A : ℝ}
    (h3 : ∀ x, W x ≤ A * (1 + ‖x‖) ^ (-3 : ℝ) ∧ ‖gradient W x‖ ≤ A * W x) :
    InClass .whole (densityOf W) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hL := Dyn.L0_pos d
  have hA : 0 < A := by
    have := (h2 0).trans_le (h3 0).1
    simpa using this
  have hle : ∀ x, densityOf W x ≤ L0 d * (A ^ (d / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 * d / 2 : ℝ))) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    refine (Real.rpow_le_rpow (h2 x).le (h3 x).1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hsm : ContDiff ℝ ∞ (densityOf W) :=
    contDiff_const.mul (h1.rpow_const_of_ne fun x => (h2 x).ne')
  have hpos : ∀ x, 0 < densityOf W x := fun x => mul_pos hL (Real.rpow_pos_of_pos (h2 x) _)
  have hi : Integrable (densityOf W) := by
    have h := integrable_one_add_norm (E := Pos d) (μ := volume) (r := 3 * d / 2)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine ((h.const_mul (A ^ (d / 2 : ℝ))).const_mul (L0 d)).mono'
      hsm.continuous.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpos x).le]; exact hle x
  refine inClass_whole_of_integrable hsm hpos (M := L0 d * (A ^ (d / 2 : ℝ) * 1)) (fun x => ?_) hi
    (hi.const_mul ((d / 2 * A) ^ 2)) fun x => ?_
  · refine (hle x).trans ?_
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
      (by linarith)
  · have h4 : fderiv ℝ (densityOf W) x =
        L0 d • (((d / 2 : ℝ) * W x ^ ((d / 2 : ℝ) - 1)) • fderiv ℝ W x) :=
      (((h1.differentiable (by simp) x).hasFDerivAt.rpow_const
        (.inl (h2 x).ne')).const_mul (L0 d)).fderiv
    have hW := h2 x
    have h5 : ‖fderiv ℝ (densityOf W) x‖ ≤ d / 2 * A * densityOf W x := by
      rw [h4, norm_smul, norm_smul, Real.norm_of_nonneg hL.le,
        Real.norm_of_nonneg (by positivity), ← Dyn.norm_gradient]
      calc _ ≤ L0 d * (d / 2 * W x ^ ((d / 2 : ℝ) - 1) * (A * W x)) := by
            gcongr; exact (h3 x).2
        _ = d / 2 * A * (L0 d * (W x ^ ((d / 2 : ℝ) - 1) * W x)) := by ring
        _ = _ := by rw [← Real.rpow_add_one hW.ne', sub_add_cancel]; rfl
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq ?_
    ring

/-- C9.  The densities of Theorem 8.5 are in the class. -/
theorem inClass_gauss (_hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) : InClass .whole (gaussDensity d a) := by
  have hsm : ContDiff ℝ ∞ (gaussDensity d a) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have hpos : ∀ x, 0 < gaussDensity d a x := fun x => Real.exp_pos _
  refine inClass_whole_of_integrable hsm hpos (M := 1) (fun x => ?_)
    (Kinetic.Consequences.integrable_gaussian d ha)
    ((Kinetic.Consequences.integrable_gaussian d (b := a / 2) (by positivity)).const_mul (8 * a))
    fun x => ?_
  · refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ a * ‖x‖ ^ 2 := by positivity
    linarith
  · have h4 : fderiv ℝ (gaussDensity d a) x =
        gaussDensity d a x • ((-a) • ((2 : ℕ) • innerSL ℝ x)) :=
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-a)).exp).fderiv
    have h5 : ‖fderiv ℝ (gaussDensity d a) x‖ = 2 * a * ‖x‖ * gaussDensity d a x := by
      rw [h4, norm_smul, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm,
        Real.norm_of_nonneg (hpos x).le, norm_neg, Real.norm_of_nonneg ha.le]
      norm_num; ring
    have h6 : a / 2 * ‖x‖ ^ 2 ≤ Real.exp (a / 2 * ‖x‖ ^ 2) := by
      linarith [Real.add_one_le_exp (a / 2 * ‖x‖ ^ 2)]
    have h7 : Real.exp (-(a / 2) * ‖x‖ ^ 2) =
        Real.exp (a / 2 * ‖x‖ ^ 2) * gaussDensity d a x := by
      rw [gaussDensity, ← Real.exp_add]; congr 1; ring
    have h8 := hpos x
    rw [h5, h7]
    calc _ = 8 * a * (a / 2 * ‖x‖ ^ 2 * gaussDensity d a x) * gaussDensity d a x := by ring
      _ ≤ _ := by gcongr

/-- C10.  The powers `(1+|x|²)^{-s}`, `s > d/2`, are in the class. -/
theorem inClass_power (hd : 2 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    InClass .whole (powerDensity d s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hb : ∀ x : Pos d, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  have hsm : ContDiff ℝ ∞ (powerDensity d s) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x => (hb x).ne'
  have hpos : ∀ x, 0 < powerDensity d s x := fun x => Real.rpow_pos_of_pos (hb x) _
  have hi : Integrable (powerDensity d s) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := Pos d) (μ := volume) (r := 2 * s)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine this.congr (.of_forall fun x => ?_)
    change (1 + ‖x‖ ^ 2) ^ (-(2 * s) / 2) = (1 + ‖x‖ ^ 2) ^ (-s)
    congr 1; ring
  refine inClass_whole_of_integrable hsm hpos (M := 1) (fun x => ?_) hi
    (hi.const_mul (s ^ 2)) fun x => ?_
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
  · have h4 : fderiv ℝ (powerDensity d s) x =
        (-s * (1 + ‖x‖ ^ 2) ^ (-s - 1)) • ((2 : ℕ) • innerSL ℝ x) :=
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).rpow_const
        (.inl (hb x).ne')).fderiv
    have h5 : ‖fderiv ℝ (powerDensity d s) x‖ ≤ s * powerDensity d s x := by
      have h6 : 0 < (1 + ‖x‖ ^ 2) ^ (-s - 1) := Real.rpow_pos_of_pos (hb x) _
      rw [h4, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm, norm_mul,
        norm_neg, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg h6.le, Nat.cast_ofNat,
        Real.norm_of_nonneg zero_le_two]
      have h7 : powerDensity d s x = (1 + ‖x‖ ^ 2) ^ (-s - 1) * (1 + ‖x‖ ^ 2) := by
        rw [← Real.rpow_add_one (hb x).ne', sub_add_cancel]; rfl
      rw [h7, mul_assoc]
      gcongr
      nlinarith [sq_nonneg (‖x‖ - 1)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq ?_
    ring

end NextOrder

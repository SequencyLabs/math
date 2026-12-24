/-
Exponential moments of Lipschitz functions of a standard Gaussian vector (Maurey, Pisier).
-/
module

public import Determinant.Defs
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Determinant

/-! ### Absolute continuity -/

/-- The law of `n` independent standard Gaussian numbers has a density. -/
theorem pi_gaussianReal_absolutelyContinuous (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) ≪ (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty _ 0, Measure.pi_of_empty _ 0]
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map
      (MeasurableEquiv.measurable _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian measure is absolutely continuous. -/
theorem stdGaussian_absolutelyContinuous : stdGaussian E ≪ (volume : Measure E) := by
  have h := (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm.comp
    (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E)))
  have e : ((stdOrthonormalBasis ℝ E).repr.symm ∘ WithLp.toLp 2) =
      fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ E i := by
    ext x
    exact ((stdOrthonormalBasis ℝ E).sum_repr_symm (WithLp.toLp 2 x)).symm
  rw [stdGaussian, ← h.map_eq, ← e]
  exact (pi_gaussianReal_absolutelyContinuous _).map h.measurable

/-- A Lipschitz function is differentiable at almost every point for the Gaussian measure. -/
theorem ae_differentiableAt_stdGaussian {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) :
    ∀ᵐ x ∂stdGaussian E, DifferentiableAt ℝ f x :=
  stdGaussian_absolutelyContinuous.ae_le hf.ae_differentiableAt

/-! ### Linear functions -/

/-- `E exp(L g) = exp(|L|²/2)`. -/
theorem lintegral_exp_strongDual (L : StrongDual ℝ E) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (L g)) ∂stdGaussian E =
      ENNReal.ofReal (Real.exp (‖L‖ ^ 2 / 2)) := by
  have h : ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(stdGaussian E).map L =
      ∫⁻ g, ENNReal.ofReal (Real.exp (L g)) ∂stdGaussian E :=
    lintegral_map (by fun_prop) (by fun_prop)
  rw [← h, IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian]
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) 1
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) 1
  simp only [one_mul] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos x).le)]
  simp only [mgf, one_mul, id, zero_add, one_pow, mul_one] at hm
  rw [hm, Real.coe_toNNReal _ (by positivity)]

/-! ### The interpolation -/

/-- The rotation `(x, y) ↦ (x cos a + y sin a, - x sin a + y cos a)`. -/
def rot (a : ℝ) (p : E × E) : E × E :=
  (Real.cos a • p.1 + Real.sin a • p.2, -Real.sin a • p.1 + Real.cos a • p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `rot` is continuous in the angle and the vector. -/
theorem continuous_rot : Continuous fun q : ℝ × (E × E) => rot q.1 q.2 := by
  unfold rot
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second component is bounded uniformly in the angle. -/
theorem norm_rot_snd_le (a : ℝ) (p : E × E) : ‖(rot a p).2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) (norm_nonneg p.1)
  have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (norm_nonneg p.2)
  linarith

/-- Two independent standard Gaussian vectors are invariant under rotations. -/
theorem map_rot_stdGaussian (a : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (rot a) = (stdGaussian E).prod (stdGaussian E) :=
  IsGaussian.map_rotation_eq_self (by simp) a

/-- The derivative of `f` at the first component of `rot a p` applied to the second component. -/
def slopeRot (f : E → ℝ) (q : E × E) : ℝ := fderiv ℝ f q.1 q.2

/-- `slopeRot f` is measurable. -/
theorem measurable_slopeRot (f : E → ℝ) : Measurable (slopeRot f) :=
  ContinuousLinearMap.measurable_apply₂.comp
    (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The chain rule along the rotation. -/
theorem hasDerivAt_rot {f : E → ℝ} {a : ℝ} {p : E × E} (h : DifferentiableAt ℝ f (rot a p).1) :
    HasDerivAt (fun a => f (rot a p).1) (slopeRot f (rot a p)) a := by
  have h1 : HasDerivAt (fun a => (rot a p).1) (rot a p).2 a :=
    ((Real.hasDerivAt_cos a).smul_const p.1).add ((Real.hasDerivAt_sin a).smul_const p.2)
  exact h.hasFDerivAt.comp_hasDerivAt a h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|∇f(x_a) · y_a| ≤ l (|x| + |y|)`. -/
theorem abs_slopeRot_le {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (a : ℝ) (p : E × E) :
    ‖slopeRot f (rot a p)‖ ≤ l * (‖p.1‖ + ‖p.2‖) := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  · exact norm_fderiv_le_of_lipschitz ℝ hf
  · exact norm_rot_snd_le a p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `f(y) - f(x)` is the integral of the slope over a quarter turn. -/
theorem integral_slopeRot {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (p : E × E)
    (hp : ∀ᵐ a : ℝ, DifferentiableAt ℝ f (rot a p).1) :
    ∫ a in Set.Ioc 0 (Real.pi / 2), slopeRot f (rot a p) = f p.2 - f p.1 := by
  have hc : ContDiffOn ℝ 1 (fun a => (rot a p).1) (Set.uIcc 0 (Real.pi / 2)) := by
    unfold rot
    fun_prop
  have h1 := (hf.comp_absolutelyContinuousOnInterval
    hc.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le (by positivity)] at h1
  have e0 : (rot 0 p).1 = p.1 := by simp [rot]
  have e1 : (rot (Real.pi / 2) p).1 = p.2 := by simp [rot]
  simp only [Function.comp_apply, e0, e1] at h1
  rw [← h1]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hp] with a ha
  exact (hasDerivAt_rot ha).deriv.symm

/-- Jensen's inequality over the quarter turn. -/
theorem ofReal_exp_sub_le {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (s : ℝ) (p : E × E)
    (hp : ∀ᵐ a : ℝ, DifferentiableAt ℝ f (rot a p).1) :
    ENNReal.ofReal (Real.exp (s * (f p.2 - f p.1))) ≤
      ENNReal.ofReal (Real.pi / 2)⁻¹ * ∫⁻ a in Set.Ioc 0 (Real.pi / 2),
        ENNReal.ofReal (Real.exp (Real.pi / 2 * s * slopeRot f (rot a p))) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 (Real.pi / 2)) with hν
  have hνu : ν.real Set.univ = Real.pi / 2 := by simp [hν, hpi.le]
  have hν0 : NeZero ν := ⟨fun h => by simp [h] at hνu; linarith⟩
  have hm : Measurable fun a : ℝ => slopeRot f (rot a p) :=
    (measurable_slopeRot f).comp (continuous_rot.comp (Continuous.prodMk_left p)).measurable
  set B : ℝ := l * (‖p.1‖ + ‖p.2‖)
  have hb : ∀ a, ‖slopeRot f (rot a p)‖ ≤ B := fun a => abs_slopeRot_le hf a p
  have hi : Integrable (fun a => slopeRot f (rot a p)) ν :=
    Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
  have hi2 : Integrable (fun a => Real.exp (Real.pi / 2 * s * slopeRot f (rot a p))) ν := by
    refine Integrable.of_bound (Real.measurable_exp.comp
      (hm.const_mul (Real.pi / 2 * s))).aestronglyMeasurable (Real.exp (|Real.pi / 2 * s| * B))
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)
  have hJ := convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hi.const_mul (Real.pi / 2 * s)) hi2
  rw [average_eq, average_eq, hνu, integral_const_mul, integral_slopeRot hf p hp, smul_eq_mul,
    smul_eq_mul] at hJ
  have e : (Real.pi / 2)⁻¹ * (Real.pi / 2 * s * (f p.2 - f p.1)) = s * (f p.2 - f p.1) := by
    field_simp
  rw [e] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hi2
    (Filter.Eventually.of_forall fun a => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- For almost every pair, `f` is differentiable at almost every point of the quarter turn. -/
theorem ae_ae_differentiableAt_rot {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) :
    ∀ᵐ p ∂(stdGaussian E).prod (stdGaussian E), ∀ᵐ a : ℝ, DifferentiableAt ℝ f (rot a p).1 := by
  have hD : MeasurableSet {x : E | DifferentiableAt ℝ f x} := measurableSet_of_differentiableAt ℝ f
  refine (Measure.ae_ae_comm ?_).1 (Filter.Eventually.of_forall fun a => ?_)
  · exact hD.preimage (measurable_fst.comp continuous_rot.measurable)
  · have h1 : ∀ᵐ q ∂(stdGaussian E).prod (stdGaussian E), DifferentiableAt ℝ f q.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_differentiableAt_stdGaussian hf)
    rw [← map_rot_stdGaussian a] at h1
    exact ae_of_ae_map (continuous_rot.comp (Continuous.prodMk_right a)).aemeasurable h1

/-- **Maurey, Pisier**: `E exp(s (f(Y) - f(X))) ≤ exp(π² l² s² / 8)`. -/
theorem lintegral_exp_sub_le {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (s : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (s * (f p.2 - f p.1))) ∂(stdGaussian E).prod (stdGaussian E) ≤
      ENNReal.ofReal (Real.exp ((Real.pi / 2 * l) ^ 2 * s ^ 2 / 2)) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  set μ := (stdGaussian E).prod (stdGaussian E)
  set h : E × E → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (Real.pi / 2 * s * slopeRot f q))
  have hm : Measurable h := by
    have := measurable_slopeRot f
    fun_prop
  have hr : ∀ a : ℝ, Measurable (rot a : E × E → E × E) := fun a =>
    (continuous_rot.comp (Continuous.prodMk_right a)).measurable
  have h1 : ∫⁻ q, h q ∂μ ≤ ENNReal.ofReal (Real.exp ((Real.pi / 2 * l) ^ 2 * s ^ 2 / 2)) := by
    rw [lintegral_prod _ hm.aemeasurable]
    have h2 : ∀ x : E, ∫⁻ y, h (x, y) ∂stdGaussian E ≤
        ENNReal.ofReal (Real.exp ((Real.pi / 2 * l) ^ 2 * s ^ 2 / 2)) := fun x => by
      have := lintegral_exp_strongDual ((Real.pi / 2 * s) • fderiv ℝ f x)
      simp only [smul_apply, smul_eq_mul] at this
      refine this.le.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have hl : ‖fderiv ℝ f x‖ ≤ l := norm_fderiv_le_of_lipschitz ℝ hf
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc (Real.pi / 2 * s) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 / 2
          ≤ (Real.pi / 2 * s) ^ 2 * (l : ℝ) ^ 2 / 2 := by gcongr
        _ = _ := by ring
    calc ∫⁻ x, ∫⁻ y, h (x, y) ∂stdGaussian E ∂stdGaussian E
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp ((Real.pi / 2 * l) ^ 2 * s ^ 2 / 2)) ∂stdGaussian E :=
          lintegral_mono h2
      _ = _ := by simp
  calc ∫⁻ p, ENNReal.ofReal (Real.exp (s * (f p.2 - f p.1))) ∂μ
      ≤ ∫⁻ p, ENNReal.ofReal (Real.pi / 2)⁻¹ *
          (∫⁻ a in Set.Ioc 0 (Real.pi / 2), h (rot a p)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ae_differentiableAt_rot hf] with p hp
        exact ofReal_exp_sub_le hf s p hp
    _ = ENNReal.ofReal (Real.pi / 2)⁻¹ *
          ∫⁻ a in Set.Ioc 0 (Real.pi / 2), ∫⁻ p, h (rot a p) ∂μ := by
        have hj : Measurable fun q : (E × E) × ℝ => h (rot q.2 q.1) :=
          hm.comp (continuous_rot.measurable.comp measurable_swap)
        rw [lintegral_const_mul _ hj.lintegral_prod_right',
          lintegral_lintegral_swap hj.aemeasurable]
    _ = ENNReal.ofReal (Real.pi / 2)⁻¹ * ((∫⁻ q, h q ∂μ) * ENNReal.ofReal (Real.pi / 2)) := by
        have h3 : ∀ a : ℝ, ∫⁻ p, h (rot a p) ∂μ = ∫⁻ q, h q ∂μ := fun a => by
          rw [← lintegral_map hm (hr a), map_rot_stdGaussian]
        simp_rw [h3]
        simp
    _ = ∫⁻ q, h q ∂μ := by
        rw [mul_comm (∫⁻ q, h q ∂μ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := h1

/-! ### Centering -/

/-- Lipschitz functions have finite moments of all orders for the Gaussian measure. -/
theorem memLp_of_lipschitz {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (q : ℝ≥0∞)
    (hq : q ≠ ∞) : MemLp f q (stdGaussian E) := by
  have h1 : MemLp (fun x : E => |f 0| + l * ‖x‖) q (stdGaussian E) :=
    (memLp_const _).add ((IsGaussian.memLp_id (stdGaussian E) q hq).norm.const_mul _)
  refine h1.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h2 := hf.dist_le_mul x 0
  rw [dist_zero_right, Real.dist_eq] at h2
  have h3 := abs_sub_abs_le_abs_sub (f x) (f 0)
  rw [Real.norm_eq_abs]
  linarith

/-- `exp(s f)` is integrable for a Lipschitz function `f`. -/
theorem integrable_exp_mul_lipschitz {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) (s : ℝ) :
    Integrable (fun x => Real.exp (s * f x)) (stdGaussian E) := by
  have hc := hf.continuous
  have h := (lintegral_exp_sub_le hf s).trans_lt ENNReal.ofReal_lt_top
  rw [lintegral_prod _ (by fun_prop)] at h
  obtain ⟨x, hx⟩ := (ae_lt_top (by fun_prop) h.ne).exists
  have h1 : Integrable (fun y => Real.exp (s * (f y - f x))) (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)]
    exact hx
  refine (h1.const_mul (Real.exp (s * f x))).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Maurey, Pisier**: a Lipschitz function of a standard Gaussian vector is sub-Gaussian with
parameter `(π l / 2)²`. -/
theorem hasSubgaussianMGF_lipschitz {f : E → ℝ} {l : ℝ≥0} (hf : LipschitzWith l f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E)
      ⟨(Real.pi / 2 * l) ^ 2, sq_nonneg _⟩ (stdGaussian E) := by
  have hc := hf.continuous
  set m := ∫ y, f y ∂stdGaussian E with hmdef
  have hfi : Integrable f (stdGaussian E) :=
    memLp_one_iff_integrable.1 (memLp_of_lipschitz hf 1 (by simp))
  have hint : ∀ s : ℝ, Integrable (fun x => Real.exp (s * (f x - m))) (stdGaussian E) := fun s => by
    refine ((integrable_exp_mul_lipschitz hf s).const_mul (Real.exp (-(s * m)))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hint, fun s => ?_⟩
  have hJ : ∀ y, ENNReal.ofReal (Real.exp (s * (f y - m))) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (f x - f y))) ∂stdGaussian E := fun y => by
    have hi1 : Integrable (fun x => -s * (f x - f y)) (stdGaussian E) :=
      (hfi.sub (integrable_const _)).const_mul _
    have hi2 : Integrable (fun x => Real.exp (-s * (f x - f y))) (stdGaussian E) := by
      refine ((integrable_exp_mul_lipschitz hf (-s)).const_mul (Real.exp (s * f y))).congr
        (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi1 hi2
    rw [integral_const_mul, integral_sub hfi (integrable_const _), ← hmdef] at h1
    have e : -s * (m - ∫ _, f y ∂stdGaussian E) = s * (f y - m) := by
      simp
      ring
    rw [e] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h1
  have h2 : ENNReal.ofReal (mgf (fun x => f x - m) (stdGaussian E) s) ≤
      ENNReal.ofReal (Real.exp ((Real.pi / 2 * l) ^ 2 * s ^ 2 / 2)) := by
    rw [mgf, ofReal_integral_eq_lintegral_ofReal (hint s)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    refine (lintegral_mono hJ).trans ?_
    have h3 := lintegral_exp_sub_le hf (-s)
    rw [lintegral_prod _ (by fun_prop), neg_sq] at h3
    exact h3
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h2

/-- The second moment of a sub-Gaussian variable: `E X² ≤ 2 (e - 1) c`. -/
theorem integral_sq_le_of_hasSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    ∫ x, X x ^ 2 ∂μ ≤ 2 * (Real.exp 1 - 1) * c := by
  have hc' : (0 : ℝ) < c := hc
  set s : ℝ := √(2 / c) with hs
  have hs2 : s ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
  have key : ∀ u : ℝ, u ^ 2 / 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
    have h0 : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 ≤ Real.exp u + Real.exp (-u) - 2 := fun u hu => by
      have h1 := Real.quadratic_le_exp_of_nonneg hu
      have h2 := Real.add_one_le_exp (-u)
      linarith
    intro u
    rcases le_total 0 u with hu | hu
    · exact h0 u hu
    · have := h0 (-u) (by linarith)
      rw [neg_neg, neg_sq] at this
      linarith
  have hp : ∀ x, X x ^ 2 ≤ c * (Real.exp (s * X x) + Real.exp (-s * X x) - 2) := fun x => by
    have h1 := key (s * X x)
    rw [mul_pow, hs2, ← neg_mul] at h1
    have h2 : X x ^ 2 = c * (2 / c * X x ^ 2 / 2) := by field_simp
    rw [h2]
    gcongr
  have hi1 := h.integrable_exp_mul s
  have hi2 := h.integrable_exp_mul (-s)
  have hm1 := h.mgf_le s
  have hm2 := h.mgf_le (-s)
  have e : (c : ℝ) * s ^ 2 / 2 = 1 := by rw [hs2]; field_simp
  rw [neg_sq, e] at hm2
  rw [e] at hm1
  have h3 : ∫ x, X x ^ 2 ∂μ ≤ ∫ x, c * (Real.exp (s * X x) + Real.exp (-s * X x) - 2) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (((hi1.add hi2).sub (integrable_const _)).const_mul _) (Filter.Eventually.of_forall hp)
  refine h3.trans ?_
  have h4 : ∫ x, (Real.exp (s * X x) + Real.exp (-s * X x) - 2) ∂μ =
      ∫ x, Real.exp (s * X x) ∂μ + ∫ x, Real.exp (-s * X x) ∂μ - ∫ _, (2 : ℝ) ∂μ := by
    rw [← integral_add hi1 hi2]
    exact integral_sub (hi1.add hi2) (integrable_const _)
  rw [integral_const_mul, h4]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [mgf] at hm1 hm2
  nlinarith

end Determinant

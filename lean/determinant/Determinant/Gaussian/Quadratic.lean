/-
Images of standard Gaussian vectors, exponential moments of quadratic forms, inverse moments.
-/
module

public import Determinant.Defs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Determinant

/-! ### Images -/

/-- The image of a standard Gaussian vector under `T` with `T T* = 1` is standard Gaussian. -/
theorem stdGaussian_map_coisometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (T : E →L[ℝ] F) (hT : ∀ b : F, ‖ContinuousLinearMap.adjoint T b‖ = ‖b‖) :
    (stdGaussian E).map T = stdGaussian F := by
  have : IsProbabilityMeasure ((stdGaussian E).map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, ← hT t, ← charFun_stdGaussian (E := E), charFun_apply, charFun_apply,
    integral_map T.continuous.aemeasurable (by fun_prop)]
  simp_rw [ContinuousLinearMap.adjoint_inner_right]

/-- A linear form of a standard Gaussian vector is `‖v‖` times a standard Gaussian number. -/
theorem stdGaussian_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    (stdGaussian E).map (fun g => inner ℝ v g) = (gaussianReal 0 1).map (‖v‖ * ·) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  rw [variance_dual_stdGaussian, integral_strongDual_stdGaussian, innerSL_apply_norm] at h
  rw [gaussianReal_map_const_mul]
  change (stdGaussian E).map (innerSL ℝ v) = _
  rw [h]
  congr 1
  · simp
  · ext
    simp

/-! ### Exponential moments of quadratic forms -/

/-- `E exp(-b g²) = (1 + 2 b)^(-1/2)` for a standard Gaussian number `g`. -/
theorem lintegral_exp_neg_mul_sq_gaussianReal {b : ℝ} (hb : -(1 / 2) < b) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(b * x ^ 2))) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 + 2 * b) ^ (-(1 / 2) : ℝ)) := by
  have hb' : 0 < b + 1 / 2 := by linarith
  have h1 : 0 < 1 + 2 * b := by linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (-(b * x ^ 2)))) x =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(b + 1 / 2) * x ^ 2)) := fun x => by
    rw [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (by simp [gaussianPDFReal_nonneg]),
      gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 3
    · simp
    · simp only [sub_zero, NNReal.coe_one, mul_one]
      ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb').const_mul _)
    (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian,
    Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 2
  have := Real.pi_pos
  rw [show b + 1 / 2 = (1 + 2 * b) / 2 by ring]
  field_simp

/-- Expectations of products of functions of the coordinates. -/
theorem lintegral_prod_stdGaussian {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ g : Vec n, ∏ i, f i (g i) ∂stdGaussian (Vec n) = ∏ i, ∫⁻ x, f i x ∂gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin n → ℝ) => f i (x i))
    (iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := f) fun i => (hf i).aemeasurable)
    (fun i => by fun_prop)
  refine h.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).lintegral_comp (hf i)

/-- `E exp(-∑ b_i g_i²) = ∏ (1 + 2 b_i)^(-1/2)`. -/
theorem lintegral_exp_neg_quadratic {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, -(1 / 2) < b i) :
    ∫⁻ g : Vec n, ENNReal.ofReal (Real.exp (-∑ i, b i * g i ^ 2)) ∂stdGaussian (Vec n) =
      ENNReal.ofReal (∏ i, (1 + 2 * b i) ^ (-(1 / 2) : ℝ)) := by
  have h : ∀ i, 0 ≤ (1 + 2 * b i) ^ (-(1 / 2) : ℝ) := fun i =>
    Real.rpow_nonneg (by linarith [hb i]) _
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => h i]
  simp_rw [← lintegral_exp_neg_mul_sq_gaussianReal (hb _)]
  rw [← lintegral_prod_stdGaussian _ fun i => by fun_prop]
  refine lintegral_congr fun g => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-! ### Inverse moments -/

/-- `t^(-k) ≤ (1/(k-1)!) ∫_0^∞ s^(k-1) e^(-s t) ds`, with equality for `t > 0`. -/
theorem ofReal_inv_pow_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal ((t ^ (k + 1))⁻¹) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ k * Real.exp (-(s * t))) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := t) (by positivity) ht
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have e : (1 / t) ^ ((k : ℝ) + 1) = (t ^ (k + 1))⁻¹ := by
    rw [← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow]
  rw [e] at h
  have h2 : (t ^ (k + 1))⁻¹ ≤ ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-(s * t)) := by
    simp_rw [mul_comm _ t]
    rw [h]
    exact le_mul_of_one_le_right (by positivity) (mod_cast Nat.one_le_iff_ne_zero.2
      (Nat.factorial_ne_zero k))
  have hi : Integrable (fun s : ℝ => s ^ k * Real.exp (-(s * t)))
      (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.of_integral_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ h2))
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_le_ofReal h2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have : 0 < s := hs
    simp only [Pi.zero_apply]
    positivity

/-- `∫_0^∞ (1 + c s)^(-2) ds = 1/c`. -/
theorem lintegral_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (((1 + c * s) ^ 2)⁻¹) = ENNReal.ofReal c⁻¹ := by
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < 1 + c * s := fun s hs => by positivity
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s => -(c⁻¹ * (1 + c * s)⁻¹)) (((1 + c * s) ^ 2)⁻¹) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + c * s) c s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_add 1
    have h2 := ((h1.inv (hpos s hs).ne').const_mul c⁻¹).neg
    convert h2 using 1
    have := (hpos s hs).ne'
    field_simp
  have hl : Filter.Tendsto (fun s : ℝ => -(c⁻¹ * (1 + c * s)⁻¹)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => 1 + c * s) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.const_mul_atTop hc)
    simpa using (h1.inv_tendsto_atTop.const_mul c⁻¹).neg
  have hn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ ((1 + c * s) ^ 2)⁻¹ := fun s _ => by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hn hl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hn)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp

/-- The elementary bound behind the inverse moments. -/
theorem pow_mul_rpow_le (k : ℕ) {n : ℕ} (hn : 2 * (k + 2) ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    s ^ k * (1 + 2 * s) ^ (-(n / 2) : ℝ) ≤
      (((k + 2 : ℝ) / n) ^ k) * ((1 + n / (k + 2) * s) ^ 2)⁻¹ := by
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hn' : (2 * (k + 2) : ℝ) ≤ n := mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set c : ℝ := n / (k + 2) with hc
  have hc0 : 0 < c := by positivity
  have hp : 1 ≤ c / 2 := by rw [hc, le_div_iff₀ two_pos, le_div_iff₀ hk]; linarith
  have h1 : 1 + c * s ≤ (1 + 2 * s) ^ (c / 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := 2 * s) (by linarith) hp
    calc 1 + c * s = 1 + c / 2 * (2 * s) := by ring
      _ ≤ _ := this
  have h2 : (1 + c * s) ^ (k + 2) ≤ (1 + 2 * s) ^ (n / 2 : ℝ) := by
    calc (1 + c * s) ^ (k + 2) ≤ ((1 + 2 * s) ^ (c / 2)) ^ (k + 2) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        rw [hc]
        field_simp
  have h3 : (c * s) ^ k ≤ (1 + c * s) ^ k := by gcongr; linarith
  have e : ((k + 2 : ℝ) / n) ^ k = (c ^ k)⁻¹ := by rw [hc, ← inv_pow, inv_div]
  rw [e, Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc s ^ k * (c ^ k * (1 + c * s) ^ 2) = (c * s) ^ k * (1 + c * s) ^ 2 := by ring
    _ ≤ (1 + c * s) ^ k * (1 + c * s) ^ 2 := by gcongr
    _ = (1 + c * s) ^ (k + 2) := by ring
    _ ≤ _ := h2

/-- `E exp(-s |g|²) = (1 + 2 s)^(-n/2)`. -/
theorem lintegral_exp_neg_norm_sq {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ g : Vec n, ENNReal.ofReal (Real.exp (-(s * ‖g‖ ^ 2))) ∂stdGaussian (Vec n) =
      ENNReal.ofReal ((1 + 2 * s) ^ (-(n / 2) : ℝ)) := by
  have h := lintegral_exp_neg_quadratic (n := n) (fun _ => s) fun _ => by linarith
  simp_rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at h
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- `E |g|^(-2k)` is of order `n^(-k)`. -/
theorem lintegral_inv_norm_pow (k : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 4 * k + 4 ≤ n →
    ∫⁻ g : Vec n, ENNReal.ofReal ((‖g‖ ^ (2 * k))⁻¹) ∂stdGaussian (Vec n) ≤
      ENNReal.ofReal (C / (n : ℝ) ^ k) := by
  rcases k with _ | k
  · exact ⟨1, fun n _ => by simp⟩
  refine ⟨(k + 2) ^ (k + 1), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hc : (0 : ℝ) < n / (k + 2) := by positivity
  calc ∫⁻ g : Vec n, ENNReal.ofReal ((‖g‖ ^ (2 * (k + 1)))⁻¹) ∂stdGaussian (Vec n)
      ≤ ∫⁻ g : Vec n, (∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ k * Real.exp (-(s * ‖g‖ ^ 2)))) ∂stdGaussian (Vec n) := by
        refine lintegral_mono fun g => ?_
        rw [pow_mul]
        exact ofReal_inv_pow_le k (by positivity)
    _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ g : Vec n,
          ENNReal.ofReal (s ^ k * Real.exp (-(s * ‖g‖ ^ 2))) ∂stdGaussian (Vec n) :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (((k + 2 : ℝ) / n) ^ k) *
          ENNReal.ofReal (((1 + n / (k + 2) * s) ^ 2)⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        have hs : 0 < s := hs
        simp_rw [ENNReal.ofReal_mul (pow_nonneg hs.le k)]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_norm_sq hs.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (pow_mul_rpow_le k (by omega) hs.le)
    _ = ENNReal.ofReal ((k + 2) ^ (k + 1) / (n : ℝ) ^ (k + 1)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_inv_sq hc,
          ← ENNReal.ofReal_mul (by positivity), inv_div, ← pow_succ, div_pow]

/-! ### Moments of `|T g|` -/

/-- The moment `E x^(2k)` of a standard Gaussian number. -/
def gaussianMoment (k : ℕ) : ℝ := ∫ x, x ^ (2 * k) ∂gaussianReal 0 1

/-- `E x^(2k) ≥ 0`. -/
theorem gaussianMoment_nonneg (k : ℕ) : 0 ≤ gaussianMoment k :=
  integral_nonneg fun x => by simp only [Pi.zero_apply, pow_mul]; positivity

/-- `E x^(2k)` as an integral in `[0, ∞]`. -/
theorem lintegral_pow_gaussianReal (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂gaussianReal 0 1 = ENNReal.ofReal (gaussianMoment k) := by
  rw [gaussianMoment, ofReal_integral_eq_lintegral_ofReal]
  · have h := (IsGaussian.memLp_id (gaussianReal 0 1) ((2 * k : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id, Real.norm_eq_abs, pow_mul, sq_abs]
  · exact Filter.Eventually.of_forall fun x => by simp only [Pi.zero_apply, pow_mul]; positivity

/-- `E x² = 1`. -/
theorem gaussianMoment_one : gaussianMoment 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa [gaussianMoment] using h

section Moments

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `E ⟨v, g⟩^(2k) = |v|^(2k) E x^(2k)`. -/
theorem lintegral_inner_pow (v : E) (k : ℕ) :
    ∫⁻ g, ENNReal.ofReal ((inner ℝ v g) ^ (2 * k)) ∂stdGaussian E =
      ENNReal.ofReal (‖v‖ ^ (2 * k) * gaussianMoment k) := by
  have h : ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂(stdGaussian E).map (fun g => inner ℝ v g) =
      ∫⁻ g, ENNReal.ofReal ((inner ℝ v g) ^ (2 * k)) ∂stdGaussian E :=
    lintegral_map (by fun_prop) (by fun_prop)
  rw [← h, stdGaussian_map_inner, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg v) _)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_pow_gaussianReal]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Hilbert-Schmidt norms of `T` and of its adjoint agree. -/
theorem sum_norm_adjoint_sq (T : E →L[ℝ] F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) :
    ∑ j, ‖ContinuousLinearMap.adjoint T (f j)‖ ^ 2 = ∑ i, ‖T (e i)‖ ^ 2 := by
  simp_rw [← e.sum_sq_inner_left, ← f.sum_sq_inner_right, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

omit [MeasurableSpace E] [BorelSpace E] in
/-- `|T g|² = ∑_j ⟨T* f_j, g⟩²`. -/
theorem norm_sq_eq_sum_inner_adjoint (T : E →L[ℝ] F) {κ : Type*} [Fintype κ]
    (f : OrthonormalBasis κ ℝ F) (g : E) :
    ‖T g‖ ^ 2 = ∑ j, (inner ℝ (ContinuousLinearMap.adjoint T (f j)) g) ^ 2 := by
  simp_rw [← f.sum_sq_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Convexity: `(∑ a_j²)^k ≤ S^(k-1) ∑ σ_j² (a_j/σ_j)^(2k)`, `S = ∑ σ_j²`, if `a_j` vanishes with
`σ_j`. -/
theorem sum_sq_pow_le {κ : Type*} [Fintype κ] (a σ : κ → ℝ) (h : ∀ j, σ j = 0 → a j = 0)
    (hS : 0 < ∑ j, σ j ^ 2) (k : ℕ) :
    (∑ j, a j ^ 2) ^ k ≤
      ∑ j, (∑ j, σ j ^ 2) ^ k * (σ j ^ 2 / ∑ j, σ j ^ 2) * ((σ j ^ (2 * k))⁻¹ * a j ^ (2 * k)) := by
  set S := ∑ j, σ j ^ 2 with hSdef
  have h1 := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun j => σ j ^ 2 / S)
    (fun j => a j ^ 2 / σ j ^ 2) (fun j _ => by positivity)
    (by rw [← Finset.sum_div, ← hSdef, div_self hS.ne']) (fun j _ => by positivity) k
  have e : ∑ j, σ j ^ 2 / S * (a j ^ 2 / σ j ^ 2) = (∑ j, a j ^ 2) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : σ j = 0
    · simp [hj, h j hj]
    · field_simp
  rw [e, div_pow, div_le_iff₀ (by positivity), Finset.sum_mul] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [div_pow, ← pow_mul, ← pow_mul]
  ring

/-- `E |T g|^(2k) ≤ m_k (∑ |T e_i|²)^k` with the Gaussian moment `m_k = E x^(2k)`. -/
theorem lintegral_norm_pow_le_gaussianMoment (k : ℕ) (T : E →L[ℝ] F) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) :
    ∫⁻ g, ENNReal.ofReal (‖T g‖ ^ (2 * k)) ∂stdGaussian E ≤
      ENNReal.ofReal (gaussianMoment k * (∑ i, ‖T (e i)‖ ^ 2) ^ k) := by
  let f := stdOrthonormalBasis ℝ F
  let v := fun j => ContinuousLinearMap.adjoint T (f j)
  have hS := sum_norm_adjoint_sq T e f
  rw [← hS]
  rcases (Finset.sum_nonneg fun j _ => sq_nonneg ‖v j‖ : 0 ≤ ∑ j, ‖v j‖ ^ 2).eq_or_lt with h0 | h0
  · have hT : ∀ g, ‖T g‖ ^ 2 = 0 := fun g => by
      have hv : ∀ j, v j = 0 := fun j => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).1 h0.symm j
          (Finset.mem_univ j)
        simpa using this
      rw [norm_sq_eq_sum_inner_adjoint T f]
      exact Finset.sum_eq_zero fun j _ => by
        change (inner ℝ (v j) g) ^ 2 = 0
        simp [hv j]
    change _ ≤ ENNReal.ofReal (gaussianMoment k * (∑ j, ‖v j‖ ^ 2) ^ k)
    rw [← h0]
    simp_rw [pow_mul, hT]
    rcases k with _ | k
    · simp [gaussianMoment]
    · simp
  · set S := ∑ j, ‖v j‖ ^ 2 with hSdef
    calc ∫⁻ g, ENNReal.ofReal (‖T g‖ ^ (2 * k)) ∂stdGaussian E
        ≤ ∫⁻ g, ∑ j, ENNReal.ofReal (S ^ k * (‖v j‖ ^ 2 / S) * (‖v j‖ ^ (2 * k))⁻¹) *
            ENNReal.ofReal ((inner ℝ (v j) g) ^ (2 * k)) ∂stdGaussian E := by
          refine lintegral_mono fun g => ?_
          have h2 : ∀ j, 0 ≤ (inner ℝ (v j) g) ^ (2 * k) := fun j => by rw [pow_mul]; positivity
          simp_rw [← ENNReal.ofReal_mul' (h2 _)]
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (h2 j), pow_mul,
            norm_sq_eq_sum_inner_adjoint T f]
          refine ENNReal.ofReal_le_ofReal ?_
          have := sum_sq_pow_le (fun j => inner ℝ (v j) g) (fun j => ‖v j‖)
            (fun j hj => by simp [norm_eq_zero.1 hj]) h0 k
          simpa only [mul_assoc] using this
      _ = ∑ j, ENNReal.ofReal (S ^ k * (‖v j‖ ^ 2 / S) * (‖v j‖ ^ (2 * k))⁻¹) *
            ENNReal.ofReal (‖v j‖ ^ (2 * k) * gaussianMoment k) := by
          rw [lintegral_finsetSum _ fun j _ => by fun_prop]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_const_mul _ (by fun_prop), lintegral_inner_pow]
      _ ≤ ∑ j, ENNReal.ofReal (gaussianMoment k * S ^ k * (‖v j‖ ^ 2 / S)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hm := gaussianMoment_nonneg k
          calc _ = gaussianMoment k * S ^ k * (‖v j‖ ^ 2 / S) *
                ((‖v j‖ ^ (2 * k))⁻¹ * ‖v j‖ ^ (2 * k)) := by ring
            _ ≤ gaussianMoment k * S ^ k * (‖v j‖ ^ 2 / S) * 1 := by
                gcongr
                exact inv_mul_le_one
            _ = _ := mul_one _
      _ = ENNReal.ofReal (gaussianMoment k * S ^ k) := by
          have hm := gaussianMoment_nonneg k
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum,
            ← Finset.sum_div, ← hSdef, div_self h0.ne', mul_one]

end Moments

/-- `E |T g|^(2k) ≤ C_k (∑ |T e_i|²)^k` for linear `T` on a standard Gaussian vector. -/
theorem lintegral_norm_pow_le (k : ℕ) : ∃ C : ℝ, ∀ (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →L[ℝ] F)
    (ι : Type) [Fintype ι] (e : OrthonormalBasis ι ℝ E),
    ∫⁻ g, ENNReal.ofReal (‖T g‖ ^ (2 * k)) ∂stdGaussian E ≤
      ENNReal.ofReal (C * (∑ i, ‖T (e i)‖ ^ 2) ^ k) :=
  ⟨gaussianMoment k, fun _ _ _ _ _ _ _ _ _ _ T _ _ e =>
    lintegral_norm_pow_le_gaussianMoment k T e⟩

/-- `E |T g|² = ∑ |T e_i|²`. -/
theorem integral_norm_sq_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →L[ℝ] F) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) :
    ∫⁻ g, ENNReal.ofReal (‖T g‖ ^ 2) ∂stdGaussian E = ENNReal.ofReal (∑ i, ‖T (e i)‖ ^ 2) := by
  let f := stdOrthonormalBasis ℝ F
  rw [← sum_norm_adjoint_sq T e f]
  simp_rw [norm_sq_eq_sum_inner_adjoint T f, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := lintegral_inner_pow (ContinuousLinearMap.adjoint T (f j)) 1
  simpa [gaussianMoment_one] using this

end Determinant

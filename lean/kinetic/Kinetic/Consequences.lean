/-
Kinetic energy at prescribed density: consequences of the three headlines.
-/
module

public import Kinetic.Sanity.Frank
public import Kinetic.Sanity.Scaling
public import Kinetic.TwoSided
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Consequences of the kinetic energy theorem

What follows from `Kinetic.lowerHeadline`, `Kinetic.upperHeadline` and `Kinetic.twoSidedHeadline`.
The results show that the headlines are neither empty nor trivially true.  Nothing here is used in
their proofs.  `T = kineticInf q ρ`, `B = bulk q ρ`, `P = gradCost ρ`, and `ρ_L(x) = ρ(x/L)` is
`spread L ρ`.

1. The Gaussian `ρ(x) = exp(-|x|²)`: it satisfies the hypotheses, with exact values of both terms
   (`gauss_nondegenerate`, `gradCost_gauss`, `bulk_gauss`).  No headline is used.
2. `P/B → 0` and `T/B → 1` along `ρ_L`, `L → ∞`, for `d ≥ 2`, `q ≥ 1` and every density of the
   theorem that is not zero almost everywhere (`tendsto_gradCost_div_bulk`,
   `tendsto_kineticInf_div_bulk`).
3. `T`, `B` and `P` are finite (`all_finite`, `exists_finite_energy`).
4. The constant is forced: the two-sided bound holds with a number `K` in place of the
   Thomas-Fermi constant if and only if `K` is that constant (`twoSidedBoundWith_iff`).  Each half
   is sharp by itself (`lower_sharp`, `upper_sharp`).
5. The spin factor `(q'/q)^{-2/d}` (`bulk_spin`, `tendsto_spin_ratio`), which is forced as well
   (`weight_eq`).
6. The constant `C` of the two-sided bound is at least `1`, so the gradient term cannot be dropped
   (`one_le_constant`).
7. A number: the Gaussian for `d = 3`, `q = 2` (`gauss_three`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic.Consequences

/-! ## An explicit density: the Gaussian -/

/-- The Gaussian density `ρ(x) = exp(-|x|²)`. -/
noncomputable def gauss (d : ℕ) (x : Pos d) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- Its square root `exp(-|x|²/2)`. -/
noncomputable def root (d : ℕ) (x : Pos d) : ℝ := Real.exp (-(1 / 2) * ‖x‖ ^ 2)

/-- `(exp(-|x|²/2))² = exp(-|x|²)`. -/
theorem root_sq (d : ℕ) (x : Pos d) : root d x ^ 2 = gauss d x := by
  rw [root, gauss, ← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- The square root of the Gaussian density is `root`. -/
theorem sqrt_gauss (d : ℕ) : (fun x => √(gauss d x)) = root d := by
  funext x
  rw [← root_sq]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- `exp(-|x|²/2)` is smooth. -/
theorem contDiff_root (d : ℕ) : ContDiff ℝ ∞ (root d) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `∂_j exp(-|x|²/2) = -x_j exp(-|x|²/2)`. -/
theorem fderiv_root (d : ℕ) (x : Pos d) (j : Fin d) :
    fderiv ℝ (root d) x (EuclideanSpace.single j 1) = -(x j) * root d x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(1 / 2) : ℝ)).exp
  have h' : fderiv ℝ (root d) x = _ := h.fderiv
  rw [h']
  simp [root, EuclideanSpace.inner_single_right]
  ring

/-- `exp(-b |x|²)` is integrable for `b > 0`. -/
theorem integrable_gaussian (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : Pos d => Real.exp (-b * ‖x‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos d) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (.of_forall fun x => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- The classical gradient of a smooth `H¹` function is its weak gradient, also without compact
support. -/
theorem isWeakGradient_of_memLp {d : ℕ} {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (h2 : MemLp f 2 volume)
    (h3 : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    IsWeakGradient f fun j x => fderiv ℝ f x (EuclideanSpace.single j 1) where
  memLp := h2
  memLp_grad := h3
  integral_eq j φ hφ hφc := by
    have h1 := (hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := (EuclideanSpace.single j 1 : Pos d)))
    have h2 := (hf.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := (EuclideanSpace.single j 1 : Pos d)))
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((h1.smul hf.continuous).integrable_of_hasCompactSupport ((hφc.fderiv_apply ℝ _).smul_right))
      ((hφ.continuous.smul h2).integrable_of_hasCompactSupport hφc.smul_right)
      ((hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hφc.smul_right)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)

/-- `|x|² exp(-|x|²)` is integrable. -/
theorem integrable_normSq_gauss (d : ℕ) :
    Integrable fun x : Pos d => ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  refine ((integrable_gaussian d (b := 1 / 2) (by norm_num)).const_mul 2).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ 2 / 2 ≤ Real.exp (‖x‖ ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (‖x‖ ^ 2 / 2)]
  have h2 : Real.exp (-(1 / 2) * ‖x‖ ^ 2) = Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  gcongr
  linarith

/-- `root ∈ H¹`, with weak gradient `-x exp(-|x|²/2)`. -/
theorem isWeakGradient_root (d : ℕ) : IsWeakGradient (root d) fun j x => -(x j) * root d x := by
  have h := isWeakGradient_of_memLp (contDiff_root d) ?_ ?_
  · simpa only [fderiv_root] using h
  · rw [memLp_two_iff_integrable_sq (contDiff_root d).continuous.aestronglyMeasurable]
    simp_rw [root_sq]
    simpa [gauss] using integrable_gaussian d one_pos
  · intro j
    simp_rw [fderiv_root]
    have hc : Continuous fun x : Pos d => -(x j) * root d x :=
      (by fun_prop : Continuous fun x : Pos d => -(x j)).mul (contDiff_root d).continuous
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    refine (integrable_normSq_gauss d).mono' (hc.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, root_sq, neg_sq, gauss]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← sq_abs (x j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x j) 2

/-- The Gaussian is a density of the headlines. -/
theorem isH1Density_gauss (d : ℕ) : IsH1Density (gauss d) :=
  ⟨.of_forall fun _ => (Real.exp_pos _).le, ⟨_, by rw [sqrt_gauss]; exact isWeakGradient_root d⟩⟩

/-- `∫ |x|² exp(-|x|²) = (d/2) π^{d/2}`. -/
theorem integral_normSq_gauss {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : Pos d, ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) = d / 2 * Real.pi ^ (d / 2 : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Pos d) := inferInstance
  have hv : volume.real (Metric.ball (0 : Pos d) 1) = √Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    exact ENNReal.toReal_ofReal (by have := Real.Gamma_pos_of_pos (s := d / 2 + 1) (by positivity)
                                    positivity)
  have h := integral_fun_norm_addHaar (volume : Measure (Pos d))
    (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2))
  rw [h, hv, finrank_euclideanSpace_fin]
  have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • (y ^ 2 * Real.exp (-y ^ 2)) =
      1 / 2 * Real.Gamma (d / 2 + 1) := by
    have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := d + 1) (by norm_num)
      (by have : (0 : ℝ) ≤ d := by positivity
          linarith)
    have h3 : ((d : ℝ) + 1 + 1) / 2 = d / 2 + 1 := by ring
    rw [h3] at h2
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    have : y ^ ((d : ℝ) + 1) = y ^ (d - 1) * y ^ 2 := by
      rw [← pow_add, ← Real.rpow_natCast]
      congr 1
      have : d - 1 + 2 = d + 1 := by omega
      rw [this]; push_cast; ring
    simp only [smul_eq_mul, this]
    rw [mul_assoc]
    norm_num [Real.rpow_two]
  rw [h1]
  have hG := (Real.Gamma_pos_of_pos (s := d / 2 + 1) (by positivity)).ne'
  have hp : √Real.pi ^ d = Real.pi ^ (d / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hp]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp

/-- **Exact gradient term of the Gaussian:** `P = (d/2) π^{d/2}`. -/
theorem gradCost_gauss {d : ℕ} (hd : 1 ≤ d) :
    gradCost (gauss d) = ENNReal.ofReal (d / 2 * Real.pi ^ (d / 2 : ℝ)) := by
  rw [gradCost, sqrt_gauss, dirichlet_eq (isWeakGradient_root d), ← integral_normSq_gauss hd,
    ofReal_integral_eq_lintegral_ofReal (integrable_normSq_gauss d)
      (.of_forall fun x => by positivity),
    ← lintegral_finsetSum' _ fun j _ => by
      have : Continuous fun x : Pos d => -(x j) * root d x :=
        (by fun_prop : Continuous fun x : Pos d => -(x j)).mul (contDiff_root d).continuous
      exact this.aestronglyMeasurable.eNorm.pow_const 2]
  refine lintegral_congr fun x => ?_
  have h (j : Fin d) : ‖-(x j) * root d x‖ₑ ^ 2 = ENNReal.ofReal (x j ^ 2 * gauss d x) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, mul_pow,
      root_sq, neg_sq]
  simp_rw [h]
  have h2 : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have h3 : 0 ≤ gauss d x := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (sq_nonneg (x j)) h3,
    ← Finset.sum_mul, h2, gauss]

/-- **Exact Thomas-Fermi term of the Gaussian:** `B = c_TF q^{-2/d} (π / (1+2/d))^{d/2}`. -/
theorem bulk_gauss (d q : ℕ) : bulk q (gauss d) =
    ENNReal.ofReal (tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ)) *
      ENNReal.ofReal ((Real.pi / (1 + 2 / d)) ^ (d / 2 : ℝ)) := by
  have hb : (0 : ℝ) < 1 + 2 / d := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos d) hb
  rw [finrank_euclideanSpace_fin] at h
  rw [bulk, ← h, ofReal_integral_eq_lintegral_ofReal (integrable_gaussian d hb)
    (.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [gauss, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

/-- For the Gaussian all hypotheses hold and both terms are positive and finite. -/
theorem gauss_nondegenerate {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    IsH1Density (gauss d) ∧ 0 < gradCost (gauss d) ∧ gradCost (gauss d) < ⊤ ∧
      0 < bulk q (gauss d) ∧ bulk q (gauss d) < ⊤ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht := tfConst_pos hd
  refine ⟨isH1Density_gauss d, ?_, ?_, ?_, ?_⟩
  · rw [gradCost_gauss hd, ENNReal.ofReal_pos]; positivity
  · rw [gradCost_gauss hd]; exact ENNReal.ofReal_lt_top
  · rw [bulk_gauss]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [bulk_gauss]; finiteness

/-! ## Dilations `ρ_L(x) = ρ(x/L)` -/

variable {d q : ℕ} {ρ : Pos d → ℝ}

/-- The density spread out by the factor `L`: `ρ_L(x) = ρ(x/L)`. -/
noncomputable def spread (L : ℝ) (ρ : Pos d → ℝ) (x : Pos d) : ℝ := ρ (L⁻¹ • x)

/-- With `ρ`, every `ρ_L`, `L > 0`, is a density of the headlines. -/
theorem isH1Density_spread (h : IsH1Density ρ) {L : ℝ} (hL : 0 < L) :
    IsH1Density (spread L ρ) := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  exact ⟨ae_comp_dilation h.nonneg (inv_pos.2 hL), ⟨_, hG.comp_dilation (inv_pos.2 hL)⟩⟩

/-- `B(ρ_L) = L^d B(ρ)`. -/
theorem bulk_spread (q : ℕ) (ρ : Pos d → ℝ) {L : ℝ} (hL : 0 < L) :
    bulk q (spread L ρ) = ENNReal.ofReal (L ^ d) * bulk q ρ := by
  have h := lintegral_comp_dilation (fun x => ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ))
    (inv_pos.2 hL)
  rw [inv_pow, inv_inv] at h
  simp only [bulk, spread]
  rw [h, mul_left_comm]

/-- `P(ρ_L) = L^{d-2} P(ρ)`. -/
theorem gradCost_spread (ρ : Pos d → ℝ) {L : ℝ} (hL : 0 < L) :
    gradCost (spread L ρ) = ENNReal.ofReal (L ^ d * (L⁻¹) ^ 2) * gradCost ρ := by
  have h := dirichlet_dilation (fun x => √(ρ x)) (inv_pos.2 hL)
  have h1 : ENNReal.ofReal (L ^ d) * ENNReal.ofReal (L⁻¹ ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hL.ne', one_pow,
      ENNReal.ofReal_one]
  calc gradCost (spread L ρ)
      = ENNReal.ofReal (L ^ d) * (ENNReal.ofReal (L⁻¹ ^ d) * gradCost (spread L ρ)) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact congrArg _ h

/-- The Thomas-Fermi term of a density that is not zero almost everywhere is positive. -/
theorem bulk_ne_zero (hd : 1 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) (h0 : ¬ ρ =ᵐ[volume] 0) :
    bulk q ρ ≠ 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht := tfConst_pos hd
  have hp : (0 : ℝ) < 1 + 2 / d := by positivity
  refine mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' fun hz => h0 ?_
  rw [lintegral_eq_zero_iff' (h.aemeasurable.ennreal_ofReal.pow_const _)] at hz
  filter_upwards [hz, h.nonneg] with x hx hn
  have : ENNReal.ofReal (ρ x) = 0 := by
    simpa [ENNReal.rpow_eq_zero_iff, hp, hp.not_gt] using hx
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 this) hn

/-- **Finiteness.** `T`, `B` and `P` are finite for every density of the headlines. Here this is
read off from the two-sided theorem. -/
theorem all_finite (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) :
    kineticInf q ρ < ⊤ ∧ bulk q ρ < ⊤ ∧ gradCost ρ < ⊤ := by
  obtain ⟨C, hC⟩ := twoSidedHeadline d hd
  obtain ⟨h1, h2, h3, -⟩ := hC q hq ρ h
  exact ⟨h1.lt_top, h2.lt_top, h3.lt_top⟩

/-- Some admissible operator has finite energy; the infimum is therefore not taken over the empty
set.  Read off from the upper bound alone. -/
theorem exists_finite_energy (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) :
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧ kinetic γ < ⊤ := by
  obtain ⟨C, hC⟩ := upperHeadline d hd
  obtain ⟨γ, hγ, hk⟩ := hC q hq ρ h
  obtain ⟨-, h2, h3⟩ := all_finite hd hq h
  exact ⟨γ, hγ, hk.trans_lt (ENNReal.add_lt_top.2 ⟨h2, ENNReal.mul_lt_top (by simp) h3⟩)⟩

/-- `B(ρ) > 0` as a real number, if `ρ` is not zero almost everywhere. -/
theorem bulk_toReal_pos (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) (h0 : ¬ ρ =ᵐ[volume] 0) :
    0 < (bulk q ρ).toReal :=
  ENNReal.toReal_pos (bulk_ne_zero (by omega) hq h h0) (all_finite hd hq h).2.1.ne

/-- `P(ρ_L)/B(ρ_L) = L^{-2} P(ρ)/B(ρ)`. -/
theorem ratio_spread (q : ℕ) (ρ : Pos d → ℝ) {L : ℝ} (hL : 0 < L) :
    (gradCost (spread L ρ)).toReal / (bulk q (spread L ρ)).toReal =
      (L⁻¹) ^ 2 * ((gradCost ρ).toReal / (bulk q ρ).toReal) := by
  rw [gradCost_spread ρ hL, bulk_spread q ρ hL, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_assoc,
    mul_div_mul_left _ _ (by positivity), mul_div_assoc]

/-- **The gradient term is of lower order:** `P(ρ_L)/B(ρ_L) → 0`. -/
theorem tendsto_gradCost_div_bulk (q : ℕ) (ρ : Pos d → ℝ) :
    Tendsto (fun L => (gradCost (spread L ρ)).toReal / (bulk q (spread L ρ)).toReal) atTop
      (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => (L⁻¹) ^ 2 * ((gradCost ρ).toReal / (bulk q ρ).toReal)) atTop
      (𝓝 (0 ^ 2 * ((gradCost ρ).toReal / (bulk q ρ).toReal))) :=
    (tendsto_inv_atTop_zero.pow 2).mul_const _
  rw [zero_pow two_ne_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL using (ratio_spread q ρ hL).symm

/-- If `|T - c B| ≤ C P` on the spread-out copies of one density, then `T/B → c` along them. -/
theorem tendsto_of_bound (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) (h0 : ¬ ρ =ᵐ[volume] 0)
    {c C : ℝ} (H : ∀ L : ℝ, 0 < L →
      |(kineticInf q (spread L ρ)).toReal - c * (bulk q (spread L ρ)).toReal| ≤
        C * (gradCost (spread L ρ)).toReal) :
    Tendsto (fun L => (kineticInf q (spread L ρ)).toReal / (bulk q (spread L ρ)).toReal) atTop
      (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_gradCost_div_bulk q ρ).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB : 0 < (bulk q (spread L ρ)).toReal := by
    rw [bulk_spread q ρ hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (by positivity) (bulk_toReal_pos hd hq h h0)
  rw [Real.norm_eq_abs, div_sub' hB.ne', abs_div, abs_of_pos hB, ← mul_div_assoc]
  gcongr
  rw [mul_comm _ c]
  exact H L hL

/-- **The Thomas-Fermi limit:** `T(ρ_L)/B(ρ_L) → 1` as `L → ∞`, for every density of the headlines
that is not zero almost everywhere and every number of spin states. -/
theorem tendsto_kineticInf_div_bulk (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ)
    (h0 : ¬ ρ =ᵐ[volume] 0) :
    Tendsto (fun L => (kineticInf q (spread L ρ)).toReal / (bulk q (spread L ρ)).toReal) atTop
      (𝓝 1) := by
  obtain ⟨C, hC⟩ := twoSidedHeadline d hd
  refine tendsto_of_bound hd hq h h0 (C := C) fun L hL => ?_
  rw [one_mul]
  exact (hC q hq _ (isH1Density_spread h hL)).2.2.2

/-- Equivalently, `L^{-d} T(ρ_L) → B(ρ)`: the Thomas-Fermi energy is the limit of the quantum
problem. -/
theorem tendsto_kineticInf_scaled (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ)
    (h0 : ¬ ρ =ᵐ[volume] 0) :
    Tendsto (fun L => (kineticInf q (spread L ρ)).toReal / L ^ d) atTop
      (𝓝 (bulk q ρ).toReal) := by
  have h1 := (tendsto_kineticInf_div_bulk hd hq h h0).mul_const (bulk q ρ).toReal
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB := bulk_toReal_pos hd hq h h0
  rw [bulk_spread q ρ hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-! ## No other constant -/

/-- The semiclassical term with an arbitrary number `K` in place of the Thomas-Fermi constant. -/
noncomputable def bulkWith (K : ℝ) (q : ℕ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (K * (q : ℝ) ^ (-(2 / d) : ℝ)) *
    ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)

/-- With the Thomas-Fermi constant, `bulkWith` is the semiclassical term `B` of the headlines. -/
theorem bulkWith_tfConst (q : ℕ) (ρ : Pos d → ℝ) : bulkWith (tfConst d) q ρ = bulk q ρ := rfl

/-- With `c` times the Thomas-Fermi constant, `bulkWith` is `max c 0` times `B`. -/
theorem bulkWith_eq (hd : 1 ≤ d) (c : ℝ) (q : ℕ) (ρ : Pos d → ℝ) :
    (bulkWith (c * tfConst d) q ρ).toReal = max c 0 * (bulk q ρ).toReal := by
  have ht := tfConst_pos hd
  have hw : 0 ≤ tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ) := by positivity
  rw [bulkWith, bulk, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal', mul_assoc c,
    ENNReal.toReal_ofReal hw, ← mul_assoc (max c 0), max_mul_of_nonneg _ _ hw, zero_mul]

/-- **No other factor.** Fix `d ≥ 2`, a number `q ≥ 1` of spin states and a density `ρ` that is not
zero almost everywhere. If the two-sided bound holds with `c B` in place of `B`, with any constant
`C`, on the spread-out copies of `ρ` only, then `c = 1`. -/
theorem factor_eq_one (hd : 2 ≤ d) (hq : 1 ≤ q) (h : IsH1Density ρ) (h0 : ¬ ρ =ᵐ[volume] 0)
    {c C : ℝ} (H : ∀ L : ℝ, 0 < L →
      |(kineticInf q (spread L ρ)).toReal - c * (bulk q (spread L ρ)).toReal| ≤
        C * (gradCost (spread L ρ)).toReal) : c = 1 :=
  tendsto_nhds_unique (tendsto_of_bound hd hq h h0 H) (tendsto_kineticInf_div_bulk hd hq h h0)

/-- The Gaussian is not zero almost everywhere. -/
theorem gauss_not_zero (d : ℕ) : ¬ gauss d =ᵐ[volume] 0 := fun h => by
  obtain ⟨x, hx⟩ := h.exists
  exact (Real.exp_pos _).ne' hx

/-- The spread-out Gaussian is not zero almost everywhere. -/
theorem spread_not_zero (d : ℕ) {L : ℝ} (_ : 0 < L) : ¬ spread L (gauss d) =ᵐ[volume] 0 :=
  fun h => by
    obtain ⟨x, hx⟩ := h.exists
    exact (Real.exp_pos _).ne' hx

/-- `TwoSidedBound` with the number `K` in place of the Thomas-Fermi constant. -/
def TwoSidedBoundWith (d : ℕ) (K : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ →
    kineticInf q ρ ≠ ⊤ ∧ bulkWith K q ρ ≠ ⊤ ∧ gradCost ρ ≠ ⊤ ∧
      |(kineticInf q ρ).toReal - (bulkWith K q ρ).toReal| ≤ C * (gradCost ρ).toReal

/-- **The constant is forced.** Among all real numbers `K` the two-sided bound holds for the
Thomas-Fermi constant only. -/
theorem twoSidedBoundWith_iff (hd : 2 ≤ d) (K : ℝ) : TwoSidedBoundWith d K ↔ K = tfConst d := by
  constructor
  · rintro ⟨C, hC⟩
    have ht := tfConst_pos (d := d) (by omega)
    have hK : K = K / tfConst d * tfConst d := by field_simp
    have h1 : max (K / tfConst d) 0 = 1 := by
      refine factor_eq_one hd le_rfl (isH1Density_gauss d) (gauss_not_zero d) (C := C)
        fun L hL => ?_
      have := (hC 1 le_rfl _ (isH1Density_spread (isH1Density_gauss d) hL)).2.2.2
      rwa [hK, bulkWith_eq (by omega)] at this
    have h2 : K / tfConst d = 1 := by
      rcases max_choice (K / tfConst d) 0 with h | h
      · rwa [h] at h1
      · rw [h] at h1; exact absurd h1 zero_ne_one
    rw [hK, h2, one_mul]
  · rintro rfl
    exact twoSidedHeadline d hd

/-- Any factor `c ≠ 1` in front of the Thomas-Fermi constant refutes the bound. -/
theorem not_twoSidedBoundWith (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 1) :
    ¬ TwoSidedBoundWith d (c * tfConst d) := by
  rw [twoSidedBoundWith_iff hd]
  exact fun h => hc (mul_right_cancel₀ (tfConst_pos (by omega)).ne' (h.trans (one_mul _).symm))

/-- **Sharpness of the first headline.** With `c B`, `c > 1`, in place of `B` the lower bound fails,
for every `q ≥ 1` and every constant `C`. -/
theorem lower_sharp (hd : 2 ≤ d) (hq : 1 ≤ q) {c : ℝ} (hc : 1 < c) (C : ℝ≥0) :
    ∃ ρ : Pos d → ℝ, IsH1Density ρ ∧ ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧
      kinetic γ + C * gradCost ρ < ENNReal.ofReal c * bulk q ρ := by
  by_contra! hn
  have h1 (L : ℝ) (hL : 0 < L) : c * (bulk q (spread L (gauss d))).toReal ≤
      (kineticInf q (spread L (gauss d))).toReal + C * (gradCost (spread L (gauss d))).toReal := by
    have hs := isH1Density_spread (isH1Density_gauss d) hL
    obtain ⟨hT, -, hP⟩ := all_finite hd hq hs
    have h2 : ENNReal.ofReal c * bulk q (spread L (gauss d)) ≤
        kineticInf q (spread L (gauss d)) + C * gradCost (spread L (gauss d)) := by
      simp only [kineticInf, ENNReal.iInf_add]
      exact le_iInf₂ fun γ hγ => hn _ hs γ hγ
    have hCP : C * gradCost (spread L (gauss d)) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hP.ne
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hT.ne, hCP⟩) h2
    rwa [ENNReal.toReal_add hT.ne hCP, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith)] at h3
  have h2 := (tendsto_kineticInf_div_bulk hd hq (isH1Density_gauss d) (gauss_not_zero d)).add
    ((tendsto_gradCost_div_bulk q (gauss d)).const_mul (C : ℝ))
  rw [mul_zero, add_zero] at h2
  refine hc.not_ge (ge_of_tendsto h2 ?_)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB := bulk_toReal_pos hd hq (isH1Density_spread (isH1Density_gauss d) hL)
    (spread_not_zero d hL)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hB]
  exact h1 L hL

/-- **Sharpness of the second headline.** With `c B`, `c < 1`, in place of `B` the upper bound
fails, for every `q ≥ 1` and every constant `C`. -/
theorem upper_sharp (hd : 2 ≤ d) (hq : 1 ≤ q) {c : ℝ} (hc : c < 1) (C : ℝ≥0) :
    ∃ ρ : Pos d → ℝ, IsH1Density ρ ∧ ∀ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ →
      ENNReal.ofReal c * bulk q ρ + C * gradCost ρ < kinetic γ := by
  by_contra! hn
  have h1 (L : ℝ) (hL : 0 < L) : (kineticInf q (spread L (gauss d))).toReal ≤
      max c 0 * (bulk q (spread L (gauss d))).toReal +
        C * (gradCost (spread L (gauss d))).toReal := by
    have hs := isH1Density_spread (isH1Density_gauss d) hL
    obtain ⟨-, hB, hP⟩ := all_finite hd hq hs
    obtain ⟨γ, hγ, hk⟩ := hn _ hs
    have hCP : C * gradCost (spread L (gauss d)) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hP.ne
    have hcB : ENNReal.ofReal c * bulk q (spread L (gauss d)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hB.ne
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hcB, hCP⟩) ((kineticInf_le hγ).trans hk)
    rwa [ENNReal.toReal_add hcB hCP, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal'] at h3
  have h2 := ((tendsto_gradCost_div_bulk q (gauss d)).const_mul (C : ℝ)).const_add (max c 0)
  rw [mul_zero, add_zero] at h2
  refine (max_lt hc one_pos).not_ge (le_of_tendsto_of_tendsto
    (tendsto_kineticInf_div_bulk hd hq (isH1Density_gauss d) (gauss_not_zero d)) h2 ?_)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB := bulk_toReal_pos hd hq (isH1Density_spread (isH1Density_gauss d) hL)
    (spread_not_zero d hL)
  rw [div_le_iff₀ hB, add_mul, mul_assoc, div_mul_cancel₀ _ hB.ne']
  exact h1 L hL

/-! ## The dependence on the number of spin states -/

/-- `B_{q'} = (q'/q)^{-2/d} B_q`. -/
theorem bulk_spin (hd : 1 ≤ d) {q q' : ℕ} (hq : 1 ≤ q) (ρ : Pos d → ℝ) :
    bulk q' ρ = ENNReal.ofReal (((q' : ℝ) / q) ^ (-(2 / d) : ℝ)) * bulk q ρ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht := tfConst_pos hd
  rw [bulk, bulk, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    Real.div_rpow (by positivity) hq0.le]
  congr 2
  have := (Real.rpow_pos_of_pos hq0 (-(2 / d) : ℝ)).ne'
  field_simp

/-- **The spin factor.** The same factor holds for the true energies in the limit:
`T_{q'}(ρ_L) / T_q(ρ_L) → (q'/q)^{-2/d}`. -/
theorem tendsto_spin_ratio (hd : 2 ≤ d) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (h : IsH1Density ρ) (h0 : ¬ ρ =ᵐ[volume] 0) :
    Tendsto (fun L => (kineticInf q' (spread L ρ)).toReal / (kineticInf q (spread L ρ)).toReal)
      atTop (𝓝 (((q' : ℝ) / q) ^ (-(2 / d) : ℝ))) := by
  have h1 := ((tendsto_kineticInf_scaled hd hq' h h0).div (tendsto_kineticInf_scaled hd hq h h0)
    (bulk_toReal_pos hd hq h h0).ne')
  rw [bulk_spin (by omega) hq ρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel_right₀ _ (bulk_toReal_pos hd hq h h0).ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact div_div_div_cancel_right₀ (pow_pos hL d).ne' _ _

/-- **The spin factor is forced:** if the two-sided bound holds with any weight `w(q) ≥ 0` in place
of `q^{-2/d}`, then `w(q) = q^{-2/d}` for every `q ≥ 1`. -/
theorem weight_eq (hd : 2 ≤ d) (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (C : ℝ)
    (H : ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ →
      |(kineticInf q ρ).toReal - (ENNReal.ofReal (tfConst d * w q) *
        ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)).toReal| ≤ C * (gradCost ρ).toReal)
    (q : ℕ) (hq : 1 ≤ q) : w q = (q : ℝ) ^ (-(2 / d) : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht := tfConst_pos (d := d) (by omega)
  have hp := Real.rpow_pos_of_pos hq0 (-(2 / d) : ℝ)
  have h1 : w q / (q : ℝ) ^ (-(2 / d) : ℝ) = 1 := by
    refine factor_eq_one hd hq (isH1Density_gauss d) (gauss_not_zero d) (C := C) fun L hL => ?_
    have h2 := H q hq _ (isH1Density_spread (isH1Density_gauss d) hL)
    have := hw q
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    rw [bulk, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc]
    have h3 : w q / (q : ℝ) ^ (-(2 / d) : ℝ) * (tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ)) =
        tfConst d * w q := by field_simp
    rwa [h3]
  exact (div_eq_one_iff_eq hp.ne').1 h1

/-! ## The gradient term cannot be dropped -/

/-- For mass at most `q` the least energy is exactly the gradient term. -/
theorem kineticInf_eq_gradCost (hq : 1 ≤ q) (h : IsH1Density ρ) (hm : ∫ x, ρ x ≤ q) :
    kineticInf q ρ = gradCost ρ := by
  refine le_antisymm (kineticInf_le_gradCost hq h hm) (le_iInf₂ fun γ hγ => ?_)
  by_cases hk : kinetic γ = ⊤
  · rw [hk]; exact le_top
  · exact (hγ.isH1Density h.aemeasurable h.nonneg hk).2

/-- `B(ε ρ) = ε^{1+2/d} B(ρ)`. -/
theorem bulk_const_mul (q : ℕ) (ρ : Pos d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    bulk q (fun x => ε * ρ x) = ENNReal.ofReal (ε ^ (1 + 2 / d : ℝ)) * bulk q ρ := by
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  simp only [bulk]
  simp_rw [ENNReal.ofReal_mul hε.le, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ (by finiteness), mul_left_comm, ENNReal.ofReal_rpow_of_pos hε]

/-- **`C ≥ 1`.** The constant `C` of the two-sided bound is at least `1` for every `q`. In
particular `T = B` is false, and the gradient term cannot be dropped. -/
theorem one_le_constant (hd : 2 ≤ d) (hq : 1 ≤ q) {C : ℝ}
    (H : ∀ ρ : Pos d → ℝ, IsH1Density ρ →
      |(kineticInf q ρ).toReal - (bulk q ρ).toReal| ≤ C * (gradCost ρ).toReal) : 1 ≤ C := by
  have hg := isH1Density_gauss d
  have hP : 0 < (gradCost (gauss d)).toReal := by
    obtain ⟨-, h1, h2, -⟩ := gauss_nondegenerate (d := d) (by omega) hq
    exact ENNReal.toReal_pos h1.ne' h2.ne
  have hd0 : (0 : ℝ) < 2 / d := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- `P - ε^{2/d} B ≤ C P` for small `ε`
  have h1 : Tendsto (fun ε : ℝ => (gradCost (gauss d)).toReal -
      ε ^ (2 / d : ℝ) * (bulk q (gauss d)).toReal) (𝓝[>] 0) (𝓝 (gradCost (gauss d)).toReal) := by
    have h2 : Tendsto (fun ε : ℝ => ε ^ (2 / d : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (2 / d) (.inr hd0.le)).tendsto
      rw [Real.zero_rpow hd0.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h2.mul_const (bulk q (gauss d)).toReal).const_sub (gradCost (gauss d)).toReal
  have hm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * ∫ x, gauss d x ≤ q := by
    have h2 : Tendsto (fun ε : ℝ => ε * ∫ x, gauss d x) (𝓝[>] 0) (𝓝 (0 * ∫ x, gauss d x)) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h2
    exact (h2.eventually_lt_const hq0).mono fun _ => le_of_lt
  have h3 : (gradCost (gauss d)).toReal ≤ C * (gradCost (gauss d)).toReal := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hm, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
    have hs := hg.const_mul hε0.le
    have h4 := (le_abs_self _).trans (H _ hs)
    rw [kineticInf_eq_gradCost hq hs (by rwa [integral_const_mul]), gradCost_const_mul hε0.le,
      bulk_const_mul q _ hε0, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε0.le, ENNReal.toReal_ofReal (by positivity), Real.rpow_add hε0,
      Real.rpow_one] at h4
    refine le_of_mul_le_mul_left ?_ hε0
    linarith
  exact (le_mul_iff_one_le_left hP).1 h3

/-! ## A number for the Gaussian in dimension three with two spin states -/

/-- For `ρ_L(x) = exp(-|x|²/L²)` on `ℝ³` and `q = 2`: `L⁻³ T(ρ_L)` tends to the explicit number
`c_TF 2^{-2/3} (3π/5)^{3/2}` with `c_TF = (3/5) (6π²)^{2/3}`. -/
theorem gauss_three : Tendsto
    (fun L : ℝ => (kineticInf 2 (fun x : Pos 3 => Real.exp (-‖L⁻¹ • x‖ ^ 2))).toReal / L ^ 3) atTop
    (𝓝 (3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * 2 ^ (-(2 / 3) : ℝ) *
      (3 * Real.pi / 5) ^ (3 / 2 : ℝ))) := by
  have h := tendsto_kineticInf_scaled (d := 3) (q := 2) (by norm_num) (by norm_num)
    (isH1Density_gauss 3) (gauss_not_zero 3)
  have h1 : Real.pi / (1 + 2 / 3) = 3 * Real.pi / 5 := by ring
  rw [bulk_gauss, ENNReal.toReal_mul, tfConst_three] at h
  push_cast at h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), h1] at h
  exact h

end Kinetic.Consequences

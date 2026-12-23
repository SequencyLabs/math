/-
Kinetic energy at prescribed density: the projection onto the negative part of a patch operator.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Patch
public import Kinetic.Core.Weight
public import Kinetic.Upper.Facts
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The projection (`notes/proof/UPPER.md`, G1, G2, Definition U1, Lemmas U2 and U3)

**Abstract part.**  For a bounded self-adjoint `D` on a complex Hilbert space, `negProj D` is the
strong limit of `½ - π⁻¹ arctan(2π (m+1) D)`: the projection onto the negative part of `D` plus one
half of the projection onto the kernel.  It is `0` by definition if `D` is not self-adjoint.
* `negProj_nonneg`, `negProj_le_one`, `tendsto_negProj` (G1).
* `tendsto_re_inner_negProj`: `⟨v, negProj D v⟩` is the limit of
  `½‖v‖² + π⁻¹ ∫₀^∞ e^{-t/(m+1)} Im⟨v, U_D(t) v⟩ dt/t`.  So it depends only on `‖v‖`
  and on the function `t ↦ Im⟨v, U_D(t) v⟩` (`re_inner_negProj_congr`).
* `re_inner_negProj_sub` (G2 (b)), the time formula for a difference.

**Patches.**  `patchG n u = negProj (D_u)` with the constants `Λ = fermiLam d` of the project
(Definition U1), and `respF n φ u x = Re ⟨φ^x, patchG n u φ^x⟩` is the function `F_φ(u)(x)` of
Proposition U4.
* `levelH ξ = (|ξ|² - Λ²)/Λ` is `h`.
* `respF_const` (U2): `respF n φ s x = ∫ φ² 1_{h < s}`.
* `respF_shift` (U3): `respF n φ u (x + a) = respF n φ (u(· + a)) x`.
* `respF_nonneg`, `respF_le`, `continuous_respF`: the first half of U4 (c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

/-! ## Two integrals -/

section Scalar

/-- The regularized step: `1` far on the left, `0` far on the right. -/
def stepFun (ε s : ℝ) : ℝ := 1 / 2 - Real.arctan (2 * π * s / ε) / π

theorem integrableOn_exp_decay {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun τ : ℝ => Real.exp (-(ε * τ))) (Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hε

theorem norm_exp_mul_sin_le (ε : ℝ) {τ s : ℝ} (hτ : 0 < τ) :
    ‖Real.exp (-(ε * τ)) * (Real.sin (τ * s) / τ)‖ ≤ |s| * Real.exp (-(ε * τ)) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  gcongr
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ, div_le_iff₀ hτ]
  refine (Real.abs_sin_le_abs (x := τ * s)).trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hτ, mul_comm]

theorem integral_exp_mul_cos {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-(ε * τ)) * Real.cos (τ * s) = ε / (ε ^ 2 + s ^ 2) := by
  have hre : (-(ε : ℂ) + s * Complex.I).re < 0 := by simp [hε]
  have h := integral_exp_mul_complex_Ioi hre 0
  have hi : IntegrableOn (fun τ : ℝ => Complex.exp ((-(ε : ℂ) + s * Complex.I) * τ)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre 0
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hi] at h2
  have e : ∀ τ : ℝ, RCLike.re (Complex.exp ((-(ε : ℂ) + s * Complex.I) * τ)) =
      Real.exp (-(ε * τ)) * Real.cos (τ * s) := by
    intro τ
    rw [RCLike.re_eq_complex_re, Complex.exp_re]
    congr 2
    · simp
    · simp [mul_comm]
  simp only [e] at h2
  rw [h2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_eq_complex_re]
  rw [neg_div, Complex.neg_re, one_div, Complex.inv_re, Complex.normSq_apply]
  simp
  have : (0 : ℝ) < ε ^ 2 + s ^ 2 := by positivity
  field_simp

/-- `∫₀^∞ e^{-ετ} sin(τ s) dτ/τ = arctan(s/ε)`. -/
theorem integral_exp_mul_sin_div {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-(ε * τ)) * (Real.sin (τ * s) / τ) = Real.arctan (s / ε) := by
  set J : ℝ → ℝ := fun s => ∫ τ in Ioi (0 : ℝ), Real.exp (-(ε * τ)) * (Real.sin (τ * s) / τ) with hJ
  have hd : ∀ s, HasDerivAt J (ε / (ε ^ 2 + s ^ 2)) s := by
    intro s
    have hm : ∀ s : ℝ, Measurable fun τ : ℝ => Real.exp (-(ε * τ)) * (Real.sin (τ * s) / τ) :=
      fun s => by fun_prop
    rw [← integral_exp_mul_cos hε s]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun s τ => Real.exp (-(ε * τ)) * (Real.sin (τ * s) / τ))
      (F' := fun s τ => Real.exp (-(ε * τ)) * Real.cos (τ * s))
      (bound := fun τ => Real.exp (-(ε * τ)))
      (s := univ) univ_mem ?_ ?_ ?_ ?_ (integrableOn_exp_decay hε) ?_).2
    · exact .of_forall fun s => (hm s).aestronglyMeasurable
    · refine ((integrableOn_exp_decay hε).const_mul |s|).mono' (hm s).aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun τ hτ => norm_exp_mul_sin_le ε hτ)
    · exact (by fun_prop :
        Measurable fun τ : ℝ => Real.exp (-(ε * τ)) * Real.cos (τ * s)).aestronglyMeasurable
    · refine .of_forall fun τ s _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ hτ s _ => ?_)
      have hτ' : (τ : ℝ) ≠ 0 := ne_of_gt hτ
      have h1 : HasDerivAt (fun s : ℝ => τ * s) τ s := by
        simpa using (hasDerivAt_id s).const_mul τ
      refine ((h1.sin.div_const τ).const_mul _).congr_deriv ?_
      field_simp
  have hd2 : ∀ s, HasDerivAt (fun s => J s - Real.arctan (s / ε)) 0 s := by
    intro s
    refine ((hd s).sub (((hasDerivAt_id s).div_const ε).arctan)).congr_deriv ?_
    simp only [id]
    have : (0 : ℝ) < ε ^ 2 + s ^ 2 := by positivity
    field_simp
    ring
  have := is_const_of_deriv_eq_zero (fun s => (hd2 s).differentiableAt) (fun s => (hd2 s).deriv) s 0
  simp [hJ] at this
  linarith

/-- The pointwise comparison that makes the operators converge strongly. -/
theorem arctan_sq_sub_le {ε ε' : ℝ} (h' : 0 < ε') (h : ε' ≤ ε) (s : ℝ) :
    (Real.arctan (s / ε') - Real.arctan (s / ε)) ^ 2 ≤
      Real.arctan (s / ε') ^ 2 - Real.arctan (s / ε) ^ 2 := by
  have hε : 0 < ε := h'.trans_le h
  rcases le_total 0 s with hs | hs
  · have h1 : Real.arctan (s / ε) ≤ Real.arctan (s / ε') :=
      Real.arctan_strictMono.monotone (by gcongr)
    have h2 : 0 ≤ Real.arctan (s / ε) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (by positivity)
    nlinarith
  · have h1 : Real.arctan (s / ε') ≤ Real.arctan (s / ε) := Real.arctan_strictMono.monotone (by
      rw [div_le_div_iff₀ h' hε]; nlinarith)
    have h2 : Real.arctan (s / ε) ≤ 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hs hε.le)
    nlinarith

end Scalar

/-! ## G1: the projection as a strong limit -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

theorem norm_cfc_apply_sq {T : H →L[ℂ] H} {f : ℝ → ℝ} (hf : Continuous f) (v : H) :
    ‖cfc f T v‖ ^ 2 = (⟪v, cfc (fun s => f s ^ 2) T v⟫_ℂ).re := by
  have h1 : IsSelfAdjoint (cfc f T) := cfc_predicate f T
  have h2 : cfc (fun s => f s ^ 2) T = cfc f T * cfc f T := by
    rw [← cfc_mul f f T hf.continuousOn hf.continuousOn]; simp [sq]
  rw [h2]
  have : ⟪v, (cfc f T * cfc f T) v⟫_ℂ = ⟪cfc f T v, cfc f T v⟫_ℂ := by
    change ⟪v, cfc f T (cfc f T v)⟫_ℂ = _
    conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, h1.star_eq]
  rw [this, inner_self_eq_norm_sq_to_K]; norm_cast

omit [CompleteSpace H] in
theorem re_inner_mono {A B : H →L[ℂ] H} (h : A ≤ B) (v : H) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  have := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right v
  simp only [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, map_sub, RCLike.re_eq_complex_re]
    at this
  linarith

/-- `arctan(2π (m+1) D)`. -/
def arctanOp (D : H →L[ℂ] H) (m : ℕ) : H →L[ℂ] H :=
  cfc (fun s : ℝ => Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1)))) D

theorem continuous_arctan_scaled (ε : ℝ) :
    Continuous fun s : ℝ => Real.arctan (2 * π * s / ε) := by
  exact Real.continuous_arctan.comp (by fun_prop)

theorem norm_arctanOp_le (D : H →L[ℂ] H) (m : ℕ) : ‖arctanOp D m‖ ≤ π / 2 := by
  refine norm_cfc_le (by positivity) fun s _ => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem cauchySeq_arctanOp (D : H →L[ℂ] H) (v : H) :
    CauchySeq fun m => arctanOp D m v := by
  have hc : ∀ m : ℕ, Continuous fun s : ℝ => Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1))) :=
    fun m => continuous_arctan_scaled _
  have key : ∀ m n : ℕ, m ≤ n → ‖arctanOp D n v - arctanOp D m v‖ ^ 2 ≤
      ‖arctanOp D n v‖ ^ 2 - ‖arctanOp D m v‖ ^ 2 := by
    intro m n hmn
    have e : arctanOp D n v - arctanOp D m v =
        cfc (fun s : ℝ => Real.arctan (2 * π * s / (1 / ((n : ℝ) + 1))) -
          Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1)))) D v := by
      rw [cfc_sub _ _ D (hc n).continuousOn (hc m).continuousOn]; rfl
    rw [e, norm_cfc_apply_sq (f := fun s : ℝ => Real.arctan (2 * π * s / (1 / ((n : ℝ) + 1))) -
      Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1)))) ((hc n).sub (hc m)), arctanOp, arctanOp,
      norm_cfc_apply_sq (hc n), norm_cfc_apply_sq (hc m), ← Complex.sub_re, ← inner_sub_right]
    have e2 : ∀ A B : H →L[ℂ] H, A v - B v = (A - B) v := fun _ _ => rfl
    rw [e2, ← cfc_sub (fun s : ℝ => Real.arctan (2 * π * s / (1 / ((n : ℝ) + 1))) ^ 2)
      (fun s : ℝ => Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1))) ^ 2) D
        (((hc n).pow 2).continuousOn) (((hc m).pow 2).continuousOn)]
    refine re_inner_mono (cfc_mono (fun s _ => arctan_sq_sub_le (by positivity) ?_ _)
      (((hc n).sub (hc m)).pow 2).continuousOn
        (((hc n).pow 2).sub ((hc m).pow 2)).continuousOn) v
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hmono : Monotone fun m => ‖arctanOp D m v‖ ^ 2 := fun m n hmn => by
    have := key m n hmn
    have := sq_nonneg ‖arctanOp D n v - arctanOp D m v‖
    simp only
    linarith
  have hbdd : BddAbove (range fun m => ‖arctanOp D m v‖ ^ 2) := by
    refine ⟨((π / 2) * ‖v‖) ^ 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((arctanOp D m).le_of_opNorm_le (norm_arctanOp_le D m) v) 2
  have hlim := (tendsto_atTop_ciSup hmono hbdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at hlim ⊢
  intro r hr
  obtain ⟨N, hN⟩ := hlim (r ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq] at h1
  have h2 := key N n hn
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (h2.trans_lt ((le_abs_self _).trans_lt h1))

/-- **G1, the projection onto the negative part as a strong limit.**  On the kernel it is `½`. -/
theorem exists_negProj {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) :
    ∃ G : H →L[ℂ] H, 0 ≤ G ∧ G ≤ 1 ∧ ∀ v, Tendsto
      (fun m : ℕ => (1 / 2 : ℝ) • v - (1 / π : ℝ) • arctanOp D m v) atTop (𝓝 (G v)) := by
  choose L hL using fun v => cauchySeq_tendsto_of_complete (cauchySeq_arctanOp D v)
  let A : H →L[ℂ] H := ContinuousLinearMap.ofTendstoOfBoundedRange L (fun m => arctanOp D m)
    (tendsto_pi_nhds.2 hL)
    (isBounded_iff_forall_norm_le.2 ⟨π / 2, by rintro _ ⟨m, rfl⟩; exact norm_arctanOp_le D m⟩)
  have hA : ∀ v, Tendsto (fun m => arctanOp D m v) atTop (𝓝 (A v)) := hL
  let G : H →L[ℂ] H := (1 / 2 : ℝ) • (1 : H →L[ℂ] H) - (1 / π : ℝ) • A
  have hG : ∀ v, Tendsto (fun m : ℕ => (1 / 2 : ℝ) • v - (1 / π : ℝ) • arctanOp D m v) atTop
      (𝓝 (G v)) := fun v => tendsto_const_nhds.sub ((hA v).const_smul _)
  have hc : ∀ m : ℕ, Continuous fun s : ℝ => Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1))) :=
    fun m => continuous_arctan_scaled _
  have hcf : ∀ (m : ℕ) v, (1 / 2 : ℝ) • v - (1 / π : ℝ) • arctanOp D m v =
      cfc (fun s : ℝ => stepFun (1 / ((m : ℝ) + 1)) s) D v := by
    intro m v
    have : cfc (fun s : ℝ => stepFun (1 / ((m : ℝ) + 1)) s) D =
        (1 / 2 : ℝ) • (1 : H →L[ℂ] H) - (1 / π : ℝ) • arctanOp D m := by
      have h1 : ∀ s : ℝ, stepFun (1 / ((m : ℝ) + 1)) s =
          1 / 2 - (1 / π) * Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1))) := fun s => by
        simp only [stepFun]; ring
      simp only [h1]
      rw [cfc_sub (fun _ => 1 / 2)
        (fun s : ℝ => 1 / π * Real.arctan (2 * π * s / (1 / ((m : ℝ) + 1)))) D
        continuousOn_const ((continuous_const.mul (hc m)).continuousOn), cfc_const _ D hD,
        cfc_const_mul _ _ D (hc m).continuousOn, arctanOp, Algebra.algebraMap_eq_smul_one]
    rw [this]; rfl
  have hbd : ∀ ε s : ℝ, 0 ≤ stepFun ε s ∧ stepFun ε s ≤ 1 := by
    intro ε s
    have h1 := Real.neg_pi_div_two_lt_arctan (2 * π * s / ε)
    have h2 := Real.arctan_lt_pi_div_two (2 * π * s / ε)
    have : Real.arctan (2 * π * s / ε) / π ≤ 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have : -(1 / 2) ≤ Real.arctan (2 * π * s / ε) / π := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    constructor <;> simp only [stepFun] <;> linarith
  have pos : ∀ B : H →L[ℂ] H, (∀ v, ∃ F : ℕ → H →L[ℂ] H, (∀ m, 0 ≤ F m) ∧
      Tendsto (fun m => F m v) atTop (𝓝 (B v))) → 0 ≤ B := by
    intro B hB
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    obtain ⟨F, hF, hl⟩ := hB v
    have hin : Tendsto (fun m => ⟪F m v, v⟫_ℂ) atTop (𝓝 ⟪B v, v⟫_ℂ) :=
      hl.inner tendsto_const_nhds
    have hF' : ∀ m, ((⟪F m v, v⟫_ℂ).re : ℂ) = ⟪F m v, v⟫_ℂ ∧ 0 ≤ (⟪F m v, v⟫_ℂ).re := fun m =>
      ((ContinuousLinearMap.isPositive_iff_complex _).1
        (ContinuousLinearMap.nonneg_iff_isPositive.1 (hF m))) v
    refine ⟨?_, ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hin) fun m => (hF' m).2⟩
    exact tendsto_nhds_unique
      (((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp hin)
      (hin.congr fun m => (hF' m).1.symm)
  refine ⟨G, pos G fun v => ⟨fun m => cfc (fun s : ℝ => stepFun (1 / ((m : ℝ) + 1)) s) D,
    fun m => cfc_nonneg fun s _ => (hbd _ _).1, ?_⟩, ?_, hG⟩
  · exact (hG v).congr fun m => hcf m v
  · rw [← sub_nonneg]
    refine pos _ fun v => ⟨fun m => 1 - cfc (fun s : ℝ => stepFun (1 / ((m : ℝ) + 1)) s) D,
      fun m => ?_, ?_⟩
    · rw [sub_nonneg]; exact cfc_le_one _ _ fun s _ => (hbd _ _).2
    · exact tendsto_const_nhds.sub ((hG v).congr fun m => hcf m v)

open Classical in
/-- **The projection onto the negative part** of a bounded self-adjoint operator `D`, plus `½` on
its kernel: the strong limit of `½ - π⁻¹ arctan(2π (m+1) D)`. -/
def negProj (D : H →L[ℂ] H) : H →L[ℂ] H :=
  if h : IsSelfAdjoint D then (exists_negProj h).choose else 0

theorem negProj_nonneg (D : H →L[ℂ] H) : 0 ≤ negProj D := by
  unfold negProj
  split_ifs with h
  · exact (exists_negProj h).choose_spec.1
  · exact le_rfl

theorem negProj_le_one (D : H →L[ℂ] H) : negProj D ≤ 1 := by
  unfold negProj
  split_ifs with h
  · exact (exists_negProj h).choose_spec.2.1
  · exact zero_le_one

theorem tendsto_negProj {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (v : H) :
    Tendsto (fun m : ℕ => (1 / 2 : ℝ) • v - (1 / π : ℝ) • arctanOp D m v) atTop
      (𝓝 (negProj D v)) := by
  rw [negProj, dite_eq_left hD]
  exact (exists_negProj hD).choose_spec.2.2 v

theorem re_inner_negProj_nonneg (D : H →L[ℂ] H) (v : H) : 0 ≤ (⟪v, negProj D v⟫_ℂ).re := by
  simpa using re_inner_mono (negProj_nonneg D) v

theorem re_inner_negProj_le (D : H →L[ℂ] H) (v : H) : (⟪v, negProj D v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
  refine (re_inner_mono (negProj_le_one D) v).trans (le_of_eq ?_)
  change (⟪v, v⟫_ℂ).re = _
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-! ## G2: the time formula -/

/-- `⟨v, sin(2π τ D) v⟩ = - Im ⟨v, U_D(τ) v⟩`. -/
theorem re_inner_sin_cfc {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (τ : ℝ) (v : H) :
    (⟪v, cfc (fun s : ℝ => Real.sin (τ * (2 * π * s))) D v⟫_ℂ).re = -(⟪v, evol D τ v⟫_ℂ).im := by
  have hn : IsStarNormal D := hD.isStarNormal
  have e : evol D τ = cfc (fun s : ℝ => Real.cos (τ * (2 * π * s))) D -
      Complex.I • cfc (fun s : ℝ => Real.sin (τ * (2 * π * s))) D := by
    rw [cfc_real_eq_complex, cfc_real_eq_complex, evol_eq_cfc, ← cfc_smul .., ← cfc_sub ..]
    refine cfc_congr fun z hz => ?_
    have hz' : (z.re : ℂ) = z := by
      have := hD.im_eq_zero_of_mem_spectrum hz
      exact Complex.ext rfl (by simp [this])
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, smul_eq_mul, Complex.cos, Complex.sin]
    push_cast
    rw [hz', show -(2 * (π : ℂ) * τ * Complex.I) * z = -(τ * (2 * π * z)) * Complex.I by ring]
    linear_combination ((1 : ℂ) / 2) * (Complex.exp (-(τ * (2 * π * z)) * Complex.I) -
      Complex.exp (τ * (2 * π * z) * Complex.I)) * Complex.I_sq
  have him : ∀ f : ℝ → ℝ, (⟪v, cfc f D v⟫_ℂ).im = 0 := by
    intro f
    have h1 : IsSelfAdjoint (cfc f D) := cfc_predicate f D
    have e3 : ⟪(cfc f D : H →L[ℂ] H) v, v⟫_ℂ = ⟪v, cfc f D v⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h1) v v
    have h4 := inner_conj_symm (𝕜 := ℂ) v ((cfc f D : H →L[ℂ] H) v)
    rw [e3] at h4
    have h5 := congrArg Complex.im h4
    rw [Complex.conj_im] at h5
    linarith
  have e4 : ⟪v, evol D τ v⟫_ℂ = ⟪v, cfc (fun s : ℝ => Real.cos (τ * (2 * π * s))) D v⟫_ℂ -
      Complex.I * ⟪v, cfc (fun s : ℝ => Real.sin (τ * (2 * π * s))) D v⟫_ℂ := by
    rw [e, ← inner_smul_right, ← inner_sub_right]; rfl
  rw [e4]; simp [him]

/-- `|Im ⟨v, U_D(t) v⟩| ≤ 2π |t| ‖D‖ ‖v‖²`: there is no singularity at `t = 0`. -/
theorem abs_im_inner_evol_le (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) (v : H) :
    |(⟪v, evol D t v⟫_ℂ).im| ≤ 2 * π * |t| * ‖D‖ * ‖v‖ ^ 2 := by
  have h1 : (⟪v, evol D t v⟫_ℂ).im = (⟪v, (evol D t - evol 0 t) v⟫_ℂ).im := by
    have : (⟪v, v⟫_ℂ).im = 0 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [evol_zero_left, FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_im]
    change _ = _ - (⟪v, v⟫_ℂ).im
    rw [this, sub_zero]
  have h2 := norm_evol_sub_evol_le hD (IsSelfAdjoint.zero _) t
  rw [zero_sub, norm_neg] at h2
  rw [h1]
  calc |(⟪v, (evol D t - evol 0 t) v⟫_ℂ).im| ≤ ‖⟪v, (evol D t - evol 0 t) v⟫_ℂ‖ :=
        Complex.abs_im_le_norm _
    _ ≤ ‖v‖ * ‖(evol D t - evol 0 t) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (2 * π * |t| * ‖D‖ * ‖v‖) := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ h2 v
    _ = _ := by ring

/-- The regularized integrand is integrable. -/
theorem integrableOn_exp_mul_im_inner_evol {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {ε : ℝ}
    (hε : 0 < ε) (v : H) :
    IntegrableOn (fun t : ℝ => Real.exp (-(ε * t)) * ((⟪v, evol D t v⟫_ℂ).im / t)) (Ioi 0) := by
  refine ((integrableOn_exp_decay hε).const_mul (2 * π * ‖D‖ * ‖v‖ ^ 2)).mono' ?_ ?_
  · have h1 : Continuous fun t : ℝ => (⟪v, evol D t v⟫_ℂ).im :=
      Complex.continuous_im.comp (continuous_const.inner
        ((by fun_prop : Continuous fun t : ℝ => evol D t).clm_apply continuous_const))
    have h2 := h1.measurable
    exact (by fun_prop : Measurable fun t : ℝ =>
      Real.exp (-(ε * t)) * ((⟪v, evol D t v⟫_ℂ).im / t)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    gcongr
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
    refine (abs_im_inner_evol_le D hD t v).trans (le_of_eq ?_)
    rw [abs_of_pos ht0]
    ring

/-- **G2 (a)**: `⟨v, arctan(2πD/ε) v⟩ = -∫₀^∞ e^{-εt} Im⟨v, U_D(t) v⟩ dt/t`. -/
theorem re_inner_arctan_cfc {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {ε : ℝ} (hε : 0 < ε) (v : H) :
    (⟪v, cfc (fun s : ℝ => Real.arctan (2 * π * s / ε)) D v⟫_ℂ).re =
      -∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * ((⟪v, evol D t v⟫_ℂ).im / t) := by
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.reCLM ∘L ((innerSL ℂ v).restrictScalars ℝ) ∘L
      ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ)
  have hL : ∀ A, L A = (⟪v, A v⟫_ℂ).re := fun A => rfl
  have hcont : ContinuousOn (Function.uncurry fun τ s : ℝ =>
      Real.exp (-(ε * τ)) * (Real.sin (τ * (2 * π * s)) / τ)) (Ioi 0 ×ˢ spectrum ℝ D) := by
    refine ContinuousOn.mul (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
    exact ne_of_gt hx.1
  have hbd : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ spectrum ℝ D,
      ‖Real.exp (-(ε * τ)) * (Real.sin (τ * (2 * π * s)) / τ)‖ ≤
        2 * π * ‖D‖ * Real.exp (-(ε * τ)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ hτ s hs => ?_)
    refine (norm_exp_mul_sin_le ε hτ).trans ?_
    have h1 : |s| ≤ ‖D‖ := by simpa using spectrum.norm_le_norm_of_mem hs
    have h2 : |2 * π * s| = 2 * π * |s| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [h2]
    gcongr
  have hbi := ((integrableOn_exp_decay hε).const_mul (2 * π * ‖D‖)).2
  have hint := cfc_setIntegral (μ := volume) measurableSet_Ioi
    (fun τ s : ℝ => Real.exp (-(ε * τ)) * (Real.sin (τ * (2 * π * s)) / τ)) _ D hcont hbd hbi
  have hInt : IntegrableOn (fun τ : ℝ =>
      cfc (fun s : ℝ => Real.exp (-(ε * τ)) * (Real.sin (τ * (2 * π * s)) / τ)) D) (Ioi 0) :=
    integrableOn_cfc measurableSet_Ioi _ _ D hcont hbd hbi
  simp only [integral_exp_mul_sin_div hε] at hint
  rw [← hL, hint, ← L.integral_comp_comm hInt, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have h2 : cfc (fun s : ℝ => Real.exp (-(ε * τ)) * (Real.sin (τ * (2 * π * s)) / τ)) D =
      (Real.exp (-(ε * τ)) / τ) • cfc (fun s : ℝ => Real.sin (τ * (2 * π * s))) D := by
    rw [← cfc_smul ..]
    refine cfc_congr fun s _ => ?_
    simp only [smul_eq_mul]; ring
  rw [h2, map_smul, hL, re_inner_sin_cfc hD, smul_eq_mul]
  ring

/-- `⟨v, negProj D v⟩ = lim ½‖v‖² + π⁻¹ ∫₀^∞ e^{-t/(m+1)} Im⟨v, U_D(t) v⟩ dt/t`. -/
theorem tendsto_re_inner_negProj {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (v : H) :
    Tendsto (fun m : ℕ => 1 / 2 * ‖v‖ ^ 2 + 1 / π *
      ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / ((m : ℝ) + 1) * t)) * ((⟪v, evol D t v⟫_ℂ).im / t))
        atTop (𝓝 (⟪v, negProj D v⟫_ℂ).re) := by
  have h1 := (Complex.continuous_re.tendsto _).comp
    (((innerSL ℂ v).continuous.tendsto _).comp (tendsto_negProj hD v))
  refine h1.congr fun m => ?_
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h2 := re_inner_arctan_cfc hD hm v
  have e4 : ∀ (r : ℝ) (w : H), (⟪v, r • w⟫_ℂ).re = r * (⟪v, w⟫_ℂ).re := fun r w => by
    rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  simp only [Function.comp, innerSL_apply_apply, inner_sub_right, Complex.sub_re, e4]
  have e5 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [arctanOp, h2, e5]
  ring

/-- `⟨v, negProj D v⟩` depends only on `‖v‖` and on the function `t ↦ Im⟨v, U_D(t) v⟩`. -/
theorem re_inner_negProj_congr {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {D' : H' →L[ℂ] H'}
    (hD' : IsSelfAdjoint D') {v : H} {v' : H'} (hn : ‖v‖ = ‖v'‖)
    (h : ∀ t : ℝ, (⟪v, evol D t v⟫_ℂ).im = (⟪v', evol D' t v'⟫_ℂ).im) :
    (⟪v, negProj D v⟫_ℂ).re = (⟪v', negProj D' v'⟫_ℂ).re := by
  refine tendsto_nhds_unique (tendsto_re_inner_negProj hD v)
    ((tendsto_re_inner_negProj hD' v').congr fun m => ?_)
  simp only [hn, h]

/-- **G2 (b), the difference of two projections as a time integral.** -/
theorem re_inner_negProj_sub {D D' : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D')
    (v : H)
    (hi : IntegrableOn (fun t : ℝ => (⟪v, (evol D t - evol D' t) v⟫_ℂ).im / t) (Ioi 0)) :
    (⟪v, negProj D v⟫_ℂ).re - (⟪v, negProj D' v⟫_ℂ).re =
      1 / π * ∫ t in Ioi (0 : ℝ), (⟪v, (evol D t - evol D' t) v⟫_ℂ).im / t := by
  set f : ℝ → ℝ := fun τ => (⟪v, (evol D τ - evol D' τ) v⟫_ℂ).im / τ with hf
  have hlim : Tendsto (fun m : ℕ => ∫ τ in Ioi (0 : ℝ),
      Real.exp (-(1 / ((m : ℝ) + 1) * τ)) * f τ) atTop (𝓝 (∫ τ in Ioi (0 : ℝ), f τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ => ‖f τ‖) (fun m => ?_) hi.norm
      (fun m => ?_) ?_
    · exact (by fun_prop : Measurable fun τ : ℝ =>
        Real.exp (-(1 / ((m : ℝ) + 1) * τ))).aestronglyMeasurable.mul hi.1
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ hτ => ?_)
      have hτ0 : 0 < τ := hτ
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ 1 / ((m : ℝ) + 1) * τ := by positivity
      linarith
    · refine .of_forall fun τ => ?_
      have : Tendsto (fun m : ℕ => Real.exp (-(1 / ((m : ℝ) + 1) * τ)) * f τ) atTop
          (𝓝 (Real.exp (-(0 * τ)) * f τ)) :=
        (((Real.continuous_exp.tendsto _).comp
          ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const τ).neg))).mul_const _
      simpa using this
  refine tendsto_nhds_unique ((tendsto_re_inner_negProj hD v).sub
    (tendsto_re_inner_negProj hD' v)) ((hlim.const_mul (1 / π)).congr fun m => ?_)
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have e3 : ∫ τ in Ioi (0 : ℝ), Real.exp (-(1 / ((m : ℝ) + 1) * τ)) * f τ =
      (∫ τ in Ioi (0 : ℝ), Real.exp (-(1 / ((m : ℝ) + 1) * τ)) * ((⟪v, evol D τ v⟫_ℂ).im / τ)) -
        ∫ τ in Ioi (0 : ℝ),
          Real.exp (-(1 / ((m : ℝ) + 1) * τ)) * ((⟪v, evol D' τ v⟫_ℂ).im / τ) := by
    rw [← integral_sub (integrableOn_exp_mul_im_inner_evol hD hm v)
      (integrableOn_exp_mul_im_inner_evol hD' hm v)]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    simp only [hf, FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_im]; ring
  rw [e3]
  ring

end Abstract

/-! ## Definition U1 and Lemmas U2, U3 -/

section Patch

open FourierTransform

variable {d : ℕ}

/-- **Definition U1**: `negProj (D_u)` for the patch operator `D_u` in the direction `n`, with the
frequency `Λ = fermiLam d`.  This is the projection onto the negative part of `D_u` plus one half of
the projection onto the kernel of `D_u`. -/
def patchG (n : Pos d) (u : Pos d → ℝ) : L2C d →L[ℂ] L2C d :=
  negProj (patchD (fermiLam d) n u)

/-- `h(ξ) = (|ξ|² - Λ²)/Λ`. -/
def levelH (d : ℕ) (ξ : Pos d) : ℝ := (‖ξ‖ ^ 2 - fermiLam d ^ 2) / fermiLam d

/-- `F_φ(u)(x) = Re ⟨φ^x, negProj (D_u) φ^x⟩`, where `φ^x` has the transform `e(-x·ξ) φ(ξ)` and
`negProj` is the projection onto the negative part plus one half of the projection onto the
kernel. -/
def respF (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (x : Pos d) : ℝ :=
  (⟪shift x (checkLp φ), patchG n u (shift x (checkLp φ))⟫_ℂ).re

theorem patchG_nonneg (n : Pos d) (u : Pos d → ℝ) : 0 ≤ patchG n u := negProj_nonneg _

theorem patchG_le_one (n : Pos d) (u : Pos d → ℝ) : patchG n u ≤ 1 := negProj_le_one _

theorem measurable_levelH : Measurable (levelH d) := by unfold levelH; fun_prop

theorem levelH_neg (ξ : Pos d) : levelH d (-ξ) = levelH d ξ := by simp [levelH]

/-- `‖φ^x‖² = ∫ |φ|²`. -/
theorem norm_checkLp_sq (φ : 𝓢(Pos d, ℂ)) : ‖checkLp φ‖ ^ 2 = ∫ ξ, ‖φ ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourier_checkLp_ae φ] with ξ hξ
  rw [hξ]

theorem respF_nonneg (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (x : Pos d) :
    0 ≤ respF n φ u x := re_inner_negProj_nonneg _ _

theorem respF_le (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (x : Pos d) :
    respF n φ u x ≤ ‖checkLp φ‖ ^ 2 := by
  refine (re_inner_negProj_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]

theorem continuous_respF (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) :
    Continuous (respF n φ u) := by
  have h := continuous_shift (checkLp φ)
  exact Complex.continuous_re.comp (h.inner ((patchG n u).continuous.comp h))

/-- Changes of `u` on a null set do not change `F_φ(u)`. -/
theorem respF_congr (n : Pos d) (φ : 𝓢(Pos d, ℂ)) {u u' : Pos d → ℝ} (h : u =ᵐ[volume] u')
    (x : Pos d) : respF n φ u x = respF n φ u' x := by
  have h1 : mulFn (K := ℂ) (fun x => (u x : ℂ)) = mulFn fun x => (u' x : ℂ) := by
    have h2 : (fun x => (u x : ℂ)) =ᵐ[volume] fun x => (u' x : ℂ) := by
      filter_upwards [h] with x hx
      rw [hx]
    by_cases hm : MemLp (fun x => (u x : ℂ)) ∞ (volume : Measure (Pos d))
    · refine ContinuousLinearMap.ext fun f => Lp.ext ?_
      filter_upwards [mulFn_ae hm f, mulFn_ae ((memLp_congr_ae h2).1 hm) f, h2] with x a b c
      rw [a, b, c]
    · rw [mulFn, mulFn, dite_eq_right hm, dite_eq_right (mt (memLp_congr_ae h2).2 hm)]
  simp only [respF, patchG, patchD, patchOp, h1]

/-- The numbers `Im ⟨φ^x, U_s(t) φ^x⟩` for a constant potential `s`. -/
theorem im_inner_evol_patchD_const {n : Pos d} {φ : 𝓢(Pos d, ℂ)}
    (hφ : IsPatchSymbol (fermiLam d) n φ) (s : ℝ) (x : Pos d) (t : ℝ) :
    (⟪shift x (checkLp φ), evol (patchD (fermiLam d) n fun _ => s) t (shift x (checkLp φ))⟫_ℂ).im =
      -∫ ξ, ‖φ ξ‖ ^ 2 * Real.sin (t * (2 * π * (patchTheta (fermiLam d) n ξ - s))) := by
  have hf : ∀ᵐ ξ, ξ ∉ Metric.closedBall (fermiLam d • n) 1 →
      (𝓕 (shift x (checkLp φ)) : L2C d) ξ = 0 := by
    refine fourier_shift_checkLp_eq_zero (fun ξ hξ => hφ.eq_zero ξ ?_) x
    rw [mem_closedBall_iff_norm, not_le] at hξ
    exact hξ.le
  have hmt := measurable_patchTheta (fermiLam d) n
  have hm := memLp_top_fourierChar (m := fun ξ => -(t * (patchTheta (fermiLam d) n ξ - s)))
    (by fun_prop)
  have hi := integrable_mul_inner hm (𝓕 (shift x (checkLp φ)) : L2C d)
    (𝓕 (shift x (checkLp φ)) : L2C d)
  rw [evol_patchD_const_apply hf, inner_fourierMul hm]
  have h1 := integral_im hi
  simp only [RCLike.im_eq_complex_im] at h1
  rw [← h1, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [fourier_shift_ae x (checkLp φ), fourier_checkLp_ae φ] with ξ h2 h3
  have h4 : ⟪(𝓕 (shift x (checkLp φ)) : L2C d) ξ, (𝓕 (shift x (checkLp φ)) : L2C d) ξ⟫_ℂ =
      ((‖φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, h2, h3, norm_smul, Circle.norm_coe, one_mul]
    push_cast
    rfl
  have h5 : (Real.fourierChar (-(t * (patchTheta (fermiLam d) n ξ - s))) : ℂ).im =
      -Real.sin (t * (2 * π * (patchTheta (fermiLam d) n ξ - s))) := by
    rw [Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]
    congr 1
    ring
  rw [h4, Complex.im_mul_ofReal, h5]
  ring

/-- Fubini for the regularized time integral: `∫₀^∞ e^{-εt} ∫ F sin(2πt w) dt/t =
∫ F arctan(2πw/ε)`, for integrable `F` and bounded `w`. -/
theorem integral_exp_mul_integral_sin {F w : Pos d → ℝ} (hF : Integrable F) (hw : Measurable w)
    {B : ℝ} (hB : ∀ ξ, |w ξ| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * ((∫ ξ, F ξ * Real.sin (t * (2 * π * w ξ))) / t) =
      ∫ ξ, F ξ * Real.arctan (2 * π * w ξ / ε) := by
  have hint : Integrable (Function.uncurry fun (t : ℝ) (ξ : Pos d) =>
      F ξ * (Real.exp (-(ε * t)) * (Real.sin (t * (2 * π * w ξ)) / t)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (((integrableOn_exp_decay hε).const_mul (2 * π * B)).mul_prod hF.norm).mono' ?_ ?_
    · refine (hF.1.comp_snd).mul (Measurable.aestronglyMeasurable ?_)
      fun_prop
    · have h0 : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Pos d))),
          z.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h0] with z hz
      rw [Function.uncurry, norm_mul, mul_comm]
      gcongr
      refine (norm_exp_mul_sin_le ε hz).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr
      exact hB _
  calc _ = ∫ t in Ioi (0 : ℝ), ∫ ξ,
        F ξ * (Real.exp (-(ε * t)) * (Real.sin (t * (2 * π * w ξ)) / t)) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        rw [div_eq_mul_inv, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        simp only
        ring
    _ = _ := by
        rw [integral_integral_swap hint]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        simp only
        rw [integral_const_mul, integral_exp_mul_sin_div hε]

theorem abs_stepFun_le (ε s : ℝ) : |stepFun ε s| ≤ 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (2 * π * s / ε)
  have h2 := Real.arctan_lt_pi_div_two (2 * π * s / ε)
  have h3 : Real.arctan (2 * π * s / ε) / π ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have h4 : -(1 / 2) ≤ Real.arctan (2 * π * s / ε) / π := by
    rw [le_div_iff₀ Real.pi_pos]; linarith
  rw [stepFun, abs_le]
  constructor <;> linarith

/-- The regularized step tends to the indicator function of `s < 0`, for `s ≠ 0`. -/
theorem tendsto_stepFun {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun m : ℕ => stepFun (1 / ((m : ℝ) + 1)) s) atTop (𝓝 (if s < 0 then 1 else 0)) := by
  have hN : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e : ∀ m : ℕ, stepFun (1 / ((m : ℝ) + 1)) s =
      1 / 2 - Real.arctan (2 * π * s * ((m : ℝ) + 1)) / π := fun m => by
    rw [stepFun, div_div_eq_mul_div, div_one]
  simp_rw [e]
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hs with h | h
  · have h1 : 2 * π * s < 0 := mul_neg_of_pos_of_neg (by positivity) h
    have h2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (hN.const_mul_atTop_of_neg h1)).div_const π
    have h3 := h2.const_sub (1 / 2)
    rw [ite_eq_left h]
    have h4 : 1 / 2 - -(π / 2) / π = 1 := by
      field_simp
      norm_num
    rw [h4] at h3
    exact h3
  · have h1 : 0 < 2 * π * s := by positivity
    have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (hN.const_mul_atTop h1)).div_const π
    have h3 := h2.const_sub (1 / 2)
    rw [ite_eq_right h.not_gt]
    have h4 : 1 / 2 - π / 2 / π = 0 := by
      field_simp
      norm_num
    rw [h4] at h3
    exact h3

/-- The sphere `h = s` is a null set in dimension at least one. -/
theorem ae_levelH_ne [Nontrivial (Pos d)] (s : ℝ) : ∀ᵐ ξ : Pos d, levelH d ξ ≠ s := by
  have h0 : volume (Metric.sphere (0 : Pos d) √(fermiLam d * s + fermiLam d ^ 2)) = 0 :=
    Measure.addHaar_sphere _ _ _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ξ hξ h
  refine hξ ?_
  have hL := (fermiLam_pos d).ne'
  have h2 : ‖ξ‖ ^ 2 = fermiLam d * s + fermiLam d ^ 2 := by
    rw [← h, levelH]
    field_simp
    ring
  rw [mem_sphere_zero_iff_norm, ← h2, Real.sqrt_sq (norm_nonneg _)]

/-- `θ_n = h` on `|ξ - Λ n| ≤ 1`. -/
theorem patchTheta_eq_levelH {n : Pos d} (hn : ‖n‖ = 1) {ξ : Pos d}
    (h : ‖ξ - fermiLam d • n‖ ≤ 1) : patchTheta (fermiLam d) n ξ = levelH d ξ := by
  rw [levelH, ← mul_patchTheta (fermiLam_pos d).ne' hn h, mul_div_cancel_left₀ _
    (fermiLam_pos d).ne']

/-- **Lemma U2, the constant case**: `F_φ(s)(x) = ∫ φ² 1_{h < s}` for every real constant `s`.

Proof: `⟨φ^x, U(t) φ^x⟩ = ∫ φ² exp(-2πit(h-s))`, so `Im = -∫ φ² sin(2πt(h-s))`; then
`integral_exp_mul_sin_div`, Fubini and dominated convergence in `tendsto_re_inner_negProj`; the
sphere `h = s` is a null set. -/
theorem respF_const {n : Pos d} (hn : ‖n‖ = 1) {φ : 𝓢(Pos d, ℂ)}
    (hφ : IsPatchSymbol (fermiLam d) n φ) (s : ℝ) (x : Pos d) :
    respF n φ (fun _ => s) x = ∫ ξ in {ξ | levelH d ξ < s}, ‖φ ξ‖ ^ 2 := by
  have hnt : Nontrivial (Pos d) := ⟨n, 0, fun h => by simp [h] at hn⟩
  have hF : Integrable fun ξ => ‖φ ξ‖ ^ 2 :=
    (φ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have hmt := measurable_patchTheta (fermiLam d) n
  have hw : Measurable fun ξ => patchTheta (fermiLam d) n ξ - s := hmt.sub_const s
  have hB : ∀ ξ, |patchTheta (fermiLam d) n ξ - s| ≤ 8 + |s| := fun ξ =>
    (abs_sub _ _).trans (by gcongr; exact abs_patchTheta_le (one_le_fermiLam d) hn ξ)
  have hsm : ∀ ε : ℝ, Measurable fun ξ => stepFun ε (patchTheta (fermiLam d) n ξ - s) := by
    intro ε
    unfold stepFun
    fun_prop
  have hset : MeasurableSet {ξ | levelH d ξ < s} := measurable_levelH measurableSet_Iio
  refine tendsto_nhds_unique (tendsto_re_inner_negProj (isSelfAdjoint_patchD _ n _) _) ?_
  have hseq : ∀ m : ℕ, 1 / 2 * ‖shift x (checkLp φ)‖ ^ 2 + 1 / π * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(1 / ((m : ℝ) + 1) * t)) * ((⟪shift x (checkLp φ),
        evol (patchD (fermiLam d) n fun _ => s) t (shift x (checkLp φ))⟫_ℂ).im / t) =
      ∫ ξ, ‖φ ξ‖ ^ 2 * stepFun (1 / ((m : ℝ) + 1)) (patchTheta (fermiLam d) n ξ - s) := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 := integral_exp_mul_integral_sin hF hw hB hm
    have hA : Integrable fun ξ => ‖φ ξ‖ ^ 2 *
        Real.arctan (2 * π * (patchTheta (fermiLam d) n ξ - s) / (1 / ((m : ℝ) + 1))) := by
      refine hF.mul_bdd (c := π / 2) (by fun_prop : Measurable _).aestronglyMeasurable
        (.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    simp_rw [im_inner_evol_patchD_const hφ, neg_div, mul_neg]
    rw [integral_neg, h1, LinearIsometryEquiv.norm_map, norm_checkLp_sq, mul_neg,
      ← integral_const_mul, ← integral_const_mul, ← sub_eq_add_neg,
      ← integral_sub (hF.const_mul _) (hA.const_mul _)]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [stepFun]
    ring
  simp_rw [hseq]
  rw [← integral_indicator hset]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖φ ξ‖ ^ 2)
    (fun m => hF.1.mul (hsm _).aestronglyMeasurable) hF (fun m => .of_forall fun ξ => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖φ ξ‖)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_stepFun_le _ _)
  · filter_upwards [ae_levelH_ne s] with ξ hξ
    by_cases h : ‖ξ - fermiLam d • n‖ ≤ 1
    · rw [patchTheta_eq_levelH hn h]
      have h1 := (tendsto_stepFun (sub_ne_zero.2 hξ)).const_mul (‖φ ξ‖ ^ 2)
      convert h1 using 2
      simp [Set.indicator_apply, sub_neg]
    · have h0 : φ ξ = 0 := hφ.eq_zero ξ (not_le.1 h).le
      simp [Set.indicator_apply, h0]

/-- **Lemma U3, translations**: `F_φ(u)(x + a) = F_φ(u(· + a))(x)`.

Proof: `re_inner_negProj_congr` with `shift_evol_patchD` and unitarity of `shift`. -/
theorem respF_shift (n : Pos d) (φ : 𝓢(Pos d, ℂ)) {u : Pos d → ℝ} (hu : Measurable u) {b : ℝ}
    (hub : ∀ x, |u x| ≤ b) (a x : Pos d) :
    respF n φ u (x + a) = respF n φ (fun y => u (y + a)) x := by
  refine re_inner_negProj_congr (isSelfAdjoint_patchD _ n u) (isSelfAdjoint_patchD _ n _)
    (by simp only [LinearIsometryEquiv.norm_map]) fun t => ?_
  have h1 : shift (x + a) (checkLp φ) = shift a (shift x (checkLp φ)) := by
    rw [shift_shift, add_comm]
  have h2 := shift_evol_patchD (fermiLam d) n (u := fun y => u (y + a)) (hu.comp (by fun_prop))
    (fun y => hub _) a t (shift x (checkLp φ))
  simp only [sub_add_cancel] at h2
  rw [h1, ← h2, LinearIsometryEquiv.inner_map_map]

end Patch

end Kinetic

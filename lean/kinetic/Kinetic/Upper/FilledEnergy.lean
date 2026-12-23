/-
Kinetic energy at prescribed density: the energy of the filled modes.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Filled

/-!
# The energy of the corrected modes (`notes/proof/UPPER.md`, Lemma U15)

`lintegral_filled_energy_le`: for a weight `w` with values in `[0,1]`, `w ∈ L¹`, and the step
`t e_l`, the weighted difference quotients of `seaF` and `fillF z` are at most
`4π² t² ∫ w ∫ ω ξ_l² dξ` plus `4π² t² Λ² r_A` times
`2 A_z + A_w + 2 ‖z‖² + 2 |∫ w z|`.

This is U15 of UPPER.md with `(A_w^{1/2} + A_z^{1/2}) ‖z‖` replaced by the larger
`A_w + A_z + ‖z‖²`, so that no square root occurs in `[0,∞]`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-- The step `t e_l`. -/
abbrev stepVec (d : ℕ) (t : ℝ) (l : Fin d) : Pos d := t • EuclideanSpace.single l 1

theorem norm_stepVec {t : ℝ} (ht : 0 ≤ t) (l : Fin d) : ‖stepVec d t l‖ = t := by
  rw [stepVec, norm_smul, Real.norm_of_nonneg ht]
  simp

theorem enorm_stepVec (t : ℝ) (l : Fin d) : ‖stepVec d t l‖ₑ = ‖t‖ₑ := by
  rw [stepVec, eNorm_smul, ← ofReal_norm (EuclideanSpace.single l (1 : ℝ))]
  simp

theorem inner_stepVec (t : ℝ) (l : Fin d) (ξ : Pos d) : inner ℝ (stepVec d t l) ξ = t * ξ l := by
  rw [stepVec, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

/-- `‖f^{x+v} - f^x‖² = ∫ |e(-v·ξ) - 1|² |f̂|²`. -/
theorem FilledEnergy.norm_shift_add_sub_sq (f : L2C d) (x v : Pos d) :
    ‖shift (x + v) f - shift x f‖ ^ 2 =
      ∫ ξ, ‖(Real.fourierChar (-inner ℝ v ξ) : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : L2C d) ξ‖ ^ 2 := by
  have h1 : shift (x + v) f - shift x f = shift x (shift v f - f) := by
    rw [map_sub, shift_shift]
  rw [h1, LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq, FourierTransform.fourier_sub,
    norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (𝓕 (shift v f) : L2C d) (𝓕 f), fourier_shift_ae v f] with ξ h2 h3
  rw [h2, Pi.sub_apply, h3, ← mul_pow, ← norm_mul, sub_mul, one_mul, smul_eq_mul]

theorem FilledEnergy.memLp_ofReal_sqrt {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmi : Integrable m) : MemLp (fun ξ => ((√(m ξ) : ℝ) : ℂ)) 2 (volume : Measure (Pos d)) := by
  have h1 : Measurable fun ξ => ((√(m ξ) : ℝ) : ℂ) := Complex.measurable_ofReal.comp hm.sqrt
  refine (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).2 ?_
  refine hmi.congr (.of_forall fun ξ => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm0 ξ)]

/-- The difference quotient of a filled mode: for `0 ≤ m`, `m ∈ L¹`,
`‖Δ (√m)ˇ^x‖² = ∫ m |e(-t ξ_l) - 1|²`, at every `x`. -/
theorem norm_sub_symLp_shift_sq {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmi : Integrable m) (t : ℝ) (l : Fin d) (x : Pos d) :
    ‖shift (x + stepVec d t l) (symLp fun ξ => ((√(m ξ) : ℝ) : ℂ)) -
      shift x (symLp fun ξ => ((√(m ξ) : ℝ) : ℂ))‖ ^ 2 =
        ∫ ξ, m ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 := by
  rw [FilledEnergy.norm_shift_add_sub_sq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_symLp_ae (FilledEnergy.memLp_ofReal_sqrt hm hm0 hmi)] with ξ h1
  rw [h1, inner_stepVec, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm0 ξ),
    mul_comm]

/-- For the family `ϑ₁` and for `ω` in general: `‖Δ (√m)ˇ^x‖² ≤ 4π² t² ∫ m ξ_l²`, if the right side
converges. -/
theorem norm_sub_symLp_shift_sq_le {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmi : Integrable m) (t : ℝ) (l : Fin d) (hml : Integrable fun ξ => m ξ * ξ l ^ 2)
    (x : Pos d) :
    ‖shift (x + stepVec d t l) (symLp fun ξ => ((√(m ξ) : ℝ) : ℂ)) -
      shift x (symLp fun ξ => ((√(m ξ) : ℝ) : ℂ))‖ ^ 2 ≤
        4 * π ^ 2 * t ^ 2 * ∫ ξ, m ξ * ξ l ^ 2 := by
  rw [norm_sub_symLp_shift_sq hm hm0 hmi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (hm0 ξ) (sq_nonneg _))
    (hml.const_mul _) (.of_forall fun ξ => ?_)
  have h1 := norm_fourierChar_sub_one_le (-(t * ξ l))
  have h2 : ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 ≤ (2 * π * |-(t * ξ l)|) ^ 2 := by
    gcongr
  have h3 : (2 * π * |-(t * ξ l)|) ^ 2 = 4 * π ^ 2 * t ^ 2 * ξ l ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [h3] at h2
  calc m ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 ≤
        m ξ * (4 * π ^ 2 * t ^ 2 * ξ l ^ 2) := mul_le_mul_of_nonneg_left h2 (hm0 ξ)
    _ = 4 * π ^ 2 * t ^ 2 * (m ξ * ξ l ^ 2) := by ring

/-- `κ_t = ∫_A |e(-t ξ_l) - 1|² dξ`. -/
def kappaA (d : ℕ) (t : ℝ) (l : Fin d) : ℝ :=
  ∫ ξ in setA d, ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2

/-- `γ_t = ∫_A (1 - e(t ξ_l)) dξ`. -/
def gammaA (d : ℕ) (t : ℝ) (l : Fin d) : ℂ :=
  ∫ ξ in setA d, (1 - (Real.fourierChar (t * ξ l) : ℂ))

theorem kappaA_nonneg (d : ℕ) (t : ℝ) (l : Fin d) : 0 ≤ kappaA d t l :=
  integral_nonneg fun _ => sq_nonneg _

theorem FilledEnergy.abs_coord_le_of_mem_setA (hd : 1 ≤ d) (l : Fin d) {ξ : Pos d}
    (hξ : ξ ∈ setA d) :
    |ξ l| ≤ fermiLam d :=
  (PiLp.norm_apply_le ξ l).trans (mem_setA_props hd hξ).1

theorem FilledEnergy.measurable_coord_char (c : ℝ) (l : Fin d) :
    Measurable fun ξ : Pos d => (Real.fourierChar (c * ξ l) : ℂ) := by
  have h : Continuous fun ξ : Pos d => (Real.fourierChar (c * ξ l) : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  exact h.measurable

theorem FilledEnergy.integrableOn_setA_of_bound {F : Type*} [NormedAddCommGroup F] {g : Pos d → F}
    (hg : AEStronglyMeasurable g) {C : ℝ} (hC : ∀ ξ, ‖g ξ‖ ≤ C) : IntegrableOn g (setA d) :=
  Measure.integrableOn_of_bounded (volume_setA_ne_top d) hg (.of_forall hC)

theorem FilledEnergy.norm_char_sub_one_le_two (r : ℝ) : ‖(Real.fourierChar r : ℂ) - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)

/-- `κ_t ≤ 4π² t² Λ² r_A`, because `|ξ| ≤ Λ` on `A`. -/
theorem kappaA_le (hd : 1 ≤ d) (t : ℝ) (l : Fin d) :
    kappaA d t l ≤ 4 * π ^ 2 * t ^ 2 * fermiLam d ^ 2 * volA d := by
  have h1 : ∀ ξ ∈ setA d, ‖‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2‖ ≤
      4 * π ^ 2 * t ^ 2 * fermiLam d ^ 2 := fun ξ hξ => by
    have h2 := norm_fourierChar_sub_one_le (-(t * ξ l))
    have h3 := FilledEnergy.abs_coord_le_of_mem_setA hd l hξ
    rw [norm_pow, norm_norm]
    calc ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 ≤ (2 * π * |-(t * ξ l)|) ^ 2 := by gcongr
      _ = 4 * π ^ 2 * t ^ 2 * |ξ l| ^ 2 := by rw [mul_pow, sq_abs, sq_abs]; ring
      _ ≤ _ := by gcongr
  exact (le_abs_self _).trans
    (norm_setIntegral_le_of_norm_le_const (volume_setA_ne_top d).lt_top h1)

/-- `|γ_t| ≤ 2π |t| Λ r_A`. -/
theorem norm_gammaA_le (hd : 1 ≤ d) (t : ℝ) (l : Fin d) :
    ‖gammaA d t l‖ ≤ 2 * π * |t| * fermiLam d * volA d := by
  refine norm_setIntegral_le_of_norm_le_const (volume_setA_ne_top d).lt_top fun ξ hξ => ?_
  have h2 := norm_fourierChar_sub_one_le (t * ξ l)
  have h3 := FilledEnergy.abs_coord_le_of_mem_setA hd l hξ
  rw [norm_sub_rev]
  calc _ ≤ 2 * π * |t * ξ l| := h2
    _ = 2 * π * |t| * |ξ l| := by rw [abs_mul]; ring
    _ ≤ _ := by gcongr

/-- `‖a_A^{x+te_l} - a_A^x‖² = κ_t`. -/
theorem norm_modeA_diff_sq (t : ℝ) (l : Fin d) (x : Pos d) :
    ‖shift (x + stepVec d t l) (modeA d) - shift x (modeA d)‖ ^ 2 = kappaA d t l := by
  rw [FilledEnergy.norm_shift_add_sub_sq, kappaA, ← integral_indicator (measurableSet_setA d)]
  refine integral_congr_ae ?_
  filter_upwards [fourier_modeA_ae d] with ξ h1
  rw [h1, inner_stepVec]
  by_cases h : ξ ∈ setA d <;> simp [h]

/-- `⟨a_A^{x+te_l}, a_A^{x+te_l} - a_A^x⟩ = γ_t`. -/
theorem inner_modeA_diff (t : ℝ) (l : Fin d) (x : Pos d) :
    ⟪shift (x + stepVec d t l) (modeA d),
      shift (x + stepVec d t l) (modeA d) - shift x (modeA d)⟫_ℂ = gammaA d t l := by
  have h1 : IntegrableOn (fun ξ : Pos d => (Real.fourierChar (t * ξ l) : ℂ)) (setA d) :=
    FilledEnergy.integrableOn_setA_of_bound
      (FilledEnergy.measurable_coord_char t l).aestronglyMeasurable (C := 1)
      fun ξ => (Circle.norm_coe _).le
  rw [inner_sub_right, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map,
    inner_shift_shift_eq_integral, gammaA,
    integral_sub (integrableOn_const (volume_setA_ne_top d)) h1]
  congr 1
  · have h3 : ((‖modeA d‖ : ℝ) : ℂ) ^ 2 = (volA d : ℂ) := by
      rw [← Complex.ofReal_pow, norm_modeA_sq]
    rw [setIntegral_const]
    refine h3.trans ?_
    simp [volA]
  · rw [← integral_indicator (measurableSet_setA d)]
    refine integral_congr_ae ?_
    filter_upwards [fourier_modeA_ae d] with ξ h2
    rw [h2, add_sub_cancel_left, inner_stepVec]
    by_cases h : ξ ∈ setA d <;> simp [h]

variable {z : Pos d → ℂ}

/-- U15, the pointwise estimate of the last component: with `Δz = z(x+te_l) - z(x)`
`‖Δ 𝖥_*(x)‖² ≤ r_A |Δz|² + κ_t |1+z(x)|² + 2 Re (γ_t Δz (1 + conj z(x)))`.

Proof: `Δ𝖥_* = Θ (conj(Δz) a_A^{x'} + (1 + conj z(x)) (a_A^{x'} - a_A^x))`, `‖Θ‖ ≤ 1`
(`norm_thetaOp_le`), and the scalar products of `a_A^{x'}`, `a_A^x` by Plancherel. -/
theorem norm_sub_fillF_sq_le (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) (t : ℝ) (l : Fin d)
    (x : Pos d) :
    ‖fillF z (x + stepVec d t l) - fillF z x‖ ^ 2 ≤
      volA d * ‖z (x + stepVec d t l) - z x‖ ^ 2 + kappaA d t l * ‖1 + z x‖ ^ 2 +
        2 * (gammaA d t l * ((z (x + stepVec d t l) - z x) * (1 + conj (z x)))).re := by
  set x' := x + stepVec d t l
  set a' := shift x' (modeA d) with ha'
  set a := shift x (modeA d) with ha
  have h1 : fillF z x' - fillF z x =
      thetaOp z (conj (z x' - z x) • a' + (1 + conj (z x)) • (a' - a)) := by
    rw [fillF, fillF, ← ha', ← ha]
    simp only [map_add, map_sub, map_smul]
    module
  have h2 : ‖a'‖ ^ 2 = volA d := by rw [ha', LinearIsometryEquiv.norm_map, norm_modeA_sq]
  have h3 : ‖a' - a‖ ^ 2 = kappaA d t l := norm_modeA_diff_sq t l x
  have h4 : ⟪a', a' - a⟫_ℂ = gammaA d t l := inner_modeA_diff t l x
  have h5 : ‖1 + conj (z x)‖ = ‖1 + z x‖ := by
    rw [← Complex.norm_conj (1 + z x), map_add, map_one]
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_thetaOp_le hz hzb _) 2).trans (le_of_eq ?_)
  rw [@norm_add_sq ℂ, norm_smul, norm_smul, mul_pow, mul_pow, h2, h3, h5, Complex.norm_conj,
    inner_smul_left, inner_smul_right, h4, Complex.conj_conj, RCLike.re_eq_complex_re,
    show (z x' - z x) * ((1 + conj (z x)) * gammaA d t l) =
      gammaA d t l * ((z x' - z x) * (1 + conj (z x))) by ring]
  ring

/-- `2 ∫ f g ≤ c (A + ∫ g²)` if `∫ f² ≤ c² A`. -/
theorem FilledEnergy.two_mul_lintegral_mul_le {f g : Pos d → ℝ≥0∞} (hf : AEMeasurable f)
    (hg : AEMeasurable g)
    {c A : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∫⁻ x, f x ^ 2 ≤ c ^ 2 * A) :
    2 * ∫⁻ x, f x * g x ≤ c * (A + ∫⁻ x, g x ^ 2) := by
  rcases eq_or_ne c 0 with rfl | h0
  · have h1 : ∫⁻ x, f x ^ 2 = 0 := by simpa using h
    rw [lintegral_eq_zero_iff' (hf.pow_const 2)] at h1
    have h2 : ∫⁻ x, f x * g x = 0 := by
      rw [lintegral_eq_zero_iff' (f := fun x => f x * g x) (hf.mul hg)]
      filter_upwards [h1] with x hx
      have : f x = 0 := by simpa using hx
      simp [this]
    simp [h2]
  have key : ∀ a b : ℝ≥0∞, 2 * (a * b) ≤ c⁻¹ * a ^ 2 + c * b ^ 2 := fun a b => by
    have h1 := mul_le_mul_right (ennreal_two_mul_le a (c * b)) c⁻¹
    calc 2 * (a * b) = c⁻¹ * c * (2 * (a * b)) := by rw [ENNReal.inv_mul_cancel h0 hc, one_mul]
      _ = c⁻¹ * (2 * (a * (c * b))) := by ring
      _ ≤ c⁻¹ * (a ^ 2 + (c * b) ^ 2) := h1
      _ = c⁻¹ * a ^ 2 + c⁻¹ * c * (c * b ^ 2) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel h0 hc, one_mul]
  rw [← lintegral_const_mul'' (f := fun x => f x * g x) _ (hf.mul hg)]
  calc _ ≤ ∫⁻ x, (c⁻¹ * f x ^ 2 + c * g x ^ 2) := lintegral_mono fun x => key _ _
    _ = c⁻¹ * (∫⁻ x, f x ^ 2) + c * ∫⁻ x, g x ^ 2 := by
        rw [lintegral_add_left' ((hf.pow_const 2).const_mul _),
          lintegral_const_mul'' _ (hf.pow_const 2), lintegral_const_mul'' _ (hg.pow_const 2)]
    _ ≤ c⁻¹ * (c ^ 2 * A) + c * ∫⁻ x, g x ^ 2 := by gcongr
    _ = c⁻¹ * c * (c * A) + c * ∫⁻ x, g x ^ 2 := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 hc, one_mul, mul_add]

theorem FilledEnergy.integrable_ofReal_mul_of_bound {w : Pos d → ℝ} (hwi : Integrable w)
    {g : Pos d → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable fun x => (w x : ℂ) * g x :=
  hwi.ofReal.mul_bdd hg.aestronglyMeasurable (.of_forall hC)

/-- `|∫ w Δz| ≤ |t| A_w^{1/2} ‖z‖`, in the form without square roots. -/
theorem enorm_integral_mul_diff_le {w : Pos d → ℝ} (hw : Measurable w) (hwi : Integrable w)
    (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) {Aw : ℝ≥0∞} (hAw : IsGradConst w Aw) (t : ℝ)
    (l : Fin d) :
    2 * ‖∫ x, (w x : ℂ) * (z (x + stepVec d t l) - z x)‖ₑ ≤
      ‖t‖ₑ * (Aw + ∫⁻ x, ‖z x‖ₑ ^ 2) := by
  set v := stepVec d t l with hv
  have hw' : Integrable fun x => w (x + -v) := hwi.comp_add_right _
  have hzv : Measurable fun x => z (x + v) := hz.comp (measurable_add_const v)
  have h1 : ∫ x, (w x : ℂ) * (z (x + v) - z x) = ∫ x, ((w (x + -v) - w x : ℝ) : ℂ) * z x := by
    have h2 := integral_add_right_eq_self (μ := volume) (fun x => (w (x + -v) : ℂ) * z x) v
    simp only [add_neg_cancel_right] at h2
    simp only [mul_sub, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (FilledEnergy.integrable_ofReal_mul_of_bound hwi hzv fun x => hzb _)
      (FilledEnergy.integrable_ofReal_mul_of_bound hwi hz hzb), h2,
      integral_sub (FilledEnergy.integrable_ofReal_mul_of_bound hw' hz hzb)
      (FilledEnergy.integrable_ofReal_mul_of_bound hwi hz hzb)]
  have h3 : ∫⁻ x, ‖w (x + -v) - w x‖ₑ ^ 2 ≤ ‖t‖ₑ ^ 2 * Aw := by
    have h4 := hAw (-v)
    rwa [eNorm_neg, hv, enorm_stepVec] at h4
  rw [h1]
  refine le_trans ?_ (FilledEnergy.two_mul_lintegral_mul_le
    (f := fun x => ‖w (x + -v) - w x‖ₑ) (g := fun x => ‖z x‖ₑ)
    ((hw.comp (measurable_add_const (-v))).sub hw).eNorm.aemeasurable hz.eNorm.aemeasurable
    eNorm_ne_top h3)
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [eNorm_mul, ← ofReal_norm (((w (x + -v) - w x : ℝ) : ℂ)), Complex.norm_real, ofReal_norm]

/-- `∫ (ω - 1_A) |e(-tξ_l) - 1|² + κ_t ≤ 4π² t² ∫ ω ξ_l²`. -/
theorem seaOm_add_kappaA_le (hd : 1 ≤ d) (t : ℝ) (l : Fin d) :
    (∫ ξ, seaOm d ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2) + kappaA d t l ≤
      4 * π ^ 2 * t ^ 2 * ∫ ξ : Pos d, famOm (theta2 d) ξ * ξ l ^ 2 := by
  have h := isThick_theta2 hd
  have hc : AEStronglyMeasurable
      (fun ξ : Pos d => ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2) := by
    have h1 := ((FilledEnergy.measurable_coord_char (-t) l).sub_const 1).norm.pow_const 2
    simp only [neg_mul] at h1
    exact h1.aestronglyMeasurable
  have hb : ∀ ξ : Pos d, ‖‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2‖ ≤ 2 ^ 2 := fun ξ => by
    rw [norm_pow, norm_norm]
    have := FilledEnergy.norm_char_sub_one_le_two (-(t * ξ l))
    gcongr
  have h1 : (∫ ξ, seaOm d ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2) + kappaA d t l =
      ∫ ξ : Pos d, famOm (theta2 d) ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 := by
    rw [kappaA, ← integral_indicator (measurableSet_setA d),
      ← integral_add ((integrable_seaOm hd).mul_bdd hc (.of_forall hb))
        ((integrable_indicator_iff (measurableSet_setA d)).2
          (FilledEnergy.integrableOn_setA_of_bound hc hb))]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    by_cases h2 : ξ ∈ setA d <;> simp [seaOm, h2, sub_mul]
  rw [h1, ← norm_sub_symLp_shift_sq (measurable_famOm h) (famOm_nonneg h)
    (integrable_famOm h) t l 0]
  exact norm_sub_symLp_shift_sq_le (measurable_famOm h) (famOm_nonneg h) (integrable_famOm h) t l
    (integrable_famOm_mul_sq h l) 0

/-- The integral of the pointwise bound against `w`, with real numbers `P`, `r`, `κ` and a complex
number `γ`. -/
theorem integral_filled_bound_le {w : Pos d → ℝ} (hwi : Integrable w)
    {δ : Pos d → ℂ} (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) (hδ : Measurable δ)
    (hδb : ∀ x, ‖δ x‖ ≤ 1) (P r : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {γ : ℂ} {Γ : ℝ} (hΓ : ‖γ‖ ≤ Γ) :
    let G := fun x => w x * (P + r * ‖δ x‖ ^ 2 + κ * (2 * (z x).re + ‖z x‖ ^ 2) +
      2 * (γ * (δ x * (1 + conj (z x)))).re)
    Integrable G ∧ ∫ x, G x ≤ P * (∫ x, w x) + r * (∫ x, w x * ‖δ x‖ ^ 2) +
      κ * (2 * ‖∫ x, (w x : ℂ) * z x‖ + ∫ x, w x * ‖z x‖ ^ 2) +
      Γ * (2 * ‖∫ x, (w x : ℂ) * δ x‖ + 2 * ‖∫ x, (w x : ℂ) * (δ x * conj (z x))‖) := by
  intro G
  have sq1 : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖‖c‖ ^ 2‖ ≤ 1 := fun c hc => by
    rw [norm_pow, norm_norm]
    exact pow_le_one₀ (norm_nonneg _) hc
  have hzc : Measurable fun x => conj (z x) := Complex.continuous_conj.measurable.comp hz
  have i1 : Integrable fun x => w x * ‖δ x‖ ^ 2 :=
    hwi.mul_bdd (hδ.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => sq1 _ (hδb x))
  have i2 : Integrable fun x => w x * ‖z x‖ ^ 2 :=
    hwi.mul_bdd (hz.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => sq1 _ (hzb x))
  have i3 := FilledEnergy.integrable_ofReal_mul_of_bound hwi hz hzb
  have i4 := FilledEnergy.integrable_ofReal_mul_of_bound hwi hδ hδb
  have i5 : Integrable fun x => (w x : ℂ) * (δ x * conj (z x)) :=
    FilledEnergy.integrable_ofReal_mul_of_bound hwi (hδ.mul hzc) (C := 1) fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hδb x)).trans (hzb x)
  have i6 : Integrable fun x => γ * ((w x : ℂ) * δ x + (w x : ℂ) * (δ x * conj (z x))) :=
    (i4.add i5).const_mul γ
  have e : G = fun x => P * w x + r * (w x * ‖δ x‖ ^ 2) +
      κ * (2 * ((w x : ℂ) * z x).re + w x * ‖z x‖ ^ 2) +
      2 * (γ * ((w x : ℂ) * δ x + (w x : ℂ) * (δ x * conj (z x)))).re := by
    funext x
    have e1 : γ * ((w x : ℂ) * δ x + (w x : ℂ) * (δ x * conj (z x))) =
        (w x : ℂ) * (γ * (δ x * (1 + conj (z x)))) := by ring
    simp only [G]
    rw [e1, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have j1 : Integrable fun x => P * w x + r * (w x * ‖δ x‖ ^ 2) :=
    (hwi.const_mul P).add (i1.const_mul r)
  have j2 : Integrable fun x => 2 * ((w x : ℂ) * z x).re := i3.re.const_mul 2
  have j3 : Integrable fun x => κ * (2 * ((w x : ℂ) * z x).re + w x * ‖z x‖ ^ 2) :=
    (j2.add i2).const_mul κ
  have j4 : Integrable fun x =>
      2 * (γ * ((w x : ℂ) * δ x + (w x : ℂ) * (δ x * conj (z x)))).re := i6.re.const_mul 2
  have r1 : ∫ x, ((w x : ℂ) * z x).re = (∫ x, (w x : ℂ) * z x).re := integral_re i3
  have r2 : ∫ x, (γ * ((w x : ℂ) * δ x + (w x : ℂ) * (δ x * conj (z x)))).re =
      (γ * ((∫ x, (w x : ℂ) * δ x) + ∫ x, (w x : ℂ) * (δ x * conj (z x)))).re := by
    rw [← integral_add i4 i5, ← integral_const_mul]
    exact integral_re i6
  refine ⟨by rw [e]; exact (j1.add j3).add j4, ?_⟩
  rw [e]
  beta_reduce
  rw [integral_add (f := fun x => _ + _) (j1.add j3) j4, integral_add j1 j3,
    integral_add (hwi.const_mul P) (i1.const_mul r)]
  simp only [integral_const_mul]
  rw [integral_add j2 i2, integral_const_mul, r1, r2]
  set Z := ∫ x, (w x : ℂ) * z x
  set Δ := ∫ x, (w x : ℂ) * δ x
  set E := ∫ x, (w x : ℂ) * (δ x * conj (z x))
  have b1 : Z.re ≤ ‖Z‖ := Complex.re_le_norm Z
  have b2 : (γ * (Δ + E)).re ≤ Γ * (‖Δ‖ + ‖E‖) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hΓ (norm_add_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hΓ)
  have b3 := mul_le_mul_of_nonneg_left b1 hκ
  linarith

/-- The arithmetic at the end of U15, in `[0,∞]`. -/
theorem FilledEnergy.filled_arith {Λ r t κ P K M I₁ I₂ Z D E W : ℝ} (hΛ : 1 ≤ Λ) (hr : 0 ≤ r)
    (ht : 0 ≤ t)
    (hK : K = 4 * π ^ 2 * t ^ 2) (hP : P = K * M) (hM : 0 ≤ M)
    (hκ : κ ≤ K * (Λ ^ 2 * r)) (hκ0 : 0 ≤ κ)
    (hI₂ : 0 ≤ I₂) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hE : 0 ≤ E) {Aw Az N : ℝ≥0∞}
    (h1 : ENNReal.ofReal I₁ ≤ ENNReal.ofReal t ^ 2 * Az) (h2 : ENNReal.ofReal I₂ ≤ N)
    (h3 : 2 * ENNReal.ofReal D ≤ ENNReal.ofReal t * (Aw + N))
    (h4 : 2 * ENNReal.ofReal E ≤ ENNReal.ofReal t * (Az + N)) :
    ENNReal.ofReal (P * W + r * I₁ + κ * (2 * Z + I₂) + 2 * π * t * Λ * r * (2 * D + 2 * E)) ≤
      ENNReal.ofReal K * (ENNReal.ofReal W * ENNReal.ofReal M +
        ENNReal.ofReal (Λ ^ 2 * r) * (2 * Az + Aw + 2 * N + 2 * ENNReal.ofReal Z)) := by
  have hπ := Real.two_le_pi
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hΓ : 0 ≤ 2 * π * t * Λ * r := by positivity
  have two : ENNReal.ofReal 2 = 2 := by simp
  set k := ENNReal.ofReal (K * (Λ ^ 2 * r)) with hk
  have c1 : ENNReal.ofReal r * ENNReal.ofReal t ^ 2 ≤ k := by
    rw [← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul hr]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ 4 * π ^ 2 * Λ ^ 2 := by nlinarith [show 1 ≤ π * Λ by nlinarith]
    have h5 : 0 ≤ r * t ^ 2 := by positivity
    calc r * t ^ 2 = 1 * (r * t ^ 2) := (one_mul _).symm
      _ ≤ 4 * π ^ 2 * Λ ^ 2 * (r * t ^ 2) := by gcongr
      _ = _ := by rw [hK]; ring
  have c2 : 2 * (ENNReal.ofReal (2 * π * t * Λ * r) * ENNReal.ofReal t) ≤ k := by
    rw [← ENNReal.ofReal_mul hΓ, ← two, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ π * Λ := by nlinarith
    have h5 : 0 ≤ 4 * π * Λ * (r * t ^ 2) := by positivity
    calc 2 * (2 * π * t * Λ * r * t) = 1 * (4 * π * Λ * (r * t ^ 2)) := by ring
      _ ≤ π * Λ * (4 * π * Λ * (r * t ^ 2)) := by gcongr
      _ = _ := by rw [hK]; ring
  have c3 : ENNReal.ofReal (2 * π * t * Λ * r) * ENNReal.ofReal t ≤ k :=
    (le_mul_of_one_le_left' one_le_two).trans c2
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have t1 : ENNReal.ofReal (P * W) =
      ENNReal.ofReal K * (ENNReal.ofReal W * ENNReal.ofReal M) := by
    rw [hP, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0]; ring
  have t2 : ENNReal.ofReal (r * I₁) ≤ k * Az := by
    rw [ENNReal.ofReal_mul hr]
    calc _ ≤ ENNReal.ofReal r * (ENNReal.ofReal t ^ 2 * Az) := by gcongr
      _ = ENNReal.ofReal r * ENNReal.ofReal t ^ 2 * Az := by ring
      _ ≤ _ := by gcongr
  have t3 : ENNReal.ofReal (κ * (2 * Z + I₂)) ≤ k * (2 * ENNReal.ofReal Z + N) := by
    rw [ENNReal.ofReal_mul hκ0, ENNReal.ofReal_add (by positivity) hI₂,
      ENNReal.ofReal_mul (by norm_num), two]
    gcongr
    exact ENNReal.ofReal_le_ofReal hκ
  have t4 : ENNReal.ofReal (2 * π * t * Λ * r * (2 * D + 2 * E)) ≤ k * (Aw + Az + N) := by
    rw [ENNReal.ofReal_mul hΓ, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (q := D) (by norm_num),
      ENNReal.ofReal_mul (p := 2) (q := E) (by norm_num), two]
    set g := ENNReal.ofReal (2 * π * t * Λ * r)
    set T := ENNReal.ofReal t
    calc _ ≤ g * (T * (Aw + N) + T * (Az + N)) := by gcongr
      _ = g * T * (Aw + Az) + 2 * (g * T) * N := by ring
      _ ≤ k * (Aw + Az) + k * N := by gcongr
      _ = _ := by ring
  have t5 : ENNReal.ofReal K * ENNReal.ofReal (Λ ^ 2 * r) = k := by
    rw [hk, ENNReal.ofReal_mul hK0]
  calc _ ≤ ENNReal.ofReal (P * W) + ENNReal.ofReal (r * I₁) + ENNReal.ofReal (κ * (2 * Z + I₂)) +
        ENNReal.ofReal (2 * π * t * Λ * r * (2 * D + 2 * E)) :=
        ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_add_le.trans
          (add_le_add_left ENNReal.ofReal_add_le _)) _)
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal W * ENNReal.ofReal M) + k * Az +
        k * (2 * ENNReal.ofReal Z + N) + k * (Aw + Az + N) := by
        rw [t1]; gcongr
    _ = _ := by rw [← t5]; ring

/-- `∫ w |g|² ≤ ∫ |g|²` in `[0,∞]`, for `0 ≤ w ≤ 1`. -/
theorem FilledEnergy.ofReal_integral_mul_sq_le {w : Pos d → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {g : Pos d → ℂ} (hg : Measurable g) :
    ENNReal.ofReal (∫ x, w x * ‖g x‖ ^ 2) ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h0 : ∀ x, 0 ≤ w x * ‖g x‖ ^ 2 := fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
    (hw.mul (hg.norm.pow_const 2)).aestronglyMeasurable]
  refine ENNReal.ofReal_toReal_le.trans (lintegral_mono fun x => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (hw1 x))

/-- **Lemma U15 (energy of the corrected modes).**  Here `l` is a direction, `t ≥ 0` the step, `w`
a weight with values in `[0,1]` that may depend on `t` and `l`.

Proof: integrate `norm_sub_fillF_sq_le` against `w`.  In `κ_t |1+z|² = κ_t (1 + 2 Re z + |z|²)` the
first part and `norm_sub_symLp_shift_sq` for `m = ω - 1_A` give `∫ ω |e(-tξ_l) - 1|²`.  The term
with `γ_t` is at most `2π t Λ r_A (2 |∫ w Δz| + 2 ∫ |Δz| |z|)`; use `enorm_integral_mul_diff_le` and
`2 ab ≤ a² + b²`; last, `4πΛ ≤ 4π²Λ²`. -/
theorem lintegral_filled_energy_le (hd : 1 ≤ d) {u : Pos d → ℝ} (h : IsFilledInput u z)
    {w : Pos d → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hwi : Integrable w) {Aw Az : ℝ≥0∞} (hAw : IsGradConst w Aw) (hAz : IsGradConst z Az) {t : ℝ}
    (ht : 0 ≤ t) (l : Fin d) :
    ∫⁻ x, ENNReal.ofReal (w x) * (‖seaF (x + stepVec d t l) - seaF x‖ₑ ^ 2 +
        ‖fillF z (x + stepVec d t l) - fillF z x‖ₑ ^ 2) ≤
      ENNReal.ofReal (4 * π ^ 2 * t ^ 2) *
        ((∫⁻ x, ENNReal.ofReal (w x)) *
            ENNReal.ofReal (∫ ξ : Pos d, famOm (theta2 d) ξ * ξ l ^ 2) +
          ENNReal.ofReal (fermiLam d ^ 2 * volA d) *
            (2 * Az + Aw + 2 * (∫⁻ x, ‖z x‖ₑ ^ 2) + 2 * ‖∫ x, (w x : ℂ) * z x‖ₑ)) := by
  have hzb : ∀ x, ‖z x‖ ≤ 1 := fun x => (h.norm_z_le x).trans (by norm_num)
  have hz := h.measurable_z
  set δ : Pos d → ℂ := fun x => z (x + stepVec d t l) - z x with hδ
  have hδm : Measurable δ := (hz.comp (measurable_add_const _)).sub hz
  have hδb : ∀ x, ‖δ x‖ ≤ 1 := fun x => by
    have h1 := norm_sub_le (z (x + stepVec d t l)) (z x)
    have h2 := h.norm_z_le (x + stepVec d t l)
    have h3 := h.norm_z_le x
    change ‖z (x + stepVec d t l) - z x‖ ≤ 1
    linarith
  set M := ∫ ξ : Pos d, famOm (theta2 d) ξ * ξ l ^ 2 with hM
  have hr : 0 < volA d := volA_pos hd
  have hT : ‖t‖ₑ = ENNReal.ofReal t := by rw [← ofReal_norm, Real.norm_of_nonneg ht]
  have hΓ : ‖gammaA d t l‖ ≤ 2 * π * t * fermiLam d * volA d := by
    simpa only [abs_of_nonneg ht] using norm_gammaA_le hd t l
  obtain ⟨hG, hGle⟩ := integral_filled_bound_le hwi hz hzb hδm hδb (4 * π ^ 2 * t ^ 2 * M)
    (volA d) (kappaA_nonneg d t l) hΓ
  have hpt : ∀ x, w x * (‖seaF (x + stepVec d t l) - seaF x‖ ^ 2 +
      ‖fillF z (x + stepVec d t l) - fillF z x‖ ^ 2) ≤
      w x * (4 * π ^ 2 * t ^ 2 * M + volA d * ‖δ x‖ ^ 2 +
        kappaA d t l * (2 * (z x).re + ‖z x‖ ^ 2) +
          2 * (gammaA d t l * (δ x * (1 + conj (z x)))).re) := fun x => by
    refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
    have h1 : ‖seaF (x + stepVec d t l) - seaF x‖ ^ 2 =
        ∫ ξ, seaOm d ξ * ‖(Real.fourierChar (-(t * ξ l)) : ℂ) - 1‖ ^ 2 :=
      norm_sub_symLp_shift_sq (measurable_seaOm hd) (seaOm_nonneg hd) (integrable_seaOm hd) t l x
    have h2 := seaOm_add_kappaA_le hd t l
    have h3 := norm_sub_fillF_sq_le hz hzb t l x
    rw [norm_one_add_sq] at h3
    rw [h1]
    linarith
  have hAz' : ∫⁻ x, ‖δ x‖ₑ ^ 2 ≤ ‖t‖ₑ ^ 2 * Az := by
    have h1 := hAz (stepVec d t l)
    rwa [enorm_stepVec] at h1
  have hN : 2 * ∫⁻ x, ‖δ x‖ₑ * ‖z x‖ₑ ≤ ‖t‖ₑ * (Az + ∫⁻ x, ‖z x‖ₑ ^ 2) :=
    FilledEnergy.two_mul_lintegral_mul_le hδm.eNorm.aemeasurable hz.eNorm.aemeasurable eNorm_ne_top
      hAz'
  have a1 : ENNReal.ofReal (∫ x, w x * ‖δ x‖ ^ 2) ≤ ENNReal.ofReal t ^ 2 * Az := by
    refine (FilledEnergy.ofReal_integral_mul_sq_le hw hw0 hw1 hδm).trans ?_
    rw [← hT]
    exact hAz'
  have a3 : 2 * ENNReal.ofReal ‖∫ x, (w x : ℂ) * δ x‖ ≤
      ENNReal.ofReal t * (Aw + ∫⁻ x, ‖z x‖ₑ ^ 2) := by
    rw [ofReal_norm, ← hT]
    exact enorm_integral_mul_diff_le hw hwi hz hzb hAw t l
  have a4 : 2 * ENNReal.ofReal ‖∫ x, (w x : ℂ) * (δ x * conj (z x))‖ ≤
      ENNReal.ofReal t * (Az + ∫⁻ x, ‖z x‖ₑ ^ 2) := by
    rw [ofReal_norm, ← hT]
    refine le_trans ?_ hN
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (hw1 x))
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (.of_forall hw0),
    ← ofReal_norm (∫ x, (w x : ℂ) * z x)]
  refine le_trans ?_ (FilledEnergy.filled_arith (one_le_fermiLam d) hr.le ht rfl rfl
    (integral_nonneg fun ξ => mul_nonneg (famOm_nonneg (isThick_theta2 hd) ξ) (sq_nonneg _))
    ((kappaA_le hd t l).trans_eq (by ring)) (kappaA_nonneg d t l)
    (integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) a1 (FilledEnergy.ofReal_integral_mul_sq_le hw hw0 hw1 hz) a3 a4)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hGle)
  rw [ofReal_integral_eq_lintegral_ofReal hG (.of_forall fun x => le_trans
    (mul_nonneg (hw0 x) (by positivity)) (hpt x))]
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (hw0 x)]
  exact ENNReal.ofReal_le_ofReal (hpt x)

end Kinetic

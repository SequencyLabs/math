/-
Kinetic energy at prescribed density: the energy of the trial field.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.ExactDensity
public import Kinetic.Upper.FilledEnergy

/-!
# The energy of the trial field (`notes/proof/UPPER.md`, Theorem U18, Steps 1 to 4)

* `IsDatum d₀ A`: a prescribed density `R₀ + d₀` with `|d₀| ≤ t₀/2`, `d₀ ∈ L²` and the gradient
  constant `A < ∞`.  `IsTrialData w d₀ A`: this hypothesis and the conclusion of
  `exists_trial_exact` for `w` (U17 without the gradient constant of `w`).
* `IsCutoff χ B`: a cutoff `χ : ℝ^d → [0,1]`, `χ ∈ L²`, with the gradient constant `B < ∞`.
* Step 1: `product_rule`, `lintegral_product_rule_le`.
* Step 2: `sum_patch_diff_le` for the patches, and `lintegral_trial_diff_le` for the whole field.
* Step 3: `enorm_integral_density_le`.
* Step 4: `tangent`, `seaE_le`, and `lintegral_trialE_le`.

The constants are given as `∃ C : ℝ≥0` in front of all quantifiers, so they depend on `d` only.
In each statement `C * (B + A)` is a number in `[0,∞]`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-! ## The hypotheses in one place -/

/-- `d₀` is measurable, `d₀ ∈ L²`, `|d₀| ≤ t₀/2`, and `A < ∞` is a gradient constant of `d₀`. -/
structure IsDatum (d₀ : Pos d → ℝ) (A : ℝ≥0∞) : Prop where
  measurable : Measurable d₀
  memLp : MemLp d₀ 2
  abs_le : ∀ x, |d₀ x| ≤ t0 d / 2
  gradConst : IsGradConst d₀ A
  ne_top : A ≠ ⊤

/-- `χ` is measurable with values in `[0,1]`, `χ ∈ L²`, and `B < ∞` is a gradient constant of
`χ`. -/
structure IsCutoff (χ : Pos d → ℝ) (B : ℝ≥0∞) : Prop where
  measurable : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  memLp : MemLp χ 2
  gradConst : IsGradConst χ B
  ne_top : B ≠ ⊤

/-- The hypothesis `IsDatum d₀ A` and the conclusion of `exists_trial_exact` (U17 without the
gradient constant of `w`): the trial field at `w` has the density `R₀ + d₀`, with gradient constants
of `u_w`, `z_w` and a bound of `‖z_w‖²` proportional to `A`. -/
structure IsTrialData (w d₀ : Pos d → ℝ) (A : ℝ≥0∞) : Prop where
  datum : IsDatum d₀ A
  ball : InBall w
  density : ∀ᵐ x, fieldDens (trialField w) x = constR0 d + d₀ x
  gradConst_u : IsGradConst (uOf w) (ENNReal.ofReal (constAu d) * A)
  gradConst_z : IsGradConst (zOf w) (ENNReal.ofReal (constAz d) * A)
  norm_z : ∫⁻ x, ‖zOf w x‖ₑ ^ 2 ≤ ENNReal.ofReal (constZz d) * A

theorem IsDatum.exists_trialData (hd : 1 ≤ d) {d₀ : Pos d → ℝ} {A : ℝ≥0∞} (h : IsDatum d₀ A) :
    ∃ w, IsTrialData w d₀ A := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ :=
    exists_trial_exact hd h.memLp h.abs_le h.gradConst
  exact ⟨w, h, h1, h2, h3, h4, h5⟩

/-- `R₀/2 ≤ R₀ + d₀ ≤ 2R₀`, by (t1). -/
theorem IsDatum.density_bounds (hd : 1 ≤ d) {d₀ : Pos d → ℝ} {A : ℝ≥0∞} (h : IsDatum d₀ A)
    (x : Pos d) : constR0 d / 2 ≤ constR0 d + d₀ x ∧ constR0 d + d₀ x ≤ 2 * constR0 d := by
  have h1 := _root_.abs_le.1 (h.abs_le x)
  have h2 := t0_le_constR0 d
  have h3 := t0_pos hd
  constructor <;> linarith

section

variable {χ : Pos d → ℝ} {B : ℝ≥0∞}

theorem IsCutoff.integrable_sq (h : IsCutoff χ B) : Integrable fun x => χ x ^ 2 := by
  simpa using h.memLp.integrable_norm_pow two_ne_zero

/-- `χ²` has the gradient constant `4 B`. -/
theorem IsCutoff.isGradConst_sq (h : IsCutoff χ B) : IsGradConst (fun x => χ x ^ 2) (4 * B) := by
  have h1 := h.gradConst.sq (M := 1) (.of_forall fun x => by
    rw [abs_of_nonneg (h.nonneg x)]
    exact h.le_one x)
  simpa using h1

/-- The weight `χ(x) χ(x + a)` of Step 2: it has values in `[0,1]`, the gradient constant `4 B`, and
is integrable. -/
theorem IsCutoff.weight_props (h : IsCutoff χ B) (a : Pos d) :
    Measurable (fun x => χ x * χ (x + a)) ∧ (∀ x, 0 ≤ χ x * χ (x + a)) ∧
      (∀ x, χ x * χ (x + a) ≤ 1) ∧ Integrable (fun x => χ x * χ (x + a)) ∧
        IsGradConst (fun x => χ x * χ (x + a)) (4 * B) := by
  have hm : Measurable fun x => χ (x + a) := h.measurable.comp (measurable_add_const a)
  have h2 : MemLp (fun x => χ (x + a)) 2 :=
    h.memLp.comp_measurePreserving (measurePreserving_add_right volume a)
  refine ⟨h.measurable.mul hm, fun x => mul_nonneg (h.nonneg _) (h.nonneg _),
    fun x => (mul_le_mul (h.le_one _) (h.le_one _) (h.nonneg _) zero_le_one).trans_eq (one_mul 1),
    h.memLp.integrable_mul h2, ?_⟩
  have hb : ∀ x, |χ x| ≤ ((1 : ℝ≥0) : ℝ) := fun x => by
    rw [abs_of_nonneg (h.nonneg x)]
    exact h.le_one x
  have h3 := h.gradConst.mul (h.gradConst.translate a) h.measurable.aestronglyMeasurable
    (M := 1) (N := 1) (.of_forall hb) (.of_forall fun x => hb _)
  refine h3.mono (le_of_eq ?_)
  simp only [ENNReal.coe_one, one_pow, one_mul]
  ring

/-! ## Step 1: the exact product rule -/

/-- **The product rule**: `‖c'v' - cv‖² = c c' ‖v' - v‖² + (c' - c)(c' ‖v'‖² - c ‖v‖²)`. -/
theorem product_rule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v v' : H)
    (c c' : ℝ) : ‖(c' : ℂ) • v' - (c : ℂ) • v‖ ^ 2 =
      c * c' * ‖v' - v‖ ^ 2 + (c' - c) * (c' * ‖v'‖ ^ 2 - c * ‖v‖ ^ 2) := by
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have : RCLike.re ((c' : ℂ) * ((c : ℂ) * inner ℂ v' v)) =
      c' * (c * RCLike.re (inner ℂ v' v)) := by
    simp
  rw [this]; ring

theorem sum_enorm_sq_eq {ι H : Type*} [NormedAddCommGroup H] (s : Finset ι) (v : ι → H) :
    ∑ i ∈ s, ‖v i‖ₑ ^ 2 = ENNReal.ofReal (∑ i ∈ s, ‖v i‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => (ofReal_norm_sq _).symm

/-- **Step 1** for a field with the density `R₀ + d₀`, integrated: for every vector `a`, with
`Δ = Δ_a`, `∫ ∑_i ‖Δ(χ F_i)‖² ≤ ∫ χ χ(· + a) ∑_i ‖Δ F_i‖² + |a|² (A + (1 + 2R₀) B)`.

Proof: `product_rule`, `χ(x+a) ϱ(x+a) - χ(x) ϱ(x) = χ(x+a) Δd₀ + ϱ(x) Δχ`, and Cauchy-Schwarz. -/
theorem lintegral_product_rule_le (hd : 1 ≤ d) (hχ : IsCutoff χ B) {d₀ : Pos d → ℝ} {A : ℝ≥0∞}
    (h : IsDatum d₀ A) {ι : Type} [Fintype ι] {F : ι → Pos d → L2C d} (hF : IsBesselField F)
    (hρ : ∀ᵐ x, fieldDens F x = constR0 d + d₀ x) (a : Pos d) :
    ∫⁻ x, ∑ i, ‖(χ (x + a) : ℂ) • F i (x + a) - (χ x : ℂ) • F i x‖ₑ ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (χ x * χ (x + a)) * ∑ i, ‖F i (x + a) - F i x‖ₑ ^ 2) +
        ‖a‖ₑ ^ 2 * (A + ENNReal.ofReal (1 + 2 * constR0 d) * B) := by
  have hR := constR0_pos d
  have hmχ : Measurable fun x => χ (x + a) := hχ.measurable.comp (measurable_add_const a)
  have hmd : Measurable fun x => d₀ (x + a) := h.measurable.comp (measurable_add_const a)
  have key : ∀ᵐ x, ∑ i, ‖(χ (x + a) : ℂ) • F i (x + a) - (χ x : ℂ) • F i x‖ₑ ^ 2 ≤
      ENNReal.ofReal (χ x * χ (x + a)) * ∑ i, ‖F i (x + a) - F i x‖ₑ ^ 2 +
        (‖χ (x + a) - χ x‖ₑ * ‖d₀ (x + a) - d₀ x‖ₑ +
          ENNReal.ofReal (2 * constR0 d) * ‖χ (x + a) - χ x‖ₑ ^ 2) := by
    filter_upwards [ae_shift_and hρ a] with x ⟨h1, h2⟩
    rw [sum_enorm_sq_eq, sum_enorm_sq_eq]
    simp_rw [product_rule]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change ENNReal.ofReal (_ + (χ (x + a) - χ x) * (χ (x + a) * fieldDens F (x + a) -
      χ x * fieldDens F x)) ≤ _
    rw [h1, h2]
    have h3 := h.density_bounds hd x
    have h4 := hχ.nonneg (x + a)
    have h5 := hχ.le_one (x + a)
    have h0 := hχ.nonneg x
    have h6 : (χ (x + a) - χ x) * (χ (x + a) * (constR0 d + d₀ (x + a)) -
        χ x * (constR0 d + d₀ x)) ≤ |χ (x + a) - χ x| * |d₀ (x + a) - d₀ x| +
          2 * constR0 d * |χ (x + a) - χ x| ^ 2 := by
      have e : (χ (x + a) - χ x) * (χ (x + a) * (constR0 d + d₀ (x + a)) -
          χ x * (constR0 d + d₀ x)) = χ (x + a) * ((χ (x + a) - χ x) * (d₀ (x + a) - d₀ x)) +
            (constR0 d + d₀ x) * (χ (x + a) - χ x) ^ 2 := by ring
      rw [e, sq_abs, ← abs_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right h3.2 (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) h4).trans ?_
      exact mul_le_of_le_one_left (abs_nonneg _) h5
    refine (ENNReal.ofReal_le_ofReal (add_le_add_right h6 _)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg h0 h4)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (mul_nonneg h0 h4),
      ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (p := 2 * constR0 d) (by positivity),
      ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ← Real.norm_eq_abs, ofReal_norm,
      ofReal_norm]
  refine (lintegral_mono_ae key).trans ?_
  have hm1 : Measurable fun x => ‖χ (x + a) - χ x‖ₑ := (hmχ.sub hχ.measurable).eNorm
  have hm2 : Measurable fun x => ‖d₀ (x + a) - d₀ x‖ₑ := (hmd.sub h.measurable).eNorm
  have hm3 : Measurable fun x => ‖χ (x + a) - χ x‖ₑ * ‖d₀ (x + a) - d₀ x‖ₑ := hm1.mul hm2
  have hm4 : Measurable fun x => ‖χ (x + a) - χ x‖ₑ ^ 2 := hm1.pow_const 2
  have hm0 : Measurable fun x => ENNReal.ofReal (χ x * χ (x + a)) *
      ∑ i, ‖F i (x + a) - F i x‖ₑ ^ 2 :=
    (hχ.measurable.mul hmχ).ennreal_ofReal.mul (Finset.measurable_fun_sum _ fun i _ =>
      (((hF.stronglyMeasurable i).comp_measurable (measurable_add_const a)).sub
        (hF.stronglyMeasurable i)).eNorm.pow_const 2)
  rw [lintegral_add_left hm0, lintegral_add_left hm3, lintegral_const_mul _ hm4]
  refine add_le_add_right ?_ _
  have h1 := lintegral_diff_mul_diff_le hχ.gradConst h.gradConst
    hχ.measurable.aestronglyMeasurable a
  have h2 := hχ.gradConst a
  have h3 : ∫⁻ x, ‖χ (x + a) - χ x‖ₑ * ‖d₀ (x + a) - d₀ x‖ₑ ≤ ‖a‖ₑ ^ 2 * (B + A) :=
    le_trans (le_mul_of_one_le_left zero_le one_le_two) h1
  calc _ ≤ ‖a‖ₑ ^ 2 * (B + A) + ENNReal.ofReal (2 * constR0 d) * (‖a‖ₑ ^ 2 * B) := by
        gcongr
        exact h2
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        ring

/-! ## Step 2: difference quotients of the trial field -/

/-- The factor of the error of order `t³` of the patches:
`(8π³(Λ+1)³ + 4π⁴(Λ+1)⁴) ∑_n ‖φ_n^ϑ‖²`. -/
def constPatchErr (d : ℕ) (ϑ : ℝ) : ℝ :=
  (8 * π ^ 3 * (fermiLam d + 1) ^ 3 + 4 * π ^ 4 * (fermiLam d + 1) ^ 4) *
    ∑ n ∈ dirs d, ‖checkLp (famSym ϑ n)‖ ^ 2

theorem constPatchErr_nonneg (d : ℕ) (ϑ : ℝ) : 0 ≤ constPatchErr d ϑ := by
  have := fermiLam_pos d
  unfold constPatchErr
  positivity

theorem norm_checkLp_famSymL_le {ϑ : ℝ} (h : IsThick d ϑ) {n : Pos d} (hn : ‖n‖ = 1) (l : Fin d) :
    ‖checkLp (famSymL ϑ n l)‖ ≤ (fermiLam d + 1) * ‖checkLp (famSym ϑ n)‖ := by
  have h0 := fermiLam_pos d
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq (checkLp (famSym ϑ n))]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_checkLp_ae (famSymL ϑ n l), fourier_checkLp_ae (famSym ϑ n)]
    with ξ h1 h2
  rw [h1, h2, famSymL_apply h, famSym_apply h, Complex.norm_real, Complex.norm_real, norm_mul]
  rcases le_or_gt 1 ‖ξ - fermiLam d • n‖ with h3 | h3
  · rw [famPhi_eq_zero ϑ h3]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (PiLp.norm_apply_le ξ l).trans ?_
    have h4 := norm_le_norm_add_norm_sub (fermiLam d • n) ξ
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg h0.le, norm_sub_rev] at h4
    linarith

theorem patch_diff_le {ϑ : ℝ} (h : IsThick d ϑ) (u : Pos d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (l : Fin d) (x : Pos d) {n : Pos d} (hn : ‖n‖ = 1) :
    ‖patchB n u (shift (x + stepVec d t l) (checkLp (famSym ϑ n))) -
        patchB n u (shift x (checkLp (famSym ϑ n)))‖ ^ 2 ≤
      4 * π ^ 2 * t ^ 2 * respF n (famSymL ϑ n l) u x +
        (8 * π ^ 3 * (fermiLam d + 1) ^ 3 + 4 * π ^ 4 * (fermiLam d + 1) ^ 4) *
          ‖checkLp (famSym ϑ n)‖ ^ 2 * t ^ 3 := by
  have h0 := fermiLam_pos d
  have hπ := Real.pi_pos
  set ϱ := fermiLam d + 1 with hϱ
  have hϱ0 : 0 < ϱ := by linarith
  set φ := checkLp (famSym ϑ n) with hφ
  set φl := checkLp (famSymL ϑ n l) with hφl
  have h1 := norm_shift_sub_shift_add_le (φ := φ) (φl := φl) (l := l) hϱ0.le
    (by
      filter_upwards [fourier_checkLp_ae (famSym ϑ n)] with ξ h1 h2
      rw [h1, famSym_apply h, famPhi_eq_zero ϑ, Complex.ofReal_zero]
      have h4 := norm_le_norm_add_norm_sub (fermiLam d • n) ξ
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg h0.le, norm_sub_rev] at h4
      linarith)
    (by
      filter_upwards [fourier_checkLp_ae (famSym ϑ n), fourier_checkLp_ae (famSymL ϑ n l)]
        with ξ h1 h2
      rw [h1, h2, famSym_apply h, famSymL_apply h, Complex.ofReal_mul]) t x
  have h2 : ‖patchB n u (shift (x + stepVec d t l) φ) - patchB n u (shift x φ) +
      (2 * π * t * Complex.I : ℂ) • patchB n u (shift x φl)‖ ≤
        2 * π ^ 2 * t ^ 2 * ϱ ^ 2 * ‖φ‖ := by
    rw [← map_sub, ← map_smul, ← map_add]
    exact (norm_patchB_apply_le n u _).trans h1
  have h3 : ‖(2 * π * t * Complex.I : ℂ) • patchB n u (shift x φl)‖ =
      2 * π * t * ‖patchB n u (shift x φl)‖ := by
    rw [norm_smul]
    congr 1
    simp [abs_of_pos hπ, abs_of_nonneg ht]
  have h4 : ‖patchB n u (shift x φl)‖ ≤ ϱ * ‖φ‖ :=
    (norm_patchB_apply_le n u _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_checkLp_famSymL_le h hn l)
  have h5 := norm_patchB_shift_sq n (famSymL ϑ n l) u x
  rw [← hφl] at h5
  rw [← h5]
  set r := ‖patchB n u (shift x φl)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have h6 : ‖patchB n u (shift (x + stepVec d t l) φ) - patchB n u (shift x φ)‖ ≤
      2 * π * t * r + 2 * π ^ 2 * t ^ 2 * ϱ ^ 2 * ‖φ‖ := by
    have h7 := norm_sub_le (patchB n u (shift (x + stepVec d t l) φ) - patchB n u (shift x φ) +
      (2 * π * t * Complex.I : ℂ) • patchB n u (shift x φl))
      ((2 * π * t * Complex.I : ℂ) • patchB n u (shift x φl))
    rw [add_sub_cancel_right, h3] at h7
    linarith
  have hφ0 : 0 ≤ ‖φ‖ := norm_nonneg _
  have h8 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht ht1 (by norm_num)
  calc _ ≤ (2 * π * t * r + 2 * π ^ 2 * t ^ 2 * ϱ ^ 2 * ‖φ‖) ^ 2 := by gcongr
    _ = 4 * π ^ 2 * t ^ 2 * r ^ 2 + 8 * π ^ 3 * ϱ ^ 2 * t ^ 3 * ‖φ‖ * r +
        4 * π ^ 4 * ϱ ^ 4 * ‖φ‖ ^ 2 * t ^ 4 := by ring
    _ ≤ 4 * π ^ 2 * t ^ 2 * r ^ 2 + 8 * π ^ 3 * ϱ ^ 2 * t ^ 3 * ‖φ‖ * (ϱ * ‖φ‖) +
        4 * π ^ 4 * ϱ ^ 4 * ‖φ‖ ^ 2 * t ^ 3 := by gcongr
    _ = _ := by ring

/-- **Step 2, patches**, at every `x`, for `0 ≤ t ≤ 1`:
`∑_n ‖Δ B_n (φ_n^ϑ)^x‖² ≤ 4π² t² ∑_n F_{φ_{n,l}^ϑ}(u)(x) + C t³`.

Proof: `norm_shift_sub_shift_add_le` with `ϱ = Λ + 1`, `‖B_n‖ ≤ 1`, `norm_patchB_shift_sq`, and
`(a+b)² = a² + 2ab + b²`. -/
theorem sum_patch_diff_le {ϑ : ℝ} (h : IsThick d ϑ) (u : Pos d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (l : Fin d) (x : Pos d) :
    ∑ n : ↥(dirs d), ‖patchB n u (shift (x + stepVec d t l) (checkLp (famSym ϑ n))) -
        patchB n u (shift x (checkLp (famSym ϑ n)))‖ ^ 2 ≤
      4 * π ^ 2 * t ^ 2 * (∑ n ∈ dirs d, respF n (famSymL ϑ n l) u x) +
        constPatchErr d ϑ * t ^ 3 := by
  refine (Finset.sum_le_sum fun (n : ↥(dirs d)) _ =>
    patch_diff_le h u ht ht1 l x (norm_eq_one_of_mem_dirs n.2)).trans (le_of_eq ?_)
  rw [Finset.sum_coe_sort (dirs d) fun n => 4 * π ^ 2 * t ^ 2 * respF n (famSymL ϑ n l) u x +
        (8 * π ^ 3 * (fermiLam d + 1) ^ 3 + 4 * π ^ 4 * (fermiLam d + 1) ^ 4) *
          ‖checkLp (famSym ϑ n)‖ ^ 2 * t ^ 3, Finset.sum_add_distrib, constPatchErr,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-- The energy density `(1 - λ) E^{ϑ₁}(u_w) + λ E^{ϑ₂}(u_w)` of the trial field. -/
def trialE (w : Pos d → ℝ) (x : Pos d) : ℝ :=
  (1 - lam d) * famE (theta1 d) (uOf w) x + lam d * famE (theta2 d) (uOf w) x

theorem trialE_nonneg (hd : 1 ≤ d) (w : Pos d → ℝ) (x : Pos d) : 0 ≤ trialE w x := by
  have h1 := lam_pos hd
  have h2 := lam_le_half d
  exact add_nonneg (mul_nonneg (by linarith) (famE_nonneg (isThick_theta1 d) _ _))
    (mul_nonneg h1.le (famE_nonneg (isThick_theta2 hd) _ _))

theorem continuous_trialE (w : Pos d → ℝ) : Continuous (trialE w) :=
  (continuous_const.mul (continuous_famE _ _)).add (continuous_const.mul (continuous_famE _ _))

theorem trialE_le (hd : 1 ≤ d) (w : Pos d → ℝ) (x : Pos d) :
    trialE w x ≤ famCD d (theta1 d) + famCD d (theta2 d) := by
  have h1 := lam_pos hd
  have h2 := lam_le_half d
  have h3 := famE_le (isThick_theta1 d) (uOf w) x
  have h4 := famE_le (isThick_theta2 hd) (uOf w) x
  have h5 := famE_nonneg (isThick_theta1 d) (uOf w) x
  have h6 := famE_nonneg (isThick_theta2 hd) (uOf w) x
  unfold trialE
  nlinarith

/-- Finite multiples of `B` and `A` are at most a finite multiple of `B + A`. -/
theorem mul_add_mul_le {a b A B : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a * B + b * A ≤ ((a + b).toNNReal : ℝ≥0∞) * (B + A) := by
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩), mul_add]
  exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

/-- `Integrable.add` for functions written with a variable. -/
theorem integrable_fun_add {f g : Pos d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun x => f x + g x := hf.add hg

/-- `X² ≤ P Q` gives `2 X ≤ P + Q`. -/
theorem two_mul_le_add_of_sq_le {X P Q : ℝ≥0∞} (h : X ^ 2 ≤ P * Q) : 2 * X ≤ P + Q := by
  rcases eq_or_ne P ⊤ with hP | hP
  · simp [hP]
  rcases eq_or_ne Q ⊤ with hQ | hQ
  · simp [hQ]
  have hX : X ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.top_pow two_ne_zero, top_le_iff] at h
    exact ENNReal.mul_ne_top hP hQ h
  lift P to ℝ≥0 using hP
  lift Q to ℝ≥0 using hQ
  lift X to ℝ≥0 using hX
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at h ⊢
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ((P : ℝ) - Q)]) (by positivity)

/-- `2 |∫ f z_w|` for a function `f ∈ L²` with a gradient constant. -/
theorem two_mul_enorm_integral_mul_zOf_le (hd : 1 ≤ d) {w d₀ : Pos d → ℝ} {A : ℝ≥0∞}
    (hw : IsTrialData w d₀ A) {f : Pos d → ℝ} (hf : MemLp f 2) {Af : ℝ≥0∞}
    (hAf : IsGradConst f Af) :
    2 * ‖∫ x, (f x : ℂ) * zOf w x‖ₑ ≤
      ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * (d * Af) + ENNReal.ofReal (constZz d) * A := by
  refine two_mul_le_add_of_sq_le ((enorm_integral_mul_zOf_sq_le hd hw.ball hf).trans ?_)
  gcongr
  · exact hAf.dirichlet_le_real hf
  · exact hw.norm_z

/-- The part of `trialE` in the direction `l`. -/
def trialEl (w : Pos d → ℝ) (l : Fin d) (x : Pos d) : ℝ :=
  (1 - lam d) * famEl (theta1 d) (uOf w) l x + lam d * famEl (theta2 d) (uOf w) l x

theorem trialEl_nonneg (hd : 1 ≤ d) (w : Pos d → ℝ) (l : Fin d) (x : Pos d) :
    0 ≤ trialEl w l x := by
  have h1 := lam_pos hd
  have h2 := lam_le_half d
  exact add_nonneg (mul_nonneg (by linarith) (famEl_nonneg (isThick_theta1 d) _ _ _))
    (mul_nonneg h1.le (famEl_nonneg (isThick_theta2 hd) _ _ _))

theorem continuous_trialEl (w : Pos d → ℝ) (l : Fin d) : Continuous (trialEl w l) :=
  (continuous_const.mul (continuous_famEl _ _ _)).add
    (continuous_const.mul (continuous_famEl _ _ _))

theorem sum_trialEl (hd : 1 ≤ d) (w : Pos d → ℝ) (x : Pos d) :
    ∑ l, trialEl w l x = trialE w x := by
  simp only [trialEl, trialE, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_famEl (isThick_theta1 d), sum_famEl (isThick_theta2 hd)]

theorem trialEl_le (hd : 1 ≤ d) (w : Pos d → ℝ) (l : Fin d) (x : Pos d) :
    trialEl w l x ≤ famCD d (theta1 d) + famCD d (theta2 d) := by
  refine le_trans ?_ (trialE_le hd w x)
  rw [← sum_trialEl hd]
  exact Finset.single_le_sum (f := fun l => trialEl w l x) (fun l _ => trialEl_nonneg hd w l x)
    (Finset.mem_univ l)

theorem enorm_sqrt_smul_sub_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {c : ℝ}
    (hc : 0 ≤ c) (v v' : H) :
    ‖((√c : ℝ) : ℂ) • v' - ((√c : ℝ) : ℂ) • v‖ₑ ^ 2 = ENNReal.ofReal c * ‖v' - v‖ₑ ^ 2 := by
  rw [← smul_sub, ← ofReal_norm_sq, norm_sqrt_smul_sq hc, ENNReal.ofReal_mul hc, ofReal_norm_sq]

/-- Step 2 at one point: all components of the trial field except `seaF` and `fillF` give their
part of `famEl`; the two exceptions stay. -/
theorem sum_trial_diff_le (hd : 1 ≤ d) (w : Pos d → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (l : Fin d) (x : Pos d) :
    ∑ i, ‖trialField w i (x + stepVec d t l) - trialField w i x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 - lam d) * (4 * π ^ 2 * t ^ 2 * famEl (theta1 d) (uOf w) l x +
          constPatchErr d (theta1 d) * t ^ 3) +
        lam d * (4 * π ^ 2 * t ^ 2 * (∑ n ∈ dirs d, respF n (famSymL (theta2 d) n l) (uOf w) x) +
          constPatchErr d (theta2 d) * t ^ 3)) +
        ENNReal.ofReal (lam d) * (‖seaF (x + stepVec d t l) - seaF x‖ₑ ^ 2 +
          ‖fillF (zOf w) (x + stepVec d t l) - fillF (zOf w) x‖ₑ ^ 2) := by
  have hl0 := (lam_pos hd).le
  have hl1 : 0 ≤ 1 - lam d := by linarith [lam_le_half d]
  have k1 := isThick_theta1 d
  have k2 := isThick_theta2 hd
  have hP1 := constPatchErr_nonneg d (theta1 d)
  have hP2 := constPatchErr_nonneg d (theta2 d)
  have hS : ∀ ϑ : ℝ, 0 ≤ ∑ n ∈ dirs d, respF n (famSymL ϑ n l) (uOf w) x := fun ϑ =>
    Finset.sum_nonneg fun _ _ => respF_nonneg _ _ _ _
  have hE := famEl_nonneg k1 (uOf w) l x
  have g1 : ‖shift (x + stepVec d t l) (symLp fun ξ => ((√(famOm (theta1 d) ξ) : ℝ) : ℂ)) -
      shift x (symLp fun ξ => ((√(famOm (theta1 d) ξ) : ℝ) : ℂ) : L2C d)‖ₑ ^ 2 +
      ∑ n : ↥(dirs d), ‖patchB n (uOf w) (shift (x + stepVec d t l)
        (checkLp (famSym (theta1 d) n))) -
          patchB n (uOf w) (shift x (checkLp (famSym (theta1 d) n)))‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π ^ 2 * t ^ 2 * famEl (theta1 d) (uOf w) l x +
          constPatchErr d (theta1 d) * t ^ 3) := by
    rw [sum_enorm_sq_eq, ← ofReal_norm_sq, ← ENNReal.ofReal_add (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_sub_symLp_shift_sq_le (measurable_famOm k1) (famOm_nonneg k1)
      (integrable_famOm k1) t l (integrable_famOm_mul_sq k1 l) x
    have h2 := sum_patch_diff_le k1 (uOf w) ht ht1 l x
    rw [famEl]
    linarith
  have g2 : ∑ n : ↥(dirs d), ‖patchB n (uOf w) (shift (x + stepVec d t l)
        (checkLp (famSym (theta2 d) n))) -
          patchB n (uOf w) (shift x (checkLp (famSym (theta2 d) n)))‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π ^ 2 * t ^ 2 *
        (∑ n ∈ dirs d, respF n (famSymL (theta2 d) n l) (uOf w) x) +
          constPatchErr d (theta2 d) * t ^ 3) := by
    rw [sum_enorm_sq_eq]
    exact ENNReal.ofReal_le_ofReal (sum_patch_diff_le k2 (uOf w) ht ht1 l x)
  have hS2 := hS (theta2 d)
  rw [Fintype.sum_sum_type]
  simp only [trialField, mixField, Sum.elim_inl, Sum.elim_inr, enorm_sqrt_smul_sub_sq hl1,
    enorm_sqrt_smul_sub_sq hl0, ← Finset.mul_sum, Fintype.sum_option, famField, corrField]
  refine (add_le_add (mul_le_mul_right g1 _) (mul_le_mul_right (add_le_add_right
    (add_le_add_right g2 _) _) _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (mul_nonneg hl1 (by positivity)) (mul_nonneg hl0 (by positivity)),
    ENNReal.ofReal_mul hl1, ENNReal.ofReal_mul hl0]
  ring

/-- The factor of `B` in the error in Step 2, for one direction. -/
def errB (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (fermiLam d ^ 2 * volA d) *
  (4 + ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * (d * 4))

/-- The factor of `A` in the error in Step 2, for one direction. -/
def errA (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (fermiLam d ^ 2 * volA d) *
  (2 * ENNReal.ofReal (constAz d) + 3 * ENNReal.ofReal (constZz d))

/-- Step 2 for one direction, with the weight `χ χ(· + te_l)`. -/
theorem lintegral_weight_trial_le (hd : 1 ≤ d) (hχ : IsCutoff χ B) {w d₀ : Pos d → ℝ} {A : ℝ≥0∞}
    (hw : IsTrialData w d₀ A) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (l : Fin d) :
    ∫⁻ x, ENNReal.ofReal (χ x * χ (x + stepVec d t l)) *
        ∑ i, ‖trialField w i (x + stepVec d t l) - trialField w i x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π ^ 2 * t ^ 2) *
          ((∫⁻ x, ENNReal.ofReal (χ x * χ (x + stepVec d t l) * trialEl w l x)) +
            (errB d * B + errA d * A)) +
        ENNReal.ofReal ((constPatchErr d (theta1 d) + constPatchErr d (theta2 d)) * t ^ 3) *
          ∫⁻ x, ENNReal.ofReal (χ x * χ (x + stepVec d t l) * 1) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hχ.weight_props (stepVec d t l)
  set v : Pos d → ℝ := fun x => χ x * χ (x + stepVec d t l) with hv
  have hl0 := (lam_pos hd).le
  have hl2 := lam_le_half d
  have hl1 : 0 ≤ 1 - lam d := by linarith
  have k1 := isThick_theta1 d
  have k2 := isThick_theta2 hd
  have hP1 := constPatchErr_nonneg d (theta1 d)
  have hP2 := constPatchErr_nonneg d (theta2 d)
  set p := 4 * π ^ 2 * t ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  set I2 := ∫ ξ : Pos d, famOm (theta2 d) ξ * ξ l ^ 2 with hI2
  have hI0 : 0 ≤ I2 := integral_nonneg fun ξ => mul_nonneg (famOm_nonneg k2 ξ) (sq_nonneg _)
  set S2 : Pos d → ℝ := fun x => ∑ n ∈ dirs d, respF n (famSymL (theta2 d) n l) (uOf w) x with hS2
  have hS0 : ∀ x, 0 ≤ S2 x := fun x => Finset.sum_nonneg fun _ _ => respF_nonneg _ _ _ _
  have hSm : Continuous S2 := continuous_finsetSum _ fun _ _ => continuous_respF _ _ _
  set R : Pos d → ℝ := fun x => (1 - lam d) * (p * famEl (theta1 d) (uOf w) l x +
      constPatchErr d (theta1 d) * t ^ 3) +
    lam d * (p * S2 x + constPatchErr d (theta2 d) * t ^ 3) with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    have h1 := famEl_nonneg k1 (uOf w) l x
    have h2 := hS0 x
    exact add_nonneg (mul_nonneg hl1 (by positivity)) (mul_nonneg hl0 (by positivity))
  have hRm : Continuous R :=
    (continuous_const.mul ((continuous_const.mul (continuous_famEl _ _ _)).add
      continuous_const)).add (continuous_const.mul ((continuous_const.mul hSm).add
        continuous_const))
  have h2 : MemLp v 2 := by
    refine hχ.memLp.of_le m0.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (m1 x), Real.norm_of_nonneg (hχ.nonneg x)]
    exact mul_le_of_le_one_right (hχ.nonneg x) (hχ.le_one _)
  have hfill := lintegral_filled_energy_le hd (isFilledInput hd hw.ball) m0 m1 m2 m3 m4
    hw.gradConst_z ht l
  have hz := two_mul_enorm_integral_mul_zOf_le hd hw h2 m4
  have herr : ENNReal.ofReal (fermiLam d ^ 2 * volA d) *
      (2 * (ENNReal.ofReal (constAz d) * A) + 4 * B + 2 * (∫⁻ x, ‖zOf w x‖ₑ ^ 2) +
        2 * ‖∫ x, (v x : ℂ) * zOf w x‖ₑ) ≤ errB d * B + errA d * A := by
    calc _ ≤ ENNReal.ofReal (fermiLam d ^ 2 * volA d) *
          (2 * (ENNReal.ofReal (constAz d) * A) + 4 * B + 2 * (ENNReal.ofReal (constZz d) * A) +
            (ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * (d * (4 * B)) +
              ENNReal.ofReal (constZz d) * A)) := by
          gcongr
          exact hw.norm_z
      _ = _ := by
          rw [errA, errB]
          ring
  have hm1 : Measurable fun x => ENNReal.ofReal (v x) * ENNReal.ofReal (R x) :=
    m0.ennreal_ofReal.mul hRm.measurable.ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (v x * trialEl w l x) :=
    (m0.mul (continuous_trialEl w l).measurable).ennreal_ofReal
  have hm3 : Measurable fun x => ENNReal.ofReal (v x) := m0.ennreal_ofReal
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (v x) * ENNReal.ofReal (R x) + ENNReal.ofReal (lam d) *
          (ENNReal.ofReal (v x) * (‖seaF (x + stepVec d t l) - seaF x‖ₑ ^ 2 +
            ‖fillF (zOf w) (x + stepVec d t l) - fillF (zOf w) x‖ₑ ^ 2))) := by
        refine lintegral_mono fun x => ?_
        refine (mul_le_mul_right (sum_trial_diff_le hd w ht ht1 l x) _).trans (le_of_eq ?_)
        rw [mul_add, mul_left_comm (ENNReal.ofReal (v x)) (ENNReal.ofReal (lam d))]
    _ = (∫⁻ x, ENNReal.ofReal (v x) * ENNReal.ofReal (R x)) + ENNReal.ofReal (lam d) *
          ∫⁻ x, ENNReal.ofReal (v x) * (‖seaF (x + stepVec d t l) - seaF x‖ₑ ^ 2 +
            ‖fillF (zOf w) (x + stepVec d t l) - fillF (zOf w) x‖ₑ ^ 2) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (∫⁻ x, ENNReal.ofReal (v x) * ENNReal.ofReal (R x)) + ENNReal.ofReal (lam d) *
          (ENNReal.ofReal p * ((∫⁻ x, ENNReal.ofReal (v x)) * ENNReal.ofReal I2 +
            (errB d * B + errA d * A))) := by
        gcongr
        exact hfill.trans (by gcongr)
    _ = (∫⁻ x, ENNReal.ofReal (v x) * ENNReal.ofReal (R x + lam d * (p * I2))) +
          ENNReal.ofReal (lam d) * (ENNReal.ofReal p * (errB d * B + errA d * A)) := by
        have e : ∀ x, ENNReal.ofReal (v x) * ENNReal.ofReal (R x + lam d * (p * I2)) =
            ENNReal.ofReal (v x) * ENNReal.ofReal (R x) +
              ENNReal.ofReal (lam d * (p * I2)) * ENNReal.ofReal (v x) := fun x => by
          rw [ENNReal.ofReal_add (hR0 x) (by positivity)]
          ring
        simp_rw [e]
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm3, ENNReal.ofReal_mul hl0,
          ENNReal.ofReal_mul hp0]
        ring
    _ ≤ (∫⁻ x, (ENNReal.ofReal p * ENNReal.ofReal (v x * trialEl w l x) +
          ENNReal.ofReal ((constPatchErr d (theta1 d) + constPatchErr d (theta2 d)) * t ^ 3) *
            ENNReal.ofReal (v x))) + 1 * (ENNReal.ofReal p * (errB d * B + errA d * A)) := by
        gcongr with x
        · rw [← ENNReal.ofReal_mul (m1 x), ← ENNReal.ofReal_mul hp0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
              (mul_nonneg hp0 (mul_nonneg (m1 x) (trialEl_nonneg hd w l x)))
              (mul_nonneg (by positivity) (m1 x))]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : v x * (R x + lam d * (p * I2)) = p * (v x * trialEl w l x) +
              ((1 - lam d) * constPatchErr d (theta1 d) + lam d * constPatchErr d (theta2 d)) *
                t ^ 3 * v x := by
            simp only [hR, trialEl, famEl, hS2, hI2]
            ring
          rw [e]
          have h3 := m1 x
          have h4 : (1 - lam d) * constPatchErr d (theta1 d) + lam d * constPatchErr d (theta2 d) ≤
              constPatchErr d (theta1 d) + constPatchErr d (theta2 d) := by nlinarith
          gcongr
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        rw [lintegral_add_left (hm2.const_mul _), lintegral_const_mul _ hm2,
          lintegral_const_mul _ hm3]
        simp only [mul_one, hv]
        ring

/-- The weight `χ χ(· + te_l)` may be replaced by `χ²`, up to an error of order `t`. -/
theorem lintegral_weight_change_le (hχ : IsCutoff χ B) {E : Pos d → ℝ} (hE0 : ∀ x, 0 ≤ E x)
    {D : ℝ} (hED : ∀ x, E x ≤ D) {t : ℝ} (ht : 0 < t) (l : Fin d) :
    ∫⁻ x, ENNReal.ofReal (χ x * χ (x + stepVec d t l) * E x) ≤
      (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * E x)) +
        ENNReal.ofReal (D * t) * ((∫⁻ x, ENNReal.ofReal (χ x ^ 2)) + B) := by
  have hD : 0 ≤ D := (hE0 0).trans (hED 0)
  set a := stepVec d t l with ha
  have hm1 : Measurable fun x => ENNReal.ofReal (χ x ^ 2) :=
    (hχ.measurable.pow_const 2).ennreal_ofReal
  have hm2 : Measurable fun x => ‖χ (x + a) - χ x‖ₑ ^ 2 :=
    ((hχ.measurable.comp (measurable_add_const a)).sub hχ.measurable).eNorm.pow_const 2
  have hm3 : Measurable fun x => ENNReal.ofReal (D * t) * (ENNReal.ofReal (χ x ^ 2) +
      ENNReal.ofReal (t⁻¹ ^ 2) * ‖χ (x + a) - χ x‖ₑ ^ 2) :=
    (hm1.add (hm2.const_mul _)).const_mul _
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (χ x ^ 2 * E x) + ENNReal.ofReal (D * t) *
          (ENNReal.ofReal (χ x ^ 2) + ENNReal.ofReal (t⁻¹ ^ 2) * ‖χ (x + a) - χ x‖ₑ ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hE0 x)) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, sq_abs]
        set y := χ (x + a) - χ x with hy
        have e1 : χ (x + a) = χ x + y := by rw [hy]; ring
        have e2 : χ x * χ (x + a) * E x = χ x ^ 2 * E x + χ x * y * E x := by rw [e1]; ring
        have e3 : t * (χ x ^ 2 + t⁻¹ ^ 2 * y ^ 2) =
            |χ x| * |y| + ((|χ x| * t - |y|) ^ 2 + |χ x| * |y| * t) / t := by
          rw [← sq_abs (χ x), ← sq_abs y]
          field_simp
          ring
        have h1 : |χ x| * |y| ≤ t * (χ x ^ 2 + t⁻¹ ^ 2 * y ^ 2) := by
          rw [e3]
          exact le_add_of_nonneg_right (by positivity)
        rw [e2]
        refine add_le_add_right ?_ _
        calc χ x * y * E x ≤ |χ x| * |y| * E x := by
              rw [← abs_mul]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (hE0 x)
          _ ≤ t * (χ x ^ 2 + t⁻¹ ^ 2 * y ^ 2) * D :=
              mul_le_mul h1 (hED x) (hE0 x) (by positivity)
          _ = _ := by ring
    _ = (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * E x)) + ENNReal.ofReal (D * t) *
          ((∫⁻ x, ENNReal.ofReal (χ x ^ 2)) + ENNReal.ofReal (t⁻¹ ^ 2) * diffSq χ a) := by
        rw [lintegral_add_right _ hm3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm1, lintegral_const_mul _ hm2, diffSq]
    _ ≤ _ := by
        gcongr
        refine (mul_le_mul_right (hχ.gradConst a) _).trans (le_of_eq ?_)
        rw [ha, enorm_stepVec, ← ofReal_norm_sq, Real.norm_of_nonneg ht.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        have : t⁻¹ ^ 2 * t ^ 2 = 1 := by field_simp
        rw [this, ENNReal.ofReal_one, one_mul]

/-- **Steps 1 and 2 together.**  The number `a'` depends on `χ` and `w`; it belongs to the error of
order `t³` and disappears in the limit `t → 0`.

Proof: `lintegral_product_rule_le` for the trial field; the filled modes of the family `ϑ₁` by
`norm_sub_symLp_shift_sq_le`; both families of patches by `sum_patch_diff_le`; `seaF` and `fillF` by
`lintegral_filled_energy_le` with the weight `χ χ(· + te_l)` (`IsCutoff.weight_props`), and
`enorm_integral_mul_zOf_sq_le` for `|∫ w z|`.  This gives `famEl` for each direction `l`; the
integrability of `ω ξ_l²` is `integrable_famOm_mul_sq` and the sum over `l` is `sum_famEl`.
Replacing the weight by `χ²` costs `∫ |χ χ(· + te_l) - χ²| ≤ t ‖χ‖ B^{1/2}`, which goes into `a'`;
the integrands are bounded by `famCD` (`famEl_le_famE`, `famE_le`). -/
theorem lintegral_trial_diff_le (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ (w d₀ : Pos d → ℝ) (A : ℝ≥0∞),
    IsTrialData w d₀ A → ∀ (χ : Pos d → ℝ) (B : ℝ≥0∞), IsCutoff χ B →
      ∃ a' : ℝ≥0∞, a' ≠ ⊤ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∑ l, ∫⁻ x, ∑ i, ‖(χ (x + stepVec d t l) : ℂ) • trialField w i (x + stepVec d t l) -
            (χ x : ℂ) • trialField w i x‖ₑ ^ 2 ≤
          ‖t‖ₑ ^ 2 * (ENNReal.ofReal (4 * π ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialE w x)) +
            C * (B + A) + a' * ‖t‖ₑ) := by
  set q := ENNReal.ofReal (4 * π ^ 2) with hq
  set r := ENNReal.ofReal (1 + 2 * constR0 d) with hr
  have hB : errB d ≠ ⊤ := by unfold errB; finiteness
  have hA : errA d ≠ ⊤ := by unfold errA; finiteness
  have ht1 : d * (q * errB d + r) ≠ ⊤ := by finiteness
  have ht2 : d * (q * errA d + 1) ≠ ⊤ := by finiteness
  refine ⟨(d * (q * errB d + r) + d * (q * errA d + 1)).toNNReal, fun w d₀ A hw χ B hχ => ?_⟩
  set D := famCD d (theta1 d) + famCD d (theta2 d) with hD
  set P := constPatchErr d (theta1 d) + constPatchErr d (theta2 d) with hP
  have hP0 : 0 ≤ P := add_nonneg (constPatchErr_nonneg _ _) (constPatchErr_nonneg _ _)
  have hD0 : 0 ≤ D := (trialE_nonneg hd w 0).trans (trialE_le hd w 0)
  set X := ∫⁻ x, ENNReal.ofReal (χ x ^ 2) with hX
  have hXt : X ≠ ⊤ := hχ.integrable_sq.lintegral_lt_top.ne
  have hBt := hχ.ne_top
  refine ⟨d * ((q * ENNReal.ofReal D + ENNReal.ofReal P * 2) * (X + B)), by finiteness,
    fun t ht htle => ?_⟩
  have et : ‖t‖ₑ = ENNReal.ofReal t := by rw [← ofReal_norm, Real.norm_of_nonneg ht.le]
  have hT1 : ENNReal.ofReal t ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal htle
  have key : ∀ l, ∫⁻ x, ∑ i, ‖(χ (x + stepVec d t l) : ℂ) • trialField w i (x + stepVec d t l) -
      (χ x : ℂ) • trialField w i x‖ₑ ^ 2 ≤
        ‖t‖ₑ ^ 2 * (q * (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialEl w l x)) +
          ((q * errB d + r) * B + (q * errA d + 1) * A) +
            (q * ENNReal.ofReal D + ENNReal.ofReal P * 2) * (X + B) * ‖t‖ₑ) := fun l => by
    have h1 := lintegral_product_rule_le hd hχ hw.datum (isBesselField_trialField hd hw.ball)
      hw.density (stepVec d t l)
    have h2 := lintegral_weight_trial_le hd hχ hw ht.le htle l
    have h3 := lintegral_weight_change_le hχ (trialEl_nonneg hd w l) (trialEl_le hd w l) ht l
    have h4 := lintegral_weight_change_le hχ (E := fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl) ht l
    simp only [mul_one, one_mul] at h4
    simp only [mul_one] at h2
    have h5 : ∫⁻ x, ENNReal.ofReal (χ x * χ (x + stepVec d t l)) ≤ 2 * (X + B) := by
      refine h4.trans ?_
      rw [two_mul]
      gcongr
      · exact le_self_add
      · exact mul_le_of_le_one_left zero_le hT1
    rw [enorm_stepVec, et] at h1
    rw [et]
    refine (h1.trans (add_le_add_left (h2.trans (add_le_add (mul_le_mul_right
      (add_le_add_left h3 _) _) (mul_le_mul_right h5 _))) _)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * π ^ 2), ENNReal.ofReal_mul hD0,
      ENNReal.ofReal_mul hP0, ENNReal.ofReal_pow ht.le, ENNReal.ofReal_pow ht.le]
    ring
  refine (Finset.sum_le_sum fun l _ => key l).trans ?_
  have hsum : ∑ l, ∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialEl w l x) =
      ∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialE w x) := by
    have hEm : ∀ l, Measurable fun x => ENNReal.ofReal (χ x ^ 2 * trialEl w l x) := fun l =>
      ((hχ.measurable.pow_const 2).mul (continuous_trialEl w l).measurable).ennreal_ofReal
    rw [← lintegral_finsetSum _ fun l _ => hEm l]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ =>
      mul_nonneg (sq_nonneg _) (trialEl_nonneg hd w l x), ← Finset.mul_sum, sum_trialEl hd]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  refine mul_le_mul_right (add_le_add (add_le_add_right (le_trans (le_of_eq ?_)
    (mul_add_mul_le ht1 ht2)) _) (le_of_eq ?_)) _ <;> ring

/-! ## Step 3: the density -/

theorem seaN_uOf_le (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : InBall w) (x : Pos d) :
    ‖seaN d (uOf w x)‖ ≤ seaN d 1 := by
  rw [Real.norm_of_nonneg (seaN_nonneg _ _)]
  refine monotone_seaN d ((le_abs_self _).trans ((abs_uOf_le_theta2 hd hw x).trans ?_))
  linarith [(isThick_theta2 hd).le_eighth]

theorem seaE_uOf_le (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : InBall w) (x : Pos d) :
    ‖seaE d (uOf w x)‖ ≤ seaE d 1 := by
  rw [Real.norm_of_nonneg (seaE_nonneg _ _)]
  refine monotone_seaE d ((le_abs_self _).trans ((abs_uOf_le_theta2 hd hw x).trans ?_))
  linarith [(isThick_theta2 hd).le_eighth]

/-- The weight `f = χ² (Λ² + Λ u)` of Step 3. -/
def wtF (χ w : Pos d → ℝ) (x : Pos d) : ℝ :=
  χ x ^ 2 * (fermiLam d ^ 2 + fermiLam d * uOf w x)

theorem wtF_props (hd : 1 ≤ d) (hχ : IsCutoff χ B) {w d₀ : Pos d → ℝ} {A : ℝ≥0∞}
    (hw : IsTrialData w d₀ A) :
    Measurable (wtF χ w) ∧ (∀ x, |wtF χ w x| ≤ 2 * fermiLam d ^ 2) ∧ Integrable (wtF χ w) ∧
      MemLp (wtF χ w) 2 ∧ IsGradConst (wtF χ w) (ENNReal.ofReal (32 * fermiLam d ^ 4) * B +
        ENNReal.ofReal (2 * fermiLam d ^ 2 * constAu d) * A) := by
  have h0 := one_le_fermiLam d
  have hu : ∀ x, |uOf w x| ≤ 1 / 8 := fun x =>
    (abs_uOf_le_theta2 hd hw.ball x).trans (isThick_theta2 hd).le_eighth
  have hum : Measurable (uOf w) := (continuous_uOf hw.ball.memLp).measurable
  have hgm : Measurable fun x => fermiLam d ^ 2 + fermiLam d * uOf w x :=
    measurable_const.add (measurable_const.mul hum)
  have hm : Measurable (wtF χ w) := (hχ.measurable.pow_const 2).mul hgm
  have hg : ∀ x, |fermiLam d ^ 2 + fermiLam d * uOf w x| ≤ 2 * fermiLam d ^ 2 := fun x => by
    have h1 := abs_le.1 (hu x)
    rw [abs_le]
    constructor <;> nlinarith
  have hχ1 : ∀ x, |χ x ^ 2| ≤ 1 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχ.nonneg x) (hχ.le_one x)
  have hb : ∀ x, |wtF χ w x| ≤ 2 * fermiLam d ^ 2 := fun x => by
    rw [wtF, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)).trans (hg x)
  have hi : Integrable (wtF χ w) := hχ.integrable_sq.mul_bdd (c := 2 * fermiLam d ^ 2)
    hgm.aestronglyMeasurable (.of_forall hg)
  have h2 : MemLp (wtF χ w) 2 := by
    refine MemLp.of_le_mul (c := 2 * fermiLam d ^ 2) hχ.memLp hm.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [wtF, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    refine mul_le_mul (hg x) ?_ (by positivity) (by positivity)
    rw [abs_of_nonneg (hχ.nonneg x)]
    exact pow_le_of_le_one (hχ.nonneg x) (hχ.le_one x) two_ne_zero
  refine ⟨hm, hb, hi, h2, ?_⟩
  have h3 : IsGradConst (fun x => fermiLam d ^ 2 + fermiLam d * uOf w x)
      (ENNReal.ofReal (fermiLam d ^ 2) * (ENNReal.ofReal (constAu d) * A)) := by
    have := (hw.gradConst_u.const_mul (fermiLam d)).add_const (fermiLam d ^ 2)
    simpa only [add_comm] using this
  have h4 := hχ.isGradConst_sq.mul h3 (hχ.measurable.pow_const 2).aestronglyMeasurable (M := 1)
    (N := (2 * fermiLam d ^ 2).toNNReal) (.of_forall fun x => by simpa using hχ1 x)
    (.of_forall fun x => by rw [Real.coe_toNNReal _ (by positivity)]; exact hg x)
  refine h4.mono (le_of_eq ?_)
  have e1 : (((2 * fermiLam d ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * fermiLam d ^ 2) :=
    rfl
  have e2 : ENNReal.ofReal (32 * fermiLam d ^ 4) =
      8 * ENNReal.ofReal (2 * fermiLam d ^ 2) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have e3 : ENNReal.ofReal (2 * fermiLam d ^ 2 * constAu d) =
      2 * (ENNReal.ofReal (fermiLam d ^ 2) * ENNReal.ofReal (constAu d)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, mul_assoc]
  rw [e1, e2, e3, ENNReal.coe_one]
  ring

/-- **Step 3**: `|∫ χ² (Λ² + Λu)(𝗇(u) - ϱ)| ≤ C (B + A)` with `ϱ = R₀ + d₀`, `u = u_w`.

Proof: let `f = χ² (Λ² + Λu)`, `|f| ≤ 2Λ²`, with the gradient constant `32Λ⁴ B + 2Λ² A_u`
(`IsGradConst.mul`).  By `fieldDens_trialField` and `IsTrialData.density`
`ϱ - 𝗇(u) = (1-λ)(D^{ϑ₁}(u) - 𝗇(u)) + λ(D^{ϑ₂}(u) - 𝗇(u)) + 2λ r_A Re z + λ 𝖭(z)`; use
`enorm_integral_famD_sub_le` twice, `enorm_integral_mul_zOf_sq_le` and `lintegral_nonlinZ_le`.
The integrals may be split because `𝗇(u)` is measurable and bounded (`measurable_seaN`,
`monotone_seaN`). -/
theorem enorm_integral_density_le (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ (w d₀ : Pos d → ℝ) (A : ℝ≥0∞),
    IsTrialData w d₀ A → ∀ (χ : Pos d → ℝ) (B : ℝ≥0∞), IsCutoff χ B →
      ‖∫ x, χ x ^ 2 * (fermiLam d ^ 2 + fermiLam d * uOf w x) *
          (seaN d (uOf w x) - (constR0 d + d₀ x))‖ₑ ≤ C * (B + A) := by
  have hl0 := lam_pos hd
  have hl1 := lam_le_half d
  have hr := volA_pos hd
  have h0 := fermiLam_pos d
  set c1 := ENNReal.ofReal (famC d (theta1 d) * (1 + 2 * fermiLam d ^ 2)) with hc1
  set c2 := ENNReal.ofReal (famC d (theta2 d) * (1 + 2 * fermiLam d ^ 2)) with hc2
  set c3 := ENNReal.ofReal (volA d) * (ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * d) with hc3
  set c4 := ENNReal.ofReal (volA d) * ENNReal.ofReal (constZz d) with hc4
  set c5 := ENNReal.ofReal (2 * fermiLam d ^ 2) * (ENNReal.ofReal (13 / 4 * volA d) *
    ENNReal.ofReal (constZz d)) with hc5
  set a1 := ENNReal.ofReal (32 * fermiLam d ^ 4) with ha1
  set a2 := ENNReal.ofReal (2 * fermiLam d ^ 2 * constAu d) with ha2
  set a3 := ENNReal.ofReal (constAu d) with ha3
  have ht1 : (c1 + c2 + c3) * a1 ≠ ⊤ := by finiteness
  have ht2 : (c1 + c2 + c3) * a2 + (c1 + c2) * a3 + c4 + c5 ≠ ⊤ := by finiteness
  refine ⟨_, fun w d₀ A hw χ B hχ => le_trans ?_ (mul_add_mul_le ht1 ht2)⟩
  obtain ⟨fm, fb, fi, f2, fA⟩ := wtF_props hd hχ hw
  have hu := abs_uOf_le_theta2 hd hw.ball
  have hum : Measurable (uOf w) := (continuous_uOf hw.ball.memLp).measurable
  have hn : Measurable fun x => seaN d (uOf w x) := (measurable_seaN d).comp hum
  have hzb : ∀ x, ‖zOf w x‖ ≤ 1 / 2 := fun x =>
    (norm_zOf_le hd w x).trans (boundZ_le_half hd)
  have hN := measurable_nonlinZ (measurable_zOf w)
  have i0 : Integrable fun x => wtF χ w x * seaN d (uOf w x) :=
    fi.mul_bdd (c := seaN d 1) hn.aestronglyMeasurable (.of_forall (seaN_uOf_le hd hw.ball))
  have iD : ∀ {ϑ : ℝ}, IsThick d ϑ →
      Integrable fun x => wtF χ w x * (famD ϑ (uOf w) x - seaN d (uOf w x)) := fun {ϑ} h => by
    have : Integrable fun x => wtF χ w x * famD ϑ (uOf w) x :=
      fi.mul_bdd (c := famCD d ϑ) (continuous_famD ϑ _).aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (famD_nonneg h _ _)]
          exact famD_le h _ _)
    exact (this.sub i0).congr (.of_forall fun x => (mul_sub _ _ _).symm)
  have iz : Integrable fun x => (wtF χ w x : ℂ) * zOf w x :=
    fi.ofReal.mul_bdd (c := 1 / 2) (measurable_zOf w).aestronglyMeasurable (.of_forall hzb)
  have iz' : Integrable fun x => wtF χ w x * (zOf w x).re := by
    have := iz.re
    simpa using this
  have iN : Integrable fun x => wtF χ w x * nonlinZ (zOf w) x :=
    fi.mul_bdd (c := 13 / 4 * volA d * (1 / 2) ^ 2) hN.aestronglyMeasurable
      (.of_forall fun x => abs_nonlinZ_le (measurable_zOf w) le_rfl hzb x)
  have e1 : ∫ x, χ x ^ 2 * (fermiLam d ^ 2 + fermiLam d * uOf w x) *
      (seaN d (uOf w x) - (constR0 d + d₀ x)) =
      -((1 - lam d) * (∫ x, wtF χ w x * (famD (theta1 d) (uOf w) x - seaN d (uOf w x))) +
        lam d * (∫ x, wtF χ w x * (famD (theta2 d) (uOf w) x - seaN d (uOf w x))) +
        lam d * (2 * volA d) * (∫ x, wtF χ w x * (zOf w x).re) +
        lam d * ∫ x, wtF χ w x * nonlinZ (zOf w) x) := by
    have j1 := (iD (isThick_theta1 d)).const_mul (1 - lam d)
    have j2 := (iD (isThick_theta2 hd)).const_mul (lam d)
    have j3 := iz'.const_mul (lam d * (2 * volA d))
    have j4 := iN.const_mul (lam d)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add j1 j2, ← integral_add (integrable_fun_add j1 j2) j3,
      ← integral_add (integrable_fun_add (integrable_fun_add j1 j2) j3) j4, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hw.density] with x hx
    rw [← hx, fieldDens_trialField hd hw.ball]
    simp only [wtF]
    ring
  have b1 := enorm_integral_famD_sub_le (isThick_theta1 d) hum
    (fun x => (hu x).trans (theta2_le_theta1 d)) fm fi fb fA hw.gradConst_u
  have b2 := enorm_integral_famD_sub_le (isThick_theta2 hd) hum hu fm fi fb fA hw.gradConst_u
  have b3 : 2 * ‖∫ x, wtF χ w x * (zOf w x).re‖ₑ ≤
      ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) * (d * (a1 * B + a2 * A)) +
        ENNReal.ofReal (constZz d) * A := by
    refine le_trans ?_ (two_mul_enorm_integral_mul_zOf_le hd hw f2 fA)
    gcongr
    have e : ∫ x, wtF χ w x * (zOf w x).re = (∫ x, (wtF χ w x : ℂ) * zOf w x).re := by
      have := integral_re iz
      simpa using this
    rw [e, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  have b4 : ‖∫ x, wtF χ w x * nonlinZ (zOf w) x‖ₑ ≤ c5 * A := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * fermiLam d ^ 2) * ‖nonlinZ (zOf w) x‖ₑ := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (fb x)
      _ = ENNReal.ofReal (2 * fermiLam d ^ 2) * ∫⁻ x, ‖nonlinZ (zOf w) x‖ₑ :=
          lintegral_const_mul _ hN.eNorm
      _ ≤ ENNReal.ofReal (2 * fermiLam d ^ 2) * (ENNReal.ofReal (13 / 4 * volA d) *
            (ENNReal.ofReal (constZz d) * A)) := by
          gcongr
          exact (lintegral_nonlinZ_le (measurable_zOf w) hzb).trans (by gcongr; exact hw.norm_z)
      _ = _ := by rw [hc5]; ring
  have k : ∀ {c : ℝ} (y : ℝ), 0 ≤ c → c ≤ 1 → ‖c * y‖ₑ ≤ ‖y‖ₑ := fun {c} y h1 h2 => by
    rw [← ofReal_norm, ← ofReal_norm, norm_mul, Real.norm_of_nonneg h1]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) h2)
  have k3 : ‖lam d * (2 * volA d) * (∫ x, wtF χ w x * (zOf w x).re)‖ₑ ≤
      ENNReal.ofReal (volA d) * (2 * ‖∫ x, wtF χ w x * (zOf w x).re‖ₑ) := by
    rw [mul_assoc]
    refine (k _ hl0.le (by linarith)).trans (le_of_eq ?_)
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm (volA d), Real.norm_of_nonneg hr.le,
      ← ofReal_norm (2 : ℝ), Real.norm_ofNat, ENNReal.ofReal_ofNat]
    ring
  rw [e1, eNorm_neg]
  refine (eNorm_add_le _ _).trans ((add_le_add ((eNorm_add_le _ _).trans (add_le_add
    ((eNorm_add_le _ _).trans (add_le_add ((k _ (by linarith) (by linarith)).trans b1)
      ((k _ hl0.le (by linarith)).trans b2))) (k3.trans (mul_le_mul_right b3 _))))
        ((k _ hl0.le (by linarith)).trans b4)).trans (le_of_eq ?_))
  rw [← hc1, ← hc2, hc3, hc4]
  ring

/-! ## Step 4: convexity -/

/-- The tangent inequality for `y ↦ y^p` at `r > 0` (Bernoulli). -/
theorem tangent {p r y : ℝ} (hp : 1 ≤ p) (hr : 0 < r) (hy : 0 ≤ y) :
    r ^ p + p * r ^ (p - 1) * (y - r) ≤ y ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := y / r - 1)
    (by linarith [div_nonneg hy hr.le]) hp
  rw [add_sub_cancel, Real.div_rpow hy hr.le, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_sub_one hr.ne']
  field_simp

/-- `𝖾(s) ≤ K₀ y^{1+2/d} + (Λ² + Λs)(𝗇(s) - y)` for `y ≥ 0` and `|s| ≤ b`. -/
theorem seaE_le (hd : 1 ≤ d) {s y : ℝ} (hs : |s| ≤ potB d) (hy : 0 ≤ y) :
    seaE d s ≤ kinK d * y ^ (1 + 2 / (d : ℝ)) +
      (fermiLam d ^ 2 + fermiLam d * s) * (seaN d s - y) := by
  have h1 := seaN_pos hs
  have h2 := kinK_nonneg d
  have hp : (1 : ℝ) ≤ 1 + 2 / (d : ℝ) := le_add_of_nonneg_right (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (tangent hp h1 hy) h2
  rw [add_sub_cancel_left] at h3
  rw [seaE_eq hd hs, ← kinK_mul_seaN_rpow hd hs]
  linarith

/-- **Step 4, the comparison with the Thomas-Fermi term**: with `ϱ = R₀ + d₀`
`4π² ∫ χ² ((1-λ) E^{ϑ₁}(u) + λ E^{ϑ₂}(u)) ≤ 4π² K₀ ∫ χ² ϱ^{1+2/d} + C (B + A)`.

Proof: `enorm_integral_famE_sub_le` for both families with `f = χ²`, then `seaE_le` at `s = u_w(x)`,
`y = ϱ(x)`, and `enorm_integral_density_le`.  All integrals are finite, because `χ² ∈ L¹` and the
other factors are bounded and measurable (`measurable_seaE`, `monotone_seaE`, `continuous_famE`,
`famE_le`). -/
theorem lintegral_trialE_le (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ (w d₀ : Pos d → ℝ) (A : ℝ≥0∞),
    IsTrialData w d₀ A → ∀ (χ : Pos d → ℝ) (B : ℝ≥0∞), IsCutoff χ B →
      ENNReal.ofReal (4 * π ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialE w x)) ≤
        ENNReal.ofReal (tfConst d) *
          (∫⁻ x, ENNReal.ofReal (χ x) ^ 2 *
            ENNReal.ofReal (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ))) + C * (B + A) := by
  have hl0 := lam_pos hd
  have hl1 := lam_le_half d
  have h0 := fermiLam_pos d
  have hR := constR0_pos d
  obtain ⟨C₃, h3⟩ := enorm_integral_density_le hd
  set c1 := ENNReal.ofReal (famC d (theta1 d) * (1 + 1)) with hc1
  set c2 := ENNReal.ofReal (famC d (theta2 d) * (1 + 1)) with hc2
  set c0 := ENNReal.ofReal (4 * π ^ 2) with hc0
  set a3 := ENNReal.ofReal (constAu d) with ha3
  have ht1 : c0 * ((c1 + c2) * 4 + C₃) ≠ ⊤ := by finiteness
  have ht2 : c0 * ((c1 + c2) * a3 + C₃) ≠ ⊤ := by finiteness
  refine ⟨_, fun w d₀ A hw χ B hχ => le_trans ?_ (add_le_add_right (mul_add_mul_le ht1 ht2) _)⟩
  have hu := abs_uOf_le_theta2 hd hw.ball
  have hum : Measurable (uOf w) := (continuous_uOf hw.ball.memLp).measurable
  have hbd := hw.datum.density_bounds hd
  have hy : ∀ x, 0 ≤ constR0 d + d₀ x := fun x => le_trans (by positivity) (hbd x).1
  have hp : (0 : ℝ) ≤ 1 + 2 / (d : ℝ) := by positivity
  have fi := hχ.integrable_sq
  have fm : Measurable fun x => χ x ^ 2 := hχ.measurable.pow_const 2
  have fb : ∀ x, |χ x ^ 2| ≤ 1 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχ.nonneg x) (hχ.le_one x)
  have iE : Integrable fun x => χ x ^ 2 * seaE d (uOf w x) :=
    fi.mul_bdd (c := seaE d 1) ((measurable_seaE d).comp hum).aestronglyMeasurable
      (.of_forall (seaE_uOf_le hd hw.ball))
  have iF : ∀ {ϑ : ℝ}, IsThick d ϑ →
      Integrable fun x => χ x ^ 2 * (famE ϑ (uOf w) x - seaE d (uOf w x)) := fun {ϑ} h => by
    have : Integrable fun x => χ x ^ 2 * famE ϑ (uOf w) x :=
      fi.mul_bdd (c := famCD d ϑ) (continuous_famE ϑ _).aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (famE_nonneg h _ _)]
          exact famE_le h _ _)
    exact (this.sub iE).congr (.of_forall fun x => (mul_sub _ _ _).symm)
  have im : Measurable fun x => (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ)) :=
    (measurable_const.add hw.datum.measurable).pow_const _
  have iQ : Integrable fun x => χ x ^ 2 * (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ)) :=
    fi.mul_bdd (c := (2 * constR0 d) ^ (1 + 2 / (d : ℝ))) im.aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hy x) _)]
        exact Real.rpow_le_rpow (hy x) (hbd x).2 hp)
  have iJ : Integrable fun x => χ x ^ 2 * (fermiLam d ^ 2 + fermiLam d * uOf w x) *
      (seaN d (uOf w x) - (constR0 d + d₀ x)) := by
    refine (wtF_props hd hχ hw).2.2.1.mul_bdd (c := seaN d 1 + 2 * constR0 d)
      (((measurable_seaN d).comp hum).sub
        (measurable_const.add hw.datum.measurable)).aestronglyMeasurable (.of_forall fun x => ?_)
    refine (norm_sub_le _ _).trans (add_le_add (seaN_uOf_le hd hw.ball x) ?_)
    rw [Real.norm_of_nonneg (hy x)]
    exact (hbd x).2
  have iT : Integrable fun x => χ x ^ 2 * trialE w x :=
    fi.mul_bdd (c := famCD d (theta1 d) + famCD d (theta2 d))
      (continuous_trialE w).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (trialE_nonneg hd _ _)]
        exact trialE_le hd _ _)
  set I1 := ∫ x, χ x ^ 2 * (famE (theta1 d) (uOf w) x - seaE d (uOf w x)) with hI1
  set I2 := ∫ x, χ x ^ 2 * (famE (theta2 d) (uOf w) x - seaE d (uOf w x)) with hI2
  set J := ∫ x, χ x ^ 2 * (fermiLam d ^ 2 + fermiLam d * uOf w x) *
      (seaN d (uOf w x) - (constR0 d + d₀ x)) with hJ
  set Q := ∫ x, χ x ^ 2 * (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ)) with hQ
  have e1 : ∫ x, χ x ^ 2 * trialE w x ≤ kinK d * Q + (‖I1‖ + ‖I2‖ + ‖J‖) := by
    have j1 := (iF (isThick_theta1 d)).const_mul (1 - lam d)
    have j2 := (iF (isThick_theta2 hd)).const_mul (lam d)
    have j3 := iQ.const_mul (kinK d)
    have h4 : ∫ x, χ x ^ 2 * trialE w x ≤ (1 - lam d) * I1 + lam d * I2 + (kinK d * Q + J) := by
      rw [hI1, hI2, hQ, hJ, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2, ← integral_add j3 iJ,
        ← integral_add (integrable_fun_add j1 j2) (integrable_fun_add j3 iJ)]
      refine integral_mono iT (integrable_fun_add (integrable_fun_add j1 j2)
        (integrable_fun_add j3 iJ)) fun x => ?_
      have h5 := mul_le_mul_of_nonneg_left (seaE_le hd (s := uOf w x)
        ((hu x).trans (isThick_theta2 hd).le_potB) (hy x)) (sq_nonneg (χ x))
      simp only [trialE]
      linarith
    have h6 : (1 - lam d) * I1 ≤ ‖I1‖ := by
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans ?_
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h7 : lam d * I2 ≤ ‖I2‖ := by
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) hl0.le).trans ?_
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h8 : J ≤ ‖J‖ := le_abs_self _
    linarith
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hy x) _)
  have e2 : ENNReal.ofReal Q = ∫⁻ x, ENNReal.ofReal (χ x) ^ 2 *
      ENNReal.ofReal (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ)) := by
    rw [hQ, ofReal_integral_eq_lintegral_ofReal iQ
      (.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hy x) _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (hχ.nonneg x),
      ENNReal.ofReal_rpow_of_nonneg (hy x) hp]
  have b1 := enorm_integral_famE_sub_le (isThick_theta1 d) hum
    (fun x => (hu x).trans (theta2_le_theta1 d)) fm fi fb hχ.isGradConst_sq hw.gradConst_u
  have b2 := enorm_integral_famE_sub_le (isThick_theta2 hd) hum hu fm fi fb hχ.isGradConst_sq
    hw.gradConst_u
  have b3 := h3 w d₀ A hw χ B hχ
  rw [← ofReal_integral_eq_lintegral_ofReal iT
    (.of_forall fun x => mul_nonneg (sq_nonneg _) (trialE_nonneg hd _ _)), ← e2]
  have hK := kinK_nonneg d
  calc _ ≤ c0 * (ENNReal.ofReal (kinK d) * ENNReal.ofReal Q + (‖I1‖ₑ + ‖I2‖ₑ + ‖J‖ₑ)) := by
        gcongr
        refine (ENNReal.ofReal_le_ofReal e1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (mul_nonneg hK hQ0) (by positivity), ENNReal.ofReal_mul hK,
          ENNReal.ofReal_add (by positivity) (norm_nonneg _),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
    _ ≤ c0 * (ENNReal.ofReal (kinK d) * ENNReal.ofReal Q + (c1 * (4 * B + a3 * A) +
          c2 * (4 * B + a3 * A) + C₃ * (B + A))) := by
        gcongr
    _ = _ := by
        have e3 : ENNReal.ofReal (tfConst d) = c0 * ENNReal.ofReal (kinK d) := by
          rw [tfConst_eq_kinK, hc0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [e3]
        ring

end

end Kinetic

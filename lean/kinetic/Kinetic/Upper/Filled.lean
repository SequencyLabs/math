/-
Kinetic energy at prescribed density: filled modes that carry high frequencies.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Constants
public import Kinetic.Upper.Field

/-!
# The corrected field (`notes/proof/UPPER.md`, Section 8, Lemmas U13 and U14)

The data are those of the family of thickness `ϑ₂ = theta2 d`.  For `u : ℝ^d → [-ϑ₂, ϑ₂]` and
`z : ℝ^d → ℂ` with `|z| ≤ 1/2` and `ẑ = 0` where `𝔪 = 0` (`IsFilledInput u z`) the *corrected field*
`corrField u z` consists of
* `fillF z x = (1 + conj z(x)) Θ a_A^x`, with `Θ` the multiplication by `(1 - |z|²)^{1/2}`;
* `seaF x = ((ω - 1_A)^{1/2})ˇ^x`;
* `B_n (φ_n^{ϑ₂})^x`, `n ∈ 𝒞`.

* U13 `isBesselField_corrField` (exclusion principle), from the inequality `exclusion` in a Hilbert
  space.
* U14 `fieldDens_corrField`, with the function `nonlinZ z`, and its properties
  `measurable_nonlinZ`, `nonlinZ_congr`, `lintegral_nonlinZ_sub_le`, `abs_nonlinZ_le`,
  `lintegral_nonlinZ_le`.

In UPPER.md `𝖭(z)` is written for `nonlinZ z`, `𝖥_*` for `fillF z`, `𝖥₀` for `seaF`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

/-! ## The inequality in a Hilbert space -/

/-- **The exclusion inequality** (U13, Step 3).  `f₁` is the part of `f` with frequencies in
`𝖤 ∖ A`, `v = P_A((1 + z̄) f)`, `w = z v`. -/
theorem exclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f f₁ v w : H}
    (hvw : ⟪v, w⟫_ℂ = 0) (hg : ⟪v + w, f⟫_ℂ = (‖v‖ : ℂ) ^ 2) (h1 : ⟪v + w, f₁⟫_ℂ = 0)
    (h2 : ⟪f₁, f - f₁⟫_ℂ = 0) : ‖f₁‖ ^ 2 + (‖v‖ ^ 2 - ‖w‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have e1 : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [@norm_add_sq ℂ, hvw]; simp
  have e2 : ‖f‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f - f₁‖ ^ 2 := by
    conv_lhs => rw [show f = f₁ + (f - f₁) by abel]
    rw [@norm_add_sq ℂ, h2]; simp
  have e3 : (⟪v + w, f - f₁⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [inner_sub_right, h1, hg, sub_zero]; norm_cast
  have e4 : 0 ≤ ‖(v + w) - (f - f₁)‖ ^ 2 := by positivity
  rw [@norm_sub_sq ℂ] at e4
  simp only [RCLike.re_eq_complex_re, e3] at e4
  linarith

/-! ## The setting -/

variable {d : ℕ}

/-- The data of a corrected field: a potential `u` with `|u| ≤ ϑ₂` and a complex function `z ∈ L²`
with `|z| ≤ 1/2` everywhere and `ẑ = 0` a.e. where `𝔪 = 0`. -/
structure IsFilledInput (u : Pos d → ℝ) (z : Pos d → ℂ) : Prop where
  measurable_u : Measurable u
  abs_u_le : ∀ x, |u x| ≤ theta2 d
  measurable_z : Measurable z
  memLp_z : MemLp z 2
  norm_z_le : ∀ x, ‖z x‖ ≤ 1 / 2
  gap : ∀ᵐ ξ, mulM d ξ = 0 → (𝓕 (memLp_z.toLp z) : L2C d) ξ = 0

/-- `Θ`, the multiplication by `(1 - |z|²)^{1/2}`. -/
def thetaOp (z : Pos d → ℂ) : L2C d →L[ℂ] L2C d := mulFn fun x => ((√(1 - ‖z x‖ ^ 2) : ℝ) : ℂ)

/-- `𝖥_*(x) = (1 + conj z(x)) Θ a_A^x`. -/
def fillF (z : Pos d → ℂ) (x : Pos d) : L2C d := (1 + conj (z x)) • thetaOp z (shift x (modeA d))

/-- `ω - 1_A` for the family of thickness `ϑ₂`. -/
def seaOm (d : ℕ) (ξ : Pos d) : ℝ := famOm (theta2 d) ξ - (setA d).indicator (fun _ => 1) ξ

/-- `𝖥₀(x) = ((ω - 1_A)^{1/2})ˇ^x`. -/
def seaF (x : Pos d) : L2C d := shift x (symLp fun ξ => ((√(seaOm d ξ) : ℝ) : ℂ))

/-- The **corrected field**. -/
def corrField (u : Pos d → ℝ) (z : Pos d → ℂ) : Option (Option ↥(dirs d)) → Pos d → L2C d
  | none => fillF z
  | some none => seaF
  | some (some n) => fun x => patchB n u (shift x (checkLp (famSym (theta2 d) n)))

/-- `𝖭(z)(x) = r_A |z(x)|² - |1 + z(x)|² ∫ |a_A(y - x)|² |z(y)|² dy`. -/
def nonlinZ (z : Pos d → ℂ) (x : Pos d) : ℝ :=
  volA d * ‖z x‖ ^ 2 - ‖1 + z x‖ ^ 2 * ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2

variable {u : Pos d → ℝ} {z z' : Pos d → ℂ}

theorem seaOm_nonneg (hd : 1 ≤ d) (ξ : Pos d) : 0 ≤ seaOm d ξ := by
  by_cases h : ξ ∈ setA d
  · rw [seaOm, indicator_of_mem h, (mem_setA_props hd h).2.1, sub_self]
  · rw [seaOm, indicator_of_notMem h, sub_zero]
    exact famOm_nonneg (isThick_theta2 hd) ξ

theorem seaOm_le (d : ℕ) (ξ : Pos d) : seaOm d ξ ≤ famOm (theta2 d) ξ :=
  sub_le_self _ (indicator_nonneg (fun _ _ => zero_le_one) ξ)

theorem measurable_seaOm (hd : 1 ≤ d) : Measurable (seaOm d) :=
  (measurable_famOm (isThick_theta2 hd)).sub (measurable_const.indicator (measurableSet_setA d))

theorem integrable_seaOm (hd : 1 ≤ d) : Integrable (seaOm d) :=
  (integrable_famOm (isThick_theta2 hd)).sub
    ((integrable_indicator_iff (measurableSet_setA d)).2
      (integrableOn_const (volume_setA_ne_top d)))

/-- `∫ (ω - 1_A) = ∫ ω - r_A`. -/
theorem integral_seaOm (hd : 1 ≤ d) :
    ∫ ξ, seaOm d ξ = (∫ ξ : Pos d, famOm (theta2 d) ξ) - volA d := by
  have h1 : Integrable ((setA d).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff (measurableSet_setA d)).2 (integrableOn_const (volume_setA_ne_top d))
  simp only [seaOm]
  rw [integral_sub (integrable_famOm (isThick_theta2 hd)) h1,
    integral_indicator_const _ (measurableSet_setA d), smul_eq_mul, mul_one, volA]

/-- The function `ω - 1_A + 𝖳` is `0` on `A` and off `𝖤`, and at most `1`: this is what the last
component leaves for the others in U13, Step 2. -/
theorem seaOm_add_famT_le (hd : 1 ≤ d) (ξ : Pos d) :
    seaOm d ξ + famT (theta2 d) ξ ≤ (setE d \ setA d).indicator (fun _ => 1) ξ := by
  have h := isThick_theta2 hd
  by_cases h1 : ξ ∈ setA d
  · have h2 := mem_setA_props hd h1
    rw [seaOm, indicator_of_mem h1, h2.2.1, h2.2.2.1,
      indicator_of_notMem (fun h3 : ξ ∈ setE d \ setA d => h3.2 h1)]
    norm_num
  · rw [seaOm, indicator_of_notMem h1, sub_zero]
    by_cases h2 : ξ ∈ setE d
    · rw [indicator_of_mem (show ξ ∈ setE d \ setA d from ⟨h2, h1⟩)]
      exact famOm_add_famT_le_one h ξ
    · have h3 := famOm_famT_eq_zero h (not_lt.1 h2)
      rw [h3.1, h3.2, add_zero,
        indicator_of_notMem (fun h4 : ξ ∈ setE d \ setA d => h2 h4.1)]

/-! ## Lemma U13 -/

/-- A measurable function with `|z| ≤ 1` is in `L^∞`. -/
theorem memLp_top_of_norm_le_one (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) :
    MemLp z ∞ (volume : Measure (Pos d)) :=
  memLp_top_of_bound hz.aestronglyMeasurable 1 (.of_forall hzb)

theorem integrable_norm_sq (f : L2C d) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

/-- `‖Θ f‖² = ‖f‖² - ‖z f‖²` for `|z| ≤ 1`. -/
theorem norm_thetaOp_sq (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) (f : L2C d) :
    ‖thetaOp z f‖ ^ 2 = ‖f‖ ^ 2 - ‖mulFn z f‖ ^ 2 := by
  have h1 : MemLp (fun x => ((√(1 - ‖z x‖ ^ 2) : ℝ) : ℂ)) ∞ (volume : Measure (Pos d)) := by
    refine memLp_top_ofReal (a := fun x => √(1 - ‖z x‖ ^ 2)) (C := 1) ?_ fun x => ?_
    · exact (measurable_const.sub (hz.norm.pow_const 2)).sqrt
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  rw [eq_sub_iff_add_eq, norm_sq_eq_integral, norm_sq_eq_integral, norm_sq_eq_integral,
    ← integral_add (integrable_norm_sq _) (integrable_norm_sq _)]
  refine integral_congr_ae ?_
  filter_upwards [mulFn_ae h1 f, mulFn_ae (memLp_top_of_norm_le_one hz hzb) f] with x h2 h3
  have h4 : 0 ≤ 1 - ‖z x‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hzb x))
  rw [thetaOp, h2, h3, norm_smul, norm_smul, mul_pow, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt h4]
  ring

/-- `‖Θ f‖ ≤ ‖f‖`. -/
theorem norm_thetaOp_le (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) (f : L2C d) :
    ‖thetaOp z f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [norm_thetaOp_sq hz hzb]
  exact sub_le_self _ (sq_nonneg _)

/-- U13, Step 1: `1_𝖤(p) (z v) = 0` if the transform of `v` lives on `A`.  Proof:
`fourier_product_ae_eq_zero` with the sets `{𝔪 ≠ 0}` and `A`, and `add_notMem_setE`. -/
theorem fourier_mul_filled_eq_zero (hd : 1 ≤ d) (h : IsFilledInput u z) {v : L2C d}
    (hv : ∀ᵐ ξ, ξ ∉ setA d → (𝓕 v : L2C d) ξ = 0) :
    ∀ᵐ ξ, ξ ∈ setE d → (𝓕 (mulFn z v) : L2C d) ξ = 0 := by
  have hz : MemLp z ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_norm_le_one h.measurable_z fun x => (h.norm_z_le x).trans (by norm_num)
  refine fourier_product_ae_eq_zero (f := h.memLp_z.toLp z) (g := v)
    (A := {ξ | mulM d ξ ≠ 0}) (B := setA d) ?_ ?_ hv fun ξ hξ a ha b hb hab => ?_
  · filter_upwards [mulFn_ae hz v, h.memLp_z.coeFn_toLp] with x h1 h2
    rw [h1, h2, smul_eq_mul]
  · filter_upwards [h.gap] with ξ h1 h2
    exact h1 (not_not.1 h2)
  · refine add_notMem_setE hd hb ha ?_
    rwa [add_comm, hab]

/-- Elements of `L²` whose transforms have disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_fourier {f g : L2C d}
    (h : ∀ᵐ ξ, (𝓕 f : L2C d) ξ = 0 ∨ (𝓕 g : L2C d) ξ = 0) : ⟪f, g⟫_ℂ = 0 := by
  have h1 := inner_fourierMul (m := fun _ => (1 : ℂ)) (memLp_top_const 1) f g
  rw [fourierMul_one, one_apply_eq_self] at h1
  rw [h1, ← integral_zero (Pos d) ℂ]
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ h2
  rcases h2 with h2 | h2 <;> simp [h2]

/-- `⟨P f, f⟩ = ‖P f‖²` for the projection `P = 1_X(p)`. -/
theorem inner_fourierMul_indicator {X : Set (Pos d)} (hX : MeasurableSet X) (f : L2C d) :
    ⟪fourierMul (X.indicator fun _ => 1) f, f⟫_ℂ =
      (‖fourierMul (X.indicator fun _ => 1) f‖ : ℂ) ^ 2 := by
  set P : L2C d →L[ℂ] L2C d := fourierMul (X.indicator fun _ => 1) with hP
  have h1 : P (P f) = P f := (fourierMul_indicator_eq_self_iff hX).2
    (fourier_fourierMul_eq_zero (fun ξ hξ => indicator_of_notMem hξ _) f)
  have h2 : ∀ a b, ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := fun a b => by
    rw [hP, inner_fourierMul_left]
    congr 3
    funext ξ
    by_cases h : ξ ∈ X <;> simp [h]
  calc ⟪P f, f⟫_ℂ = ⟪P (P f), f⟫_ℂ := by rw [h1]
    _ = ⟪P f, P f⟫_ℂ := h2 _ _
    _ = _ := inner_self_eq_norm_sq_to_K _

/-- For a measurable set `X`: `∫ 1_X |ĝ|² = ‖1_X(p) g‖²`. -/
theorem lintegral_indicator_fourier {X : Set (Pos d)} (hX : MeasurableSet X) (f : L2C d) :
    ∫⁻ ξ, ENNReal.ofReal (X.indicator (fun _ => 1) ξ) * ‖(𝓕 f : L2C d) ξ‖ₑ ^ 2 =
      ‖fourierMul (X.indicator fun _ => 1) f‖ₑ ^ 2 := by
  rw [← lintegral_fourier_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_fourierMul_ae (memLp_top_indicator hX) f] with ξ h1
  rw [h1]
  by_cases h : ξ ∈ X <;> simp [h]

/-- U13, Steps 2 and 3 for the classes: with `v = 1_A(p) ((1 + z̄) g)` and `g₁ = 1_{𝖤 ∖ A}(p) g`,
`‖g₁‖² + ‖v‖² - ‖z v‖² ≤ ‖g‖²`. -/
theorem exclusion_classes (hd : 1 ≤ d) (h : IsFilledInput u z) (g : L2C d) {v g₁ : L2C d}
    (hv : v = fourierMul ((setA d).indicator fun _ => 1) (mulFn (fun x => 1 + conj (z x)) g))
    (hg₁ : g₁ = fourierMul ((setE d \ setA d).indicator fun _ => 1) g) :
    ‖g₁‖ ^ 2 + (‖v‖ ^ 2 - ‖mulFn z v‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  have hz : MemLp z ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_norm_le_one h.measurable_z fun x => (h.norm_z_le x).trans (by norm_num)
  have hX : MeasurableSet (setE d \ setA d) := (measurableSet_setE d).diff (measurableSet_setA d)
  have sv : ∀ᵐ ξ, ξ ∉ setA d → (𝓕 v : L2C d) ξ = 0 := by
    rw [hv]
    exact fourier_fourierMul_eq_zero (fun ξ hξ => indicator_of_notMem hξ _) _
  have sg : ∀ᵐ ξ, ξ ∉ setE d \ setA d → (𝓕 g₁ : L2C d) ξ = 0 := by
    rw [hg₁]
    exact fourier_fourierMul_eq_zero (fun ξ hξ => indicator_of_notMem hξ _) _
  have sw := fourier_mul_filled_eq_zero hd h sv
  refine exclusion ?_ ?_ ?_ ?_
  · refine inner_eq_zero_of_fourier ?_
    filter_upwards [sv, sw] with ξ h1 h2
    by_cases hA : ξ ∈ setA d
    · exact Or.inr (h2 (mem_setA_props hd hA).2.2.2)
    · exact Or.inl (h1 hA)
  · have h1 : mulFn (fun x => 1 + conj (z x)) g = g + mulFn (fun x => conj (z x)) g := by
      rw [mulFn_add (memLp_top_const 1) (memLp_top_conj_iff.2 hz), mulFn_one, add_apply,
        one_apply_eq_self]
    have h2 := inner_fourierMul_indicator (measurableSet_setA d)
      (mulFn (fun x => 1 + conj (z x)) g)
    rw [← hv, h1, inner_add_right, ← inner_mulFn_left] at h2
    rw [inner_add_left, h2]
  · rw [inner_add_left]
    have h1 : ⟪v, g₁⟫_ℂ = 0 := by
      refine inner_eq_zero_of_fourier ?_
      filter_upwards [sv, sg] with ξ h1 h2
      by_cases hA : ξ ∈ setA d
      · exact Or.inr (h2 fun h3 => h3.2 hA)
      · exact Or.inl (h1 hA)
    have h2 : ⟪mulFn z v, g₁⟫_ℂ = 0 := by
      refine inner_eq_zero_of_fourier ?_
      filter_upwards [sw, sg] with ξ h1 h2
      by_cases hE : ξ ∈ setE d
      · exact Or.inl (h1 hE)
      · exact Or.inr (h2 fun h3 => hE h3.1)
    rw [h1, h2, add_zero]
  · have h1 := inner_fourierMul_indicator hX g
    rw [← hg₁] at h1
    rw [inner_sub_right, h1, inner_self_eq_norm_sq_to_K]
    exact sub_self _

/-- U13, Step 2, the last component: `∫ g(x) 𝖥_*(x) dx = Θ v`. -/
theorem integral_smul_fillF (h : IsFilledInput u z) {g : Pos d → ℂ} (h1 : Integrable g)
    (h2 : MemLp g 2) : ∫ x, g x • fillF z x =
      thetaOp z (fourierMul ((setA d).indicator fun _ => 1)
        (mulFn (fun x => 1 + conj (z x)) (h2.toLp g))) := by
  have hz : MemLp z ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_norm_le_one h.measurable_z fun x => (h.norm_z_le x).trans (by norm_num)
  have hc : MemLp (fun x => 1 + conj (z x)) ∞ (volume : Measure (Pos d)) :=
    memLp_top_add (memLp_top_const 1) (memLp_top_conj_iff.2 hz)
  have hF := fourier_modeA_ae d
  have hF' : MemLp (fun ξ => (𝓕 (modeA d) : L2C d) ξ) ∞ volume :=
    (memLp_congr_ae hF).2 (memLp_top_indicator (measurableSet_setA d))
  have h3 : Integrable fun x => (1 + conj (z x)) * g x := by
    refine h1.bdd_mul (c := 2) hc.aestronglyMeasurable (.of_forall fun x => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_conj]
    linarith [h.norm_z_le x]
  have h4 : MemLp (fun x => (1 + conj (z x)) * g x) 2 := hc.mul h2
  have h5 : h4.toLp _ = mulFn (fun x => 1 + conj (z x)) (h2.toLp g) := by
    refine Lp.ext ?_
    filter_upwards [h4.coeFn_toLp, mulFn_ae hc (h2.toLp g), h2.coeFn_toLp] with x e1 e2 e3
    rw [e1, e2, e3, smul_eq_mul]
  have h6 := integral_smul_component (thetaOp z) hF' h3 h4
  rw [h5, fourierMul_congr hF] at h6
  exact h6

/-- Every component of the corrected field is strongly measurable and bounded. -/
theorem corrField_regular (h : IsFilledInput u z) (a : Option (Option ↥(dirs d))) :
    StronglyMeasurable (corrField u z a) ∧ ∃ M : ℝ, ∀ x, ‖corrField u z a x‖ ≤ M := by
  rcases a with _ | _ | n
  · have hc : Measurable fun x => 1 + conj (z x) :=
      measurable_const.add (Complex.continuous_conj.measurable.comp h.measurable_z)
    refine ⟨stronglyMeasurable_component hc _ _, _, norm_component_le (C := 2) (fun x => ?_) _ _⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_conj]
    linarith [h.norm_z_le x]
  · exact ⟨(continuous_shift _).stronglyMeasurable, _, fun x =>
      (LinearIsometryEquiv.norm_map _ _).le⟩
  · refine ⟨((patchB (n : Pos d) u).continuous.comp (continuous_shift _)).stronglyMeasurable,
      ‖checkLp (famSym (theta2 d) (n : Pos d))‖, fun x => ?_⟩
    exact (norm_patchB_apply_le (n : Pos d) u _).trans_eq (LinearIsometryEquiv.norm_map _ _)

/-- **Lemma U13 (exclusion principle)**: the corrected field is a Bessel field.

Proof: for `g ∈ L¹ ∩ L²` let `v = 1_A(p) ((1 + z̄) g)`, `g₁ = 1_{𝖤 ∖ A}(p) g`.  By
`integral_smul_component` the component `fillF z` gives `‖Θ v‖² = ‖v‖² - ‖z v‖²`
(`norm_thetaOp_sq`); by `lintegral_multiplier_component`, `sum_patchB_bessel_le` and
`seaOm_add_famT_le` the others give at most `‖g₁‖²`.  The orthogonality relations in `exclusion`
follow from `fourier_mul_filled_eq_zero` and the disjoint supports of the transforms. -/
theorem isBesselField_corrField (hd : 1 ≤ d) (h : IsFilledInput u z) :
    IsBesselField (corrField u z) := by
  refine ⟨fun a => (corrField_regular h a).1, ?_, fun g h1 h2 => ?_⟩
  · choose M hM using fun a => (corrField_regular h a).2
    obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
    exact ⟨C, fun a x => (hM a x).trans (hC (mem_range_self a))⟩
  have hT := isThick_theta2 hd
  have hX : MeasurableSet (setE d \ setA d) := (measurableSet_setE d).diff (measurableSet_setA d)
  set G : L2C d := h2.toLp g with hG
  set v : L2C d := fourierMul ((setA d).indicator fun _ => 1)
    (mulFn (fun x => 1 + conj (z x)) G) with hv
  set g₁ : L2C d := fourierMul ((setE d \ setA d).indicator fun _ => 1) G with hg₁
  have key := exclusion_classes hd h G hv hg₁
  have hzb : ∀ x, ‖z x‖ ≤ 1 := fun x => (h.norm_z_le x).trans (by norm_num)
  have hen : ∀ f : L2C d, ‖f‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := fun f => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e1 : ‖∫ x, g x • fillF z x‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2 - ‖mulFn z v‖ ^ 2) := by
    rw [integral_smul_fillF h h1 h2, hen, norm_thetaOp_sq h.measurable_z hzb]
  have e2 : ‖∫ x, g x • seaF x‖ₑ ^ 2 + ∑ n : ↥(dirs d),
      ‖∫ x, g x • patchB n u (shift x (checkLp (famSym (theta2 d) n)))‖ₑ ^ 2 ≤ ‖g₁‖ₑ ^ 2 := by
    have hm : Measurable fun ξ => ‖(𝓕 G : L2C d) ξ‖ₑ ^ 2 :=
      (Lp.stronglyMeasurable (𝓕 G : L2C d)).measurable.eNorm.pow_const 2
    have hm' : Measurable fun ξ => ENNReal.ofReal (seaOm d ξ) * ‖(𝓕 G : L2C d) ξ‖ₑ ^ 2 :=
      (measurable_seaOm hd).ennreal_ofReal.mul hm
    simp only [seaF]
    rw [lintegral_multiplier_component (measurable_seaOm hd) (seaOm_nonneg hd)
      (fun ξ => (seaOm_le d ξ).trans (famOm_le_one hT ξ)) (integrable_seaOm hd) h1 h2]
    refine (add_le_add_right (sum_patchB_bessel_le hT u h1 h2) _).trans ?_
    rw [← lintegral_add_left hm', hg₁, ← lintegral_indicator_fourier hX]
    refine lintegral_mono fun ξ => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (seaOm_nonneg hd ξ) (famT_nonneg _ ξ)]
    gcongr
    exact seaOm_add_famT_le hd ξ
  have e3 : ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (‖G‖ ^ 2) := by
    rw [← hen, lp_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have e4 : 0 ≤ ‖v‖ ^ 2 - ‖mulFn z v‖ ^ 2 := by
    rw [← norm_thetaOp_sq h.measurable_z hzb]
    exact sq_nonneg _
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [corrField]
  rw [e1, e3]
  refine (add_le_add_right e2 _).trans ?_
  rw [hen, ← ENNReal.ofReal_add e4 (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## Lemma U14 -/

/-- `‖Θ a_A^x‖² = r_A - ∫ |a_A(y - x)|² |z(y)|² dy`, at every `x`. -/
theorem norm_thetaOp_shift_sq (hz : Measurable z) (hzb : ∀ x, ‖z x‖ ≤ 1) (x : Pos d) :
    ‖thetaOp z (shift x (modeA d))‖ ^ 2 =
      volA d - ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2 := by
  rw [norm_thetaOp_sq hz hzb, LinearIsometryEquiv.norm_map, norm_modeA_sq, norm_sq_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mulFn_ae (memLp_top_of_norm_le_one hz hzb) (shift x (modeA d)),
    shift_ae x (modeA d)] with y h1 h2
  rw [h1, h2, norm_smul, mul_pow, mul_comm]

/-- `|1 + z|² = 1 + 2 Re z + |z|²`. -/
theorem norm_one_add_sq (w : ℂ) : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  ring

/-- **Lemma U14, the density of the corrected field**, at every `x`. -/
theorem fieldDens_corrField (hd : 1 ≤ d) (h : IsFilledInput u z) (x : Pos d) :
    fieldDens (corrField u z) x =
      famD (theta2 d) u x + 2 * volA d * (z x).re + nonlinZ z x := by
  have h1 : ∑ n : ↥(dirs d), respF (n : Pos d) (famSym (theta2 d) (n : Pos d)) u x =
      ∑ n ∈ dirs d, respF n (famSym (theta2 d) n) u x :=
    Finset.sum_coe_sort (dirs d) fun n => respF n (famSym (theta2 d) n) u x
  have h2 : ‖fillF z x‖ ^ 2 =
      ‖1 + z x‖ ^ 2 * (volA d - ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2) := by
    rw [fillF, norm_smul, mul_pow, norm_thetaOp_shift_sq h.measurable_z
      fun y => (h.norm_z_le y).trans (by norm_num)]
    congr 2
    rw [← Complex.norm_conj (1 + z x), map_add, map_one]
  have h3 : ‖seaF x‖ ^ 2 = (∫ ξ : Pos d, famOm (theta2 d) ξ) - volA d := by
    rw [seaF, LinearIsometryEquiv.norm_map, norm_symLp_sqrt_sq (measurable_seaOm hd)
      (seaOm_nonneg hd) (integrable_seaOm hd), integral_seaOm hd]
  rw [fieldDens, Fintype.sum_option, Fintype.sum_option]
  simp only [corrField, norm_patchB_shift_sq]
  rw [h1, h2, h3, famD, nonlinZ, norm_one_add_sq]
  ring

/-- `∫ |a_A(y - x)|² |z(y)|² dy`, the integral in `𝖭(z)`. -/
def massA (z : Pos d → ℂ) (x : Pos d) : ℝ := ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2

theorem measurable_modeA (d : ℕ) : Measurable (modeA d : Pos d → ℂ) :=
  (Lp.stronglyMeasurable (modeA d)).measurable

theorem measurable_massA (hz : Measurable z) : Measurable (massA z) := by
  have h1 : Measurable fun p : Pos d × Pos d => ‖modeA d (p.2 - p.1)‖ ^ 2 * ‖z p.2‖ ^ 2 :=
    (((measurable_modeA d).comp (measurable_snd.sub measurable_fst)).norm.pow_const 2).mul
      ((hz.comp measurable_snd).norm.pow_const 2)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- `∫ |a_A(y - x)|² dy = r_A`, with integrability. -/
theorem integral_modeA_sub (x : Pos d) : Integrable (fun y => ‖modeA d (y - x)‖ ^ 2) ∧
    ∫ y, ‖modeA d (y - x)‖ ^ 2 = volA d := by
  refine ⟨(integrable_norm_sq (modeA d)).comp_sub_right x, ?_⟩
  rw [integral_sub_right_eq_self (fun y => ‖modeA d y‖ ^ 2) x, ← norm_sq_eq_integral,
    norm_modeA_sq]

/-- `∫ |a_A(y - x)|² f(y) dy` for bounded measurable `f ≥ 0`: integrability, and its value in
`[0,∞]` in the form of a convolution. -/
theorem modeA_average {f : Pos d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {C : ℝ}
    (hC : ∀ y, f y ≤ C) (x : Pos d) :
    Integrable (fun y => ‖modeA d (y - x)‖ ^ 2 * f y) ∧
      0 ≤ ∫ y, ‖modeA d (y - x)‖ ^ 2 * f y ∧
      ∫ y, ‖modeA d (y - x)‖ ^ 2 * f y ≤ volA d * C ∧
      ENNReal.ofReal (∫ y, ‖modeA d (y - x)‖ ^ 2 * f y) =
        ∫⁻ y, ‖modeA d y‖ₑ ^ 2 * ENNReal.ofReal (f (x + y)) := by
  obtain ⟨h1, h2⟩ := integral_modeA_sub (d := d) x
  have h3 : Integrable (fun y => ‖modeA d (y - x)‖ ^ 2 * f y) :=
    h1.mul_bdd (c := C) hf.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_of_nonneg (hf0 y)]; exact hC y)
  have h4 : ∀ y, 0 ≤ ‖modeA d (y - x)‖ ^ 2 * f y := fun y => mul_nonneg (sq_nonneg _) (hf0 y)
  refine ⟨h3, integral_nonneg h4, ?_, ?_⟩
  · rw [← h2, ← integral_mul_const]
    exact integral_mono h3 (h1.mul_const C) fun y => mul_le_mul_of_nonneg_left (hC y) (sq_nonneg _)
  · rw [ofReal_integral_eq_lintegral_ofReal h3 (.of_forall h4),
      ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun y => ?_
    rw [add_sub_cancel_left, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]

/-- `∫ |a_A|² = r_A` in `[0,∞]`. -/
theorem lintegral_modeA (d : ℕ) : ∫⁻ y, ‖modeA d y‖ₑ ^ 2 = ENNReal.ofReal (volA d) := by
  rw [← lp_enorm_sq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_modeA_sq]

theorem volA_nonneg (d : ℕ) : 0 ≤ volA d := measureReal_nonneg

/-- `|1 + w|² ≤ 9/4` for `|w| ≤ 1/2`. -/
theorem norm_one_add_sq_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖1 + w‖ ^ 2 ≤ 9 / 4 := by
  have h1 : ‖1 + w‖ ≤ 3 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  calc ‖1 + w‖ ^ 2 ≤ (3 / 2) ^ 2 := by gcongr
    _ = 9 / 4 := by norm_num

/-- `𝖭(z)` is measurable. -/
theorem measurable_nonlinZ (hz : Measurable z) : Measurable (nonlinZ z) := by
  exact (measurable_const.mul (hz.norm.pow_const 2)).sub
    (((measurable_const.add hz).norm.pow_const 2).mul (measurable_massA hz))

/-- `𝖭(z)` depends on the class of `z` only, up to null sets. -/
theorem nonlinZ_congr (h : z =ᵐ[volume] z') : nonlinZ z =ᵐ[volume] nonlinZ z' := by
  have h1 : ∀ x, ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2 =
      ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z' y‖ ^ 2 := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hy]
  filter_upwards [h] with x hx
  rw [nonlinZ, nonlinZ, h1, hx]

/-- Translations: `𝖭(z(· + a)) = 𝖭(z)(· + a)`. -/
theorem nonlinZ_shift (z : Pos d → ℂ) (a x : Pos d) :
    nonlinZ (fun y => z (y + a)) x = nonlinZ z (x + a) := by
  have h := integral_add_right_eq_self (μ := volume)
    (fun y => ‖modeA d (y - (x + a))‖ ^ 2 * ‖z y‖ ^ 2) a
  simp only [add_sub_add_right_eq_sub] at h
  rw [nonlinZ, nonlinZ, h]

theorem nonlinZ_zero (x : Pos d) : nonlinZ (fun _ : Pos d => (0 : ℂ)) x = 0 := by
  simp [nonlinZ]

/-- The pointwise part of the Lipschitz bound, with `D = |z - z'|` and the average of `D`. -/
theorem abs_nonlinZ_sub_le (hz : Measurable z) (hz' : Measurable z') {Z : ℝ}
    (hZ : Z ≤ 1 / 2) (h : ∀ x, ‖z x‖ ≤ Z) (h' : ∀ x, ‖z' x‖ ≤ Z) (x : Pos d) :
    |nonlinZ z x - nonlinZ z' x| ≤ (2 * Z + 3 * Z ^ 2) * (volA d * ‖z x - z' x‖) +
      9 / 2 * Z * ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y - z' y‖ := by
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (h x)
  have hr := volA_nonneg d
  have hsq : ∀ {w : Pos d → ℂ}, (∀ x, ‖w x‖ ≤ Z) → ∀ y, ‖w y‖ ^ 2 ≤ Z ^ 2 := fun hw y =>
    pow_le_pow_left₀ (norm_nonneg _) (hw y) 2
  have a1 := modeA_average (hz.norm.pow_const 2) (fun y => sq_nonneg _) (hsq h) x
  have a2 := modeA_average (hz'.norm.pow_const 2) (fun y => sq_nonneg _) (hsq h') x
  have a3 := modeA_average (hz.sub hz').norm (fun y => norm_nonneg _) (C := 2 * Z)
    (fun y => (norm_sub_le _ _).trans (by linarith [h y, h' y])) x
  have hd2 : ∀ y, |‖z y‖ ^ 2 - ‖z' y‖ ^ 2| ≤ 2 * Z * ‖z y - z' y‖ := fun y => by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith [h y, h' y]) (abs_norm_sub_norm_le _ _) (abs_nonneg _)
      (by linarith)
  have b1 : |(∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2) -
      ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z' y‖ ^ 2| ≤
        2 * Z * ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y - z' y‖ := by
    rw [← integral_sub a1.1 a2.1, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (a3.1.const_mul _) (.of_forall fun y => ?_)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd2 y) (sq_nonneg _)
  have b2 : |‖1 + z x‖ ^ 2 - ‖1 + z' x‖ ^ 2| ≤ 3 * ‖z x - z' x‖ := by
    have c1 : ∀ {w : ℂ}, ‖w‖ ≤ Z → ‖1 + w‖ ≤ 3 / 2 := fun {w} hw => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith
    have c2 := abs_norm_sub_norm_le (1 + z x) (1 + z' x)
    rw [add_sub_add_left_eq_sub] at c2
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith [c1 (h x), c1 (h' x)]) c2 (abs_nonneg _) (by norm_num)
  have b3 := norm_one_add_sq_le ((h x).trans hZ)
  have b4 := hd2 x
  unfold nonlinZ
  set I := ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2
  set I' := ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z' y‖ ^ 2
  set K := ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y - z' y‖
  set D := ‖z x - z' x‖
  have e : volA d * ‖z x‖ ^ 2 - ‖1 + z x‖ ^ 2 * I - (volA d * ‖z' x‖ ^ 2 - ‖1 + z' x‖ ^ 2 * I') =
      volA d * (‖z x‖ ^ 2 - ‖z' x‖ ^ 2) - ‖1 + z x‖ ^ 2 * (I - I') -
        (‖1 + z x‖ ^ 2 - ‖1 + z' x‖ ^ 2) * I' := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sq_nonneg ‖1 + z x‖),
    abs_of_nonneg a2.2.1]
  have t1 : volA d * |‖z x‖ ^ 2 - ‖z' x‖ ^ 2| ≤ volA d * (2 * Z * D) := by gcongr
  have t2 : ‖1 + z x‖ ^ 2 * |I - I'| ≤ 9 / 4 * (2 * Z * K) := by gcongr
  have t3 : |‖1 + z x‖ ^ 2 - ‖1 + z' x‖ ^ 2| * I' ≤ 3 * D * (volA d * Z ^ 2) :=
    mul_le_mul b2 a2.2.2.1 a2.2.1 (by positivity)
  linarith

/-- **Lemma U14, Lipschitz bound**: `‖𝖭(z) - 𝖭(z')‖ ≤ 8 r_A Z ‖z - z'‖` for `|z|, |z'| ≤ Z ≤ 1/2`.

Proof: `| |z|² - |z'|² | ≤ 2Z |z - z'|`, `| |1+z|² - |1+z'|² | ≤ 3 |z - z'|`, `|1+z|² ≤ 9/4`, and
`lintegral_young_sq` with the kernel `y ↦ |a_A(-y)|²` of mass `r_A`. -/
theorem lintegral_nonlinZ_sub_le (hz : Measurable z) (hz' : Measurable z') {Z : ℝ}
    (hZ : Z ≤ 1 / 2) (h : ∀ x, ‖z x‖ ≤ Z) (h' : ∀ x, ‖z' x‖ ≤ Z) :
    ∫⁻ x, ‖nonlinZ z x - nonlinZ z' x‖ₑ ^ 2 ≤
      ENNReal.ofReal (8 * volA d * Z) ^ 2 * ∫⁻ x, ‖z x - z' x‖ₑ ^ 2 := by
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (h 0)
  have hr := volA_nonneg d
  set a : ℝ := 2 * Z + 3 * Z ^ 2 with ha
  set b : ℝ := 9 / 2 * Z with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a + b ≤ 8 * Z := by nlinarith
  have hD : Measurable fun x => ‖z x - z' x‖ := (hz.sub hz').norm
  have a3 := fun x => modeA_average (d := d) hD (fun y => norm_nonneg _) (C := 2 * Z)
    (fun y => (norm_sub_le _ _).trans (by linarith [h y, h' y])) x
  have hp : ∀ x, ‖nonlinZ z x - nonlinZ z' x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((a + b) * a * volA d ^ 2) * ‖z x - z' x‖ₑ ^ 2 +
        ENNReal.ofReal ((a + b) * b) *
          (∫⁻ y, ‖modeA d y‖ₑ ^ 2 * ‖z (x + y) - z' (x + y)‖ₑ) ^ 2 := fun x => by
    have h1 := abs_nonlinZ_sub_le hz hz' hZ h h' x
    rw [← ha, ← hb] at h1
    have h2 := (a3 x).2.2.2
    simp only [ofReal_norm] at h2
    rw [← h2]
    set K := ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y - z' y‖
    have hK : 0 ≤ K := (a3 x).2.1
    rw [← ofReal_norm (z x - z' x), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow hK, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_)
    have h3 : 0 ≤ a * b * (volA d * ‖z x - z' x‖ - K) ^ 2 := by positivity
    linarith
  have hk : Measurable fun y => ‖modeA d y‖ₑ ^ 2 := (measurable_modeA d).eNorm.pow_const 2
  have hy := lintegral_young_sq_add (d := d) hk.aemeasurable
    (f := fun y => ‖z y - z' y‖ₑ) (hz.sub hz').eNorm.aemeasurable
  rw [lintegral_modeA] at hy
  refine (lintegral_mono hp).trans ?_
  have hm : Measurable fun x => ‖z x - z' x‖ₑ ^ 2 := (hz.sub hz').eNorm.pow_const 2
  rw [lintegral_add_left (hm.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_right hy _) _).trans ?_
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  gcongr
  calc (a + b) * a * volA d ^ 2 + (a + b) * b * volA d ^ 2 = (a + b) ^ 2 * volA d ^ 2 := by ring
    _ ≤ (8 * Z) ^ 2 * volA d ^ 2 := by gcongr
    _ = _ := by ring

/-- `|𝖭(z)| ≤ r_A |z|² + (9/4) ∫ |a_A(y - x)|² |z(y)|² dy` for `|z| ≤ 1/2`. -/
theorem abs_nonlinZ_le_add (h : ∀ x, ‖z x‖ ≤ 1 / 2) (x : Pos d) :
    |nonlinZ z x| ≤ volA d * ‖z x‖ ^ 2 +
      9 / 4 * ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2 := by
  have h1 : 0 ≤ ∫ y, ‖modeA d (y - x)‖ ^ 2 * ‖z y‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 := volA_nonneg d
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  gcongr
  exact norm_one_add_sq_le (h x)

/-- **Lemma U14, sup bound**: `|𝖭(z)| ≤ (13/4) r_A Z²`. -/
theorem abs_nonlinZ_le (hz : Measurable z) {Z : ℝ} (hZ : Z ≤ 1 / 2) (h : ∀ x, ‖z x‖ ≤ Z)
    (x : Pos d) : |nonlinZ z x| ≤ 13 / 4 * volA d * Z ^ 2 := by
  have h1 := abs_nonlinZ_le_add (fun x => (h x).trans hZ) x
  have h2 := (modeA_average (d := d) (hz.norm.pow_const 2) (fun y => sq_nonneg _)
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (h y) 2) x).2.2.1
  have h3 : volA d * ‖z x‖ ^ 2 ≤ volA d * Z ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 2) (volA_nonneg d)
  linarith

/-- **Lemma U14, `L¹` bound**: `‖𝖭(z)‖₁ ≤ (13/4) r_A ‖z‖²`. -/
theorem lintegral_nonlinZ_le (hz : Measurable z) (h : ∀ x, ‖z x‖ ≤ 1 / 2) :
    ∫⁻ x, ‖nonlinZ z x‖ₑ ≤ ENNReal.ofReal (13 / 4 * volA d) * ∫⁻ x, ‖z x‖ₑ ^ 2 := by
  have hr := volA_nonneg d
  have hsq : ∀ y, ENNReal.ofReal (‖z y‖ ^ 2) = ‖z y‖ₑ ^ 2 := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hp : ∀ x, ‖nonlinZ z x‖ₑ ≤ ENNReal.ofReal (volA d) * ‖z x‖ₑ ^ 2 +
      ENNReal.ofReal (9 / 4) * ∫⁻ y, ‖modeA d y‖ₑ ^ 2 * ‖z (x + y)‖ₑ ^ 2 := fun x => by
    have h2 := modeA_average (d := d) (hz.norm.pow_const 2) (fun y => sq_nonneg _)
      (fun y => pow_le_pow_left₀ (norm_nonneg _) (h y) 2) x
    have h3 := h2.2.2.2
    simp only [hsq] at h3
    rw [← h3, ← hsq, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) h2.2.1), ← ofReal_norm,
      Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_nonlinZ_le_add h x)
  have hk : Measurable fun y => ‖modeA d y‖ₑ ^ 2 := (measurable_modeA d).eNorm.pow_const 2
  have hm : Measurable fun p : Pos d × Pos d => ‖modeA d p.2‖ₑ ^ 2 * ‖z (p.1 + p.2)‖ₑ ^ 2 :=
    (hk.comp measurable_snd).mul
      ((hz.comp (measurable_fst.add measurable_snd)).eNorm.pow_const 2)
  have hT : ∫⁻ x, ∫⁻ y, ‖modeA d y‖ₑ ^ 2 * ‖z (x + y)‖ₑ ^ 2 =
      ENNReal.ofReal (volA d) * ∫⁻ x, ‖z x‖ₑ ^ 2 := by
    rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_modeA, ← lintegral_mul_const _ hk]
    refine lintegral_congr fun y => ?_
    have hy : Measurable fun x => ‖z (x + y)‖ₑ ^ 2 :=
      (hz.comp (measurable_add_const y)).eNorm.pow_const 2
    rw [lintegral_const_mul _ hy,
      lintegral_add_right_eq_self (fun x => ‖z x‖ₑ ^ 2) y]
  refine (lintegral_mono hp).trans (le_of_eq ?_)
  rw [lintegral_add_left ((hz.eNorm.pow_const 2).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hT, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hr (by positivity)]
  congr 2
  ring

end Kinetic

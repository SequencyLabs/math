/-
Kinetic energy at prescribed density: fields of vectors that satisfy a Bessel inequality.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Bessel
public import Kinetic.Upper.Family

/-!
# Fields (`notes/proof/UPPER.md`, Definition U9, Lemmas U10 and U11)

A *field* is a finite family `F : ι → ℝ^d → L²` of bounded measurable functions with values in
`L² = L2C d`.  Its density is `fieldDens F x = ∑ ‖F a x‖²`.  It is a *Bessel field*
(`IsBesselField F`) if `∑_a ‖∫ g(x) F_a(x) dx‖² ≤ ‖g‖²` for all `g ∈ L¹ ∩ L²`.

* U10 (a), for `x ↦ c(x) B φ^x`: `stronglyMeasurable_component`, `norm_component_le`,
  `integral_smul_component`.
* U10 (b): `IsBesselField.mix`, `fieldDens_mix`, for `mixField l F G`, the family of all
  `√(1-l) F_a` and `√l G_b`.
* U10 (c): `IsBesselField.exists_orbitals`.
* U10 (d): `norm_shift_sub_shift_add_le`.
* U11: `patchB n u` with `patchB* patchB = patchG n u`; `lintegral_multiplier_component` and
  `sum_patchB_bessel_le` are the two parts of the refined inequality; `famField ϑ u` is the field
  of the family, with `isBesselField_famField` and `fieldDens_famField`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-! ## Definition U9 -/

/-- The density `∑_a ‖F_a(x)‖²` of a field. -/
def fieldDens {ι : Type} [Fintype ι] (F : ι → Pos d → L2C d) (x : Pos d) : ℝ := ∑ a, ‖F a x‖ ^ 2

/-- A finite family of bounded measurable functions with values in `L²` that satisfies
`∑_a ‖∫ g(x) F_a(x) dx‖² ≤ ‖g‖²` for all `g ∈ L¹ ∩ L²`. -/
structure IsBesselField {ι : Type} [Fintype ι] (F : ι → Pos d → L2C d) : Prop where
  stronglyMeasurable : ∀ a, StronglyMeasurable (F a)
  bounded : ∃ M : ℝ, ∀ a x, ‖F a x‖ ≤ M
  bessel : ∀ g : Pos d → ℂ, Integrable g → MemLp g 2 →
    ∑ a, ‖∫ x, g x • F a x‖ₑ ^ 2 ≤ ∫⁻ x, ‖g x‖ₑ ^ 2

section Rules

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → Pos d → L2C d} {G : κ → Pos d → L2C d}

theorem fieldDens_nonneg (F : ι → Pos d → L2C d) (x : Pos d) : 0 ≤ fieldDens F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem IsBesselField.measurable_fieldDens (hF : IsBesselField F) : Measurable (fieldDens F) :=
  Finset.measurable_fun_sum _ fun a _ => (hF.stronglyMeasurable a).norm.measurable.pow_const 2

/-! ## Lemma U10 (a): components -/

/-- `x ↦ c(x) B φ^x` is strongly measurable. -/
theorem stronglyMeasurable_component {c : Pos d → ℂ} (hc : Measurable c)
    (B : L2C d →L[ℂ] L2C d) (φ : L2C d) : StronglyMeasurable fun x => c x • B (shift x φ) :=
  hc.stronglyMeasurable.smul (B.continuous.comp (continuous_shift φ)).stronglyMeasurable

theorem norm_component_le {c : Pos d → ℂ} {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    (B : L2C d →L[ℂ] L2C d) (φ : L2C d) (x : Pos d) :
    ‖c x • B (shift x φ)‖ ≤ C * (‖B‖ * ‖φ‖) := by
  rw [norm_smul]
  have h1 : ‖B (shift x φ)‖ ≤ ‖B‖ * ‖φ‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using B.le_opNorm (shift x φ)
  gcongr
  · exact (norm_nonneg _).trans (hC x)
  · exact hC x

/-- **U10 (a)**: `∫ g(x) c(x) B φ^x dx = B φ̂(p) (c g)` for `g ∈ L¹ ∩ L²`, bounded measurable `c`
and bounded `φ̂`.  Proof: `integral_smul_shift` and `ContinuousLinearMap.integral_comp_comm`. -/
theorem integral_smul_component {c : Pos d → ℂ} (B : L2C d →L[ℂ] L2C d) {φ : L2C d}
    (hφ : MemLp (fun ξ => (𝓕 φ : L2C d) ξ) ∞ volume) {g : Pos d → ℂ}
    (h1 : Integrable fun x => c x * g x) (h2 : MemLp (fun x => c x * g x) 2) :
    ∫ x, g x • (c x • B (shift x φ)) =
      B (fourierMul (fun ξ => (𝓕 φ : L2C d) ξ) (h2.toLp _)) := by
  rw [← integral_smul_shift hφ h1 h2, ← B.integral_comp_comm (integrable_smul_shift h1 φ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul, smul_smul, mul_comm]

/-! ## Lemma U10 (b): mixtures -/

/-- The list of all `√(1-l) F_a` and `√l G_b`. -/
def mixField (l : ℝ) (F : ι → Pos d → L2C d) (G : κ → Pos d → L2C d) : ι ⊕ κ → Pos d → L2C d :=
  Sum.elim (fun a x => ((√(1 - l) : ℝ) : ℂ) • F a x) fun b x => ((√l : ℝ) : ℂ) • G b x

theorem norm_sqrt_smul_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {l : ℝ}
    (hl : 0 ≤ l) (v : H) : ‖((√l : ℝ) : ℂ) • v‖ ^ 2 = l * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl]

/-- **U10 (b)**: the density of a mixture. -/
theorem fieldDens_mix {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (F : ι → Pos d → L2C d)
    (G : κ → Pos d → L2C d) (x : Pos d) :
    fieldDens (mixField l F G) x = (1 - l) * fieldDens F x + l * fieldDens G x := by
  simp only [fieldDens, mixField, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    norm_sqrt_smul_sq (sub_nonneg.2 hl1), norm_sqrt_smul_sq hl0, Finset.mul_sum]

/-- **U10 (b)**: a mixture of two Bessel fields is a Bessel field. -/
theorem IsBesselField.mix (hF : IsBesselField F) (hG : IsBesselField G) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : IsBesselField (mixField l F G) := by
  have key : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {r : ℝ}, 0 ≤ r → ∀ v : H,
      ‖((√r : ℝ) : ℂ) • v‖ₑ ^ 2 = ENNReal.ofReal r * ‖v‖ₑ ^ 2 := by
    intro H _ _ r hr v
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hr, norm_sqrt_smul_sq hr]
  refine ⟨?_, ?_, fun g h1 h2 => ?_⟩
  · rintro (a | b)
    · exact (stronglyMeasurable_const (b := ((√(1 - l) : ℝ) : ℂ))).smul (hF.stronglyMeasurable a)
    · exact (stronglyMeasurable_const (b := ((√l : ℝ) : ℂ))).smul (hG.stronglyMeasurable b)
  · obtain ⟨M, hM⟩ := hF.bounded
    obtain ⟨N, hN⟩ := hG.bounded
    refine ⟨√(1 - l) * |M| + √l * |N|, ?_⟩
    have h3 : ∀ r : ℝ, ‖((√r : ℝ) : ℂ)‖ = √r := fun r => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    rintro (a | b) x
    · simp only [mixField, Sum.elim_inl]
      rw [norm_smul, h3]
      have : ‖F a x‖ ≤ |M| := (hM a x).trans (le_abs_self _)
      have h4 : 0 ≤ √l * |N| := by positivity
      have h5 := Real.sqrt_nonneg (1 - l)
      nlinarith
    · simp only [mixField, Sum.elim_inr]
      rw [norm_smul, h3]
      have : ‖G b x‖ ≤ |N| := (hN b x).trans (le_abs_self _)
      have h4 : 0 ≤ √(1 - l) * |M| := by positivity
      have h5 := Real.sqrt_nonneg l
      nlinarith
  · rw [Fintype.sum_sum_type]
    simp only [mixField, Sum.elim_inl, Sum.elim_inr, smul_comm (g _), integral_smul]
    simp only [key (sub_nonneg.2 hl1), key hl0, ← Finset.mul_sum]
    calc _ ≤ ENNReal.ofReal (1 - l) * (∫⁻ x, ‖g x‖ₑ ^ 2) +
          ENNReal.ofReal l * ∫⁻ x, ‖g x‖ₑ ^ 2 :=
          add_le_add (mul_le_mul_right (hF.bessel g h1 h2) _)
            (mul_le_mul_right (hG.bessel g h1 h2) _)
      _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
          rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hl1) hl0, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]

/-! ## Lemma U10 (c): from a field to a family of functions -/

/-- **U10 (c)**: the coefficients of a Bessel field in a countable Hilbert basis.  The family `ψ`
does not depend on the cutoff `χ` in the last statement.

Proof: `ψ (a, i) x = ⟨o_i, F_a(x)⟩` for a Hilbert basis `o` (`exists_hilbertBasis`,
`countable_basis`); Parseval; `∫ conj(ψ) g = ⟨∫ conj(g) F_a, o_i⟩`; Tonelli. -/
theorem IsBesselField.exists_orbitals (hF : IsBesselField F) :
    ∃ (κ : Type) (_ : Countable κ) (ψ : κ → Pos d → ℂ),
      (∀ i, Measurable (ψ i)) ∧ (∃ M : ℝ, ∀ i x, ‖ψ i x‖ ≤ M) ∧
      (∀ g : Pos d → ℂ, Integrable g → MemLp g 2 →
        ∑' i, ‖∫ x, conj (ψ i x) * g x‖ₑ ^ 2 ≤ ∫⁻ x, ‖g x‖ₑ ^ 2) ∧
      (∀ x, ∑' i, ‖ψ i x‖ₑ ^ 2 = ENNReal.ofReal (fieldDens F x)) ∧
      ∀ χ : Pos d → ℝ, Measurable χ → ∀ z : Pos d,
        ∑' i, diffSq (fun x => (χ x : ℂ) * ψ i x) z =
          ∫⁻ x, ∑ a, ‖(χ (x + z) : ℂ) • F a (x + z) - (χ x : ℂ) • F a x‖ₑ ^ 2 := by
  obtain ⟨s, o, -⟩ := exists_hilbertBasis ℂ (L2C d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (L2C d) := Lp.SecondCountableTopology
  have hs : Countable s := countable_basis o
  obtain ⟨M, hM⟩ := hF.bounded
  have hsum (f : ι × s → ℝ≥0∞) : ∑' i, f i = ∑ a, ∑' i, f (a, i) := by
    rw [tsum_prod', tsum_fintype]
  have hmeas (i : s) {f : Pos d → L2C d} (hf : StronglyMeasurable f) :
      Measurable fun x => ⟪o i, f x⟫_ℂ :=
    ((innerSL ℂ (o i)).continuous.comp_stronglyMeasurable hf).measurable
  refine ⟨ι × s, inferInstance, fun i x => ⟪o i.2, F i.1 x⟫_ℂ,
    fun i => hmeas i.2 (hF.stronglyMeasurable i.1), ⟨M, fun i x => ?_⟩, fun g h1 h2 => ?_,
    fun x => ?_, fun χ hχ z => ?_⟩
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [o.orthonormal.1, one_mul]
    exact hM i.1 x
  · have h1' : Integrable fun x => conj (g x) :=
      (Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff).2 h1
    have h2' : MemLp (fun x => conj (g x)) 2 := h2.star
    have key (a : ι) (i : s) : ‖∫ x, conj ⟪o i, F a x⟫_ℂ * g x‖ₑ =
        ‖⟪o i, ∫ x, conj (g x) • F a x⟫_ℂ‖ₑ := by
      have h3 : Integrable fun x => conj (g x) • F a x :=
        h1'.smul_bdd M (hF.stronglyMeasurable a).aestronglyMeasurable (.of_forall (hM a))
      rw [← integral_inner h3, ← RCLike.eNorm_conj, ← integral_conj]
      congr 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_mul, RCLike.conj_conj, inner_smul_right, mul_comm]
    rw [hsum]
    simp only [key, o.tsum_eNorm_inner_sq]
    refine (hF.bessel _ h1' h2').trans (le_of_eq ?_)
    simp only [RCLike.eNorm_conj]
  · rw [hsum]
    simp only [o.tsum_eNorm_inner_sq]
    rw [fieldDens, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    simp only [ofReal_norm_sq]
  · have hD (a : ι) : StronglyMeasurable
        fun x => (χ (x + z) : ℂ) • F a (x + z) - (χ x : ℂ) • F a x := by
      have h3 : StronglyMeasurable fun x => (χ x : ℂ) • F a x :=
        (Complex.measurable_ofReal.comp hχ).stronglyMeasurable.smul (hF.stronglyMeasurable a)
      exact (h3.comp_measurable (measurable_add_const z)).sub h3
    have key (a : ι) (i : s) : diffSq (fun x => (χ x : ℂ) * ⟪o i, F a x⟫_ℂ) z =
        ∫⁻ x, ‖⟪o i, (χ (x + z) : ℂ) • F a (x + z) - (χ x : ℂ) • F a x⟫_ℂ‖ₑ ^ 2 := by
      simp only [diffSq, inner_sub_right, inner_smul_right]
    rw [hsum, lintegral_finsetSum _ fun a _ => (hD a).eNorm.pow_const 2]
    simp only [key]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← lintegral_tsum fun i => ((hmeas i (hD a)).eNorm.pow_const 2).aemeasurable]
    simp only [o.tsum_eNorm_inner_sq]

end Rules

/-! ## Lemma U10 (d): difference quotients of translates -/

/-- `|e^{iy} - 1 - iy| ≤ y² / 2` for real `y`. -/
theorem norm_exp_mul_I_sub_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
  have pos : ∀ y : ℝ, 0 ≤ y →
      ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
    intro y hy
    have hd (t : ℝ) : HasDerivAt
        (fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I)
        (Complex.exp (t * Complex.I) * (1 * Complex.I) - 1 * Complex.I) t := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (h1.cexp.sub_const 1).sub h1
    have hB (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa using this
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (B' := fun t => t) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (by simp) hB (fun t ht => ?_) (right_mem_Icc.2 hy)
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [one_mul, ← sub_one_mul, norm_mul, Complex.norm_I, mul_one, mul_comm (t : ℂ)]
    simpa [abs_of_nonneg ht.1] using h2
  rcases le_total 0 y with hy | hy
  · exact pos y hy
  · have h := pos (-y) (neg_nonneg.2 hy)
    rw [← RCLike.norm_conj] at h
    simpa [← Complex.exp_conj, sub_eq_add_neg] using h

/-- **U10 (d)**: if `φ̂ = 0` off `|ξ| ≤ ϱ` and `φ_l` has the transform `ξ_l φ̂`, then
`‖φ^{x+te_l} - φ^x + 2πit (φ_l)^x‖ ≤ 2π² t² ϱ² ‖φ‖`.

Proof: `fourier_shift_ae`, Plancherel, and `|e(s) - 1 - 2πis| ≤ 2π² s²`. -/
theorem norm_shift_sub_shift_add_le {φ φl : L2C d} {l : Fin d} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hφ : ∀ᵐ ξ, ϱ < ‖ξ‖ → (𝓕 φ : L2C d) ξ = 0)
    (hl : ∀ᵐ ξ, (𝓕 φl : L2C d) ξ = (ξ l : ℂ) * (𝓕 φ : L2C d) ξ) (t : ℝ) (x : Pos d) :
    ‖shift (x + t • EuclideanSpace.single l 1) φ - shift x φ +
      (2 * π * t * Complex.I : ℂ) • shift x φl‖ ≤ 2 * π ^ 2 * t ^ 2 * ϱ ^ 2 * ‖φ‖ := by
  set v : L2C d := shift (x + t • EuclideanSpace.single l 1) φ - shift x φ +
      (2 * π * t * Complex.I : ℂ) • shift x φl with hv
  have hF : (𝓕 v : L2C d) = 𝓕 (shift (x + t • EuclideanSpace.single l 1) φ) - 𝓕 (shift x φ) +
      (2 * π * t * Complex.I : ℂ) • 𝓕 (shift x φl) := by
    have h (f : L2C d) : (𝓕 f : L2C d) = Lp.fourierTransformₗᵢ (Pos d) ℂ f := rfl
    simp only [h, hv, map_add, map_sub, map_smul]
  have hn (f : L2C d) : ‖(𝓕 f : L2C d)‖ = ‖f‖ := Lp.norm_fourier_eq f
  rw [← hn v, ← hn φ]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  rw [hF]
  filter_upwards [hφ, hl, fourier_shift_ae (x + t • EuclideanSpace.single l 1) φ,
    fourier_shift_ae x φ, fourier_shift_ae x φl,
    Lp.coeFn_add (𝓕 (shift (x + t • EuclideanSpace.single l 1) φ) - 𝓕 (shift x φ) : L2C d)
      ((2 * π * t * Complex.I : ℂ) • 𝓕 (shift x φl)),
    Lp.coeFn_sub (𝓕 (shift (x + t • EuclideanSpace.single l 1) φ) : L2C d) (𝓕 (shift x φ)),
    Lp.coeFn_smul (2 * π * t * Complex.I : ℂ) (𝓕 (shift x φl) : L2C d)]
    with ξ h1 h2 h3 h4 h5 h6 h7 h8
  rw [h6, Pi.add_apply, h7, h8, Pi.sub_apply, Pi.smul_apply, h3, h4, h5, h2]
  simp only [smul_eq_mul]
  set w := (𝓕 φ : L2C d) ξ
  by_cases hξ : ϱ < ‖ξ‖
  · rw [h1 hξ]
    simp
  have hi : inner ℝ (x + t • EuclideanSpace.single l (1 : ℝ)) ξ = inner ℝ x ξ + t * ξ l := by
    rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have e1 : (Real.fourierChar (-inner ℝ (x + t • EuclideanSpace.single l (1 : ℝ)) ξ) : ℂ) =
      Real.fourierChar (-inner ℝ x ξ) * Complex.exp ((-(2 * π * (t * ξ l)) : ℝ) * Complex.I) := by
    rw [hi, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : (Real.fourierChar (-inner ℝ (x + t • EuclideanSpace.single l (1 : ℝ)) ξ) : ℂ) * w -
      Real.fourierChar (-inner ℝ x ξ) * w +
      2 * π * t * Complex.I * (Real.fourierChar (-inner ℝ x ξ) * ((ξ l : ℂ) * w)) =
      Real.fourierChar (-inner ℝ x ξ) *
        (Complex.exp ((-(2 * π * (t * ξ l)) : ℝ) * Complex.I) - 1 -
          (-(2 * π * (t * ξ l)) : ℝ) * Complex.I) * w := by
    rw [e1]
    push_cast
    ring
  rw [e2, norm_mul, norm_mul, Circle.norm_coe, one_mul]
  refine mul_le_mul_of_nonneg_right ((norm_exp_mul_I_sub_le _).trans ?_) (norm_nonneg w)
  have h9 : |ξ l| ≤ ϱ := (by simpa using PiLp.norm_apply_le ξ l : |ξ l| ≤ ‖ξ‖).trans (not_lt.1 hξ)
  have h10 : ξ l ^ 2 ≤ ϱ ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hϱ).2 h9
  calc (-(2 * π * (t * ξ l))) ^ 2 / 2 = 2 * π ^ 2 * t ^ 2 * ξ l ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ## Lemma U11: the field of a family -/

/-- `B_n` with `B_n* B_n = 𝖦_n(u)`. -/
def patchB (n : Pos d) (u : Pos d → ℝ) : L2C d →L[ℂ] L2C d := opSqrt (patchG n u)

/-- `‖B_n f‖² = ⟨f, 𝖦_n(u) f⟩`. -/
theorem norm_patchB_sq (n : Pos d) (u : Pos d → ℝ) (f : L2C d) :
    ‖patchB n u f‖ ^ 2 = (⟪f, patchG n u f⟫_ℂ).re := norm_sqrt_sq (patchG_nonneg n u) f

/-- `‖B_n φ^x‖² = F_φ(u)(x)`. -/
theorem norm_patchB_shift_sq (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (x : Pos d) :
    ‖patchB n u (shift x (checkLp φ))‖ ^ 2 = respF n φ u x := norm_patchB_sq n u _

theorem norm_patchB_apply_le (n : Pos d) (u : Pos d → ℝ) (f : L2C d) : ‖patchB n u f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [norm_patchB_sq]
  exact re_inner_negProj_le _ f

/-- `√m ∈ L²` for `0 ≤ m ∈ L¹`. -/
theorem memLp_ofReal_sqrt {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmi : Integrable m) : MemLp (fun ξ => ((√(m ξ) : ℝ) : ℂ)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.measurable_ofReal.comp hm.sqrt).aestronglyMeasurable).2 (hmi.congr ?_)
  refine .of_forall fun ξ => ?_
  simp only [Function.comp_apply]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm0 ξ)]

/-- `‖m(p) f‖² = ∫ |m|² |f̂|²` in `[0,∞]`. -/
theorem enorm_fourierMul_sq {m : Pos d → ℂ} (hm : MemLp m ∞ (volume : Measure (Pos d)))
    (f : L2C d) : ‖fourierMul m f‖ₑ ^ 2 = ∫⁻ ξ, ‖m ξ‖ₑ ^ 2 * ‖(𝓕 f : L2C d) ξ‖ₑ ^ 2 := by
  rw [← lintegral_fourier_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_fourierMul_ae hm f] with ξ h
  rw [h, smul_eq_mul, eNorm_mul, mul_pow]

/-- A component `x ↦ (√m)ˇ^x` contributes `∫ m |ĝ|²` to the Bessel sum, for `0 ≤ m ≤ 1`, `m ∈ L¹`.
Proof: `integral_smul_shift`, `fourier_symLp_ae`, `lintegral_fourier_enorm_sq`. -/
theorem lintegral_multiplier_component {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hm1 : ∀ ξ, m ξ ≤ 1) (hmi : Integrable m) {g : Pos d → ℂ} (h1 : Integrable g)
    (h2 : MemLp g 2) :
    ‖∫ x, g x • shift x (symLp fun ξ => ((√(m ξ) : ℝ) : ℂ))‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (m ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
  have h3 := fourier_symLp_ae (memLp_ofReal_sqrt hm hm0 hmi)
  have h4 : MemLp (fun ξ => ((√(m ξ) : ℝ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
    memLp_top_ofReal hm.sqrt (C := 1) fun ξ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (hm1 ξ)
  rw [integral_smul_shift ((memLp_congr_ae h3).2 h4) h1 h2, fourierMul_congr h3,
    enorm_fourierMul_sq h4]
  refine lintegral_congr fun ξ => ?_
  rw [enorm_sqrt_sq (hm0 ξ)]

/-- `‖(√m)ˇ‖² = ∫ m`. -/
theorem norm_symLp_sqrt_sq {m : Pos d → ℝ} (hm : Measurable m) (hm0 : ∀ ξ, 0 ≤ m ξ)
    (hmi : Integrable m) : ‖(symLp fun ξ => ((√(m ξ) : ℝ) : ℂ) : L2C d)‖ ^ 2 = ∫ ξ, m ξ := by
  rw [norm_symLp_sq (memLp_ofReal_sqrt hm hm0 hmi)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only []
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm0 ξ)]

variable {ϑ : ℝ}

/-- **U11, the patches**: they contribute at most `∫ 𝖳_ϑ |ĝ|²` to the Bessel sum. -/
theorem sum_patchB_bessel_le (h : IsThick d ϑ) (u : Pos d → ℝ) {g : Pos d → ℂ}
    (h1 : Integrable g) (h2 : MemLp g 2) :
    ∑ n : ↥(dirs d), ‖∫ x, g x • patchB n u (shift x (checkLp (famSym ϑ n)))‖ₑ ^ 2 ≤
      ∫⁻ ξ, ENNReal.ofReal (famT ϑ ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
  have hm : Measurable fun ξ => ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable (𝓕 (h2.toLp g) : L2C d)).measurable.eNorm.pow_const 2
  have key (n : Pos d) : ‖∫ x, g x • patchB n u (shift x (checkLp (famSym ϑ n)))‖ₑ ^ 2 ≤
      ∫⁻ ξ, ENNReal.ofReal (famPhi ϑ n ξ ^ 2) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
    have h3 := fourier_checkLp_ae (famSym ϑ n)
    have h4 : MemLp (famSym ϑ n) ∞ (volume : Measure (Pos d)) := memLp_top_schwartz _
    have h5 : ∫ x, g x • patchB n u (shift x (checkLp (famSym ϑ n))) =
        patchB n u (fourierMul (famSym ϑ n) (h2.toLp g)) := by
      rw [← fourierMul_congr h3, ← integral_smul_shift ((memLp_congr_ae h3).2 h4) h1 h2,
        ← (patchB n u).integral_comp_comm (integrable_smul_shift h1 _)]
      simp only [map_smul]
    rw [h5]
    calc _ ≤ ‖fourierMul (famSym ϑ n) (h2.toLp g)‖ₑ ^ 2 := by
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_patchB_apply_le n u _)
      _ = _ := by
          rw [enorm_fourierMul_sq h4]
          refine lintegral_congr fun ξ => ?_
          rw [famSym_apply h, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc _ ≤ ∑ n : ↥(dirs d),
        ∫⁻ ξ, ENNReal.ofReal (famPhi ϑ n ξ ^ 2) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 :=
        Finset.sum_le_sum fun n _ => key n
    _ = ∑ n ∈ dirs d,
        ∫⁻ ξ, ENNReal.ofReal (famPhi ϑ n ξ ^ 2) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 :=
        Finset.sum_coe_sort (dirs d) fun n =>
          ∫⁻ ξ, ENNReal.ofReal (famPhi ϑ n ξ ^ 2) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2
    _ = _ := by
        rw [← lintegral_finsetSum]
        · refine lintegral_congr fun ξ => ?_
          rw [famT, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]
        · intro n _
          exact (((contDiff_famPhi h n).continuous.measurable.pow_const 2).ennreal_ofReal).mul hm

/-- The field of a family: the filled modes `(√ω_ϑ)ˇ^x` and the patches `B_n (φ_n^ϑ)^x`. -/
def famField (ϑ : ℝ) (u : Pos d → ℝ) : Option ↥(dirs d) → Pos d → L2C d
  | none => fun x => shift x (symLp fun ξ => ((√(famOm ϑ ξ) : ℝ) : ℂ))
  | some n => fun x => patchB n u (shift x (checkLp (famSym ϑ n)))

/-- **Lemma U11**: the density of `famField ϑ u` is `D^ϑ(u)`. -/
theorem fieldDens_famField (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) :
    fieldDens (famField ϑ u) x = famD ϑ u x := by
  have h1 : ∑ n : ↥(dirs d), respF (n : Pos d) (famSym ϑ (n : Pos d)) u x =
      ∑ n ∈ dirs d, respF n (famSym ϑ n) u x :=
    Finset.sum_coe_sort (dirs d) fun n => respF n (famSym ϑ n) u x
  rw [fieldDens, Fintype.sum_option]
  simp only [famField, norm_patchB_shift_sq, LinearIsometryEquiv.norm_map]
  rw [h1, norm_symLp_sqrt_sq (measurable_famOm h) (famOm_nonneg h) (integrable_famOm h), famD]

/-- **Lemma U11**: `famField ϑ u` is a Bessel field. -/
theorem isBesselField_famField (h : IsThick d ϑ) (u : Pos d → ℝ) :
    IsBesselField (famField ϑ u) := by
  have key : ∀ (n : ↥(dirs d)) x, ‖patchB n u (shift x (checkLp (famSym ϑ n)))‖ ≤
      ‖checkLp (famSym ϑ (n : Pos d))‖ := fun n x => by
    simpa only [LinearIsometryEquiv.norm_map] using
      norm_patchB_apply_le (n : Pos d) u (shift x (checkLp (famSym ϑ n)))
  refine ⟨?_, ?_, fun g h1 h2 => ?_⟩
  · rintro (_ | n)
    · exact (continuous_shift _).stronglyMeasurable
    · exact ((patchB (n : Pos d) u).continuous.comp (continuous_shift _)).stronglyMeasurable
  · refine ⟨‖(symLp fun ξ => ((√(famOm ϑ ξ) : ℝ) : ℂ) : L2C d)‖ +
      ∑ n : ↥(dirs d), ‖checkLp (famSym ϑ (n : Pos d))‖, ?_⟩
    have h3 : 0 ≤ ∑ n : ↥(dirs d), ‖checkLp (famSym ϑ (n : Pos d))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rintro (_ | n) x
    · simp only [famField, LinearIsometryEquiv.norm_map]
      linarith
    · refine (key n x).trans (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
      exact Finset.single_le_sum (f := fun n : ↥(dirs d) => ‖checkLp (famSym ϑ (n : Pos d))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ n)
  · rw [Fintype.sum_option]
    simp only [famField]
    rw [lintegral_multiplier_component (measurable_famOm h) (famOm_nonneg h) (famOm_le_one h)
      (integrable_famOm h) h1 h2]
    have hm : Measurable fun ξ => ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 :=
      (Lp.stronglyMeasurable (𝓕 (h2.toLp g) : L2C d)).measurable.eNorm.pow_const 2
    calc _ ≤ (∫⁻ ξ, ENNReal.ofReal (famOm ϑ ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2) +
          ∫⁻ ξ, ENNReal.ofReal (famT ϑ ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
          gcongr
          exact sum_patchB_bessel_le h u h1 h2
      _ = ∫⁻ ξ, ENNReal.ofReal (famOm ϑ ξ + famT ϑ ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
          have hm' : Measurable fun ξ =>
              ENNReal.ofReal (famOm ϑ ξ) * ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 :=
            (measurable_famOm h).ennreal_ofReal.mul hm
          rw [← lintegral_add_left hm']
          refine lintegral_congr fun ξ => ?_
          rw [ENNReal.ofReal_add (famOm_nonneg h ξ) (famT_nonneg ϑ ξ), add_mul]
      _ ≤ ∫⁻ ξ, ‖(𝓕 (h2.toLp g) : L2C d) ξ‖ₑ ^ 2 := by
          refine lintegral_mono fun ξ => mul_le_of_le_one_left (zero_le) ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (famOm_add_famT_le_one h ξ)
      _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
          rw [lintegral_fourier_enorm_sq, lp_enorm_sq]
          refine lintegral_congr_ae ?_
          filter_upwards [h2.coeFn_toLp] with x hx
          rw [hx]

end Kinetic

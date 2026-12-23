module

public import NextOrder.Examples.Defs
public import NextOrder.Stub.X1
public import NextOrder.Stub.K1

/-!
# The gap argument: one step (node X04)

Setting: `PhaseData`, that is a measure space `Om` with `ω > 0`, `S ≥ s₀ > 0` and `μ ∈ {0,1}`, and a
direction `ψ ∈ L²`.  `Gt` is the variation `G_t(ξ) = ∫ ω² 𝖡₂(-ξS/(2π) + μ/2 - tψ/ω) dκ`, and `Ng` is
the sum `N_g(ξ) = ∑_{k ≥ 1} k⁻¹ ∫ ωψ (-1)^{kμ} g(kS) e^{-ikξS} dκ`.

**Statement** (`gap_step`).  If for every `t` and `η > 0` one has `G_t(ξ) ≤ A t² + η` for all large
`ξ`, then `N_g(ξ) → 0` for `g(b) = χ^(b - β)`, where `β ≥ 0` and `χ` is a smoothing kernel with
`χ^(s) = 0` for `|s| ≥ s₀`.

**Proof.**
* `integral_kernel_bern2`, `integral_kernel_Gt`: in `∫ χ(x) e^{iβx} G_t(x+ξ) dx` only the terms
  `1 ≤ k ≤ K` of the Fourier series of `𝖡₂` are left, with the factor `χ^(kS - β)`.  All terms are
  written as one integral over `Om × {1, ..., K}` (with the counting measure on the second factor).
* `integral_kernel_Gt_zero`: for `β = 0` no term is left.  So `∫ χ(x) G_t(x+ξ) dx = 0`, and
  `|G| = 2 G⁺ - G` gives `∫ χ(x) |G_t(x+ξ)| dx ≤ 2At² + 3η` for large `ξ`
  (`eventually_kernel_abs_Gt`).
* `gap_step_prod`: the symmetric difference quotient in `t` of the integrals converges to `N_g`,
  uniformly in `ξ` (`tendsto_integral_coefQ_sub`), and is `O(t)` for large `ξ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open scoped Real

namespace NextOrder.Ex

/-! ### The integral of `bern2` against the kernel -/

/-- The transform of a kernel is at most `1`. -/
theorem norm_hatR_kernel_le {χ : ℝ → ℝ} {T : ℝ} (hχ : IsKernel χ T) (t : ℝ) : ‖hatR χ t‖ ≤ 1 := by
  refine (norm_hatR_le χ t).trans (le_of_eq ?_)
  simp_rw [abs_of_nonneg (hχ.nonneg _)]
  exact hχ.mass

/-- For `s ≥ s₀` and `0 ≤ β ≤ K s₀` only the terms `1 ≤ k ≤ K` of the Fourier series of `𝖡₂` are
left in the integral of `𝖡₂(-xs/(2π) + y)` against `χ(x) e^{iβx}`. -/
theorem integral_kernel_bern2 {χ : ℝ → ℝ} {s₀ : ℝ} (hχ : IsKernel χ s₀) {K : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hK : β ≤ K * s₀) {s : ℝ} (hs : s₀ ≤ s) (y : ℝ) :
    ∫ x, (χ x : ℂ) * cexp (I * β * x) * bern2 (-(x * s) / (2 * π) + y) =
      ∑ i : Fin K, (1 / (2 * π ^ 2 * ((i : ℕ) + 1 : ℂ) ^ 2) : ℂ) *
        cexp (2 * π * I * ((i : ℕ) + 1) * y) * hatR χ (((i : ℕ) + 1) * s - β) := by
  have hs₀ : 0 < s₀ := hχ.pos
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hχi : Integrable χ := hχ.band.integrable
  have hχc : Continuous χ := hχ.band.cont
  set F : ℤ → ℝ → ℂ := fun k x => (χ x : ℂ) * cexp (I * β * x) *
    ((1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) *
      cexp (2 * π * I * k * ((-(x * s) / (2 * π) + y : ℝ) : ℂ))) with hF
  have hn : ∀ k x, ‖F k x‖ = χ x * (1 / (2 * π ^ 2 * (k : ℝ) ^ 2)) := fun k x => by
    rw [hF]
    simp only
    rw [norm_mul, norm_bern2_term, norm_mul, norm_osc, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hχ.nonneg x)]
  have hFi : ∀ k, Integrable (F k) := fun k => by
    refine (hχi.mul_const (1 / (2 * π ^ 2 * (k : ℝ) ^ 2))).mono' ?_
      (.of_forall fun x => (hn k x).le)
    have : Continuous (F k) := by rw [hF]; fun_prop
    exact this.aestronglyMeasurable
  have h1 := hasSum_integral_of_summable_integral_norm hFi (by
    simp_rw [hn, integral_mul_const, hχ.mass, one_mul]
    exact summable_bern2_coeff)
  have h2 : ∀ x, ∑' k, F k x = (χ x : ℂ) * cexp (I * β * x) * bern2 (-(x * s) / (2 * π) + y) :=
    fun x => ((hasSum_bern2 (-(x * s) / (2 * π) + y)).mul_left _).tsum_eq
  simp_rw [h2] at h1
  have h3 : ∀ k, ∫ x, F k x = (1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) * cexp (2 * π * I * k * y) *
      hatR χ (k * s - β) := fun k => by
    rw [hatR, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hF]
    have h4 : cexp (I * β * x) * cexp (2 * π * I * k * ((-(x * s) / (2 * π) + y : ℝ) : ℂ)) =
        cexp (2 * π * I * k * y) * cexp (-(I * ((k * s - β : ℝ) : ℂ) * x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    linear_combination (χ x : ℂ) * (1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) * h4
  simp_rw [h3] at h1
  let e : Fin K ↪ ℤ := ⟨fun i => ((i : ℕ) : ℤ) + 1, fun i j hij => by
    simpa [Fin.ext_iff] using hij⟩
  have h5 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := Finset.univ.map e)
    (f := fun k : ℤ => (1 / (2 * π ^ 2 * (k : ℝ) ^ 2) : ℂ) * cexp (2 * π * I * k * y) *
      hatR χ (k * s - β)) (fun k hk => by
    rcases lt_trichotomy k 0 with h | h | h
    · have h6 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [hχ.support, mul_zero]
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
    · simp [h]
    · have h6 : (K : ℤ) + 1 ≤ k := by
        by_contra hc
        refine hk (Finset.mem_map.2 ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩)
        change (((k - 1).toNat : ℕ) : ℤ) + 1 = k
        omega
      have h7 : (K : ℝ) + 1 ≤ k := by exact_mod_cast h6
      have h8 : ((K : ℝ) + 1) * s₀ ≤ k * s := by gcongr
      rw [hχ.support, mul_zero]
      exact le_trans (by linarith) (le_abs_self _))
  rw [h1.unique h5, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h9 : ((e i : ℤ) : ℝ) = (i : ℕ) + 1 := by
    change ((((i : ℕ) : ℤ) + 1 : ℤ) : ℝ) = _
    push_cast; rfl
  have h10 : ((e i : ℤ) : ℂ) = (i : ℕ) + 1 := by
    change ((((i : ℕ) : ℤ) + 1 : ℤ) : ℂ) = _
    push_cast; rfl
  rw [h9, h10]
  push_cast
  rfl

section

variable {Om : Type*} [MeasurableSpace Om] {κ : Measure Om} {om S mu ψ : Om → ℝ} {s₀ A : ℝ}

/-- The sign `(-1)^{(k+1)μ}`. -/
noncomputable def sgnMu (mu : Om → ℝ) (k : ℕ) (z : Om) : ℂ :=
  (-1) ^ ((k + 1) * (if mu z = 1 then 1 else 0))

omit [MeasurableSpace Om] in
theorem norm_sgnMu (mu : Om → ℝ) (k : ℕ) (z : Om) : ‖sgnMu mu k z‖ = 1 := by
  rw [sgnMu, norm_pow, norm_neg, norm_one, one_pow]

theorem measurable_sgnMu (hmu : Measurable mu) (k : ℕ) : Measurable (sgnMu mu k) := by
  have h : sgnMu mu k = fun z => if mu z = 1 then (-1 : ℂ) ^ (k + 1) else 1 := by
    funext z
    unfold sgnMu
    split_ifs <;> simp
  rw [h]
  exact Measurable.ite (hmu (measurableSet_singleton 1)) measurable_const measurable_const

/-- The phase `(k+1) S` on the product space. -/
noncomputable def phS (S : Om → ℝ) (K : ℕ) (p : Om × Fin K) : ℝ := ((p.2 : ℕ) + 1) * S p.1

theorem measurable_phS (hS : Measurable S) (K : ℕ) : Measurable (phS S K) :=
  measurable_from_prod_countable_left fun i => by unfold phS; fun_prop

/-- The first `K` coefficients of the Fourier series of `ω² 𝖡₂(· - tψ/ω)`. -/
noncomputable def coefE (om mu ψ : Om → ℝ) (K : ℕ) (t : ℝ) (p : Om × Fin K) : ℂ :=
  (om p.1 ^ 2 : ℝ) * ((1 / (2 * π ^ 2 * ((p.2 : ℕ) + 1 : ℂ) ^ 2) : ℂ) * (sgnMu mu p.2 p.1 *
    cexp (-(2 * π * I * ((p.2 : ℕ) + 1) * (t * ψ p.1 / om p.1 : ℝ)))))

omit [MeasurableSpace Om] in
/-- The exponential of the phase with `μ/2` in terms of the sign. -/
theorem exp_phase (hmu : ∀ z, mu z = 0 ∨ mu z = 1) (k : ℕ) (z : Om) (a b : ℝ) :
    cexp (2 * π * I * (k + 1) * (-a / (2 * π) + mu z / 2 - b : ℝ)) =
      sgnMu mu k z * cexp (-(2 * π * I * (k + 1) * b)) * cexp (-(I * ((k + 1) * a))) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : sgnMu mu k z = cexp ((k + 1 : ℕ) * (mu z * (π * I))) := by
    rcases hmu z with h | h
    · simp [sgnMu, h]
    · rw [Complex.exp_natCast_mul]
      simp [sgnMu, h]
  rw [h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

omit [MeasurableSpace Om] in
theorem norm_coefE_le (om mu ψ : Om → ℝ) (K : ℕ) (t : ℝ) (p : Om × Fin K) :
    ‖((1 / (2 * π ^ 2 * ((p.2 : ℕ) + 1 : ℂ) ^ 2) : ℂ) * (sgnMu mu p.2 p.1 *
      cexp (-(2 * π * I * ((p.2 : ℕ) + 1) * (t * ψ p.1 / om p.1 : ℝ)))))‖ ≤ 1 := by
  have h1 : (-(2 * π * I * ((p.2 : ℕ) + 1) * (t * ψ p.1 / om p.1 : ℝ)) : ℂ) =
      ((-(2 * π * ((p.2 : ℕ) + 1) * (t * ψ p.1 / om p.1)) : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : (1 / (2 * π ^ 2 * ((p.2 : ℕ) + 1 : ℂ) ^ 2) : ℂ) =
      ((1 / (2 * π ^ 2 * ((p.2 : ℕ) + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, norm_mul, norm_sgnMu, h1, norm_exp_ofReal_mul_I, h2, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_one, mul_one]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h3 : (1 : ℝ) ≤ ((p.2 : ℕ) + 1 : ℝ) ^ 2 := one_le_pow₀ (by simp)
  have h4 : (1 : ℝ) ≤ π ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  nlinarith

theorem integrable_coefE (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ) (K : ℕ) (t : ℝ) :
    Integrable (coefE om mu ψ K t) (κ.prod Measure.count) := by
  have h1 : Integrable (fun p : Om × Fin K => ((om p.1 ^ 2 : ℝ) : ℂ)) (κ.prod Measure.count) :=
    (Integrable.comp_fst h.om_sq Measure.count).ofReal
  refine h1.mul_bdd (c := 1) (Measurable.aestronglyMeasurable ?_)
    (.of_forall fun p => norm_coefE_le om mu ψ K t p)
  refine measurable_from_prod_countable_left fun i => ?_
  have hom := h.om_meas
  have hs : Measurable fun z => sgnMu mu (i : ℕ) z := measurable_sgnMu h.mu_meas i
  have h2 : Measurable fun z => cexp (-(2 * π * I * ((i : ℕ) + 1) * (t * ψ z / om z : ℝ))) := by
    fun_prop
  have h3 : Measurable fun z => sgnMu mu (i : ℕ) z *
      cexp (-(2 * π * I * ((i : ℕ) + 1) * (t * ψ z / om z : ℝ))) := hs.mul h2
  exact h3.const_mul (1 / (2 * π ^ 2 * ((i : ℕ) + 1 : ℂ) ^ 2))

theorem integrable_mul_hatR (hS : Measurable S) {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {K : ℕ}
    {ν : Measure (Om × Fin K)} {f : Om × Fin K → ℂ} (hf : Integrable f ν) (β : ℝ) :
    Integrable (fun p => f p * hatR χ (phS S K p - β)) ν := by
  refine hf.mul_bdd (c := 1) (Measurable.aestronglyMeasurable ?_)
    (.of_forall fun p => norm_hatR_kernel_le hχ _)
  exact hχ.band.continuous_hatR.measurable.comp ((measurable_phS hS K).sub_const β)

/-- The integral of `G_t(· + ξ)` against `χ(x) e^{iβx}` as one integral over `Om × {1, ..., K}`. -/
theorem integral_kernel_Gt [SFinite κ] (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ)
    {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {K : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hK : β ≤ K * s₀) (t ξ : ℝ) :
    ∫ x, (χ x : ℂ) * cexp (I * β * x) * Gt κ om S mu ψ t (x + ξ) =
      ∫ p, coefE om mu ψ K t p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p))
        ∂(κ.prod Measure.count) := by
  have hom := h.om_meas
  have hSm := h.S_meas
  have hmu := h.mu_meas
  have hχi : Integrable χ := hχ.band.integrable
  have hχc : Continuous χ := hχ.band.cont
  set y : Om → ℝ := fun z => -(ξ * S z) / (2 * π) + mu z / 2 - t * ψ z / om z with hy
  have h1 : ∀ x : ℝ, (χ x : ℂ) * cexp (I * β * x) * Gt κ om S mu ψ t (x + ξ) =
      ∫ z, (χ x : ℂ) * cexp (I * β * x) *
        ((om z ^ 2 : ℝ) * bern2 (-(x * S z) / (2 * π) + y z)) ∂κ := fun x => by
    rw [Gt, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h2 : -((x + ξ) * S z) / (2 * π) + mu z / 2 - t * ψ z / om z =
      -(x * S z) / (2 * π) + y z := by rw [hy]; ring
    simp only [h2, ofReal_mul]
  simp_rw [h1]
  rw [integral_integral_swap]
  · rw [integral_prod]
    · refine integral_congr_ae ?_
      filter_upwards [h.S_ge] with z hz
      have h3 : ∀ x : ℝ, (χ x : ℂ) * cexp (I * β * x) *
          ((om z ^ 2 : ℝ) * bern2 (-(x * S z) / (2 * π) + y z)) =
          (om z ^ 2 : ℝ) * ((χ x : ℂ) * cexp (I * β * x) *
            bern2 (-(x * S z) / (2 * π) + y z)) := fun x => by ring
      simp_rw [h3]
      rw [integral_const_mul, integral_kernel_bern2 hχ hβ hK hz, integral_count, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [exp_phase h.mu_val]
      have h4 : I * ((((i : ℕ) : ℂ) + 1) * ((ξ * S z : ℝ) : ℂ)) = I * ξ * (phS S K (z, i) : ℝ) := by
        simp only [phS]; push_cast; ring
      rw [h4]
      simp only [coefE, phS]
      ring
    · exact integrable_mul_osc_neg (measurable_phS hSm K).aemeasurable
        (integrable_mul_hatR hSm hχ (integrable_coefE h hψm K t) β) ξ
  · have h5 : Integrable (fun p : ℝ × Om => (χ p.1 : ℂ) * ((om p.2 ^ 2 : ℝ) : ℂ))
        (volume.prod κ) := hχi.ofReal.mul_prod h.om_sq.ofReal
    have h6 : Integrable (fun p : ℝ × Om => ((χ p.1 : ℂ) * ((om p.2 ^ 2 : ℝ) : ℂ)) *
        (cexp (I * β * p.1) * bern2 (-(p.1 * S p.2) / (2 * π) + y p.2))) (volume.prod κ) := by
      refine h5.mul_bdd (c := 1) (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
      · have h7 := Dyn.measurable_bern2
        have h8 : Measurable y := by rw [hy]; fun_prop
        fun_prop
      · rw [norm_mul, norm_osc, one_mul, norm_real, Real.norm_eq_abs]
        exact (Dyn.abs_bern2_le _).trans (by norm_num)
    refine h6.congr (.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring

/-! ### The bound for the integrals against the kernel -/

theorem stronglyMeasurable_Gt [SFinite κ] (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ)
    (t : ℝ) : StronglyMeasurable (Gt κ om S mu ψ t) := by
  have hom := h.om_meas
  have hSm := h.S_meas
  have hmu := h.mu_meas
  have h7 := Dyn.measurable_bern2
  have h1 : StronglyMeasurable fun p : ℝ × Om => om p.2 ^ 2 *
      bern2 (-(p.1 * S p.2) / (2 * π) + mu p.2 / 2 - t * ψ p.2 / om p.2) :=
    Measurable.stronglyMeasurable (by fun_prop)
  exact StronglyMeasurable.integral_prod_right' (E := ℝ) (ν := κ) h1

theorem abs_Gt_le (h : PhaseData κ om S mu s₀) (t ξ : ℝ) :
    |Gt κ om S mu ψ t ξ| ≤ ∫ z, om z ^ 2 ∂κ := by
  rw [← Real.norm_eq_abs, Gt]
  refine norm_integral_le_of_norm_le h.om_sq (.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) ((Dyn.abs_bern2_le _).trans (by norm_num))

/-- The mean of `G_t` against the kernel is zero. -/
theorem integral_kernel_Gt_zero [SFinite κ] (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ)
    {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) (t ξ : ℝ) :
    ∫ x, χ x * Gt κ om S mu ψ t (x + ξ) = 0 := by
  have h1 := integral_kernel_Gt h hψm hχ (K := 0) (β := 0) le_rfl (by simp) t ξ
  rw [integral_of_isEmpty (α := Om × Fin 0)] at h1
  rw [← Complex.ofReal_eq_zero, ← integral_complex_ofReal, ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp

theorem integrable_kernel_mul {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {f : ℝ → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) (ξ : ℝ) : Integrable fun x => χ x * f (x + ξ) :=
  hχ.band.integrable.mul_bdd (c := c) (hf.comp (measurable_id.add_const ξ)).aestronglyMeasurable
    (.of_forall fun _ => hc _)

/-- A bounded function that vanishes for large `ξ` has small means. -/
theorem tendsto_kernel_mul {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {f : ℝ → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) (h0 : ∀ᶠ x in atTop, f x = 0) :
    Tendsto (fun ξ => ∫ x, χ x * f (x + ξ)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun ξ x => χ x * f (x + ξ)) (f := fun _ => (0 : ℝ)) (fun x => χ x * c)
    (.of_forall fun ξ => (integrable_kernel_mul hχ hf hc ξ).aestronglyMeasurable)
    (.of_forall fun ξ => .of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]
      exact mul_le_mul_of_nonneg_left (hc _) (hχ.nonneg x))
    (hχ.band.integrable.mul_const c)
    (.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop_add_const_left atTop x tendsto_id).eventually h0] with ξ hξ
      simp only [id] at hξ
      rw [hξ, mul_zero])
  simpa using h1

/-- The bound for the integrals of `G_t` against the kernel: `G_t` is almost at most `A t²`, and its
mean is zero, so its absolute value has a mean of at most about `2 A t²`. -/
theorem eventually_kernel_abs_Gt [SFinite κ] (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ)
    (hA : 0 ≤ A) {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {t : ℝ}
    (hlim : ∀ η > 0, ∀ᶠ ξ in atTop, Gt κ om S mu ψ t ξ ≤ A * t ^ 2 + η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ξ in atTop, ∫ x, χ x * |Gt κ om S mu ψ t (x + ξ)| ≤ 2 * (A * t ^ 2) + 3 * η := by
  set G := Gt κ om S mu ψ t with hG
  have hGm : Measurable G := (stronglyMeasurable_Gt h hψm t).measurable
  set a := ∫ z, om z ^ 2 ∂κ with ha
  have hGa : ∀ ξ, |G ξ| ≤ a := fun ξ => abs_Gt_le h t ξ
  have hb : 0 ≤ A * t ^ 2 + η := by positivity
  set H : ℝ → ℝ := fun ξ => max (G ξ - (A * t ^ 2 + η)) 0 with hH
  have hHm : Measurable H := (hGm.sub_const _).max measurable_const
  have hHa : ∀ ξ, |H ξ| ≤ a := fun ξ => by
    have h1 := abs_le.1 (hGa ξ)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) ((abs_nonneg _).trans (hGa ξ))
  have h0 : ∀ᶠ ξ in atTop, H ξ = 0 := by
    filter_upwards [hlim η hη] with ξ hξ
    exact max_eq_right (by linarith)
  filter_upwards [(tendsto_kernel_mul hχ hHm hHa h0).eventually_lt_const (half_pos hη)] with ξ hξ
  have h2 : ∀ x, χ x * |G (x + ξ)| ≤
      χ x * (2 * (A * t ^ 2 + η)) + 2 * (χ x * H (x + ξ)) - χ x * G (x + ξ) := fun x => by
    have h3 : |G (x + ξ)| ≤ 2 * (A * t ^ 2 + η) + 2 * H (x + ξ) - G (x + ξ) := by
      have h4 := le_max_left (G (x + ξ) - (A * t ^ 2 + η)) 0
      have h5 := le_max_right (G (x + ξ) - (A * t ^ 2 + η)) 0
      exact abs_le.2 ⟨by simp only [hH]; linarith, by simp only [hH]; linarith⟩
    have h6 := mul_le_mul_of_nonneg_left h3 (hχ.nonneg x)
    linarith
  have hi1 : Integrable fun x => χ x * (2 * (A * t ^ 2 + η)) := hχ.band.integrable.mul_const _
  have hi2 := (integrable_kernel_mul hχ hHm hHa ξ).const_mul 2
  have hi3 := integrable_kernel_mul hχ hGm hGa ξ
  have hi4 : Integrable fun x => χ x * |G (x + ξ)| :=
    integrable_kernel_mul hχ (f := fun x => |G x|) hGm.abs (by simpa using hGa) ξ
  have hi5 : Integrable fun x => χ x * (2 * (A * t ^ 2 + η)) + 2 * (χ x * H (x + ξ)) :=
    hi1.add hi2
  have hi6 : Integrable fun x => χ x * (2 * (A * t ^ 2 + η)) + 2 * (χ x * H (x + ξ)) -
      χ x * G (x + ξ) := hi5.sub hi3
  have h7 := integral_mono hi4 hi6 h2
  have h8 : ∫ x, χ x * G (x + ξ) = 0 := integral_kernel_Gt_zero h hψm hχ t ξ
  rw [integral_sub hi5 hi3, integral_add hi1 hi2, h8, integral_mul_const, hχ.mass,
    integral_const_mul] at h7
  linarith

/-- The bound of `eventually_kernel_abs_Gt` for the integrals over `Om × {1, ..., K}`. -/
theorem eventually_coefE_le [SFinite κ] (h : PhaseData κ om S mu s₀) (hψm : Measurable ψ)
    (hA : 0 ≤ A) {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {K : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hK : β ≤ K * s₀)
    {t : ℝ} (hlim : ∀ η > 0, ∀ᶠ ξ in atTop, Gt κ om S mu ψ t ξ ≤ A * t ^ 2 + η) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ξ : ℝ in atTop, ‖∫ p, coefE om mu ψ K t p * hatR χ (phS S K p - β) *
      cexp (-(I * ξ * phS S K p)) ∂(κ.prod Measure.count)‖ ≤ 2 * (A * t ^ 2) + 3 * η := by
  filter_upwards [eventually_kernel_abs_Gt h hψm hA hχ hlim hη] with ξ hξ
  rw [← integral_kernel_Gt h hψm hχ hβ hK t ξ]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hξ)
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [norm_mul, norm_osc, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]

/-! ### The difference quotient in `t` -/

/-- The coefficients of the sum `Ng` on the product space. -/
noncomputable def coefN (om mu ψ : Om → ℝ) (K : ℕ) (p : Om × Fin K) : ℂ :=
  sgnMu mu p.2 p.1 * ((om p.1 * ψ p.1 / ((p.2 : ℕ) + 1) : ℝ) : ℂ)

/-- The symmetric difference quotient of `coefE` in `t`, up to the factor `-2i/π`. -/
noncomputable def coefQ (om mu ψ : Om → ℝ) (K : ℕ) (t : ℝ) (p : Om × Fin K) : ℂ :=
  sgnMu mu p.2 p.1 * ((om p.1 ^ 2 / (2 * π * ((p.2 : ℕ) + 1) ^ 2) *
    (t⁻¹ * Real.sin (t * (2 * π * ((p.2 : ℕ) + 1) * (ψ p.1 / om p.1)))) : ℝ) : ℂ)

omit [MeasurableSpace Om] in
theorem coefQ_eq (K : ℕ) {t : ℝ} (ht : t ≠ 0) (p : Om × Fin K) :
    coefQ om mu ψ K t p = (I * π / (2 * t)) * (coefE om mu ψ K t p - coefE om mu ψ K (-t) p) := by
  set θ : ℝ := t * (2 * π * ((p.2 : ℕ) + 1) * (ψ p.1 / om p.1)) with hθ
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk : ((p.2 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p.2 : ℕ)
  have h1 : (-(2 * π * I * ((p.2 : ℕ) + 1) * (t * ψ p.1 / om p.1 : ℝ)) : ℂ) = -θ * I := by
    rw [hθ]; push_cast; ring
  have h2 : (-(2 * π * I * ((p.2 : ℕ) + 1) * (-t * ψ p.1 / om p.1 : ℝ)) : ℂ) = θ * I := by
    rw [hθ]; push_cast; ring
  have h3 : ((Real.sin θ : ℝ) : ℂ) = (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [ofReal_sin, Complex.sin]
  rw [coefQ, coefE, coefE, h1, h2, ← hθ]
  push_cast
  rw [← ofReal_sin, h3]
  field_simp

theorem measurable_coefN (hom : Measurable om) (hmu : Measurable mu) (hψm : Measurable ψ)
    (K : ℕ) : Measurable (coefN om mu ψ K) := by
  refine measurable_from_prod_countable_left fun i => ?_
  have hs : Measurable fun z => sgnMu mu (i : ℕ) z := measurable_sgnMu hmu i
  have h2 : Measurable fun z => ((om z * ψ z / ((i : ℕ) + 1) : ℝ) : ℂ) := by fun_prop
  exact hs.mul h2

theorem measurable_coefQ (hom : Measurable om) (hmu : Measurable mu) (hψm : Measurable ψ)
    (K : ℕ) (t : ℝ) : Measurable (coefQ om mu ψ K t) := by
  refine measurable_from_prod_countable_left fun i => ?_
  have hs : Measurable fun z => sgnMu mu (i : ℕ) z := measurable_sgnMu hmu i
  have h2 : Measurable fun z => ((om z ^ 2 / (2 * π * ((i : ℕ) + 1) ^ 2) *
      (t⁻¹ * Real.sin (t * (2 * π * ((i : ℕ) + 1) * (ψ z / om z)))) : ℝ) : ℂ) := by fun_prop
  exact hs.mul h2

theorem integrable_om_mul (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ) :
    Integrable (fun z => |om z * ψ z|) κ := by
  have h1 : MemLp om 2 κ := (memLp_two_iff_integrable_sq h.om_meas.aestronglyMeasurable).2 h.om_sq
  exact (h1.integrable_mul hψ).abs

omit [MeasurableSpace Om] in
theorem norm_coefN_le (K : ℕ) (p : Om × Fin K) : ‖coefN om mu ψ K p‖ ≤ |om p.1 * ψ p.1| := by
  have hk : (1 : ℝ) ≤ (p.2 : ℕ) + 1 := by simp
  rw [coefN, norm_mul, norm_sgnMu, one_mul, norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (a := ((p.2 : ℕ) + 1 : ℝ)) (by positivity)]
  exact div_le_self (abs_nonneg _) hk

omit [MeasurableSpace Om] in
theorem norm_coefQ_le (K : ℕ) (t : ℝ) (p : Om × Fin K) (hp : 0 < om p.1) :
    ‖coefQ om mu ψ K t p‖ ≤ |om p.1 * ψ p.1| := by
  have hk : (1 : ℝ) ≤ (p.2 : ℕ) + 1 := by simp
  have hk0 : (0 : ℝ) < (p.2 : ℕ) + 1 := by positivity
  set θ : ℝ := 2 * π * ((p.2 : ℕ) + 1) * (ψ p.1 / om p.1) with hθ
  have h1 : |t⁻¹ * Real.sin (t * θ)| ≤ |θ| := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 ht), ← abs_mul]
      exact Real.abs_sin_le_abs
  rw [coefQ, norm_mul, norm_sgnMu, one_mul, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (a := om p.1 ^ 2 / _) (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h2 : om p.1 ^ 2 / (2 * π * ((p.2 : ℕ) + 1) ^ 2) * |θ| =
      |om p.1 * ψ p.1| / ((p.2 : ℕ) + 1) := by
    rw [hθ, abs_mul, abs_div, abs_mul (om p.1), abs_of_pos hp,
      abs_of_pos (a := 2 * π * ((p.2 : ℕ) + 1 : ℝ)) (by positivity)]
    field_simp
  rw [h2]
  exact div_le_self (abs_nonneg _) hk

omit [MeasurableSpace Om] in
theorem tendsto_coefQ (K : ℕ) (p : Om × Fin K) (hp : 0 < om p.1) :
    Tendsto (fun t => coefQ om mu ψ K t p) (𝓝[≠] 0) (𝓝 (coefN om mu ψ K p)) := by
  have hk0 : (0 : ℝ) < (p.2 : ℕ) + 1 := by positivity
  set θ : ℝ := 2 * π * ((p.2 : ℕ) + 1) * (ψ p.1 / om p.1) with hθ
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (t * θ)) θ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const θ).sin
  have h2 : Tendsto (fun t : ℝ => t⁻¹ * Real.sin (t * θ)) (𝓝[≠] 0) (𝓝 θ) := by
    simpa using h1.tendsto_slope_zero
  have h3 : om p.1 ^ 2 / (2 * π * ((p.2 : ℕ) + 1) ^ 2) * θ = om p.1 * ψ p.1 / ((p.2 : ℕ) + 1) := by
    rw [hθ]; field_simp
  have h4 := h2.const_mul (om p.1 ^ 2 / (2 * π * ((p.2 : ℕ) + 1) ^ 2))
  rw [h3] at h4
  exact ((continuous_ofReal.tendsto _).comp h4).const_mul _

theorem integrable_coefN (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ) (hψm : Measurable ψ)
    (K : ℕ) : Integrable (coefN om mu ψ K) (κ.prod Measure.count) :=
  (Integrable.comp_fst (integrable_om_mul h hψ) Measure.count).mono'
    (measurable_coefN h.om_meas h.mu_meas hψm K).aestronglyMeasurable
    (.of_forall fun p => norm_coefN_le K p)

theorem ae_prod_om_pos [SFinite κ] (h : PhaseData κ om S mu s₀) (K : ℕ) :
    ∀ᵐ p : Om × Fin K ∂(κ.prod Measure.count), 0 < om p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h.om_pos

theorem integrable_coefQ [SFinite κ] (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ)
    (hψm : Measurable ψ) (K : ℕ) (t : ℝ) :
    Integrable (coefQ om mu ψ K t) (κ.prod Measure.count) :=
  (Integrable.comp_fst (integrable_om_mul h hψ) Measure.count).mono'
    (measurable_coefQ h.om_meas h.mu_meas hψm K t).aestronglyMeasurable
    ((ae_prod_om_pos h K).mono fun p hp => norm_coefQ_le K t p hp)

/-- The difference quotient converges in `L¹`. -/
theorem tendsto_integral_coefQ_sub [SFinite κ] (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ)
    (hψm : Measurable ψ) (K : ℕ) :
    Tendsto (fun t => ∫ p, ‖coefN om mu ψ K p - coefQ om mu ψ K t p‖ ∂(κ.prod Measure.count))
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := κ.prod Measure.count)
    (l := 𝓝[≠] (0 : ℝ)) (F := fun t p => ‖coefN om mu ψ K p - coefQ om mu ψ K t p‖)
    (f := fun _ => (0 : ℝ)) (fun p => |om p.1 * ψ p.1| + |om p.1 * ψ p.1|)
    (.of_forall fun t => ((integrable_coefN h hψ hψm K).sub
      (integrable_coefQ h hψ hψm K t)).norm.aestronglyMeasurable)
    (.of_forall fun t => by
      filter_upwards [ae_prod_om_pos h K] with p hp
      rw [norm_norm]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_coefN_le K p) (norm_coefQ_le K t p hp)))
    ((Integrable.comp_fst (integrable_om_mul h hψ) Measure.count).add
      (Integrable.comp_fst (integrable_om_mul h hψ) Measure.count))
    (by
      filter_upwards [ae_prod_om_pos h K] with p hp
      have h2 := ((tendsto_coefQ (mu := mu) (ψ := ψ) K p hp).const_sub (coefN om mu ψ K p)).norm
      simpa using h2)
  simpa using h1

/-- X04 on the product space `Om × {1, ..., K}`. -/
theorem gap_step_prod [SFinite κ] (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ)
    (hψm : Measurable ψ) (hA : 0 ≤ A)
    (hlim : ∀ t : ℝ, ∀ η > 0, ∀ᶠ ξ in atTop, Gt κ om S mu ψ t ξ ≤ A * t ^ 2 + η)
    {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {K : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hK : β ≤ K * s₀) :
    Tendsto (fun ξ : ℝ => ∫ p, coefN om mu ψ K p * hatR χ (phS S K p - β) *
      cexp (-(I * ξ * phS S K p)) ∂(κ.prod Measure.count)) atTop (𝓝 0) := by
  set ν : Measure (Om × Fin K) := κ.prod Measure.count with hν
  have hSm := h.S_meas
  have hb := measurable_phS hSm K
  rw [Metric.tendsto_atTop']
  intro e he
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ p, ‖coefN om mu ψ K p - coefQ om mu ψ K t p‖ ∂ν < e / 2 :=
    ((tendsto_integral_coefQ_sub h hψ hψm K).mono_left
      (nhdsWithin_mono _ fun x hx => (mem_Ioi.1 hx).ne')).eventually_lt_const (half_pos he)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), π * (2 * A + 3) * t < e / 2 := by
    have h3 : Tendsto (fun t : ℝ => π * (2 * A + 3) * t) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun t : ℝ => π * (2 * A + 3) * t := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h3.eventually_lt_const (half_pos he)
  obtain ⟨t, h3, h4, ht⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have ht0 : (0 : ℝ) < t := ht
  have hη : 0 < t ^ 2 := by positivity
  have h5 := eventually_coefE_le h hψm hA hχ hβ hK (hlim t) hη
  have h6 := eventually_coefE_le h hψm hA hχ hβ hK (hlim (-t)) hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h5.and h6)
  refine ⟨N, fun ξ hξ => ?_⟩
  obtain ⟨h7, h8⟩ := hN ξ (le_of_lt hξ)
  rw [dist_zero_right]
  have hint : ∀ {f : Om × Fin K → ℂ}, Integrable f ν → Integrable (fun p =>
      f p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p))) ν := fun hf =>
    integrable_mul_osc_neg hb.aemeasurable (integrable_mul_hatR hSm hχ hf β) ξ
  have hE := fun t => hint (integrable_coefE h hψm K t)
  have hQ : ∫ p, coefQ om mu ψ K t p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p)) ∂ν =
      (I * π / (2 * t)) * (∫ p, coefE om mu ψ K t p * hatR χ (phS S K p - β) *
          cexp (-(I * ξ * phS S K p)) ∂ν -
        ∫ p, coefE om mu ψ K (-t) p * hatR χ (phS S K p - β) *
          cexp (-(I * ξ * phS S K p)) ∂ν) := by
    rw [← integral_sub (hE t) (hE (-t)), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [coefQ_eq K ht0.ne' p]
    ring
  have hQn : ‖∫ p, coefQ om mu ψ K t p * hatR χ (phS S K p - β) *
      cexp (-(I * ξ * phS S K p)) ∂ν‖ ≤ π * (2 * A + 3) * t := by
    rw [hQ, norm_mul]
    have h9 : ‖(I * π / (2 * t) : ℂ)‖ = π / (2 * t) := by
      rw [norm_div, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos ht0]
      simp
    rw [h9]
    calc _ ≤ π / (2 * t) * ((2 * (A * t ^ 2) + 3 * t ^ 2) + (2 * (A * t ^ 2) + 3 * t ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h7 ?_))
            (by positivity)
          simpa using h8
      _ = _ := by field_simp; ring
  have hD : ‖∫ p, coefN om mu ψ K p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p)) ∂ν -
      ∫ p, coefQ om mu ψ K t p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p)) ∂ν‖ ≤
      ∫ p, ‖coefN om mu ψ K p - coefQ om mu ψ K t p‖ ∂ν := by
    rw [← integral_sub (hint (integrable_coefN h hψ hψm K)) (hint (integrable_coefQ h hψ hψm K t))]
    refine norm_integral_le_of_norm_le
      ((integrable_coefN h hψ hψm K).sub (integrable_coefQ h hψ hψm K t)).norm
      (.of_forall fun p => ?_)
    rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_osc_neg, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_hatR_kernel_le hχ _)
  have h10 := norm_sub_norm_le (∫ p, coefN om mu ψ K p * hatR χ (phS S K p - β) *
      cexp (-(I * ξ * phS S K p)) ∂ν)
    (∫ p, coefQ om mu ψ K t p * hatR χ (phS S K p - β) * cexp (-(I * ξ * phS S K p)) ∂ν)
  linarith

/-! ### The sum over all `k` -/

/-- If `g` vanishes on `[(K+1) s₀, ∞)`, then `Ng` is one integral over `Om × {1, ..., K}`. -/
theorem Ng_eq_prod [SFinite κ] (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ)
    (hψm : Measurable ψ) {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) {K : ℕ}
    (hK : ∀ x, (K + 1) * s₀ ≤ x → g x = 0) (ξ : ℝ) :
    Ng κ om S mu ψ g ξ = ∫ p, coefN om mu ψ K p * g (phS S K p) * cexp (-(I * ξ * phS S K p))
      ∂(κ.prod Measure.count) := by
  have hb := measurable_phS h.S_meas K
  have hi : Integrable (fun p => coefN om mu ψ K p * g (phS S K p) *
      cexp (-(I * ξ * phS S K p))) (κ.prod Measure.count) :=
    integrable_mul_osc_neg hb.aemeasurable ((integrable_coefN h hψ hψm K).mul_bdd (c := C)
      (hg.comp hb).aestronglyMeasurable (.of_forall fun p => hC _)) ξ
  rw [integral_prod_symm _ hi, integral_count, Ng, tsum_eq_sum (s := Finset.range K),
    ← Fin.sum_univ_eq_sum_range (fun k => (1 / (k + 1 : ℂ)) * ∫ z, (om z * ψ z : ℂ) *
      (-1) ^ ((k + 1) * (if mu z = 1 then 1 else 0)) * g ((k + 1) * S z) *
        cexp (-(I * ((k + 1) * ξ) * S z)) ∂κ)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h1 : I * ((((i : ℕ) : ℂ) + 1) * ξ) * S z = I * ξ * (phS S K (z, i) : ℝ) := by
      simp only [phS]; push_cast; ring
    simp only [h1]
    simp only [coefN, phS, sgnMu]
    push_cast
    ring
  · intro k hk
    rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [h.S_ge] with z hz
    have h2 : (K : ℝ) ≤ k := by exact_mod_cast not_lt.1 fun h3 => hk (Finset.mem_range.2 h3)
    have h3 := h.s₀_pos
    rw [hK ((k + 1) * S z) (by gcongr)]
    simp

/-- X04.  `N_g → 0` for `g(b) = χ^(b - β)`. -/
theorem gap_step [SFinite κ] (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ) (hψm : Measurable ψ)
    (hA : 0 ≤ A) (hlim : ∀ t : ℝ, ∀ η > 0, ∀ᶠ ξ in atTop, Gt κ om S mu ψ t ξ ≤ A * t ^ 2 + η)
    {χ : ℝ → ℝ} (hχ : IsKernel χ s₀) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (Ng κ om S mu ψ fun b => hatR χ (b - β)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (β / s₀)
  rw [div_le_iff₀ h.s₀_pos] at hK
  refine (gap_step_prod h hψ hψm hA hlim hχ hβ hK).congr fun ξ => (Ng_eq_prod h hψ hψm
    (hχ.band.continuous_hatR.measurable.comp (measurable_id.sub_const β)) (C := 1)
    (fun x => norm_hatR_kernel_le hχ _) (fun x hx => hχ.support _ ?_) ξ).symm
  have h1 : s₀ ≤ x - β := by linarith
  exact h1.trans (le_abs_self _)

end

end NextOrder.Ex

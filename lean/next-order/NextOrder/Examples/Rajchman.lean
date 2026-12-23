module

public import NextOrder.Statement

/-!
# Densities of Rajchman measures

Let `κ` be a finite measure and `S` a real function with `∫ e^{iξS} dκ → 0` as `ξ → ∞`.  Then
`∫ b e^{iξS} dκ → 0` for every complex `b ∈ L¹(κ)`; the density `b` need not be a function of `S`
(`raj_L1`).  The proof takes place in `L²(κ)`: the set of all `f` with `⟪e^{iξS}, f⟫ → 0` is a
closed subspace (`tendsto_inner_of_closed`), it contains all `e^{ilS}` by a shift of `ξ`, and it
contains everything that is orthogonal to these functions.

If the measure is given with a density `θ ∈ L¹(κ)` and `∫ θ e^{-iξb} dκ → 0`, then also
`∫ θ g(b) e^{-iξb} dκ → 0` for every bounded Borel function `g` (`raj_comp`).  Here `θ` is complex,
so the first statement does not apply.  The proof uses Fourier inversion for `g ∈ C_c^∞` and the
density of these functions.

No factor of Mathlib's Fourier transform enters a statement.  The sign of the exponent does not
matter (`tendsto_osc_neg_iff`); both forms are given.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal ContDiff Real InnerProductSpace FourierTransform ComplexConjugate

namespace NextOrder.Ex

variable {Om : Type*} [MeasurableSpace Om]

/-! ### Oscillating factors -/

theorem norm_osc (ξ a : ℝ) : ‖cexp (I * ξ * a)‖ = 1 := by
  have : (I * ξ * a : ℂ) = ((ξ * a : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

theorem norm_osc_neg (ξ a : ℝ) : ‖cexp (-(I * ξ * a))‖ = 1 := by
  have : (-(I * ξ * a) : ℂ) = ((-(ξ * a) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

theorem conj_osc (ξ a : ℝ) : conj (cexp (I * ξ * a)) = cexp (-(I * ξ * a)) := by
  rw [← Complex.exp_conj]; simp

theorem conj_osc_neg (ξ a : ℝ) : conj (cexp (-(I * ξ * a))) = cexp (I * ξ * a) := by
  rw [← Complex.exp_conj]; simp

theorem aestronglyMeasurable_osc {κ : Measure Om} {S : Om → ℝ} (hS : AEMeasurable S κ) (ξ : ℝ) :
    AEStronglyMeasurable (fun z => cexp (I * ξ * S z)) κ :=
  (Complex.measurable_exp.comp_aemeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable hS).const_mul _)).aestronglyMeasurable

theorem aestronglyMeasurable_osc_neg {κ : Measure Om} {S : Om → ℝ} (hS : AEMeasurable S κ)
    (ξ : ℝ) : AEStronglyMeasurable (fun z => cexp (-(I * ξ * S z))) κ :=
  (Complex.measurable_exp.comp_aemeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable hS).const_mul _).neg).aestronglyMeasurable

theorem integrable_mul_osc {κ : Measure Om} {S : Om → ℝ} (hS : AEMeasurable S κ) {b : Om → ℂ}
    (hb : Integrable b κ) (ξ : ℝ) : Integrable (fun z => b z * cexp (I * ξ * S z)) κ :=
  hb.mul_bdd (c := 1) (aestronglyMeasurable_osc hS ξ)
    (Eventually.of_forall fun _ => (norm_osc ξ _).le)

theorem integrable_mul_osc_neg {κ : Measure Om} {S : Om → ℝ} (hS : AEMeasurable S κ) {b : Om → ℂ}
    (hb : Integrable b κ) (ξ : ℝ) : Integrable (fun z => b z * cexp (-(I * ξ * S z))) κ :=
  hb.mul_bdd (c := 1) (aestronglyMeasurable_osc_neg hS ξ)
    (Eventually.of_forall fun _ => (norm_osc_neg ξ _).le)

/-- The two signs of the exponent are equivalent: conjugate the density. -/
theorem tendsto_osc_neg_iff (κ : Measure Om) (S : Om → ℝ) (b : Om → ℂ) (l : Filter ℝ) :
    Tendsto (fun ξ : ℝ => ∫ z, b z * cexp (-(I * ξ * S z)) ∂κ) l (𝓝 0) ↔
      Tendsto (fun ξ : ℝ => ∫ z, conj (b z) * cexp (I * ξ * S z) ∂κ) l (𝓝 0) := by
  have key : ∀ ξ : ℝ, ∫ z, conj (b z) * cexp (I * ξ * S z) ∂κ =
      conj (∫ z, b z * cexp (-(I * ξ * S z)) ∂κ) := fun ξ => by
    rw [← integral_conj]
    simp only [map_mul, conj_osc_neg]
  simp_rw [key]
  constructor <;> intro h
  · simpa [Function.comp_def] using (Complex.continuous_conj.tendsto _).comp h
  · simpa [Function.comp_def] using (Complex.continuous_conj.tendsto _).comp h

/-- The case of the density `1`. -/
theorem tendsto_osc_one_neg_iff (κ : Measure Om) (S : Om → ℝ) (l : Filter ℝ) :
    Tendsto (fun ξ : ℝ => ∫ z, cexp (-(I * ξ * S z)) ∂κ) l (𝓝 0) ↔
      Tendsto (fun ξ : ℝ => ∫ z, cexp (I * ξ * S z) ∂κ) l (𝓝 0) := by
  simpa using tendsto_osc_neg_iff κ S (fun _ => 1) l

/-! ### Densities in `L²` and in `L¹` -/

/-- Let `E` be a bounded function with values in a Hilbert space and `⟪E x, E l⟫ → 0` (`x → ∞`) for
all `l`.  Then `⟪E x, f⟫ → 0` for every `f`: the set of these `f` is a closed subspace. -/
theorem tendsto_inner_of_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : ℝ → H) (C : ℝ) (hE : ∀ x, ‖E x‖ ≤ C)
    (h : ∀ l, Tendsto (fun x => ⟪E x, E l⟫_ℂ) atTop (𝓝 0)) (f : H) :
    Tendsto (fun x => ⟪E x, f⟫_ℂ) atTop (𝓝 0) := by
  let T : Submodule ℂ H :=
    { carrier := {f | Tendsto (fun x => ⟪E x, f⟫_ℂ) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb => by simpa [inner_add_right] using ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by simpa [inner_smul_right] using ha.const_mul c }
  have hT : IsClosed (T : Set H) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    rw [Metric.mem_closure_iff] at hf
    change Tendsto _ _ _
    have hC : 0 ≤ C := (norm_nonneg _).trans (hE 0)
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨g, hg, hfg⟩ := hf (e / 2 / (C + 1)) (by positivity)
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.1 (show Tendsto _ _ _ from hg)) (e / 2) (by positivity)
    refine ⟨N, fun x hx => ?_⟩
    have h1 := hN x hx
    rw [dist_zero_right] at h1 ⊢
    have h2 : ⟪E x, f⟫_ℂ = ⟪E x, g⟫_ℂ + ⟪E x, f - g⟫_ℂ := by rw [← inner_add_right]; simp
    have h3 : ‖⟪E x, f - g⟫_ℂ‖ ≤ C * (e / 2 / (C + 1)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [dist_eq_norm] at hfg
      exact mul_le_mul (hE x) hfg.le (norm_nonneg _) hC
    have h4 : C * (e / 2 / (C + 1)) < e / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    rw [h2]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let K := (Submodule.span ℂ (Set.range E)).topologicalClosure
  have hKT : K ≤ T := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact h l)) hT
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hperp : f - K.starProjection f ∈ T := by
    change Tendsto _ _ _
    have : ∀ x, ⟪E x, f - K.starProjection f⟫_ℂ = 0 := fun x =>
      (Submodule.sub_starProjection_mem_orthogonal f) (E x)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩))
    simp [this]
  have : f = K.starProjection f + (f - K.starProjection f) := by abel
  rw [this]
  exact T.add_mem (hKT (Submodule.starProjection_apply_mem _ _)) hperp

theorem memLp_osc (κ : Measure Om) [IsFiniteMeasure κ] {S : Om → ℝ} (hS : AEMeasurable S κ)
    (ξ : ℝ) : MemLp (fun z => cexp (I * ξ * S z)) 2 κ :=
  MemLp.of_bound (C := 1) (aestronglyMeasurable_osc hS ξ)
    (Eventually.of_forall fun _ => (norm_osc ξ _).le)

/-- If `∫ e^{-iξS} dκ → 0`, then `∫ b e^{-iξS} dκ → 0` for `b ∈ L²(κ)`. -/
theorem raj_L2_neg (κ : Measure Om) [IsFiniteMeasure κ] {S : Om → ℝ} (hS : AEMeasurable S κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, cexp (-(I * ξ * S z)) ∂κ) atTop (𝓝 0))
    {b : Om → ℂ} (hb : MemLp b 2 κ) :
    Tendsto (fun ξ : ℝ => ∫ z, b z * cexp (-(I * ξ * S z)) ∂κ) atTop (𝓝 0) := by
  let E : ℝ → Lp ℂ 2 κ := fun x => (memLp_osc κ hS x).toLp
  have hin : ∀ (x : ℝ) {g : Om → ℂ} (hg : MemLp g 2 κ),
      ⟪E x, hg.toLp⟫_ℂ = ∫ z, g z * cexp (-(I * x * S z)) ∂κ := by
    intro x g hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, (memLp_osc κ hS x).coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_osc]
  have hbd : ∀ x, ‖E x‖ ≤ ENNReal.toReal (κ Set.univ ^ (1 / 2 : ℝ)) := by
    intro x
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (by simp) ?_
    refine (eLpNorm_le_of_ae_bound (C := 1) (memLp_osc κ hS x).aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_osc x _).le)).trans (by simp)
  have := tendsto_inner_of_closed E _ hbd (fun l => ?_) hb.toLp
  · simpa only [hin] using this
  · have h1 := h.comp (tendsto_atTop_add_const_right atTop (-l) tendsto_id)
    refine h1.congr fun x => ?_
    simp only [Function.comp, E]
    rw [hin x (memLp_osc κ hS l)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [id]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-- `raj_L1` with the exponent `-iξS`. -/
theorem raj_L1_neg (κ : Measure Om) [IsFiniteMeasure κ] {S : Om → ℝ} (hS : AEMeasurable S κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, cexp (-(I * ξ * S z)) ∂κ) atTop (𝓝 0)) {b : Om → ℂ}
    (hb : Integrable b κ) :
    Tendsto (fun ξ : ℝ => ∫ z, b z * cexp (-(I * ξ * S z)) ∂κ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨g, hg, hgm⟩ := (memLp_one_iff_integrable.2 hb).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ε := ENNReal.ofReal (e / 2)) (by positivity)
  have hg2 : MemLp g 2 κ := g.memLp_of_isFiniteMeasure 2 κ
  have hg1 : Integrable g κ := g.integrable_of_isFiniteMeasure
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (raj_L2_neg κ hS h hg2) (e / 2) (half_pos he)
  refine ⟨N, fun ξ hξ => ?_⟩
  have h2 := hN ξ hξ
  rw [dist_zero_right] at h2 ⊢
  have h3 : ‖∫ z, b z * cexp (-(I * ξ * S z)) ∂κ - ∫ z, g z * cexp (-(I * ξ * S z)) ∂κ‖ ≤
      e / 2 := by
    rw [← integral_sub (integrable_mul_osc_neg hS hb ξ) (integrable_mul_osc_neg hS hg1 ξ)]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) hg.le)
    rw [eLpNorm_one_eq_lintegral_eNorm (hb.sub hg1).aestronglyMeasurable]
    refine lintegral_congr fun z => ?_
    rw [← sub_mul, norm_mul, norm_osc_neg, mul_one, ofReal_norm, Pi.sub_apply]
  have h4 := norm_add_le (∫ z, b z * cexp (-(I * ξ * S z)) ∂κ -
    ∫ z, g z * cexp (-(I * ξ * S z)) ∂κ) (∫ z, g z * cexp (-(I * ξ * S z)) ∂κ)
  rw [sub_add_cancel] at h4
  linarith

/-- **Densities of Rajchman measures.**  Let `κ` be a finite measure and `∫ e^{iξS} dκ → 0` as
`ξ → ∞`.  Then `∫ b e^{iξS} dκ → 0` for every complex `b ∈ L¹(κ)`.  The density `b` need not be a
function of `S`. -/
theorem raj_L1 {Om : Type*} [MeasurableSpace Om] (κ : Measure Om) [IsFiniteMeasure κ] {S : Om → ℝ}
    (hS : AEMeasurable S κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, cexp (I * ξ * S z) ∂κ) atTop (𝓝 0)) {b : Om → ℂ}
    (hb : Integrable b κ) :
    Tendsto (fun ξ : ℝ => ∫ z, b z * cexp (I * ξ * S z) ∂κ) atTop (𝓝 0) := by
  have hb' : Integrable (fun z => conj (b z)) κ := Complex.conjCLE.integrable_comp_iff.2 hb
  have := raj_L1_neg κ hS ((tendsto_osc_one_neg_iff κ S atTop).2 h) hb'
  simpa using (tendsto_osc_neg_iff κ S _ atTop).1 this

/-- `raj_L1` for the frequency `cξ` with a real number `c ≠ 0`, positive or negative. -/
theorem raj_L1_mul (κ : Measure Om) [IsFiniteMeasure κ] {S : Om → ℝ} (hS : AEMeasurable S κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, cexp (I * ξ * S z) ∂κ) atTop (𝓝 0)) {b : Om → ℂ}
    (hb : Integrable b κ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ξ : ℝ => ∫ z, b z * cexp (I * (c * ξ) * S z) ∂κ) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · have h1 := (raj_L1_neg κ hS ((tendsto_osc_one_neg_iff κ S atTop).2 h) hb).comp
      (tendsto_id.const_mul_atTop (neg_pos.2 hc))
    refine h1.congr fun ξ => ?_
    simp only [Function.comp, id]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    congr 2; push_cast; ring
  · have h1 := (raj_L1 κ hS h hb).comp (tendsto_id.const_mul_atTop hc)
    refine h1.congr fun ξ => ?_
    simp only [Function.comp, id]
    push_cast; rfl

/-! ### Functions of the phase as densities -/

/-- `raj_comp` for `g ∈ C_c^∞`. -/
theorem raj_comp_smooth (κ : Measure Om) [SFinite κ] {b : Om → ℝ} (hb : AEMeasurable b κ)
    {θ : Om → ℂ} (hθ : Integrable θ κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, θ z * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0))
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    Tendsto (fun ξ : ℝ => ∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0) := by
  let G : SchwartzMap ℝ ℂ := hgs.toSchwartzMap hg
  have hG : ∀ x, G x = g x := fun x => rfl
  let Gh : SchwartzMap ℝ ℂ := 𝓕 G
  have hGh : Integrable (fun l => Gh l) := Gh.integrable
  have hinv : ∀ x : ℝ, g x = ∫ l : ℝ, Gh l * cexp (I * (2 * π * l) * x) := by
    intro x
    have h1 : 𝓕⁻ (𝓕 G) = G := by simp
    have h2 : (𝓕⁻ Gh) x = g x := by
      rw [← hG]; exact congrArg (fun F : SchwartzMap ℝ ℂ => F x) h1
    rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast; ring
  let F : ℝ → ℂ := fun ξ => ∫ z, θ z * cexp (-(I * ξ * b z)) ∂κ
  have hnorm : ∀ r : ℝ, ‖cexp (I * r)‖ = 1 := fun r => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
  have hFb : ∀ ξ, ‖F ξ‖ ≤ ∫ z, ‖θ z‖ ∂κ := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    simp only [norm_mul, norm_osc_neg, mul_one]
  have hswap : ∀ ξ : ℝ, ∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ =
      ∫ l : ℝ, Gh l * F (ξ - 2 * π * l) := by
    intro ξ
    have e1 : ∀ z, θ z * g (b z) * cexp (-(I * ξ * b z)) =
        ∫ l : ℝ, θ z * Gh l * cexp (I * ((2 * π * l - ξ) * b z : ℝ)) := by
      intro z
      rw [hinv (b z), mul_assoc, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      simp only
      rw [mul_assoc (Gh l), ← Complex.exp_add, ← mul_assoc]
      congr 2; push_cast; ring
    simp_rw [e1]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun l => ?_)
      simp only [F]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [mul_comm (θ z), mul_assoc]
      congr 3; push_cast; ring
    · refine (hθ.mul_prod hGh).mul_bdd (c := 1) ?_ (Eventually.of_forall fun p => (hnorm _).le)
      have hb1 : AEMeasurable (fun p : Om × ℝ => b p.1) (κ.prod volume) :=
        hb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hb2 : AEMeasurable (fun p : Om × ℝ => 2 * π * p.2 - ξ) (κ.prod volume) := by fun_prop
      exact (Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable
        (hb2.mul hb1)).const_mul I)).aestronglyMeasurable
  simp_rw [hswap]
  have hFc : Continuous F := by
    refine continuous_of_dominated (bound := fun z => ‖θ z‖) (fun ξ => ?_) (fun ξ => ?_)
      hθ.norm ?_
    · exact hθ.aestronglyMeasurable.mul (aestronglyMeasurable_osc_neg hb ξ)
    · refine Eventually.of_forall fun z => ?_
      rw [norm_mul, norm_osc_neg, mul_one]
    · exact Eventually.of_forall fun z => by fun_prop
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (ξ : ℝ) (l : ℝ) => Gh l * F (ξ - 2 * π * l)) (f := fun _ => 0)
    (fun l => ‖Gh l‖ * ∫ z, ‖θ z‖ ∂κ) ?_ ?_ (hGh.norm.mul_const _) ?_
  · simpa using this
  · exact Eventually.of_forall fun ξ => hGh.aestronglyMeasurable.mul
      (hFc.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => Eventually.of_forall fun l => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _)
  · refine Eventually.of_forall fun l => ?_
    have h1 := (h.comp
      (tendsto_atTop_add_const_right atTop (-(2 * π * l)) tendsto_id)).const_mul (Gh l)
    simpa [F, sub_eq_add_neg] using h1

/-- `raj_comp` for an almost everywhere measurable phase `b`. -/
theorem raj_comp' (κ : Measure Om) [SFinite κ] {b : Om → ℝ} (hb : AEMeasurable b κ)
    {θ : Om → ℂ} (hθ : Integrable θ κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, θ z * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0))
    {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun ξ : ℝ => ∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0) := by
  have hac : κ.withDensity (fun z => ‖θ z‖ₑ) ≪ κ := withDensity_absolutelyContinuous _ _
  let ν : Measure ℝ := Measure.map b (κ.withDensity fun z => ‖θ z‖ₑ)
  have hfin : IsFiniteMeasure (κ.withDensity fun z => ‖θ z‖ₑ) :=
    isFiniteMeasure_withDensity hθ.2.ne
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  rw [Metric.tendsto_atTop]
  intro e he
  have hgm : MemLp g 1 ν := (memLp_top_of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall hC)).mono_exponent le_top
  obtain ⟨g', hs, hsm, hle⟩ :=
    MeasureTheory.MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hgm (half_pos he)
  have hθe : AEMeasurable (fun z => ‖θ z‖ₑ) κ := hθ.aestronglyMeasurable.eNorm
  have hdiff : Measurable (fun x => ‖g x - g' x‖ₑ) := (hg.sub hsm.continuous.measurable).eNorm
  have h1 : ∫⁻ z, ‖θ z * (g (b z) - g' (b z))‖ₑ ∂κ ≤ ENNReal.ofReal (e / 2) := by
    refine le_trans (le_of_eq ?_) hle
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · simp only [Pi.sub_apply, ν]
      rw [lintegral_map' hdiff.aemeasurable (hb.mono_ac hac),
        lintegral_withDensity_eq_lintegral_mul₀ (g := fun z => ‖g (b z) - g' (b z)‖ₑ) hθe
        (hdiff.comp_aemeasurable hb)]
      exact lintegral_congr fun z => by simp [eNorm_mul]
    · exact hg.aestronglyMeasurable.sub hsm.continuous.aestronglyMeasurable
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.1 (raj_comp_smooth κ hb hθ h hsm hs) (e / 2) (half_pos he)
  refine ⟨N, fun ξ hξ => ?_⟩
  have h2 := hN ξ hξ
  rw [dist_zero_right] at h2 ⊢
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuous hsm.continuous
  have i1 : Integrable (fun z => θ z * g (b z) * cexp (-(I * ξ * b z))) κ :=
    integrable_mul_osc_neg hb (hθ.mul_bdd (c := C) (hg.comp_aemeasurable hb).aestronglyMeasurable
      (Eventually.of_forall fun z => hC _)) ξ
  have i2 : Integrable (fun z => θ z * g' (b z) * cexp (-(I * ξ * b z))) κ :=
    integrable_mul_osc_neg hb (hθ.mul_bdd (c := C')
      (hsm.continuous.measurable.comp_aemeasurable hb).aestronglyMeasurable
      (Eventually.of_forall fun z => hC' _)) ξ
  have h3 : ‖∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ -
      ∫ z, θ z * g' (b z) * cexp (-(I * ξ * b z)) ∂κ‖ ≤ e / 2 := by
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h1)
    refine lintegral_congr fun z => ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_osc_neg, mul_one, ofReal_norm]
  have h4 := norm_add_le (∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ -
      ∫ z, θ z * g' (b z) * cexp (-(I * ξ * b z)) ∂κ)
      (∫ z, θ z * g' (b z) * cexp (-(I * ξ * b z)) ∂κ)
  rw [sub_add_cancel] at h4
  linarith

/-- **Functions of the phase as densities.**  Let `θ ∈ L¹(κ)` be complex and
`∫ θ e^{-iξb} dκ → 0` as `ξ → ∞`.  Then `∫ θ g(b) e^{-iξb} dκ → 0` for every bounded Borel function
`g`. -/
theorem raj_comp {Om : Type*} [MeasurableSpace Om] (κ : Measure Om) [SFinite κ] {b : Om → ℝ}
    (hb : Measurable b) {θ : Om → ℂ} (hθ : Integrable θ κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, θ z * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0))
    {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun ξ : ℝ => ∫ z, θ z * g (b z) * cexp (-(I * ξ * b z)) ∂κ) atTop (𝓝 0) :=
  raj_comp' κ hb.aemeasurable hθ h hg hC

/-- `raj_comp'` with the exponent `iξb`. -/
theorem raj_comp_pos (κ : Measure Om) [SFinite κ] {b : Om → ℝ} (hb : AEMeasurable b κ)
    {θ : Om → ℂ} (hθ : Integrable θ κ)
    (h : Tendsto (fun ξ : ℝ => ∫ z, θ z * cexp (I * ξ * b z) ∂κ) atTop (𝓝 0))
    {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun ξ : ℝ => ∫ z, θ z * g (b z) * cexp (I * ξ * b z) ∂κ) atTop (𝓝 0) := by
  have hθ' : Integrable (fun z => conj (θ z)) κ := Complex.conjCLE.integrable_comp_iff.2 hθ
  have h1 := raj_comp' κ hb hθ' ((tendsto_osc_neg_iff κ b _ atTop).2 (by simpa using h))
    (g := fun x => conj (g x)) (Complex.continuous_conj.measurable.comp hg) (C := C)
    (by simpa using hC)
  have h2 := (tendsto_osc_neg_iff κ b (fun z => conj (θ z) * conj (g (b z))) atTop).1 h1
  simpa using h2

end NextOrder.Ex

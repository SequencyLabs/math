import Results.Wall.Defs

/-! Package A6: weak directional derivatives in `L²`. Countably many test functions suffice,
slicing of a weak derivative in a product, the converse, uniqueness, linear changes of variables. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal

noncomputable section

namespace Results.Wall.SlicesAux

/-- `g` is the weak derivative of `f` in the direction `v`. -/
def WeakD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (f g : E → ℂ) (v : E) : Prop :=
  ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, g x * φ x ∂μ

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- The derivative of a test function in one direction is in `L²`. -/
theorem memLp_fderiv_apply [SecondCountableTopology E] {φ : E → ℂ} (h1 : ContDiff ℝ ∞ φ)
    (h2 : HasCompactSupport φ) (v : E) : MemLp (fun x => fderiv ℝ φ x v) 2 μ :=
  Continuous.memLp_of_hasCompactSupport
    ((h1.continuous_fderiv (by simp)).clm_apply continuous_const) (h2.fderiv_apply ℝ v)

/-- A test function is in `L²`. -/
theorem memLp_testFn [SecondCountableTopology E] {φ : E → ℂ} (h1 : ContDiff ℝ ∞ φ)
    (h2 : HasCompactSupport φ) : MemLp φ 2 μ :=
  h1.continuous.memLp_of_hasCompactSupport h2

/-- `∫ f u` as an inner product. -/
theorem integral_mul_eq_inner {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} {f u : Z → ℂ}
    (hf : MemLp (fun x => conj (f x)) 2 κ) (hu : MemLp u 2 κ) :
    ∫ x, f x * u x ∂κ = inner ℂ (hf.toLp _) (hu.toLp u) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- Countably many test functions suffice for a weak derivative of `L²` functions. -/
theorem exists_countable_weakD [SecondCountableTopology E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] (v : E) :
    ∃ D : Set (E → ℂ), D.Countable ∧ (∀ φ ∈ D, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ) ∧
      ∀ f g : E → ℂ, MemLp f 2 μ → MemLp g 2 μ →
        (∀ φ ∈ D, ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, g x * φ x ∂μ) → WeakD μ f g v := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  set S : Set (Lp ℂ 2 μ × Lp ℂ 2 μ) := {p | ∃ φ : E → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (p.1 : E → ℂ) =ᵐ[μ] (fun x => fderiv ℝ φ x v) ∧ (p.2 : E → ℂ) =ᵐ[μ] φ} with hS
  obtain ⟨C, hC, hCd⟩ := TopologicalSpace.exists_countable_dense S
  have hch : ∀ p : S, ∃ φ : E → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ((p : Lp ℂ 2 μ × Lp ℂ 2 μ).1 : E → ℂ) =ᵐ[μ] (fun x => fderiv ℝ φ x v) ∧
      ((p : Lp ℂ 2 μ × Lp ℂ 2 μ).2 : E → ℂ) =ᵐ[μ] φ := fun p => p.2
  choose Φ h1 h2 h3 h4 using hch
  refine ⟨Φ '' C, hC.image _, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact ⟨h1 p, h2 p⟩
  intro f g hf hg hD φ hφ1 hφ2
  have hf' : MemLp (fun x => conj (f x)) 2 μ := hf.star
  have hg' : MemLp (fun x => conj (g x)) 2 μ := hg.star
  -- the identity as a closed condition on the pair
  have key : ∀ (ψ : E → ℂ) (p : Lp ℂ 2 μ × Lp ℂ 2 μ), (p.1 : E → ℂ) =ᵐ[μ]
      (fun x => fderiv ℝ ψ x v) → (p.2 : E → ℂ) =ᵐ[μ] ψ →
      (inner ℂ (hf'.toLp _) p.1 + inner ℂ (hg'.toLp _) p.2 = 0 ↔
        ∫ x, f x * fderiv ℝ ψ x v ∂μ = -∫ x, g x * ψ x ∂μ) := by
    intro ψ p e1 e2
    have a : inner ℂ (hf'.toLp _) p.1 = ∫ x, f x * fderiv ℝ ψ x v ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf'.coeFn_toLp, e1] with x a1 a2
      rw [a1, a2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    have b : inner ℂ (hg'.toLp _) p.2 = ∫ x, g x * ψ x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg'.coeFn_toLp, e2] with x a1 a2
      rw [a1, a2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rw [a, b, add_eq_zero_iff_eq_neg]
  have hcl : IsClosed {p : S | inner ℂ (hf'.toLp _) (p : Lp ℂ 2 μ × Lp ℂ 2 μ).1
      + inner ℂ (hg'.toLp _) (p : Lp ℂ 2 μ × Lp ℂ 2 μ).2 = 0} :=
    isClosed_eq (Continuous.add
      (continuous_const.inner (continuous_fst.comp continuous_subtypeVal))
      (continuous_const.inner (continuous_snd.comp continuous_subtypeVal))) continuous_const
  have hsub : C ⊆ {p : S | inner ℂ (hf'.toLp _) (p : Lp ℂ 2 μ × Lp ℂ 2 μ).1
      + inner ℂ (hg'.toLp _) (p : Lp ℂ 2 μ × Lp ℂ 2 μ).2 = 0} := fun p hp =>
    (key (Φ p) _ (h3 p) (h4 p)).2 (hD _ ⟨p, hp, rfl⟩)
  have hall := hcl.closure_subset_iff.2 hsub
  have m1 := memLp_fderiv_apply (μ := μ) hφ1 hφ2 v
  have m2 := memLp_testFn (μ := μ) hφ1 hφ2
  have hp : (m1.toLp _, m2.toLp _) ∈ S :=
    ⟨φ, hφ1, hφ2, m1.coeFn_toLp, m2.coeFn_toLp⟩
  have := hall (hCd ⟨_, hp⟩)
  exact (key φ _ m1.coeFn_toLp m2.coeFn_toLp).1 this

/-- Constant multiples. -/
theorem WeakD.const_mul {f g : E → ℂ} {v : E} (h : WeakD μ f g v) (c : ℂ) :
    WeakD μ (fun x => c * f x) (fun x => c * g x) v := fun φ h1 h2 => by
  simp only [mul_assoc, integral_const_mul]
  rw [h φ h1 h2, mul_neg]

/-- Changing the functions on null sets. -/
theorem WeakD.congr {f g f' g' : E → ℂ} {v : E} (h : WeakD μ f g v) (hf : f =ᵐ[μ] f')
    (hg : g =ᵐ[μ] g') : WeakD μ f' g' v := fun φ h1 h2 => by
  have a : ∫ x, f' x * fderiv ℝ φ x v ∂μ = ∫ x, f x * fderiv ℝ φ x v ∂μ :=
    integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
  have b : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  rw [a, b, h φ h1 h2]

/-- The weak derivative is unique. -/
theorem WeakD.unique [FiniteDimensional ℝ E] {f g g' : E → ℂ} {v : E} (h : WeakD μ f g v)
    (h' : WeakD μ f g' v) (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ) : g =ᵐ[μ] g' := by
  have hd : LocallyIntegrable (fun x => g x - g' x) μ :=
    (hg.sub hg').locallyIntegrable one_le_two
  have h0 : ∀ᵐ x ∂μ, g x - g' x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hd fun r hr hc => ?_
    have h1 : ContDiff ℝ ∞ fun x => (r x : ℂ) := Complex.ofRealCLM.contDiff.comp hr
    have h2 : HasCompactSupport fun x => (r x : ℂ) := hc.comp_left Complex.ofReal_zero
    have e := (h _ h1 h2).symm.trans (h' _ h1 h2)
    have i1 : Integrable (fun x => g x * (r x : ℂ)) μ := hg.integrable_mul (memLp_testFn h1 h2)
    have i2 : Integrable (fun x => g' x * (r x : ℂ)) μ := hg'.integrable_mul (memLp_testFn h1 h2)
    have e2 : ∫ x, r x • (g x - g' x) ∂μ
        = (∫ x, g x * (r x : ℂ) ∂μ) - ∫ x, g' x * (r x : ℂ) ∂μ := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.real_smul]
      ring
    rw [e2, neg_inj.1 e, sub_self]
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

end Basic

/-- A linear change of variables that preserves the measure. -/
theorem WeakD.comp_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} {ν : Measure F} (L : E ≃L[ℝ] F)
    (hL : MeasurePreserving L μ ν) {f g : F → ℂ} {v : F} (h : WeakD ν f g v) :
    WeakD μ (fun x => f (L x)) (fun x => g (L x)) (L.symm v) := by
  intro φ h1 h2
  have hL' : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have t1 : ContDiff ℝ ∞ (φ ∘ L.symm) := h1.comp L.symm.contDiff
  have t2 : HasCompactSupport (φ ∘ L.symm) := h2.comp_homeomorph L.symm.toHomeomorph
  have e := h _ t1 t2
  rw [← hL.integral_comp hL', ← hL.integral_comp hL' (fun y => g y * (φ ∘ L.symm) y)] at e
  have d : ∀ x, fderiv ℝ (φ ∘ L.symm) (L x) v = fderiv ℝ φ x (L.symm v) := fun x => by
    rw [L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, L.symm_apply_apply]
    rfl
  simpa only [d, Function.comp_apply, L.symm_apply_apply] using e

section Prod

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ]
  [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν]

/-- Almost every section of an `L²` function is in `L²`. -/
theorem ae_memLp_prod_left {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (x, y)) 2 μ := by
  have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  filter_upwards [h.prod_left_ae, hf.aestronglyMeasurable.prod_swap.prodMk_left] with y h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- Almost every section of a weak derivative is the weak derivative of the section. -/
theorem ae_weakD_sect {f g : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (v : X) (h : ∀ φ : X → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ η : Y → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z, f z * (fderiv ℝ φ z.1 v * (η z.2 : ℂ)) ∂μ.prod ν
          = -∫ z, g z * (φ z.1 * (η z.2 : ℂ)) ∂μ.prod ν) :
    ∀ᵐ y ∂ν, WeakD μ (fun x => f (x, y)) (fun x => g (x, y)) v := by
  obtain ⟨D, hD, hDt, hDw⟩ := exists_countable_weakD μ v
  have one : ∀ φ ∈ D, ∀ᵐ y ∂ν, ∫ x, f (x, y) * fderiv ℝ φ x v ∂μ
      = -∫ x, g (x, y) * φ x ∂μ := by
    intro φ hφ
    obtain ⟨t1, t2⟩ := hDt φ hφ
    have m1 := memLp_fderiv_apply (μ := μ) t1 t2 v
    have m2 := memLp_testFn (μ := μ) t1 t2
    -- integrability against a cut-off in `y`
    have prodL : ∀ (a : X → ℂ), MemLp a 2 μ → Continuous a → ∀ b : Y → ℂ, MemLp b 2 ν →
        Continuous b → MemLp (fun z : X × Y => a z.1 * b z.2) 2 (μ.prod ν) := by
      intro a ha hac b hb hbc
      have hm : AEStronglyMeasurable (fun z : X × Y => a z.1 * b z.2) (μ.prod ν) :=
        ((hac.comp continuous_fst).mul (hbc.comp continuous_snd)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      simp only [norm_mul, mul_pow]
      exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha).mul_prod
        ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
    have c1 : Continuous fun x => fderiv ℝ φ x v :=
      (t1.continuous_fderiv (by simp)).clm_apply continuous_const
    have int : ∀ η : Y → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        Integrable (fun z : X × Y => f z * (fderiv ℝ φ z.1 v * (η z.2 : ℂ))) (μ.prod ν) ∧
        Integrable (fun z : X × Y => g z * (φ z.1 * (η z.2 : ℂ))) (μ.prod ν) := by
      intro η e1 e2
      have s1 : ContDiff ℝ ∞ fun y => (η y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
      have s2 : HasCompactSupport fun y => (η y : ℂ) := e2.comp_left Complex.ofReal_zero
      have m3 := memLp_testFn (μ := ν) s1 s2
      have p1 := prodL (fun x => fderiv ℝ φ x v) m1 c1 (fun y => (η y : ℂ)) m3 s1.continuous
      have p2 := prodL φ m2 t1.continuous (fun y => (η y : ℂ)) m3 s1.continuous
      exact ⟨MemLp.integrable_mul (p := 2) (q := 2) hf p1,
        MemLp.integrable_mul (p := 2) (q := 2) hg p2⟩
    -- the difference is locally integrable
    have loc : ∀ (F : X × Y → ℂ) (a : X → ℂ),
        (∀ η : Y → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
          Integrable (fun z : X × Y => F z * (a z.1 * (η z.2 : ℂ))) (μ.prod ν)) →
        LocallyIntegrable (fun y => ∫ x, F (x, y) * a x ∂μ) ν := by
      intro F a hF
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Y)
      let b : ContDiffBump (0 : Y) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
      have i := (hF b b.contDiff b.hasCompactSupport).integral_prod_right
      refine i.integrableOn.congr_fun (fun y hy => ?_) hK.measurableSet
      have hb : b y = 1 := b.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall ((le_abs_self R).trans (lt_add_one _).le) (hR hy))
      simp [hb]
    have l1 := loc f (fun x => fderiv ℝ φ x v) fun η e1 e2 => (int η e1 e2).1
    have l2 := loc g φ fun η e1 e2 => (int η e1 e2).2
    have h0 : ∀ᵐ y ∂ν, (∫ x, f (x, y) * fderiv ℝ φ x v ∂μ) + ∫ x, g (x, y) * φ x ∂μ = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (l1.add l2) fun η e1 e2 => ?_
      obtain ⟨i1, i2⟩ := int η e1 e2
      have a : ∀ (F : X × Y → ℂ) (a : X → ℂ),
          Integrable (fun z : X × Y => F z * (a z.1 * (η z.2 : ℂ))) (μ.prod ν) →
          Integrable (fun y => η y • ∫ x, F (x, y) * a x ∂μ) ν ∧
          ∫ y, η y • ∫ x, F (x, y) * a x ∂μ ∂ν
            = ∫ z, F z * (a z.1 * (η z.2 : ℂ)) ∂μ.prod ν := by
        intro F a i
        have e : (fun y => η y • ∫ x, F (x, y) * a x ∂μ)
            = fun y => ∫ x, F (x, y) * (a x * (η y : ℂ)) ∂μ := by
          funext y
          rw [Complex.real_smul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          ring
        rw [e]
        exact ⟨i.integral_prod_right, (integral_prod_symm _ i).symm⟩
      obtain ⟨j1, k1⟩ := a f (fun x => fderiv ℝ φ x v) i1
      obtain ⟨j2, k2⟩ := a g φ i2
      simp only [smul_add]
      rw [integral_add j1 j2, k1, k2, h φ t1 t2 η e1 e2, neg_add_cancel]
    filter_upwards [h0] with y hy
    exact eq_neg_of_add_eq_zero_left hy
  filter_upwards [(ae_ball_iff hD).2 one, ae_memLp_prod_left hf, ae_memLp_prod_left hg]
    with y h1 h2 h3
  exact hDw _ _ h2 h3 h1

/-- If almost every section has a weak derivative, so has the function. -/
theorem weakD_prod {f g : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (v : X) (h : ∀ᵐ y ∂ν, WeakD μ (fun x => f (x, y)) (fun x => g (x, y)) v) :
    WeakD (μ.prod ν) f g (v, 0) := by
  intro χ h1 h2
  have i1 : Integrable (fun z => f z * fderiv ℝ χ z (v, 0)) (μ.prod ν) :=
    hf.integrable_mul (memLp_fderiv_apply h1 h2 _)
  have i2 : Integrable (fun z => g z * χ z) (μ.prod ν) := hg.integrable_mul (memLp_testFn h1 h2)
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  have emb : HasCompactSupport fun x => χ (x, y) :=
    HasCompactSupport.intro (h2.isCompact.image continuous_fst) fun x hx => by
      by_contra hne
      exact hx ⟨(x, y), subset_tsupport _ hne, rfl⟩
  have d : ∀ x, fderiv ℝ (fun x => χ (x, y)) x v = fderiv ℝ χ (x, y) (v, 0) := fun x => by
    have a := ((h1.differentiable (by simp) (x, y)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
    have b : HasFDerivAt (fun x => χ (x, y)) ((fderiv ℝ χ (x, y)).comp
        ((ContinuousLinearMap.id ℝ X).prod 0)) x := a
    rw [b.fderiv]
    rfl
  have := hy (fun x => χ (x, y)) (h1.comp (contDiff_id.prodMk contDiff_const)) emb
  simpa only [d] using this

/-- A weak derivative in a product, tested with products of test functions. -/
theorem WeakD.tensor {f g : X × Y → ℂ} {v : X} (W : WeakD (μ.prod ν) f g (v, 0))
    {φ : X → ℂ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) {η : Y → ℂ}
    (e1 : ContDiff ℝ ∞ η) (e2 : HasCompactSupport η) :
    ∫ z, f z * (fderiv ℝ φ z.1 v * η z.2) ∂μ.prod ν
      = -∫ z, g z * (φ z.1 * η z.2) ∂μ.prod ν := by
  have s : ContDiff ℝ ∞ fun z : X × Y => φ z.1 * η z.2 :=
    (h1.comp contDiff_fst).mul (e1.comp contDiff_snd)
  have c : HasCompactSupport fun z : X × Y => φ z.1 * η z.2 :=
    HasCompactSupport.intro (h2.isCompact.prod e2.isCompact) fun z hz => by
      by_cases h : z.1 ∈ tsupport φ
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hz ⟨h, h'⟩, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  have d : ∀ z : X × Y, fderiv ℝ (fun z : X × Y => φ z.1 * η z.2) z (v, 0)
      = fderiv ℝ φ z.1 v * η z.2 := fun z => by
    have a : HasFDerivAt (fun z : X × Y => φ z.1)
        ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ X Y)) z :=
      HasFDerivAt.comp (g := φ) z ((h1.differentiable (by simp) z.1).hasFDerivAt) hasFDerivAt_fst
    have b : HasFDerivAt (fun z : X × Y => η z.2)
        ((fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ X Y)) z :=
      HasFDerivAt.comp (g := η) z ((e1.differentiable (by simp) z.2).hasFDerivAt) hasFDerivAt_snd
    have m : HasFDerivAt (fun z : X × Y => φ z.1 * η z.2)
        (φ z.1 • (fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ X Y)
          + η z.2 • (fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ X Y)) z := a.mul b
    rw [m.fderiv]
    simp [mul_comm]
  have := W (fun z : X × Y => φ z.1 * η z.2) s c
  simpa only [d] using this

/-- Almost every section of a weak derivative in a product is a weak derivative. -/
theorem WeakD.sect {f g : X × Y → ℂ} {v : X} (W : WeakD (μ.prod ν) f g (v, 0))
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, WeakD μ (fun x => f (x, y)) (fun x => g (x, y)) v :=
  by
  refine ae_weakD_sect hf hg v fun φ h1 h2 η e1 e2 => ?_
  have s1 : ContDiff ℝ ∞ fun y => (η y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
  have s2 : HasCompactSupport fun y => (η y : ℂ) := e2.comp_left Complex.ofReal_zero
  exact WeakD.tensor (η := fun y => (η y : ℂ)) W h1 h2 s1 s2

end Prod

end Results.Wall.SlicesAux

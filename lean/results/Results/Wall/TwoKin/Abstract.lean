import Results.Wall.Defs

/-! Package A14: facts on a general Hilbert space used for the second-order bound. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoKinAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `e^{tM} e^{-tM} = 1`. -/
theorem exp_cancel (M : H →L[ℂ] H) (t : ℝ) (v : H) :
    NormedSpace.exp ((t : ℂ) • M) (NormedSpace.exp (((-t : ℝ) : ℂ) • M) v) = v := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have h : Commute ((t : ℂ) • M) (((-t : ℝ) : ℂ) • M) :=
    ((Commute.refl M).smul_left _).smul_right _
  have e := NormedSpace.exp_add_of_commute h
  rw [← add_smul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_smul,
    NormedSpace.exp_zero] at e
  exact (congrArg (fun A : H →L[ℂ] H => A v) e).symm

/-- For self-adjoint `M`, `⟨e^{tM} u, e^{-tM} v⟩ = ⟨u, v⟩`. -/
theorem inner_exp {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (t : ℝ) (u v : H) :
    ⟪NormedSpace.exp ((t : ℂ) • M) u, NormedSpace.exp (((-t : ℝ) : ℂ) • M) v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h1 : IsSelfAdjoint ((t : ℂ) • M) :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (t : ℂ) from Complex.conj_ofReal t) hM
  have h2 : IsSelfAdjoint (NormedSpace.exp ((t : ℂ) • M)) := h1.exp
  have h3 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h2) u
    (NormedSpace.exp (((-t : ℝ) : ℂ) • M) v)
  exact h3.trans (congrArg (fun w => ⟪u, w⟫_ℂ) (exp_cancel M t v))

/-- A compactly supported continuous function times a vector is in `L²`. -/
theorem memLp_smul_vec {f : E3 → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (b : H) :
    MemLp (fun x => f x • b) 2 volume :=
  (hf.smul continuous_const).memLp_of_hasCompactSupport (hc.smul_right (f' := fun _ => b))

/-- The classical derivative of a smooth function along a coordinate. -/
def dv (a : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ := fderiv ℝ f x (EuclideanSpace.single a 1)

/-- The derivative of a smooth function is continuous. -/
theorem continuous_dv (a : Fin 3) {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (dv a f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The derivative of a compactly supported function has compact support. -/
theorem compact_dv (a : Fin 3) {f : E3 → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (dv a f) :=
  hc.fderiv_apply ℝ _

/-- Integration by parts against a test function. -/
theorem integral_test_mul (a : Fin 3) {η : E3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) * f x
      = -∫ x, ((η x : ℝ) : ℂ) * dv a f x := by
  have hη' : ContDiff ℝ ∞ (fun x => ((η x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  have hηc' : HasCompactSupport (fun x => ((η x : ℝ) : ℂ)) :=
    hηc.comp_left Complex.ofReal_zero
  have hd : ∀ x, dv a (fun x => ((η x : ℝ) : ℂ)) x
      = ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) := by
    intro x
    have h := (Complex.ofRealCLM.hasFDerivAt (x := η x)).comp x
      ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt)
    have h' : fderiv ℝ (fun x => ((η x : ℝ) : ℂ)) x
        = Complex.ofRealCLM.comp (fderiv ℝ η x) := h.fderiv
    rw [dv, h']
    rfl
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (𝕜 := ℂ) (μ := (volume : Measure E3)) (f := fun x => ((η x : ℝ) : ℂ)) (g := f)
    (v := EuclideanSpace.single a (1 : ℝ))
    (((continuous_dv a hη').mul hf.continuous).integrable_of_hasCompactSupport
      (compact_dv a hηc').mul_right)
    ((hη'.continuous.mul (continuous_dv a hf)).integrable_of_hasCompactSupport hηc'.mul_right)
    ((hη'.continuous.mul hf.continuous).integrable_of_hasCompactSupport hηc'.mul_right)
    (fun x _ => (hη'.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
  have key' : ∫ x, ((η x : ℝ) : ℂ) * dv a f x
      = -∫ x, dv a (fun x => ((η x : ℝ) : ℂ)) x * f x := key
  simp only [hd] at key'
  rw [key', neg_neg]

/-- The weak derivative of `x ↦ E (v x + Σ ε_k(x) b_k)`. -/
theorem weak_deriv {ι : Type*} [Fintype ι] (a : Fin 3) {v g F : E3 → H} (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) {ε : ι → E3 → ℂ} (hε : ∀ k, ContDiff ℝ ∞ (ε k))
    (hεc : ∀ k, HasCompactSupport (ε k)) (b : ι → H) (E : H →L[ℂ] H)
    (hF : ∀ᵐ x, F x = E (v x + ∑ k, ε k x • b k))
    (hw : ∀ η : E3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • v x
        = -∫ x, ((η x : ℝ) : ℂ) • g x)
    (η : E3 → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • F x
      = -∫ x, ((η x : ℝ) : ℂ) • E (g x + ∑ k, dv a (ε k) x • b k) := by
  set d : E3 → ℂ := fun x => ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) with hd
  set h : E3 → ℂ := fun x => ((η x : ℝ) : ℂ) with hh
  have dc : Continuous d :=
    Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have dk : HasCompactSupport d :=
    (hηc.fderiv_apply ℝ (EuclideanSpace.single a (1 : ℝ))).comp_left Complex.ofReal_zero
  have hc : Continuous h := Complex.continuous_ofReal.comp hη.continuous
  have hk : HasCompactSupport h := hηc.comp_left Complex.ofReal_zero
  have i1 : Integrable fun x => d x • v x :=
    (hv.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport dc dk
  have i2 : Integrable fun x => h x • g x :=
    (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hc hk
  have i3 : ∀ k, Integrable fun x => (d x * ε k x) • b k := fun k =>
    ((dc.mul (hε k).continuous).integrable_of_hasCompactSupport dk.mul_right).smul_const _
  have i4 : ∀ k, Integrable fun x => (h x * dv a (ε k) x) • b k := fun k =>
    ((hc.mul (continuous_dv a (hε k))).integrable_of_hasCompactSupport hk.mul_right).smul_const _
  have i5 : Integrable fun x => ∑ k, (d x * ε k x) • b k := integrable_finsetSum _ fun k _ => i3 k
  have i6 : Integrable fun x => ∑ k, (h x * dv a (ε k) x) • b k :=
    integrable_finsetSum _ fun k _ => i4 k
  have e1 : ∫ x, d x • F x = E ((∫ x, d x • v x) + ∑ k, (∫ x, d x * ε k x) • b k) := by
    have : ∫ x, d x • F x = ∫ x, E (d x • v x + ∑ k, (d x * ε k x) • b k) := by
      refine integral_congr_ae (hF.mono fun x hx => ?_)
      simp only [hx, ← map_smul, smul_add, Finset.smul_sum, smul_smul]
    rw [this, E.integral_comp_comm, integral_add i1 i5, integral_finsetSum _ fun k _ => i3 k]
    · simp only [integral_smul_const]
    · exact i1.add i5
  have e2 : ∫ x, h x • E (g x + ∑ k, dv a (ε k) x • b k)
      = E ((∫ x, h x • g x) + ∑ k, (∫ x, h x * dv a (ε k) x) • b k) := by
    have : ∫ x, h x • E (g x + ∑ k, dv a (ε k) x • b k)
        = ∫ x, E (h x • g x + ∑ k, (h x * dv a (ε k) x) • b k) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [← map_smul, smul_add, Finset.smul_sum, smul_smul]
    rw [this, E.integral_comp_comm, integral_add i2 i6, integral_finsetSum _ fun k _ => i4 k]
    · simp only [integral_smul_const]
    · exact i2.add i6
  have e3 : ∀ k, ∫ x, d x * ε k x = -∫ x, h x * dv a (ε k) x := fun k =>
    integral_test_mul a hη hηc (hε k)
  have e4 : ∫ x, d x • v x = -∫ x, h x • g x := hw η hη hηc
  change ∫ x, d x • F x = -∫ x, h x • E (g x + ∑ k, dv a (ε k) x • b k)
  rw [e1, e2, e4, ← map_neg]
  congr 1
  simp only [e3, neg_smul, Finset.sum_neg_distrib, neg_add]

/-- Cauchy--Schwarz for a finite combination. -/
theorem norm_sum_smul_sq_le {ι : Type*} [Fintype ι] (c : ι → ℂ) (b : ι → H) :
    ‖∑ i, c i • b i‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h : ‖∑ i, c i • b i‖ ≤ ∑ i, ‖c i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_smul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Coefficients with disjoint supports: there is no double sum over the sites. -/
theorem norm_sites_sq_le {J ι : Type*} [Fintype J] [Fintype ι] (c : J → ι → ℂ) (b : J → ι → H)
    (hd : ∀ j j' i i', c j i ≠ 0 → c j' i' ≠ 0 → j = j') :
    ‖∑ j, ∑ i, c j i • b j i‖ ^ 2 ≤ ∑ j, (∑ i, ‖c j i‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2 := by
  have nn : ∀ j, 0 ≤ (∑ i, ‖c j i‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2 := fun j =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases h : ∃ j i, c j i ≠ 0
  · obtain ⟨j0, i0, h0⟩ := h
    have e : ∑ j, ∑ i, c j i • b j i = ∑ i, c j0 i • b j0 i := by
      refine Finset.sum_eq_single j0 (fun j _ hj => ?_) (fun hj => absurd (Finset.mem_univ _) hj)
      refine Finset.sum_eq_zero fun i _ => ?_
      have : c j i = 0 := by
        by_contra hc
        exact hj (hd j j0 i i0 hc h0)
      rw [this, zero_smul]
    rw [e]
    exact (norm_sum_smul_sq_le _ _).trans
      (Finset.single_le_sum (f := fun j => (∑ i, ‖c j i‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2)
        (fun j _ => nn j) (Finset.mem_univ j0))
  · push Not at h
    simp only [h, zero_smul, Finset.sum_const_zero, norm_zero]
    simpa using Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (le_refl (0 : ℝ)) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        sq_nonneg ‖b j i‖)

/-- The integrated form of `norm_sites_sq_le`, summed over the two spin components. -/
theorem integral_sites_le {J ι : Type*} [Fintype J] [Fintype ι] (c : J → ι → Fin 2 → E3 → ℂ)
    (hc : ∀ j i σ, Continuous (c j i σ)) (hk : ∀ j i σ, HasCompactSupport (c j i σ))
    (hd : ∀ x j j' i i' σ σ', c j i σ x ≠ 0 → c j' i' σ' x ≠ 0 → j = j') (b : J → ι → H)
    (d : ι → ℝ) (hcd : ∀ j i, ∑ σ, ∫ x, ‖c j i σ x‖ ^ 2 = d i) (B : J → ℝ)
    (hb : ∀ j, ∑ i, ‖b j i‖ ^ 2 ≤ B j) (hd0 : ∀ i, 0 ≤ d i) :
    ∑ σ, ∫ x, ‖∑ j, ∑ i, c j i σ x • b j i‖ ^ 2 ≤ (∑ i, d i) * ∑ j, B j := by
  have m : ∀ j i σ, Integrable fun x => ‖c j i σ x‖ ^ 2 := fun j i σ =>
    (memLp_two_iff_integrable_sq_norm (hc j i σ).aestronglyMeasurable).1
      ((hc j i σ).memLp_of_hasCompactSupport (hk j i σ))
  have mm : ∀ j σ, Integrable fun x => ∑ i, ‖c j i σ x‖ ^ 2 := fun j σ =>
    integrable_finsetSum _ fun i _ => m j i σ
  have m1 : ∀ σ, Integrable fun x => ∑ j, (∑ i, ‖c j i σ x‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2 := fun σ =>
    integrable_finsetSum _ fun j _ => (mm j σ).mul_const _
  have h1 : ∀ σ, ∫ x, ‖∑ j, ∑ i, c j i σ x • b j i‖ ^ 2
      ≤ ∑ j, (∫ x, ∑ i, ‖c j i σ x‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2 := by
    intro σ
    have e : ∫ x, ∑ j, (∑ i, ‖c j i σ x‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2
        = ∑ j, (∫ x, ∑ i, ‖c j i σ x‖ ^ 2) * ∑ i, ‖b j i‖ ^ 2 := by
      rw [integral_finsetSum _ fun j _ => (mm j σ).mul_const _]
      simp only [integral_mul_const]
    rw [← e]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (m1 σ)
      (Eventually.of_forall fun x => norm_sites_sq_le (fun j i => c j i σ x) b
        fun j j' i i' h h' => hd x j j' i i' σ σ h h')
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : ∑ σ, ∫ x, ∑ i, ‖c j i σ x‖ ^ 2 = ∑ i, d i := by
    simp only [integral_finsetSum _ fun i (_ : i ∈ Finset.univ) => m j i _]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hcd j i
  rw [← Finset.sum_mul, e]
  exact mul_le_mul_of_nonneg_left (hb j) (Finset.sum_nonneg fun i _ => hd0 i)

/-- The pointwise second-order estimate. -/
theorem cross_le (g D D' : H) {s : ℝ} (hs : 0 ≤ s) (h0 : s = 0 → D + D' = 0) :
    |(⟪g + D, g + D'⟫_ℂ).re - ‖g‖ ^ 2|
      ≤ (s * ‖g‖ ^ 2 + ‖D + D'‖ ^ 2 / s) / 2 + (‖D‖ ^ 2 + ‖D'‖ ^ 2) / 2 := by
  have e : (⟪g + D, g + D'⟫_ℂ).re - ‖g‖ ^ 2 = (⟪g, D + D'⟫_ℂ).re + (⟪D, D'⟫_ℂ).re := by
    have h1 : (⟪D, g⟫_ℂ).re = (⟪g, D⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have h2 : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    simp only [inner_add_left, inner_add_right, Complex.add_re, h1, h2]
    ring
  have a1 : |(⟪g, D + D'⟫_ℂ).re| ≤ (s * ‖g‖ ^ 2 + ‖D + D'‖ ^ 2 / s) / 2 := by
    rcases hs.eq_or_lt with h | h
    · subst h
      simp [h0 rfl]
    · refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      have : 0 ≤ (s * ‖g‖ - ‖D + D'‖) ^ 2 / s := div_nonneg (sq_nonneg _) h.le
      have e' : (s * ‖g‖ - ‖D + D'‖) ^ 2 / s
          = s * ‖g‖ ^ 2 + ‖D + D'‖ ^ 2 / s - 2 * (‖g‖ * ‖D + D'‖) := by
        field_simp
        ring
      linarith
  have a2 : |(⟪D, D'⟫_ℂ).re| ≤ (‖D‖ ^ 2 + ‖D'‖ ^ 2) / 2 := by
    refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    nlinarith [sq_nonneg (‖D‖ - ‖D'‖)]
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add a1 a2)

/-- `Re ⟨u, v⟩` is integrable for `u, v ∈ L²`. -/
theorem integrable_re_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → H}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x => (⟪u x, v x⟫_ℂ).re) μ := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  refine (hu2.add hv2).mono'
    (Complex.continuous_re.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_)
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖]

/-- The integrated second-order estimate. -/
theorem integral_cross_le {g D D' : E3 → H} (hg : MemLp g 2 volume) (hD : MemLp D 2 volume)
    (hD' : MemLp D' 2 volume) {s : ℝ} (hs : 0 ≤ s) (h0 : s = 0 → ∀ x, D x + D' x = 0) :
    |(∫ x, (⟪g x + D x, g x + D' x⟫_ℂ).re) - ∫ x, ‖g x‖ ^ 2|
      ≤ (s * (∫ x, ‖g x‖ ^ 2) + (∫ x, ‖D x + D' x‖ ^ 2) / s) / 2
        + ((∫ x, ‖D x‖ ^ 2) + ∫ x, ‖D' x‖ ^ 2) / 2 := by
  have sq : ∀ {u : E3 → H}, MemLp u 2 volume → Integrable fun x => ‖u x‖ ^ 2 := fun hu =>
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have i0 : Integrable fun x => (⟪g x + D x, g x + D' x⟫_ℂ).re :=
    integrable_re_inner (hg.add hD) (hg.add hD')
  have i1 := sq hg
  have i2 : Integrable fun x => ‖D x + D' x‖ ^ 2 := sq (hD.add hD')
  have i3 := sq hD
  have i4 := sq hD'
  have i5 : Integrable fun x => (s * ‖g x‖ ^ 2 + ‖D x + D' x‖ ^ 2 / s) / 2 :=
    ((i1.const_mul s).add (i2.div_const s)).div_const 2
  have i6 : Integrable fun x => (‖D x‖ ^ 2 + ‖D' x‖ ^ 2) / 2 := (i3.add i4).div_const 2
  have e : ∫ x, ((s * ‖g x‖ ^ 2 + ‖D x + D' x‖ ^ 2 / s) / 2 + (‖D x‖ ^ 2 + ‖D' x‖ ^ 2) / 2)
      = (s * (∫ x, ‖g x‖ ^ 2) + (∫ x, ‖D x + D' x‖ ^ 2) / s) / 2
        + ((∫ x, ‖D x‖ ^ 2) + ∫ x, ‖D' x‖ ^ 2) / 2 := by
    rw [integral_add i5 i6, integral_div, integral_div,
      integral_add (i1.const_mul s) (i2.div_const s), integral_add i3 i4, integral_const_mul,
      integral_div]
  rw [← e, ← integral_sub i0 i1, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (i0.sub i1).norm (i5.add i6)
    fun x => ?_)
  rw [Real.norm_eq_abs]
  exact cross_le _ _ _ hs fun h => h0 h x

end Results.Wall.TwoKinAux

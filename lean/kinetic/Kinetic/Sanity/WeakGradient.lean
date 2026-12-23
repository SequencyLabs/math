/-
Kinetic energy at prescribed density: checks of the weak gradient and of the Dirichlet energy.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Statement
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Checks of `IsWeakGradient`, `MemH1` and `dirichlet`

1. The weak gradient is unique almost everywhere, so the infimum in `dirichlet` is over one value
   on `H¹` (`dirichlet_eq`) and over the empty set outside it (`dirichlet_lt_top_iff`).
2. For test functions it is the classical gradient (`isWeakGradient_of_contDiff`).
3. `dirichlet` depends only on the class modulo null sets, is a quadratic form, is unchanged by
   linear isometries of the values and has the right behaviour under dilations.
4. The jump of an indicator function costs infinite energy (`dirichlet_indicator_ball`).
5. The product rule for multiplication by a smooth bounded function with bounded gradient.
6. The definition has no content if the values lie in a space that is not complete
   (`isWeakGradient_of_not_completeSpace`).  The statement file uses only `ℝ` and `ℂ^q`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace Kinetic

/-! ## Uniqueness, classical gradients, homogeneity -/

section DirichletFacts

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weak gradient is unique almost everywhere. -/
theorem IsWeakGradient.unique [CompleteSpace F] {f : Pos d → F} {G G' : Fin d → Pos d → F}
    (h : IsWeakGradient f G) (h' : IsWeakGradient f G') (j : Fin d) : G j =ᵐ[volume] G' j := by
  refine ae_eq_of_integral_contDiff_smul_eq ((h.memLp_grad j).locallyIntegrable (by norm_num))
    ((h'.memLp_grad j).locallyIntegrable (by norm_num)) fun φ hφ hc => ?_
  have := (h.integral_eq j φ hφ hc).symm.trans (h'.integral_eq j φ hφ hc)
  exact neg_injective this

/-- On `H¹` the Dirichlet energy is `∑_j ∫ |∂_j f|²`. -/
theorem dirichlet_eq [CompleteSpace F] {f : Pos d → F} {G : Fin d → Pos d → F} (h : IsWeakGradient
    f G) :
    dirichlet f = ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 := by
  refine le_antisymm (iInf₂_le G h) (le_iInf₂ fun G' h' => le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => lintegral_congr_ae ?_
  filter_upwards [h.unique h' j] with x hx
  rw [hx]

omit [NormedSpace ℝ F] in
theorem lintegral_sq_lt_top {g : Pos d → F} (hg : MemLp g 2 volume) : ∫⁻ x, ‖g x‖ₑ ^ 2 < ⊤ := by
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hg.eLpNorm_lt_top
  simpa using this

/-- The Dirichlet energy is finite exactly on `H¹`. -/
theorem dirichlet_lt_top_iff {f : Pos d → F} : dirichlet f < ⊤ ↔ MemH1 f := by
  constructor
  · intro h
    by_contra hn
    have : dirichlet f = ⊤ := by
      simp only [dirichlet, iInf_eq_top]
      exact fun G hG => absurd ⟨G, hG⟩ hn
    exact h.ne this
  · rintro ⟨G, hG⟩
    exact (iInf₂_le G hG).trans_lt (ENNReal.sum_lt_top.2 fun j _ => lintegral_sq_lt_top
        (hG.memLp_grad j))

theorem dirichlet_eq_top {f : Pos d → F} (h : ¬ MemH1 f) : dirichlet f = ⊤ := by
  simpa [← dirichlet_lt_top_iff] using h

/-- The limit of the definition: if `F` is not complete, Lean's integral with values in `F` is `0`,
and every `G` in `L²` is a weak gradient of every `f` in `L²`.  `Kinetic/Statement.lean` uses only
the complete spaces `ℝ` and `ℂ^q`. -/
theorem isWeakGradient_of_not_completeSpace (hF : ¬ CompleteSpace F) {f : Pos d → F}
    {G : Fin d → Pos d → F} (hf : MemLp f 2 volume) (hG : ∀ j, MemLp (G j) 2 volume) :
    IsWeakGradient f G :=
  ⟨hf, hG, fun j φ _ _ => by
    rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF, neg_zero]⟩

/-- For a test function the weak gradient is the classical one (sign and direction conventions). -/
theorem isWeakGradient_of_contDiff [CompleteSpace F] {f : Pos d → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    IsWeakGradient f fun j x => fderiv ℝ f x (EuclideanSpace.single j 1) where
  memLp := hf.continuous.memLp_of_hasCompactSupport hc
  memLp_grad j := ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)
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

theorem IsWeakGradient.congr {f f' : Pos d → F} {G : Fin d → Pos d → F} (h : IsWeakGradient f G)
    (hf : f =ᵐ[volume] f') : IsWeakGradient f' G where
  memLp := h.memLp.ae_eq hf
  memLp_grad := h.memLp_grad
  integral_eq j φ hφ hc := by
    rw [← h.integral_eq j φ hφ hc]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]

theorem dirichlet_congr {f f' : Pos d → F} (hf : f =ᵐ[volume] f') : dirichlet f = dirichlet f' := by
  unfold dirichlet
  refine iInf_congr fun G => iInf_congr_Prop ⟨fun h => h.congr hf, fun h => h.congr hf.symm⟩ fun _
      => rfl

theorem IsWeakGradient.const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {f : Pos d → F} {G : Fin d → Pos d → F} (h : IsWeakGradient f G)
    (c : 𝕜) : IsWeakGradient (fun x => c • f x) fun j x => c • G j x where
  memLp := h.memLp.const_smul c
  memLp_grad j := (h.memLp_grad j).const_smul c
  integral_eq j φ hφ hc := by
    simp_rw [smul_comm _ c]
    rw [integral_smul, integral_smul, h.integral_eq j φ hφ hc, smul_neg]

theorem isWeakGradient_zero : IsWeakGradient (fun _ : Pos d => (0 : F)) fun _ _ => 0 where
  memLp := MemLp.zero'
  memLp_grad _ := MemLp.zero'
  integral_eq _ _ _ _ := by simp

@[simp] theorem dirichlet_zero : dirichlet (fun _ : Pos d => (0 : F)) = 0 :=
  le_antisymm ((iInf₂_le _ isWeakGradient_zero).trans (by simp)) bot_le

/-- `∫ |∇(c f)|² = |c|² ∫ |∇f|²`, also when the right side is infinite. -/
theorem dirichlet_const_smul [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F]
    (f : Pos d → F) (c : 𝕜) : dirichlet (fun x => c • f x) = ‖c‖ₑ ^ 2 * dirichlet f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : MemH1 f
  · obtain ⟨G, hG⟩ := hf
    rw [dirichlet_eq hG, dirichlet_eq (hG.const_smul c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [eNorm_smul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
  · have : ¬ MemH1 fun x => c • f x := by
      rintro ⟨G, hG⟩
      refine hf ⟨_, (hG.const_smul c⁻¹).congr (.of_forall fun x => ?_)⟩
      simp [smul_smul, hc]
    rw [dirichlet_eq_top hf, dirichlet_eq_top this, ENNReal.mul_top (by simpa using hc)]

end DirichletFacts

/-! ## Isometries and dilations -/

section Dilation

variable {d : ℕ}

/-- A linear isometry does not change the Dirichlet energy. -/
theorem IsWeakGradient.comp_isometry {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (L : F →ₗᵢ[ℝ] F') {f : Pos d → F}
    {G : Fin d → Pos d → F} (h : IsWeakGradient f G) : IsWeakGradient (fun x => L (f x)) fun j x =>
        L (G j x) where
  memLp := L.toContinuousLinearMap.comp_memLp' h.memLp
  memLp_grad j := L.toContinuousLinearMap.comp_memLp' (h.memLp_grad j)
  integral_eq j φ hφ hc := by
    have e := congrArg L.toContinuousLinearMap (h.integral_eq j φ hφ hc)
    have i {ψ : Pos d → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {g : Pos d → F} (hg :
        MemLp g 2 volume) :
        Integrable fun x => ψ x • g x := by
      have h2 : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hs
      have h1 : MemLp (ψ • g) 1 volume := MemLp.smul h2 hg
      exact memLp_one_iff_integrable.1 h1
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ (i ((hφ.continuous_fderiv (by
        simp)).clm_apply
      continuous_const) (hc.fderiv_apply ℝ _) h.memLp),
      ← ContinuousLinearMap.integral_comp_comm _ (i hφ.continuous hc (h.memLp_grad j))] at e
    simpa using e

theorem lintegral_comp_dilation (g : Pos d → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, g (s • x) = ENNReal.ofReal (s ^ d)⁻¹ * ∫⁻ x, g x := by
  have hmap : Measure.map (fun x : Pos d => s • x) volume = ENNReal.ofReal |(s ^ d)⁻¹| • volume :=
      by
    simpa using Measure.map_addHaar_smul (volume : Measure (Pos d)) hs.ne'
  rw [abs_of_pos (by positivity)] at hmap
  rw [← (measurableEmbedding_const_smul₀ hs.ne').lintegral_map g, hmap, lintegral_smul_measure,
      smul_eq_mul]

theorem IsWeakGradient.comp_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Pos
    d → F}
    {G : Fin d → Pos d → F} (h : IsWeakGradient f G) {s : ℝ} (hs : 0 < s) :
    IsWeakGradient (fun x => f (s • x)) fun j x => s • G j (s • x) := by
  have hm {g : Pos d → F} (hg : MemLp g 2 volume) : MemLp (fun x => g (s • x)) 2 volume := by
    have hmap : Measure.map (fun x : Pos d => s • x) volume = ENNReal.ofReal |(s ^ d)⁻¹| • volume
        := by
      simpa using Measure.map_addHaar_smul (volume : Measure (Pos d)) hs.ne'
    refine MemLp.comp_of_map (g := g) ?_ (measurable_const_smul s).aemeasurable
    rw [hmap]
    exact hg.smul_measure (by finiteness)
  refine ⟨hm h.memLp, fun j => (hm (h.memLp_grad j)).const_smul s, fun j φ hφ hc => ?_⟩
  -- test with `φ (s⁻¹ x)`
  have hφ' : ContDiff ℝ ∞ fun x : Pos d => φ (s⁻¹ • x) := hφ.comp (contDiff_const_smul _)
  have hc' : HasCompactSupport fun x : Pos d => φ (s⁻¹ • x) := hc.comp_smul (inv_ne_zero hs.ne')
  have key := h.integral_eq j _ hφ' hc'
  have hD (x : Pos d) : fderiv ℝ (fun x : Pos d => φ (s⁻¹ • x)) x (EuclideanSpace.single j 1) =
      s⁻¹ * fderiv ℝ φ (s⁻¹ • x) (EuclideanSpace.single j 1) := by
    rw [fderiv_comp_smul]; simp
  simp_rw [hD] at key
  have a1 := Measure.integral_comp_smul (volume : Measure (Pos d))
    (fun x => (s⁻¹ * fderiv ℝ φ (s⁻¹ • x) (EuclideanSpace.single j 1)) • f x) s
  have a2 := Measure.integral_comp_smul (volume : Measure (Pos d)) (fun x => φ (s⁻¹ • x) • G j x) s
  simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at a1 a2
  rw [key, smul_neg, ← a2] at a1
  have a3 := congrArg (s • ·) a1
  simp only [smul_neg, ← integral_smul, smul_smul] at a3
  simpa [mul_comm, mul_assoc, mul_left_comm, hs.ne', smul_smul] using a3

/-- `∫ |∇ f(s·)|² = s^{2-d} ∫ |∇f|²`, written without negative powers. -/
theorem dirichlet_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Pos d → F)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ d) * dirichlet (fun x => f (s • x)) = ENNReal.ofReal (s ^ 2) * dirichlet f
        := by
  have hsd : 0 < s ^ d := by positivity
  by_cases hf : MemH1 f
  · obtain ⟨G, hG⟩ := hf
    rw [dirichlet_eq hG, dirichlet_eq (hG.comp_dilation hs), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [eNorm_smul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_comp_dilation (fun x => ‖G j x‖ₑ ^ 2)
        hs,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      mul_left_comm, ← mul_assoc (ENNReal.ofReal (s ^ d)),
      ← ENNReal.ofReal_mul hsd.le, mul_inv_cancel₀ hsd.ne', ENNReal.ofReal_one, one_mul]
  · have : ¬ MemH1 fun x => f (s • x) := by
      rintro ⟨G, hG⟩
      refine hf ⟨_, (hG.comp_dilation (inv_pos.2 hs)).congr (.of_forall fun x => ?_)⟩
      simp [smul_smul, hs.ne']
    rw [dirichlet_eq_top hf, dirichlet_eq_top this, ENNReal.mul_top (by simpa using hsd),
      ENNReal.mul_top (by simpa using hs.ne')]

end Dilation

/-! ## Infinite energy of a jump -/

section Jump

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The indicator function of the unit ball, with any value `v ≠ 0`, is not in `H¹`. -/
theorem not_memH1_indicator_ball (hd : 1 ≤ d) {v : F} (hv : v ≠ 0) :
    ¬ MemH1 ((Metric.ball (0 : Pos d) 1).indicator fun _ => v) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rintro ⟨g, hg⟩
  let i : Fin d := ⟨0, hd⟩
  have hloc : LocallyIntegrable (g i) volume := (hg.memLp_grad i).locallyIntegrable (by norm_num)
  set A : Set (Pos d) := Metric.ball 0 1
  have hA : MeasurableSet A := measurableSet_ball
  -- the gradient vanishes inside and outside
  have hin : ∀ᵐ x, x ∈ A → g i x = 0 := by
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.locallyIntegrableOn _) fun φ hφ hs hsub => ?_
    have h0 : ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • v = 0 := by
      have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
        (μ := (volume : Measure (Pos d))) (f := φ) (g := fun _ => v)
        (v := EuclideanSpace.single i 1) ?_ ?_ ?_ ?_ ?_
      · simpa using this.symm
      · exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
          continuous_const).integrable_of_hasCompactSupport
            (hs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).smul_right
      · simp
      · exact (hφ.continuous.smul continuous_const).integrable_of_hasCompactSupport hs.smul_right
      · exact fun x _ => hφ.differentiable (by simp) x
      · exact fun x _ => differentiableAt_const _
    have h1 := hg.integral_eq i φ hφ hs
    have h2 : ∀ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • A.indicator (fun _ => v) x =
        fderiv ℝ φ x (EuclideanSpace.single i 1) • v := by
      intro x
      by_cases hx : x ∈ A
      · simp [hx]
      · have : fderiv ℝ φ x = 0 := by
          by_contra hne
          exact hx (hsub (support_fderiv_subset ℝ hne))
        simp [this]
    simp_rw [h2, h0] at h1
    exact neg_eq_zero.1 h1.symm
  have hout : ∀ᵐ x, x ∈ (Metric.closedBall (0 : Pos d) 1)ᶜ → g i x = 0 := by
    refine Metric.isClosed_closedBall.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.locallyIntegrableOn _) fun φ hφ hs hsub => ?_
    have h1 := hg.integral_eq i φ hφ hs
    have h2 : ∀ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • A.indicator (fun _ => v) x = 0 := by
      intro x
      by_cases hx : x ∈ A
      · have : fderiv ℝ φ x = 0 := by
          by_contra hne
          exact hsub (support_fderiv_subset ℝ hne) (Metric.ball_subset_closedBall hx)
        simp [this]
      · simp [hx]
    simp_rw [h2, integral_zero] at h1
    exact neg_eq_zero.1 h1.symm
  have hsph : ∀ᵐ x : Pos d, x ∉ Metric.sphere (0 : Pos d) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere _ _ _)
  have hzero : ∀ᵐ x, g i x = 0 := by
    filter_upwards [hin, hout, hsph] with x h1 h2 h3
    by_cases hx : x ∈ A
    · exact h1 hx
    · refine h2 ?_
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
      simp only [A, Metric.mem_ball, not_lt] at hx
      exact lt_of_le_of_ne hx fun h => h3 h.symm
  -- test with a coordinate function cut off outside the ball of radius 2
  let b : ContDiffBump (0 : Pos d) := ⟨2, 3, by norm_num, by norm_num⟩
  let φ : Pos d → ℝ := fun x => EuclideanSpace.proj (𝕜 := ℝ) i x * b x
  have hφ : ContDiff ℝ ∞ φ := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul b.contDiff
  have hφs : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have h1 := hg.integral_eq i φ hφ hφs
  have h2 : ∫ x, φ x • g i x = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hzero] with x hx
    simp [hx]
  have h3 : ∀ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • A.indicator (fun _ => v) x =
      A.indicator (fun _ => v) x := by
    intro x
    by_cases hx : x ∈ A
    · have : φ =ᶠ[nhds x] fun y => EuclideanSpace.proj (𝕜 := ℝ) i y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        have : b y = 1 := b.one_of_mem_closedBall
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hy))
        simp [φ, this]
      rw [this.fderiv_eq, (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
      simp
    · simp [hx]
  simp_rw [h3, h2, integral_indicator hA] at h1
  have hvol : volume.real A ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨(Metric.measure_ball_pos _ _ one_pos).ne', measure_ball_lt_top.ne⟩
  simp [hvol, hv] at h1

/-- **A jump costs infinite energy.** It is not dropped, as it would be if `∇f` were the classical
derivative, which vanishes almost everywhere. -/
theorem dirichlet_indicator_ball (hd : 1 ≤ d) {v : F} (hv : v ≠ 0) :
    dirichlet ((Metric.ball (0 : Pos d) 1).indicator fun _ => v) = ⊤ :=
  dirichlet_eq_top (not_memH1_indicator_ball hd hv)

/-- The indicator function of a ball is not an admissible density, and its gradient term is `∞`. -/
theorem gradCost_indicator_ball (hd : 1 ≤ d) :
    gradCost ((Metric.ball (0 : Pos d) 1).indicator fun _ => (1 : ℝ)) = ⊤ ∧
      ¬ IsH1Density ((Metric.ball (0 : Pos d) 1).indicator fun _ => (1 : ℝ)) := by
  have h : (fun x => √((Metric.ball (0 : Pos d) 1).indicator (fun _ => (1 : ℝ)) x)) =
      (Metric.ball (0 : Pos d) 1).indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Pos d) 1
    · simp only [Set.indicator_of_mem hx, Real.sqrt_one]
    · simp only [Set.indicator_of_notMem hx, Real.sqrt_zero]
  refine ⟨by rw [gradCost, h, dirichlet_indicator_ball hd one_ne_zero], fun H => ?_⟩
  exact not_memH1_indicator_ball hd one_ne_zero (h ▸ H.sqrt_memH1)

end Jump

/-! ## Sums and products -/

section Products

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- Products of a continuous function of compact support with an `L²` function are integrable. -/
theorem integrable_smul_of_memLp {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] {ψ : Pos d → 𝕜}
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {g : Pos d → F} (hg : MemLp g 2 volume) :
    Integrable fun x => ψ x • g x := by
  have h2 : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hs
  have h1 : MemLp (ψ • g) 1 volume := MemLp.smul h2 hg
  exact memLp_one_iff_integrable.1 h1

theorem IsWeakGradient.add [NormedSpace ℝ F] {f f' : Pos d → F} {G G' : Fin d → Pos d → F}
    (h : IsWeakGradient f G) (h' : IsWeakGradient f' G') :
    IsWeakGradient (fun x => f x + f' x) fun j x => G j x + G' j x where
  memLp := h.memLp.add h'.memLp
  memLp_grad j := (h.memLp_grad j).add (h'.memLp_grad j)
  integral_eq j φ hφ hc := by
    have h1 : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      hc.fderiv_apply ℝ _
    simp_rw [smul_add]
    rw [integral_add (integrable_smul_of_memLp h1 h2 h.memLp)
        (integrable_smul_of_memLp h1 h2 h'.memLp),
      integral_add (integrable_smul_of_memLp hφ.continuous hc (h.memLp_grad j))
        (integrable_smul_of_memLp hφ.continuous hc (h'.memLp_grad j)),
      h.integral_eq j φ hφ hc, h'.integral_eq j φ hφ hc, neg_add]

/-- The weak gradient is linear: finite linear combinations. -/
theorem IsWeakGradient.sum_smul [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) {f : ι → Pos d → F} {G : ι → Fin d → Pos d → F}
    (h : ∀ i ∈ s, IsWeakGradient (f i) (G i)) :
    IsWeakGradient (fun x => ∑ i ∈ s, c i • f i x) fun j x => ∑ i ∈ s, c i • G i j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeakGradient_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).const_smul (c a)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [NormedSpace ℂ F]

/-- The weak gradient can be tested with complex test functions. -/
theorem IsWeakGradient.integral_eq_complex {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsWeakGradient f G) (j : Fin d) {ψ : Pos d → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) • f x = - ∫ x, ψ x • G j x := by
  have key (L : ℂ →L[ℝ] ℝ) : ∫ x, L (fderiv ℝ ψ x (EuclideanSpace.single j 1)) • f x =
      - ∫ x, L (ψ x) • G j x := by
    have h1 := h.integral_eq j (fun x => L (ψ x)) (L.contDiff.comp hψ)
      (hc.comp_left (map_zero L))
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : fderiv ℝ (fun x => L (ψ x)) x = L.comp (fderiv ℝ ψ x) :=
      (L.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    simp only [this, ContinuousLinearMap.comp_apply]
  have split (z : ℂ) (v : F) : z • v = z.re • v + Complex.I • (z.im • v) := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_comm, mul_smul]
    simp only [Complex.coe_smul]
  have int (L : ℂ →L[ℝ] ℝ) {η : Pos d → ℂ} (hη : Continuous η) (hs : HasCompactSupport η)
      {g : Pos d → F} (hg : MemLp g 2 volume) : Integrable fun x => L (η x) • g x :=
    integrable_smul_of_memLp (L.continuous.comp hη) (hs.comp_left (map_zero L)) hg
  have hd1 : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd2 : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    hc.fderiv_apply ℝ _
  have hre := key Complex.reCLM
  have him := key Complex.imCLM
  have i1 := int Complex.reCLM hd1 hd2 h.memLp
  have i2 := int Complex.imCLM hd1 hd2 h.memLp
  have i3 := int Complex.reCLM hψ.continuous hc (h.memLp_grad j)
  have i4 := int Complex.imCLM hψ.continuous hc (h.memLp_grad j)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him i1 i2 i3 i4
  have i2' : Integrable fun x =>
      Complex.I • ((fderiv ℝ ψ x (EuclideanSpace.single j 1)).im • f x) := i2.smul Complex.I
  have i4' : Integrable fun x => Complex.I • ((ψ x).im • G j x) := i4.smul Complex.I
  rw [integral_congr_ae (.of_forall fun x => split _ (f x)),
    integral_congr_ae (.of_forall fun x => split _ (G j x)), integral_add i1 i2',
    integral_add i3 i4', integral_smul, integral_smul, hre, him, smul_neg, neg_add]

/-- **Product rule** `∂_j (w f) = w ∂_j f + (∂_j w) f` for a smooth complex function `w` that is
bounded together with its first derivatives. -/
theorem IsWeakGradient.smooth_smul {f : Pos d → F} {G : Fin d → Pos d → F}
    (h : IsWeakGradient f G) {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) {c c' : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ c)
    (hb' : ∀ j x, ‖fderiv ℝ w x (EuclideanSpace.single j 1)‖ ≤ c') :
    IsWeakGradient (fun x => w x • f x)
      fun j x => w x • G j x + fderiv ℝ w x (EuclideanSpace.single j 1) • f x := by
  have hwd (j : Fin d) : Continuous fun x => fderiv ℝ w x (EuclideanSpace.single j 1) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have mul {η : Pos d → ℂ} (hη : Continuous η) {C : ℝ} (hC : ∀ x, ‖η x‖ ≤ C) {g : Pos d → F}
      (hg : MemLp g 2 volume) : MemLp (fun x => η x • g x) 2 volume := by
    refine hg.of_le_mul (c := C) (hη.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul]
    gcongr
    exact hC x
  refine ⟨mul hw.continuous hb h.memLp, fun j => (mul hw.continuous hb (h.memLp_grad j)).add
    (mul (hwd j) (hb' j) h.memLp), fun j φ hφ hc => ?_⟩
  have hφ' : ContDiff ℝ ∞ fun x => ((φ x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  have hc' : HasCompactSupport fun x => ((φ x : ℝ) : ℂ) := hc.comp_left Complex.ofReal_zero
  have key := h.integral_eq_complex j (hφ'.mul hw) hc'.mul_right
  have hD (x : Pos d) : fderiv ℝ (fun x => ((φ x : ℝ) : ℂ) * w x) x (EuclideanSpace.single j 1) =
      (fderiv ℝ φ x (EuclideanSpace.single j 1) : ℂ) * w x +
        (φ x : ℂ) * fderiv ℝ w x (EuclideanSpace.single j 1) := by
    have h1 : HasFDerivAt (fun x => ((φ x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => ((φ x : ℝ) : ℂ) * w x) _ x :=
      h1.mul (hw.differentiable (by simp) x).hasFDerivAt
    rw [h2.fderiv]
    simp [add_comm, mul_comm]
  have hφd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • w x • f x :=
    integrable_smul_of_memLp hφd (hc.fderiv_apply ℝ _) (mul hw.continuous hb h.memLp)
  have i2 : Integrable fun x => φ x • fderiv ℝ w x (EuclideanSpace.single j 1) • f x :=
    integrable_smul_of_memLp hφ.continuous hc (mul (hwd j) (hb' j) h.memLp)
  have i3 : Integrable fun x => φ x • w x • G j x :=
    integrable_smul_of_memLp hφ.continuous hc (mul hw.continuous hb (h.memLp_grad j))
  simp_rw [hD, add_smul, mul_smul, Complex.coe_smul] at key
  rw [integral_add i1 i2] at key
  simp_rw [smul_add]
  rw [integral_add i3 i2, neg_add, ← key]
  abel

end Products

end Kinetic

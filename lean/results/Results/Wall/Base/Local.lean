import Results.Wall.Base.State

/-! Package A47: the slab estimate for `H¹` states, localised by a fixed cut-off. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin Wavefn H1State IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.BaseAux

/-- A bounded measurable nonnegative weight times `|u|²` is integrable. -/
theorem integrable_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X} (w : X → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {B : ℝ} (hwB : ∀ x, w x ≤ B) {u : X → ℂ}
    (hu : MemLp u 2 μ) : Integrable (fun x => w x * ‖u x‖ ^ 2) μ := by
  refine (hu.integrable_norm_pow two_ne_zero).bdd_mul (c := B) hw.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
  exact hwB x

/-- Indicators with value one lie between `0` and `1`. -/
theorem ind_mem {X : Type*} (s : Set X) (x : X) :
    0 ≤ s.indicator (fun _ => (1 : ℝ)) x ∧ s.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

/-- There is a smooth cut-off equal to `1` on `K`, supported in the ball of radius `R`. -/
theorem exists_cutoff (K : Set E3) {r R : ℝ} (hr : 0 < r) (hrR : r + 1 < R)
    (hK : K ⊆ Metric.closedBall 0 r) :
    ∃ χ : E3 → ℝ, ∃ M : ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ K, χ y = 1) ∧
      (∀ y ∉ Metric.ball (0 : E3) R, χ y = 0 ∧ fderiv ℝ χ y = 0) ∧ 0 ≤ M ∧
      ∀ y, ‖fderiv ℝ χ y‖ ≤ M := by
  let b : ContDiffBump (0 : E3) := ⟨r, r + 1, hr, by linarith⟩
  have hsm : ContDiff ℝ ∞ (b : E3 → ℝ) := b.contDiff
  obtain ⟨M, hM⟩ := (hsm.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨b, M, hsm, fun y => ⟨b.nonneg, b.le_one⟩,
    fun y hy => b.one_of_mem_closedBall (hK hy), fun y hy => ?_,
    (norm_nonneg _).trans (hM 0), hM⟩
  have hy' : y ∉ tsupport (b : E3 → ℝ) := by
    rw [b.tsupport_eq]
    intro h
    exact hy (Metric.closedBall_subset_ball hrR h)
  exact ⟨image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy'⟩

/-- The slab estimate for an `H¹` state. -/
theorem slab_state {N : ℕ} (Φ : H1State N) (s : Spin N) (i : Fin N) (a : Fin 3)
    (K D : Set E3) (hKm : MeasurableSet K) (hDm : MeasurableSet D)
    (χ : E3 → ℝ) (M : ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχK : ∀ y ∈ K, χ y = 1) (hχD : ∀ y ∉ D, χ y = 0 ∧ fderiv ℝ χ y = 0)
    (hM : ∀ y, ‖fderiv ℝ χ y‖ ≤ M)
    (c G : Pos N → ℝ) (hc : Measurable c) (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hG1 : ∀ x, G x ≤ 1) (hcv : ∀ x (t : ℝ), c (x + t • dirv i a) = c x)
    (hGv : ∀ x (t : ℝ), G (x + t • dirv i a) = G x) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, G x * {x | |x i a - c x| < η}.indicator (fun _ => (1 : ℝ)) x
        * K.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.ψ s x‖ ^ 2
      ≤ 2 * η * ((1 + 2 * M ^ 2)
            * (∫ x, G x * D.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.ψ s x‖ ^ 2)
          + 2 * ∫ x, G x * D.indicator (fun _ => (1 : ℝ)) (x i) * ‖Φ.grad i a s x‖ ^ 2) := by
  obtain ⟨ψ, hψ, _, h0, h1⟩ := D69N.exists_core_approx_eLpNorm Φ
  set S : Set (Pos N) := {x | |x i a - c x| < η} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (((measurable_coord i a).sub hc).norm) measurable_const
  have hxi : Measurable fun x : Pos N => x i := measurable_pi_apply i
  set w1 : Pos N → ℝ := fun x => G x * S.indicator (fun _ => (1 : ℝ)) x
    * K.indicator (fun _ => (1 : ℝ)) (x i) with hw1
  set w2 : Pos N → ℝ := fun x => G x * D.indicator (fun _ => (1 : ℝ)) (x i) with hw2
  have w1m : Measurable w1 :=
    (hG.mul (measurable_const.indicator hSm)).mul ((measurable_const.indicator hKm).comp hxi)
  have w2m : Measurable w2 := hG.mul ((measurable_const.indicator hDm).comp hxi)
  have w10 : ∀ x, 0 ≤ w1 x := fun x =>
    mul_nonneg (mul_nonneg (hG0 x) (ind_mem _ _).1) (ind_mem _ _).1
  have w20 : ∀ x, 0 ≤ w2 x := fun x => mul_nonneg (hG0 x) (ind_mem _ _).1
  have one : ∀ u v : ℝ, u ≤ 1 → 0 ≤ v → v ≤ 1 → u * v ≤ 1 := fun u v hu v0 v1 =>
    (mul_le_mul_of_nonneg_right hu v0).trans (by rwa [one_mul])
  have w11 : ∀ x, w1 x ≤ 1 := fun x =>
    one _ _ (one _ _ (hG1 x) (ind_mem _ _).1 (ind_mem _ _).2) (ind_mem _ _).1 (ind_mem _ _).2
  have w21 : ∀ x, w2 x ≤ 1 := fun x => one _ _ (hG1 x) (ind_mem _ _).1 (ind_mem _ _).2
  have memψ : ∀ n, MemLp (ψ n s) 2 volume := fun n => D69N.IsTestFunction.memLp_two (hψ n s)
  have memd : ∀ n, MemLp (partialDeriv (ψ n s) i a) 2 volume := fun n =>
    Continuous.memLp_of_hasCompactSupport
      (((hψ n s).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψ n s).2.fderiv_apply ℝ _)
  have step : ∀ n, ∫ x, w1 x * ‖ψ n s x‖ ^ 2
      ≤ 2 * η * ((1 + 2 * M ^ 2) * (∫ x, w2 x * ‖ψ n s x‖ ^ 2)
          + 2 * ∫ x, w2 x * ‖partialDeriv (ψ n s) i a x‖ ^ 2) := by
    intro n
    set f : Pos N → ℂ := fun x => (χ (x i) : ℂ) * ψ n s x with hf
    have hχi : ContDiff ℝ ∞ fun x : Pos N => (χ (x i) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_pi.1 contDiff_id i))
    have hft : IsTestFunction f := ⟨hχi.mul (hψ n s).1, (hψ n s).2.mul_left⟩
    have hder : ∀ x, partialDeriv f i a x = (χ (x i) : ℂ) * partialDeriv (ψ n s) i a x
        + ((fderiv ℝ χ (x i) (EuclideanSpace.single a 1) : ℝ) : ℂ) * ψ n s x := by
      intro x
      have d1 : HasFDerivAt (fun x : Pos N => (χ (x i) : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ χ (x i)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i))) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x
          (((hχ.differentiable (by simp)) (x i)).hasFDerivAt.comp x (hasFDerivAt_apply i x))
      rw [hf, D69N.partialDeriv_mul d1.differentiableAt
        (((hψ n s).1.differentiable (by simp)) x)]
      congr 2
      simp only [partialDeriv, d1.fderiv]
      simp
    have hb : ∀ x, G x * (‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2)
        ≤ (1 + 2 * M ^ 2) * (w2 x * ‖ψ n s x‖ ^ 2)
          + 2 * (w2 x * ‖partialDeriv (ψ n s) i a x‖ ^ 2) := by
      intro x
      have key : ‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2
          ≤ D.indicator (fun _ => (1 : ℝ)) (x i)
            * ((1 + 2 * M ^ 2) * ‖ψ n s x‖ ^ 2 + 2 * ‖partialDeriv (ψ n s) i a x‖ ^ 2) := by
        rw [hder x]
        by_cases hx : x i ∈ D
        · rw [Set.indicator_of_mem hx, one_mul]
          have a1 : ‖(χ (x i) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
            exact (hχ01 _).2
          have a2 : ‖((fderiv ℝ χ (x i) (EuclideanSpace.single a 1) : ℝ) : ℂ)‖ ≤ M := by
            rw [Complex.norm_real]
            refine ((fderiv ℝ χ (x i)).le_opNorm _).trans ?_
            rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
            exact hM _
          have e1 : ‖f x‖ ≤ ‖ψ n s x‖ := by
            simp only [hf, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) a1
          have e2 : ‖(χ (x i) : ℂ) * partialDeriv (ψ n s) i a x
              + ((fderiv ℝ χ (x i) (EuclideanSpace.single a 1) : ℝ) : ℂ) * ψ n s x‖
              ≤ ‖partialDeriv (ψ n s) i a x‖ + M * ‖ψ n s x‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) a1
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right a2 (norm_nonneg _)
          have s1 := pow_le_pow_left₀ (norm_nonneg _) e1 2
          have s2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
          nlinarith [s1, s2, sq_nonneg (‖partialDeriv (ψ n s) i a x‖ - M * ‖ψ n s x‖)]
        · obtain ⟨z1, z2⟩ := hχD _ hx
          simp [hf, z1, z2, hx]
      refine (mul_le_mul_of_nonneg_left key (hG0 x)).trans (le_of_eq ?_)
      simp only [hw2]
      ring
    have t := slab_test i a f hft c G hc hG hG0 hG1 hcv hGv hη
    have i2a := integrable_weighted w2 w2m w20 w21 (memψ n)
    have i2b := integrable_weighted w2 w2m w20 w21 (memd n)
    have m1 : ∫ x, w1 x * ‖ψ n s x‖ ^ 2
        ≤ ∫ x, G x * S.indicator 1 x * ‖f x‖ ^ 2 := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun x => mul_nonneg (w10 x) (sq_nonneg _)) ?_
        (Eventually.of_forall fun x => ?_)
      · have hfm : MemLp f 2 volume := D69N.IsTestFunction.memLp_two hft
        refine integrable_weighted (fun x => G x * S.indicator 1 x)
          (hG.mul (measurable_one.indicator hSm)) (B := 1) (fun x => ?_) (fun x => ?_) hfm
        · exact mul_nonneg (hG0 x) (ind_mem _ _).1
        · exact one _ _ (hG1 x) (ind_mem _ _).1 (ind_mem _ _).2
      · have hK1 : K.indicator (fun _ => (1 : ℝ)) (x i) * ‖ψ n s x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
          by_cases hx : x i ∈ K
          · simp [hf, hx, hχK _ hx]
          · simp [hx]
        calc w1 x * ‖ψ n s x‖ ^ 2
            = (G x * S.indicator (fun _ => (1 : ℝ)) x)
              * (K.indicator (fun _ => (1 : ℝ)) (x i) * ‖ψ n s x‖ ^ 2) := by
              simp only [hw1]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hK1 (mul_nonneg (hG0 x) (ind_mem _ _).1)
    refine m1.trans (t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2a.const_mul _) (i2b.const_mul _)]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun x => mul_nonneg (hG0 x) (by positivity))
      ((i2a.const_mul _).add (i2b.const_mul _)) (Eventually.of_forall hb)
  have l1 := tendsto_weighted w1 w1m w10 w11 (fun n => ψ n s) (Φ.ψ s) memψ (Φ.ψ_memLp s) (h0 s)
  have l2 := tendsto_weighted w2 w2m w20 w21 (fun n => ψ n s) (Φ.ψ s) memψ (Φ.ψ_memLp s) (h0 s)
  have l3 := tendsto_weighted w2 w2m w20 w21 (fun n => partialDeriv (ψ n s) i a) (Φ.grad i a s)
    memd (Φ.grad_memLp i a s) (h1 i a s)
  exact le_of_tendsto_of_tendsto' l1
    (((l2.const_mul (1 + 2 * M ^ 2)).add (l3.const_mul 2)).const_mul (2 * η)) step

end Results.Wall.BaseAux

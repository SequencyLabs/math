import D69N.Route.OperatorCoreAuxHardy
import Results.Wall.Smear
import Results.Wall.LocalBounds.Weight
import Results.Wall.LocalBounds.Slice

/-! The short part `G°` of the attraction is small relative to the kinetic energy. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin HasWeakPartial partialDeriv)

noncomputable section

namespace Results.Wall.LocalBounds

/-- The short kernel vanishes outside the smearing radius. -/
theorem g0_eq_zero (σ : Smear) {x : E3} (hx : σ.η ≤ ‖x‖) : σ.g0 x = 0 := by
  rw [Smear.g0, σ.g_eq hx, cou, sub_self]

/-- The short kernel is at most the Coulomb kernel. -/
theorem g0_le (σ : Smear) (x : E3) : σ.g0 x ≤ 1 / ‖x‖ := by
  have := (σ.g_bounds x).1
  unfold Smear.g0
  linarith

/-- A bound for the absolute value of the short kernel. -/
theorem abs_g0_le (σ : Smear) (x : E3) : |σ.g0 x| ≤ 1 / ‖x‖ + σ.g 0 := by
  have h := σ.g_bounds x
  have h1 : (0 : ℝ) ≤ 1 / ‖x‖ := by positivity
  unfold Smear.g0
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The short kernel is measurable. -/
theorem measurable_g0 (σ : Smear) : Measurable σ.g0 :=
  (measurable_const.div measurable_norm).sub σ.g_smooth.continuous.measurable

/-- The attraction of the nuclei by `G°` is measurable. -/
theorem measurable_npot_g0 (σ : Smear) (mol : Molecule) : Measurable (npot σ.g0 mol) :=
  Finset.measurable_sum _ fun _ _ =>
    ((measurable_g0 σ).comp (measurable_id.sub_const _)).const_mul _

/-- **One nucleus.**  Hardy's inequality with a cut-off. -/
theorem hardy_one (σ : Smear) (z : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Φ : H1State (n + 1))
    (s : Spin (n + 1)) (R c : E3) (Z : ℕ), Z ≤ z →
      Integrable (fun x : Pos (n + 1) =>
        wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) * ‖Φ.ψ s x‖ ^ 2) ∧
      ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) * ‖Φ.ψ s x‖ ^ 2
        ≤ ∫ x : Pos (n + 1), (Metric.closedBall R (2 * σ.η)).indicator (fun _ => (1 : ℝ)) (x 0)
            * wgt c (x 0) ^ 2 * ((1 / 16) * (∑ a, ‖Φ.grad 0 a s x‖ ^ 2) + C * ‖Φ.ψ s x‖ ^ 2) := by
  have hη := σ.η0
  let θ : ContDiffBump (0 : E3) := ⟨σ.η, 2 * σ.η, hη, by linarith⟩
  have hθs : ContDiff ℝ ∞ θ := θ.contDiff
  have hθd : Continuous (fderiv ℝ θ) := hθs.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (θ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hθd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set ε : ℝ := 1 / (128 * ((z : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hzε : (z : ℝ) * ε ≤ 1 / 128 := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set C : ℝ := 24 * (z : ℝ) * ε * (1 + B) ^ 2 + (z : ℝ) / (4 * ε) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun n Φ s R c Z hZ => ?_⟩
  -- the cut-off times the weight
  set h : E3 → ℝ := fun y => θ (y - R) * wgt c y with hh
  have hhs : ContDiff ℝ ∞ h :=
    (hθs.comp (contDiff_id.sub contDiff_const)).mul (wgt_contDiff c)
  have hhd : ∀ y, HasFDerivAt h
      (θ (y - R) • fderiv ℝ (wgt c) y + wgt c y • fderiv ℝ θ (y - R)) y := by
    intro y
    have h1 : HasFDerivAt (fun y => θ (y - R)) (fderiv ℝ θ (y - R)) y := by
      have h0 := ((hθs.differentiable (by simp)) (y - R)).hasFDerivAt
      have h2 := HasFDerivAt.comp y h0 ((hasFDerivAt_id y).sub_const R)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.mul (((wgt_contDiff c).differentiable (by simp)) y).hasFDerivAt
  set I : E3 → ℝ := (Metric.closedBall R (2 * σ.η)).indicator (fun _ => (1 : ℝ)) with hI
  have hI0 : ∀ y, 0 ≤ I y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hI1 : ∀ y, I y ≤ 1 := fun y => Set.indicator_le_self' (fun _ _ => zero_le_one) y
  have hIm : Measurable I := measurable_const.indicator measurableSet_closedBall
  have hfar : ∀ y, y ∉ Metric.closedBall R (2 * σ.η) → h y = 0 ∧ fderiv ℝ h y = 0 := by
    intro y hy
    have hy' : y - R ∉ tsupport θ := by
      rw [θ.tsupport_eq]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have h0 : θ (y - R) = 0 := image_eq_zero_of_notMem_tsupport hy'
    have h1 : fderiv ℝ θ (y - R) = 0 := fderiv_of_notMem_tsupport ℝ hy'
    refine ⟨by simp [hh, h0], ?_⟩
    rw [(hhd y).fderiv, h0, h1]
    simp
  have hθ1 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => ⟨θ.nonneg, θ.le_one⟩
  have hhle : ∀ y, |h y| ≤ I y * wgt c y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall R (2 * σ.η)
    · rw [hI, Set.indicator_of_mem hy, one_mul, hh]
      simp only
      rw [abs_mul, abs_of_nonneg (hθ1 _).1, abs_of_pos (wgt_pos c y)]
      exact mul_le_of_le_one_left (wgt_pos c y).le (hθ1 _).2
    · rw [(hfar y hy).1, hI, Set.indicator_of_notMem hy]
      simp
  have hdle : ∀ y, ‖fderiv ℝ h y‖ ≤ I y * ((1 + B) * wgt c y) := by
    intro y
    by_cases hy : y ∈ Metric.closedBall R (2 * σ.η)
    · rw [hI, Set.indicator_of_mem hy, one_mul, (hhd y).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθ1 _).1,
        Real.norm_of_nonneg (wgt_pos c y).le, add_mul, one_mul, mul_comm B]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hB _) (wgt_pos c y).le)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 _).2).trans (norm_fderiv_wgt_le c y)
    · rw [(hfar y hy).2, hI, Set.indicator_of_notMem hy]
      simp
  -- the function to which Hardy's inequality is applied
  set X : Pos (n + 1) → ℂ := fun x => (h (x 0) : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X := by
    have h0 : ContDiff ℝ ∞ fun x : Pos (n + 1) => x 0 := (contDiff_pi.1 contDiff_id) 0
    have h1 : ContDiff ℝ ∞ fun x : Pos (n + 1) => h (x 0) := hhs.comp h0
    exact Complex.ofRealCLM.contDiff.comp h1
  have hXd : ∀ (x : Pos (n + 1)) (a : Fin 3), partialDeriv X 0 a x
      = ((fderiv ℝ h (x 0) (EuclideanSpace.single a 1) : ℝ) : ℂ) := by
    intro x a
    have h1 : HasFDerivAt (fun x : Pos (n + 1) => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0) x :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 x
    have h2 := ((hhs.differentiable (by simp)) (x 0)).hasFDerivAt.comp x h1
    have h3 : HasFDerivAt X (Complex.ofRealCLM.comp
        ((fderiv ℝ h (x 0)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) => E3) 0))) x :=
      (Complex.ofRealCLM.hasFDerivAt).comp x h2
    unfold partialDeriv
    rw [h3.fderiv]
    simp
  set f : Pos (n + 1) → ℂ := fun x => X x * Φ.ψ s x with hf
  set G : Fin 3 → Pos (n + 1) → ℂ := fun a x =>
    X x * Φ.grad 0 a s x + partialDeriv X 0 a x * Φ.ψ s x with hG
  have hnX : ∀ x, ‖X x‖ ≤ I (x 0) * wgt c (x 0) := by
    intro x
    rw [hX]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hhle (x 0)
  have hndX : ∀ x a, ‖partialDeriv X 0 a x‖ ≤ I (x 0) * ((1 + B) * wgt c (x 0)) := by
    intro x a
    rw [hXd, Complex.norm_real]
    refine ((fderiv ℝ h (x 0)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hdle _
  have hXle : ∀ x, ‖X x‖ ≤ 1 := fun x =>
    (hnX x).trans <|
      (mul_le_mul (hI1 _) (wgt_le_one c _) (wgt_pos c _).le zero_le_one).trans_eq (one_mul 1)
  have hdXle : ∀ x a, ‖partialDeriv X 0 a x‖ ≤ 1 + B := by
    intro x a
    refine (hndX x a).trans ((mul_le_of_le_one_left ?_ (hI1 _)).trans ?_)
    · exact mul_nonneg (by linarith) (wgt_pos c _).le
    · exact mul_le_of_le_one_right (by linarith) (wgt_le_one c _)
  have hXc : Continuous X := hXs.continuous
  have hdXc : ∀ a, Continuous (partialDeriv X 0 a) := fun a =>
    (hXs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfm : MemLp f 2 volume := by
    refine (Φ.ψ_memLp s).of_le (hXc.aestronglyMeasurable.mul
      (Φ.ψ_memLp s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [hf]
    simp only
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hXle x)
  have hGm : ∀ a, MemLp (G a) 2 volume := by
    intro a
    have h1 : MemLp (fun x => X x * Φ.grad 0 a s x) 2 volume := by
      refine (Φ.grad_memLp 0 a s).of_le (hXc.aestronglyMeasurable.mul
        (Φ.grad_memLp 0 a s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hXle x)
    have h2 : MemLp (fun x => partialDeriv X 0 a x * Φ.ψ s x) 2 volume := by
      refine (Φ.ψ_memLp s).of_le_mul (c := 1 + B) ((hdXc a).aestronglyMeasurable.mul
        (Φ.ψ_memLp s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hdXle x a) (norm_nonneg _)
    exact h1.add h2
  have hweak : ∀ a, HasWeakPartial f (G a) 0 a := fun a =>
    D69N.HasWeakPartial.smooth_mul X hXs ((Φ.ψ_memLp s).locallyIntegrable one_le_two)
      ((Φ.grad_memLp 0 a s).locallyIntegrable one_le_two) (Φ.weak 0 a s)
  set r : Pos (n + 1) → E3 := fun x => x 0 - R with hr
  have hrd : Differentiable ℝ r := by
    have h : Differentiable ℝ fun x : Pos (n + 1) => x 0 := differentiable_apply 0
    exact h.sub_const R
  have hrv : ∀ (x : Pos (n + 1)) (a : Fin 3),
      fderiv ℝ r x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))
        = EuclideanSpace.single a 1 := by
    intro x a
    have h1 : HasFDerivAt r
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 x).sub_const R
    rw [h1.fderiv]
    simp
  obtain ⟨hHi, hH⟩ := D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial f G 0 hfm hGm hweak
    hrd hrv
  -- integrability of the potential term
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hZz : (Z : ℝ) ≤ z := by exact_mod_cast hZ
  have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
  have hVm : Measurable fun x : Pos (n + 1) => wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) :=
    (((wgt_contDiff c).continuous.measurable.comp h0m).pow_const 2).mul
      (((measurable_g0 σ).comp (h0m.sub_const R)).const_mul _)
  have hw2 : ∀ x : Pos (n + 1), 0 ≤ wgt c (x 0) ^ 2 ∧ wgt c (x 0) ^ 2 ≤ 1 := fun x =>
    ⟨sq_nonneg _, pow_le_one₀ (wgt_pos c _).le (wgt_le_one c _)⟩
  have hsq : Integrable fun x => ‖Φ.ψ s x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Φ.ψ_memLp s).aestronglyMeasurable).1 (Φ.ψ_memLp s)
  have hVi : Integrable (fun x : Pos (n + 1) =>
      wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) * ‖Φ.ψ s x‖ ^ 2) := by
    have hdom : Integrable fun x : Pos (n + 1) =>
        (Z : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x 0 - R‖ + σ.g 0 * ‖Φ.ψ s x‖ ^ 2) :=
      ((((Φ.coulomb_integrable s).1 0 R).add (hsq.const_mul _))).const_mul _
    refine hdom.mono' (hVm.aestronglyMeasurable.mul
      ((Φ.ψ_memLp s).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun x => ?_)
    have e : (Z : ℝ) * (‖Φ.ψ s x‖ ^ 2 / ‖x 0 - R‖ + σ.g 0 * ‖Φ.ψ s x‖ ^ 2)
        = 1 * ((Z : ℝ) * (1 / ‖x 0 - R‖ + σ.g 0)) * ‖Φ.ψ s x‖ ^ 2 := by ring
    rw [e, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖Φ.ψ s x‖), norm_mul,
      Real.norm_of_nonneg (hw2 x).1, norm_mul, Real.norm_of_nonneg hZ0, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul (hw2 x).2 (mul_le_mul_of_nonneg_left (abs_g0_le σ _) hZ0)
      (mul_nonneg hZ0 (abs_nonneg _)) zero_le_one
  refine ⟨hVi, ?_⟩
  -- the two integrable pieces on the right
  set J : Pos (n + 1) → ℝ := fun x => I (x 0) * wgt c (x 0) ^ 2 with hJ
  have hJm : Measurable J := (hIm.comp h0m).mul
    (((wgt_contDiff c).continuous.measurable.comp h0m).pow_const 2)
  have hJb : ∀ x, |J x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (mul_nonneg (hI0 _) (hw2 x).1)]
    exact (mul_le_mul (hI1 _) (hw2 x).2 (hw2 x).1 zero_le_one).trans_eq (one_mul 1)
  have hJψ : Integrable fun x => J x * ‖Φ.ψ s x‖ ^ 2 := integrable_weight (Φ.ψ_memLp s) hJm hJb
  have hJg : Integrable fun x => J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2 := by
    have h1 : Integrable fun x => ∑ a, J x * ‖Φ.grad 0 a s x‖ ^ 2 :=
      integrable_finsetSum _ fun a _ => integrable_weight (Φ.grad_memLp 0 a s) hJm hJb
    exact h1.congr (Eventually.of_forall fun x => (Finset.mul_sum _ _ _).symm)
  have hGsum : ∑ a, ∫ x, ‖G a x‖ ^ 2
      ≤ 2 * (∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2)
        + 6 * (1 + B) ^ 2 * ∫ x, J x * ‖Φ.ψ s x‖ ^ 2 := by
    have hGi : ∀ a, Integrable fun x => ‖G a x‖ ^ 2 := fun a =>
      (memLp_two_iff_integrable_sq_norm (hGm a).aestronglyMeasurable).1 (hGm a)
    rw [← integral_finsetSum _ fun a _ => hGi a, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hJg.const_mul _) (hJψ.const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => hGi a)
      ((hJg.const_mul _).add (hJψ.const_mul _)) fun x => ?_
    have hIsq : I (x 0) ^ 2 = I (x 0) := by
      by_cases hy : x 0 ∈ Metric.closedBall R (2 * σ.η)
      · rw [hI, Set.indicator_of_mem hy, one_pow]
      · rw [hI, Set.indicator_of_notMem hy]
        ring
    have hpt : ∀ a, ‖G a x‖ ^ 2 ≤ 2 * (J x * ‖Φ.grad 0 a s x‖ ^ 2)
        + 2 * (1 + B) ^ 2 * (J x * ‖Φ.ψ s x‖ ^ 2) := by
      intro a
      have h1 : ‖G a x‖ ≤ I (x 0) * wgt c (x 0) * ‖Φ.grad 0 a s x‖
          + I (x 0) * ((1 + B) * wgt c (x 0)) * ‖Φ.ψ s x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hnX x) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hndX x a) (norm_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (add_sq_le.trans (le_of_eq ?_))
      simp only [hJ, mul_pow, hIsq]
      ring
    refine (Finset.sum_le_sum fun a _ => hpt a).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_three]
    ring
  -- pointwise bound of the potential term
  have hpt : ∀ x : Pos (n + 1),
      wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) * ‖Φ.ψ s x‖ ^ 2
        ≤ (z : ℝ) * ε * (‖f x‖ ^ 2 / ‖r x‖ ^ 2)
          + (z : ℝ) / (4 * ε) * (J x * ‖Φ.ψ s x‖ ^ 2) := by
    intro x
    have hrhs : 0 ≤ (z : ℝ) * ε * (‖f x‖ ^ 2 / ‖r x‖ ^ 2)
        + (z : ℝ) / (4 * ε) * (J x * ‖Φ.ψ s x‖ ^ 2) := by
      have h1 : 0 ≤ J x := mul_nonneg (hI0 _) (hw2 x).1
      exact add_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg h1 (sq_nonneg _)))
    by_cases hnear : ‖x 0 - R‖ < σ.η
    swap
    · rw [g0_eq_zero σ (not_lt.1 hnear)]
      simpa using hrhs
    have hmem : x 0 ∈ Metric.closedBall R (2 * σ.η) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hIx : I (x 0) = 1 := by rw [hI, Set.indicator_of_mem hmem]
    have hθx : θ (x 0 - R) = 1 := by
      refine θ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnear.le
    have hfx : ‖f x‖ = wgt c (x 0) * ‖Φ.ψ s x‖ := by
      rw [hf]
      simp only
      rw [norm_mul, hX]
      simp only
      rw [hh]
      simp only
      rw [hθx, one_mul, Complex.norm_real, Real.norm_of_nonneg (wgt_pos c _).le]
    have hJx : J x = wgt c (x 0) ^ 2 := by rw [hJ]; simp only; rw [hIx, one_mul]
    have hrx : r x = x 0 - R := rfl
    rw [hfx, hJx, hrx]
    set t := ‖x 0 - R‖ with ht
    have h1 : σ.g0 (x 0 - R) ≤ ε / t ^ 2 + 1 / (4 * ε) := by
      refine (g0_le σ _).trans ?_
      rw [← ht]
      have key : 0 ≤ ε * (1 / t - 1 / (2 * ε)) ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
      have e : ε * (1 / t - 1 / (2 * ε)) ^ 2 = ε / t ^ 2 + 1 / (4 * ε) - 1 / t := by
        rcases eq_or_ne t 0 with h0 | h0
        · rw [h0]
          simp
          field_simp
          ring
        · field_simp
          ring
      linarith
    set W := wgt c (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2 with hW
    have hW0 : 0 ≤ W := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : (Z : ℝ) * σ.g0 (x 0 - R) ≤ (z : ℝ) * (ε / t ^ 2 + 1 / (4 * ε)) :=
      (mul_le_mul_of_nonneg_left h1 hZ0).trans
        (mul_le_mul_of_nonneg_right hZz (by positivity))
    have h3 := mul_le_mul_of_nonneg_right h2 hW0
    have e1 : wgt c (x 0) ^ 2 * ((Z : ℝ) * σ.g0 (x 0 - R)) * ‖Φ.ψ s x‖ ^ 2
        = (Z : ℝ) * σ.g0 (x 0 - R) * W := by rw [hW]; ring
    have e2 : (z : ℝ) * ε * ((wgt c (x 0) * ‖Φ.ψ s x‖) ^ 2 / t ^ 2)
          + (z : ℝ) / (4 * ε) * W
        = (z : ℝ) * (ε / t ^ 2 + 1 / (4 * ε)) * W := by rw [hW, mul_pow]; ring
    rw [e1, e2]
    exact h3
  have h1 := integral_mono hVi ((hHi.const_mul ((z : ℝ) * ε)).add
    (hJψ.const_mul ((z : ℝ) / (4 * ε)))) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add (hHi.const_mul _) (hJψ.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have h2 : (z : ℝ) * ε * ∫ x, ‖f x‖ ^ 2 / ‖r x‖ ^ 2
      ≤ (z : ℝ) * ε * (4 * (2 * (∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2)
          + 6 * (1 + B) ^ 2 * ∫ x, J x * ‖Φ.ψ s x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left hGsum (by norm_num)))
      (by positivity)
  have h3 : (z : ℝ) * ε * (8 * ∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2)
      ≤ (1 / 16) * ∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2 := by
    have h0 : 0 ≤ ∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (mul_nonneg (hI0 _) (hw2 x).1)
        (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have := mul_le_mul_of_nonneg_right hzε (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h0)
    linarith
  have e : ∫ x : Pos (n + 1), I (x 0) * wgt c (x 0) ^ 2
        * ((1 / 16) * (∑ a, ‖Φ.grad 0 a s x‖ ^ 2) + C * ‖Φ.ψ s x‖ ^ 2)
      = (1 / 16) * (∫ x, J x * ∑ a, ‖Φ.grad 0 a s x‖ ^ 2)
        + C * ∫ x, J x * ‖Φ.ψ s x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hJg.const_mul _) (hJψ.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hJ]
    ring
  rw [e, hC]
  linarith

/-- **All nuclei.**  The short attraction is at most a sixteenth of the gradient plus a constant. -/
theorem hardy_bound (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Adm P) (n : ℕ) (Φ : H1State (n + 1))
    (s : Spin (n + 1)) (c : E3),
      Integrable (fun x : Pos (n + 1) =>
        wgt c (x 0) ^ 2 * npot P.σ.g0 A.mol (x 0) * ‖Φ.ψ s x‖ ^ 2) ∧
      ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * npot P.σ.g0 A.mol (x 0) * ‖Φ.ψ s x‖ ^ 2
        ≤ (1 / 16) * (∑ a, ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2)
          + C * ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
  obtain ⟨C, hC0, H⟩ := hardy_one P.σ P.c.z
  refine ⟨C, hC0, fun A n Φ s c => ?_⟩
  have e : (fun x : Pos (n + 1) => wgt c (x 0) ^ 2 * npot P.σ.g0 A.mol (x 0) * ‖Φ.ψ s x‖ ^ 2)
      = fun x => ∑ m, wgt c (x 0) ^ 2
          * ((A.mol.charge m : ℝ) * P.σ.g0 (x 0 - A.mol.pos m)) * ‖Φ.ψ s x‖ ^ 2 := by
    funext x
    simp only [npot, Finset.mul_sum, Finset.sum_mul]
  have h1 := fun m => H n Φ s (A.mol.pos m) c (A.mol.charge m) (A.charge m)
  rw [e]
  refine ⟨integrable_finsetSum _ fun m _ => (h1 m).1, ?_⟩
  rw [integral_finsetSum _ fun m _ => (h1 m).1]
  refine (Finset.sum_le_sum fun m _ => (h1 m).2).trans ?_
  have hw : Measurable fun x : Pos (n + 1) => wgt c (x 0) ^ 2 :=
    ((wgt_contDiff c).continuous.measurable.comp (measurable_pi_apply 0)).pow_const 2
  have hwb : ∀ x : Pos (n + 1), |wgt c (x 0) ^ 2| ≤ 1 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (wgt_pos c _).le (wgt_le_one c _)
  have hg : ∀ a, Integrable fun x : Pos (n + 1) => wgt c (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2 :=
    fun a => integrable_weight (Φ.grad_memLp 0 a s) hw hwb
  have hψ : Integrable fun x : Pos (n + 1) => wgt c (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2 :=
    integrable_weight (Φ.ψ_memLp s) hw hwb
  set F : Pos (n + 1) → ℝ := fun x =>
    (1 / 16) * (∑ a, wgt c (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2)
      + C * (wgt c (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2) with hF
  have hFi : Integrable F :=
    ((integrable_finsetSum _ fun a _ => hg a).const_mul _).add (hψ.const_mul _)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => ?_))
      (mul_nonneg hC0 ?_) <;> positivity
  have hrhs : (1 / 16) * (∑ a, ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2)
      + C * ∫ x : Pos (n + 1), wgt c (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2 = ∫ x, F x := by
    rw [← integral_finsetSum _ fun a _ => hg a, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun a _ => hg a).const_mul _) (hψ.const_mul _)]
  rw [hrhs]
  set B : Fin A.mol.M → Set E3 := fun m => Metric.closedBall (A.mol.pos m) (2 * P.σ.η) with hB
  have hind : ∀ m, (fun x : Pos (n + 1) => (B m).indicator (fun _ => (1 : ℝ)) (x 0)
        * wgt c (x 0) ^ 2 * ((1 / 16) * (∑ a, ‖Φ.grad 0 a s x‖ ^ 2) + C * ‖Φ.ψ s x‖ ^ 2))
      = fun x => (B m).indicator (fun _ => (1 : ℝ)) (x 0) * F x := by
    intro m
    funext x
    simp only [hF, ← Finset.mul_sum]
    ring
  have hIi : ∀ m, Integrable fun x : Pos (n + 1) =>
      (B m).indicator (fun _ => (1 : ℝ)) (x 0) * F x := by
    intro m
    refine hFi.bdd_mul (c := 1) ((measurable_const.indicator
      measurableSet_closedBall).comp (measurable_pi_apply 0)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  rw [Finset.sum_congr rfl fun m _ =>
      integral_congr_ae (Eventually.of_forall fun x => congrFun (hind m) x),
    ← integral_finsetSum _ fun m _ => hIi m]
  refine integral_mono (integrable_finsetSum _ fun m _ => hIi m) hFi fun x => ?_
  have hsum : ∑ m, (B m).indicator (fun _ => (1 : ℝ)) (x 0) ≤ 1 := by
    by_cases h : ∃ m, x 0 ∈ B m
    · obtain ⟨m, hm⟩ := h
      rw [Finset.sum_eq_single m, Set.indicator_of_mem hm]
      · intro l _ hl
        refine Set.indicator_of_notMem (fun hl' => ?_) _
        have h1 := P.ηδ
        have h2 := P.c.δ0
        have h3 := A.sepa l m hl
        rw [hB] at hm hl'
        rw [Metric.mem_closedBall, dist_eq_norm] at hm hl'
        have h4 := norm_sub_le_norm_sub_add_norm_sub (A.mol.pos l) (x 0) (A.mol.pos m)
        rw [norm_sub_rev (A.mol.pos l) (x 0)] at h4
        linarith
      · simp
    · rw [Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (fun hm => h ⟨m, hm⟩) _]
      exact zero_le_one
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hF0 x) hsum

end Results.Wall.LocalBounds

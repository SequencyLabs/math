import Results.Wall.Hole

/-! Package A26, part 6: a bound for the integral over a ball of a function whose Laplacian is
bounded above, and the fixed function of the inserted electron. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.Insertion

/-- The Laplacian of `‖z - z₀‖²` is `6`. -/
theorem hasLap_normSq (z₀ : E3) : Hole.HasLap (fun z => ‖z - z₀‖ ^ 2) (fun _ => 6) := by
  have h : ContDiff ℝ 2 (fun z : E3 => ‖z - z₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  refine ⟨h, fun z => ?_⟩
  have e : ∀ a, Hole.pdv a (fun z : E3 => ‖z - z₀‖ ^ 2) = fun x => 2 * (x a - z₀ a) := by
    intro a
    funext x
    have hd : HasFDerivAt (fun z : E3 => ‖z - z₀‖ ^ 2)
        (2 • (innerSL ℝ (x - z₀)).comp (ContinuousLinearMap.id ℝ E3)) x :=
      ((hasFDerivAt_id x).sub_const z₀).norm_sq
    unfold Hole.pdv
    rw [hd.fderiv]
    simp [Hole.bv, EuclideanSpace.inner_single_right]
  have e2 : ∀ a, Hole.pdv a (fun x : E3 => 2 * (x a - z₀ a)) z = 2 := by
    intro a
    have hd : HasFDerivAt (fun x : E3 => 2 * (x a - z₀ a))
        ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) a)) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := z)).sub_const (z₀ a)).const_mul 2
    unfold Hole.pdv
    rw [hd.fderiv]
    simp [Hole.bv]
  rw [Hole.laplacian_eq_sum h]
  simp only [e, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The kernel of the mean value formula is nonnegative. -/
theorem kernel_nonneg {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (_hrR : r ≤ R) :
    0 ≤ 1 / (4 * Real.pi * r) - (3 * R ^ 2 - r ^ 2) / (8 * Real.pi * R ^ 3) := by
  have hπ := Real.pi_pos
  have e : 1 / (4 * Real.pi * r) - (3 * R ^ 2 - r ^ 2) / (8 * Real.pi * R ^ 3)
      = (R - r) ^ 2 * (2 * R + r) / (8 * Real.pi * R ^ 3 * r) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ 2 * R + r := by linarith
  positivity

/-- A nonnegative `C²` function with `ΔQ ≤ C` has a bounded integral over the ball of radius `2`,
in terms of its value at the centre. -/
theorem integral_ball_le {Q : E3 → ℝ} (hQ : ContDiff ℝ 2 Q) (z₀ : E3) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ z, Laplacian.laplacian Q z ≤ C) :
    ∫ z in ball z₀ 2, Q z ≤ 4 / 3 * Real.pi * 2 ^ 3 * (Q z₀ + C) := by
  set V : ℝ := 4 / 3 * Real.pi * 2 ^ 3 with hV
  have hV0 : 0 ≤ V := by
    have := Real.pi_pos
    positivity
  have hS := hasLap_normSq z₀
  set f : E3 → ℝ := fun z => Q z + (-(C / 6)) * ‖z - z₀‖ ^ 2 with hf
  have hfL : Hole.HasLap f (fun z => Laplacian.laplacian Q z + (-(C / 6)) * 6) :=
    Hole.HasLap.add (F := Q) (L := Laplacian.laplacian Q) ⟨hQ, fun _ => rfl⟩
      (hS.const_mul (-(C / 6)))
  have hmean := ball_mean hfL.1 z₀ (R := 2) two_pos
  have hneg : (∫ z in ball z₀ 2,
      (1 / (4 * Real.pi * ‖z - z₀‖) - (3 * 2 ^ 2 - ‖z - z₀‖ ^ 2) / (8 * Real.pi * 2 ^ 3))
        * Laplacian.laplacian f z) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (Measure.ae_ne volume z₀)] with z hz hne
    have hr : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hr2 : ‖z - z₀‖ ≤ 2 := by
      rw [← dist_eq_norm]
      exact (mem_ball.1 hz).le
    refine mul_nonpos_of_nonneg_of_nonpos (kernel_nonneg two_pos hr hr2) ?_
    rw [hfL.2]
    have := hL z
    linarith
  have hfz : f z₀ = Q z₀ := by simp [hf]
  rw [hfz, ← hV] at hmean
  have hf1 : ∫ z in ball z₀ 2, f z ≤ V * Q z₀ := by
    rw [hmean]
    exact mul_le_mul_of_nonneg_left (by linarith) hV0
  have hvol : ∫ _z in ball z₀ 2, (1 : ℝ) = V := by
    have h := ball_mean (f := fun _ => (1 : ℝ)) contDiff_const z₀ (R := 2) two_pos
    have h0 : ∀ z, Laplacian.laplacian (fun _ : E3 => (1 : ℝ)) z = 0 :=
      (Hole.HasLap.const 1).2
    simp only [h0, mul_zero, integral_zero, add_zero, mul_one] at h
    rw [h, hV]
  have hint : ∀ g : E3 → ℝ, Continuous g → IntegrableOn g (ball z₀ 2) := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall z₀ 2)).mono_set
      ball_subset_closedBall
  have hle : ∫ z in ball z₀ 2, Q z ≤ ∫ z in ball z₀ 2, (f z + (C / 6) * 4) := by
    refine setIntegral_mono_on (hint Q hQ.continuous)
      (hint _ (hfL.1.continuous.add continuous_const)) measurableSet_ball fun z hz => ?_
    have hr2 : ‖z - z₀‖ ≤ 2 := by
      rw [← dist_eq_norm]
      exact (mem_ball.1 hz).le
    have h4 : ‖z - z₀‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - z₀)]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C / 6 by positivity)
    simp only [hf]
    linarith
  have hsum : ∫ z in ball z₀ 2, (f z + (C / 6) * 4)
      = (∫ z in ball z₀ 2, f z) + (C / 6) * 4 * V := by
    rw [integral_add (hint f hfL.1.continuous) (hint _ continuous_const), ← hvol,
      ← integral_const_mul]
    simp only [mul_one]
  have h2 : (C / 6) * 4 * V ≤ V * C := by
    have := mul_nonneg hV0 hC
    nlinarith
  rw [mul_add]
  linarith

/-- A smooth function of norm one in `L²`, supported in a small ball, with a bound. -/
theorem exists_bump {r : ℝ} (hr : 0 < r) : ∃ b : E3 → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    tsupport b ⊆ ball 0 r ∧ ∫ y, ‖b y‖ ^ 2 = 1 ∧ ∃ M : ℝ, ∀ y, ‖b y‖ ^ 2 ≤ M := by
  let f : ContDiffBump (0 : E3) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hfc : Continuous fun y => f y ^ 2 := f.continuous.pow 2
  have hfs : HasCompactSupport fun y => f y ^ 2 :=
    f.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  set I := ∫ y, f y ^ 2 with hI
  have h0 : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hIpos : 0 < I :=
    hfc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfs (fun y => sq_nonneg _)
      (x := 0) (by rw [h0]; norm_num)
  set c := (Real.sqrt I)⁻¹ with hc
  have hc2 : c ^ 2 = I⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hIpos.le]
  set b : E3 → ℂ := fun y => ((c * f y : ℝ) : ℂ) with hb
  have hn : ∀ y, ‖b y‖ ^ 2 = c ^ 2 * f y ^ 2 := fun y => by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hbs : HasCompactSupport b :=
    f.hasCompactSupport.comp_left (g := fun t : ℝ => ((c * t : ℝ) : ℂ)) (by simp)
  have hsub : tsupport b ⊆ tsupport f :=
    closure_mono fun y hy => by
      intro h
      apply hy
      simp [hb, h]
  refine ⟨b, Complex.ofRealCLM.contDiff.comp (contDiff_const.mul f.contDiff), hbs, ?_, ?_,
    c ^ 2, fun y => ?_⟩
  · refine hsub.trans ?_
    rw [f.tsupport_eq]
    exact closedBall_subset_ball (show r / 2 < r by linarith)
  · simp only [hn]
    rw [integral_const_mul, ← hI, hc2, inv_mul_cancel₀ hIpos.ne']
  · rw [hn]
    have h1 : f y ^ 2 ≤ 1 := pow_le_one₀ f.nonneg f.le_one
    exact mul_le_of_le_one_right (sq_nonneg _) h1

end Results.Wall.Insertion

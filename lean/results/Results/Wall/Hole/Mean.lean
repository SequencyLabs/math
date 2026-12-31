import Results.Wall.Smear

/-! Package A25, part 2: Green's identity for `C²` functions and the mean over a ball. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.Hole

/-- The `a`-th basis vector of `ℝ³`. -/
def bv (a : Fin 3) : E3 := EuclideanSpace.single a 1

/-- The partial derivative in direction `a`. -/
def pdv (a : Fin 3) (f : E3 → ℝ) : E3 → ℝ := fun x => fderiv ℝ f x (bv a)

/-- Partial derivatives keep smoothness, one order lower. -/
theorem contDiff_pdv {m n : WithTop ℕ∞} {f : E3 → ℝ} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n)
    (a : Fin 3) : ContDiff ℝ m (pdv a f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

/-- Partial derivatives keep compact support. -/
theorem compact_pdv {f : E3 → ℝ} (hf : HasCompactSupport f) (a : Fin 3) :
    HasCompactSupport (pdv a f) :=
  hf.fderiv_apply ℝ _

/-- The Laplacian of a `C²` function is the sum of the second partial derivatives. -/
theorem laplacian_eq_sum {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    Laplacian.laplacian f x = ∑ a, pdv a (pdv a f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (bv a)) x (bv a)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [bv]

/-- The Laplacian of a `C²` function is continuous. -/
theorem continuous_laplacian {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  rw [funext (laplacian_eq_sum hf)]
  exact continuous_finsetSum _ fun a _ => (contDiff_pdv (m := 0)
    (contDiff_pdv (m := 1) hf (by norm_num) a) (by norm_num) a).continuous

/-- The Laplacian of a function with compact support has compact support. -/
theorem compact_laplacian {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HasCompactSupport (Laplacian.laplacian f) := by
  rw [funext (laplacian_eq_sum hf)]
  have h : ∀ a, HasCompactSupport (pdv a (pdv a f)) := fun a => compact_pdv (compact_pdv hc a) a
  have e : (fun x => ∑ a, pdv a (pdv a f) x)
      = pdv 0 (pdv 0 f) + pdv 1 (pdv 1 f) + pdv 2 (pdv 2 f) := by
    funext x
    rw [Fin.sum_univ_three]
    rfl
  rw [e]
  exact ((h 0).add (h 1)).add (h 2)

/-- Integration by parts in one direction, for `C¹` functions. -/
theorem integral_mul_pdv {f g : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (a : Fin 3) :
    ∫ x, f x * pdv a g x = -∫ x, pdv a f x * g x := by
  have i1 : Integrable (fun x => pdv a f x * g x) :=
    ((contDiff_pdv (m := 0) hf (by norm_num) a).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable (fun x => f x * pdv a g x) :=
    (hf.continuous.mul (contDiff_pdv (m := 0) hg (by norm_num) a).continuous
      ).integrable_of_hasCompactSupport (compact_pdv hc a).mul_left
  have i3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := bv a) i1 i2 i3
    (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hg.differentiable (by norm_num) x)

/-- The Laplacian can be moved to the other factor. -/
theorem integral_mul_laplacian {f g : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    ∫ x, f x * Laplacian.laplacian g x = ∫ x, Laplacian.laplacian f x * g x := by
  have d1 : ∀ {u : E3 → ℝ}, ContDiff ℝ 2 u → ∀ a, ContDiff ℝ 1 (pdv a u) := fun hu a =>
    contDiff_pdv (m := 1) hu (by norm_num) a
  have d2 : ∀ {u : E3 → ℝ}, ContDiff ℝ 2 u → ∀ a, Continuous (pdv a (pdv a u)) := fun hu a =>
    (contDiff_pdv (m := 0) (d1 hu a) (by norm_num) a).continuous
  have i1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => f x * pdv a (pdv a g) x) := fun a _ =>
    (hf.continuous.mul (d2 hg a)).integrable_of_hasCompactSupport
      (compact_pdv (compact_pdv hc a) a).mul_left
  have i2 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => pdv a (pdv a f) x * g x) := fun a _ =>
    ((d2 hf a).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [laplacian_eq_sum hf, laplacian_eq_sum hg, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_pdv (hf.of_le (by norm_num)) (d1 hg a) (compact_pdv hc a),
    integral_mul_pdv (d1 hf a) (hg.of_le (by norm_num)) hc, neg_neg]

/-- The smearing density has compact support. -/
theorem compact_s (σ : Smear) : HasCompactSupport σ.s :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) σ.η) fun x hx =>
    σ.s_props.2.2.2.1 x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

/-- **Green's identity** for the Coulomb kernel: `∫ |u|⁻¹ Δg(u) du = -4π g(0)`. -/
theorem green_zero {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∫ u, cou u * Laplacian.laplacian g u = -(4 * Real.pi) * g 0 := by
  have hη : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hex : ∀ k : ℕ, ∃ σ : Smear, σ.η = 1 / ((k : ℝ) + 1) := fun k =>
    exists_smear (hη k).1 (hη k).2
  choose σ hσ using hex
  have hη0 : Tendsto (fun k => (σ k).η) atTop (𝓝 0) := by
    simp only [hσ]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlc := continuous_laplacian hg
  have hlcomp := compact_laplacian hg hc
  have hcou : LocallyIntegrable cou (volume : Measure E3) := Sm.locInt_inv
  have hcou0 : ∀ x : E3, 0 ≤ cou x := fun x => by unfold cou; positivity
  have hstep : ∀ k, ∫ u, (σ k).g u * Laplacian.laplacian g u
      = -(4 * Real.pi) * ∫ u, (σ k).s u * g u := by
    intro k
    rw [integral_mul_laplacian
        (contDiff_infty.1 (σ k).g_smooth 2) hg hc,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [(σ k).laplacian_g]
    ring
  have hl : Tendsto (fun k => ∫ u, (σ k).g u * Laplacian.laplacian g u) atTop
      (𝓝 (∫ u, cou u * Laplacian.laplacian g u)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u => cou u * ‖Laplacian.laplacian g u‖) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact ((σ k).g_smooth.continuous.mul hlc).aestronglyMeasurable
    · have := hcou.integrable_smul_right_of_hasCompactSupport hlc.norm hlcomp.norm
      simpa only [smul_eq_mul] using this
    · have h0 : ∀ᵐ u : E3, u ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [h0] with u hu
      rw [norm_mul, Real.norm_of_nonneg ((σ k).g_bounds u).1]
      exact mul_le_mul_of_nonneg_right ((σ k).g_le hu) (norm_nonneg _)
    · have h0 : ∀ᵐ u : E3, u ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [h0] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hη0.eventually_le_const (norm_pos_iff.2 hu)] with k hk
      rw [(σ k).g_eq hk]
  have hr : Tendsto (fun k => ∫ u, (σ k).s u * g u) atTop (𝓝 (g 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 (hg.continuous.continuousAt (x := 0)) _
      (half_pos hε)
    filter_upwards [hη0.eventually_lt_const hd] with k hk
    obtain ⟨hs, hs0, hs1, hsz, -, -⟩ := (σ k).s_props
    have hsint : Integrable (σ k).s :=
      hs.continuous.integrable_of_hasCompactSupport (compact_s _)
    have i1 : Integrable (fun x => (σ k).s x * g x) :=
      (hs.continuous.mul hg.continuous).integrable_of_hasCompactSupport (compact_s _).mul_right
    have e : (∫ u, (σ k).s u * g u) - g 0 = ∫ u, (σ k).s u * (g u - g 0) := by
      have e1 : ∫ u, (σ k).s u * g 0 = g 0 := by rw [integral_mul_const, hs1, one_mul]
      simp only [mul_sub]
      rw [integral_sub i1 (hsint.mul_const _), e1]
    have hb : ‖∫ u, (σ k).s u * (g u - g 0)‖ ≤ ε / 2 := by
      have e2 : ∫ u, (σ k).s u * (ε / 2) = ε / 2 := by rw [integral_mul_const, hs1, one_mul]
      rw [← e2]
      refine norm_integral_le_of_norm_le (hsint.mul_const _) (.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hs0 x)]
      rcases lt_or_ge ‖x‖ (σ k).η with hx | hx
      · refine mul_le_mul_of_nonneg_left ?_ (hs0 x)
        have := h (x := x) (by rw [dist_zero_right]; exact hx.trans hk)
        rw [dist_eq_norm] at this
        exact this.le
      · rw [hsz x hx, zero_mul, zero_mul]
    rw [dist_eq_norm, e]
    exact hb.trans_lt (half_lt_self hε)
  exact tendsto_nhds_unique hl (by
    simp only [hstep]
    exact hr.const_mul _)

/-- The Laplacian of a translate. -/
theorem laplacian_shift {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (y x : E3) :
    Laplacian.laplacian (fun u => f (y + u)) x = Laplacian.laplacian f (y + x) := by
  have hf' : ContDiff ℝ 2 (fun u => f (y + u)) := hf.comp (contDiff_const.add contDiff_id)
  have h1 : ∀ (h : E3 → ℝ) (a : Fin 3), pdv a (fun u => h (y + u)) = fun u => pdv a h (y + u) := by
    intro h a
    funext u
    unfold pdv
    rw [fderiv_comp_add_left]
  rw [laplacian_eq_sum hf', laplacian_eq_sum hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1 f a, h1 (pdv a f) a]

/-- **Green's identity** at an arbitrary point. -/
theorem green_at {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (y : E3) :
    ∫ z, cou (z - y) * Laplacian.laplacian g z = -(4 * Real.pi) * g y := by
  have hg' : ContDiff ℝ 2 (fun u => g (y + u)) := hg.comp (contDiff_const.add contDiff_id)
  have hc' : HasCompactSupport (fun u => g (y + u)) :=
    hc.comp_homeomorph (Homeomorph.addLeft y)
  have h := green_zero hg' hc'
  simp only [laplacian_shift hg, add_zero] at h
  rw [← h, ← integral_add_left_eq_self (fun z => cou (z - y) * Laplacian.laplacian g z) y]
  simp only [add_sub_cancel_left]

/-- The potential of the unit ball of radius `R`. -/
def ballPot (R : ℝ) (z : E3) : ℝ := ∫ y in ball (0 : E3) R, cou (z - y)

/-- The potential of a ball through `D69N.K8.ballFun`. -/
theorem ballPot_eq (R : ℝ) (z : E3) : ballPot R z = ∫ y, D69N.K8.ballFun R z y := by
  unfold ballPot
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [D69N.K8.ballFun, indicator, mem_ball_zero_iff, cou]

/-- The kernel of the mean value formula is the Coulomb kernel minus the potential of the ball. -/
theorem kernel_eq {R : ℝ} (hR : 0 < R) {z : E3} (hz : z ≠ 0) :
    cou z / (4 * Real.pi) - ballPot R z / (4 * Real.pi * (4 / 3 * Real.pi * R ^ 3))
      = (ball (0 : E3) R).indicator (fun z => 1 / (4 * Real.pi * ‖z‖)
          - (3 * R ^ 2 - ‖z‖ ^ 2) / (8 * Real.pi * R ^ 3)) z := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [ballPot_eq]
  by_cases h : ‖z‖ < R
  · rw [indicator_of_mem (mem_ball_zero_iff.2 h), D69N.K8.integral_ballFun_of_ge hz h.le]
    unfold cou
    field_simp
    ring
  · rw [indicator_of_notMem (by rwa [mem_ball_zero_iff]),
      D69N.K8.integral_ballFun_of_le hz hR (not_lt.1 h)]
    unfold cou
    field_simp
    ring

/-- The mean over a ball at the origin, for a `C²` function with compact support. -/
theorem ball_mean_compact {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    {R : ℝ} (hR : 0 < R) :
    ∫ z in ball (0 : E3) R, g z = 4 / 3 * Real.pi * R ^ 3 * (g 0 + ∫ z in ball (0 : E3) R,
      (1 / (4 * Real.pi * ‖z‖) - (3 * R ^ 2 - ‖z‖ ^ 2) / (8 * Real.pi * R ^ 3))
        * Laplacian.laplacian g z) := by
  have hpi := Real.pi_pos
  set V : ℝ := 4 / 3 * Real.pi * R ^ 3 with hV
  have hV0 : 0 < V := by positivity
  have hlc := continuous_laplacian hg
  have hlcomp := compact_laplacian hg hc
  have hcou : LocallyIntegrable cou (volume : Measure E3) := Sm.locInt_inv
  have hcou0 : ∀ x : E3, 0 ≤ cou x := fun x => by unfold cou; positivity
  -- the double integral
  have hint : Integrable (fun p : E3 × E3 => (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) p.1
      * (cou (p.2 - p.1) * Laplacian.laplacian g p.2)) (volume.prod volume) := by
    obtain ⟨C, hC⟩ := hlc.bounded_above_of_compact_support hlcomp
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨S, hS⟩ := hlcomp.isCompact.isBounded.subset_closedBall (0 : E3)
    have hb : Integrable ((closedBall (0 : E3) (S + R)).indicator cou) :=
      (hcou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have h1 : Integrable ((ball (0 : E3) R).indicator (fun _ => (1 : ℝ))) :=
      (integrableOn_const (measure_ball_lt_top).ne).integrable_indicator measurableSet_ball
    have hdom := h1.mul_prod (hb.const_mul C)
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
        (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) p.1
          * (cou (p.2 - p.1) * Laplacian.laplacian g p.2)) (volume.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      refine ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
        (Measurable.mul ?_ (hlc.measurable.comp measurable_snd))
      exact measurable_const.div (measurable_snd.sub measurable_fst).norm
    have hsh : Integrable (fun p : E3 × E3 => (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) p.1
        * (C * (closedBall (0 : E3) (S + R)).indicator cou (p.2 - p.1))) (volume.prod volume) :=
      (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hdom
    refine hsh.mono' hmeas (.of_forall fun p => ?_)
    have hind : ∀ y : E3, 0 ≤ (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) y := fun y =>
      indicator_nonneg (fun _ _ => zero_le_one) _
    rw [norm_mul, Real.norm_of_nonneg (hind _)]
    by_cases h0 : p.1 ∈ ball (0 : E3) R
    swap
    · rw [indicator_of_notMem h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hind _)
    rcases eq_or_ne (Laplacian.laplacian g p.2) 0 with h2 | h2
    · simp only [h2, mul_zero, norm_zero]
      exact mul_nonneg hC0 (indicator_nonneg (fun x _ => hcou0 x) _)
    have hp2 : ‖p.2‖ ≤ S := by
      have := hS (subset_tsupport _ h2)
      rwa [mem_closedBall_zero_iff] at this
    have hmem : p.2 - p.1 ∈ closedBall (0 : E3) (S + R) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add hp2 (mem_ball_zero_iff.1 h0).le)
    rw [indicator_of_mem hmem, norm_mul, Real.norm_of_nonneg (hcou0 _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (hcou0 _)
  have hsw := integral_integral_swap (f := fun y z =>
    (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) y
      * (cou (z - y) * Laplacian.laplacian g z)) hint
  have h1 : ∫ y, ∫ z, (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) y
      * (cou (z - y) * Laplacian.laplacian g z)
      = -(4 * Real.pi) * ∫ y in ball (0 : E3) R, g y := by
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [integral_const_mul, green_at hg hc]
    by_cases hy : y ∈ ball (0 : E3) R
    · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, mul_zero]
  have h2 : ∫ z, ∫ y, (ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) y
      * (cou (z - y) * Laplacian.laplacian g z)
      = ∫ z, ballPot R z * Laplacian.laplacian g z := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [ballPot, ← integral_mul_const, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : E3) R
    · simp only [indicator_of_mem hy, one_mul]
    · simp only [indicator_of_notMem hy, zero_mul]
  have key : ∫ z, ballPot R z * Laplacian.laplacian g z
      = -(4 * Real.pi) * ∫ y in ball (0 : E3) R, g y := by
    rw [← h2, ← hsw, h1]
  have i1 : Integrable (fun z => cou z * Laplacian.laplacian g z) := by
    have := hcou.integrable_smul_right_of_hasCompactSupport hlc hlcomp
    simpa only [smul_eq_mul] using this
  have i2 : Integrable (fun z => ballPot R z * Laplacian.laplacian g z) := by
    refine hint.integral_prod_right.congr (.of_forall fun z => ?_)
    simp only
    rw [ballPot, ← integral_mul_const, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : E3) R
    · simp only [indicator_of_mem hy, one_mul]
    · simp only [indicator_of_notMem hy, zero_mul]
  have e : ∫ z in ball (0 : E3) R,
      (1 / (4 * Real.pi * ‖z‖) - (3 * R ^ 2 - ‖z‖ ^ 2) / (8 * Real.pi * R ^ 3))
        * Laplacian.laplacian g z
      = (∫ z, cou z * Laplacian.laplacian g z) / (4 * Real.pi)
        - (∫ z, ballPot R z * Laplacian.laplacian g z) / (4 * Real.pi * V) := by
    rw [← integral_div, ← integral_div, ← integral_sub (i1.div_const _) (i2.div_const _),
      ← integral_indicator measurableSet_ball]
    have h0 : ∀ᵐ u : E3, u ≠ 0 := by
      rw [ae_iff]
      simp
    refine integral_congr_ae ?_
    filter_upwards [h0] with z hz
    have hk := kernel_eq hR hz
    rw [← hV] at hk
    have e2 : cou z * Laplacian.laplacian g z / (4 * Real.pi)
        - ballPot R z * Laplacian.laplacian g z / (4 * Real.pi * V)
        = (cou z / (4 * Real.pi) - ballPot R z / (4 * Real.pi * V)) * Laplacian.laplacian g z := by
      ring
    rw [e2, hk]
    by_cases hzb : z ∈ ball (0 : E3) R
    · rw [indicator_of_mem hzb, indicator_of_mem hzb]
    · rw [indicator_of_notMem hzb, indicator_of_notMem hzb, zero_mul]
  rw [e, green_zero hg hc, key]
  field_simp
  ring

/-- The integral over a ball, moved to the origin. -/
theorem setIntegral_shift (h : E3 → ℝ) (z₀ : E3) (R : ℝ) :
    ∫ z in ball z₀ R, h z = ∫ u in ball (0 : E3) R, h (z₀ + u) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball z₀ R).indicator h) z₀]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hm : z₀ + u ∈ ball z₀ R ↔ u ∈ ball (0 : E3) R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff]
  by_cases hu : u ∈ ball (0 : E3) R
  · simp only [indicator_of_mem hu, indicator_of_mem (hm.2 hu)]
  · simp only [indicator_of_notMem hu, indicator_of_notMem (mt hm.1 hu)]

/-- The mean over a ball, for a `C²` function. -/
theorem ball_mean' {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (z₀ : E3) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball z₀ R, f z = 4 / 3 * Real.pi * R ^ 3 * (f z₀ + ∫ z in ball z₀ R,
      (1 / (4 * Real.pi * ‖z - z₀‖) - (3 * R ^ 2 - ‖z - z₀‖ ^ 2) / (8 * Real.pi * R ^ 3))
        * Laplacian.laplacian f z) := by
  let χ : ContDiffBump (0 : E3) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  set g : E3 → ℝ := fun u => χ u * f (z₀ + u) with hg
  have hg2 : ContDiff ℝ 2 g := χ.contDiff.mul (hf.comp (contDiff_const.add contDiff_id))
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have h1 : ∀ u : E3, ‖u‖ < 2 * R → g =ᶠ[𝓝 u] fun u => f (z₀ + u) := by
    intro u hu
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with v hv
    have : χ v = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hv)
    simp only [hg, this, one_mul]
  have hval : ∀ u : E3, ‖u‖ < 2 * R → g u = f (z₀ + u) := fun u hu => (h1 u hu).self_of_nhds
  have hlap : ∀ u : E3, ‖u‖ < 2 * R →
      Laplacian.laplacian g u = Laplacian.laplacian f (z₀ + u) := by
    intro u hu
    rw [← laplacian_shift hf z₀ u]
    exact (InnerProductSpace.laplacian_congr_nhds (h1 u hu)).self_of_nhds
  have h := ball_mean_compact hg2 hgc hR
  have h0 : g 0 = f z₀ := by
    rw [hval 0 (by rw [norm_zero]; positivity), add_zero]
  have hlt : ∀ u ∈ ball (0 : E3) R, ‖u‖ < 2 * R := fun u hu => by
    have := mem_ball_zero_iff.1 hu
    linarith
  have e1 : ∫ z in ball (0 : E3) R, g z = ∫ z in ball (0 : E3) R, f (z₀ + z) :=
    setIntegral_congr_fun measurableSet_ball fun u hu => hval u (hlt u hu)
  have e2 : ∫ z in ball (0 : E3) R,
      (1 / (4 * Real.pi * ‖z‖) - (3 * R ^ 2 - ‖z‖ ^ 2) / (8 * Real.pi * R ^ 3))
        * Laplacian.laplacian g z
      = ∫ z in ball (0 : E3) R,
        (1 / (4 * Real.pi * ‖z‖) - (3 * R ^ 2 - ‖z‖ ^ 2) / (8 * Real.pi * R ^ 3))
          * Laplacian.laplacian f (z₀ + z) :=
    setIntegral_congr_fun measurableSet_ball fun u hu => by
      simp only [hlap u (hlt u hu)]
  rw [e1, e2, h0] at h
  rw [setIntegral_shift f, setIntegral_shift (fun z =>
    (1 / (4 * Real.pi * ‖z - z₀‖) - (3 * R ^ 2 - ‖z - z₀‖ ^ 2) / (8 * Real.pi * R ^ 3))
      * Laplacian.laplacian f z)]
  simp only [add_sub_cancel_left]
  exact h

end Results.Wall.Hole

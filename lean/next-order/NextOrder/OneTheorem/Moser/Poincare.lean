module

public import NextOrder.OneTheorem.Moser.InteriorSup

/-!
# Poincaré's inequality on balls

Package F2.  `∫_B (z-z₀)² ≤ 4·2^d s² ∫_B |∇z|²` for a ball `B` of radius `s`.

Proof.  `|z(x)-z(y)|² ≤ |x-y|² ∫_0^1 |∇z(y+t(x-y))|² dt`.  Integrate over `x, y ∈ B` and exchange
the integrals.  For `t ≤ 1/2` substitute `y ↦ (1-t)y+tx`, for `t ≥ 1/2` substitute `x ↦ tx+(1-t)y`;
both maps take `B` into `B`, and the Jacobian is at least `2^{-d}`.  So

  `∫_B ∫_B |z(x)-z(y)|² dx dy ≤ 4s²·2^d |B| ∫_B |∇z|²`,

and for at least one `y ∈ B` the inner integral is at most the mean value; take `z₀ = z(y)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F2

/-- The fundamental theorem of calculus on a segment, squared. -/
theorem sq_sub_le {z : Pos d → ℝ} (hz : ContDiff ℝ 1 z) (x y : Pos d) :
    ENNReal.ofReal ((z x - z y) ^ 2) ≤ ENNReal.ofReal (‖x - y‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ z (y + t • (x - y))‖ ^ 2) := by
  have hdz : Continuous (fderiv ℝ z) := hz.continuous_fderiv (by simp)
  have hp : Continuous fun t : ℝ => y + t • (x - y) := by fun_prop
  have hg : Continuous fun t : ℝ => fderiv ℝ z (y + t • (x - y)) (x - y) :=
    (hdz.comp hp).clm_apply continuous_const
  have hn : Continuous fun t : ℝ => ‖fderiv ℝ z (y + t • (x - y))‖ ^ 2 := (hdz.comp hp).norm.pow 2
  have hi : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun f hf => (hf.intervalIntegrable 0 1).1
  have h1 : ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ z (y + t • (x - y)) (x - y) = z x - z y := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t => z (y + t • (x - y))) (fun t _ => by
        have h2 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
          simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
        exact ((hz.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h2)
      (hg.intervalIntegrable _ _)
    rw [h]; simp
  have h2 := sq_integral_le (hi _ hg) (hi _ (hg.pow 2))
  rw [h1, show (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 by simp [Measure.real], one_mul]
    at h2
  have h3 : ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ z (y + t • (x - y)) (x - y) ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ z (y + t • (x - y))‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hi _ (hg.pow 2)) ((hi _ hn).const_mul _) fun t => ?_
    simp only
    rw [← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h := (fderiv ℝ z (y + t • (x - y))).le_opNorm (x - y)
    rwa [Real.norm_eq_abs, mul_comm] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hi _ hn) (.of_forall fun t => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h2.trans h3)

/-- The substitution `x ↦ λx+w` that takes `B` into `B`, `1/2 ≤ λ`. -/
theorem lintegral_affine_le {B : Set (Pos d)} (hB : MeasurableSet B) {F : Pos d → ℝ≥0∞}
    (hF : Measurable F) {lam : ℝ} (hl : 1 / 2 ≤ lam) {w : Pos d}
    (hw : ∀ x ∈ B, lam • x + w ∈ B) :
    ∫⁻ x in B, F (lam • x + w) ≤ 2 ^ d * ∫⁻ x in B, F x := by
  have hl0 : 0 < lam := by linarith
  set g : Pos d → ℝ≥0∞ := B.indicator F with hg
  have hgm : Measurable g := hF.indicator hB
  have h1 : ∫⁻ x in B, F (lam • x + w) ≤ ∫⁻ x, g (lam • x + w) := by
    rw [← lintegral_indicator hB]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, hg, indicator_of_mem (hw x hx)]
    · rw [indicator_of_notMem hx]; exact zero_le
  have h2 : ∫⁻ x, g (lam • x + w) = ENNReal.ofReal |(lam ^ d)⁻¹| * ∫⁻ x, g x := by
    have h3 := Measure.map_addHaar_smul (volume : Measure (Pos d)) hl0.ne'
    rw [finrank_euclideanSpace_fin] at h3
    have h4 : ∫⁻ x, (fun y => g (y + w)) (lam • x) =
        ∫⁻ y, g (y + w) ∂(Measure.map (lam • ·) (volume : Measure (Pos d))) :=
      (lintegral_map (hgm.comp (measurable_add_const w)) (measurable_const_smul lam)).symm
    rw [h4, h3, lintegral_smul_measure, lintegral_add_right_eq_self, smul_eq_mul]
  refine h1.trans ?_
  rw [h2, hg, lintegral_indicator hB]
  gcongr
  rw [abs_of_pos (by positivity), ← inv_pow, ENNReal.ofReal_pow (by positivity)]
  gcongr
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_le_comm₀ hl0 two_pos]
  linarith

/-- The double integral of `F` at the point `y+t(x-y)`. -/
theorem lintegral_segment_le {B : Set (Pos d)} (hB : MeasurableSet B) (hc : Convex ℝ B)
    {F : Pos d → ℝ≥0∞} (hF : Continuous F) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ y in B, ∫⁻ x in B, F (y + t • (x - y)) ≤ 2 ^ d * volume B * ∫⁻ x in B, F x := by
  have key : ∀ lam : ℝ, 1 / 2 ≤ lam → lam ≤ 1 →
      ∫⁻ y in B, ∫⁻ x in B, F (lam • x + (1 - lam) • y) ≤
        2 ^ d * volume B * ∫⁻ x in B, F x := fun lam h1 h2 => by
    calc ∫⁻ y in B, ∫⁻ x in B, F (lam • x + (1 - lam) • y)
        ≤ ∫⁻ _ in B, 2 ^ d * ∫⁻ x in B, F x :=
          setLIntegral_mono' hB fun y hy => lintegral_affine_le hB hF.measurable h1 fun x hx =>
            hc hx hy (by linarith) (by linarith) (by ring)
      _ = 2 ^ d * volume B * ∫⁻ x in B, F x := by
          rw [setLIntegral_const]; ring
  rcases le_total (1 / 2) t with h | h
  · refine le_trans (le_of_eq ?_) (key t h ht.2)
    refine lintegral_congr fun y => lintegral_congr fun x => ?_
    congr 1; module
  · refine le_trans (le_of_eq ?_) (key (1 - t) (by linarith) (by linarith [ht.1]))
    have hm : Continuous fun p : Pos d × Pos d => F (p.1 + t • (p.2 - p.1)) :=
      hF.comp (by fun_prop)
    rw [lintegral_lintegral_swap (f := fun y x => F (y + t • (x - y))) hm.measurable.aemeasurable]
    refine lintegral_congr fun y => lintegral_congr fun x => ?_
    congr 1; module

end F2

open F2

/-- **Poincaré's inequality on balls.** -/
theorem poincare_ball (d : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (c : Pos d) (s : ℝ), 0 < s →
    ∀ z : Pos d → ℝ, ContDiff ℝ 1 z → ∃ z₀ : ℝ, ∫ x in Metric.ball c s, (z x - z₀) ^ 2 ≤
      A * s ^ 2 * ∫ x in Metric.ball c s, ‖fderiv ℝ z x‖ ^ 2 := by
  refine ⟨4 * 2 ^ d, by positivity, fun c s hs z hz => ?_⟩
  set B : Set (Pos d) := Metric.ball c s with hBdef
  have hB : MeasurableSet B := measurableSet_ball
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume c hs).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hdz : Continuous (fderiv ℝ z) := hz.continuous_fderiv (by simp)
  have hf : Continuous fun x => ‖fderiv ℝ z x‖ ^ 2 := hdz.norm.pow 2
  have hi : ∀ f : Pos d → ℝ, Continuous f → IntegrableOn f B := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall c s)).mono_set
      Metric.ball_subset_closedBall
  set F : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖fderiv ℝ z x‖ ^ 2) with hF
  have hFc : Continuous F := ENNReal.continuous_ofReal.comp hf
  set D : Pos d → Pos d → ℝ≥0∞ := fun y x => ENNReal.ofReal ((z x - z y) ^ 2) with hD
  have hDc : Continuous D.uncurry := ENNReal.continuous_ofReal.comp
    (((hz.continuous.comp continuous_snd).sub (hz.continuous.comp continuous_fst)).pow 2)
  set q : ℝ≥0∞ := ENNReal.ofReal (4 * s ^ 2) with hq
  -- the double integral
  have h1 : ∫⁻ y in B, ∫⁻ x in B, D y x ≤ q * (2 ^ d * volume B * ∫⁻ x in B, F x) := by
    have e1 : ∀ y ∈ B, ∀ x ∈ B, D y x ≤ q * ∫⁻ t in Ioc (0 : ℝ) 1, F (y + t • (x - y)) := by
      intro y hy x hx
      refine (sq_sub_le hz x y).trans ?_
      gcongr
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖x - y‖ ≤ 2 * s := by
        rw [← dist_eq_norm]
        have h3 := dist_triangle_right x y c
        have h4 : dist x c < s := hx
        have h5 : dist y c < s := hy
        linarith
      nlinarith [norm_nonneg (x - y)]
    have hG : Continuous fun p : (Pos d × Pos d) × ℝ => F (p.1.1 + p.2 • (p.1.2 - p.1.1)) :=
      hFc.comp (by fun_prop)
    have m1 : Measurable fun p : Pos d × Pos d =>
        ∫⁻ t in Ioc (0 : ℝ) 1, F (p.1 + t • (p.2 - p.1)) := hG.measurable.lintegral_prod_right'
    have m2 : Measurable fun p : Pos d × ℝ => ∫⁻ x in B, F (p.1 + p.2 • (x - p.1)) := by
      have hG' : Continuous fun p : (Pos d × ℝ) × Pos d => F (p.1.1 + p.1.2 • (p.2 - p.1.1)) :=
        hFc.comp (by fun_prop)
      exact hG'.measurable.lintegral_prod_right'
    calc ∫⁻ y in B, ∫⁻ x in B, D y x
        ≤ ∫⁻ y in B, ∫⁻ x in B, q * ∫⁻ t in Ioc (0 : ℝ) 1, F (y + t • (x - y)) :=
          setLIntegral_mono' hB fun y hy => setLIntegral_mono' hB fun x hx => e1 y hy x hx
      _ = q * ∫⁻ y in B, ∫⁻ x in B, ∫⁻ t in Ioc (0 : ℝ) 1, F (y + t • (x - y)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = q * ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in B, F (y + t • (x - y)) := by
          congr 1
          refine lintegral_congr fun y => ?_
          refine lintegral_lintegral_swap (Continuous.aemeasurable ?_)
          exact hFc.comp (by fun_prop)
      _ = q * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ x in B, F (y + t • (x - y)) := by
          congr 1
          exact lintegral_lintegral_swap m2.aemeasurable
      _ ≤ q * ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ d * volume B * ∫⁻ x in B, F x := by
          refine mul_le_mul' le_rfl ?_
          exact setLIntegral_mono' measurableSet_Ioc fun t ht =>
            lintegral_segment_le hB (convex_ball c s) hFc ht
      _ = q * (2 ^ d * volume B * ∫⁻ x in B, F x) := by
          rw [setLIntegral_const]; simp
  -- one good point
  obtain ⟨y, _, hy⟩ := exists_le_setLAverage (μ := (volume : Measure (Pos d))) hB0 hBt
    (f := fun y => ∫⁻ x in B, D y x) hDc.measurable.lintegral_prod_right'.aemeasurable
  refine ⟨z y, ?_⟩
  have h2 : ∫⁻ x in B, D y x ≤ q * 2 ^ d * ∫⁻ x in B, F x := by
    refine hy.trans ?_
    rw [setLAverage_eq, ENNReal.div_le_iff hB0 hBt]
    refine h1.trans (le_of_eq (by ring))
  have e2 : ∫⁻ x in B, D y x = ENNReal.ofReal (∫ x in B, (z x - z y) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hi _ ((hz.continuous.sub continuous_const).pow 2))
      (.of_forall fun x => sq_nonneg _)).symm
  have e3 : ∫⁻ x in B, F x = ENNReal.ofReal (∫ x in B, ‖fderiv ℝ z x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hi _ hf) (.of_forall fun x => sq_nonneg _)).symm
  have hI0 : 0 ≤ ∫ x in B, ‖fderiv ℝ z x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [e2, e3, hq, show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal (2 ^ d) by
    rw [ENNReal.ofReal_pow zero_le_two]; simp, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans (le_of_eq (by ring))

end NextOrder.OneTheorem.Upper

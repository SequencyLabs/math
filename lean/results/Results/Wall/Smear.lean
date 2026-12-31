import Results.Wall.Smear.Dirichlet

/-! Package A7: the smeared Coulomb kernel. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- There is a smearing function for every `η ∈ (0, 1]`. -/
theorem exists_smear {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : ∃ σ : Smear, σ.η = η :=
  Sm.exists_smear' h0 h1

/-- `s = ς * ς` is a smooth radial probability density, positive exactly in the ball `η`. -/
theorem Smear.s_props (σ : Smear) : ContDiff ℝ ∞ σ.s ∧ (∀ x, 0 ≤ σ.s x) ∧ ∫ x, σ.s x = 1 ∧
    (∀ x, σ.η ≤ ‖x‖ → σ.s x = 0) ∧ (∀ x, ‖x‖ < σ.η → 0 < σ.s x) ∧
    ∀ x y, ‖x‖ = ‖y‖ → σ.s x = σ.s y :=
  ⟨Sm.s_smooth σ, Sm.s_nonneg σ, Sm.s_integral σ, Sm.s_zero σ, Sm.s_pos σ, Sm.s_radial σ⟩

/-- `g` is smooth. -/
theorem Smear.g_smooth (σ : Smear) : ContDiff ℝ ∞ σ.g :=
  (Sm.rad_s σ).pot_smooth

/-- `g` is even. -/
theorem Smear.g_neg (σ : Smear) (x : E3) : σ.g (-x) = σ.g x :=
  Sm.pot_neg (Sm.s_radial σ) x

/-- `g` is a positive definite function. -/
theorem Smear.g_posDef (σ : Smear) {m : ℕ} (w : Fin m → ℝ) (x : Fin m → E3) :
    0 ≤ ∑ i, ∑ j, w i * w j * σ.g (x i - x j) := by
  have h : 0 ≤ ∫ y, ∑ a, Sm.dpot σ w x a y ^ 2 :=
    integral_nonneg fun y => Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [Sm.dirichlet] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- `g` lies between `0` and `g 0`. -/
theorem Smear.g_bounds (σ : Smear) (x : E3) : 0 ≤ σ.g x ∧ σ.g x ≤ σ.g 0 := by
  refine ⟨integral_nonneg fun y => mul_nonneg (Sm.s_nonneg σ y) (by positivity), ?_⟩
  have h := Smear.g_posDef σ ![1, -1] ![x, 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_self, sub_zero, zero_sub, Smear.g_neg] at h
  linarith

/-- `g` as a point charge potential minus a tail. -/
theorem Smear.g_newton (σ : Smear) {x : E3} (hx : x ≠ 0) :
    σ.g x = cou x - Sm.tail σ.s ‖x‖ := by
  have h := (Sm.rad_s σ).newton hx
  rw [Sm.s_integral σ] at h
  exact h

/-- Outside the ball `η` the kernel is the Coulomb kernel. -/
theorem Smear.g_eq (σ : Smear) {x : E3} (hx : σ.η ≤ ‖x‖) : σ.g x = cou x := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le σ.η0 hx)
  have ht : Sm.tail σ.s ‖x‖ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht : ‖x‖ < t := ht
    rw [(Sm.rad_s σ).prof_zero (le_trans (le_of_lt (lt_of_le_of_lt hx ht)) (le_abs_self t)),
      zero_mul]
  rw [Smear.g_newton σ h0, ht, sub_zero]

/-- The integrand of the tail is nonnegative. -/
theorem Smear.tail_integrand_nonneg (σ : Smear) {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    0 ≤ Sm.prof σ.s t * (4 * Real.pi * t * (t - R) / R) := by
  have h1 : 0 < t := hR.trans ht
  have h2 : 0 ≤ t - R := by linarith
  exact mul_nonneg (Sm.s_nonneg σ _) (by positivity)

/-- `g ≤ 1/|x|`. -/
theorem Smear.g_le (σ : Smear) {x : E3} (hx : x ≠ 0) : σ.g x ≤ cou x := by
  have ht : 0 ≤ Sm.tail σ.s ‖x‖ :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      Smear.tail_integrand_nonneg σ (norm_pos_iff.2 hx) ht
  rw [Smear.g_newton σ hx]
  linarith

/-- `G° ≥ 2κ > 0` for `|x| ≤ η/2`. -/
theorem Smear.exists_kappa (σ : Smear) :
    ∃ κ > 0, ∀ x, x ≠ 0 → ‖x‖ ≤ σ.η / 2 → σ.g x + 2 * κ ≤ cou x := by
  set r := σ.η / 2 with hr
  have hr0 : 0 < r := half_pos σ.η0
  have hint : ∀ R : ℝ, Integrable fun t => Sm.prof σ.s t * (4 * Real.pi * t * (t - R) / R) :=
    fun R => ((Sm.rad_s σ).prof_smooth.continuous.mul
      (by fun_prop)).integrable_of_hasCompactSupport (Sm.rad_s σ).prof_compact.mul_right
  have hpos : 0 < Sm.tail σ.s r := by
    have hle : r ≤ 3 * σ.η / 4 := by
      have := σ.η0
      rw [hr]; linarith
    have h1 : 0 < ∫ t in r..(3 * σ.η / 4),
        Sm.prof σ.s t * (4 * Real.pi * t * (t - r) / r) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint r).intervalIntegrable
        (fun t ht => ?_) (by have := σ.η0; rw [hr]; linarith)
      have h2 : 0 < t := hr0.trans ht.1
      have h3 : 0 < t - r := sub_pos.2 ht.1
      refine mul_pos (Sm.s_pos σ _ ?_) (by positivity)
      rw [Sm.norm_axis, abs_of_pos h2]
      have := σ.η0
      linarith [ht.2]
    rw [intervalIntegral.integral_of_le hle] at h1
    refine h1.trans_le (setIntegral_mono_set (hint r).integrableOn ?_
      (.of_forall fun _ ht => Set.Ioc_subset_Ioi_self ht))
    exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht =>
      Smear.tail_integrand_nonneg σ hr0 ht)
  refine ⟨Sm.tail σ.s r / 2, half_pos hpos, fun x hx hxr => ?_⟩
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmono : Sm.tail σ.s r ≤ Sm.tail σ.s ‖x‖ := by
    have h1 : Sm.tail σ.s r ≤ ∫ t in Set.Ioi r,
        Sm.prof σ.s t * (4 * Real.pi * t * (t - ‖x‖) / ‖x‖) := by
      refine setIntegral_mono_on (hint r).integrableOn (hint ‖x‖).integrableOn
        measurableSet_Ioi fun t ht => ?_
      have ht : r < t := ht
      have h2 : 0 < t := hr0.trans ht
      refine mul_le_mul_of_nonneg_left ?_ (Sm.s_nonneg σ _)
      rw [div_le_div_iff₀ hr0 hR]
      have h3 : 0 ≤ 4 * Real.pi * t * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hxr h3]
    refine h1.trans (setIntegral_mono_set (hint ‖x‖).integrableOn ?_
      (.of_forall fun _ ht => Set.Ioi_subset_Ioi hxr ht))
    exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht =>
      Smear.tail_integrand_nonneg σ hR ht)
  rw [Smear.g_newton σ hx]
  linarith

/-- The short part `G°` is integrable. -/
theorem Smear.integrable_g0 (σ : Smear) : Integrable σ.g0 := by
  have e : σ.g0 = (Metric.closedBall (0 : E3) σ.η).indicator
      (fun x => 1 / ‖x‖ - σ.g x) := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : E3) σ.η
    · rw [Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [Smear.g0, Smear.g_eq σ hx.le, cou, sub_self]
  rw [e, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  have hk := isCompact_closedBall (0 : E3) σ.η
  exact (Sm.locInt_inv.integrableOn_isCompact hk).sub
    ((Smear.g_smooth σ).continuous.continuousOn.integrableOn_compact hk)

/-- `g * s` lies between `0` and `g 0`. -/
theorem Smear.gg_bounds (σ : Smear) (x : E3) : 0 ≤ σ.gg x ∧ σ.gg x ≤ σ.g 0 := by
  have hs : Integrable σ.s := (Sm.rad_s σ).integrable
  refine ⟨integral_nonneg fun y => mul_nonneg (Sm.s_nonneg σ y) (Smear.g_bounds σ _).1, ?_⟩
  have h : ∫ y, σ.s y * σ.g (x - y) ≤ ∫ y, σ.s y * σ.g 0 := by
    refine integral_mono_of_nonneg
      (.of_forall fun y => mul_nonneg (Sm.s_nonneg σ y) (Smear.g_bounds σ _).1)
      (hs.mul_const _) (.of_forall fun y => ?_)
    exact mul_le_mul_of_nonneg_left (Smear.g_bounds σ _).2 (Sm.s_nonneg σ y)
  rwa [integral_mul_const, Sm.s_integral σ, one_mul] at h

/-- `-Δg = 4πs`. -/
theorem Smear.laplacian_g (σ : Smear) (x : E3) :
    Laplacian.laplacian σ.g x = -(4 * Real.pi) * σ.s x :=
  (Sm.rad_s σ).laplacian_pot x

/-- Cauchy–Schwarz for two nonnegative functions. -/
theorem sq_integral_mul_le {a b : E3 → ℝ} (ha : Integrable fun x => a x ^ 2)
    (hb : Integrable fun x => b x ^ 2) (hab : Integrable fun x => a x * b x) :
    (∫ x, a x * b x) ^ 2 ≤ (∫ x, a x ^ 2) * ∫ x, b x ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, a x ^ 2) * (t * t) + (-2 * ∫ x, a x * b x) * t
      + ∫ x, b x ^ 2 := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * a x - b x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (t * a x - b x) ^ 2)
        = fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2 := by
      funext x; ring
    have i1 : Integrable fun x => t ^ 2 * a x ^ 2 := ha.const_mul _
    have i2 : Integrable fun x => 2 * t * (a x * b x) := hab.const_mul _
    have i3 : Integrable fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) := i1.sub i2
    rw [e, integral_add i3 hb, integral_sub i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- Duality of the Coulomb energy and the Dirichlet integral. -/
theorem Smear.duality (σ : Smear) : ∃ C : ℝ, ∀ (f : E3 → ℝ) (c : NNReal), LipschitzWith c f →
    HasCompactSupport f → ∀ (m : ℕ) (w : Fin m → ℝ) (x : Fin m → E3),
      (∑ i, w i * ∫ y, σ.ς y * f (x i - y)) ^ 2
        ≤ C * (∫ y, ‖fderiv ℝ f y‖ ^ 2) * ∑ i, ∑ j, w i * w j * σ.g (x i - x j) := by
  refine ⟨1 / (4 * Real.pi), fun f c hf hfc m w x => ?_⟩
  have hfi : ∀ i, Integrable fun z => w i * (σ.ς (z - x i) * f z) := by
    intro i
    refine Integrable.const_mul ?_ _
    exact ((σ.smooth.continuous.comp (by fun_prop)).mul
      hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have h1 : ∑ i, w i * ∫ y, σ.ς y * f (x i - y) = ∫ z, Sm.chg σ w x z * f z := by
    have e : (fun z => Sm.chg σ w x z * f z) = fun z => ∑ i, w i * (σ.ς (z - x i) * f z) := by
      funext z
      rw [Sm.chg, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [e, integral_finsetSum _ fun i _ => hfi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ← integral_sub_left_eq_self
      (fun z => σ.ς (z - x i) * f z) volume (x i)]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [σ.radial (x i - y - x i) y (by rw [sub_sub_cancel_left, norm_neg])]
  set a : E3 → ℝ := fun z => ‖fderiv ℝ f z‖ with ha
  set b : E3 → ℝ := fun z => √(∑ k, Sm.dpot σ w x k z ^ 2) with hb
  have hb2 : ∀ z, b z ^ 2 = ∑ k, Sm.dpot σ w x k z ^ 2 := fun z =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbc : Continuous b :=
    (continuous_finsetSum _ fun k _ => (Sm.dpot_smooth σ w x k).continuous.pow 2).sqrt
  have ia : Integrable fun z => a z ^ 2 := by
    have h : IntegrableOn (fun z => a z ^ 2) (tsupport f) := by
      refine Measure.integrableOn_of_bounded (M := (c : ℝ) ^ 2) hfc.measure_lt_top.ne
        ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
    refine h.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    simp only [ha, fderiv_of_notMem_tsupport ℝ hz, norm_zero]
    ring
  have ib : Integrable fun z => b z ^ 2 := by
    simp only [hb2]
    exact integrable_finsetSum _ fun k _ => Sm.integrable_dpot_sq σ w x k
  have iab : Integrable fun z => a z * b z := by
    refine (ia.add ib).mono'
      ((measurable_fderiv ℝ f).norm.aestronglyMeasurable.mul hbc.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    have h0 : 0 ≤ a z * b z := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [Pi.add_apply]
    change ‖a z * b z‖ ≤ _
    rw [Real.norm_of_nonneg h0]
    nlinarith [sq_nonneg (a z - b z)]
  have hQ : ∫ z, b z ^ 2 = 4 * Real.pi * ∑ i, ∑ j, w i * w j * σ.g (x i - x j) := by
    simp only [hb2]
    exact Sm.dirichlet σ w x
  have hP : |∫ z, ∑ k, Sm.dpot σ w x k z * lineDeriv ℝ f z (Sm.ev k)| ≤ ∫ z, a z * b z := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le iab ?_
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
    set v : E3 := ∑ k, Sm.dpot σ w x k z • Sm.ev k with hv
    have e : ∑ k, Sm.dpot σ w x k z * lineDeriv ℝ f z (Sm.ev k) = fderiv ℝ f z v := by
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hz.lineDeriv_eq_fderiv, map_smul, smul_eq_mul]
    have hn : ‖v‖ = b z := by
      have hvk : ∀ k, v k = Sm.dpot σ w x k z := by
        intro k
        simp [hv, Sm.ev, Fin.sum_univ_three]
        fin_cases k <;> simp
      rw [EuclideanSpace.norm_eq]
      simp only [hb, hvk, Real.norm_eq_abs, sq_abs]
    rw [e, ← hn]
    exact (fderiv ℝ f z).le_opNorm v
  have h2 := Sm.weak_eq σ w x hf hfc
  rw [← h1] at h2
  have h3 := sq_le_sq' (abs_le.1 hP).1 (abs_le.1 hP).2
  have h4 := h3.trans (sq_integral_mul_le ia ib iab)
  rw [h2, hQ] at h4
  have hpi := Real.pi_pos
  have h5 : 4 * Real.pi * (4 * Real.pi * (∑ i, w i * ∫ y, σ.ς y * f (x i - y)) ^ 2)
      ≤ 4 * Real.pi * ((∫ z, a z ^ 2) * ∑ i, ∑ j, w i * w j * σ.g (x i - x j)) := by
    calc _ = (4 * Real.pi * ∑ i, w i * ∫ y, σ.ς y * f (x i - y)) ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  rw [show 1 / (4 * Real.pi) * (∫ y, ‖fderiv ℝ f y‖ ^ 2)
      * ∑ i, ∑ j, w i * w j * σ.g (x i - x j)
      = ((∫ z, a z ^ 2) * ∑ i, ∑ j, w i * w j * σ.g (x i - x j)) / (4 * Real.pi) by
    simp only [ha]; ring, le_div_iff₀ (by positivity)]
  linarith

end Results.Wall

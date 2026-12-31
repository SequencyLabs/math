import Results.Wall.AmpCross.Rep

/-! Averaging over the base point: orthogonality to polynomials (package A53). -/

set_option autoImplicit false

open MeasureTheory Metric Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Results.Wall.AmpCross

open D69N (E3)

variable {z : E3} {h : ℝ} {f : Orbital}

/-- The translated orbital, cut off to `B(z,h)`, pairs with `c` as an integral over `y`. -/
theorem inner_cut (v : E3) (c : Orbital) :
    inner ℂ (res z h (shiftOrb (-v) f)) c
      = ∫ y, (ball z h).indicator (1 : E3 → ℂ) y * inner ℂ (f (v + y)) (c y) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [res_ae z h (shiftOrb (-v) f), shift_ae (-v) f] with y h1 h2
  rw [h1]
  by_cases hy : y ∈ ball z h
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h2, sub_neg_eq_add, add_comm,
      Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, inner_zero_left, zero_mul]

/-- Translating the cut orbital back. -/
theorem inner_back (v : E3) (F : Orbital) :
    inner ℂ (shiftOrb v (res z h (shiftOrb (-v) f))) F
      = ∫ x, (ball z h).indicator (1 : E3 → ℂ) (x - v) * inner ℂ (f x) (F x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hm := (measurePreserving_sub_right volume v).quasiMeasurePreserving
  filter_upwards [shift_ae v (res z h (shiftOrb (-v) f)),
    hm.ae (res_ae z h (shiftOrb (-v) f)), hm.ae (shift_ae (-v) f)] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x - v ∈ ball z h
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, sub_neg_eq_add, sub_add_cancel,
      Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left, zero_mul]

/-- Indicator of a ball, as a measurable function bounded by one. -/
theorem norm_ind_le (p : E3) (r : ℝ) (x : E3) : ‖(ball p r).indicator (1 : E3 → ℂ) x‖ ≤ 1 :=
  (norm_indicator_le_norm_self (1 : E3 → ℂ) x).trans (by simp)

/-- Indicators of balls are measurable. -/
theorem meas_ind (p : E3) (r : ℝ) : Measurable ((ball p r).indicator (1 : E3 → ℂ)) :=
  measurable_const.indicator measurableSet_ball

/-- Indicators of balls are integrable. -/
theorem int_ind (p : E3) (r : ℝ) : Integrable ((ball p r).indicator (1 : E3 → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

/-- The first product integrand. -/
theorem integrable_first (f F : Orbital) :
    Integrable (fun p : E3 × E3 => (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) p.1 *
      ((ball z h).indicator (1 : E3 → ℂ) (p.2 - p.1) * inner ℂ (f p.2) (F p.2)))
      (volume.prod volume) := by
  have hI : Integrable (fun x => inner ℂ (f x) (F x)) volume := L2.integrable_inner f F
  have hb := Integrable.mul_prod (int_ind (0 : E3) (2 * h)) hI.norm
  refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
  · refine ((meas_ind _ _).comp measurable_fst).aestronglyMeasurable.mul
      (((meas_ind _ _).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul ?_)
    exact hI.aestronglyMeasurable.comp_snd
  · rw [norm_mul, norm_mul]
    have h1 : ‖(ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) p.1‖
        = (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℝ) p.1 := by
      by_cases hp : p.1 ∈ ball (0 : E3) (2 * h) <;> simp [hp]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le _ _ _)

/-- Averaging the translated pairing over `B(0,2h)` gives the pairing itself. -/
theorem average_main (hf : SuppIn (ball z h) f) (F : Orbital) :
    ∫ v, (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) v *
        inner ℂ (shiftOrb v (res z h (shiftOrb (-v) f))) F
      = (volume.real (ball z h) : ℂ) * inner ℂ f F := by
  simp_rw [inner_back, ← integral_const_mul]
  rw [integral_integral_swap (integrable_first f F), L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  by_cases hxm : x ∈ ball z h
  swap
  · simp [hx hxm]
  have h1 : (fun v => (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) v *
        ((ball z h).indicator (1 : E3 → ℂ) (x - v) * inner ℂ (f x) (F x)))
      = fun v => (ball (x - z) h).indicator (1 : E3 → ℂ) v * inner ℂ (f x) (F x) := by
    funext v
    have h2 : x - v ∈ ball z h ↔ v ∈ ball (x - z) h := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← norm_neg]
      congr! 2
      abel
    by_cases hv : v ∈ ball (x - z) h
    · have h3 : v ∈ ball (0 : E3) (2 * h) := by
        have h4 : ‖x - z‖ < h := by rwa [← dist_eq_norm]
        have h5 : ‖v - (x - z)‖ < h := by rwa [← dist_eq_norm]
        have h6 := norm_le_norm_add_norm_sub' v (x - z)
        rw [mem_ball_zero_iff]
        linarith
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h2.2 hv), Set.indicator_of_mem hv]
      simp
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt h2.1 hv)]
      simp
  rw [h1, integral_mul_const]
  congr 1
  rw [integral_indicator measurableSet_ball]
  simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one]
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center,
    Measure.addHaar_ball_center volume z]

/-- The second product integrand. -/
theorem integrable_second (hh : 0 < h) (f c : Orbital) {P : E3 → ℂ} (hP : Continuous P) :
    Integrable (fun p : E3 × E3 => (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) p.1 * P p.1 *
      ((ball z h).indicator (1 : E3 → ℂ) p.2 * inner ℂ (f (p.1 + p.2)) (c p.2)))
      (volume.prod volume) := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E3) (2 * h)).exists_bound_of_continuousOn
    hP.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self (by linarith)))
  have hsq : ∀ g : Orbital, Integrable (fun x => ‖g x‖ ^ 2) volume := fun g =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hb1 := Integrable.mul_prod (int_ind (0 : E3) (2 * h)) (hsq f)
  have hb2 := Integrable.mul_prod (int_ind (0 : E3) (2 * h)) (hsq c)
  have hmp := measurePreserving_prod_add (volume : Measure E3) volume
  have hb3 := hmp.integrable_comp_of_integrable hb1
  refine ((hb3.add hb2).const_mul L).mono' ?_ (Eventually.of_forall fun p => ?_)
  · refine (((meas_ind _ _).comp measurable_fst).aestronglyMeasurable.mul
      (hP.comp continuous_fst).aestronglyMeasurable).mul
      (((meas_ind _ _).comp measurable_snd).aestronglyMeasurable.mul ?_)
    exact (((Lp.stronglyMeasurable f).comp_measurable
      (measurable_fst.add measurable_snd)).inner
      ((Lp.stronglyMeasurable c).comp_measurable measurable_snd)).aestronglyMeasurable
  · simp only [Pi.add_apply, Function.comp_apply]
    by_cases hp : p.1 ∈ ball (0 : E3) (2 * h)
    swap
    · simp [hp]
    simp only [Set.indicator_of_mem hp, Pi.one_apply, one_mul]
    rw [norm_mul, norm_mul]
    refine mul_le_mul (hL _ (ball_subset_closedBall hp)) ?_ (by positivity) hL0
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le _ _ _)).trans ?_
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖f (p.1 + p.2)‖ - ‖c p.2‖), norm_nonneg (f (p.1 + p.2)),
      norm_nonneg (c p.2)]

/-- The polynomial part averages to zero. -/
theorem average_poly (hh : 0 < h) (hf : SuppIn (ball z h) f) {m : ℕ}
    (horth : ∀ G : E3 → ℂ, IsPoly m G → ∀ s, ∫ x, starRingEnd ℂ ((f x) s) * G x = 0)
    (c : Orbital) {P : E3 → ℂ} (hP : Continuous P) (hPp : ∀ y, IsPoly m fun x => P (x - y)) :
    ∫ v, (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) v * P v *
        inner ℂ (res z h (shiftOrb (-v) f)) c = 0 := by
  simp_rw [inner_cut, ← integral_const_mul]
  rw [integral_integral_swap (integrable_second hh f c hP)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  rw [Pi.zero_apply]
  by_cases hy : y ∈ ball z h
  swap
  · simp [hy]
  simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  have h1 : ∫ v, (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) v * P v * inner ℂ (f (v + y)) (c y)
      = ∫ x, (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) (x - y) * P (x - y)
          * inner ℂ (f x) (c y) := by
    rw [← integral_add_right_eq_self (fun x => (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ)
      (x - y) * P (x - y) * inner ℂ (f x) (c y)) y]
    simp only [add_sub_cancel_right]
  have h2 : ∫ x, (ball (0 : E3) (2 * h)).indicator (1 : E3 → ℂ) (x - y) * P (x - y)
        * inner ℂ (f x) (c y)
      = ∫ x, ∑ s, c y s * (conj (f x s) * P (x - y)) := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    by_cases hxm : x ∈ ball z h
    swap
    · simp [hx hxm]
    have h3 : x - y ∈ ball (0 : E3) (2 * h) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      have h4 := dist_triangle_right x y z
      rw [mem_ball] at hxm hy
      linarith
    rw [Set.indicator_of_mem h3, Pi.one_apply, one_mul, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply]
    ring
  have hint : ∀ s, Integrable (fun x => c y s * (conj (f x s) * P (x - y))) volume := by
    intro s
    refine Integrable.const_mul ?_ _
    have hQ : Continuous fun x => P (x - y) := hP.comp (continuous_id.sub continuous_const)
    obtain ⟨L, hL⟩ := (isCompact_closedBall z h).exists_bound_of_continuousOn hQ.continuousOn
    have hQm : MemLp ((ball z h).indicator fun x => P (x - y)) 2 volume := by
      rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
      have : IsFiniteMeasure (volume.restrict (ball z h)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      refine MemLp.of_bound hQ.aestronglyMeasurable L ?_
      exact (ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun x hx => hL x (ball_subset_closedBall hx))
    have h5 := (memLp_comp f s).star.integrable_mul hQm
    refine h5.congr ?_
    filter_upwards [hf] with x hx
    by_cases hxm : x ∈ ball z h
    · simp [hxm]
    · simp [hx hxm]
  rw [h1, h2, integral_finsetSum _ fun s _ => hint s]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [integral_const_mul, horth _ (hPp y) s, mul_zero]

/-- A translation coefficient with a polynomial expansion is small against functions orthogonal to
polynomials. -/
theorem average_bound {R N : ℝ} (hh : 0 < h) (h8 : 8 * h ≤ R) (hN : 0 ≤ N) {m : ℕ} {ι : Type}
    [Fintype ι] (F : Orbital) (P : ι → E3 → ℂ) (c : ι → Orbital) (hPc : ∀ i, Continuous (P i))
    (hPp : ∀ i y, IsPoly m fun x => P i (x - y))
    (hexp : ∀ q : Orbital, SuppIn (ball z h) q → ∀ v : E3, ‖v‖ ≤ R / 4 →
      ‖inner ℂ (shiftOrb v q) F - ∑ i, P i v * inner ℂ q (c i)‖
        ≤ 2 * (N * ‖q‖) * (2 * ‖v‖ / R) ^ m)
    (hf : SuppIn (ball z h) f)
    (horth : ∀ G : E3 → ℂ, IsPoly m G → ∀ s, ∫ x, starRingEnd ℂ ((f x) s) * G x = 0) :
    ‖inner ℂ f F‖ ≤ 16 * N * ‖f‖ * (4 * h / R) ^ m := by
  have hR : 0 < R := by linarith
  set D := ball (0 : E3) (2 * h) with hD
  set χ := D.indicator (1 : E3 → ℂ) with hχ
  set q : E3 → Orbital := fun v => res z h (shiftOrb (-v) f) with hq
  set T : E3 → ℂ := fun v => χ v * inner ℂ (shiftOrb v (q v)) F with hT
  set M : ι → E3 → ℂ := fun i v => χ v * P i v * inner ℂ (q v) (c i) with hM
  have hTi : Integrable T volume := by
    refine (integrable_first (z := z) (h := h) f F).integral_prod_left.congr
      (Eventually.of_forall fun v => ?_)
    simp only [hT, hq, inner_back, integral_const_mul, hχ, hD]
  have hMi : ∀ i, Integrable (M i) volume := by
    intro i
    refine (integrable_second (z := z) hh f (c i) (hPc i)).integral_prod_left.congr
      (Eventually.of_forall fun v => ?_)
    simp only [hM, hq, inner_cut, integral_const_mul, hχ, hD]
  have hM0 : ∫ v, ∑ i, M i v = 0 := by
    rw [integral_finsetSum _ fun i _ => hMi i]
    exact Finset.sum_eq_zero fun i _ => average_poly hh hf horth (c i) (hPc i) (hPp i)
  set K := 2 * (N * ‖f‖) * (4 * h / R) ^ m with hK
  have hpt : ∀ v, ‖T v - ∑ i, M i v‖ ≤ D.indicator (fun _ => K) v := by
    intro v
    have h1 : T v - ∑ i, M i v
        = χ v * (inner ℂ (shiftOrb v (q v)) F - ∑ i, P i v * inner ℂ (q v) (c i)) := by
      simp only [hT, hM, mul_sub, Finset.mul_sum, mul_assoc]
    rw [h1]
    by_cases hv : v ∈ D
    swap
    · simp [hχ, hv]
    rw [Set.indicator_of_mem hv, hχ, Set.indicator_of_mem hv, Pi.one_apply, one_mul]
    have hv2 : ‖v‖ < 2 * h := by rwa [hD, mem_ball_zero_iff] at hv
    refine (hexp (q v) (suppIn_res _ _ _) v (by linarith)).trans ?_
    have hqf : ‖q v‖ ≤ ‖f‖ := by
      refine (norm_res_le _ _ _).trans_eq ?_
      exact Lp.norm_compMeasurePreserving _ _
    have h6 : 2 * ‖v‖ / R ≤ 4 * h / R := div_le_div_of_nonneg_right (by linarith) hR.le
    rw [hK]
    exact mul_le_mul (by gcongr) (pow_le_pow_left₀ (by positivity) h6 m) (by positivity)
      (by positivity)
  have hKi : Integrable (D.indicator fun _ => K) volume :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have h2 := norm_integral_le_of_norm_le hKi (Eventually.of_forall hpt)
  rw [integral_sub hTi (integrable_finsetSum _ fun i _ => hMi i), hM0, sub_zero,
    integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at h2
  have h3 : ∫ v, T v = (volume.real (ball z h) : ℂ) * inner ℂ f F := average_main hf F
  have hball : ∀ (p : E3) (r : ℝ), 0 < r →
      volume.real (ball p r) = r ^ 3 * volume.real (ball (0 : E3) 1) := by
    intro p r hr
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume p hr,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h4 : volume.real D = 8 * volume.real (ball z h) := by
    have e1 := hball (0 : E3) (2 * h) (by linarith)
    have e2 := hball z h hh
    rw [← hD] at e1
    rw [e1, e2]
    ring
  have h5 : 0 < volume.real (ball z h) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hh).ne' measure_ball_lt_top.ne
  rw [h3, h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.le] at h2
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) h5
  rw [hK]
  ring

end Results.Wall.AmpCross

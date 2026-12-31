import Results.Wall.Slices.Poincare

/-! Package A6: Poincaré's inequality on a cube for a function with a weak gradient in `L²`, by
mollification on a smaller cube. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff Convolution
open D69N (E3)

noncomputable section

namespace Results.Wall.SlicesAux

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- A mean with a probability density. -/
theorem enorm_integral_density_sq_le {ρ : E3 → ℝ} (hρ : Measurable ρ) (h0 : ∀ t, 0 ≤ ρ t)
    (hi : Integrable ρ) (h1 : ∫ t, ρ t = 1) {h : E3 → H} (hm : StronglyMeasurable h) :
    ‖∫ t, ρ t • h t‖ₑ ^ 2 ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖h t‖ₑ ^ 2 := by
  set ν := (volume : Measure E3).withDensity fun t => ENNReal.ofReal (ρ t) with hν
  have prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), h1, ENNReal.ofReal_one]
  have e1 : ∫ t, h t ∂ν = ∫ t, ρ t • h t := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [ENNReal.toReal_ofReal (h0 t)])
  have e2 : ∫⁻ t, ‖h t‖ₑ ^ 2 ∂ν = ∫⁻ t, ENNReal.ofReal (ρ t) * ‖h t‖ₑ ^ 2 := by
    rw [hν]
    exact lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal (hm.eNorm.pow_const 2)
  rw [← e1, ← e2]
  exact enorm_integral_sq_le hm.aestronglyMeasurable

/-- The derivative of a mollification of `u` is the mollification of its weak derivative. -/
theorem fderiv_mollify {u G : E3 → H} (hu : LocallyIntegrable u) (v : E3) {ρ : E3 → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (weak : ∀ η : E3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x v : ℝ) : ℂ) • u x = -∫ x, ((η x : ℝ) : ℂ) • G x) (x : E3) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x v
      = ∫ t, ρ t • G (x - t) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have d := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ1 hu x
  rw [d.fderiv, convolution_def]
  have ex := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).precompL E3)
    (hρ1.continuous_fderiv one_ne_zero) hu x
  rw [ContinuousLinearMap.integral_apply ex]
  have e1 : ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).precompL E3)
        (fderiv ℝ ρ t) (u (x - t)) v
      = ∫ t, (fderiv ℝ ρ t v) • u (x - t) :=
    integral_congr_ae (Eventually.of_forall fun t => rfl)
  have e2 : ∫ t, (fderiv ℝ ρ t v) • u (x - t) = ∫ t, (fderiv ℝ ρ (x - t) v) • u t := by
    rw [← integral_sub_left_eq_self (fun t => (fderiv ℝ ρ t v) • u (x - t)) volume x]
    simp only [sub_sub_cancel]
  have η1 : ContDiff ℝ ∞ fun t => ρ (x - t) := hρ.comp (contDiff_const.sub contDiff_id)
  have η2 : HasCompactSupport fun t => ρ (x - t) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have dη : ∀ t, fderiv ℝ (fun t => ρ (x - t)) t v = -fderiv ℝ ρ (x - t) v := by
    intro t
    have a : HasFDerivAt (fun t : E3 => x - t) (-ContinuousLinearMap.id ℝ E3) t :=
      (hasFDerivAt_id t).const_sub x
    have b := ((hρ1.differentiable one_ne_zero (x - t)).hasFDerivAt).comp t a
    have c : HasFDerivAt (fun t => ρ (x - t))
        ((fderiv ℝ ρ (x - t)).comp (-ContinuousLinearMap.id ℝ E3)) t := b
    rw [c.fderiv]
    simp
  have w := weak _ η1 η2
  simp only [dη, Complex.coe_smul, neg_smul, integral_neg, neg_inj] at w
  rw [e1, e2, w, ← integral_sub_left_eq_self (fun t => ρ t • G (x - t)) volume x]
  simp only [sub_sub_cancel]

/-- The vector `(1,1,1)`. -/
def ones : E3 := WithLp.toLp 2 fun _ => 1

/-- A point of the smaller cube, moved by less than `δ`, lies in the cube. -/
theorem sub_mem_cell {s δ : ℝ} {q x t : E3} (hx : x ∈ cell (s - 2 * δ) (q + δ • ones))
    (ht : ‖t‖ ≤ δ) : x - t ∈ cell s q := by
  intro a
  obtain ⟨h1, h2⟩ := hx a
  have e : (q + δ • ones) a = q a + δ := by simp [ones]
  rw [e] at h1 h2
  have h3 : |t a| ≤ δ := (PiLp.norm_apply_le t a).trans ht
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rw [PiLp.sub_apply]
  constructor <;> linarith

/-- Fatou's lemma for the double integral of the squared differences. -/
theorem liminf_double_le {w : ℕ → E3 → H} {u : E3 → H} (hw : ∀ k, Continuous (w k))
    (conv : ∀ᵐ x : E3, Tendsto (fun k => w k x) atTop (𝓝 (u x))) {S : Set E3} {B : ENNReal}
    (each : ∀ k, ∫⁻ x in S, ∫⁻ z in S, ‖w k x - w k z‖ₑ ^ 2 ≤ B) :
    ∫⁻ x in S, ∫⁻ z in S, ‖u x - u z‖ₑ ^ 2 ≤ B := by
  have m1 : ∀ k x, Measurable fun z => ‖w k x - w k z‖ₑ ^ 2 := fun k x =>
    (ENNReal.continuous_pow 2).measurable.comp
      (continuous_const.sub (hw k)).eNorm.measurable
  have meas : ∀ k, Measurable fun p : E3 × E3 => ‖w k p.1 - w k p.2‖ₑ ^ 2 := fun k =>
    (ENNReal.continuous_pow 2).measurable.comp
      (((hw k).comp continuous_fst).sub ((hw k).comp continuous_snd)).eNorm.measurable
  have meas2 : ∀ k, Measurable fun x => ∫⁻ z in S, ‖w k x - w k z‖ₑ ^ 2 := fun k =>
    Measurable.lintegral_prod_right' (ν := volume.restrict S) (meas k)
  have fatou : ∫⁻ x in S, ∫⁻ z in S, ‖u x - u z‖ₑ ^ 2
      ≤ liminf (fun k => ∫⁻ x in S, ∫⁻ z in S, ‖w k x - w k z‖ₑ ^ 2) atTop := by
    refine le_trans ?_ (lintegral_liminf_le meas2)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae conv] with x hx
    refine le_trans ?_ (lintegral_liminf_le fun k => m1 k x)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae conv] with z hz
    exact (((ENNReal.continuous_pow 2).tendsto _).comp (hx.sub hz).eNorm).liminf_eq.symm.le
  exact fatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall each))

/-- The inequality on the double integral over a smaller cube. -/
theorem poincare_inner {u : E3 → H} {G : Fin 3 → E3 → H}
    (Gm : ∀ a, StronglyMeasurable (G a)) (hu : LocallyIntegrable u)
    (weak : ∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x
        = -∫ x, ((η x : ℝ) : ℂ) • G a x)
    {s δ : ℝ} {q : E3} (δ0 : 0 < δ) (δs : 2 * δ ≤ s) :
    ∫⁻ x in cell (s - 2 * δ) (q + δ • ones), ∫⁻ z in cell (s - 2 * δ) (q + δ • ones),
        ‖u x - u z‖ₑ ^ 2
      ≤ ENNReal.ofReal (24 * s ^ 2) * ENNReal.ofReal (s ^ 3)
        * ∑ a, ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
  set s' := s - 2 * δ with hs'
  set q' := q + δ • ones with hq'
  have s'0 : 0 ≤ s' := by rw [hs']; linarith
  have s's : s' ≤ s := by rw [hs']; linarith
  let φ : ℕ → ContDiffBump (0 : E3) := fun k =>
    ⟨δ / (2 * ((k : ℝ) + 2)), δ / ((k : ℝ) + 2), by positivity,
      div_lt_div_of_pos_left δ0 (by positivity) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)⟩
  have rle : ∀ k, (φ k).rOut ≤ δ := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_le_self δ0.le (by linarith)
  set w : ℕ → E3 → H :=
    fun k => (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u with hw
  have wsm : ∀ k, ContDiff ℝ 1 (w k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed hu
  have conv : ∀ᵐ x : E3, Tendsto (fun k => w k x) atTop (𝓝 (u x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_ hu
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · refine Eventually.of_forall fun k => ?_
      change δ / ((k : ℝ) + 2) ≤ 2 * (δ / (2 * ((k : ℝ) + 2)))
      apply le_of_eq
      field_simp
  -- the derivatives
  have grad : ∀ k a, ∫⁻ x in cell s' q', ‖fderiv ℝ (w k) x (EuclideanSpace.single a 1)‖ₑ ^ 2
      ≤ ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
    intro k a
    set ρ := (φ k).normed volume with hρ
    have ρm : Measurable ρ := (φ k).continuous_normed.measurable
    have ρ0 : ∀ t, 0 ≤ ρ t := (φ k).nonneg_normed
    have ρi : Integrable ρ := (φ k).integrable_normed
    have ρ1 : ∫ t, ρ t = 1 := (φ k).integral_normed
    have m : Measurable fun p : E3 × E3 => ENNReal.ofReal (ρ p.2) * ‖G a (p.1 - p.2)‖ₑ ^ 2 :=
      (ρm.comp measurable_snd).ennreal_ofReal.mul
        ((((Gm a).comp_measurable (measurable_fst.sub measurable_snd)).eNorm).pow_const 2)
    calc ∫⁻ x in cell s' q', ‖fderiv ℝ (w k) x (EuclideanSpace.single a 1)‖ₑ ^ 2
        ≤ ∫⁻ x in cell s' q', ∫⁻ t, ENNReal.ofReal (ρ t) * ‖G a (x - t)‖ₑ ^ 2 := by
          refine lintegral_mono fun x => ?_
          rw [hw, fderiv_mollify hu _ (φ k).contDiff_normed (φ k).hasCompactSupport_normed
            (weak a) x]
          exact enorm_integral_density_sq_le ρm ρ0 ρi ρ1
            ((Gm a).comp_measurable (measurable_const.sub measurable_id))
      _ = ∫⁻ t, ∫⁻ x in cell s' q', ENNReal.ofReal (ρ t) * ‖G a (x - t)‖ₑ ^ 2 :=
          lintegral_lintegral_swap m.aemeasurable
      _ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
          refine lintegral_mono fun t => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          by_cases ht : ρ t = 0
          · simp [ht]
          refine mul_le_mul_right ?_ _
          have tn : ‖t‖ ≤ δ := by
            have h : t ∈ Function.support ρ := ht
            rw [hρ, (φ k).support_normed_eq, mem_ball_zero_iff] at h
            exact h.le.trans (rle k)
          set g : E3 → ENNReal := (cell s q).indicator fun y => ‖G a y‖ₑ ^ 2 with hg
          rw [← lintegral_indicator (measurableSet_cell s q), ← hg,
            ← lintegral_sub_right_eq_self g t, ← lintegral_indicator (measurableSet_cell s' q')]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ cell s' q'
          · rw [Set.indicator_of_mem hx, hg, Set.indicator_of_mem (sub_mem_cell hx tn)]
          · rw [Set.indicator_of_notMem hx]
            exact zero_le
      _ = ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
          rw [lintegral_mul_const _ ρm.ennreal_ofReal,
            ← ofReal_integral_eq_lintegral_ofReal ρi (Eventually.of_forall ρ0), ρ1,
            ENNReal.ofReal_one, one_mul]
  have each : ∀ k, ∫⁻ x in cell s' q', ∫⁻ z in cell s' q', ‖w k x - w k z‖ₑ ^ 2
      ≤ ENNReal.ofReal (24 * s ^ 2) * ENNReal.ofReal (s ^ 3)
        * ∑ a, ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
    intro k
    refine (poincare_smooth (wsm k) s'0 q').trans ?_
    refine mul_le_mul' (mul_le_mul' ?_ ?_) (Finset.sum_le_sum fun a _ => grad k a)
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s'0 s's 2) (by norm_num))
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ s'0 s's 3)
  exact liminf_double_le (fun k => (wsm k).continuous) conv each

/-- The inequality on the double integral over the cube. -/
theorem poincare_double {u : E3 → H} {G : Fin 3 → E3 → H} (um : StronglyMeasurable u)
    (Gm : ∀ a, StronglyMeasurable (G a)) (hu : LocallyIntegrable u)
    (weak : ∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x
        = -∫ x, ((η x : ℝ) : ℂ) • G a x)
    {s : ℝ} (s0 : 0 < s) (q : E3) :
    ∫⁻ x in cell s q, ∫⁻ z in cell s q, ‖u x - u z‖ₑ ^ 2
      ≤ ENNReal.ofReal (24 * s ^ 2) * ENNReal.ofReal (s ^ 3)
        * ∑ a, ∫⁻ x in cell s q, ‖G a x‖ₑ ^ 2 := by
  set δ : ℕ → ℝ := fun m => s / (2 * ((m : ℝ) + 2)) with hδ
  have δ0 : ∀ m, 0 < δ m := fun m => by rw [hδ]; positivity
  have δs : ∀ m, 2 * δ m ≤ s := fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have e : 2 * δ m = s / ((m : ℝ) + 2) := by
      simp only [hδ]
      field_simp
    rw [e]
    exact div_le_self s0.le (by linarith)
  have δt : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  set Q : ℕ → Set E3 := fun m => cell (s - 2 * δ m) (q + δ m • ones) with hQ
  set F : E3 → E3 → ENNReal := fun x z => ‖u x - u z‖ₑ ^ 2 with hF
  have Fm : Measurable fun p : E3 × E3 => F p.1 p.2 :=
    (((um.comp_measurable measurable_fst).sub
      (um.comp_measurable measurable_snd)).eNorm).pow_const 2
  -- every point of the cube lies in the smaller cubes from some time on
  have ev : ∀ x ∈ cell s q, ∀ᶠ m in atTop, x ∈ Q m := by
    intro x hx
    have h : ∀ a, ∀ᶠ m in atTop, q a + δ m < x a ∧ x a < q a + s - δ m := by
      intro a
      obtain ⟨h1, h2⟩ := hx a
      filter_upwards [δt.eventually_lt_const (sub_pos.2 h1),
        δt.eventually_lt_const (sub_pos.2 h2)] with m a1 a2
      constructor <;> linarith
    filter_upwards [eventually_all.2 h] with m hm a
    have e : (q + δ m • ones) a = q a + δ m := by simp [ones]
    rw [e]
    exact ⟨(hm a).1, by linarith [(hm a).2]⟩
  set Fk : ℕ → E3 → E3 → ENNReal := fun m x z =>
    (Q m).indicator (fun x => (Q m).indicator (fun z => F x z) z) x with hFk
  have Fkm : ∀ m, Measurable fun p : E3 × E3 => Fk m p.1 p.2 := by
    intro m
    have e : (fun p : E3 × E3 => Fk m p.1 p.2)
        = (Q m ×ˢ Q m).indicator fun p => F p.1 p.2 := by
      funext p
      by_cases h1 : p.1 ∈ Q m <;> by_cases h2 : p.2 ∈ Q m <;>
        simp [hFk, h1, h2]
    rw [e]
    exact Fm.indicator ((measurableSet_cell _ _).prod (measurableSet_cell _ _))
  have mQ : ∀ m, MeasurableSet (Q m) := fun m => measurableSet_cell _ _
  have val : ∀ m, ∫⁻ x, ∫⁻ z, Fk m x z = ∫⁻ x in Q m, ∫⁻ z in Q m, F x z := by
    intro m
    rw [← lintegral_indicator (mQ m)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Q m
    · simp only [hFk, Set.indicator_of_mem hx]
      exact lintegral_indicator (mQ m) _
    · simp only [hFk, Set.indicator_of_notMem hx, lintegral_zero]
  have lim : ∫⁻ x in cell s q, ∫⁻ z in cell s q, F x z
      ≤ liminf (fun m => ∫⁻ x, ∫⁻ z, Fk m x z) atTop := by
    refine le_trans ?_ (lintegral_liminf_le fun m => (Fkm m).lintegral_prod_right')
    rw [← lintegral_indicator (measurableSet_cell s q)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ cell s q
    · rw [Set.indicator_of_mem hx]
      refine le_trans ?_ (lintegral_liminf_le fun m =>
        (Fkm m).comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_indicator (measurableSet_cell s q)]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ cell s q
      · rw [Set.indicator_of_mem hz]
        have h : ∀ᶠ m in atTop, Fk m x z = F x z := by
          filter_upwards [ev x hx, ev z hz] with m a b
          simp only [hFk, Set.indicator_of_mem a, Set.indicator_of_mem b]
        exact (tendsto_nhds_of_eventually_eq h).liminf_eq.symm.le
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  refine lim.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_))
  rw [val]
  exact poincare_inner Gm hu weak (δ0 m) (δs m)

/-- Poincaré's inequality on a cube, for measurable representatives. -/
theorem poincare_meas {u : E3 → H} {G : Fin 3 → E3 → H} (um : StronglyMeasurable u)
    (Gm : ∀ a, StronglyMeasurable (G a)) (hu : MemLp u 2 volume) (hG : ∀ a, MemLp (G a) 2 volume)
    (weak : ∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x
        = -∫ x, ((η x : ℝ) : ℂ) • G a x)
    {s : ℝ} (s0 : 0 < s) (q : E3) :
    ∫ x in cell s q, ‖u x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u y‖ ^ 2
      ≤ 24 * s ^ 2 * ∑ a, ∫ x in cell s q, ‖G a x‖ ^ 2 := by
  set Q := cell s q with hQ
  have s3 : (0 : ℝ) < s ^ 3 := by positivity
  have vol : volume Q = ENNReal.ofReal (s ^ 3) := volume_cell s q s0.le
  have fin : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ, vol]; exact ENNReal.ofReal_lt_top⟩
  have uQ : MemLp u 2 (volume.restrict Q) := hu.restrict Q
  have ui : Integrable u (volume.restrict Q) := uQ.integrable one_le_two
  set ν : Measure E3 := (ENNReal.ofReal (s ^ 3))⁻¹ • volume.restrict Q with hν
  have prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, smul_apply, Measure.restrict_apply_univ, vol, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 s3).ne' ENNReal.ofReal_ne_top]
  set m : H := (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in Q, u y with hm
  have mean : ∫ y, u y ∂ν = m := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal s3.le, hm,
      Complex.coe_smul]
  have point : ∀ x, ‖u x - m‖ₑ ^ 2
      ≤ (ENNReal.ofReal (s ^ 3))⁻¹ * ∫⁻ z in Q, ‖u x - u z‖ₑ ^ 2 := by
    intro x
    have uν : Integrable u ν :=
      ui.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 s3).ne')
    have e : ∫ z, (u x - u z) ∂ν = u x - m := by
      rw [integral_sub (integrable_const _) uν, integral_const, mean, probReal_univ, one_smul]
    have h := enorm_integral_sq_le (ν := ν) (h := fun z => u x - u z)
      (aestronglyMeasurable_const.sub uν.aestronglyMeasurable)
    rw [e] at h
    refine h.trans_eq ?_
    rw [hν, lintegral_smul_measure, smul_eq_mul]
  have main : ∫⁻ x in Q, ‖u x - m‖ₑ ^ 2
      ≤ ENNReal.ofReal (24 * s ^ 2) * ∑ a, ∫⁻ x in Q, ‖G a x‖ₑ ^ 2 := by
    refine (lintegral_mono point).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 s3).ne')]
    refine (mul_le_mul_right (poincare_double um Gm (hu.locallyIntegrable one_le_two) weak s0 q)
      _).trans_eq ?_
    have c : (ENNReal.ofReal (s ^ 3))⁻¹ * ENNReal.ofReal (s ^ 3) = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 s3).ne' ENNReal.ofReal_ne_top
    rw [mul_comm (ENNReal.ofReal (24 * s ^ 2)), mul_assoc, ← mul_assoc, c, one_mul]
  -- back to real integrals
  have conv : ∀ f : E3 → H, MemLp f 2 (volume.restrict Q) →
      ENNReal.ofReal (∫ x in Q, ‖f x‖ ^ 2) = ∫⁻ x in Q, ‖f x‖ₑ ^ 2 := by
    intro f hf
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have um' : MemLp (fun x => u x - m) 2 (volume.restrict Q) := uQ.sub (memLp_const m)
  have nonneg : (0 : ℝ) ≤ 24 * s ^ 2 * ∑ a, ∫ x in Q, ‖G a x‖ ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _)
  refine (ENNReal.ofReal_le_ofReal_iff nonneg).1 ?_
  rw [conv _ um', ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _]
  simp only [fun a => conv (G a) ((hG a).restrict Q)]
  exact main

/-- Poincaré's inequality on a cube of side `s`; the constant is universal. -/
theorem poincare_weak {u : E3 → H} {G : Fin 3 → E3 → H} (hu : MemLp u 2 volume)
    (hG : ∀ a, MemLp (G a) 2 volume)
    (weak : ∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x
        = -∫ x, ((η x : ℝ) : ℂ) • G a x)
    {s : ℝ} (s0 : 0 < s) (q : E3) :
    ∫ x in cell s q, ‖u x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u y‖ ^ 2
      ≤ 24 * s ^ 2 * ∑ a, ∫ x in cell s q, ‖G a x‖ ^ 2 := by
  have um := hu.aestronglyMeasurable
  have Gm := fun a => (hG a).aestronglyMeasurable
  set u' := um.mk u with hu'
  set G' := fun a => (Gm a).mk (G a) with hG'
  have eu : u =ᵐ[volume] u' := um.ae_eq_mk
  have eG : ∀ a, G a =ᵐ[volume] G' a := fun a => (Gm a).ae_eq_mk
  have h := poincare_meas (u := u') (G := G') um.stronglyMeasurable_mk
    (fun a => (Gm a).stronglyMeasurable_mk) (hu.ae_eq eu) (fun a => (hG a).ae_eq (eG a))
    (fun a η h1 h2 => by
      have c1 : ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u' x
          = ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • u x :=
        integral_congr_ae (eu.mono fun x hx => by simp only [hx])
      have c2 : ∫ x, ((η x : ℝ) : ℂ) • G' a x = ∫ x, ((η x : ℝ) : ℂ) • G a x :=
        integral_congr_ae ((eG a).mono fun x hx => by simp only [hx])
      rw [c1, c2]
      exact weak a η h1 h2) s0 q
  have e1 : ∫ y in cell s q, u' y = ∫ y in cell s q, u y :=
    integral_congr_ae (ae_restrict_of_ae eu.symm)
  have e2 : ∫ x in cell s q, ‖u x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u y‖ ^ 2
      = ∫ x in cell s q, ‖u' x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u' y‖ ^ 2 := by
    rw [e1]
    exact integral_congr_ae ((ae_restrict_of_ae eu).mono fun x hx => by simp only [hx])
  have e3 : ∀ a, ∫ x in cell s q, ‖G a x‖ ^ 2 = ∫ x in cell s q, ‖G' a x‖ ^ 2 := fun a =>
    integral_congr_ae ((ae_restrict_of_ae (eG a)).mono fun x hx => by simp only [hx])
  rw [e2]
  simp only [e3]
  exact h

end Results.Wall.SlicesAux

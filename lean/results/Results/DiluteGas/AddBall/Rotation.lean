import Results.DiluteGas.Defs

/-! Package C15: the average over rotations. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.AddBall

/-- The orthogonal group of `E3`. -/
abbrev Rot : Type := unitary (E3 →L[ℝ] E3)

/-- Taking the adjoint is continuous. -/
instance continuousStar_end : ContinuousStar (E3 →L[ℝ] E3) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E3) (F := E3)).continuous⟩

/-- The orthogonal group is compact. -/
theorem compactSpace_rot : CompactSpace Rot := by
  refine isCompact_iff_compactSpace.mp ?_
  refine (isCompact_closedBall (0 : E3 →L[ℝ] E3) 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [mem_closedBall_zero_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact le_of_eq (Unitary.norm_map ⟨u, hu⟩ x)

/-- `(O, v) ↦ O⁻¹ v` is continuous. -/
theorem continuous_act : Continuous fun p : Rot × E3 => ((star p.1 : Rot) : E3 →L[ℝ] E3) p.2 :=
  (continuous_subtypeVal.comp (continuous_star.comp continuous_fst)).clm_apply continuous_snd

/-- A rotation preserves the norm. -/
theorem norm_act (O : Rot) (v : E3) : ‖(O : E3 →L[ℝ] E3) v‖ = ‖v‖ := Unitary.norm_map O v

/-- Rotations are transitive on spheres. -/
theorem exists_rot_eq {u v : E3} (h : ‖u‖ = ‖v‖) : ∃ R : Rot, (R : E3 →L[ℝ] E3) u = v := by
  obtain ⟨e, he⟩ : ∃ e : E3 ≃ₗᵢ[ℝ] E3, e u = v := ⟨_, Submodule.reflection_sub h⟩
  obtain ⟨R, hR⟩ : ∃ R : Rot, Unitary.linearIsometryEquiv R = e :=
    ⟨_, MulEquiv.apply_symm_apply _ e⟩
  refine ⟨R, ?_⟩
  rw [← he, ← hR]
  rfl

/-- The point `c + O⁻¹ (y - c)`. -/
def rot (c : E3) (O : Rot) (y : E3) : E3 := c + ((star O : Rot) : E3 →L[ℝ] E3) (y - c)

/-- The rotated point depends continuously on the data. -/
theorem continuous_rot (c : E3) : Continuous fun p : E3 × Rot => rot c p.2 p.1 := by
  have h1 : Continuous fun p : E3 × Rot => (p.2, p.1 - c) :=
    continuous_snd.prodMk (continuous_fst.sub continuous_const)
  have h2 := Continuous.comp (g := fun q : Rot × E3 => ((star q.1 : Rot) : E3 →L[ℝ] E3) q.2)
    (f := fun p : E3 × Rot => (p.2, p.1 - c)) continuous_act h1
  exact Continuous.add (f := fun _ => c) continuous_const h2

/-- A rotation about `c` preserves the balls about `c`. -/
theorem rot_mem {c y : E3} {r : ℝ} (O : Rot) (hy : y ∈ Metric.closedBall c r) :
    rot c O y ∈ Metric.closedBall c r := by
  rw [mem_closedBall_iff_norm] at hy ⊢
  rwa [rot, add_sub_cancel_left, norm_act]

/-- Rotations about `c` preserve integrals over balls about `c`. -/
theorem setIntegral_ball_rot (c : E3) (O : Rot) (t : ℝ) (V : E3 → ℝ) :
    ∫ y in Metric.ball c t, V (rot c O y) = ∫ y in Metric.ball c t, V y := by
  set e : E3 ≃ₗᵢ[ℝ] E3 := Unitary.linearIsometryEquiv (star O) with he
  have h1 : MeasurePreserving (fun y : E3 => c + e (y - c)) volume volume :=
    (measurePreserving_add_left volume c).comp
      (e.measurePreserving.comp (measurePreserving_sub_right volume c))
  have h2 : MeasurableEmbedding (fun y : E3 => c + e (y - c)) :=
    (((Homeomorph.subRight c).trans e.toHomeomorph).trans
      (Homeomorph.addLeft c)).measurableEmbedding
  have h3 : (fun y : E3 => c + e (y - c)) ⁻¹' Metric.ball c t = Metric.ball c t := by
    ext y
    rw [Set.mem_preimage, mem_ball_iff_norm, mem_ball_iff_norm, add_sub_cancel_left,
      e.norm_map]
  have h := h1.setIntegral_preimage_emb h2 V (Metric.ball c t)
  rw [h3] at h
  exact h

/-- A radial function with the mean value `a` over all balls about the centre is `a`. -/
theorem radial_eq {r a : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, 0 < t → t ≤ r → ∫ s in (0 : ℝ)..t, s ^ 2 * (g s - a) = 0) :
    ∀ t ∈ Set.Icc 0 r, g t = a := by
  have hc : Continuous fun s => s ^ 2 * (g s - a) := by fun_prop
  have h1 : Set.EqOn g (fun _ => a) (Set.Ioo 0 r) := by
    intro t ht
    have hd := hc.deriv_integral (fun s => s ^ 2 * (g s - a)) 0 t
    have h0 : (fun u => ∫ s in (0 : ℝ)..u, s ^ 2 * (g s - a)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact h u hu.1 hu.2.le
    rw [h0.deriv_eq, deriv_const] at hd
    have : t ^ 2 ≠ 0 := pow_ne_zero _ ht.1.ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left this)
  have h2 := h1.closure hg continuous_const
  rw [closure_Ioo hr.ne] at h2
  exact h2

/-- The integral of a radial function over a ball. -/
theorem setIntegral_ball_radial (c : E3) {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ y in Metric.ball c t, g ‖y - c‖ = 4 * Real.pi * ∫ s in (0 : ℝ)..t, s ^ 2 * g s := by
  have h1 : ∫ y in Metric.ball c t, g ‖y - c‖ = ∫ y : E3, (Set.Iio t).indicator g ‖y‖ := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_sub_right_eq_self (fun y => (Set.Iio t).indicator g ‖y‖) c]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [Set.indicator, dist_eq_norm]
  have h2 : ∫ s in Set.Ioi (0 : ℝ), s ^ (3 - 1) • (Set.Iio t).indicator g s
      = ∫ s in (0 : ℝ)..t, s ^ 2 * g s := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, smul_eq_mul]
    by_cases h1 : 0 < s <;> by_cases h2 : s < t <;> simp [h1, h2]
  rw [h1, integral_fun_norm_addHaar (volume : Measure E3) ((Set.Iio t).indicator g),
    finrank_euclideanSpace_fin, h2, Measure.real, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
    nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The cross energy of a neutral ball and exterior charges, averaged over rotations. -/
theorem exists_rotation_aux {r : ℝ} (hr : 0 < r) (c : E3) {V : E3 → ℝ} (hV : Continuous V)
    (hmean : ∀ t, 0 < t → t ≤ r →
      ∫ y in Metric.ball c t, V y = V c * (4 * Real.pi / 3 * t ^ 3)) {f : E3 → ℝ}
    (hf : Integrable f) (hs : ∀ y, f y ≠ 0 → y ∈ Metric.closedBall c r) (h0 : ∫ y, f y = 0) :
    ∃ O : E3 ≃ₗᵢ[ℝ] E3, ∫ y, V (c + O (y - c)) * f y ≤ 0 := by
  have : CompactSpace Rot := compactSpace_rot
  let _ : MeasurableSpace Rot := borel Rot
  have : BorelSpace Rot := ⟨rfl⟩
  set m : Measure Rot := Measure.haarMeasure ⊤ with hm
  have : IsProbabilityMeasure m := ⟨by
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Rot))
    simpa using h⟩
  have hVr : Continuous fun p : E3 × Rot => V (rot c p.2 p.1) := hV.comp (continuous_rot c)
  set F : E3 → ℝ := fun y => ∫ O, V (rot c O y) ∂m with hF
  have hFc : Continuous F := by
    have h := continuous_parametric_integral_of_continuous (μ := m)
      (f := fun y O => V (rot c O y)) hVr isCompact_univ
    simpa only [Measure.restrict_univ] using h
  -- `F` is radial
  have hrad : ∀ y y', ‖y - c‖ = ‖y' - c‖ → F y = F y' := by
    intro y y' h
    obtain ⟨R, hR⟩ := exists_rot_eq h.symm
    have e : ∀ O, rot c O y = rot c (R⁻¹ * O) y' := by
      intro O
      have e' : star (R⁻¹ * O) = star O * R := by
        rw [star_mul, ← Unitary.star_eq_inv, star_star]
      rw [rot, rot, e', ← hR]
      rfl
    simp only [hF, e]
    exact integral_mul_left_eq_self (μ := m) (fun O => V (rot c O y')) R⁻¹
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E3, ‖e₀‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set g : ℝ → ℝ := fun t => F (c + t • e₀) with hg
  have hgc : Continuous g := hFc.comp (by fun_prop)
  have hFg : ∀ y, F y = g ‖y - c‖ := fun y =>
    hrad _ _ (by rw [add_sub_cancel_left, norm_smul, he₀, mul_one, norm_norm])
  -- the means of `F`
  have hFm : ∀ t, 0 < t → t ≤ r →
      ∫ y in Metric.ball c t, F y = V c * (4 * Real.pi / 3 * t ^ 3) := by
    intro t ht htr
    have : IsFiniteMeasure (volume.restrict (Metric.ball c t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hi : Integrable (fun p : E3 × Rot => V (rot c p.2 p.1))
        ((volume.restrict (Metric.ball c t)).prod m) := by
      have h1 : IntegrableOn (fun p : E3 × Rot => V (rot c p.2 p.1))
          (Metric.closedBall c t ×ˢ Set.univ) (volume.prod m) :=
        hVr.continuousOn.integrableOn_compact ((isCompact_closedBall c t).prod isCompact_univ)
      have h2 := h1.mono_set (Set.prod_mono Metric.ball_subset_closedBall (subset_refl _))
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    calc ∫ y in Metric.ball c t, F y
        = ∫ O, (∫ y in Metric.ball c t, V (rot c O y)) ∂m := integral_integral_swap hi
      _ = ∫ _ : Rot, V c * (4 * Real.pi / 3 * t ^ 3) ∂m := by
          refine integral_congr_ae (.of_forall fun O => ?_)
          change ∫ y in Metric.ball c t, V (rot c O y) = _
          rw [setIntegral_ball_rot, hmean t ht htr]
      _ = V c * (4 * Real.pi / 3 * t ^ 3) := by simp
  -- so `F = V c` on the closed ball
  have hgV : ∀ t ∈ Set.Icc 0 r, g t = V c := by
    refine radial_eq hr hgc fun t ht htr => ?_
    have h1 := hFm t ht htr
    simp only [hFg] at h1
    rw [setIntegral_ball_radial c ht.le] at h1
    have i1 : IntervalIntegrable (fun s => s ^ 2 * g s) volume 0 t :=
      (by fun_prop : Continuous fun s => s ^ 2 * g s).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => s ^ 2 * V c) volume 0 t :=
      (by fun_prop : Continuous fun s => s ^ 2 * V c).intervalIntegrable _ _
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const, integral_pow]
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have h2 : ∫ s in (0 : ℝ)..t, s ^ 2 * g s = V c * t ^ 3 / 3 := by
      apply mul_left_cancel₀ hpi
      rw [h1]; ring
    rw [h2]; ring
  -- the mean of the cross term over the rotations vanishes
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hV.continuousOn
  have hi : Integrable (fun p : E3 × Rot => V (rot c p.2 p.1) * f p.1) (volume.prod m) := by
    refine Integrable.mono' ((hf.norm.const_mul M).comp_fst m)
      (hVr.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)
      (.of_forall fun p => ?_)
    rcases eq_or_ne (f p.1) 0 with h | h
    · simp [h]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ (rot_mem _ (hs _ h))) (norm_nonneg _)
  have h1 : ∫ O, (∫ y, V (rot c O y) * f y) ∂m = 0 := by
    rw [← integral_integral_swap (f := fun y O => V (rot c O y) * f y) hi]
    have e : ∀ y, ∫ O, V (rot c O y) * f y ∂m = V c * f y := by
      intro y
      rw [integral_mul_const]
      change F y * f y = V c * f y
      rcases eq_or_ne (f y) 0 with h | h
      · simp [h]
      · rw [hFg, hgV _ ⟨norm_nonneg _, mem_closedBall_iff_norm.1 (hs _ h)⟩]
    simp only [e]
    rw [integral_const_mul, h0, mul_zero]
  have h2 : Integrable (fun O => ∫ y, V (rot c O y) * f y) m := hi.integral_prod_right
  obtain ⟨O, hO⟩ := exists_le_integral h2
  rw [h1] at hO
  exact ⟨Unitary.linearIsometryEquiv (star O), hO⟩

end Results.DiluteGas.AddBall

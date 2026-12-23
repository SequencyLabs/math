module

public import NextOrder.Defs

/-!
# Real analyticity of integrals with a parameter (node X07)

* `analyticAt_param_integral`: if `K` is compact and `g` is real analytic at `a(t) x₀ + b(t)` for
  every `t ∈ K`, then `x ↦ ∫_K g(a(t) x + b(t)) w(t) dm(t)` is real analytic at `x₀`.  Proof: `g`
  has a holomorphic extension near every point (`exists_holo_ext`); on a small piece of `K` one
  differentiates under the integral in a complex variable (`analyticAt_param_local`); finitely many
  pieces cover `K`.
* `ae_ne_of_analytic`: a real analytic function on an interval that is not constant takes every
  value only on a null set.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal

namespace NextOrder.Ex

namespace Param

/-- E1: a real analytic function of one variable extends holomorphically near a point. -/
theorem exists_holo_ext {g : ℝ → ℝ} {y0 : ℝ} (hg : AnalyticAt ℝ g y0) :
    ∃ G : ℂ → ℂ, ∃ r > 0, DifferentiableOn ℂ G (ball (y0 : ℂ) r) ∧
      ∀ y : ℝ, |y - y0| < r → G y = g y := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨R, hR⟩ := hp
  have hR0 : 0 < R := hR.r_pos
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => ((p.coeff n : ℝ) : ℂ))
  have hrad : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hs
    refine q.le_radius_of_bound C fun n => ?_
    refine le_trans (le_of_eq ?_) (hC n)
    congr 1
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hq0 : 0 < q.radius := hR0.trans_le (hR.r_le.trans hrad)
  have hq := q.hasFPowerSeriesOnBall hq0
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR0
  have hr0' : 0 < (r : ℝ) := by exact_mod_cast hr0
  refine ⟨fun z => q.sum (z - y0), r, hr0', ?_, ?_⟩
  · have h1 : DifferentiableOn ℂ q.sum (Metric.eball (0 : ℂ) q.radius) := hq.differentiableOn
    refine h1.comp (by fun_prop) fun z hz => ?_
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ (hrR.le.trans (hR.r_le.trans hrad))
    rw [mem_ball, dist_eq_norm] at hz
    rw [eNorm_eq_nnNorm]; exact_mod_cast hz
  · intro y hy
    have h1 : HasSum (fun n => p n fun _ => y - y0) (g (y0 + (y - y0))) := by
      refine hR.hasSum ?_
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_trans ?_ hrR
      rw [← Real.norm_eq_abs] at hy
      rw [eNorm_eq_nnNorm]; exact_mod_cast hy
    rw [add_sub_cancel] at h1
    have h2 := (Complex.hasSum_ofReal).2 h1
    change q.sum ((y : ℂ) - y0) = _
    rw [FormalMultilinearSeries.sum, ← h2.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp [mul_comm]

/-- The local step of `analyticAt_param_integral`: on `v` the arguments of `g` stay near `y0`, where
`G` is a holomorphic extension of `g`. -/
theorem analyticAt_param_local {v : Set ℝ} (hv : MeasurableSet v) (m : Measure ℝ)
    {a b w g : ℝ → ℝ} (ha : ContinuousOn a v) (hb : ContinuousOn b v)
    (hw : IntegrableOn w v m) {x0 y0 r A : ℝ} (hr : 0 < r) (hA : 0 < A) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (y0 : ℂ) r))
    (hGg : ∀ y : ℝ, |y - y0| < r → G y = g y)
    (h1 : ∀ t ∈ v, |a t * x0 + b t - y0| < r / 4) (h2 : ∀ t ∈ v, |a t| ≤ A) :
    AnalyticAt ℝ (fun x => ∫ t in v, g (a t * x + b t) * w t ∂m) x0 ∧
      ∀ᶠ x in 𝓝 x0, IntegrableOn (fun t => g (a t * x + b t) * w t) v m := by
  set e := r / (4 * A) with he
  have he0 : 0 < e := by positivity
  have hin : ∀ t ∈ v, ∀ x : ℂ, ‖x - x0‖ < e → ‖(a t : ℂ) * x + b t - y0‖ < r / 2 := by
    intro t ht x hx
    have e1 : (a t : ℂ) * x + b t - y0 =
        (a t : ℂ) * (x - x0) + ((a t * x0 + b t - y0 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have := h1 t ht
    have h3 : |a t| * ‖x - x0‖ ≤ A * e :=
      mul_le_mul (h2 t ht) hx.le (norm_nonneg _) hA.le
    have h4 : A * e = r / 4 := by rw [he]; field_simp
    linarith
  have hsub : closedBall (y0 : ℂ) (r / 2) ⊆ ball (y0 : ℂ) r :=
    closedBall_subset_ball (by linarith)
  have hGc : ContinuousOn G (ball (y0 : ℂ) r) := hG.continuousOn
  have hG'c : ContinuousOn (deriv G) (ball (y0 : ℂ) r) :=
    (hG.deriv isOpen_ball).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (y0 : ℂ) (r / 2)).exists_bound_of_continuousOn
    (hG'c.mono hsub)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (y0 : ℂ) (r / 2)).exists_bound_of_continuousOn
    (hGc.mono hsub)
  have hmem : ∀ t ∈ v, ∀ x : ℂ, ‖x - x0‖ < e →
      (a t : ℂ) * x + b t ∈ closedBall (y0 : ℂ) (r / 2) :=
    fun t ht x hx => by rw [mem_closedBall, dist_eq_norm]; exact (hin t ht x hx).le
  have hcurve : ∀ x : ℂ, ContinuousOn (fun t => (a t : ℂ) * x + b t) v := fun x =>
    ((Complex.continuous_ofReal.comp_continuousOn ha).mul continuousOn_const).add
      (Complex.continuous_ofReal.comp_continuousOn hb)
  have hmeas : ∀ H : ℂ → ℂ, ContinuousOn H (ball (y0 : ℂ) r) → ∀ x : ℂ, ‖x - x0‖ < e →
      AEStronglyMeasurable (fun t => H ((a t : ℂ) * x + b t)) (m.restrict v) :=
    fun H hH x hx =>
      (hH.comp (hcurve x) fun t ht => hsub (hmem t ht x hx)).aestronglyMeasurable hv
  have hwC : Integrable (fun t => (w t : ℂ)) (m.restrict v) := hw.ofReal
  have hI : ∀ x : ℂ, ‖x - x0‖ < e →
      Integrable (fun t => G ((a t : ℂ) * x + b t) * w t) (m.restrict v) := by
    intro x hx
    refine hwC.bdd_mul (c := C0) (hmeas G hGc x hx) ?_
    filter_upwards [ae_restrict_mem hv] with t ht using hC0 _ (hmem t ht x hx)
  have hderiv : ∀ x : ℂ, ‖x - x0‖ < e → HasDerivAt
      (fun x : ℂ => ∫ t in v, G ((a t : ℂ) * x + b t) * w t ∂m)
      (∫ t in v, deriv G ((a t : ℂ) * x + b t) * a t * w t ∂m) x := by
    intro x hx
    have hnb : ball (x0 : ℂ) e ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact hx)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := m.restrict v)
      (F := fun (x : ℂ) t => G ((a t : ℂ) * x + b t) * w t)
      (F' := fun (x : ℂ) t => deriv G ((a t : ℂ) * x + b t) * a t * w t)
      (bound := fun t => C * A * |w t|)
      hnb ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hnb] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      exact (hmeas G hGc y hy).mul hwC.aestronglyMeasurable
    · exact hI x hx
    · exact ((hmeas _ hG'c x hx).mul (Complex.continuous_ofReal.comp_continuousOn ha
        |>.aestronglyMeasurable hv)).mul hwC.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hv] with t ht y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hc := hC _ (hmem t ht y hy)
      gcongr
      · exact (norm_nonneg _).trans hc
      · exact h2 t ht
    · exact (hw.abs).const_mul _
    · filter_upwards [ae_restrict_mem hv] with t ht y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hd : HasDerivAt G (deriv G ((a t : ℂ) * y + b t)) ((a t : ℂ) * y + b t) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds (hsub (hmem t ht y hy)))).hasDerivAt
      have hl : HasDerivAt (fun y : ℂ => (a t : ℂ) * y + b t) (a t) y := by
        simpa using ((hasDerivAt_id y).const_mul (a t : ℂ)).add_const (b t : ℂ)
      exact (hd.comp y hl).mul_const _
  have han : AnalyticAt ℂ (fun x : ℂ => ∫ t in v, G ((a t : ℂ) * x + b t) * w t ∂m) (x0 : ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ball_mem_nhds (x0 : ℂ) he0] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact (hderiv x hx).differentiableAt
  have hreal : ∀ x : ℝ, ‖(x : ℂ) - x0‖ < e → ∀ t ∈ v,
      G ((a t : ℂ) * x + b t) * w t = ((g (a t * x + b t) * w t : ℝ) : ℂ) := by
    intro x hx' t ht
    have h3 := hin t ht x hx'
    have h4 : (a t : ℂ) * x + b t = ((a t * x + b t : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [h4, hGg _ (by linarith)]
    push_cast; ring
  have hball : ∀ᶠ x : ℝ in 𝓝 x0, ‖(x : ℂ) - x0‖ < e := by
    filter_upwards [ball_mem_nhds x0 he0] with x hx
    rw [mem_ball, Real.dist_eq] at hx
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hx
  refine ⟨han.re_ofReal.congr ?_, ?_⟩
  swap
  · filter_upwards [hball] with x hx'
    refine (hI x hx').re.congr ?_
    filter_upwards [ae_restrict_mem hv] with t ht
    rw [hreal x hx' t ht]; simp
  filter_upwards [hball] with x hx'
  have : ∫ t in v, G ((a t : ℂ) * x + b t) * w t ∂m =
      ((∫ t in v, g (a t * x + b t) * w t ∂m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun hv fun t ht => hreal x hx' t ht
  rw [this, Complex.ofReal_re]

end Param

/-- X07.  Integrals of analytic functions with a parameter. -/
theorem analyticAt_param_integral {K : Set ℝ} (hK : IsCompact K) (m : Measure ℝ)
    {a b w g : ℝ → ℝ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hw : IntegrableOn w K m) {x₀ : ℝ} (hg : ∀ t ∈ K, AnalyticAt ℝ g (a t * x₀ + b t)) :
    AnalyticAt ℝ (fun x => ∫ t in K, g (a t * x + b t) * w t ∂m) x₀ := by
  suffices ∃ s, K ⊆ s ∧ s ⊆ K ∧ MeasurableSet s ∧ ∀ t ⊆ s, MeasurableSet t →
      AnalyticAt ℝ (fun x => ∫ u in t, g (a u * x + b u) * w u ∂m) x₀ by
    obtain ⟨s, h1, h2, h3, h4⟩ := this
    obtain rfl : s = K := h2.antisymm h1
    exact h4 _ subset_rfl h3
  have key : ∃ s, K ∩ K ⊆ s ∧ s ⊆ K ∧ MeasurableSet s ∧ ∀ t ⊆ s, MeasurableSet t →
      (AnalyticAt ℝ (fun x => ∫ u in t, g (a u * x + b u) * w u ∂m) x₀ ∧
        ∀ᶠ x in 𝓝 x₀, IntegrableOn (fun u => g (a u * x + b u) * w u) t m) := by
    refine hK.induction_on (p := fun s0 => ∃ s, K ∩ s0 ⊆ s ∧ s ⊆ K ∧ MeasurableSet s ∧
      ∀ t ⊆ s, MeasurableSet t →
      (AnalyticAt ℝ (fun x => ∫ u in t, g (a u * x + b u) * w u ∂m) x₀ ∧
        ∀ᶠ x in 𝓝 x₀, IntegrableOn (fun u => g (a u * x + b u) * w u) t m)) ?_ ?_ ?_ ?_
    · refine ⟨∅, by simp, by simp, MeasurableSet.empty, fun t ht _ => ?_⟩
      obtain rfl : t = ∅ := Set.subset_empty_iff.1 ht
      simp [analyticAt_const]
    · rintro s s' hs ⟨t, h1, h2⟩
      exact ⟨t, (Set.inter_subset_inter_right _ hs).trans h1, h2⟩
    · rintro s s' ⟨t, h1, h2, h3, h4⟩ ⟨t', h1', h2', h3', h4'⟩
      refine ⟨t ∪ t', ?_, Set.union_subset h2 h2', h3.union h3', fun u hu hum => ?_⟩
      · rw [Set.inter_union_distrib_left]; exact Set.union_subset_union h1 h1'
      · have e : u = (u ∩ t) ∪ (u \ t) := (Set.inter_union_sdiff u t).symm
        obtain ⟨A1, I1⟩ := h4 (u ∩ t) Set.inter_subset_right (hum.inter h3)
        obtain ⟨A2, I2⟩ := h4' (u \ t) (fun x hx => (hu hx.1).resolve_left hx.2) (hum.diff h3)
        refine ⟨(A1.add A2).congr ?_, ?_⟩
        · filter_upwards [I1, I2] with x i1 i2
          rw [Pi.add_apply, ← setIntegral_union
            (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right)
            (hum.diff h3) i1 i2, ← e]
        · filter_upwards [I1, I2] with x i1 i2
          rw [e]; exact i1.union i2
    · intro t0 ht0
      obtain ⟨G, r, hr, hG, hGg⟩ := Param.exists_holo_ext (hg t0 ht0)
      set y0 := a t0 * x₀ + b t0
      have c1 : ContinuousWithinAt (fun t => |a t * x₀ + b t - y0|) K t0 :=
        (((ha t0 ht0).mul continuousWithinAt_const).add (hb t0 ht0)).sub
          continuousWithinAt_const |>.abs
      have c2 : ContinuousWithinAt (fun t => |a t|) K t0 := (ha t0 ht0).abs
      have n1 : ∀ᶠ t in 𝓝[K] t0, |a t * x₀ + b t - y0| < r / 4 :=
        c1.eventually (Iio_mem_nhds (by simp [y0]; positivity))
      have n2 : ∀ᶠ t in 𝓝[K] t0, |a t| < |a t0| + 1 := c2.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨O, hO, hO0, hOK⟩ := mem_nhdsWithin.1 (n1.and n2)
      refine ⟨O ∩ K, ?_, O ∩ K, ?_, Set.inter_subset_right, hO.measurableSet.inter hK.measurableSet,
        fun t ht htm => ?_⟩
      · exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hO0)) self_mem_nhdsWithin
      · exact Set.inter_subset_right
      · exact Param.analyticAt_param_local htm m (ha.mono (ht.trans Set.inter_subset_right))
          (hb.mono (ht.trans Set.inter_subset_right))
          (hw.mono_set (ht.trans Set.inter_subset_right)) hr (by positivity) hG hGg
          (fun u hu => (hOK (ht hu)).1) (fun u hu => (hOK (ht hu)).2.le)
  obtain ⟨s, h1, h2, h3, h4⟩ := key
  exact ⟨s, by simpa using h1, h2, h3, fun t ht htm => (h4 t ht htm).1⟩

/-- X07.  A real analytic function on an interval that is not constant takes the value `c` only on a
null set. -/
theorem ae_ne_of_analytic {a b : ℝ} {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioo a b)) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : f x ≠ f y) (c : ℝ) :
    ∀ᵐ t, t ∈ Ioo a b → f t ≠ c := by
  have h1 : AnalyticOnNhd ℝ (fun t => f t - c) (Ioo a b) := hf.sub analyticOnNhd_const
  rcases h1.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioo with h | h
  · refine absurd ?_ hxy
    have hx' := h hx
    have hy' := h hy
    simp only [Pi.zero_apply] at hx' hy'
    linarith
  · have h2 := ae_restrict_le_codiscreteWithin (μ := volume) measurableSet_Ioo h
    rw [mem_ae_iff, ← mem_ae_iff] at h2
    have h3 : ∀ᵐ t ∂volume.restrict (Ioo a b), f t - c ≠ 0 := h2
    rw [ae_restrict_iff' measurableSet_Ioo] at h3
    filter_upwards [h3] with t ht hm he
    exact ht hm (by rw [he, sub_self])

end NextOrder.Ex

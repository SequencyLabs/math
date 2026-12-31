import Results.Wall.Defs
import D69N.Route.Newton

/-! Newton's theorem for a smooth radial density with compact support. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ContDiff
open D69N (E3)
open D69N.K8 (ballFun integrable_ballFun integral_ballFun_of_le integral_ballFun_of_ge)

noncomputable section

namespace Results.Wall.Sm

/-- A smooth radial function on `ℝ³` that vanishes outside the ball of radius `a`. -/
structure Rad (a : ℝ) (ρ : E3 → ℝ) : Prop where
  pos : 0 < a
  smooth : ContDiff ℝ ∞ ρ
  radial : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y
  zero : ∀ x, a ≤ ‖x‖ → ρ x = 0

/-- The Coulomb potential of `ρ`. -/
def pot (ρ : E3 → ℝ) (x : E3) : ℝ := ∫ y, ρ y * (1 / ‖x - y‖)

/-- The profile `r ↦ ρ(r e)`. -/
def prof (ρ : E3 → ℝ) (r : ℝ) : ℝ := ρ (r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

variable {a : ℝ} {ρ : E3 → ℝ}

/-- The norm of a multiple of the first unit vector. -/
theorem norm_axis (r : ℝ) : ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = |r| := by
  simp [norm_smul]

/-- A radial function is its profile at the norm. -/
theorem Rad.prof_norm (h : Rad a ρ) (y : E3) : prof ρ ‖y‖ = ρ y :=
  h.radial _ _ (by rw [norm_axis, abs_norm])

/-- The profile is smooth. -/
theorem Rad.prof_smooth (h : Rad a ρ) : ContDiff ℝ ∞ (prof ρ) :=
  h.smooth.comp (contDiff_id.smul contDiff_const)

/-- The profile vanishes beyond `a`. -/
theorem Rad.prof_zero (h : Rad a ρ) {r : ℝ} (hr : a ≤ |r|) : prof ρ r = 0 :=
  h.zero _ (by rwa [norm_axis])

/-- The profile has compact support. -/
theorem Rad.prof_compact (h : Rad a ρ) : HasCompactSupport (prof ρ) :=
  HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) fun r hr => h.prof_zero (by
    rcases le_total a |r| with h' | h'
    · exact h'
    · exact absurd (abs_le.1 h') hr)

/-- `ρ` itself has compact support. -/
theorem Rad.compact (h : Rad a ρ) : HasCompactSupport ρ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) a) fun x hx => h.zero x (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

/-- `ρ` is integrable. -/
theorem Rad.integrable (h : Rad a ρ) : Integrable ρ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

/-- The derivative of the profile is continuous. -/
theorem Rad.cont_deriv (h : Rad a ρ) : Continuous (deriv (prof ρ)) :=
  h.prof_smooth.continuous_deriv (by norm_num)

/-- The derivative of the profile vanishes beyond `a`. -/
theorem Rad.deriv_zero (h : Rad a ρ) {t : ℝ} (ht : a < t) : deriv (prof ρ) t = 0 := by
  have : prof ρ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact h.prof_zero (le_trans (le_of_lt hs) (le_abs_self s))
  rw [this.deriv_eq, deriv_const]

/-- The derivative of the profile is integrable. -/
theorem Rad.int_deriv (h : Rad a ρ) : Integrable (deriv (prof ρ)) :=
  h.cont_deriv.integrable_of_hasCompactSupport h.prof_compact.deriv

/-- The density as a superposition of balls. -/
theorem Rad.layer (h : Rad a ρ) (y : E3) :
    ∫ t in Ioi (0 : ℝ), (if ‖y‖ < t then -deriv (prof ρ) t else 0) = ρ y := by
  have e : (fun t => if ‖y‖ < t then -deriv (prof ρ) t else 0)
      = (Ioi ‖y‖).indicator (fun t => -deriv (prof ρ) t) := by
    funext t; simp only [indicator, mem_Ioi]
  rw [e, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (norm_nonneg y),
    integral_neg, HasCompactSupport.integral_Ioi_deriv_eq (h.prof_smooth.of_le (by norm_num))
      h.prof_compact, neg_neg, h.prof_norm]

/-- Exchange of the layers with an integral against a kernel supported on balls. -/
theorem Rad.swap (h : Rad a ρ) {k : E3 → ℝ} (hk : Measurable k)
    (hi : Integrable (fun y => if ‖y‖ < a then k y else 0)) :
    ∫ y, ρ y * k y
      = ∫ t in Ioi (0 : ℝ), -deriv (prof ρ) t * ∫ y, (if ‖y‖ < t then k y else 0) := by
  set F : E3 → ℝ → ℝ := fun y t => -deriv (prof ρ) t * (if ‖y‖ < t then k y else 0) with hF
  have hm : Measurable (Function.uncurry F) := by
    refine Measurable.mul ?_ (Measurable.ite (measurableSet_lt ?_ ?_) ?_ ?_)
    · exact (h.cont_deriv.measurable.comp measurable_snd).neg
    · exact measurable_fst.norm
    · exact measurable_snd
    · exact hk.comp measurable_fst
    · exact measurable_const
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hd : Integrable (fun t => |deriv (prof ρ) t|) (volume.restrict (Ioi (0 : ℝ))) :=
      h.int_deriv.abs.restrict
    refine (hi.norm.mul_prod hd).mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
    obtain ⟨y, t⟩ := p
    simp only [Function.uncurry, hF, norm_mul, norm_neg, Real.norm_eq_abs]
    by_cases ht : a < t
    · rw [h.deriv_zero ht]; simp
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hy : ‖y‖ < t
    · rw [ite_eq_left hy, ite_eq_left (lt_of_lt_of_le hy (not_lt.1 ht))]
    · rw [ite_eq_right hy, abs_zero]; exact abs_nonneg _
  calc ∫ y, ρ y * k y = ∫ y, ∫ t in Ioi (0 : ℝ), F y t := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only
        rw [← h.layer y, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [hF]
        split_ifs <;> ring
    _ = ∫ t in Ioi (0 : ℝ), ∫ y, F y t := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [hF]
        exact integral_const_mul _ _

/-- The total mass in layers. -/
theorem Rad.mass (h : Rad a ρ) :
    ∫ y, ρ y = ∫ t in Ioi (0 : ℝ), -deriv (prof ρ) t * (4 * Real.pi * t ^ 3 / 3) := by
  have hi : Integrable (fun y : E3 => if ‖y‖ < a then (1 : ℝ) else 0) := by
    have e : (fun y : E3 => if ‖y‖ < a then (1 : ℝ) else 0)
        = (Metric.ball (0 : E3) a).indicator (fun _ => (1 : ℝ)) := by
      funext y; simp only [indicator, mem_ball_zero_iff]
    rw [e, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (measure_ball_lt_top.ne)
  have := h.swap (k := fun _ => 1) measurable_const hi
  simp only [mul_one] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : (0 : ℝ) < t := ht
  have e : (fun y : E3 => if ‖y‖ < t then (1 : ℝ) else 0)
      = (Metric.ball (0 : E3) t).indicator 1 := by
    funext y; simp only [indicator, mem_ball_zero_iff, Pi.one_apply]
  rw [e, integral_indicator_one measurableSet_ball, Measure.real,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The potential in layers. -/
theorem Rad.pot_layer (h : Rad a ρ) (x : E3) :
    pot ρ x = ∫ t in Ioi (0 : ℝ), -deriv (prof ρ) t * ∫ y, ballFun t x y := by
  exact h.swap (k := fun y => 1 / ‖x - y‖) (by fun_prop) (integrable_ballFun a x)

/-- The amount by which the potential falls short of that of a point charge. -/
def tail (ρ : E3 → ℝ) (R : ℝ) : ℝ := ∫ t in Ioi R, prof ρ t * (4 * Real.pi * t * (t - R) / R)

/-- The integration by parts behind Newton's theorem. -/
theorem Rad.tail_eq (h : Rad a ρ) {R : ℝ} (hR : 0 < R) :
    ∫ t in Ioi R, -deriv (prof ρ) t * (2 * Real.pi / (3 * R) * ((t - R) ^ 2 * (2 * t + R)))
      = tail ρ R := by
  set D : ℝ → ℝ := fun t => 2 * Real.pi / (3 * R) * ((t - R) ^ 2 * (2 * t + R)) with hD
  have hDs : ContDiff ℝ 1 D := by rw [hD]; fun_prop
  have hDd : ∀ t, HasDerivAt D (4 * Real.pi * t * (t - R) / R) t := by
    intro t
    have h1 := ((hasDerivAt_id t).sub_const R).pow 2
    have h2 := ((hasDerivAt_id t).const_mul 2).add_const R
    refine ((h1.mul h2).const_mul (2 * Real.pi / (3 * R))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hfs : ContDiff ℝ 1 (prof ρ) := h.prof_smooth.of_le (by norm_num)
  have hfd : ∀ t, HasDerivAt (prof ρ) (deriv (prof ρ) t) t := fun t =>
    (hfs.differentiable (by norm_num) t).hasDerivAt
  have hcs : HasCompactSupport (prof ρ * D) := h.prof_compact.mul_right
  have h0 := HasCompactSupport.integral_Ioi_deriv_eq (hfs.mul hDs) hcs R
  have e : deriv (fun t => prof ρ t * D t)
      = fun t => deriv (prof ρ) t * D t + prof ρ t * (4 * Real.pi * t * (t - R) / R) := by
    funext t
    exact ((hfd t).mul (hDd t)).deriv
  have hDR : D R = 0 := by simp [hD]
  rw [e, hDR, mul_zero, neg_zero] at h0
  have i1 : Integrable fun t => deriv (prof ρ) t * D t :=
    (h.cont_deriv.mul hDs.continuous).integrable_of_hasCompactSupport
      h.prof_compact.deriv.mul_right
  have i2 : Integrable fun t => prof ρ t * (4 * Real.pi * t * (t - R) / R) :=
    (hfs.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport h.prof_compact.mul_right
  rw [integral_add i1.integrableOn i2.integrableOn] at h0
  have e2 : (fun t => -deriv (prof ρ) t * D t) = fun t => -(deriv (prof ρ) t * D t) := by
    funext t; ring
  change ∫ t in Ioi R, -deriv (prof ρ) t * D t = _
  rw [e2, integral_neg, tail]
  linarith

/-- **Newton's theorem** for a smooth radial density. -/
theorem Rad.newton (h : Rad a ρ) {x : E3} (hx : x ≠ 0) :
    pot ρ x = (∫ y, ρ y) / ‖x‖ - tail ρ ‖x‖ := by
  set R := ‖x‖ with hRdef
  have hR : 0 < R := norm_pos_iff.2 hx
  have hmi : IntegrableOn
      (fun t => -deriv (prof ρ) t * (4 * Real.pi * t ^ 3 / 3 / R)) (Ioi 0) := by
    refine Integrable.integrableOn ?_
    exact (h.cont_deriv.neg.mul (by fun_prop)).integrable_of_hasCompactSupport
      (h.prof_compact.deriv.neg.mul_right)
  have hpi : IntegrableOn (fun t => -deriv (prof ρ) t * ∫ y, ballFun t x y) (Ioi 0) := by
    have hc : ∀ t : ℝ, 0 < t → ∫ y, ballFun t x y
        = if t ≤ R then 4 * Real.pi * t ^ 3 / 3 / R
          else 2 * Real.pi * (t ^ 2 - R ^ 2 / 3) := by
      intro t ht
      split_ifs with htR
      · exact integral_ballFun_of_le hx ht htR
      · exact integral_ballFun_of_ge hx (not_le.1 htR).le
    have hg : IntegrableOn (fun t => -deriv (prof ρ) t *
        (if t ≤ R then 4 * Real.pi * t ^ 3 / 3 / R else 2 * Real.pi * (t ^ 2 - R ^ 2 / 3)))
        (Ioi 0) := by
      refine Integrable.integrableOn ?_
      have hcont : Continuous fun t : ℝ =>
          if t ≤ R then 4 * Real.pi * t ^ 3 / 3 / R else 2 * Real.pi * (t ^ 2 - R ^ 2 / 3) := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro t ht
        rw [ht]; field_simp; ring
      exact (h.cont_deriv.neg.mul hcont).integrable_of_hasCompactSupport
        (h.prof_compact.deriv.neg.mul_right)
    refine hg.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only
    rw [hc t ht]
  have key : (∫ y, ρ y) / R - pot ρ x = tail ρ R := by
    rw [h.mass, h.pot_layer, ← integral_div]
    have e1 : (fun t => -deriv (prof ρ) t * (4 * Real.pi * t ^ 3 / 3) / R)
        = fun t => -deriv (prof ρ) t * (4 * Real.pi * t ^ 3 / 3 / R) := by
      funext t; ring
    rw [e1, ← integral_sub hmi hpi, ← h.tail_eq hR]
    have e2 : ∫ t in Ioi R, -deriv (prof ρ) t *
          (2 * Real.pi / (3 * R) * ((t - R) ^ 2 * (2 * t + R)))
        = ∫ t in Ioi (0 : ℝ), (Ioi R).indicator (fun t => -deriv (prof ρ) t *
          (2 * Real.pi / (3 * R) * ((t - R) ^ 2 * (2 * t + R)))) t := by
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le]
    rw [e2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    by_cases htR : R < t
    · rw [indicator_of_mem (show t ∈ Ioi R from htR), integral_ballFun_of_ge hx htR.le, ← hRdef]
      field_simp
      ring
    · rw [indicator_of_notMem (show t ∉ Ioi R from htR),
        integral_ballFun_of_le hx ht (not_lt.1 htR), ← hRdef]
      ring
  linarith

end Results.Wall.Sm

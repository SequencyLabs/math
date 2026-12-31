import Results.Exchange.Integral.Coords
import Results.Exchange.Imports

/-! The Gaussian integrals of package B22 and the limit integrand. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology

namespace Results.Exchange.Integral

/-- The Gaussian integral in the plane. -/
theorem gauss_plane {b : ℝ} (hb : 0 < b) :
    ∫ x : V2, Real.exp (-b * ‖x‖ ^ 2) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  norm_num

/-- The first moment of the Gaussian in the plane. -/
theorem moment_plane {b : ℝ} (hb : 0 < b) :
    ∫ x : V2, ‖x‖ * Real.exp (-b * ‖x‖ ^ 2) = Real.pi * √Real.pi / (2 * (b * √b)) := by
  have h1 := integral_fun_norm_addHaar (volume : Measure V2)
    (fun r : ℝ => r * Real.exp (-b * r ^ 2))
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ V2 - 1) • (y * Real.exp (-b * y ^ 2))
      = ∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [finrank_euclideanSpace_fin, Real.rpow_two, smul_eq_mul]
    ring
  have h3 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := b) two_pos
    (by norm_num) hb
  have h4 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    have e : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h5 : b ^ (-(2 + 1) / 2 : ℝ) = (b * √b)⁻¹ := by
    have e : (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) := by norm_num
    rw [e, Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h6 : (volume : Measure V2).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_nonneg]
  rw [h1, h2, h3, h4, h5, h6, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Integrability of the Gaussian times a linear function, in two planes. -/
theorem integrable_pair {v : ℝ} (hv : 0 < v) :
    Integrable fun z : V2 × V2 =>
      Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * v)) * ‖z.1 - z.2‖ := by
  set b := (2 * v)⁻¹ with hb'
  have hb : 0 < b := by positivity
  have g0 : Integrable fun x : V2 => Real.exp (-b * ‖x‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [gauss_plane hb]; positivity
  have g1 : Integrable fun x : V2 => ‖x‖ * Real.exp (-b * ‖x‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [moment_plane hb]
    have := Real.sqrt_pos.2 hb
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have h := (g1.mul_prod g0).add (g0.mul_prod g1)
  rw [← Measure.volume_eq_prod] at h
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  have e : Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * v))
      = Real.exp (-b * ‖z.1‖ ^ 2) * Real.exp (-b * ‖z.2‖ ^ 2) := by
    rw [← Real.exp_add, hb']; congr 1; ring
  rw [e, Pi.add_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le z.1 z.2) (by positivity))
    (le_of_eq ?_)
  ring

/-- The Gaussian mean of `|ν₁ - ν₂|`. -/
theorem integral_pair {v : ℝ} (hv : 0 < v) :
    ∫ z : V2 × V2, Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * v)) * ‖z.1 - z.2‖
      = 4 * Real.pi ^ 2 * √Real.pi * (v ^ 2 * √v) := by
  set f : V2 → V2 → ℝ :=
    fun x y => Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * v)) * ‖x - y‖ with hf
  have hint : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_pair hv
  have h1 : ∫ z : V2 × V2, f z.1 z.2 = ∫ y, ∫ x, f x y := by
    rw [Measure.volume_eq_prod, integral_prod_symm (fun z : V2 × V2 => f z.1 z.2) hint]
  have h2 : ∀ y, ∫ x, f x y = ∫ u, f (u + y) y := fun y =>
    (integral_add_right_eq_self (μ := volume) (fun x => f x y) y).symm
  have hint' : Integrable (Function.uncurry fun y u : V2 => f (u + y) y)
      (volume.prod volume) := by
    have m : MeasurePreserving (fun z : V2 × V2 => (z.2 + z.1, z.1))
        (volume.prod volume) (volume.prod volume) := by
      have a1 : MeasurePreserving (fun z : V2 × V2 => (z.1, z.1 + z.2))
          (volume.prod volume) (volume.prod volume) := measurePreserving_prod_add volume volume
      have a2 := (Measure.measurePreserving_swap (μ := (volume : Measure V2))
        (ν := (volume : Measure V2))).comp a1
      have e : (fun z : V2 × V2 => (z.2 + z.1, z.1))
          = Prod.swap ∘ fun z : V2 × V2 => (z.1, z.1 + z.2) := by
        funext z; simp [add_comm]
      rw [e]; exact a2
    exact m.integrable_comp_of_integrable hint
  have h3 : ∫ y, ∫ u, f (u + y) y = ∫ u, ∫ y, f (u + y) y := integral_integral_swap hint'
  have h4 : ∀ u : V2, ∫ y, f (u + y) y
      = Real.pi * v * (‖u‖ * Real.exp (-(4 * v)⁻¹ * ‖u‖ ^ 2)) := by
    intro u
    have e : ∀ y : V2, f (u + y) y = ‖u‖ * Real.exp (-(4 * v)⁻¹ * ‖u‖ ^ 2)
        * Real.exp (-v⁻¹ * ‖y + (2 : ℝ)⁻¹ • u‖ ^ 2) := by
      intro y
      have e1 : ‖y + (2 : ℝ)⁻¹ • u‖ ^ 2 = ‖y‖ ^ 2 + inner ℝ y u + ‖u‖ ^ 2 / 4 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul]
        norm_num
        ring
      have e2 : ‖u + y‖ ^ 2 = ‖y‖ ^ 2 + 2 * inner ℝ y u + ‖u‖ ^ 2 := by
        rw [add_comm, norm_add_sq_real]
      have e3 : -(‖u + y‖ ^ 2 + ‖y‖ ^ 2) / (2 * v)
          = -(4 * v)⁻¹ * ‖u‖ ^ 2 + -v⁻¹ * ‖y + (2 : ℝ)⁻¹ • u‖ ^ 2 := by
        rw [e1, e2]; field_simp; ring
      simp only [hf, add_sub_cancel_right]
      rw [e3, Real.exp_add]; ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      integral_add_right_eq_self (μ := volume) (fun y : V2 => Real.exp (-v⁻¹ * ‖y‖ ^ 2)),
      gauss_plane (inv_pos.2 hv), div_inv_eq_mul]
    ring
  change ∫ z : V2 × V2, f z.1 z.2 = _
  rw [h1, integral_congr_ae (Eventually.of_forall h2), h3,
    integral_congr_ae (Eventually.of_forall h4), integral_const_mul,
    moment_plane (by positivity : (0 : ℝ) < (4 * v)⁻¹)]
  have h5 : √((4 * v)⁻¹) = (2 * √v)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num)]
    have : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  rw [h5]
  have := Real.sqrt_pos.2 hv
  field_simp

/-! ### The limit integrand -/

/-- `λ = min(w, 1-w)`. -/
def lam (w : ℝ) : ℝ := min w (1 - w)

/-- The limit integrand in `w, ν₁, ν₂`. -/
def gl (z : ℝ × (V2 × V2)) : ℝ :=
  Real.exp (-2 * lam z.1) / (lam z.1 * (1 - lam z.1) ^ 2)
    * (Real.exp (-(‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) / (2 * (z.1 * (1 - z.1))))
      * ‖z.2.1 - z.2.2‖)

/-- The part of the space kept for a given `d`. -/
def boxK (d : ℝ) : Set (ℝ × (V2 × V2)) :=
  {z | z.1 ∈ Set.Icc d (1 - d) ∧ ‖z.2.1‖ ≤ 1 / d ∧ ‖z.2.2‖ ≤ 1 / d ∧ d ≤ ‖z.2.1 - z.2.2‖}

/-- The box is closed. -/
theorem isClosed_boxK (d : ℝ) : IsClosed (boxK d) := by
  have h1 : IsClosed ((Prod.fst : ℝ × (V2 × V2) → ℝ) ⁻¹' Set.Icc d (1 - d)) :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {z : ℝ × (V2 × V2) | ‖z.2.1‖ ≤ 1 / d} :=
    isClosed_le (continuous_fst.comp continuous_snd).norm continuous_const
  have h3 : IsClosed {z : ℝ × (V2 × V2) | ‖z.2.2‖ ≤ 1 / d} :=
    isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const
  have h4 : IsClosed {z : ℝ × (V2 × V2) | d ≤ ‖z.2.1 - z.2.2‖} :=
    isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).norm
  exact h1.inter (h2.inter (h3.inter h4))

/-- The limit integrand is measurable. -/
theorem measurable_gl : Measurable gl := by
  unfold gl lam
  fun_prop

/-- The value of the integral over the transverse variables. -/
theorem integral_gl_fixed {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun z => gl (w, z)) ∧ ∫ z, gl (w, z) = 4 * Real.pi ^ 2 * √Real.pi *
      (Real.exp (-2 * lam w) * (lam w * √(lam w)) * √(1 - lam w)) := by
  have hv : 0 < w * (1 - w) := mul_pos hw.1 (by linarith [hw.2])
  have hl : 0 < lam w := lt_min hw.1 (by linarith [hw.2])
  have hl1 : 0 < 1 - lam w := by
    have : lam w ≤ w := min_le_left _ _
    linarith [hw.2]
  have hvl : w * (1 - w) = lam w * (1 - lam w) := by
    rcases le_total w (1 - w) with h | h
    · rw [lam, min_eq_left h]
    · rw [lam, min_eq_right h]; ring
  refine ⟨?_, ?_⟩
  · unfold gl
    exact (integrable_pair hv).const_mul (Real.exp (-2 * lam w) / (lam w * (1 - lam w) ^ 2))
  simp only [gl]
  rw [integral_const_mul, integral_pair hv, hvl, Real.sqrt_mul hl.le]
  have h1 : √(1 - lam w) * √(1 - lam w) = 1 - lam w := Real.mul_self_sqrt hl1.le
  field_simp

/-- The limit integrand is nonnegative. -/
theorem gl_nonneg {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (z : V2 × V2) : 0 ≤ gl (w, z) := by
  have hl : 0 < lam w := lt_min hw.1 (by linarith [hw.2])
  unfold gl
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le (mul_nonneg hl.le (sq_nonneg _)))
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- The whole strip `0 < w < 1`. -/
def strip : Set (ℝ × (V2 × V2)) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ

/-- The weight left after the transverse integration is continuous. -/
theorem continuous_weight : Continuous fun w : ℝ =>
    4 * Real.pi ^ 2 * √Real.pi * (Real.exp (-2 * lam w) * (lam w * √(lam w)) * √(1 - lam w)) := by
  unfold lam
  fun_prop

/-- The limit integrand is integrable. -/
theorem integrable_strip : Integrable (strip.indicator gl) := by
  have hm : AEStronglyMeasurable (strip.indicator gl) (volume.prod volume) :=
    (measurable_gl.indicator (measurableSet_Ioo.prod MeasurableSet.univ)).aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff hm]
  have hs : ∀ w : ℝ, (fun z => strip.indicator gl (w, z))
      = if w ∈ Set.Ioo (0 : ℝ) 1 then fun z => gl (w, z) else fun _ => 0 := by
    intro w
    funext z
    by_cases h : w ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left h, Set.indicator_of_mem (show (w, z) ∈ strip from ⟨h, Set.mem_univ _⟩)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show (w, z) ∉ strip from fun c => h c.1)]
  constructor
  · refine Eventually.of_forall fun w => ?_
    rw [hs w]
    split_ifs with h
    · exact (integral_gl_fixed h).1
    · exact integrable_zero _ _ _
  · have e : (fun w => ∫ z, ‖strip.indicator gl (w, z)‖)
        = (Set.Ioo (0 : ℝ) 1).indicator fun w => 4 * Real.pi ^ 2 * √Real.pi *
          (Real.exp (-2 * lam w) * (lam w * √(lam w)) * √(1 - lam w)) := by
      funext w
      have := hs w
      by_cases h : w ∈ Set.Ioo (0 : ℝ) 1
      · rw [ite_eq_left h] at this
        rw [Set.indicator_of_mem h, ← (integral_gl_fixed h).2]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        have e1 : strip.indicator gl (w, z) = gl (w, z) := congrFun this z
        change ‖strip.indicator gl (w, z)‖ = gl (w, z)
        rw [e1]
        exact Real.norm_of_nonneg (gl_nonneg h z)
      · rw [ite_eq_right h] at this
        rw [Set.indicator_of_notMem h]
        simp [congrFun this]
    rw [e, integrable_indicator_iff measurableSet_Ioo]
    exact continuous_weight.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- The integral over the whole strip. -/
theorem integral_strip : ∫ z, strip.indicator gl z = 4 * Real.pi ^ 2 * √Real.pi *
    ∫ w in (0 : ℝ)..1, Real.exp (-2 * lam w) * (lam w * √(lam w)) * √(1 - lam w) := by
  have h := integrable_strip
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Set.Ioo (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hw]
    rw [← (integral_gl_fixed hw).2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact Set.indicator_of_mem (show (w, z) ∈ strip from ⟨hw, Set.mem_univ _⟩) _
  · simp only [Set.indicator_of_notMem hw]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    exact Set.indicator_of_notMem (show (w, z) ∉ strip from fun c => hw c.1) _

/-- As `d → 0` the box fills the strip. -/
theorem tendsto_box : Tendsto (fun d => ∫ z, (boxK d).indicator gl z) (𝓝[>] 0)
    (𝓝 (∫ z, strip.indicator gl z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => strip.indicator gl z)
    (Eventually.of_forall fun d =>
      (measurable_gl.indicator (isClosed_boxK d).measurableSet).aestronglyMeasurable)
    ?_ integrable_strip (Eventually.of_forall fun z => ?_)
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    refine Eventually.of_forall fun z => ?_
    by_cases h : z ∈ boxK d
    · have h1 : z ∈ strip :=
        ⟨⟨lt_of_lt_of_le hd h.1.1, lt_of_le_of_lt h.1.2 (by linarith)⟩, Set.mem_univ _⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h1]
      exact (Real.norm_of_nonneg (gl_nonneg h1.1 z.2)).le
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact Set.indicator_nonneg (s := strip) (f := gl)
        (fun y (hy : y ∈ strip) => gl_nonneg hy.1 y.2) z
  · by_cases h : z ∈ strip
    · rw [Set.indicator_of_mem h]
      by_cases hz : z.2.1 = z.2.2
      · have h0 : gl z = 0 := by
          simp [gl, hz]
        rw [h0]
        refine tendsto_const_nhds.congr fun d => ?_
        by_cases hb : z ∈ boxK d
        · rw [Set.indicator_of_mem hb, h0]
        · rw [Set.indicator_of_notMem hb]
      · refine tendsto_const_nhds.congr' ?_
        have hn : 0 < ‖z.2.1 - z.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
        have small : ∀ c : ℝ, 0 < c → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < c := fun c hc =>
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
        have big : ∀ x : ℝ, 0 ≤ x → ∀ᶠ d in 𝓝[>] (0 : ℝ), x ≤ 1 / d := by
          intro x hx
          filter_upwards [small (1 / (x + 1)) (by positivity), self_mem_nhdsWithin]
            with d h1 (h2 : 0 < d)
          rw [le_div_iff₀ h2]
          rw [lt_div_iff₀ (by positivity)] at h1
          nlinarith
        filter_upwards [small _ h.1.1, small (1 - z.1) (by linarith [h.1.2]), small _ hn,
          big _ (norm_nonneg z.2.1), big _ (norm_nonneg z.2.2)] with d h1 h2 h3 h4 h5
        have hb : z ∈ boxK d := ⟨⟨h1.le, by linarith⟩, h4, h5, h3.le⟩
        rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      have hb : z ∉ boxK d := fun c => h
        ⟨⟨lt_of_lt_of_le hd c.1.1, lt_of_le_of_lt c.1.2 (by linarith)⟩, Set.mem_univ _⟩
      rw [Set.indicator_of_notMem hb]

end Results.Exchange.Integral

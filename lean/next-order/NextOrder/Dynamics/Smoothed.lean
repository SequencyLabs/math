module

public import NextOrder.Dynamics.Fibre
public import NextOrder.Profile.Kernel
public import NextOrder.Stub.D1

/-!
# The functional with smoothed Bernoulli functions (node E4)

`J_h^κ(V) = ½ { -∫ n₀ V² dx + (2π)^{-d} ∫_𝒵 ω² 𝖡₂^κ(α_h - V̄/ω) dσ }`, (4.14), where
`𝖡^κ(x) = ∫ 𝖡(x - ε/ω) κ(ε) dε` is `bernS 𝖡 κ ω x`.  A general kernel (`Mollifier k`) is used; the
interface has `k = kscale κ η`, `0 < η`.

* The functions `𝖡₁^κ`, `𝖡₂^κ`: bounds, `|𝖡₂^κ - 𝖡₂| ≤ ω⁻¹ ∫|ε|κ`, `(𝖡₂^κ)' = 2𝖡₁^κ`
  (`hasDerivAt_bernS_bern2`), the Lipschitz constant `½ω∫|κ'|` of `𝖡₁^κ`, and the concavity of
  `y ↦ -y² + ω² 𝖡₂^κ(α - y/ω)`.  No Fourier series is used.
* `functionalJS_sub_le` (4.15), `exists_max_functionalJS`, `functionalJS_bounds`: the functional is
  close to `J_h`, and its supremum is attained.
* `resid_eq_zero`: the Euler–Lagrange equation
  `n₀V + (2π)^{-d} ∫ 1_𝒵 ω 𝖡₁^κ(α_h - V̄/ω) δ(H) dp = 0` at a maximiser.  The derivative of `J_h^κ`
  contains the orbit mean `Ū` of the direction `U`; it can be replaced by `U`, because
  `ω 𝖡₁^κ(α_h - V̄/ω)` is constant along the orbits (`integral_elCoeff_orbitMean`).
* `resid_lipschitz`: in the periodic case the left side is Lipschitz continuous in `V`, uniformly in
  `h`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder

open Kinetic (Pos)

/-! ### Kernels -/

namespace Mollifier

variable {κ : ℝ → ℝ}

theorem integrable (h : Mollifier κ) : Integrable κ :=
  .of_integral_ne_zero (by rw [h.mass]; exact one_ne_zero)

theorem kscale (h : Mollifier κ) {η : ℝ} (hη : 0 < η) : Mollifier (kscale κ η) where
  smooth := contDiff_const.mul (h.smooth.comp (contDiff_id.div_const η))
  nonneg x := mul_nonneg (inv_nonneg.2 hη.le) (h.nonneg _)
  mass := (integral_kscale κ hη).trans h.mass
  moment := by
    refine (h.moment.comp_div hη.ne').congr (Eventually.of_forall fun x => ?_)
    simp only [NextOrder.kscale, abs_div, abs_of_pos hη]
    field_simp
  deriv_int := by
    have e : deriv (NextOrder.kscale κ η) = fun x => η⁻¹ * (η⁻¹ * deriv κ (x / η)) := by
      ext x
      have h1 : HasDerivAt κ (deriv κ (x / η)) (x / η) :=
        (h.smooth.differentiable one_ne_zero _).hasDerivAt
      have h2 := ((h1.comp x ((hasDerivAt_id x).div_const η)).const_mul η⁻¹).deriv
      refine Eq.trans h2 ?_
      ring
    rw [e]
    exact ((h.deriv_int.comp_div hη.ne').const_mul _).const_mul _

theorem moment_kscale (κ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ x, |x| * NextOrder.kscale κ η x = η * ∫ x, |x| * κ x := by
  have h1 := Measure.integral_comp_div (fun s => |s| * κ s) η
  rw [abs_of_pos hη, smul_eq_mul] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NextOrder.kscale, abs_div, abs_of_pos hη]
  field_simp

theorem moment_nonneg (h : Mollifier κ) : 0 ≤ ∫ x, |x| * κ x :=
  integral_nonneg fun x => mul_nonneg (abs_nonneg x) (h.nonneg x)

/-- The modulus of continuity in `L¹`: `∫ |κ(s) - κ(s-a)| ds ≤ |a| ∫ |κ'|`. -/
theorem integral_abs_sub_le (h : Mollifier κ) (a : ℝ) :
    ∫ s, |κ s - κ (s - a)| ≤ |a| * ∫ s, |deriv κ s| := by
  have hc : Continuous (deriv κ) := h.smooth.continuous_deriv le_rfl
  have hk : Continuous κ := h.smooth.continuous
  have e1 : ∀ s, κ s - κ (s - a) = ∫ t in (0 : ℝ)..1, a * deriv κ (s - a + t * a) := fun s => by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t => κ (s - a + t * a)) (a * deriv κ (s - a + t * a)) t :=
      fun t => by
        have h2 : HasDerivAt κ (deriv κ (s - a + t * a)) (s - a + t * a) :=
          (h.smooth.differentiable one_ne_zero _).hasDerivAt
        have h3 : HasDerivAt (fun t : ℝ => s - a + t * a) a t := by
          simpa using ((hasDerivAt_id t).mul_const a).const_add (s - a)
        convert! h2.comp t h3 using 1
        exact mul_comm _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have h1 : ∫⁻ s, ‖κ s - κ (s - a)‖ₑ ≤ ‖a‖ₑ * ∫⁻ s, ‖deriv κ s‖ₑ := by
    calc _ ≤ ∫⁻ s, ∫⁻ t in Ioc (0 : ℝ) 1, ‖a * deriv κ (s - a + t * a)‖ₑ := by
          refine lintegral_mono fun s => ?_
          rw [e1, intervalIntegral.integral_of_le zero_le_one]
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ s, ‖a * deriv κ (s - a + t * a)‖ₑ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          simp only [Function.uncurry_def]
          fun_prop
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖a‖ₑ * ∫⁻ s, ‖deriv κ s‖ₑ := by
          refine lintegral_congr fun t => ?_
          have e2 : ∀ s, ‖a * deriv κ (s - a + t * a)‖ₑ =
              ‖a‖ₑ * ‖deriv κ (s + (t * a - a))‖ₑ := fun s => by
            rw [eNorm_mul]; congr 3; ring_nf
          simp only [e2]
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_add_right_eq_self (fun s => ‖deriv κ s‖ₑ)]
      _ = _ := by simp
  have h2 : Integrable fun s => κ s - κ (s - a) := h.integrable.sub (h.integrable.comp_sub_right a)
  have h3 : ∀ f : ℝ → ℝ, Integrable f → ∫ s, |f s| = (∫⁻ s, ‖f s‖ₑ).toReal := fun f hf => by
    have := integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable
    simpa using this
  rw [h3 _ h2, h3 _ h.deriv_int]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h.deriv_int.2.ne) h1).trans_eq ?_
  rw [ENNReal.toReal_mul]
  simp

end Mollifier

namespace Dyn

/-! ### The smoothed Bernoulli functions -/

theorem measurable_bern1 : Measurable bern1 := by
  unfold bern1
  exact measurable_fract.sub_const _

theorem abs_bern1_le (x : ℝ) : |bern1 x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  exact abs_le.2 ⟨by unfold bern1; linarith, by unfold bern1; linarith⟩

/-- `𝖡₂' = 2𝖡₁` outside the integers. -/
theorem hasDerivAt_bern2 {x : ℝ} (hx : ∀ n : ℤ, (n : ℝ) ≠ x) :
    HasDerivAt bern2 (2 * bern1 x) x := by
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx _)
  have h2 := Int.lt_floor_add_one x
  have h3 : bern2 =ᶠ[𝓝 x] fun y => (y - ⌊x⌋) ^ 2 - (y - ⌊x⌋) + 1 / 6 := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    have e : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    rw [bern2, Int.fract, e]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h3
  have h4 : HasDerivAt (fun y : ℝ => y - ⌊x⌋) 1 x := (hasDerivAt_id x).sub_const _
  convert! ((h4.pow 2).sub h4).add_const (1 / 6) using 1
  rw [bern1, Int.fract]
  push_cast
  ring

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {V V' U : Pos d → ℝ} {k : ℝ → ℝ}

theorem integrable_bern (hk : Mollifier k) {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ}
    (hC : ∀ x, |B x| ≤ C) (w x : ℝ) : Integrable fun ε => B (x - ε / w) * k ε :=
  hk.integrable.bdd_mul (c := C) (hB.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun ε => hC _)

theorem measurable_bernS {B : ℝ → ℝ} (hB : Measurable B) (hk : Mollifier k) :
    Measurable fun q : ℝ × ℝ => bernS B k q.1 q.2 := by
  have hkm := hk.smooth.continuous.measurable
  refine (StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))
    (f := fun (q : ℝ × ℝ) ε => B (q.2 - ε / q.1) * k ε) ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  simp only [Function.uncurry_def]
  exact (hB.comp (by fun_prop)).mul (by fun_prop)

/-- The mass of the kernel is `1`. -/
theorem integral_const_mul_kernel (hk : Mollifier k) (c : ℝ) : ∫ ε, c * k ε = c := by
  rw [integral_const_mul, hk.mass, mul_one]

theorem abs_bernS_bern1_le (hk : Mollifier k) (w x : ℝ) : |bernS bern1 k w x| ≤ 1 / 2 := by
  rw [← integral_const_mul_kernel hk (1 / 2)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hk.integrable.const_mul _)
    (Eventually.of_forall fun ε => ?_))
  simp only [abs_mul, abs_of_nonneg (hk.nonneg ε)]
  exact mul_le_mul_of_nonneg_right (abs_bern1_le _) (hk.nonneg ε)

theorem bernS_bern2_le (hk : Mollifier k) (w x : ℝ) : bernS bern2 k w x ≤ 1 / 6 := by
  rw [← integral_const_mul_kernel hk (1 / 6)]
  exact integral_mono (integrable_bern hk measurable_bern2 abs_bern2_le w x)
    (hk.integrable.const_mul _) fun ε => mul_le_mul_of_nonneg_right (bern2_le _) (hk.nonneg ε)

theorem le_bernS_bern2 (hk : Mollifier k) (w x : ℝ) : -(1 / 12) ≤ bernS bern2 k w x := by
  rw [← integral_const_mul_kernel hk (-(1 / 12))]
  exact integral_mono (hk.integrable.const_mul _)
    (integrable_bern hk measurable_bern2 abs_bern2_le w x)
    fun ε => mul_le_mul_of_nonneg_right (le_bern2 _) (hk.nonneg ε)

theorem abs_bernS_bern2_le (hk : Mollifier k) (w x : ℝ) : |bernS bern2 k w x| ≤ 1 / 6 :=
  abs_le.2 ⟨by linarith [le_bernS_bern2 hk w x], bernS_bern2_le hk w x⟩

/-- `|𝖡₂^κ - 𝖡₂| ≤ w⁻¹ ∫ |ε| κ`. -/
theorem abs_bernS_bern2_sub_bern2_le (hk : Mollifier k) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |bernS bern2 k w x - bern2 x| ≤ w⁻¹ * ∫ ε, |ε| * k ε := by
  have h1 := integrable_bern hk measurable_bern2 abs_bern2_le w x
  have h2 : bernS bern2 k w x - bern2 x = ∫ ε, (bern2 (x - ε / w) - bern2 x) * k ε := by
    simp only [sub_mul]
    rw [integral_sub h1 (hk.integrable.const_mul _), integral_const_mul_kernel hk]
    rfl
  rw [h2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hk.moment.const_mul _)
    (Eventually.of_forall fun ε => ?_))
  have h3 := abs_bern2_sub_le (x - ε / w) x
  rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hw] at h3
  simp only [abs_mul, abs_of_nonneg (hk.nonneg ε)]
  calc _ ≤ |ε| / w * k ε := mul_le_mul_of_nonneg_right h3 (hk.nonneg ε)
    _ = _ := by ring

/-- `𝖡₂^κ` is Lipschitz continuous with the constant `1`. -/
theorem abs_bernS_bern2_sub_le (hk : Mollifier k) (w x y : ℝ) :
    |bernS bern2 k w x - bernS bern2 k w y| ≤ |x - y| := by
  have h1 := integrable_bern hk measurable_bern2 abs_bern2_le w x
  have h2 := integrable_bern hk measurable_bern2 abs_bern2_le w y
  rw [bernS, bernS, ← integral_sub h1 h2, ← integral_const_mul_kernel hk |x - y|]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hk.integrable.const_mul _)
    (Eventually.of_forall fun ε => ?_))
  have h3 := abs_bern2_sub_le (x - ε / w) (y - ε / w)
  rw [sub_sub_sub_cancel_right] at h3
  simp only [← sub_mul, abs_mul, abs_of_nonneg (hk.nonneg ε)]
  exact mul_le_mul_of_nonneg_right h3 (hk.nonneg ε)

/-- `(𝖡₂^κ)' = 2𝖡₁^κ`. -/
theorem hasDerivAt_bernS_bern2 (hk : Mollifier k) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (bernS bern2 k w) (2 * bernS bern1 k w x) x := by
  have hkc := hk.smooth.continuous
  have h1 : ∀ᵐ ε : ℝ, ∀ n : ℤ, (n : ℝ) ≠ x - ε / w := by
    refine ae_all_iff.2 fun n => ?_
    have h2 : ∀ᵐ ε : ℝ, ε ≠ w * (x - n) := by simp [ae_iff, measure_singleton]
    filter_upwards [h2] with ε hε h3
    refine hε ?_
    rw [h3]; field_simp; ring
  have h2 := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure ℝ)) (x₀ := x)
    (F := fun y ε => bern2 (y - ε / w) * k ε) (F' := fun ε => 2 * (bern1 (x - ε / w) * k ε))
    (bound := k) (s := univ) univ_mem
    (Eventually.of_forall fun y =>
      (integrable_bern hk measurable_bern2 abs_bern2_le w y).aestronglyMeasurable)
    (integrable_bern hk measurable_bern2 abs_bern2_le w x)
    ((integrable_bern hk measurable_bern1 abs_bern1_le w x).const_mul 2).aestronglyMeasurable
    (Eventually.of_forall fun ε => ?_) hk.integrable ?_).2
  · rw [integral_const_mul] at h2; exact h2
  · refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    have h3 := abs_bern2_sub_le (y - ε / w) (y' - ε / w)
    rw [sub_sub_sub_cancel_right] at h3
    simp only [Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs, abs_of_nonneg (hk.nonneg ε)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (hk.nonneg ε)
  · filter_upwards [h1] with ε hε
    have h3 : HasDerivAt (fun y => y - ε / w) 1 x := (hasDerivAt_id x).sub_const _
    have h4 := ((hasDerivAt_bern2 hε).comp x h3).mul_const (k ε)
    convert! h4 using 1
    ring

/-- `𝖡₁^κ` is Lipschitz continuous with the constant `½ w ∫ |κ'|`. -/
theorem abs_bernS_bern1_sub_le (hk : Mollifier k) {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |bernS bern1 k w x - bernS bern1 k w y| ≤ w * |x - y| * (1 / 2 * ∫ ε, |deriv k ε|) := by
  set a := w * (x - y) with ha
  have h1 := integrable_bern hk measurable_bern1 abs_bern1_le w x
  have h2 := integrable_bern hk measurable_bern1 abs_bern1_le w y
  have e1 : ∀ ε, bern1 (y - (ε - a) / w) * k (ε - a) = bern1 (x - ε / w) * k (ε - a) := fun ε => by
    congr 2; rw [ha]; field_simp; ring
  have h3 : bernS bern1 k w y = ∫ ε, bern1 (x - ε / w) * k (ε - a) := by
    rw [bernS, ← integral_sub_right_eq_self _ a]
    exact integral_congr_ae (Eventually.of_forall e1)
  have h4 : Integrable fun ε => bern1 (x - ε / w) * k (ε - a) :=
    (h2.comp_sub_right a).congr (Eventually.of_forall e1)
  have h5 : Integrable fun ε => |k ε - k (ε - a)| :=
    (hk.integrable.sub (hk.integrable.comp_sub_right a)).abs
  rw [h3, bernS, ← integral_sub h1 h4]
  calc _ ≤ ∫ ε, |bern1 (x - ε / w) * k ε - bern1 (x - ε / w) * k (ε - a)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ε, 1 / 2 * |k ε - k (ε - a)| := by
        refine integral_mono (h1.sub h4).abs (h5.const_mul _) fun ε => ?_
        simp only [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_bern1_le _) (abs_nonneg _)
    _ ≤ 1 / 2 * (|a| * ∫ ε, |deriv k ε|) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hk.integral_abs_sub_le a) (by norm_num)
    _ = _ := by rw [ha, abs_mul, abs_of_pos hw]; ring

/-- `y ↦ -y² + w² 𝖡₂^κ(α - y/w)` is concave: a mean of concave functions. -/
theorem concaveOn_bernS_bern2 (hk : Mollifier k) (α : ℝ) {w : ℝ} (hw : 0 < w) :
    ConcaveOn ℝ univ fun y : ℝ => -y ^ 2 + w ^ 2 * bernS bern2 k w (α - y / w) := by
  have hi : ∀ y, Integrable fun ε =>
      (-y ^ 2 + w ^ 2 * bern2 (α - ε / w - y / w)) * k ε := fun y => by
    have h1 := (integrable_bern hk measurable_bern2 abs_bern2_le w (α - y / w)).const_mul (w ^ 2)
    refine ((hk.integrable.const_mul (-y ^ 2)).add h1).congr (Eventually.of_forall fun ε => ?_)
    simp only [Pi.add_apply]
    rw [show α - y / w - ε / w = α - ε / w - y / w by ring]
    ring
  have e : ∀ y, -y ^ 2 + w ^ 2 * bernS bern2 k w (α - y / w) =
      ∫ ε, (-y ^ 2 + w ^ 2 * bern2 (α - ε / w - y / w)) * k ε := fun y => by
    have h1 := (integrable_bern hk measurable_bern2 abs_bern2_le w (α - y / w)).const_mul (w ^ 2)
    rw [bernS, ← integral_const_mul]
    nth_rewrite 1 [← integral_const_mul_kernel hk (-y ^ 2)]
    rw [← integral_add (hk.integrable.const_mul _) h1]
    refine integral_congr_ae (Eventually.of_forall fun ε => ?_)
    simp only
    rw [show α - y / w - ε / w = α - ε / w - y / w by ring]
    ring
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  simp only [e, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi y).const_mul a) ((hi y').const_mul b)]
  refine integral_mono (((hi y).const_mul a).add ((hi y').const_mul b)) (hi _) fun ε => ?_
  have h1 := (concaveOn_bern2 (α - ε / w) w hw).2 (mem_univ y) (mem_univ y') ha hb hab
  simp only [smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (hk.nonneg ε)
  calc _ = (a * (-y ^ 2 + w ^ 2 * bern2 (α - ε / w - y / w)) +
        b * (-y' ^ 2 + w ^ 2 * bern2 (α - ε / w - y' / w))) * k ε := by ring
    _ ≤ _ := h2

/-! ### The functional: measurability, concavity, bounds -/

/-- The integrand `ω² 𝖡₂^κ(α_h - V̄/ω)`. -/
noncomputable def phaseTermS (W : Pos d → ℝ) (k : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (z : Phase d) :
    ℝ := frequency W z ^ 2 *
  bernS bern2 k (frequency W z) (phase W h z - orbitMean W V z / frequency W z)

theorem functionalJS_eq (g : Geom) (W : Pos d → ℝ) (k : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) :
    functionalJS g W k h V =
      1 / 2 * (-quadTerm g W V + cPi d * ∫ z, phaseTermS W k h V z ∂orbMeas g W) := rfl

theorem aemeasurable_phaseArg (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) (h : ℝ) :
    AEMeasurable (fun z => phase W h z - orbitMean W V z / frequency W z) (orbMeas g W) :=
  (aemeasurable_phase hd hS.pot h).sub
    ((memLp_orbitMean hd hS hV).aestronglyMeasurable.aemeasurable.div
      (aemeasurable_frequency hS.pot))

theorem aemeasurable_bernS (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (hV : IsTrial g W V)
    (h : ℝ) {B : ℝ → ℝ} (hB : Measurable B) : AEMeasurable (fun z => bernS B k (frequency W z)
      (phase W h z - orbitMean W V z / frequency W z)) (orbMeas g W) :=
  (measurable_bernS hB hk).comp_aemeasurable
    ((aemeasurable_frequency hS.pot).prodMk (aemeasurable_phaseArg hd hS hV h))

theorem integrable_phaseTermS (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k)
    (hV : IsTrial g W V) (h : ℝ) : Integrable (phaseTermS W k h V) (orbMeas g W) := by
  have hω := aemeasurable_frequency (g := g) hS.pot
  have hm : AEMeasurable (phaseTermS W k h V) (orbMeas g W) :=
    (hω.pow_const 2).mul (aemeasurable_bernS hd hS hk hV h measurable_bern2)
  refine ((integrable_sq (memLp_frequency hS)).mul_const (1 / 6)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, phaseTermS, abs_mul, abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact abs_bernS_bern2_le hk _ _

/-- `J_h^κ(V)` depends only on the class of `V`. -/
theorem functionalJS_congr_ae (hd : 0 < d) (hS : Setting g W) (k : ℝ → ℝ) (h : ℝ)
    (hV : IsTrial g W V) (hV' : IsTrial g W V') (he : V =ᵐ[volume.restrict (g.cell d)] V') :
    functionalJS g W k h V = functionalJS g W k h V' := by
  have h1 : V =ᵐ[volume] V' := ae_eq_of_ae_cell hS hV hV' he
  have h2 : quadTerm g W V = quadTerm g W V' := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  have h3 : phaseTermS W k h V =ᵐ[orbMeas g W] phaseTermS W k h V' := by
    filter_upwards [ae_orbMeas hS.pot (orbitMean_ae_eq hd hS.pot g h1)] with z hz
    simp only [phaseTermS, hz]
  rw [functionalJS_eq, functionalJS_eq, h2, integral_congr_ae h3]

theorem functionalJS_concave (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hV' : IsTrial g W V') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * functionalJS g W k h V + b * functionalJS g W k h V' ≤
      functionalJS g W k h (fun x => a * V x + b * V' x) := by
  set U : Pos d → ℝ := fun x => a * V x + b * V' x with hU
  set D : Pos d → ℝ := fun x => 1 * V x + (-1) * V' x with hD
  have tU : IsTrial g W U := isTrial_lin hV hV' a b
  have tD : IsTrial g W D := isTrial_lin hV hV' 1 (-1)
  have m1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have m2 : MemLp V' 2 (trialMeas g W) := hV'.memLp
  have n1 := memLp_orbitMean hd hS hV
  have n2 := memLp_orbitMean hd hS hV'
  -- the quadratic forms
  have q1 : quadTerm g W U = a * quadTerm g W V + b * quadTerm g W V' -
      a * b * quadTerm g W D := by
    simp only [quadTerm_eq hd hS.pot]
    have e : ∀ x, D x = V x - V' x := fun x => by simp only [hD]; ring
    simp only [e]
    exact integral_convex_sq m1 m2 hab
  have q2 : ∫ z, orbitMean W U z ^ 2 ∂orbMeas g W =
      a * ∫ z, orbitMean W V z ^ 2 ∂orbMeas g W + b * ∫ z, orbitMean W V' z ^ 2 ∂orbMeas g W -
        a * b * ∫ z, orbitMean W D z ^ 2 ∂orbMeas g W := by
    have e1 : ∫ z, orbitMean W U z ^ 2 ∂orbMeas g W =
        ∫ z, (a * orbitMean W V z + b * orbitMean W V' z) ^ 2 ∂orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' a b)] with z hz
      rw [hz]
    have e2 : ∫ z, orbitMean W D z ^ 2 ∂orbMeas g W =
        ∫ z, (orbitMean W V z - orbitMean W V' z) ^ 2 ∂orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' 1 (-1))] with z hz
      rw [hz]; ring
    rw [e1, e2]
    exact integral_convex_sq n1 n2 hab
  -- the concave part
  have hint : ∀ {V}, IsTrial g W V →
      Integrable (fun z => -orbitMean W V z ^ 2 + phaseTermS W k h V z) (orbMeas g W) := fun hV =>
    (integrable_sq (memLp_orbitMean hd hS hV)).neg.add (integrable_phaseTermS hd hS hk hV h)
  have hsplit : ∀ {V}, IsTrial g W V →
      ∫ z, (-orbitMean W V z ^ 2 + phaseTermS W k h V z) ∂orbMeas g W =
        -∫ z, orbitMean W V z ^ 2 ∂orbMeas g W + ∫ z, phaseTermS W k h V z ∂orbMeas g W :=
    fun hV => by
      have i1 : Integrable (fun z => -orbitMean W _ z ^ 2) (orbMeas g W) :=
        (integrable_sq (memLp_orbitMean hd hS hV)).neg
      rw [integral_add i1 (integrable_phaseTermS hd hS hk hV h), integral_neg]
  have q3 : a * ∫ z, (-orbitMean W V z ^ 2 + phaseTermS W k h V z) ∂orbMeas g W +
      b * ∫ z, (-orbitMean W V' z ^ 2 + phaseTermS W k h V' z) ∂orbMeas g W ≤
        ∫ z, (-orbitMean W U z ^ 2 + phaseTermS W k h U z) ∂orbMeas g W := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hV).const_mul a) ((hint hV').const_mul b)]
    refine integral_mono_ae (((hint hV).const_mul a).add ((hint hV').const_mul b)) (hint tU) ?_
    filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' a b),
      ae_mem_closedPts hS.pot] with z hz hzc
    have h1 := (concaveOn_bernS_bern2 hk (phase W h z) (frequency_pos hS.pot hzc)).2
      (mem_univ (orbitMean W V z)) (mem_univ (orbitMean W V' z)) ha hb hab
    simp only [smul_eq_mul] at h1
    have hz' : orbitMean W U z = a * orbitMean W V z + b * orbitMean W V' z := hz
    simp only [phaseTermS, hz']
    exact h1
  rw [hsplit hV, hsplit hV', hsplit tU] at q3
  have q4 := integral_orbitMean_sq_le hd hS tD
  have hc := cPi_pos d
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  simp only [functionalJS_eq]
  rw [q1]
  have q5 := mul_le_mul_of_nonneg_left q3 hc.le
  have q6 := mul_le_mul_of_nonneg_left q4 hab0
  rw [q2] at q5
  linarith

theorem functionalJS_le (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) :
    functionalJS g W k h V ≤ orbitWeight g W / 12 - 1 / 2 * quadTerm g W V := by
  have h1 : ∫ z, phaseTermS W k h V z ∂orbMeas g W ≤
      (∫ z, frequency W z ^ 2 ∂orbMeas g W) * (1 / 6) := by
    rw [← integral_mul_const]
    refine integral_mono (integrable_phaseTermS hd hS hk hV h)
      ((integrable_sq (memLp_frequency hS)).mul_const _) fun z => ?_
    exact mul_le_mul_of_nonneg_left (bernS_bern2_le hk _ _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
  rw [functionalJS_eq, orbitWeight_eq hS]
  linarith

theorem le_functionalJS_zero (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ) :
    -orbitWeight g W / 24 ≤ functionalJS g W k h 0 := by
  have h1 : (∫ z, frequency W z ^ 2 ∂orbMeas g W) * (-(1 / 12)) ≤
      ∫ z, phaseTermS W k h 0 z ∂orbMeas g W := by
    rw [← integral_mul_const]
    refine integral_mono ((integrable_sq (memLp_frequency hS)).mul_const _)
      (integrable_phaseTermS hd hS hk (isTrial_zero g W) h) fun z => ?_
    exact mul_le_mul_of_nonneg_left (le_bernS_bern2 hk _ _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
  have h3 : quadTerm g W 0 = 0 := by simp [quadTerm]
  rw [functionalJS_eq, orbitWeight_eq hS, h3]
  linarith

/-! ### Lipschitz continuity and the maximum -/

/-- The oscillating terms at `V` and `V'` differ by at most `𝒜^{1/2} ‖V - V'‖`. -/
theorem cPi_abs_phaseTermS_sub_le (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hV' : IsTrial g W V') :
    cPi d * |∫ z, phaseTermS W k h V z ∂orbMeas g W - ∫ z, phaseTermS W k h V' z ∂orbMeas g W| ≤
      √(orbitWeight g W) * √(quadTerm g W (V - V')) := by
  have tD : IsTrial g W (V - V') := hV.sub hV'
  have n1 := memLp_orbitMean hd hS hV
  have n2 := memLp_orbitMean hd hS hV'
  have i1 := integrable_phaseTermS hd hS hk hV h
  have i2 := integrable_phaseTermS hd hS hk hV' h
  have hω := memLp_frequency hS
  have nD : MemLp (fun z => |orbitMean W V z - orbitMean W V' z|) 2 (orbMeas g W) :=
    (n1.sub n2).norm
  have e1 : |∫ z, phaseTermS W k h V z ∂orbMeas g W - ∫ z, phaseTermS W k h V' z ∂orbMeas g W| ≤
      ∫ z, frequency W z * |orbitMean W V z - orbitMean W V' z| ∂orbMeas g W := by
    rw [← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_ae (i1.sub i2).abs (hω.integrable_mul nD) ?_
    filter_upwards [ae_mem_closedPts hS.pot] with z hz
    have hωz := frequency_pos hS.pot hz
    have e2 := abs_bernS_bern2_sub_le hk (frequency W z)
      (phase W h z - orbitMean W V z / frequency W z)
      (phase W h z - orbitMean W V' z / frequency W z)
    have e3 : phase W h z - orbitMean W V z / frequency W z -
        (phase W h z - orbitMean W V' z / frequency W z) =
          -((orbitMean W V z - orbitMean W V' z) / frequency W z) := by ring
    rw [e3, abs_neg, abs_div, abs_of_pos hωz] at e2
    simp only [phaseTermS, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (frequency W z))]
    calc _ ≤ frequency W z ^ 2 *
          (|orbitMean W V z - orbitMean W V' z| / frequency W z) := by gcongr
      _ = frequency W z * |orbitMean W V z - orbitMean W V' z| := by field_simp
  have e4 : ∫ z, |orbitMean W V z - orbitMean W V' z| ^ 2 ∂orbMeas g W =
      ∫ z, orbitMean W (V - V') z ^ 2 ∂orbMeas g W := by
    refine integral_congr_ae ?_
    filter_upwards [orbitMean_sub_ae hd hS hV hV'] with z hz
    rw [hz, sq_abs]
  have e5 := (le_abs_self _).trans (abs_integral_mul_le hω nD)
  rw [e4] at e5
  have e6 := integral_orbitMean_sq_le hd hS tD
  have hc := cPi_pos d
  set A := ∫ z, frequency W z ^ 2 ∂orbMeas g W with hA
  set B := ∫ z, orbitMean W (V - V') z ^ 2 ∂orbMeas g W with hB
  calc _ ≤ cPi d * (√A * √B) := by gcongr; exact e1.trans e5
    _ = √(cPi d * A) * √(cPi d * B) := by
        rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
        have := Real.mul_self_sqrt hc.le
        calc _ = (√(cPi d) * √(cPi d)) * (√A * √B) := by rw [this]
          _ = _ := by ring
    _ ≤ √(orbitWeight g W) * √(quadTerm g W (V - V')) := by
        rw [orbitWeight_eq hS]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e6) (Real.sqrt_nonneg _)

theorem abs_functionalJS_sub_le (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hV' : IsTrial g W V') :
    |functionalJS g W k h V - functionalJS g W k h V'| ≤
      1 / 2 * (√(quadTerm g W V) + √(quadTerm g W V') + √(orbitWeight g W)) *
        √(quadTerm g W (V - V')) := by
  have h1 : |quadTerm g W V - quadTerm g W V'| ≤
      √(quadTerm g W (V - V')) * (√(quadTerm g W V) + √(quadTerm g W V')) := by
    rw [quadTerm_eq hd hS.pot, quadTerm_eq hd hS.pot, quadTerm_eq hd hS.pot]
    exact abs_integral_sq_sub_le hV.memLp hV'.memLp
  have h2 := cPi_abs_phaseTermS_sub_le hd hS hk h hV hV'
  have h3 : functionalJS g W k h V - functionalJS g W k h V' =
      1 / 2 * (-(quadTerm g W V - quadTerm g W V') + cPi d *
        (∫ z, phaseTermS W k h V z ∂orbMeas g W - ∫ z, phaseTermS W k h V' z ∂orbMeas g W)) := by
    rw [functionalJS_eq, functionalJS_eq]; ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos (cPi_pos d), add_mul]
  exact add_le_add (h1.trans_eq (mul_comm _ _)) h2

/-- **The supremum of `J_h^κ` is attained.** -/
theorem exists_max_functionalJS_of_setting (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k)
    (h : ℝ) : ∃ V, IsTrial g W V ∧ ∀ V', IsTrial g W V' →
      functionalJS g W k h V' ≤ functionalJS g W k h V := by
  let H := Lp ℝ 2 (trialMeas g W)
  let rep : H → Pos d → ℝ := fun v x => v (red g x)
  have hrep : ∀ v : H, IsTrial g W (rep v) ∧ rep v =ᵐ[volume.restrict (g.cell d)] v := fun v =>
    isTrial_red hd hS (Lp.memLp v)
  have hrep' : ∀ v : H, rep v =ᵐ[trialMeas g W] v := fun v =>
    (ae_trialMeas_iff hd hS.pot).2 (hrep v).2
  -- the norm
  have hnorm : ∀ (v : H) (U : Pos d → ℝ), U =ᵐ[trialMeas g W] v → quadTerm g W U = ‖v‖ ^ 2 := by
    intro v U hU
    rw [quadTerm_eq hd hS.pot, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  set F : H → ℝ := fun v => 2 * functionalJS g W k h (rep v) with hF
  have hconc : ConcaveOn ℝ univ F := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
    have h1 := functionalJS_concave hd hS hk h (hrep v).1 (hrep w).1 ha hb hab
    have h2 : functionalJS g W k h (rep (a • v + b • w)) =
        functionalJS g W k h (fun x => a * rep v x + b * rep w x) := by
      refine functionalJS_congr_ae hd hS k h (hrep _).1 (isTrial_lin (hrep v).1 (hrep w).1 a b) ?_
      refine (ae_trialMeas_iff hd hS.pot).1 ?_
      filter_upwards [hrep' (a • v + b • w), hrep' v, hrep' w, Lp.coeFn_add (a • v) (b • w),
        Lp.coeFn_smul a v, Lp.coeFn_smul b w] with x x1 x2 x3 x4 x5 x6
      rw [x1, x4, Pi.add_apply, x5, x6, x2, x3]; rfl
    simp only [hF, smul_eq_mul, h2]
    linarith
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun w : H => (‖w‖ + ‖v‖ + √(orbitWeight g W)) * ‖w - v‖)
        (𝓝 v) (𝓝 0) := by
      have h2 : Continuous fun w : H => (‖w‖ + ‖v‖ + √(orbitWeight g W)) * ‖w - v‖ := by fun_prop
      simpa using h2.tendsto v
    refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) h1
    have h3 := abs_functionalJS_sub_le hd hS hk h (hrep w).1 (hrep v).1
    have h4 : quadTerm g W (rep w - rep v) = ‖w - v‖ ^ 2 := by
      refine hnorm _ _ ?_
      filter_upwards [hrep' w, hrep' v, Lp.coeFn_sub w v] with x x1 x2 x3
      rw [x3, Pi.sub_apply, Pi.sub_apply, x1, x2]
    rw [hnorm w _ (hrep' w), hnorm v _ (hrep' v), h4, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3
    rw [Real.dist_eq, hF]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    linarith
  have hbound : ∀ v : H, F v ≤ orbitWeight g W / 6 - ‖v‖ ^ 2 := fun v => by
    have h1 := functionalJS_le hd hS hk h (hrep v).1
    rw [hnorm v _ (hrep' v)] at h1
    simp only [hF]
    linarith
  obtain ⟨v, hv⟩ := exists_max_of_concave F hconc hcont _ hbound
  refine ⟨rep v, (hrep v).1, fun V' hV' => ?_⟩
  have m : MemLp V' 2 (trialMeas g W) := hV'.memLp
  have h1 := hv m.toLp
  have h2 : functionalJS g W k h (rep m.toLp) = functionalJS g W k h V' :=
    functionalJS_congr_ae hd hS k h (hrep _).1 hV'
      ((ae_trialMeas_iff hd hS.pot).1 ((hrep' _).trans m.coeFn_toLp))
  simp only [hF, h2] at h1
  linarith

/-- E4. -/
theorem exists_max_functionalJS (hd : 2 ≤ d) (hW : Adm g W) {κ : ℝ → ℝ} (hκ : Mollifier κ) {η : ℝ}
    (hη : 0 < η) (h : ℝ) : ∃ V, IsTrial g W V ∧ ∀ V', IsTrial g W V' →
      functionalJS g W (kscale κ η) h V' ≤ functionalJS g W (kscale κ η) h V :=
  exists_max_functionalJS_of_setting (by omega) (setting_of_adm hd hW) (hκ.kscale hη) h

/-- E4 (`-1/12 ≤ 𝖡₂^κ ≤ 1/6`). -/
theorem functionalJS_bounds (hd : 2 ≤ d) (hW : Adm g W) {κ : ℝ → ℝ} (hκ : Mollifier κ) {η : ℝ}
    (hη : 0 < η) (hV : IsTrial g W V) (h : ℝ) :
    -(orbitWeight g W) / 24 ≤ functionalJS g W (kscale κ η) h 0 ∧
    functionalJS g W (kscale κ η) h V ≤ orbitWeight g W / 12 - quadTerm g W V / 2 := by
  have hS := setting_of_adm hd hW
  exact ⟨le_functionalJS_zero (by omega) hS (hκ.kscale hη) h,
    (functionalJS_le (by omega) hS (hκ.kscale hη) h hV).trans_eq (by ring)⟩

/-! ### The periodic case -/

/-- E4, (4.15). -/
theorem functionalJS_sub_le (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) {κ : ℝ → ℝ}
    (hκ : Mollifier κ) : ∃ A, ∀ η, 0 < η → η ≤ 1 → ∀ h, 0 < h → ∀ V, IsTrial (.periodic Λ) W V →
      |functionalJS (.periodic Λ) W (kscale κ η) h V - functionalJ (.periodic Λ) W h V| ≤
        A * η := by
  have hS := setting_of_adm hd hW
  have hd0 : 0 < d := by omega
  have hfin := isFiniteMeasure_liouville hS.pot Λ
  refine ⟨1 / 2 * (cPi d * ((∫ x, |x| * κ x) *
    ∫ z, frequency W z ∂orbMeas (.periodic Λ) W)), fun η hη _ h _ V hV => ?_⟩
  have hk := hκ.kscale hη
  have i1 := integrable_phaseTermS hd0 hS hk hV h
  have i2 := integrable_phaseTerm hd0 hS hV h
  have i3 : Integrable (frequency W) (orbMeas (.periodic Λ) W) :=
    (memLp_frequency hS).integrable (by norm_num)
  have h1 : functionalJS (.periodic Λ) W (kscale κ η) h V - functionalJ (.periodic Λ) W h V =
      1 / 2 * (cPi d * ∫ z, (phaseTermS W (kscale κ η) h V z - phaseTerm W h V z)
        ∂orbMeas (.periodic Λ) W) := by
    rw [functionalJS_eq, functionalJ_eq, integral_sub i1 i2]; ring
  have h2 : |∫ z, (phaseTermS W (kscale κ η) h V z - phaseTerm W h V z)
      ∂orbMeas (.periodic Λ) W| ≤
        ∫ z, η * (∫ x, |x| * κ x) * frequency W z ∂orbMeas (.periodic Λ) W := by
    refine (abs_integral_le_integral_abs).trans
      (integral_mono_ae (i1.sub i2).abs (i3.const_mul _) ?_)
    filter_upwards [ae_mem_closedPts hS.pot] with z hz
    have hω := frequency_pos hS.pot hz
    have h3 := abs_bernS_bern2_sub_bern2_le hk hω (phase W h z - orbitMean W V z / frequency W z)
    rw [Mollifier.moment_kscale κ hη] at h3
    simp only [phaseTermS, phaseTerm, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (frequency W z))]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
    field_simp
  rw [integral_const_mul] at h2
  rw [h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (cPi_pos d)]
  have h4 := mul_le_mul_of_nonneg_left h2 (cPi_pos d).le
  linarith

/-- E4.  The norms of `L²(n₀dx)` and `L²(dx)` are equivalent per cell. -/
theorem eLpNorm_le_quadTerm (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) : ∃ c : ℝ≥0,
    ∀ V : Pos d → ℝ, IsTrial (.periodic Λ) W V →
      eLpNorm V 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤
        c * ENNReal.ofReal √(quadTerm (.periodic Λ) W V) := by
  have hd0 : 0 < d := by omega
  obtain ⟨a, N, ha, _, hb⟩ := exists_levelDensity_bounds hd0 hW.toIsPotential Λ
  refine ⟨(√a⁻¹).toNNReal, fun V hV => ?_⟩
  have m : MemLp V 2 (trialMeas (.periodic Λ) W) := hV.memLp
  have hm : AEStronglyMeasurable V (volume.restrict (Geom.cell d (.periodic Λ))) :=
    aestronglyMeasurable_of_isTrial hd0 hW.toIsPotential hV
  have i1 : IntegrableOn (fun x => levelDensity W x * V x ^ 2) (Geom.cell d (.periodic Λ)) :=
    (integrable_trialMeas_iff hd0 hW.toIsPotential).1 (integrable_sq m)
  have h1 : ∀ᵐ x ∂volume.restrict (Geom.cell d (.periodic Λ)),
      V x ^ 2 ≤ a⁻¹ * (levelDensity W x * V x ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_cell (.periodic Λ))] with x hx
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div ha]
    exact (hb x hx).1
  have i2 : Integrable (fun x => V x ^ 2) (volume.restrict (Geom.cell d (.periodic Λ))) := by
    refine (i1.const_mul a⁻¹).mono' (hm.pow 2) (h1.mono fun x hx => ?_)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [eLpNorm_two_eq ((memLp_two_iff_integrable_sq hm).2 i2)]
  change _ ≤ ENNReal.ofReal √a⁻¹ * _
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (inv_nonneg.2 ha.le)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  refine (integral_mono_ae i2 (i1.const_mul _) h1).trans_eq ?_
  rw [integral_const_mul]
  rfl

/-! ### The derivative of the oscillating term -/

/-- The function `ω 𝖡₁^κ(α_h - V̄/ω)` in the Euler–Lagrange equation. -/
noncomputable def elCoeff (W : Pos d → ℝ) (k : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (z : Phase d) : ℝ :=
  frequency W z * bernS bern1 k (frequency W z) (phase W h z - orbitMean W V z / frequency W z)

theorem resid_eq (W : Pos d → ℝ) (k : ℝ → ℝ) (h : ℝ) (V : Pos d → ℝ) (x : Pos d) :
    resid W k h V x =
      levelDensity W x * V x + fibre W ((closedPts W).indicator (elCoeff W k h V)) x := rfl

theorem aestronglyMeasurable_elCoeff (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k)
    (hV : IsTrial g W V) (h : ℝ) : AEStronglyMeasurable (elCoeff W k h V) (orbMeas g W) :=
  ((aemeasurable_frequency hS.pot).mul
    (aemeasurable_bernS hd hS hk hV h measurable_bern1)).aestronglyMeasurable

theorem abs_elCoeff_le (hW : IsPotential W) (hk : Mollifier k) (h : ℝ) (V : Pos d → ℝ)
    {z : Phase d} (hz : z ∈ closedPts W) : |elCoeff W k h V z| ≤ frequency W z * (1 / 2) := by
  rw [elCoeff, abs_mul, abs_of_pos (frequency_pos hW hz)]
  exact mul_le_mul_of_nonneg_left (abs_bernS_bern1_le hk _ _) (frequency_pos hW hz).le

/-- `c f` is integrable over `𝒵` for `c = elCoeff` and `f ∈ L²`. -/
theorem integrable_elCoeff_mul (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k)
    (hV : IsTrial g W V) (h : ℝ) {f : Phase d → ℝ} (hf : MemLp f 2 (orbMeas g W)) :
    Integrable (fun z => elCoeff W k h V z * f z) (orbMeas g W) := by
  refine (((memLp_frequency hS).const_mul (1 / 2)).integrable_mul hf.norm).mono'
    ((aestronglyMeasurable_elCoeff hd hS hk hV h).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_closedPts hS.pot] with z hz
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (abs_elCoeff_le hS.pot hk h V hz) (norm_nonneg _)).trans_eq ?_
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_phaseTermS (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hU : IsTrial g W U) :
    HasDerivAt (fun s : ℝ => ∫ z, phaseTermS W k h (fun x => 1 * V x + s * U x) z ∂orbMeas g W)
      (-2 * ∫ z, elCoeff W k h V z * orbitMean W U z ∂orbMeas g W) 0 := by
  have hω := memLp_frequency hS
  have n1 := memLp_orbitMean hd hS hV
  have n2 := memLp_orbitMean hd hS hU
  let G : ℝ → Phase d → ℝ := fun s z => frequency W z ^ 2 * bernS bern2 k (frequency W z)
    (phase W h z - (orbitMean W V z + s * orbitMean W U z) / frequency W z)
  have e1 : ∀ s : ℝ,
      phaseTermS W k h (fun x => 1 * V x + s * U x) =ᵐ[orbMeas g W] G s := fun s => by
    filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hU 1 s)] with z hz
    simp only [phaseTermS, G]
    rw [hz, one_mul]
  have iG : ∀ s, Integrable (G s) (orbMeas g W) := fun s =>
    (integrable_phaseTermS hd hS hk (isTrial_lin hV hU 1 s) h).congr (e1 s)
  have e2 : (fun s : ℝ => ∫ z, phaseTermS W k h (fun x => 1 * V x + s * U x) z ∂orbMeas g W) =
      fun s => ∫ z, G s z ∂orbMeas g W := funext fun s => integral_congr_ae (e1 s)
  rw [e2, ← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := orbMeas g W) (x₀ := (0 : ℝ))
    (F := G) (bound := fun z => frequency W z * |orbitMean W U z|) (s := univ) univ_mem
    (Eventually.of_forall fun s => (iG s).aestronglyMeasurable) (iG 0)
    ((integrable_elCoeff_mul hd hS hk hV h n2).const_mul (-2)).aestronglyMeasurable
    ?_ (hω.integrable_mul n2.norm) ?_).2
  · filter_upwards [ae_mem_closedPts hS.pot] with z hz
    have hωz := frequency_pos hS.pot hz
    refine LipschitzOnWith.of_dist_le_mul fun s _ s' _ => ?_
    have h1 := abs_bernS_bern2_sub_le hk (frequency W z)
      (phase W h z - (orbitMean W V z + s * orbitMean W U z) / frequency W z)
      (phase W h z - (orbitMean W V z + s' * orbitMean W U z) / frequency W z)
    have e3 : phase W h z - (orbitMean W V z + s * orbitMean W U z) / frequency W z -
        (phase W h z - (orbitMean W V z + s' * orbitMean W U z) / frequency W z) =
          -(orbitMean W U z * (s - s') / frequency W z) := by ring
    rw [e3, abs_neg, abs_div, abs_mul, abs_of_pos hωz] at h1
    simp only [G, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs, abs_abs, abs_of_pos hωz,
      abs_of_nonneg (sq_nonneg (frequency W z))]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    field_simp
  · filter_upwards [ae_mem_closedPts hS.pot] with z hz
    have hωz := frequency_pos hS.pot hz
    have h1 : HasDerivAt (fun s : ℝ => phase W h z -
        (orbitMean W V z + s * orbitMean W U z) / frequency W z)
        (-(orbitMean W U z / frequency W z)) 0 := by
      have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (orbitMean W U z)).const_add
        (orbitMean W V z)).div_const (frequency W z)).const_sub (phase W h z)
      simpa using h2
    have h3 := hasDerivAt_bernS_bern2 hk hωz
      (phase W h z - (orbitMean W V z + 0 * orbitMean W U z) / frequency W z)
    have h4 := (h3.comp (0 : ℝ) h1).const_mul (frequency W z ^ 2)
    convert! h4 using 1
    rw [elCoeff, zero_mul, add_zero]
    field_simp

/-- The derivative of `J_h^κ` at `V` in the direction `U`. -/
theorem hasDerivAt_functionalJS (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hU : IsTrial g W U) :
    HasDerivAt (fun s : ℝ => functionalJS g W k h (fun x => 1 * V x + s * U x))
      (-((∫ x, V x * U x ∂trialMeas g W) +
        cPi d * ∫ z, elCoeff W k h V z * orbitMean W U z ∂orbMeas g W)) 0 := by
  have m1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have m2 : MemLp U 2 (trialMeas g W) := hU.memLp
  have e1 : ∀ s : ℝ, quadTerm g W (fun x => 1 * V x + s * U x) =
      quadTerm g W V + s * (2 * ∫ x, V x * U x ∂trialMeas g W) + s ^ 2 * quadTerm g W U := by
    intro s
    simp only [quadTerm_eq hd hS.pot]
    have i1 := integrable_sq m1
    have i2 : Integrable (fun x => s * 2 * (V x * U x)) (trialMeas g W) :=
      (m1.integrable_mul m2).const_mul (s * 2)
    have i3 := (integrable_sq m2).const_mul (s ^ 2)
    have i4 : Integrable (fun x => V x ^ 2 + s * 2 * (V x * U x)) (trialMeas g W) := i1.add i2
    rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
      ← integral_add i4 i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have h1 : HasDerivAt (fun s : ℝ => quadTerm g W (fun x => 1 * V x + s * U x))
      (2 * ∫ x, V x * U x ∂trialMeas g W) 0 := by
    simp only [e1]
    have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * ∫ x, V x * U x ∂trialMeas g W)).const_add
      (quadTerm g W V)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (quadTerm g W U))
    convert! h2 using 1
    simp
  have h3 := ((h1.neg).add ((hasDerivAt_phaseTermS hd hS hk h hV hU).const_mul (cPi d))).const_mul
    (1 / 2 : ℝ)
  convert! h3 using 1
  ring

/-! ### `𝒵 ∋ z ↦ ω 𝖡₁^κ` is constant along the orbits -/

/-- `∫_𝒵 c Ū dσ = ∫_𝒵 c U dσ` for `c = ω 𝖡₁^κ(α_h - V̄/ω)`, because `c` is constant along almost
every orbit. -/
theorem integral_elCoeff_orbitMean (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hU : IsTrial g W U) :
    ∫ z, elCoeff W k h V z * orbitMean W U z ∂orbMeas g W =
      ∫ z, elCoeff W k h V z * U z.1 ∂orbMeas g W := by
  have hW := hS.pot
  obtain ⟨V₀, hVm, tV, hVe⟩ := exists_measurable_rep hd hS hV
  obtain ⟨U₀, hUm, tU, hUe⟩ := exists_measurable_rep hd hS hU
  -- a representative of `c` that is Borel measurable, invariant and periodic
  let c : Phase d → ℝ := {z : Phase d | IsGood W z}.indicator (elCoeff W k h V₀)
  have hG := measurableSet_isGood hW
  have hτm := measurable_period hW
  have hcm : Measurable c := by
    have h1 : Measurable fun z =>
        (({z : Phase d | IsGood W z}.indicator (signExp W) z : ℕ) : ℝ) :=
      (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_signExp hW)
    have h2 : Measurable fun z => 2 * Real.pi / (closedPts W).indicator (period W) z :=
      hτm.const_div _
    have h3 : Measurable fun z => -((closedPts W).indicator (action W) z) / (2 * Real.pi * h) +
        (({z : Phase d | IsGood W z}.indicator (signExp W) z : ℕ) : ℝ) / 2 -
          (closedPts W).indicator (orbitMean W V₀) z /
            (2 * Real.pi / (closedPts W).indicator (period W) z) :=
      (((measurable_action hW).neg.div_const _).add (h1.div_const _)).sub
        ((measurable_orbitMean hW hVm).div h2)
    have h4 := (h2.mul ((measurable_bernS measurable_bern1 hk).comp (h2.prodMk h3))).indicator hG
    convert h4 using 1
    ext z
    by_cases hz : IsGood W z
    · have hz' : z ∈ {z : Phase d | IsGood W z} := hz
      simp only [c, indicator_of_mem hz', indicator_of_mem hz.closed, elCoeff, phase, frequency,
        Function.comp_apply, Pi.mul_apply]
    · have hz' : z ∉ {z : Phase d | IsGood W z} := hz
      simp only [c, indicator_of_notMem hz']
  have hcf : ∀ t z, c (flow W t z) = c z := fun t z => by
    by_cases hz : IsGood W z
    · have hz' : z ∈ {z : Phase d | IsGood W z} := hz
      have hz1 : flow W t z ∈ {z : Phase d | IsGood W z} := isGood_flow hW hz t
      simp only [c, indicator_of_mem hz', indicator_of_mem hz1, elCoeff, phase, frequency,
        period_flow hW, action_flow hW hz.closed, signExp_flow_of_isGood hW hz,
        orbitMean_flow hW V₀ hz.closed]
    · have hz' : z ∉ {z : Phase d | IsGood W z} := hz
      have hz1 : flow W t z ∉ {z : Phase d | IsGood W z} :=
        fun h => hz ((isGood_flow_iff hW t z).1 h)
      simp only [c, indicator_of_notMem hz', indicator_of_notMem hz1]
  have hcp : ∀ p : Pos d, g.Invariant fun x => c (x, p) * U₀ x := fun p => by
    have e1 := hS.inv
    have e2 := tV.invariant
    have e3 := tU.invariant
    cases g with
    | whole => trivial
    | periodic Λ =>
      intro q x
      have e4 : c (x + latticeVec Λ q, p) = c (x, p) := by
        by_cases hz : IsGood W (x, p)
        · have hz' : ((x, p) : Phase d) ∈ {z : Phase d | IsGood W z} := hz
          have hz1 : ((x + latticeVec Λ q, p) : Phase d) ∈ {z : Phase d | IsGood W z} :=
            (isGood_translate hW (e1 q) (x, p)).2 hz
          simp only [c, indicator_of_mem hz', indicator_of_mem hz1, elCoeff, phase, frequency]
          have a1 := period_translate hW (e1 q) (x, p)
          have a2 := action_translate hW (e1 q) (x, p)
          have a3 := signExp_translate hW (e1 q) (x, p)
          have a4 := orbitMean_translate hW (e1 q) (e2 q) (x, p)
          simp only at a1 a2 a3 a4
          rw [a1, a2, a3, a4]
        · have hz' : ((x, p) : Phase d) ∉ {z : Phase d | IsGood W z} := hz
          have hz1 : ((x + latticeVec Λ q, p) : Phase d) ∉ {z : Phase d | IsGood W z} :=
            fun h => hz ((isGood_translate hW (e1 q) (x, p)).1 h)
          simp only [c, indicator_of_notMem hz', indicator_of_notMem hz1]
      simp only [e4, e3 q x]
  have hce : elCoeff W k h V =ᵐ[orbMeas g W] c := by
    filter_upwards [ae_orbMeas hW ((ae_liouville_of_ae hW g (ae_isGood hd hW))),
      ae_orbMeas hW (orbitMean_ae_eq hd hW g hVe)] with z h1 h2
    have hz : z ∈ {z : Phase d | IsGood W z} := h1
    simp only [c, indicator_of_mem hz, elCoeff, h2]
  have hU1 : ∀ᵐ z ∂orbMeas g W, U z.1 = U₀ z.1 := ae_restrict_of_ae (ae_fst_of_ae hW g hUe.symm)
  have hU2 : ∀ᵐ z ∂orbMeas g W, orbitMean W U₀ z = orbitMean W U z :=
    ae_orbMeas hW (orbitMean_ae_eq hd hW g hUe)
  have hint : Integrable (fun z => c z * U₀ z.1) (orbMeas g W) := by
    refine (integrable_elCoeff_mul hd hS hk hV h (memLp_fst_orbMeas hW hU)).congr ?_
    filter_upwards [hce, hU1] with z h1 h2
    rw [h1, h2]
  have key := integral_closed_orbitMean hd hS (hcm.mul (hUm.comp measurable_fst)) hcp hint
  calc _ = ∫ z, (period W z)⁻¹ * (∫ t in (0 : ℝ)..period W z,
        c (flow W t z) * U₀ (flow W t z).1) ∂orbMeas g W := by
        refine integral_congr_ae ?_
        filter_upwards [hce, hU2] with z h1 h2
        simp only [hcf]
        rw [h1, ← h2, orbitMean, intervalIntegral.integral_const_mul]
        ring
    _ = ∫ z, c z * U₀ z.1 ∂orbMeas g W := key
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hce, hU1] with z h1 h2
        rw [h1, h2]

/-! ### The Euler–Lagrange equation -/

theorem integral_resid_mul (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hU : IsTrial g W U) :
    IntegrableOn (fun x => resid W k h V x * U x) (g.cell d) ∧
    ∫ x in g.cell d, resid W k h V x * U x = (∫ x, V x * U x ∂trialMeas g W) +
      cPi d * ∫ z, elCoeff W k h V z * orbitMean W U z ∂orbMeas g W := by
  have hW := hS.pot
  have hZ := measurableSet_closedPts hW
  have m1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have m2 : MemLp U 2 (trialMeas g W) := hU.memLp
  have i1 : IntegrableOn (fun x => levelDensity W x * (V x * U x)) (g.cell d) :=
    (integrable_trialMeas_iff hd hW).1 (m1.integrable_mul m2)
  have i2 := integrable_elCoeff_mul hd hS hk hV h (memLp_fst_orbMeas hW hU)
  have e : (fun z : Phase d => (closedPts W).indicator (elCoeff W k h V) z * U z.1) =
      (closedPts W).indicator fun z => elCoeff W k h V z * U z.1 := by
    ext z
    by_cases hz : z ∈ closedPts W <;> simp [indicator, hz]
  have h1 := integral_fibre_of_integrable (g := g) (c := (closedPts W).indicator (elCoeff W k h V))
    (F := U) hW (by rw [e]; exact (integrable_indicator_iff hZ).2 i2)
  have e2 : ∀ x, resid W k h V x * U x = levelDensity W x * (V x * U x) +
      fibre W ((closedPts W).indicator (elCoeff W k h V)) x * U x := fun x => by
    rw [resid_eq]; ring
  simp only [e2]
  refine ⟨i1.add h1.1, ?_⟩
  rw [integral_add i1 h1.1, h1.2, e, integral_indicator hZ,
    integral_elCoeff_orbitMean hd hS hk h hV hU, integral_trialMeas hd hW]

theorem integral_resid_eq_zero (hd : 0 < d) (hS : Setting g W) (hk : Mollifier k) (h : ℝ)
    (hV : IsTrial g W V) (hmax : ∀ V', IsTrial g W V' →
      functionalJS g W k h V' ≤ functionalJS g W k h V) (hU : IsTrial g W U) :
    ∫ x in g.cell d, resid W k h V x * U x = 0 := by
  have h1 := hasDerivAt_functionalJS hd hS hk h hV hU
  have h2 : IsLocalMax (fun s : ℝ => functionalJS g W k h (fun x => 1 * V x + s * U x)) 0 := by
    refine Eventually.of_forall fun s => ?_
    have e : (fun x => 1 * V x + 0 * U x) = V := by ext x; ring
    simp only [e]
    exact hmax _ (isTrial_lin hV hU 1 s)
  have h3 := h2.hasDerivAt_eq_zero h1
  rw [(integral_resid_mul hd hS hk h hV hU).2]
  linarith

/-- E4.  The Euler–Lagrange equation. -/
theorem resid_eq_zero (hd : 2 ≤ d) (hW : Adm g W) {κ : ℝ → ℝ} (hκ : Mollifier κ) {η : ℝ}
    (hη : 0 < η) (h : ℝ) (hV : IsTrial g W V) (hmax : ∀ V', IsTrial g W V' →
      functionalJS g W (kscale κ η) h V' ≤ functionalJS g W (kscale κ η) h V) :
    ∀ᵐ x ∂volume.restrict (g.cell d), resid W (kscale κ η) h V x = 0 := by
  have hS := setting_of_adm hd hW
  have hd0 : 0 < d := by omega
  have hk := hκ.kscale hη
  have hC := measurableSet_cell (d := d) g
  -- the trial functions `1_A`
  have hA : ∀ A : Set (Pos d), MeasurableSet A → ∀ n : ℕ, A ⊆ Metric.closedBall 0 n →
      IntegrableOn (resid W (kscale κ η) h V) (A ∩ g.cell d) ∧
        ∫ x in A ∩ g.cell d, resid W (kscale κ η) h V x = 0 := by
    intro A hAm n hAn
    have hfin : trialMeas g W A ≠ ⊤ := by
      have h1 := liouvilleOn_lt_top hS.pot.continuous hS.pot.pos
        (isCompact_closedBall (0 : Pos d) n) (g.cell d)
      have h2 : (liouville g W).map Prod.fst A ≠ ⊤ := by
        rw [Measure.map_apply measurable_fst hAm]
        exact ((measure_mono (t := {z : Phase d | z.1 ∈ Metric.closedBall 0 (n : ℝ)})
          fun z hz => hAn hz).trans_lt h1).ne
      rw [map_fst_liouville hS.pot, smul_apply, smul_eq_mul] at h2
      intro h3
      rw [h3, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h2
      exact h2 rfl
    have m1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 (trialMeas g W) :=
      memLp_indicator_const 2 hAm.nullMeasurableSet 1 (.inr hfin)
    obtain ⟨tU, eU⟩ := isTrial_red hd0 hS m1
    have h1 := (integral_resid_mul hd0 hS hk h hV tU).1
    have h2 := integral_resid_eq_zero hd0 hS hk h hV hmax tU
    have e1 : (fun x => resid W (kscale κ η) h V x * A.indicator (fun _ => (1 : ℝ)) (red g x))
        =ᵐ[volume.restrict (g.cell d)] A.indicator (resid W (kscale κ η) h V) := by
      filter_upwards [eU] with x hx
      rw [hx]
      by_cases h : x ∈ A <;> simp [indicator, h]
    rw [integral_congr_ae e1, integral_indicator hAm, Measure.restrict_restrict hAm] at h2
    refine ⟨?_, h2⟩
    have h3 := (integrable_congr e1).1 h1
    rw [integrable_indicator_iff hAm, IntegrableOn, Measure.restrict_restrict hAm] at h3
    exact h3
  have hball : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Metric.closedBall 0 n ∩ g.cell d),
      resid W (kscale κ η) h V x = 0 := by
    intro n
    refine (hA _ measurableSet_closedBall n subset_rfl).1.ae_eq_zero_of_forall_setIntegral_eq_zero
      fun s hs _ => ?_
    have h1 := (hA (s ∩ Metric.closedBall 0 n) (hs.inter measurableSet_closedBall) n
      inter_subset_right).2
    rwa [Measure.restrict_restrict hs, ← inter_assoc]
  have h1 := (ae_restrict_iUnion_iff _ _).2 hball
  rwa [← iUnion_inter, Metric.iUnion_closedBall_nat, univ_inter] at h1

/-! ### The Lipschitz bound of the residual -/

/-- `|c - c'| ≤ A |V̄ - V̄'|` on `𝒵`, if `ω ≤ M` there. -/
theorem abs_elCoeff_sub_le (hW : IsPotential W) (hk : Mollifier k) (h : ℝ) (V V' : Pos d → ℝ)
    {M : ℝ} {z : Phase d} (hz : z ∈ closedPts W) (hM : frequency W z ≤ M) :
    |elCoeff W k h V z - elCoeff W k h V' z| ≤
      M * (1 / 2 * ∫ ε, |deriv k ε|) * |orbitMean W V z - orbitMean W V' z| := by
  have hω := frequency_pos hW hz
  have hI : 0 ≤ 1 / 2 * ∫ ε, |deriv k ε| :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have h1 := abs_bernS_bern1_sub_le hk hω (phase W h z - orbitMean W V z / frequency W z)
    (phase W h z - orbitMean W V' z / frequency W z)
  have e3 : phase W h z - orbitMean W V z / frequency W z -
      (phase W h z - orbitMean W V' z / frequency W z) =
        -((orbitMean W V z - orbitMean W V' z) / frequency W z) := by ring
  rw [e3, abs_neg, abs_div, abs_of_pos hω, mul_div_cancel₀ _ hω.ne'] at h1
  rw [elCoeff, elCoeff, ← mul_sub, abs_mul, abs_of_pos hω]
  calc _ ≤ frequency W z * (|orbitMean W V z - orbitMean W V' z| * (1 / 2 * ∫ ε, |deriv k ε|)) :=
        mul_le_mul_of_nonneg_left h1 hω.le
    _ ≤ M * (|orbitMean W V z - orbitMean W V' z| * (1 / 2 * ∫ ε, |deriv k ε|)) := by
        gcongr
    _ = _ := by ring

theorem aestronglyMeasurable_resid (hd : 0 < d) {Λ : ℝ} (hS : Setting (.periodic Λ) W)
    (hk : Mollifier k) (h : ℝ) (hV : IsTrial (.periodic Λ) W V) :
    Integrable ((closedPts W).indicator (elCoeff W k h V)) (liouville (.periodic Λ) W) ∧
      AEStronglyMeasurable (resid W k h V)
        (volume.restrict (Geom.cell d (.periodic Λ))) := by
  have hfin := isFiniteMeasure_liouville hS.pot Λ
  have h1 : Integrable (elCoeff W k h V) (orbMeas (.periodic Λ) W) := by
    simpa using integrable_elCoeff_mul hd hS hk hV h (memLp_const (1 : ℝ))
  have h2 : Integrable ((closedPts W).indicator (elCoeff W k h V)) (liouville (.periodic Λ) W) :=
    (integrable_indicator_iff (measurableSet_closedPts hS.pot)).2 h1
  refine ⟨h2, ?_⟩
  exact ((measurable_levelDensity hS.pot).aestronglyMeasurable.mul
    (aestronglyMeasurable_of_isTrial hd hS.pot hV)).add
      (integrableOn_fibre hS.pot h2).aestronglyMeasurable

/-- E4.  Measurability and Lipschitz bound of the residual, uniformly in `h`. -/
theorem resid_lipschitz (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) {κ : ℝ → ℝ}
    (hκ : Mollifier κ) {η : ℝ} (hη : 0 < η) : ∃ L : ℝ≥0, ∀ h, 0 < h → ∀ V V' : Pos d → ℝ,
      IsTrial (.periodic Λ) W V → IsTrial (.periodic Λ) W V' →
      AEStronglyMeasurable (resid W (kscale κ η) h V)
        (volume.restrict (Geom.cell d (.periodic Λ))) ∧
      eLpNorm (fun x => resid W (kscale κ η) h V x - resid W (kscale κ η) h V' x) 2
          (volume.restrict (Geom.cell d (.periodic Λ))) ≤
        L * ENNReal.ofReal √(quadTerm (.periodic Λ) W (V - V')) := by
  have hS := setting_of_adm hd hW
  have hd0 : 0 < d := by omega
  have hP := hS.pot
  have hk := hκ.kscale hη
  have hZ := measurableSet_closedPts hP
  have hfin := isFiniteMeasure_liouville hP Λ
  obtain ⟨t₂, ht₂, hper⟩ := exists_period_ge hW
  obtain ⟨a, N, ha, hN, hb⟩ := exists_levelDensity_bounds hd0 hP Λ
  set k := kscale κ η with hkdef
  set M := 2 * Real.pi / t₂ with hM
  have hωM : ∀ z ∈ closedPts W, frequency W z ≤ M := fun z hz => by
    rw [frequency, hM]
    exact div_le_div_of_nonneg_left (by positivity) ht₂ (hper z hz)
  set A := M * (1 / 2 * ∫ ε, |deriv k ε|) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  refine ⟨(√N + √(N * A ^ 2)).toNNReal, fun h _ V V' hV hV' => ?_⟩
  obtain ⟨i1, r1⟩ := aestronglyMeasurable_resid hd0 hS hk h hV
  obtain ⟨i2, r2⟩ := aestronglyMeasurable_resid hd0 hS hk h hV'
  refine ⟨r1, ?_⟩
  have tD := hV.sub hV'
  set Q := quadTerm (.periodic Λ) W (V - V') with hQ
  have hQ0 : 0 ≤ Q := quadTerm_nonneg hd0 hP _
  have mD : MemLp (V - V') 2 (trialMeas (.periodic Λ) W) := tD.memLp
  have mVD := aestronglyMeasurable_of_isTrial hd0 hP tD
  -- the first term
  have hD1 : IntegrableOn (fun x => levelDensity W x * (V - V') x ^ 2)
      (Geom.cell d (.periodic Λ)) :=
    (integrable_trialMeas_iff hd0 hP).1 (integrable_sq mD)
  have hD2 : ∀ᵐ x ∂volume.restrict (Geom.cell d (.periodic Λ)),
      (levelDensity W x * (V - V') x) ^ 2 ≤ N * (levelDensity W x * (V - V') x ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_cell (.periodic Λ))] with x hx
    have h1 := (levelDensity_pos hd0 hP x).le
    calc _ = levelDensity W x * (levelDensity W x * (V - V') x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb x hx).2 (mul_nonneg h1 (sq_nonneg _))
  have mE : AEStronglyMeasurable (fun x => levelDensity W x * (V - V') x)
      (volume.restrict (Geom.cell d (.periodic Λ))) :=
    (measurable_levelDensity hP).aestronglyMeasurable.mul mVD
  have hD3 : IntegrableOn (fun x => (levelDensity W x * (V - V') x) ^ 2)
      (Geom.cell d (.periodic Λ)) := by
    refine (hD1.const_mul N).mono' (mE.pow 2) (hD2.mono fun x hx => ?_)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hE : eLpNorm (fun x => levelDensity W x * (V - V') x) 2
      (volume.restrict (Geom.cell d (.periodic Λ))) ≤ ENNReal.ofReal √(N * Q) := by
    refine eLpNorm_two_le mE hD3 ((integral_mono_ae hD3 (hD1.const_mul N) hD2).trans_eq ?_)
    rw [integral_const_mul]; rfl
  -- the integral over the fibre
  set c : Phase d → ℝ := fun z => (closedPts W).indicator (elCoeff W k h V) z -
    (closedPts W).indicator (elCoeff W k h V') z with hc
  have ic : Integrable c (liouville (.periodic Λ) W) := i1.sub i2
  have mO := memLp_orbitMean hd0 hS tD
  have io : Integrable ((closedPts W).indicator fun z => A ^ 2 * orbitMean W (V - V') z ^ 2)
      (liouville (.periodic Λ) W) :=
    (integrable_indicator_iff hZ).2 ((integrable_sq mO).const_mul _)
  have hc2 : ∀ᵐ z ∂liouville (.periodic Λ) W,
      c z ^ 2 ≤ (closedPts W).indicator (fun z => A ^ 2 * orbitMean W (V - V') z ^ 2) z := by
    filter_upwards [(ae_restrict_iff' hZ).1 (orbitMean_sub_ae hd0 hS hV hV')] with z hz
    by_cases hzc : z ∈ closedPts W
    · simp only [hc, indicator_of_mem hzc]
      rw [hz hzc, ← mul_pow, ← sq_abs, ← sq_abs (A * _), abs_mul, abs_of_nonneg hA0]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_elCoeff_sub_le hP hk h V V' hzc (hωM z hzc)) 2
    · simp [hc, indicator_of_notMem hzc]
  have ic2 : Integrable (fun z => c z ^ 2) (liouville (.periodic Λ) W) := by
    refine io.mono' (ic.aestronglyMeasurable.pow 2) (hc2.mono fun z hz => ?_)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨jc, hjc⟩ := integral_fibre_sq_le (g := .periodic Λ) hP (fun x hx => (hb x hx).2) ic ic2
  have hF : eLpNorm (fibre W c) 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤
      ENNReal.ofReal √(N * A ^ 2 * Q) := by
    refine eLpNorm_two_le (integrableOn_fibre hP ic).aestronglyMeasurable jc (hjc.trans ?_)
    rw [mul_assoc N]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    have h1 := integral_mono_ae ic2 io hc2
    rw [integral_indicator hZ, integral_const_mul] at h1
    have h2 := integral_orbitMean_sq_le hd0 hS tD
    calc _ ≤ cPi d * (A ^ 2 * ∫ z in closedPts W, orbitMean W (V - V') z ^ 2
          ∂liouville (.periodic Λ) W) := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
      _ = A ^ 2 * (cPi d * ∫ z in closedPts W, orbitMean W (V - V') z ^ 2
          ∂liouville (.periodic Λ) W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  -- the sum
  have e : (fun x => resid W k h V x - resid W k h V' x)
      =ᵐ[volume.restrict (Geom.cell d (.periodic Λ))]
        (fun x => levelDensity W x * (V - V') x) + fibre W c := by
    filter_upwards [fibre_sub_ae hP i1 i2] with x hx
    rw [Pi.add_apply, ← hx, resid_eq, resid_eq, Pi.sub_apply]
    ring
  rw [eLpNorm_congr_ae e]
  refine (eLpNorm_add_le one_le_two).trans
    ((add_le_add hE hF).trans_eq ?_)
  change _ = ENNReal.ofReal (√N + √(N * A ^ 2)) * _
  rw [Real.sqrt_mul hN.le, Real.sqrt_mul (by positivity : 0 ≤ N * A ^ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Dyn

end NextOrder

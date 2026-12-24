module

public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.DefsTorus

/-!
# Ray integrals (package E2, first part)

`rayM m g x = ∫_0^∞ s^m g(sx) ds` for functions `g` with values in a normed space, so that
`rayInt g = rayM (d-1) g`.  If `g` is smooth, vanishes near `0` and decreases fast enough
(`RayGood m g`), then `rayM m g` is smooth outside `0`, its derivative is `rayM (m+1) (Dg)`, and

  `‖D^n (rayM m g)(x)‖ ≤ ∫_0^∞ s^{m+n} ‖D^n g(sx)‖ ds`.

Main results: `hasFDerivAt_rayM`, `contDiffOn_rayM`, `norm_iteratedFDeriv_rayM_le`, `rayInt_smul`,
`integrableOn_ray`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E2

variable {d : ℕ}

section General

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∫_0^∞ s^m g(sx) ds`. -/
noncomputable def rayM (m : ℕ) (g : Pos d → F) (x : Pos d) : F :=
  ∫ s in Ioi (0 : ℝ), s ^ m • g (s • x)

/-- The functions for which `rayM m g` is smooth outside `0`: `g` is smooth, `g = 0` for `|y| < 1`,
and `|D^n g(y)| ≤ C|y|^{-(m+1)-n-η}`. -/
structure RayGood (m : ℕ) (g : Pos d → F) : Prop where
  smooth : ContDiff ℝ ∞ g
  zero : ∀ y, ‖y‖ < 1 → g y = 0
  decay : ∀ n : ℕ, ∃ C η : ℝ, 0 < η ∧ ∀ y, 1 ≤ ‖y‖ →
    ‖y‖ ^ (m + 1 + n) * ‖iteratedFDeriv ℝ n g y‖ ≤ C * ‖y‖ ^ (-η)

/-- All derivatives vanish for `|y| < 1`. -/
theorem iteratedFDeriv_eq_zero_of_ball {g : Pos d → F} (h : ∀ y, ‖y‖ < 1 → g y = 0) (n : ℕ)
    {y : Pos d} (hy : ‖y‖ < 1) : iteratedFDeriv ℝ n g y = 0 := by
  have h1 : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz using h z hz
  rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
  exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (n := n)) y

theorem RayGood.fderiv {m : ℕ} {g : Pos d → F} (h : RayGood m g) :
    RayGood (m + 1) (fderiv ℝ g) where
  smooth := h.smooth.fderiv_right (by simp)
  zero := fun y hy => by
    have := iteratedFDeriv_eq_zero_of_ball h.zero 1 hy
    have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := y) (n := 0)
    rw [norm_iteratedFDeriv_zero, zero_add, this, norm_zero] at h1
    exact norm_eq_zero.1 h1
  decay := fun n => by
    obtain ⟨C, η, h1, h2⟩ := h.decay (n + 1)
    refine ⟨C, η, h1, fun y hy => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    convert h2 y hy using 3
    ring

/-- The majorant along a ray. -/
theorem norm_ray_le {m : ℕ} {g : Pos d → F} (h0 : ∀ y, ‖y‖ < 1 → g y = 0) {C η : ℝ}
    (hη : 0 < η) (hC : ∀ y, 1 ≤ ‖y‖ → ‖y‖ ^ (m + 1) * ‖g y‖ ≤ C * ‖y‖ ^ (-η))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {y : Pos d} (h1 : a ≤ ‖y‖) (h2 : ‖y‖ ≤ b) {s : ℝ}
    (hs : 0 < s) : ‖s ^ m • g (s • y)‖ ≤
      (Ioi (2 * b)⁻¹).indicator (fun s => |C| * a⁻¹ ^ (m + 1) * a ^ (-η) * s ^ (-1 - η)) s := by
  have hb : 0 < b := ha.trans_le hab
  have hy : 0 < ‖y‖ := ha.trans_le h1
  have e1 : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  by_cases h3 : 1 ≤ ‖s • y‖
  · have h4 : s ∈ Ioi (2 * b)⁻¹ := by
      rw [mem_Ioi, inv_lt_iff_one_lt_mul₀ (by positivity)]
      rw [e1] at h3
      nlinarith
    rw [indicator_of_mem h4]
    have h5 := hC _ h3
    have h6 : 0 < s * ‖y‖ := by positivity
    have h7 : ‖g (s • y)‖ ≤ |C| * (s * ‖y‖) ^ (-η) * (s * ‖y‖)⁻¹ ^ (m + 1) := by
      rw [e1] at h5
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      refine h5.trans ?_
      gcongr
      exact le_abs_self C
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc s ^ m * ‖g (s • y)‖ ≤ s ^ m * (|C| * (s * ‖y‖) ^ (-η) * (s * ‖y‖)⁻¹ ^ (m + 1)) := by
          gcongr
      _ ≤ s ^ m * (|C| * (s * a) ^ (-η) * (s * a)⁻¹ ^ (m + 1)) := by
          have h8 : (s * ‖y‖) ^ (-η) ≤ (s * a) ^ (-η) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
          gcongr
      _ = _ := by
          rw [Real.mul_rpow hs.le ha.le, mul_inv, mul_pow, sub_eq_add_neg,
            Real.rpow_add hs, Real.rpow_neg_one]
          have h9 : s ^ m * s⁻¹ ^ (m + 1) = s⁻¹ := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
          calc _ = (s ^ m * s⁻¹ ^ (m + 1)) * (|C| * a⁻¹ ^ (m + 1) * a ^ (-η) * s ^ (-η)) := by ring
            _ = _ := by rw [h9]; ring
  · rw [h0 _ (not_le.1 h3), smul_zero, norm_zero]
    refine indicator_nonneg (fun s hs' => ?_) s
    have : 0 < s := lt_trans (by positivity) hs'
    positivity

theorem integrable_majorant {b η K : ℝ} (hb : 0 < b) (hη : 0 < η) :
    Integrable ((Ioi (2 * b)⁻¹).indicator fun s : ℝ => K * s ^ (-1 - η))
      (volume.restrict (Ioi 0)) := by
  refine Integrable.mono_measure ?_ Measure.restrict_le_self
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)).const_mul K

theorem RayGood.decay_zero {m : ℕ} {g : Pos d → F} (h : RayGood m g) : ∃ C η : ℝ, 0 < η ∧ ∀ y,
    1 ≤ ‖y‖ → ‖y‖ ^ (m + 1) * ‖g y‖ ≤ C * ‖y‖ ^ (-η) := by
  obtain ⟨C, η, h1, h2⟩ := h.decay 0
  exact ⟨C, η, h1, fun y hy => by simpa using h2 y hy⟩

/-- The integrand of `rayM` is integrable. -/
theorem RayGood.integrable {m : ℕ} {g : Pos d → F} (h : RayGood m g) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => s ^ m • g (s • x)) (Ioi 0) := by
  obtain ⟨C, η, h1, h2⟩ := h.decay_zero
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine (integrable_majorant (K := |C| * ‖x‖⁻¹ ^ (m + 1) * ‖x‖ ^ (-η)) hx' h1).mono' ?_ ?_
  · have := h.smooth.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_ray_le h.zero h1 h2 hx' le_rfl le_rfl le_rfl hs

/-- **The derivative of a ray integral**: `D(rayM m g) = rayM (m+1) (Dg)`. -/
theorem hasFDerivAt_rayM [CompleteSpace F] {m : ℕ} {g : Pos d → F} (h : RayGood m g) {x : Pos d}
    (hx : x ≠ 0) : HasFDerivAt (rayM m g) (rayM (m + 1) (fderiv ℝ g) x) x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨C, η, h1, h2⟩ := h.fderiv.decay_zero
  have hc := h.smooth.continuous
  have hc' := h.fderiv.smooth.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y (s : ℝ) => s ^ m • g (s • y))
    (F' := fun y (s : ℝ) => s ^ (m + 1) • fderiv ℝ g (s • y))
    (bound := (Ioi (2 * (2 * ‖x‖))⁻¹).indicator
      fun s => |C| * (‖x‖ / 2)⁻¹ ^ (m + 1 + 1) * (‖x‖ / 2) ^ (-η) * s ^ (-1 - η))
    (Metric.ball_mem_nhds x (half_pos hx')) ?_ (h.integrable hx) ?_ ?_
    (integrable_majorant (by positivity) h1) ?_
  · exact .of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h3 := norm_sub_norm_le x y
    have h4 := norm_sub_norm_le y x
    rw [norm_sub_rev] at h3
    exact norm_ray_le h.fderiv.zero h1 h2 (half_pos hx') (by linarith) (by linarith)
      (by linarith) hs
  · filter_upwards with s y _
    have h3 : HasFDerivAt g (fderiv ℝ g (s • y)) (s • y) :=
      (h.smooth.differentiable (by simp) _).hasFDerivAt
    have h4 := (h3.comp y ((hasFDerivAt_id y).const_smul s)).const_smul (s ^ m)
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [pow_succ, smul_smul]

end General

/-- **Ray integrals are smooth outside `0`.** -/
theorem contDiffOn_rayM (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : ℕ} {g : Pos d → F}, RayGood m g → ContDiffOn ℝ n (rayM m g) {0}ᶜ := by
  induction n with
  | zero =>
    intro F _ _ _ m g h
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_rayM h hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ m g h
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
    refine ⟨fun x hx => (hasFDerivAt_rayM h hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih h.fderiv).congr fun x hx => (hasFDerivAt_rayM h hx).fderiv

theorem contDiffAt_rayM {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : ℕ} {g : Pos d → F} (h : RayGood m g) {x : Pos d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (rayM m g) x :=
  (contDiffOn_infty.2 fun n => contDiffOn_rayM n h).contDiffAt (isOpen_compl_singleton.mem_nhds hx)

/-- **Derivatives of a ray integral**: `‖D^n(rayM m g)(x)‖ ≤ ∫_0^∞ s^{m+n}‖D^n g(sx)‖ds`. -/
theorem norm_iteratedFDeriv_rayM_le (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {g : Pos d → F}, RayGood m g →
    ∀ {x : Pos d}, x ≠ 0 → ‖iteratedFDeriv ℝ n (rayM m g) x‖ ≤
      ∫ s in Ioi (0 : ℝ), s ^ (m + n) * ‖iteratedFDeriv ℝ n g (s • x)‖ := by
  induction n with
  | zero =>
    intro F _ _ _ m g h x hx
    rw [norm_iteratedFDeriv_zero]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [norm_smul, norm_iteratedFDeriv_zero, add_zero]
    rw [Real.norm_of_nonneg (pow_nonneg (le_of_lt hs) _)]
  | succ n ih =>
    intro F _ _ _ m g h x hx
    have h1 : fderiv ℝ (rayM m g) =ᶠ[𝓝 x] rayM (m + 1) (fderiv ℝ g) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
        using (hasFDerivAt_rayM h hy).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (h1.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (ih h.fderiv hx).trans (le_of_eq ?_)
    simp only [norm_iteratedFDeriv_fderiv]
    ring_nf

/-- The quantitative form at a unit vector: if `|y|^{m+1+n}|D^n g(y)| ≤ A|y|^{-η}` for `|y| ≥ 1`,
then `‖D^n(rayM m g)(ω)‖ ≤ A/η` for `|ω| = 1`. -/
theorem norm_iteratedFDeriv_rayM_le_div {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {g : Pos d → F} (h : RayGood m g) (n : ℕ)
    {A η : ℝ} (hη : 0 < η) (hA : ∀ y, 1 ≤ ‖y‖ →
      ‖y‖ ^ (m + 1 + n) * ‖iteratedFDeriv ℝ n g y‖ ≤ A * ‖y‖ ^ (-η)) {x : Pos d} (hx : ‖x‖ = 1) :
    ‖iteratedFDeriv ℝ n (rayM m g) x‖ ≤ A / η := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hi : IntegrableOn (fun t : ℝ => A * t ^ (-1 - η)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul A
  have hc := h.smooth.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)
  have h1 : ∀ s ∈ Ioi (0 : ℝ), s ^ (m + n) * ‖iteratedFDeriv ℝ n g (s • x)‖ ≤
      (Ici (1 : ℝ)).indicator (fun t => A * t ^ (-1 - η)) s := fun s hs => by
    have hs : 0 < s := hs
    have e1 : ‖s • x‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hx, mul_one]
    by_cases h2 : 1 ≤ s
    · rw [indicator_of_mem (mem_Ici.2 h2)]
      have h3 := hA (s • x) (e1.symm ▸ h2)
      rw [e1] at h3
      have h4 : s ^ (m + 1 + n) = s * s ^ (m + n) := by ring
      rw [h4, mul_assoc, ← le_div_iff₀' hs] at h3
      refine h3.trans (le_of_eq ?_)
      rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one]
      ring
    · rw [indicator_of_notMem (by simpa using h2), iteratedFDeriv_eq_zero_of_ball h.zero n
        (by rw [e1]; exact not_le.1 h2)]
      simp
  calc _ ≤ ∫ s in Ioi (0 : ℝ), s ^ (m + n) * ‖iteratedFDeriv ℝ n g (s • x)‖ :=
        norm_iteratedFDeriv_rayM_le n h hx0
    _ ≤ ∫ s in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator (fun t => A * t ^ (-1 - η)) s := by
        have hj : IntegrableOn ((Ici (1 : ℝ)).indicator fun t => A * t ^ (-1 - η)) (Ioi 0) :=
          ((integrable_indicator_iff measurableSet_Ici).2 hi).integrableOn
        refine setIntegral_mono_on (hj.mono' ?_ ?_) hj measurableSet_Ioi h1
        · exact Continuous.aestronglyMeasurable (by fun_prop)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hs) _) (norm_nonneg _))]
          exact h1 s hs
    _ = A / η := by
        rw [setIntegral_indicator measurableSet_Ici,
          inter_eq_self_of_subset_right (fun s hs => lt_of_lt_of_le one_pos hs),
          integral_Ici_eq_integral_Ioi, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
        have : -1 - η + 1 = -η := by ring
        rw [this, neg_div_neg_eq]
        ring

/-! ## Real functions, `rayInt` -/

theorem rayInt_eq (g : Pos d → ℝ) : rayInt g = rayM (d - 1) g := by
  funext x
  simp only [rayInt, rayM, smul_eq_mul, mul_comm]

/-- `rayInt g` is homogeneous of degree `-d`. -/
theorem rayInt_smul (hd : 1 ≤ d) (g : Pos d → ℝ) (x : Pos d) {t : ℝ} (ht : 0 < t) :
    rayInt g (t • x) = (t ^ d)⁻¹ * rayInt g x := by
  have h1 := integral_comp_mul_right_Ioi (fun s : ℝ => g (s • x) * s ^ (d - 1)) 0 ht
  simp only [zero_mul, smul_eq_mul] at h1
  rw [rayInt, rayInt]
  have h2 : ∀ s : ℝ, g (s • t • x) * s ^ (d - 1) =
      (t ^ (d - 1))⁻¹ * (g ((s * t) • x) * (s * t) ^ (d - 1)) := fun s => by
    rw [smul_smul, mul_pow]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, h1, ← mul_assoc, ← mul_inv, ← pow_succ, Nat.sub_add_cancel hd]

/-- A continuous function with `|g(y)| ≤ C(1+|y|)^{-d-η}` is integrable along rays. -/
theorem integrableOn_ray (hd : 1 ≤ d) {g : Pos d → ℝ} (hg : Continuous g) {C η : ℝ} (hη : 0 < η)
    (hC : ∀ y, |g y| ≤ C * (1 + ‖y‖) ^ (-(d + η) : ℝ)) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => g (s • x) * s ^ (d - 1)) (Ioi 0) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hc : Continuous fun s : ℝ => g (s • x) * s ^ (d - 1) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union (hc.integrableOn_Ioc) ?_
  refine ((integrableOn_Ioi_rpow_of_lt (a := -1 - η) (by linarith) one_pos).const_mul
    (C * ‖x‖ ^ (-(d + η) : ℝ))).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := one_pos.trans hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
  have h1 : (1 + ‖s • x‖) ^ (-(d + η) : ℝ) ≤ s ^ (-(d + η) : ℝ) * ‖x‖ ^ (-(d + η) : ℝ) := by
    rw [← Real.mul_rpow hs0.le hx'.le, norm_smul, Real.norm_of_nonneg hs0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by have : (0 : ℝ) ≤ d := d.cast_nonneg
          linarith)
  have h2 : s ^ (-(d + η) : ℝ) * s ^ (d - 1) = s ^ (-1 - η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0]
    push_cast [Nat.cast_sub hd]
    ring_nf
  calc |g (s • x)| * s ^ (d - 1) ≤
        C * (s ^ (-(d + η) : ℝ) * ‖x‖ ^ (-(d + η) : ℝ)) * s ^ (d - 1) := by
        gcongr
        exact (hC _).trans (by gcongr)
    _ = C * ‖x‖ ^ (-(d + η) : ℝ) * (s ^ (-(d + η) : ℝ) * s ^ (d - 1)) := by ring
    _ = _ := by rw [h2]

end NextOrder.OneTheorem.Upper.E2

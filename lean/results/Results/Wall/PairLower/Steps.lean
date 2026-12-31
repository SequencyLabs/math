import Results.Wall.Defs

/-! The one-variable smooth steps used by the cut-offs of package A45. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Results.Wall.PL

/-- A smooth function with values in `[0,1]` whose first two derivatives are bounded by `B`. -/
structure Step (φ : ℝ → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nn : ∀ t, 0 ≤ φ t
  le : ∀ t, φ t ≤ 1
  d1 : ∀ t, |deriv φ t| ≤ B
  d2 : ∀ t, |deriv (deriv φ) t| ≤ B

/-- A function that is constant near a point has vanishing derivatives there. -/
theorem deriv_zero_of_ev {φ : ℝ → ℝ} {c t : ℝ} (h : φ =ᶠ[𝓝 t] fun _ => c) :
    deriv φ t = 0 ∧ deriv (deriv φ) t = 0 := by
  have h1 : deriv φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, deriv_const]
  exact ⟨h1.eq_of_nhds, by rw [h1.deriv_eq, deriv_const]⟩

/-- Constant on `(-∞, a]`. -/
theorem deriv_zero_left {φ : ℝ → ℝ} {a c t : ℝ} (h : ∀ x ≤ a, φ x = c) (ht : t < a) :
    deriv φ t = 0 ∧ deriv (deriv φ) t = 0 :=
  deriv_zero_of_ev (c := c) (by
    filter_upwards [Iio_mem_nhds ht] with y hy using h y (le_of_lt hy))

/-- Constant on `[b, ∞)`. -/
theorem deriv_zero_right {φ : ℝ → ℝ} {b c t : ℝ} (h : ∀ x, b ≤ x → φ x = c) (ht : b < t) :
    deriv φ t = 0 ∧ deriv (deriv φ) t = 0 :=
  deriv_zero_of_ev (c := c) (by
    filter_upwards [Ioi_mem_nhds ht] with y hy using h y (le_of_lt hy))

/-- A smooth `[0,1]`-valued function that is constant outside an interval is a step. -/
theorem step_of {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1)
    {a b ca cb : ℝ} (ha : ∀ x ≤ a, φ x = ca) (hb : ∀ x, b ≤ x → φ x = cb) :
    ∃ B, 0 ≤ B ∧ Step φ B := by
  have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hs).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hd).2
  have supp : ∀ t, t ∉ Set.Icc a b → deriv φ t = 0 ∧ deriv (deriv φ) t = 0 := by
    intro t ht
    rcases lt_or_ge t a with h | h
    · exact deriv_zero_left ha h
    · exact deriv_zero_right hb (lt_of_not_ge fun h' => ht ⟨h, h'⟩)
  have c1 : HasCompactSupport (deriv φ) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => (supp t ht).1
  have c2 : HasCompactSupport (deriv (deriv φ)) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => (supp t ht).2
  obtain ⟨B1, hB1⟩ := c1.exists_bound_of_continuous hd.continuous
  obtain ⟨B2, hB2⟩ := c2.exists_bound_of_continuous hdd.continuous
  refine ⟨max 0 (max B1 B2), le_max_left _ _, ⟨hs, h0, h1, fun t => ?_, fun t => ?_⟩⟩
  · exact (hB1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB2 t).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `0` for `t ≤ 1`, `1` for `t ≥ 2`. -/
def th1 (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- `1` for `q ≤ δ/2`, `0` for `q ≥ 3δ/4`. -/
def th2 (δ q : ℝ) : ℝ := Real.smoothTransition ((3 * δ / 4 - q) / (δ / 4))

/-- `0` for `t ≤ 1/2`, `1` on `[1,2]`, `0` for `t ≥ 4`. -/
def al (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) * Real.smoothTransition ((4 - t) / 2)

/-- `1` for `q ≤ δ`, `0` for `q ≥ 2δ`. -/
def be (δ q : ℝ) : ℝ := Real.smoothTransition ((2 * δ - q) / δ)

/-- `th1` vanishes up to `1`. -/
theorem th1_zero {t : ℝ} (h : t ≤ 1) : th1 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `th1` is one from `2`. -/
theorem th1_one {t : ℝ} (h : 2 ≤ t) : th1 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `th2` is one up to `δ/2`. -/
theorem th2_one {δ q : ℝ} (hδ : 0 < δ) (h : q ≤ δ / 2) : th2 δ q = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)

/-- `th2` vanishes from `3δ/4`. -/
theorem th2_zero {δ q : ℝ} (hδ : 0 < δ) (h : 3 * δ / 4 ≤ q) : th2 δ q = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- `al` vanishes up to `1/2`. -/
theorem al_zero {t : ℝ} (h : t ≤ 1 / 2) : al t = 0 := by
  rw [al, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- `al` vanishes from `4`. -/
theorem al_zero' {t : ℝ} (h : 4 ≤ t) : al t = 0 := by
  rw [al, Real.smoothTransition.zero_of_nonpos (x := (4 - t) / 2) (by linarith), mul_zero]

/-- `al` is one on `[1,2]`. -/
theorem al_one {t : ℝ} (h : 1 ≤ t) (h' : t ≤ 2) : al t = 1 := by
  rw [al, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- `be` is one up to `δ`. -/
theorem be_one {δ q : ℝ} (hδ : 0 < δ) (h : q ≤ δ) : be δ q = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)

/-- `be` vanishes from `2δ`. -/
theorem be_zero {δ q : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ q) : be δ q = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- `th1` is a step. -/
theorem th1_step : ∃ B, 0 ≤ B ∧ Step th1 B :=
  step_of (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun _ => Real.smoothTransition.nonneg _) (fun _ => Real.smoothTransition.le_one _)
    (a := 1) (b := 2) (fun _ h => th1_zero h) (fun _ h => th1_one h)

/-- `th2` is a step. -/
theorem th2_step {δ : ℝ} (hδ : 0 < δ) : ∃ B, 0 ≤ B ∧ Step (th2 δ) B :=
  step_of (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))
    (fun _ => Real.smoothTransition.nonneg _) (fun _ => Real.smoothTransition.le_one _)
    (a := δ / 2) (b := 3 * δ / 4) (fun _ h => th2_one hδ h) (fun _ h => th2_zero hδ h)

/-- `al` is a step. -/
theorem al_step : ∃ B, 0 ≤ B ∧ Step al B :=
  step_of
    ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
    (fun _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (fun _ => by
      refine le_trans (mul_le_mul (Real.smoothTransition.le_one _)
        (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one) ?_
      rw [one_mul])
    (a := 1 / 2) (b := 4) (fun _ h => al_zero h) (fun _ h => al_zero' h)

/-- `be` is a step. -/
theorem be_step {δ : ℝ} (hδ : 0 < δ) : ∃ B, 0 ≤ B ∧ Step (be δ) B :=
  step_of (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))
    (fun _ => Real.smoothTransition.nonneg _) (fun _ => Real.smoothTransition.le_one _)
    (a := δ) (b := 2 * δ) (fun _ h => be_one hδ h) (fun _ h => be_zero hδ h)

/-- The Carleman weight `-log q + q` decreases on `(0,1]`. -/
theorem phi_anti {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) (hq : q ≤ 1) :
    -Real.log q + q ≤ -Real.log a + a := by
  have hq0 : 0 < q := ha.trans_le haq
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hq0 ha)
  rw [Real.log_div hq0.ne' ha.ne', inv_div] at h
  have h2 : q - a ≤ 1 - a / q := by
    rw [one_sub_div hq0.ne', le_div_iff₀ hq0]
    exact mul_le_of_le_one_right (by linarith) hq
  linarith

end Results.Wall.PL

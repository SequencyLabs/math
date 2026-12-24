/-
Elementary inequalities between two points, for the return from almost states to states.
-/
module

public import Determinant.Round
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Two-point inequalities

The angle `ang e f = min (π/2) (4 √(|e| + f))` of `Determinant/Round.lean` mixes a field `S` with
`‖S‖² = h² (1 + e)` and a second field of length `h`.  All estimates compare the values at two
points; a prime marks the value at the second point.  There is no integral and no derivative in
this file.

* `ang_nonneg`, `ang_le`, `sin_ang_sq_le`, `le_sin_ang_sq`, `le_sin_ang_sq_of_le`: size of the
  angle;
* `ang_sub_sq_le`, `mul_quot_sub_sq_le`, `mul_ang_sub_sq_le`: differences of the angle;
* `norm_cutFac_smul`, `cutFac_sq_add_le`, `one_sub_cutFac_sq_le`: the factor `h cos(ang) / ‖S‖`;
* `norm_radial_sub_sq_le`, `rotate_sub_sq_le`: change of the length, and rotation of a pair.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Determinant

/-! ## The size of the angle (C1) -/

section Angle

variable {e f e' f' t : ℝ}

/-- The angle is not negative. -/
theorem ang_nonneg (e f : ℝ) : 0 ≤ ang e f := le_min (by positivity) (by positivity)

/-- The angle is at most `π/2`. -/
theorem ang_le (e f : ℝ) : ang e f ≤ Real.pi / 2 := min_le_left _ _

/-- The cosine of the angle is not negative. -/
theorem cos_ang_nonneg (e f : ℝ) : 0 ≤ Real.cos (ang e f) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [ang_nonneg e f, Real.pi_pos]) (ang_le e f)

/-- The sine of the angle is not negative. -/
theorem sin_ang_nonneg (e f : ℝ) : 0 ≤ Real.sin (ang e f) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg e f) (by linarith [ang_le e f, Real.pi_pos])

/-- The angle is a continuous function of `e` and `f`. -/
theorem continuous_ang : Continuous fun p : ℝ × ℝ => ang p.1 p.2 := by
  unfold ang
  fun_prop

/-- The angle of two measurable functions is measurable. -/
theorem measurable_ang {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun x => ang (u x) (v x) :=
  continuous_ang.measurable.comp (hu.prodMk hv)

/-- `sin(ang)² ≤ 16 (|e| + f)`. -/
theorem sin_ang_sq_le (e : ℝ) (hf : 0 ≤ f) : Real.sin (ang e f) ^ 2 ≤ 16 * (|e| + f) := by
  have h1 : Real.sin (ang e f) ≤ 4 * √(|e| + f) :=
    (Real.sin_le (ang_nonneg e f)).trans (min_le_right _ _)
  calc Real.sin (ang e f) ^ 2 ≤ (4 * √(|e| + f)) ^ 2 :=
        pow_le_pow_left₀ (sin_ang_nonneg e f) h1 2
    _ = 16 * (|e| + f) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- `6 (|e| + f) ≤ sin(ang)²` if the angle is less than `π/2`. -/
theorem le_sin_ang_sq (e : ℝ) (hf : 0 ≤ f) (h : ang e f < Real.pi / 2) :
    6 * (|e| + f) ≤ Real.sin (ang e f) ^ 2 := by
  have h1 : ang e f = 4 * √(|e| + f) := by
    rcases min_choice (Real.pi / 2) (4 * √(|e| + f)) with h2 | h2
    · exact absurd h2 h.ne
    · exact h2
  have h2 : 2 / Real.pi * ang e f ≤ Real.sin (ang e f) :=
    Real.mul_le_sin (ang_nonneg e f) (ang_le e f)
  have h3 : 0 ≤ 2 / Real.pi * ang e f := mul_nonneg (by positivity) (ang_nonneg e f)
  have h4 : (2 / Real.pi * ang e f) ^ 2 = 64 / Real.pi ^ 2 * (|e| + f) := by
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]
    ring
  have h5 : Real.pi ^ 2 ≤ 32 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h6 : 6 ≤ 64 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc 6 * (|e| + f) ≤ 64 / Real.pi ^ 2 * (|e| + f) := by gcongr
    _ = (2 / Real.pi * ang e f) ^ 2 := h4.symm
    _ ≤ _ := pow_le_pow_left₀ h3 h2 2

/-- The angle is `π/2`, or `6 (|e| + f) ≤ sin(ang)²`. -/
theorem ang_eq_or_le (e : ℝ) (hf : 0 ≤ f) :
    ang e f = Real.pi / 2 ∨ 6 * (|e| + f) ≤ Real.sin (ang e f) ^ 2 :=
  (ang_le e f).eq_or_lt.imp id (le_sin_ang_sq e hf)

/-- `t ≤ sin(ang)²` for `t ≤ 1`, `t ≤ f`. -/
theorem le_sin_ang_sq_of_le (e : ℝ) (hf : 0 ≤ f) (h1 : t ≤ 1) (ht : t ≤ f) :
    t ≤ Real.sin (ang e f) ^ 2 := by
  rcases ang_eq_or_le e hf with h | h
  · rw [h, Real.sin_pi_div_two]
    linarith
  · linarith [abs_nonneg e]

/-- The angle is `π/2` if `|e| ≥ 1/6`. -/
theorem ang_eq_of_le_abs (hf : 0 ≤ f) (he : 1 / 6 ≤ |e|) : ang e f = Real.pi / 2 := by
  rcases ang_eq_or_le e hf with h | h
  · exact h
  · have h1 : Real.sin (ang e f) ^ 2 = 1 := by
      refine le_antisymm (Real.sin_sq_le_one _) ?_
      linarith
    have h2 : Real.cos (ang e f) = 0 := by
      have := Real.sin_sq_add_cos_sq (ang e f)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    by_contra h3
    have h4 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ang_nonneg e f, Real.pi_pos], lt_of_le_of_ne (ang_le e f) h3⟩
    exact h4.ne' h2

/-! ## Differences of the angle (C2, C3) -/

/-- `(√r - √r')² ≤ (r - r')² / max f f'` if `f ≤ r`, `f' ≤ r'`. -/
theorem sqrt_sub_sqrt_sq_le {r r' : ℝ} (hf : 0 < f) (hf' : 0 < f') (h : f ≤ r) (h' : f' ≤ r') :
    (√r - √r') ^ 2 ≤ (r - r') ^ 2 / max f f' := by
  have hr : 0 < r := hf.trans_le h
  have hr' : 0 < r' := hf'.trans_le h'
  have h1 : (r - r') ^ 2 = (√r - √r') ^ 2 * (√r + √r') ^ 2 := by
    have e1 := Real.sq_sqrt hr.le
    have e2 := Real.sq_sqrt hr'.le
    rw [← mul_pow]
    congr 1
    linear_combination e2 - e1
  have h2 : max f f' ≤ (√r + √r') ^ 2 := by
    have e1 := Real.sq_sqrt hr.le
    have e2 := Real.sq_sqrt hr'.le
    have e3 : 0 ≤ √r * √r' := by positivity
    refine max_le ?_ ?_ <;> nlinarith
  rw [le_div_iff₀ (lt_max_of_lt_left hf), h1]
  gcongr

/-- **Difference of two angles.** -/
theorem ang_sub_sq_le (e e' : ℝ) (hf : 0 < f) (hf' : 0 < f') :
    (ang e f - ang e' f') ^ 2 ≤ 32 * ((e - e') ^ 2 + (f - f') ^ 2) / max f f' := by
  have hm : 0 < max f f' := lt_max_of_lt_left hf
  have h1 : |ang e f - ang e' f'| ≤ |4 * √(|e| + f) - 4 * √(|e'| + f')| := by
    have := abs_min_sub_min_le_max (Real.pi / 2) (4 * √(|e| + f)) (Real.pi / 2) (4 * √(|e'| + f'))
    simpa [ang] using this
  have h2 := sqrt_sub_sqrt_sq_le hf hf' (r := |e| + f) (r' := |e'| + f')
    (by linarith [abs_nonneg e]) (by linarith [abs_nonneg e'])
  have h3 : (|e| + f - (|e'| + f')) ^ 2 ≤ 2 * ((e - e') ^ 2 + (f - f') ^ 2) := by
    have h4 : (|e| - |e'|) ^ 2 ≤ (e - e') ^ 2 := sq_le_sq.2 (abs_abs_sub_abs_le e e')
    nlinarith [sq_nonneg (|e| - |e'| - (f - f'))]
  calc (ang e f - ang e' f') ^ 2 ≤ (4 * √(|e| + f) - 4 * √(|e'| + f')) ^ 2 := sq_le_sq.2 h1
    _ = 16 * (√(|e| + f) - √(|e'| + f')) ^ 2 := by ring
    _ ≤ 16 * ((2 * ((e - e') ^ 2 + (f - f') ^ 2)) / max f f') := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

end Angle

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quotients of two vectors by their majorants `h`, `h'`. -/
theorem mul_norm_quot_sub_sq_le {w w' : E} {h h' : ℝ} (hw : ‖w‖ ≤ h) (hw' : ‖w'‖ ≤ h') :
    h * h' * ‖h⁻¹ • w - h'⁻¹ • w'‖ ^ 2 ≤ 2 * (‖w - w'‖ ^ 2 + (h - h') ^ 2) := by
  have key {w w' : E} {h h' : ℝ} (hw' : ‖w'‖ ≤ h') (h0 : 0 < h') (hle : h' ≤ h) :
      h * h' * ‖h⁻¹ • w - h'⁻¹ • w'‖ ^ 2 ≤ 2 * (‖w - w'‖ ^ 2 + (h - h') ^ 2) := by
    have h1 : 0 < h := h0.trans_le hle
    have h2 : h⁻¹ • w - h'⁻¹ • w' = h⁻¹ • ((w - w') - ((h - h') / h') • w') := by
      rw [smul_sub, smul_sub, smul_smul, sub_sub, ← add_smul]
      congr 2
      field_simp
      ring
    have h3 : ‖(w - w') - ((h - h') / h') • w'‖ ≤ ‖w - w'‖ + (h - h') := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.2 hle) h0.le)]
      gcongr
      calc (h - h') / h' * ‖w'‖ ≤ (h - h') / h' * h' := by
            have := sub_nonneg.2 hle
            gcongr
        _ = h - h' := div_mul_cancel₀ _ h0.ne'
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1), mul_pow]
    have h4 : h * h' * (h⁻¹ ^ 2 * ‖(w - w') - ((h - h') / h') • w'‖ ^ 2) =
        h' / h * ‖(w - w') - ((h - h') / h') • w'‖ ^ 2 := by field_simp
    rw [h4]
    calc _ ≤ 1 * (‖w - w'‖ + (h - h')) ^ 2 := by
          gcongr
          exact (div_le_one h1).2 hle
      _ ≤ _ := by nlinarith [sq_nonneg (‖w - w'‖ - (h - h'))]
  have h0 : 0 ≤ h := (norm_nonneg w).trans hw
  have h0' : 0 ≤ h' := (norm_nonneg w').trans hw'
  have hR : 0 ≤ 2 * (‖w - w'‖ ^ 2 + (h - h') ^ 2) := by positivity
  rcases h0.eq_or_lt with h1 | h1
  · simpa [← h1] using hR
  rcases h0'.eq_or_lt with h2 | h2
  · simpa [← h2] using hR
  rcases le_total h' h with h3 | h3
  · exact key hw' h2 h3
  · have h4 := key (w := w') hw h1 h3
    rw [norm_sub_rev, norm_sub_rev w w', mul_comm h h']
    linarith [sq_nonneg (h - h')]

/-- **Difference of `f = κ ‖w‖² / h² + t`.** -/
theorem mul_quot_sub_sq_le {w w' : E} {h h' κ t : ℝ} (hw : ‖w‖ ≤ h) (hw' : ‖w'‖ ≤ h')
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    h * h' * ((κ * ‖w‖ ^ 2 / h ^ 2 + t - (κ * ‖w'‖ ^ 2 / h' ^ 2 + t)) ^ 2 /
      max (κ * ‖w‖ ^ 2 / h ^ 2 + t) (κ * ‖w'‖ ^ 2 / h' ^ 2 + t)) ≤
        8 * κ * (‖w - w'‖ ^ 2 + (h - h') ^ 2) := by
  have h0 : 0 ≤ h := (norm_nonneg w).trans hw
  have h0' : 0 ≤ h' := (norm_nonneg w').trans hw'
  set a := ‖h⁻¹ • w‖ with ha
  set a' := ‖h'⁻¹ • w'‖ with ha'
  have e1 : κ * ‖w‖ ^ 2 / h ^ 2 = κ * a ^ 2 := by
    rw [ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have e2 : κ * ‖w'‖ ^ 2 / h' ^ 2 = κ * a' ^ 2 := by
    rw [ha', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [e1, e2]
  set m := max (κ * a ^ 2 + t) (κ * a' ^ 2 + t) with hm
  have hm1 : κ * a ^ 2 ≤ m := (le_add_of_nonneg_right ht).trans (le_max_left _ _)
  have hm2 : κ * a' ^ 2 ≤ m := (le_add_of_nonneg_right ht).trans (le_max_right _ _)
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ κ * a ^ 2).trans hm1
  have h1 : (κ * a ^ 2 + t - (κ * a' ^ 2 + t)) ^ 2 / m ≤ 4 * κ * (a - a') ^ 2 := by
    refine div_le_of_le_mul₀ hm0 (by positivity) ?_
    have h2 : (κ * a ^ 2 + t - (κ * a' ^ 2 + t)) ^ 2 =
        κ * (a - a') ^ 2 * (κ * (a + a') ^ 2) := by ring
    have h3 : κ * (a + a') ^ 2 ≤ 4 * m := by nlinarith [mul_nonneg hκ (sq_nonneg (a - a'))]
    calc _ = κ * (a - a') ^ 2 * (κ * (a + a') ^ 2) := h2
      _ ≤ κ * (a - a') ^ 2 * (4 * m) := by gcongr
      _ = _ := by ring
  have h2 : (a - a') ^ 2 ≤ ‖h⁻¹ • w - h'⁻¹ • w'‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  calc _ ≤ h * h' * (4 * κ * ‖h⁻¹ • w - h'⁻¹ • w'‖ ^ 2) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 4 * κ * (h * h' * ‖h⁻¹ • w - h'⁻¹ • w'‖ ^ 2) := by ring
    _ ≤ 4 * κ * (2 * (‖w - w'‖ ^ 2 + (h - h') ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_norm_quot_sub_sq_le hw hw') (by positivity)
    _ = _ := by ring

/-- **Difference of the angles, with the weight `h h'`**, for `f = κ ‖w‖² / h² + t`. -/
theorem mul_ang_sub_sq_le {w w' : E} {h h' κ t : ℝ} (hw : ‖w‖ ≤ h) (hw' : ‖w'‖ ≤ h')
    (hκ : 0 ≤ κ) (ht : 0 < t) (e e' : ℝ) :
    h * h' * (ang e (κ * ‖w‖ ^ 2 / h ^ 2 + t) - ang e' (κ * ‖w'‖ ^ 2 / h' ^ 2 + t)) ^ 2 ≤
      32 * (h * h' * (e - e') ^ 2 /
        max (κ * ‖w‖ ^ 2 / h ^ 2 + t) (κ * ‖w'‖ ^ 2 / h' ^ 2 + t)) +
      256 * κ * (‖w - w'‖ ^ 2 + (h - h') ^ 2) := by
  have h0 : 0 ≤ h := (norm_nonneg w).trans hw
  have h0' : 0 ≤ h' := (norm_nonneg w').trans hw'
  have h1 := mul_quot_sub_sq_le hw hw' hκ ht.le
  have h2 := ang_sub_sq_le e e' (f := κ * ‖w‖ ^ 2 / h ^ 2 + t)
    (f' := κ * ‖w'‖ ^ 2 / h' ^ 2 + t) (by positivity) (by positivity)
  set f := κ * ‖w‖ ^ 2 / h ^ 2 + t
  set f' := κ * ‖w'‖ ^ 2 / h' ^ 2 + t
  calc _ ≤ h * h' * (32 * ((e - e') ^ 2 + (f - f') ^ 2) / max f f') := by gcongr
    _ = 32 * (h * h' * (e - e') ^ 2 / max f f') +
        32 * (h * h' * ((f - f') ^ 2 / max f f')) := by ring
    _ ≤ _ := by linarith

end Quotient

/-! ## The factor `h cos(ang) / ‖S‖` (C4) -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] {S : E} {h e f : ℝ}

/-- The factor is not negative. -/
theorem cutFac_nonneg (S : E) (hh : 0 ≤ h) (e f : ℝ) : 0 ≤ h * Real.cos (ang e f) / ‖S‖ :=
  div_nonneg (mul_nonneg hh (cos_ang_nonneg e f)) (norm_nonneg S)

/-- Where `S = 0` and `h > 0`, the angle is `π/2`; so `h cos(ang) = 0` where `S = 0`. -/
theorem mul_cos_ang_eq_zero (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) (h0 : S = 0) :
    h * Real.cos (ang e f) = 0 := by
  rw [h0, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hS
  rcases hS with h1 | h1
  · rw [pow_eq_zero_iff two_ne_zero |>.1 h1, zero_mul]
  · have h2 : 1 / 6 ≤ |e| := by
      rw [show e = -1 by linarith]
      norm_num
    rw [ang_eq_of_le_abs hf h2, Real.cos_pi_div_two, mul_zero]

/-- The length of `(h cos(ang) / ‖S‖) S`. -/
theorem norm_cutFac_smul [NormedSpace ℝ E] (hh : 0 ≤ h) (hf : 0 ≤ f)
    (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) :
    ‖(h * Real.cos (ang e f) / ‖S‖) • S‖ = h * Real.cos (ang e f) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutFac_nonneg S hh e f)]
  by_cases h0 : S = 0
  · rw [mul_cos_ang_eq_zero hf hS h0]
    simp
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)

/-- The square of the factor, where `S ≠ 0`. -/
theorem cutFac_sq_mul (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) (h0 : S ≠ 0) :
    (h * Real.cos (ang e f) / ‖S‖) ^ 2 * (1 + e) = 1 - Real.sin (ang e f) ^ 2 := by
  have h1 : 0 < ‖S‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have h2 : h ^ 2 ≠ 0 := by
    intro h3
    rw [hS, h3, zero_mul] at h1
    exact h1.false
  have h3 : 1 + e ≠ 0 := by
    intro h3
    rw [hS, h3, mul_zero] at h1
    exact h1.false
  have h4 : h ≠ 0 := fun h4 => h2 (by rw [h4]; ring)
  rw [div_pow, hS, ← Real.cos_sq']
  field_simp

/-- **The factor and the sine:** `c² + sin(ang)² / 2 ≤ 1` for `c = h cos(ang) / ‖S‖`. -/
theorem cutFac_sq_add_le (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) :
    (h * Real.cos (ang e f) / ‖S‖) ^ 2 + Real.sin (ang e f) ^ 2 / 2 ≤ 1 := by
  have h1 := Real.sin_sq_le_one (ang e f)
  by_cases h0 : S = 0
  · rw [h0, norm_zero, div_zero]
    linarith
  rcases ang_eq_or_le e hf with h2 | h2
  · rw [h2, Real.cos_pi_div_two, mul_zero, zero_div]
    norm_num
  have h3 := cutFac_sq_mul (f := f) hS h0
  set c := h * Real.cos (ang e f) / ‖S‖
  set δ := Real.sin (ang e f) ^ 2
  have h4 : 1 - δ / 2 ≤ 1 + e := by linarith [neg_abs_le e, abs_nonneg e]
  have h5 : c ^ 2 * (1 - δ / 2) ≤ (1 - δ / 2) * (1 - δ / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg c), sq_nonneg δ]
  linarith [le_of_mul_le_mul_right h5 (by linarith)]

/-- The factor is at most one. -/
theorem cutFac_le_one (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) :
    h * Real.cos (ang e f) / ‖S‖ ≤ 1 := by
  have h1 := cutFac_sq_add_le hf hS
  nlinarith [sq_nonneg (Real.sin (ang e f))]

/-- `h cos(ang) ≤ ‖S‖`. -/
theorem mul_cos_ang_le_norm (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e)) :
    h * Real.cos (ang e f) ≤ ‖S‖ := by
  by_cases h0 : S = 0
  · rw [mul_cos_ang_eq_zero hf hS h0]
    positivity
  · exact (div_le_one (norm_pos_iff.2 h0)).1 (cutFac_le_one hf hS)

/-- **The factor is close to one where the angle is small.** -/
theorem one_sub_cutFac_sq_le (hh : 0 < h) (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e))
    (hs : Real.sin (ang e f) ^ 2 ≤ 1 / 2) :
    1 - (h * Real.cos (ang e f) / ‖S‖) ^ 2 ≤
      3 * Real.sin (ang e f) ^ 2 * (h * Real.cos (ang e f) / ‖S‖) ^ 2 := by
  have h2 : 6 * (|e| + f) ≤ Real.sin (ang e f) ^ 2 := by
    rcases ang_eq_or_le e hf with h2 | h2
    · rw [h2, Real.sin_pi_div_two] at hs
      norm_num at hs
    · exact h2
  have h0 : S ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hS
    rcases hS with h1 | h1
    · exact (pow_pos hh 2).ne' h1
    · rw [show e = -1 by linarith] at h2 hs
      norm_num at h2
      linarith
  have h3 := cutFac_sq_mul (f := f) hS h0
  set c := h * Real.cos (ang e f) / ‖S‖
  set δ := Real.sin (ang e f) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := sq_nonneg _
  have h4 : e ≤ δ / 6 := by linarith [le_abs_self e]
  have h5 : c ^ 2 * (1 + e) ≤ c ^ 2 * (1 + δ / 6) := by gcongr
  -- `1 - δ ≤ c² (1 + δ/6)`, so `c² ≥ 6/13`
  have h6 : 6 / 13 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
  nlinarith

variable [InnerProductSpace ℝ E]

/-- The factor in a quadratic form: `⟪a, S⟫² - ⟪a, c S⟫² ≤ 3 sin(ang)² ⟪a, c S⟫²` where
`sin(ang)² ≤ 1/2`.  Valid for `h = 0` too. -/
theorem inner_sq_sub_cutFac_le (a : E) (hh : 0 ≤ h) (hf : 0 ≤ f) (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e))
    (hs : Real.sin (ang e f) ^ 2 ≤ 1 / 2) :
    ⟪a, S⟫_ℝ ^ 2 - ⟪a, (h * Real.cos (ang e f) / ‖S‖) • S⟫_ℝ ^ 2 ≤
      3 * Real.sin (ang e f) ^ 2 * ⟪a, (h * Real.cos (ang e f) / ‖S‖) • S⟫_ℝ ^ 2 := by
  rcases hh.eq_or_lt with h0 | h0
  · have h1 : S = 0 := by
      rw [← h0] at hS
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hS))
    simp [h1]
  · have h1 := mul_le_mul_of_nonneg_right (one_sub_cutFac_sq_le h0 hf hS hs) (sq_nonneg ⟪a, S⟫_ℝ)
    rw [inner_smul_right]
    linarith

end Cut

/-- Cauchy-Schwarz for the mixed field: `(c a + s b)² ≤ a² + b² / η` if `c² + s²/2 ≤ 1`,
`0 < η ≤ 1/2`. -/
theorem mix_sq_le {c s η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h : c ^ 2 + s ^ 2 / 2 ≤ 1)
    (a b : ℝ) : (c * a + s * b) ^ 2 ≤ a ^ 2 + b ^ 2 / η := by
  have h1 : c ^ 2 + η * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have h2 : (c * a + s * b) ^ 2 ≤ (c ^ 2 + η * s ^ 2) * (a ^ 2 + b ^ 2 / η) := by
    have h3 : (c ^ 2 + η * s ^ 2) * (a ^ 2 + b ^ 2 / η) - (c * a + s * b) ^ 2 =
        (c * b - η * s * a) ^ 2 / η := by
      field_simp
      ring
    have h4 : 0 ≤ (c * b - η * s * a) ^ 2 / η := by positivity
    linarith
  exact h2.trans (mul_le_of_le_one_left (by positivity) h1)

/-! ## Change of the length and rotation of a pair (C5, C6) -/

section Rotate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Change of the length:** `S` is replaced by the vector of length `g ≤ ‖S‖` in the same
direction. -/
theorem norm_radial_sub_sq_le {S S' : E} {g g' : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ ‖S‖) (h0' : 0 ≤ g')
    (h1' : g' ≤ ‖S'‖) :
    ‖(g / ‖S‖) • S - (g' / ‖S'‖) • S'‖ ^ 2 ≤ ‖S - S'‖ ^ 2 + (g - g') ^ 2 := by
  have hn {S : E} {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ ‖S‖) : ‖(g / ‖S‖) • S‖ = g := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases (norm_nonneg S).eq_or_lt with h2 | h2
    · rw [← h2, mul_zero]
      linarith
    · exact div_mul_cancel₀ _ h2.ne'
  rcases (norm_nonneg S).eq_or_lt with h2 | h2
  · have h3 : g = 0 := by linarith
    rw [h3, zero_div, zero_smul, zero_sub, norm_neg, hn h0' h1']
    nlinarith [sq_nonneg ‖S - S'‖]
  rcases (norm_nonneg S').eq_or_lt with h2' | h2'
  · have h3 : g' = 0 := by linarith
    rw [h3, zero_div, zero_smul, sub_zero, hn h0 h1]
    nlinarith [sq_nonneg ‖S - S'‖]
  rw [norm_sub_sq_real, hn h0 h1, hn h0' h1', norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right]
  -- `t = ⟪S, S'⟫ / (‖S‖ ‖S'‖) ≤ 1`
  set t := ⟪S, S'⟫_ℝ / (‖S‖ * ‖S'‖) with ht
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (real_inner_le_norm S S')
  have e1 : g / ‖S‖ * (g' / ‖S'‖ * ⟪S, S'⟫_ℝ) = g * g' * t := by
    rw [ht]
    field_simp
  have e2 : ⟪S, S'⟫_ℝ = ‖S‖ * ‖S'‖ * t := by
    rw [ht]
    field_simp
  rw [e1, e2]
  have h3 : g * g' * (1 - t) ≤ ‖S‖ * ‖S'‖ * (1 - t) := by
    have := sub_nonneg.2 ht1
    gcongr
  nlinarith [sq_nonneg (‖S‖ - ‖S'‖)]

/-- **Rotation of a pair.** -/
theorem rotate_sub_sq_le (f f' : E) (t t' : ℝ) :
    ‖Real.sin t • f - Real.sin t' • f'‖ ^ 2 + ‖Real.cos t • f - Real.cos t' • f'‖ ^ 2 ≤
      ‖f - f'‖ ^ 2 + (t - t') ^ 2 * (‖f‖ * ‖f'‖) := by
  have h1 : ‖Real.sin t • f - Real.sin t' • f'‖ ^ 2 + ‖Real.cos t • f - Real.cos t' • f'‖ ^ 2 =
      ‖f - f'‖ ^ 2 + 2 * (1 - Real.cos (t - t')) * ⟪f, f'⟫_ℝ := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, Real.cos_sub]
    linear_combination ‖f‖ ^ 2 * Real.sin_sq_add_cos_sq t + ‖f'‖ ^ 2 * Real.sin_sq_add_cos_sq t'
  have h2 := Real.one_sub_sq_div_two_le_cos (x := t - t')
  have h3 := real_inner_le_norm f f'
  have h4 : 0 ≤ 1 - Real.cos (t - t') := by linarith [Real.cos_le_one (t - t')]
  rw [h1]
  calc _ ≤ ‖f - f'‖ ^ 2 + 2 * (1 - Real.cos (t - t')) * (‖f‖ * ‖f'‖) := by gcongr
    _ ≤ ‖f - f'‖ ^ 2 + (t - t') ^ 2 * (‖f‖ * ‖f'‖) := by
        gcongr
        linarith

/-- The second part of the rotation for numbers `h, h' ≥ 0`. -/
theorem mul_cos_sub_sq_le {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (t t' : ℝ) :
    (h * Real.cos t - h' * Real.cos t') ^ 2 ≤ (h - h') ^ 2 + h * h' * (t - t') ^ 2 := by
  have h1 := rotate_sub_sq_le h h' t t'
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, abs_of_nonneg hh, abs_of_nonneg hh'] at h1
  nlinarith [sq_nonneg (Real.sin t * h - Real.sin t' * h')]

/-- **The field `(h cos(ang) / ‖S‖) S` at two points.** -/
theorem norm_cutFac_smul_sub_sq_le {S S' : E} {h h' e e' f f' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hf : 0 ≤ f) (hf' : 0 ≤ f') (hS : ‖S‖ ^ 2 = h ^ 2 * (1 + e))
    (hS' : ‖S'‖ ^ 2 = h' ^ 2 * (1 + e')) :
    ‖(h * Real.cos (ang e f) / ‖S‖) • S - (h' * Real.cos (ang e' f') / ‖S'‖) • S'‖ ^ 2 ≤
      ‖S - S'‖ ^ 2 + (h * Real.cos (ang e f) - h' * Real.cos (ang e' f')) ^ 2 :=
  norm_radial_sub_sq_le (mul_nonneg hh (cos_ang_nonneg e f)) (mul_cos_ang_le_norm hf hS)
    (mul_nonneg hh' (cos_ang_nonneg e' f')) (mul_cos_ang_le_norm hf' hS')

end Rotate

end Determinant

module

public import NextOrder.Fourth.Checks.Integer
public import NextOrder.Fourth.Checks.Independent

/-!
# Theorem R: the densities, and what follows from one inequality

* `rodWell_eq`: one formula for `w` without cases, with Mathlib's function `expNegInvGlue`;
* `rodsExplicit`: the values of `w` near and away from the points of `6ℤ²`, bounds, the potentials;
* `inClass_disc`, `inClass_rod`: both densities are smooth, positive and periodic;
* `expectedTerm_rod`: the second term is right for the rods, because `ρ` does not depend on `x₃`;
* `discsThirdOrder_of`, `rodsEveryCoefficient_of`: Theorem R follows from the lower bound for the
  error for one value of the factor `α`;
* `crystal`, `discDensity_eq`, `rodDensity_eq`: a common formula for both dimensions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

/-! ### The function `w` -/

/-- The square of the distance of `(s,t)` to the nearest point of `6ℤ²`. -/
noncomputable def distSq (s t : ℝ) : ℝ :=
  (s - 6 * round (s / 6)) ^ 2 + (t - 6 * round (t / 6)) ^ 2

/-- `e^{-1/(1-r)}` for `r < 1` and `0` for `r ≥ 1`. -/
theorem glue_eq (r : ℝ) :
    expNegInvGlue (1 - r) = if r < 1 then Real.exp (-1 / (1 - r)) else 0 := by
  by_cases h : r < 1
  · rw [ite_eq_left h, expNegInvGlue, ite_eq_right (by linarith), neg_div, one_div]
  · rw [ite_eq_right h, expNegInvGlue.zero_of_nonpos (by linarith)]

/-- `w = 1 + 5 e^{-1/(1-r)}`, in one formula. -/
theorem rodWell_eq (s t : ℝ) : rodWell s t = 1 + 5 * expNegInvGlue (1 - distSq s t) := by
  rw [glue_eq, rodWell]
  change (if distSq s t < 1 then _ else _) = _
  split_ifs with h
  · rfl
  · ring

/-- The nearest point of `6ℤ` is the nearest one. -/
theorem sub_round_sq_le (s : ℝ) (m : ℤ) : (s - 6 * round (s / 6)) ^ 2 ≤ (s - 6 * m) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (round_le (s / 6) m) (by norm_num : (0 : ℝ) ≤ 6)
  have e (y : ℝ) : 6 * |s / 6 - y| = |s - 6 * y| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 6), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    congr 1; ring
  rw [e, e] at h
  exact sq_le_sq.2 h

theorem distSq_le (s t : ℝ) (m n : ℤ) : distSq s t ≤ (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 :=
  add_le_add (sub_round_sq_le s m) (sub_round_sq_le t n)

/-- `6m` is the nearest point of `6ℤ` to `s` if the distance is less than `3`. -/
theorem round_eq_of_sq {s : ℝ} {m : ℤ} (h : (s - 6 * m) ^ 2 < 9) : round (s / 6) = m := by
  have h1 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := s - 6 * m) (b := 3) (by linarith) (by norm_num))
  exact round_eq_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem distSq_eq {s t : ℝ} {m n : ℤ} (h : (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 < 9) :
    distSq s t = (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 := by
  rw [distSq, round_eq_of_sq (by nlinarith [sq_nonneg (t - 6 * n)] : (s - 6 * m) ^ 2 < 9),
    round_eq_of_sq (by nlinarith [sq_nonneg (s - 6 * m)] : (t - 6 * n) ^ 2 < 9)]

theorem distSq_nonneg (s t : ℝ) : 0 ≤ distSq s t := by unfold distSq; positivity

theorem one_le_rodWell (s t : ℝ) : 1 ≤ rodWell s t := by
  have := expNegInvGlue.nonneg (1 - distSq s t)
  rw [rodWell_eq]; linarith

theorem rodWell_pos (s t : ℝ) : 0 < rodWell s t := one_pos.trans_le (one_le_rodWell s t)

theorem rodWell_le (s t : ℝ) : rodWell s t ≤ 1 + 5 * Real.exp (-1) := by
  have : expNegInvGlue (1 - distSq s t) ≤ Real.exp (-1) := by
    rw [glue_eq]
    split_ifs with h
    · refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by linarith)]
      linarith [distSq_nonneg s t]
    · exact (Real.exp_pos _).le
  rw [rodWell_eq]; linarith

/-- `w` has the period `6` in both variables. -/
theorem rodWell_add (s t : ℝ) (m n : ℤ) : rodWell (s + 6 * m) (t + 6 * n) = rodWell s t := by
  have e (s : ℝ) (m : ℤ) : s + 6 * m - 6 * round ((s + 6 * m) / 6) = s - 6 * round (s / 6) := by
    rw [show (s + 6 * m) / 6 = s / 6 + m by ring, round_add_intCast]
    push_cast; ring
  rw [rodWell_eq, rodWell_eq, distSq, distSq, e, e]

/-- `w` is smooth.  Near a point only one disc matters, the one about the nearest point of `6ℤ²`. -/
theorem contDiff_rodWell : ContDiff ℝ ∞ fun y : ℝ × ℝ => rodWell y.1 y.2 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set m := round (x.1 / 6) with hm
  set n := round (x.2 / 6) with hn
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      1 + 5 * expNegInvGlue (1 - ((y.1 - 6 * m) ^ 2 + (y.2 - 6 * n) ^ 2)) :=
    contDiff_const.add (contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop)))
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
  rw [rodWell_eq]
  congr 2
  by_cases h : distSq y.1 y.2 < 1
  · -- the nearest point is the same for `x` and for `y`
    have key : ∀ {s t : ℝ}, |s - t| < 1 → (s - 6 * round (s / 6)) ^ 2 < 1 →
        round (t / 6) = round (s / 6) := fun {s t} h2 h3 => by
      have h4 := abs_lt.1 h2
      have h5 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3)
      refine round_eq_of_sq ?_
      nlinarith [h4.1, h4.2, h5.1, h5.2]
    unfold distSq at h ⊢
    rw [hm, hn, key hy.1 (by nlinarith [sq_nonneg (y.2 - 6 * round (y.2 / 6))]),
      key hy.2 (by nlinarith [sq_nonneg (y.1 - 6 * round (y.1 / 6))])]
  · have h2 := distSq_le y.1 y.2 m n
    rw [expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue.zero_of_nonpos (by linarith)]

/-! ### The densities -/

theorem contDiff_rodWell_coord {d : ℕ} (i j : Fin d) :
    ContDiff ℝ ∞ fun x : Pos d => rodWell (x i) (x j) :=
  contDiff_rodWell.comp (f := fun x : Pos d => (x i, x j)) (by fun_prop)

/-- The array of discs belongs to the class of periodic densities. -/
theorem inClass_disc {α : ℝ} (hα : 0 < α) : InClass (.periodic 6) (discDensity α) := by
  refine ⟨contDiff_const.mul (contDiff_rodWell_coord 0 1), fun x => mul_pos hα (rodWell_pos _ _),
    by norm_num, fun k x => ?_⟩
  simp only [discDensity, latticeVec, PiLp.add_apply]
  rw [rodWell_add]

/-- The crystal of rods belongs to the class of periodic densities. -/
theorem inClass_rod {α : ℝ} (hα : 0 < α) : InClass (.periodic 6) (rodDensity α) := by
  refine ⟨contDiff_const.mul ((contDiff_rodWell_coord 0 1).rpow_const_of_ne
    fun x => (rodWell_pos _ _).ne'), fun x => mul_pos hα (Real.rpow_pos_of_pos (rodWell_pos _ _) _),
    by norm_num, fun k x => ?_⟩
  simp only [rodDensity, latticeVec, PiLp.add_apply]
  rw [rodWell_add]

theorem L0_two : L0 2 = 1 / (4 * Real.pi) := by
  have h : volume.real (Metric.ball (0 : Pos 2) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [L0, h]
  field_simp
  norm_num

/-- **The densities of Theorem R, explicitly.** -/
theorem rodsExplicit : RodsExplicit := by
  refine ⟨fun m n s t h => ?_, fun s t h => ?_, fun s t => ⟨one_le_rodWell s t, rodWell_le s t⟩,
    fun α hα => ⟨fun x => ?_, fun x => ?_⟩⟩
  · have h9 : (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 < 9 := by linarith
    rw [rodWell_eq, distSq_eq h9, glue_eq, ite_eq_left h]
  · have h1 : 1 ≤ distSq s t := h _ _
    rw [rodWell_eq, expNegInvGlue.zero_of_nonpos (by linarith)]
    ring
  · rw [potential, discDensity, L0_two, show (2 / (2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp
  · have h1 := rodWell_pos (x 0) (x 1)
    rw [potential, rodDensity, AtomicUnits.L0_three,
      show α * rodWell (x 0) (x 1) ^ (3 / 2 : ℝ) / (1 / (6 * Real.pi ^ 2)) =
        6 * Real.pi ^ 2 * α * rodWell (x 0) (x 1) ^ (3 / 2 : ℝ) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1.le]
    norm_num

/-- **The second term is right for the rods**, because the density does not depend on `x₃`. -/
theorem expectedTerm_rod {α : ℝ} (hα : 0 < α) : ExpectedTerm (.periodic 6) (rodDensity α) :=
  expectedTerm_of_indep (by norm_num) (inClass_rod hα) 2 fun s x => by simp [rodDensity]

/-! ### One factor `α` is enough -/

/-- **Theorem R for the discs follows from the lower bound for one `α`.** -/
theorem discsThirdOrder_of {β : ℝ} (hβ : 0 < β)
    (h : 0 < limsupOrder (.periodic 6) (discDensity β) 3) : DiscsThirdOrder := fun α hα => by
  refine ⟨inClass_disc hα, ?_⟩
  have e : discDensity α = mult (α / β) (discDensity β) := by
    funext x; simp only [discDensity, mult]; field_simp
  rw [e]
  exact pos_limsupOrder_mult (by norm_num) (inClass_disc hβ) (div_pos hα hβ) h

/-- **Theorem R for the rods follows from the lower bound for one `α`.** -/
theorem rodsEveryCoefficient_of {β : ℝ} (hβ : 0 < β)
    (h : 0 < limsupOrder (.periodic 6) (rodDensity β) (7 / 2)) :
    RodsEveryCoefficient := fun α hα => by
  have e : rodDensity α = mult (α / β) (rodDensity β) := by
    funext x; simp only [rodDensity, mult]; field_simp
  have h1 : 0 < limsupOrder (.periodic 6) (rodDensity α) (7 / 2) := by
    rw [e]
    exact pos_limsupOrder_mult (by norm_num) (inClass_rod hβ) (div_pos hα hβ) h
  exact ⟨inClass_rod hα, expectedTerm_rod hα, h1, orderBelowFour _ _ _ _ (by norm_num) h1⟩

/-! ### A common formula for both dimensions -/

/-- `α W^{d/2}` with `W = 1 + 5 e^{-1/(1-r)}`, `r` the square of the distance of the first two
coordinates to `6ℤ²`.  For `d = 2` it is `discDensity α` and for `d = 3` it is `rodDensity α`. -/
noncomputable def crystal (d : ℕ) (α : ℝ) (x : Pos d) : ℝ :=
  α * (1 + 5 * expNegInvGlue (1 - ∑ i : Fin d,
    if (i : ℕ) < 2 then (x i - 6 * round (x i / 6)) ^ 2 else 0)) ^ (d / 2 : ℝ)

theorem discDensity_eq (α : ℝ) : discDensity α = crystal 2 α := by
  funext x
  simp [discDensity, crystal, rodWell_eq, distSq]

theorem rodDensity_eq (α : ℝ) : rodDensity α = crystal 3 α := by
  funext x
  simp [rodDensity, crystal, rodWell_eq, distSq, Fin.sum_univ_three]

/-- **Theorem R from one inequality**, for both dimensions together. -/
theorem rods_of_crystal
    (h : ∀ d : ℕ, d = 2 ∨ d = 3 → ∃ α : ℝ, 0 < α ∧
      0 < limsupOrder (.periodic 6) (crystal d α) (2 + d / 2)) :
    DiscsThirdOrder ∧ RodsEveryCoefficient := by
  obtain ⟨α, hα, h2⟩ := h 2 (.inl rfl)
  obtain ⟨β, hβ, h3⟩ := h 3 (.inr rfl)
  rw [← discDensity_eq, show (2 + (2 : ℕ) / 2 : ℝ) = 3 by norm_num] at h2
  rw [← rodDensity_eq, show (2 + (3 : ℕ) / 2 : ℝ) = 7 / 2 by norm_num] at h3
  exact ⟨discsThirdOrder_of hα h2, rodsEveryCoefficient_of hβ h3⟩

end NextOrder.Fourth.Checks

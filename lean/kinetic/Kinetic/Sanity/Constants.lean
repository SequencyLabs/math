/-
Kinetic energy at prescribed density: checks of the semiclassical constant.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Statement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Checks of `tfConst`

1. The value is `2π` for `d = 2` and `(3/5) (6π²)^{2/3}` for `d = 3`; the latter is
   `3^{5/3} 4^{1/3} π^{4/3} / 5`, the value printed in LLS, p. 7, below (10).
2. It is the constant `4π²d/(d+2) (d/|S^{d-1}|)^{2/d}` of LLS (14), p. 9 (`tfConst_eq_sphere`).
3. **The free Fermi gas.**  Filling all momenta `|k| < R` in each of `q` spin states gives the
   density `n = q |B_R| / (2π)^d` and exactly the energy density `c_TF q^{-2/d} n^{1+2/d}`
   (`free_gas`).  This tests every factor of the constant, the exponent and the power of `q`.
   It would detect `-Δ/2` in place of `-Δ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Kinetic

/-- In two dimensions the constant is `2π`. -/
theorem tfConst_two : tfConst 2 = 2 * Real.pi := by
  have : volume.real (Metric.ball (0 : Pos 2) 1) = Real.pi := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    simp [Real.pi_nonneg]
  rw [tfConst, this]
  norm_num [Real.rpow_neg_one]
  field_simp

/-- In three dimensions the constant is `(3/5) (6π²)^{2/3}`. -/
theorem tfConst_three : tfConst 3 = 3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  have hpi := Real.pi_pos
  have hv : volume.real (Metric.ball (0 : Pos 3) 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp)]
    simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.doubleFactorial]
    ring
  have h1 : (2 * Real.pi) ^ 2 = ((2 * Real.pi) ^ 3) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) = (2 * Real.pi) ^ 2 * (4 * Real.pi / 3) ^ (-(2 / 3) :
      ℝ) := by
    rw [h1, Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by
        positivity)]
    congr 1
    field_simp
    norm_num
  rw [tfConst, hv, h2]
  push_cast
  ring

/-- For `d = 3` the constant is `3^{5/3} 4^{1/3} π^{4/3} / 5`, as printed in LLS, p. 7. -/
theorem tfConst_three_eq : tfConst 3 =
    3 ^ (5 / 3 : ℝ) * 4 ^ (1 / 3 : ℝ) * Real.pi ^ (4 / 3 : ℝ) / 5 := by
  have hpi := Real.pi_pos
  have h1 : (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) =
      3 ^ (2 / 3 : ℝ) * 4 ^ (1 / 3 : ℝ) * Real.pi ^ (4 / 3 : ℝ) := by
    have h2 : (4 : ℝ) ^ (1 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (Real.pi ^ 2) ^ (2 / 3 : ℝ) = Real.pi ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
      norm_num
    rw [Real.mul_rpow (by norm_num) (by positivity), h3, h2,
      show (6 : ℝ) = 3 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h4 : (3 : ℝ) ^ (5 / 3 : ℝ) = 3 * 3 ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [tfConst_three, h1, h4]
  ring

theorem ball_pos (d : ℕ) : 0 < volume.real (Metric.ball (0 : Pos d) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem tfConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < tfConst d := by
  have := ball_pos d
  unfold tfConst
  positivity

/-- The constant in the form of LLS (14), p. 9, where `|S^{d-1}|` is the surface measure of the
unit sphere. -/
theorem tfConst_eq_sphere {d : ℕ} (hd : 1 ≤ d) : tfConst d = 4 * Real.pi ^ 2 * d / (d + 2) *
    (d / (volume : Measure (Pos d)).toSphere.real Set.univ) ^ (2 / d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hv := ball_pos d
  have h1 : (volume : Measure (Pos d)).toSphere.real Set.univ =
      d * volume.real (Metric.ball (0 : Pos d) 1) := by
    simp [measureReal_def, Measure.toSphere_apply_univ]
  rw [h1, tfConst, Real.rpow_neg hv.le, ← Real.inv_rpow hv.le]
  have h2 : (d : ℝ) / (d * volume.real (Metric.ball (0 : Pos d) 1)) =
      (volume.real (Metric.ball (0 : Pos d) 1))⁻¹ := by
    field_simp
  rw [h2]
  ring

/-- **The constant is the Fermi gas constant.**  For the ball of momenta `|ξ| ≤ r` in the
convention `e^{2πi x·ξ}`, whose density per spin state is `|B_r|`, the kinetic energy density
`∫_{|ξ|≤r} (2π|ξ|)² dξ` is `tfConst d * |B_r|^{1+2/d}`. -/
theorem fermi_ball {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∫ ξ in Metric.ball (0 : Pos d) r, (2 * Real.pi * ‖ξ‖) ^ 2 =
      tfConst d * volume.real (Metric.ball (0 : Pos d) r) ^ (1 + 2 / d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set v := volume.real (Metric.ball (0 : Pos d) 1) with hv
  have hv0 : 0 < v := ball_pos d
  have hball : volume.real (Metric.ball (0 : Pos d) r) = r ^ d * v := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    simp [hv, measureReal_def]
  have h1 : ∫ ξ in Metric.ball (0 : Pos d) r, (2 * Real.pi * ‖ξ‖) ^ 2 =
      ∫ ξ : Pos d, (Set.Iio r).indicator (fun t => (2 * Real.pi * t) ^ 2) ‖ξ‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp [Set.indicator, Metric.mem_ball]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • (Set.Iio r).indicator (fun t => (2 * Real.pi * t)
      ^ 2) y =
      (2 * Real.pi) ^ 2 * (r ^ (d + 2) / (d + 2)) := by
    have : ∀ y : ℝ, y ^ (d - 1) • (Set.Iio r).indicator (fun t => (2 * Real.pi * t) ^ 2) y =
        (Set.Iio r).indicator (fun t => (2 * Real.pi) ^ 2 * t ^ (d + 1)) y := by
      intro y
      by_cases hy : y ∈ Set.Iio r
      · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
        simp only [Set.indicator_of_mem hy, smul_eq_mul, Nat.add_sub_cancel]
        ring
      · simp [Set.indicator_of_notMem hy]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    push_cast
    rw [zero_pow (by omega)]
    ring
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, h2, hball, ← hv, tfConst, ←
      hv,
    Real.mul_rpow (by positivity) hv0.le, ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
  have e1 : (d : ℝ) * (1 + 2 / d) = ((d + 2 : ℕ) : ℝ) := by push_cast; field_simp
  have e2 : v ^ (-(2 / d) : ℝ) * v ^ (1 + 2 / d : ℝ) = v := by
    rw [← Real.rpow_add hv0]; simp
  rw [e1, Real.rpow_natCast]
  simp only [nsmul_eq_mul, smul_eq_mul]
  calc _ = d / (d + 2) * (2 * Real.pi) ^ 2 * r ^ (d + 2) * v := by ring
    _ = d / (d + 2) * (2 * Real.pi) ^ 2 * r ^ (d + 2) * (v ^ (-(2 / d) : ℝ) * v ^ (1 + 2 / d : ℝ))
        := by rw [e2]
    _ = _ := by ring

/-- **The free Fermi gas**, in the convention `e^{ik·x}` and with `q` spin states. The density
`n = q |B_R| / (2π)^d` has the kinetic energy density
`q (2π)^{-d} ∫_{|k|<R} |k|² dk = c_TF q^{-2/d} n^{1+2/d}`. -/
theorem free_gas {d : ℕ} (hd : 1 ≤ d) {q : ℕ} (hq : 1 ≤ q) {R : ℝ} (hR : 0 < R) :
    (q : ℝ) / (2 * Real.pi) ^ d * ∫ k in Metric.ball (0 : Pos d) R, ‖k‖ ^ 2 =
      tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ) *
        ((q : ℝ) / (2 * Real.pi) ^ d * volume.real (Metric.ball (0 : Pos d) R)) ^
          (1 + 2 / d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hb : 0 ≤ volume.real (Metric.ball (0 : Pos d) R) := measureReal_nonneg
  have h1 := fermi_ball hd hR
  simp_rw [mul_pow (2 * Real.pi)] at h1
  rw [integral_const_mul] at h1
  have h2 : ((2 * Real.pi) ^ d) ^ (2 / d : ℝ) = (2 * Real.pi) ^ 2 := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hπ.le, mul_div_cancel₀ _ hd'.ne']
    norm_num
  have h3 : ((q : ℝ) / (2 * Real.pi) ^ d) ^ (1 + 2 / d : ℝ) =
      q / (2 * Real.pi) ^ d * ((q : ℝ) ^ (2 / d : ℝ) / (2 * Real.pi) ^ 2) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.div_rpow hq'.le (by positivity), h2]
  rw [Real.mul_rpow (by positivity) hb, h3, Real.rpow_neg hq'.le]
  have h4 : (0 : ℝ) < (q : ℝ) ^ (2 / d : ℝ) := by positivity
  generalize volume.real (Metric.ball (0 : Pos d) R) ^ (1 + 2 / d : ℝ) = V at h1 ⊢
  field_simp
  linear_combination h1

end Kinetic

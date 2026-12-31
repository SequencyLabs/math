import Results.Exchange.Defs

/-! The limits used in package B21. -/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Results.Exchange
namespace Unif

/-- A negative power tends to zero. -/
theorem lim_pow {s : ℝ} (hs : s < 0) : Tendsto (fun a : ℝ => a ^ s) atTop (𝓝 0) := by
  have := tendsto_rpow_neg_atTop (show 0 < -s by linarith)
  simpa using this

/-- An exponential beats every power. -/
theorem lim_exp (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a : ℝ => a ^ s * Real.exp (-b * a)) atTop (𝓝 0) :=
  tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb

/-- `exp(-b Λ)` beats every power. -/
theorem lim_lam (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a : ℝ => a ^ s * Real.exp (-b * Lam a)) atTop (𝓝 0) := by
  have h : Tendsto Lam atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ((lim_exp (100 * s) hb).comp h).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have e : Lam a ^ (100 * s) = a ^ s := by
    unfold Lam
    rw [← Real.rpow_mul ha]
    congr 1; ring
  simp only [Function.comp_apply, e]

/-- `√(m/a) = a^(-12/25)`. -/
theorem sqrt_mm_div {a : ℝ} (ha : 0 < a) : √(mm a / a) = a ^ (-(12 / 25) : ℝ) := by
  have e : mm a / a = a ^ (-(24 / 25) : ℝ) := by
    unfold mm
    rw [show (-(24 / 25) : ℝ) = 1 / 25 - 1 by norm_num, Real.rpow_sub ha, Real.rpow_one]
  rw [e, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
  congr 1; norm_num

/-- The share of the identity channel and of the other plain channels tends to zero. -/
theorem lim_plain (c₁ c₂ L : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a : ℝ => c₁ * a ^ (-(12 / 25) + 1 / 4 : ℝ)
      + c₂ * (a ^ (-(12 / 25) + L + 1 / 4) * Real.exp (-(d / 2) * a))) atTop (𝓝 0) := by
  have h1 := (lim_pow (s := -(12 / 25) + 1 / 4) (by norm_num)).const_mul c₁
  have h2 := (lim_exp (-(12 / 25) + L + 1 / 4) (half_pos hd)).const_mul c₂
  simpa using h1.add h2

/-- The share of the barriers tends to zero. -/
theorem lim_barr (c₁ c₂ : ℝ) {s t b : ℝ} (hs : s < 0) (hb : 0 < b) :
    Tendsto (fun a : ℝ => c₁ * a ^ s + c₂ * (a ^ t * Real.exp (-b * Lam a))) atTop (𝓝 0) := by
  simpa using ((lim_pow hs).const_mul c₁).add ((lim_lam t hb).const_mul c₂)

end Unif
end Results.Exchange

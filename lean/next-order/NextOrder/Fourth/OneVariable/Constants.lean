module

public import NextOrder.Fourth.OneVariable.Shells
public import NextOrder.Fourth.OneVariable.MainTerms

/-!
# Volume constants, and integrals over the cell of functions of one coordinate

* `integral_cell_coord`: `∫_{[0,Λ)^{n+1}} f(x_i) dx = Λ^n ∫_0^Λ f`.
* `L0_eq_cS`: `L₀(n+1) = (2π)^{-n}|B₁^n| (2π)⁻¹ ∫ (1-p²)_+^{n/2} dp`.
* `cS_succ`: `∫ (1-p²)_+^{s+1} dp = (s+1)/(s+3/2) ∫ (1-p²)_+^s dp`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped Real ENNReal

namespace NextOrder.Fourth.OV

variable {n : ℕ}

/-- `(2π)^{-n} |B₁|`. -/
def aN (n : ℕ) : ℝ := volume.real (Metric.ball (0 : Pos n) 1) / (2*π)^n

theorem aN_nonneg (n : ℕ) : 0 ≤ aN n := div_nonneg measureReal_nonneg (by positivity)

theorem pow_mul_bN {h : ℝ} (hh : 0 < h) (n : ℕ) : h^n * bN n h = aN n := by
  rw [bN, aN, mul_pow]; field_simp

/-! ## The cell -/

theorem cell_eq_preimage {Λ : ℝ} (i : Fin (n+1)) : Geom.cell (n+1) (.periodic Λ) =
    spl i ⁻¹' (Ico 0 Λ ×ˢ {y : Pos n | ∀ j, 0 ≤ y j ∧ y j < Λ}) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx i, fun j => hx (i.succAbove j)⟩
  · rintro ⟨h1, h2⟩ j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · exact h1
    · exact h2 k

theorem volume_cube {Λ : ℝ} (hΛ : 0 < Λ) :
    volume.real {y : Pos n | ∀ j, 0 ≤ y j ∧ y j < Λ} = Λ^n := by
  have h1 : {y : Pos n | ∀ j, 0 ≤ y j ∧ y j < Λ} =
      (WithLp.ofLp : Pos n → Fin n → ℝ) ⁻¹' (Set.pi univ fun _ => Ico 0 Λ) := by
    ext y; simp [Set.mem_pi]
  rw [h1, Measure.real, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [ENNReal.toReal_ofReal hΛ.le]

/-- Integrals over the cell of functions of one coordinate. -/
theorem integral_cell_coord {Λ : ℝ} (hΛ : 0 < Λ) (i : Fin (n+1)) (f : ℝ → ℝ) :
    ∫ x in Geom.cell (n+1) (.periodic Λ), f (x i) = Λ^n * ∫ t in 0..Λ, f t := by
  rw [cell_eq_preimage i]
  have h1 := (measurePreserving_spl i).setIntegral_preimage_emb (measurableEmbedding_spl i)
    (fun y : ℝ × Pos n => f y.1) (Ico 0 Λ ×ˢ {y : Pos n | ∀ j, 0 ≤ y j ∧ y j < Λ})
  refine h1.trans ?_
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Pos n)))
    (L := ℝ) f (fun _ => 1) (Ico 0 Λ) {y : Pos n | ∀ j, 0 ≤ y j ∧ y j < Λ}
  simp only [mul_one] at h2
  refine h2.trans ?_
  rw [setIntegral_const, volume_cube hΛ, intervalIntegral.integral_of_le hΛ.le,
    integral_Ico_eq_integral_Ioc, smul_eq_mul, mul_one, mul_comm]

/-! ## The constants -/

theorem kin_inv_two_pi (ζ : Pos n) : kin (2*π)⁻¹ ζ = ‖ζ‖^2 := by
  rw [kin, mul_inv_cancel₀ (by positivity), one_smul]

theorem continuous_max_pow {s : ℝ} (hs : 0 < s) : Continuous fun p : ℝ => max (1 - p^2) 0 ^ s :=
  (by fun_prop : Continuous fun p : ℝ => max (1 - p^2) 0).rpow_const fun _ => .inr hs.le

theorem max_pow_eq_zero {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : p ∉ Ioc (-1:ℝ) 1) :
    max (1 - p^2) 0 ^ s = 0 := by
  have : 1 ≤ p^2 := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hp
    rcases hp with hp | hp <;> nlinarith
  rw [max_eq_right (by linarith), Real.zero_rpow hs.ne']

theorem integrable_max_pow {s : ℝ} (hs : 0 < s) : Integrable fun p : ℝ => max (1 - p^2) 0 ^ s := by
  refine (continuous_max_pow hs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
      fun p hp => Ioc_subset_Icc_self ?_)
  by_contra h
  exact hp (max_pow_eq_zero hs h)

theorem cS_eq_interval {s : ℝ} (hs : 0 < s) : cS s = ∫ p in (-1:ℝ)..1, (1 - p^2) ^ s := by
  rw [cS, intervalIntegral.integral_of_le (by norm_num),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1:ℝ) 1)
      fun p hp => max_pow_eq_zero hs hp]
  refine setIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
  rw [max_eq_left (by nlinarith [hp.1, hp.2])]

/-- `∫ (1-p²)_+^{s+1} dp = (s+1)/(s+3/2) ∫ (1-p²)_+^s dp`. -/
theorem cS_succ {s : ℝ} (hs : 0 < s) : cS (s+1) = (s+1)/(s + 3/2) * cS s := by
  have hs1 : 0 < s + 1 := by linarith
  have c1 : Continuous fun p : ℝ => (1 - p^2) ^ s :=
    (by fun_prop : Continuous fun p : ℝ => 1 - p^2).rpow_const fun _ => .inr hs.le
  have c2 : Continuous fun p : ℝ => (1 - p^2) ^ (s+1) :=
    (by fun_prop : Continuous fun p : ℝ => 1 - p^2).rpow_const fun _ => .inr hs1.le
  have h1 : ∀ p ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun p : ℝ => p * (1 - p^2) ^ (s+1))
      ((2*s+3) * (1 - p^2) ^ (s+1) - 2*(s+1) * (1 - p^2) ^ s) p := fun p hp => by
    rw [uIcc_of_le (by norm_num)] at hp
    have h0 : 0 ≤ 1 - p^2 := by nlinarith [hp.1, hp.2]
    have d1 : HasDerivAt (fun p : ℝ => 1 - p^2) (-(2*p)) p := by
      simpa using ((hasDerivAt_id p).pow 2).const_sub 1
    have d2 := (hasDerivAt_id p).mul (d1.rpow_const (p := s+1) (.inr (by linarith)))
    refine d2.congr_deriv ?_
    rw [add_sub_cancel_right, Real.rpow_add_one' h0 hs1.ne']
    simp only [id_eq]; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (((c2.const_mul _).sub (c1.const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((c2.const_mul _).intervalIntegrable _ _)
    ((c1.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← cS_eq_interval hs, ← cS_eq_interval hs1] at h2
  have h3 : (1 - (1:ℝ)^2) ^ (s+1) = 0 := by rw [one_pow, sub_self, Real.zero_rpow hs1.ne']
  have h4 : (1 - (-1:ℝ)^2) ^ (s+1) = 0 := by
    rw [neg_one_sq, sub_self, Real.zero_rpow hs1.ne']
  rw [h3, h4] at h2
  have h5 : s + 3/2 ≠ 0 := by positivity
  field_simp
  linarith

/-- `L₀(n+1) = (2π)^{-n}|B₁^n| (2π)⁻¹ ∫ (1-p²)_+^{n/2} dp`: the volume of the ball by slices. -/
theorem L0_eq_cS (hn : 1 ≤ n) : L0 (n+1) = aN n * (cS (n/2) / (2*π)) := by
  have hn0 : (0:ℝ) < n/2 := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  set b := volume.real (Metric.ball (0 : Pos n) 1) with hb
  have hb0 : 0 ≤ b := measureReal_nonneg
  set T : Set (ℝ × Pos n) := {y | ‖y.1‖^2 + ‖y.2‖^2 < 1} with hT
  have mT : MeasurableSet T := measurableSet_lt (by fun_prop) measurable_const
  have h1 : Metric.ball (0 : Pos (n+1)) 1 = spl 0 ⁻¹' T := by
    ext x
    rw [mem_ball_zero_iff, mem_preimage, hT, mem_ofPred_eq, ← norm_sq_spl 0 x]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]
  have h2 (p : ℝ) : volume (Prod.mk p ⁻¹' T) =
      ENNReal.ofReal (b * max (1 - p^2) 0 ^ (n/2 : ℝ)) := by
    have e1 : Prod.mk p ⁻¹' T = {ζ : Pos n | kin (2*π)⁻¹ ζ < 1 - p^2} := by
      ext ζ
      rw [mem_preimage, hT, mem_ofPred_eq, mem_ofPred_eq, kin_inv_two_pi, Real.norm_eq_abs, sq_abs]
      constructor <;> intro h <;> linarith
    have hpi : (0:ℝ) < (2*π)⁻¹ := by positivity
    have e2 := volume_kin_lt hn hpi (1 - p^2)
    have e3 : bN n (2*π)⁻¹ = b := by
      rw [bN, mul_inv_cancel₀ (by positivity), one_pow, div_one]
    rw [e1, ← e3, ← e2, Measure.real, ENNReal.ofReal_toReal (volume_kin_lt_ne_top hpi _)]
  have h3 : volume.real (Metric.ball (0 : Pos (n+1)) 1) = b * cS (n/2) := by
    have i1 : Integrable fun p : ℝ => b * max (1 - p^2) 0 ^ (n/2 : ℝ) :=
      (integrable_max_pow hn0).const_mul b
    have h0 : 0 ≤ cS (n/2) := integral_nonneg fun p => Real.rpow_nonneg (le_max_right _ _) _
    rw [h1, Measure.real, (measurePreserving_spl 0).measure_preimage mT.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply mT, lintegral_congr h2,
      ← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun p =>
        mul_nonneg hb0 (Real.rpow_nonneg (le_max_right _ _) _)), integral_const_mul,
      ← cS, ENNReal.toReal_ofReal (mul_nonneg hb0 h0)]
  rw [L0, h3, aN, ← hb, pow_succ]
  field_simp

end NextOrder.Fourth.OV

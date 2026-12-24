module

public import NextOrder.Fourth.Checks.Targets
public import NextOrder.Fourth.Stub.G8
public import NextOrder.Fourth.Stub.G10
public import NextOrder.Fourth.Stub.G14

/-!
# Theorem G: the final deductions

From the lower bound by duality (`lower_dual`, package G14), the smooth part (`ries_le`, G8) and the
averages (`averages`, G10): `gaussianHalfOrder : GaussianHalfOrder` and `gaussianCore :
GaussianCore`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal

namespace NextOrder.Fourth.Gauss

/-- **C** (resonance).  The oscillating term has a value of the size `s^{-5/2}` in every interval
`[s₀, 2s₀]`. -/
theorem osc_large (d : ℕ) (hd : 2 ≤ d) : ∃ c > 0, ∃ s₁ : ℝ, ∀ s₀ ≥ s₁, ∃ s ∈ Icc s₀ (2 * s₀),
    c * s ^ (-(5 / 2) : ℝ) ≤ osc d s := by
  -- a bump
  obtain ⟨w, hw, h0, hs, hne, hle, hcont⟩ : ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, x ∉ Ioo (1 : ℝ) 2 → w x = 0) ∧ (∃ x, w x ≠ 0) ∧ (∀ x, w x ≤ 1) ∧ Continuous w := by
    let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    refine ⟨b, b.contDiff, fun x => b.nonneg, fun x hx => ?_, ⟨3 / 2, ?_⟩, fun x => b.le_one,
        b.continuous⟩
    · refine b.zero_of_le_dist ?_
      show (1 / 4 : ℝ) ≤ dist x (3 / 2)
      rw [Real.dist_eq]
      by_contra h; rw [not_le, abs_lt] at h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [b.one_of_mem_closedBall (by simp [b])]; norm_num
  obtain ⟨S, c, hc, hii, t1, t2⟩ := averages d hd hw h0 hs hne
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  set ζ : ℂ := (starRingEnd ℂ) c / ‖c‖ with hζ
  have nζ : ‖ζ‖ = 1 := by
    rw [hζ, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hc0.ne']
  refine ⟨‖c‖ / 16, by positivity, ?_⟩
  -- the sum of the mean and of the real part of the coefficient
  have t3 := t1.add ((Complex.continuous_re.tendsto _).comp (t2.const_mul ζ))
  have e3 : (ζ * c).re = ‖c‖ := by
    rw [hζ, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ((‖c‖ ^ 2 : ℝ) : ℂ) / (‖c‖ : ℂ) = (‖c‖ : ℂ) := by
      have : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      push_cast; field_simp
    rw [this, Complex.ofReal_re]
  rw [zero_add, e3] at t3
  obtain ⟨s₁, h1⟩ := eventually_atTop.1 (t3.eventually (lt_mem_nhds (half_lt_self hc0)))
  refine ⟨max s₁ 1, fun s₀ hs₀ => ?_⟩
  have p0 : 0 < s₀ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs₀)
  have hh := h1 s₀ (le_trans (le_max_left _ _) hs₀)
  by_contra hcon
  push Not at hcon
  have hle0 : s₀ ≤ 2 * s₀ := by linarith
  have cw : Continuous fun s : ℝ => w (s / s₀) := hcont.comp (continuous_id.div_const _)
  have ii := hii s₀ p0
  have i1 : IntervalIntegrable (fun s => w (s / s₀) * osc d s) volume s₀ (2 * s₀) :=
    ii.continuousOn_mul cw.continuousOn
  have i2 : IntervalIntegrable (fun s => (w (s / s₀) * osc d s : ℝ) * Complex.exp (-(Complex.I *
      S * s)))
      volume s₀ (2 * s₀) := by
    refine IntervalIntegrable.mul_continuousOn (f := fun s => ((w (s / s₀) *
        osc d s : ℝ) : ℂ)) ⟨i1.1.ofReal, i1.2.ofReal⟩ ?_
    exact Continuous.continuousOn (by fun_prop)
  have q0 : 0 < s₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos p0 _
  let F : ℝ → ℝ := fun s => w (s / s₀) * (1 + (ζ * Complex.exp (-(Complex.I * S * s))).re)
  have eq : s₀ ^ (3 / 2 : ℝ) * (∫ s in s₀..2 * s₀, w (s / s₀) * osc d s) +
      (ζ * ((s₀ ^ (3 / 2 : ℝ) : ℝ) *
      ∫ s in s₀..2 * s₀, (w (s / s₀) * osc d s : ℝ) * Complex.exp (-(Complex.I * S * s)))).re =
      s₀ ^ (3 / 2 : ℝ) * ∫ s in s₀..2 * s₀, F s * osc d s := by
    have a : (ζ * ((s₀ ^ (3 / 2 : ℝ) : ℝ) * ∫ s in s₀..2 * s₀, (w (s / s₀) * osc d s : ℝ) *
        Complex.exp (-(Complex.I * S * s)))).re = s₀ ^ (3 / 2 : ℝ) * ∫ s in s₀..2 * s₀,
          w (s / s₀) * osc d s * (ζ * Complex.exp (-(Complex.I * S * s))).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul, ← intervalIntegral.integral_const_mul]
      have := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (i2.const_mul ζ)
      simp only [RCLike.re_eq_complex_re] at this
      rw [← this]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [a, ← mul_add, ← intervalIntegral.integral_add i1 ?_]
    · congr 1
      exact intervalIntegral.integral_congr fun s _ => by simp only [F]; ring
    · exact i1.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  simp only [Function.comp_apply] at hh
  rw [eq] at hh
  have nre (s : ℝ) : |(ζ * Complex.exp (-(Complex.I * S * s))).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, nζ, one_mul, show -(Complex.I * S * s) = ((-(S * s) : ℝ) : ℂ) *
        Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have F0 (s : ℝ) : 0 ≤ F s := mul_nonneg (h0 _) (by linarith [(abs_le.1 (nre s)).1])
  have F2 (s : ℝ) : F s ≤ 2 := by
    have := (abs_le.1 (nre s)).2
    calc F s ≤ 1 * 2 := mul_le_mul (hle _) (by linarith) (by linarith [(abs_le.1
        (nre s)).1]) zero_le_one
      _ = 2 := one_mul _
  have b1 : ∫ s in s₀..2 * s₀, F s * osc d s ≤ ∫ s in s₀..2 * s₀,
      ‖c‖ / 8 * s₀ ^ (-(5 / 2) : ℝ) := by
    refine intervalIntegral.integral_mono_on hle0 ?_ intervalIntegrable_const fun s hs' => ?_
    · exact ii.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    · have h2 := (hcon s hs').le
      have h3 : s ^ (-(5 / 2) : ℝ) ≤ s₀ ^ (-(5 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos p0 hs'.1 (by norm_num)
      have h4 : 0 < s₀ ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos p0 _
      calc F s * osc d s ≤ F s * (‖c‖ / 16 * s₀ ^ (-(5 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
                (F0 s)
        _ ≤ 2 * (‖c‖ / 16 * s₀ ^ (-(5 / 2) : ℝ)) := mul_le_mul_of_nonneg_right (F2 s)
            (by positivity)
        _ = _ := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * s₀ - s₀ = s₀ by ring] at b1
  have e5 : s₀ ^ (3 / 2 : ℝ) * (s₀ * (‖c‖ / 8 * s₀ ^ (-(5 / 2) : ℝ))) = ‖c‖ / 8 := by
    have : s₀ ^ (3 / 2 : ℝ) * s₀ ^ (1 : ℝ) * s₀ ^ (-(5 / 2) : ℝ) = 1 := by
      rw [← Real.rpow_add p0, ← Real.rpow_add p0]; norm_num
    rw [Real.rpow_one] at this
    linear_combination ‖c‖ / 8 * this
  have := mul_le_mul_of_nonneg_left b1 q0.le
  rw [e5] at this
  linarith

/-! ### The theorem -/

/-- **Theorem G for `ρ = e^{-|x|²}`, in terms of the particle number `N` and `ρ_N`.** -/
theorem gaussian_next (d : ℕ) (hd : 2 ≤ d) :
    ∃ c > 0, ∀ N₀ : ℝ, ∃ N ≥ N₀, 0 < N ∧ c * N ^ (1 - 5 / (2 * d) : ℝ) ≤
      excess .whole (slow (gaussDensity d 1) N) -
        expectedCoeff d * energyP .whole (slow (gaussDensity d 1) N) := by
  obtain ⟨A, hA, σ, hσ, K, C, s₂, h1⟩ := lower_dual d hd
  obtain ⟨C', s₃, h2⟩ := ries_le d hd K
  obtain ⟨c, hc, s₁, h3⟩ := osc_large d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨A * (c / 2) * σ ^ (-(5 / 2) : ℝ), by positivity, fun N₀ => ?_⟩
  -- the errors are smaller than `c/2 s^{-5/2}`
  have e1 : Tendsto (fun s : ℝ => |C| * s ^ (-(1 / 10) : ℝ) +
      |C'| * s ^ (-(1 / 20) : ℝ)) atTop (𝓝 (|C| * 0 + |C'| * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).const_mul _).add ((tendsto_rpow_neg_atTop
        (by norm_num)).const_mul _)
  simp only [mul_zero, add_zero] at e1
  obtain ⟨s₄, h4⟩ := eventually_atTop.1 (e1.eventually (gt_mem_nhds (half_pos hc)))
  let S := max (max (max s₁ s₂) (max s₃ s₄)) (max 1 (σ * (|N₀| + 1)))
  obtain ⟨s, hs, hs'⟩ := h3 S (by simp [S])
  have hS1 : S ≤ s := hs.1
  have b1 : s₂ ≤ s := le_trans (by simp [S]) hS1
  have b2 : s₃ ≤ s := le_trans (by simp [S]) hS1
  have b3 : s₄ ≤ s := le_trans (by simp [S]) hS1
  have b4 : (1 : ℝ) ≤ s := le_trans (by simp [S]) hS1
  have b5 : σ * (|N₀| + 1) ≤ s := le_trans (by simp [S]) hS1
  have s0 : 0 < s := one_pos.trans_le b4
  have q : |N₀| + 1 ≤ s / σ := by rw [le_div_iff₀ hσ]; linarith
  have q0 : 0 < s / σ := div_pos s0 hσ
  refine ⟨(s / σ) ^ (d : ℝ), ?_, Real.rpow_pos_of_pos q0 _, ?_⟩
  · have : s / σ ≤ (s / σ) ^ (d : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (s / σ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg N₀]) (by exact_mod_cast
          (by omega : 1 ≤ d))
    linarith [le_abs_self N₀]
  · refine le_trans ?_ (h1 s b1 s0)
    have g2 := h2 s b2
    have g4 := h4 s b3
    have p1 : s ^ (-(13 / 5) : ℝ) = s ^ (-(5 / 2) : ℝ) * s ^ (-(1 / 10) : ℝ) :=
        by rw [← Real.rpow_add s0]; norm_num
    have p2 : s ^ (-(51 / 20) : ℝ) = s ^ (-(5 / 2) : ℝ) *
        s ^ (-(1 / 20) : ℝ) := by rw [← Real.rpow_add s0]; norm_num
    have p0 : 0 < s ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos s0 _
    have p3 : 0 < s ^ (-(1 / 10) : ℝ) := Real.rpow_pos_of_pos s0 _
    have p4 : 0 < s ^ (-(1 / 20) : ℝ) := Real.rpow_pos_of_pos s0 _
    have key : c / 2 * s ^ (-(5 / 2) : ℝ) ≤
        cl d - mas d * del s - se d * s ^ (-2 : ℝ) - ries d K s - C * s ^ (-(13 / 5) : ℝ) := by
      rw [p1]; rw [p2] at g2
      have t1 : C * (s ^ (-(5 / 2) : ℝ) * s ^ (-(1 / 10) : ℝ)) ≤
          s ^ (-(5 / 2) : ℝ) * (|C| * s ^ (-(1 / 10) : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos p0 p3).le]
      have t2 : C' * (s ^ (-(5 / 2) : ℝ) * s ^ (-(1 / 20) : ℝ)) ≤
          s ^ (-(5 / 2) : ℝ) * (|C'| * s ^ (-(1 / 20) : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C') (mul_pos p0 p4).le]
      have t3 := mul_lt_mul_of_pos_left g4 p0
      linarith
    have r : ((s / σ) ^ (d : ℝ)) ^ (1 - 5 / (2 * d) : ℝ) = (s / σ) ^ (d : ℝ) *
        (s ^ (-(5 / 2) : ℝ) / σ ^ (-(5 / 2) : ℝ)) := by
      rw [← Real.div_rpow s0.le hσ.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
      congr 1; field_simp; ring
    rw [r]
    have hσ' : σ ^ (-(5 / 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
    have : A * (c / 2) * σ ^ (-(5 / 2) : ℝ) * ((s / σ) ^ (d : ℝ) *
        (s ^ (-(5 / 2) : ℝ) / σ ^ (-(5 / 2) : ℝ))) =
        A * (s / σ) ^ (d : ℝ) * (c / 2 * s ^ (-(5 / 2) : ℝ)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left key (by have := Real.rpow_pos_of_pos q0 (d : ℝ); positivity)

/-- **Theorem G**: `limsup h^(-5/2) (T_h - B - h² β_d P) > 0` for all Gaussian densities. -/
theorem gaussianHalfOrder : GaussianHalfOrder := Checks.gaussianHalfOrder_of_inN gaussian_next

theorem gaussianCore : Checks.GaussianCore := fun d hd => gaussianHalfOrder d hd 1 one_pos

end NextOrder.Fourth.Gauss

import Results.Exchange.Channels.Tau
import Results.Exchange.Channels.Integrals
import Results.Exchange.OneElectron

/-! The function `κ` of an own electron and the smoothness of its slope (part of package B14). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- `σ` is the integral of a continuous function. -/
theorem sig_eq_integral (t : ℝ) :
    sig t = ∫ s in (0 : ℝ)..t, 30 * (max 0 (s * (1 - s))) ^ 2 := by
  set f : ℝ → ℝ := fun s => 30 * (max 0 (s * (1 - s))) ^ 2 with hf
  have hc : Continuous f := by rw [hf]; fun_prop
  have zero : ∀ u v : ℝ, (∀ s ∈ uIcc u v, s * (1 - s) ≤ 0) → ∫ s in u..v, f s = 0 := by
    intro u v h
    have : EqOn f (fun _ => 0) (uIcc u v) := by
      intro s hs
      simp only [hf, max_eq_left (h s hs)]
      ring
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have mid : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∫ s in (0 : ℝ)..u, f s
      = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
    intro u u0 u1
    have hd : ∀ s ∈ uIcc 0 u, HasDerivAt (fun s => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
        (f s) s := by
      intro s hs
      rw [uIcc_of_le u0] at hs
      have h := (((hasDerivAt_pow 3 s).const_mul 10).sub ((hasDerivAt_pow 4 s).const_mul 15)).add
        ((hasDerivAt_pow 5 s).const_mul 6)
      refine h.congr_deriv ?_
      have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
      simp only [hf, max_eq_right this]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  unfold sig
  split_ifs with h0 h1
  · rw [zero 0 t]
    intro s hs
    rw [uIcc_of_ge h0] at hs
    exact mul_nonpos_of_nonpos_of_nonneg hs.2 (by linarith [hs.2])
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 t), mid 1 zero_le_one le_rfl, zero 1 t]
    · norm_num
    intro s hs
    rw [uIcc_of_le h1] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) (by linarith [hs.1])
  · push Not at h0 h1
    rw [mid t h0.le h1.le]; ring

/-- `σ` is differentiable. -/
theorem sig_differentiable : Differentiable ℝ sig := by
  have hc : Continuous fun s : ℝ => 30 * (max 0 (s * (1 - s))) ^ 2 := by fun_prop
  rw [show sig = fun t => ∫ s in (0 : ℝ)..t, 30 * (max 0 (s * (1 - s))) ^ 2 from
    funext sig_eq_integral]
  exact fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt

/-- `max(u,0)²` is differentiable. -/
theorem maxsq_differentiable : Differentiable ℝ fun u : ℝ => max u 0 ^ 2 := by
  have hc : Continuous fun s : ℝ => 2 * max s 0 := by fun_prop
  have e : (fun u : ℝ => max u 0 ^ 2) = fun u => ∫ s in (0 : ℝ)..u, 2 * max s 0 := by
    funext u
    rcases le_total 0 u with h | h
    · have : EqOn (fun s : ℝ => 2 * max s 0) (fun s => 2 * s) (uIcc 0 u) := by
        intro s hs
        rw [uIcc_of_le h] at hs
        simp only [max_eq_left hs.1]
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul, integral_id,
        max_eq_left h]
      ring
    · have : EqOn (fun s : ℝ => 2 * max s 0) (fun _ => 0) (uIcc 0 u) := by
        intro s hs
        rw [uIcc_of_ge h] at hs
        simp only [max_eq_right hs.2, mul_zero]
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero, max_eq_right h]
      ring
  rw [e]
  exact fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt

/-- `k_e'` is differentiable, with `m` and `R_0` as plain numbers. -/
theorem ke1_aux (C1 C3 a m R : ℝ) (hm : 0 < m) :
    Differentiable ℝ fun τ : ℝ => C1 / a + C3 / (m ^ 2 + (a - (τ + R)) ^ 2)
      + C3 * sig ((τ + R - a + 3 * m) / m) / √(m ^ 2 + max (τ + R - a) 0 ^ 2) := by
  intro t
  have p1 : ∀ x : ℝ, m ^ 2 + x ^ 2 ≠ 0 := fun x =>
    (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg x)).ne'
  have q1 : DifferentiableAt ℝ (fun τ : ℝ => m ^ 2 + (a - (τ + R)) ^ 2) t := by fun_prop
  have q2 : DifferentiableAt ℝ (fun τ : ℝ => (τ + R - a + 3 * m) / m) t := by fun_prop
  have q3 : DifferentiableAt ℝ (fun τ : ℝ => τ + R - a) t := by fun_prop
  have d1 : DifferentiableAt ℝ (fun τ => C3 / (m ^ 2 + (a - (τ + R)) ^ 2)) t :=
    (differentiableAt_const C3).div q1 (p1 _)
  have d2 : DifferentiableAt ℝ (fun τ => sig ((τ + R - a + 3 * m) / m)) t :=
    (sig_differentiable _).comp t q2
  have d3 : DifferentiableAt ℝ (fun τ => max (τ + R - a) 0 ^ 2) t :=
    DifferentiableAt.comp (g := fun u : ℝ => max u 0 ^ 2) t (maxsq_differentiable _) q3
  have d4 : DifferentiableAt ℝ (fun τ => √(m ^ 2 + max (τ + R - a) 0 ^ 2)) t :=
    (d3.const_add _).sqrt (p1 _)
  exact ((differentiableAt_const _).add d1).add
    ((d2.const_mul _).div d4 (Real.sqrt_pos.2 ((add_pos_of_pos_of_nonneg (pow_pos hm 2)
      (sq_nonneg _)))).ne')

/-- `k_e'` is differentiable. -/
theorem ke1_differentiable (c : Ch) {a : ℝ} (hm : 0 < mm a) : Differentiable ℝ (ke1 c a) :=
  ke1_aux c.C1 c.C3 a (mm a) (R0 a) hm

/-- `log P` is `C²` for `t > -1`. -/
theorem logP_contDiffAt {a t : ℝ} (ha : 16 ≤ a) (ht : -1 < t) :
    ContDiffAt ℝ 2 (fun t => Real.log (Pch n a t)) t := by
  have a2 : (256 : ℝ) ≤ a ^ 2 := by nlinarith
  have q : -(1 / 256) ≤ t / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ => 1 + t / a ^ 2) t := by fun_prop
  have h1p : 0 < 1 + t / a ^ 2 := by linarith
  have hP : ContDiffAt ℝ 2 (Pch n a) t := by
    unfold Pch
    exact contDiffAt_const.add ((contDiffAt_id.div h1 h1p.ne').div_const _)
  refine hP.log ?_
  have u : -2 ≤ t / (1 + t / a ^ 2) := by
    rw [le_div_iff₀ h1p]; linarith
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [Pch, h]
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast h
  have w : -1 < t / (1 + t / a ^ 2) / (20000 * n) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  unfold Pch
  exact (by linarith : (0 : ℝ) < 1 + t / (1 + t / a ^ 2) / (20000 * n)).ne'

/-- The derivative of `log P` is differentiable for `t > -1`. -/
theorem deriv_logP_differentiableAt {a t : ℝ} (ha : 16 ≤ a) (ht : -1 < t) :
    DifferentiableAt ℝ (deriv fun t => Real.log (Pch n a t)) t := by
  have h := ((logP_contDiffAt (n := n) ha ht).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))
  exact h.differentiableAt (by norm_num)

/-- `κ_l'` is differentiable, with `m` and `R_0` as plain numbers. -/
theorem kl1_aux (a t m R : ℝ) (hm : 0 < m) (hR : 2 ≤ R) (ht : -1 < t) :
    DifferentiableAt ℝ (fun τ : ℝ => 500 * c0 * (1 / (τ + R) + 1 / √(m ^ 2 + (τ + R - a) ^ 2)))
      t := by
  have p : 0 < m ^ 2 + (t + R - a) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _)
  have q1 : DifferentiableAt ℝ (fun τ : ℝ => τ + R) t := by fun_prop
  have q2 : DifferentiableAt ℝ (fun τ : ℝ => m ^ 2 + (τ + R - a) ^ 2) t := by fun_prop
  have d1 : DifferentiableAt ℝ (fun τ => 1 / (τ + R)) t :=
    (differentiableAt_const (1 : ℝ)).div q1 (by linarith : (0 : ℝ) < t + R).ne'
  have d2 : DifferentiableAt ℝ (fun τ => √(m ^ 2 + (τ + R - a) ^ 2)) t := q2.sqrt p.ne'
  have d3 : DifferentiableAt ℝ (fun τ => 1 / √(m ^ 2 + (τ + R - a) ^ 2)) t :=
    (differentiableAt_const (1 : ℝ)).div d2 (Real.sqrt_pos.2 p).ne'
  exact (d1.add d3).const_mul _

/-- `κ_l'` is differentiable for `t > -1`. -/
theorem kl1_differentiableAt {a t : ℝ} (hm : 0 < mm a) (hR : 2 ≤ R0 a) (ht : -1 < t) :
    DifferentiableAt ℝ (kl1 a) t :=
  kl1_aux a t (mm a) (R0 a) hm hR ht

/-- The function of `τ` in the exponent of an own electron. -/
def kap (c : Ch) (a : ℝ) (k : ℕ) (v : Ver n) (t : ℝ) : ℝ :=
  ke c a t + k * Real.log (Pch n a t)
    + match v with | .plain => 0 | .front => c0 * t | .lat _ => ∫ s in (0 : ℝ)..t, kl1 a s

/-- `κ` has the derivative `κ' = slO`. -/
theorem kap_hasDerivAt (c : Ch) {a t : ℝ} (ha : 16 ≤ a) (hm : 0 < mm a) (hR : 2 ≤ R0 a)
    (k : ℕ) (v : Ver n) (ht : -1 < t) : HasDerivAt (kap c a k v) (slO c a k v t) t := by
  have h1 : HasDerivAt (ke c a) (ke1 c a t) t :=
    ((ke1_differentiable c hm).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun t => (k : ℝ) * Real.log (Pch n a t))
      (k * deriv (fun t => Real.log (Pch n a t)) t) t :=
    ((logP_contDiffAt ha ht).differentiableAt (by norm_num)).hasDerivAt.const_mul _
  cases v with
  | plain => exact (h1.add h2).add (hasDerivAt_const t (0 : ℝ))
  | front =>
    have h3 : HasDerivAt (fun t => c0 * t) c0 t := by
      simpa using (hasDerivAt_id t).const_mul c0
    exact (h1.add h2).add h3
  | lat l =>
    have hc : ContinuousOn (kl1 a) (Ioi (-1)) := fun s hs =>
      (kl1_differentiableAt hm hR hs).continuousAt.continuousWithinAt
    have h3 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, kl1 a s) (kl1 a t) t := by
      refine intervalIntegral.integral_hasDerivAt_right ?_
        (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
        (kl1_differentiableAt hm hR ht).continuousAt
      refine (hc.mono fun s hs => ?_).intervalIntegrable
      exact lt_of_lt_of_le (lt_min (by norm_num) ht) hs.1
    exact (h1.add h2).add h3

/-- The slope `κ'` of an own electron is differentiable. -/
theorem slO_differentiableAt (c : Ch) {a t : ℝ} (ha : 16 ≤ a) (hm : 0 < mm a) (hR : 2 ≤ R0 a)
    (k : ℕ) (v : Ver n) (ht : -1 < t) : DifferentiableAt ℝ (slO c a k v) t := by
  have h : DifferentiableAt ℝ (fun t => ke1 c a t
      + k * deriv (fun t => Real.log (Pch n a t)) t) t :=
    (ke1_differentiable c hm t).add ((deriv_logP_differentiableAt ha ht).const_mul _)
  cases v with
  | plain => exact h.add_const 0
  | front => exact h.add_const c0
  | lat l => exact h.add (kl1_differentiableAt hm hR ht)

end Chan
end Results.Exchange

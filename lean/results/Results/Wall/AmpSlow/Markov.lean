import Results.Wall.Defs

/-! A crude Markov inequality: a polynomial of degree at most `d` with values in a normed space has
derivative at most `4 M d³ / ρ` on `[-ρ, ρ]` if its norm is at most `M` there. -/

set_option autoImplicit false

open MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Real

noncomputable section

namespace Results.Wall.AmpSlow

/-- A real polynomial of degree at most `d` is a combination of `T₀, …, T_d`. -/
theorem exists_cheb_sum (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range (d + 1), c k • T ℝ (k : ℤ) := by
  induction d generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    have h := eq_C_of_natDegree_le_zero hp
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, T_zero]
    rw [smul_eq_C_mul, mul_one]
    exact h
  | succ d ih =>
    set t : ℝ[X] := T ℝ ((d + 1 : ℕ) : ℤ) with ht
    have htd : t.natDegree = d + 1 := by rw [ht, natDegree_T, Int.natAbs_natCast]
    have htc : t.coeff (d + 1) ≠ 0 := by
      rw [← htd, coeff_natDegree, leadingCoeff_ne_zero]
      intro h0
      rw [h0, natDegree_zero] at htd
      exact Nat.succ_ne_zero d htd.symm
    set a : ℝ := p.coeff (d + 1) / t.coeff (d + 1) with ha
    have hq : (p - a • t).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with h | h
      · rw [← h, Nat.succ_eq_add_one, ha, div_mul_cancel₀ _ htc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_eq_zero_of_natDegree_lt (htd ▸ h), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih _ hq
    refine ⟨Function.update c (d + 1) a, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have : ∑ k ∈ Finset.range (d + 1), Function.update c (d + 1) a k • T ℝ (k : ℤ)
        = ∑ k ∈ Finset.range (d + 1), c k • T ℝ (k : ℤ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    rw [this, ← hc, ← ht, sub_add_cancel]

/-- The Chebyshev coefficients of a polynomial bounded by `M` on `[-1, 1]` are at most `2M`. -/
theorem abs_cheb_coeff_le {d : ℕ} {c : ℕ → ℝ} {p : ℝ[X]} {M : ℝ}
    (hp : p = ∑ k ∈ Finset.range (d + 1), c k • T ℝ (k : ℤ))
    (hM : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ M) {k : ℕ} (hk : k ∈ Finset.range (d + 1)) :
    |c k| ≤ 2 * M := by
  set I : ℝ := ∫ x, (T ℝ (k : ℤ)).eval x * (T ℝ (k : ℤ)).eval x ∂measureT with hI
  have hIlow : π / 2 ≤ I := by
    rcases eq_or_ne k 0 with h | h
    · rw [hI, h, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
      linarith [Real.pi_pos]
    · rw [hI, integral_T_real_mul_self_measureT_of_ne_zero h]
  have h1 : (∫ x, p.eval x * (T ℝ (k : ℤ)).eval x ∂measureT) = c k * I := by
    have h2 : (fun x => p.eval x * (T ℝ (k : ℤ)).eval x)
        = fun x => ∑ j ∈ Finset.range (d + 1),
            c j * ((T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x) := by
      funext x
      rw [hp, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_smul, smul_eq_mul, mul_assoc]
    rw [h2, integral_finsetSum]
    · rw [Finset.sum_eq_single_of_mem k hk]
      · rw [integral_const_mul]
      · intro j _ hj
        rw [integral_const_mul, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hj, mul_zero]
    · intro j _
      exact integrable_measureT (by fun_prop)
  have h3 : |∫ x, p.eval x * (T ℝ (k : ℤ)).eval x ∂measureT| ≤ M * π := by
    rw [integral_measureT_eq_integral_cos, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · intro θ _
      rw [Real.norm_eq_abs, abs_mul]
      have hc := Real.abs_cos_le_one θ
      calc |p.eval (Real.cos θ)| * |(T ℝ (k : ℤ)).eval (Real.cos θ)|
          ≤ M * 1 := mul_le_mul (hM _ hc) (abs_eval_T_real_le_one _ hc) (abs_nonneg _)
            ((abs_nonneg _).trans (hM _ hc))
        _ = M := mul_one M
    · rw [sub_zero, abs_of_pos Real.pi_pos]
  rw [h1, abs_mul, abs_of_nonneg (le_trans (by positivity) hIlow)] at h3
  have h4 : |c k| * (π / 2) ≤ M * π :=
    (mul_le_mul_of_nonneg_left hIlow (abs_nonneg _)).trans h3
  have h5 : |c k| * π ≤ (2 * M) * π := by linarith
  exact le_of_mul_le_mul_right h5 Real.pi_pos

/-- `|T_k'| ≤ k²` on `[-1, 1]`. -/
theorem abs_derivative_T_le (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative (T ℝ (k : ℤ))).eval x| ≤ (k : ℝ) ^ 2 := by
  have h := abs_iterate_derivative_T_real_le (k : ℤ) 1 hx
  rw [Function.iterate_one] at h
  refine h.trans (le_of_eq ?_)
  rw [T_derivative_eq_U, eval_mul, U_eval_one]
  simp [sq]

/-- Markov's inequality, with `d³` instead of `d²`, on `[-1, 1]`. -/
theorem abs_derivative_le {d : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ d) {M : ℝ}
    (hM : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ M) {x : ℝ} (hx : |x| ≤ 1) :
    |p.derivative.eval x| ≤ 4 * M * (d : ℝ) ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  obtain ⟨c, hc⟩ := exists_cheb_sum d p hd
  have h1 : p.derivative.eval x
      = ∑ k ∈ Finset.range (d + 1), c k * (derivative (T ℝ (k : ℤ))).eval x := by
    conv_lhs => rw [hc]
    rw [derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_smul, eval_smul, smul_eq_mul]
  have h2 : |p.derivative.eval x| ≤ ∑ _k ∈ Finset.range d, 2 * M * (d : ℝ) ^ 2 := by
    rw [h1, Finset.sum_range_succ']
    have h0 : (derivative (T ℝ ((0 : ℕ) : ℤ))).eval x = 0 := by simp
    rw [h0, mul_zero, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    have hk' : k + 1 ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range] at hk ⊢; omega
    have hkd : ((k + 1 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    exact mul_le_mul (abs_cheb_coeff_le hc hM hk')
      ((abs_derivative_T_le (k + 1) hx).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkd 2))
      (abs_nonneg _) (by positivity)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  refine h2.trans ?_
  have : 0 ≤ M * (d : ℝ) ^ 3 := by positivity
  nlinarith

/-- Markov's inequality for a polynomial with values in a normed space, on `[-ρ, ρ]`. -/
theorem norm_deriv_sum_le {𝒦 : Type*} [NormedAddCommGroup 𝒦] [NormedSpace ℂ 𝒦] (a : ℕ → 𝒦)
    (d : ℕ) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ s : ℝ, |s| ≤ ρ → ‖∑ k ∈ Finset.range (d + 1), (s : ℂ) ^ k • a k‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ ρ) :
    ‖∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (t : ℂ) ^ (k - 1)) • a k‖
      ≤ 4 * M * (d : ℝ) ^ 3 / ρ := by
  obtain ⟨g, hg, hgD⟩ := exists_dual_vector'' ℝ
    (∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (t : ℂ) ^ (k - 1)) • a k)
  set p : ℝ[X] := ∑ k ∈ Finset.range (d + 1), C (g (a k) * ρ ^ k) * X ^ k with hp
  have hdeg : p.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hcast : ∀ (r : ℝ) (v : 𝒦), (r : ℂ) • v = r • v := fun r v => Complex.coe_smul r v
  have heval : ∀ x : ℝ, p.eval x
      = g (∑ k ∈ Finset.range (d + 1), ((ρ * x : ℝ) : ℂ) ^ k • a k) := by
    intro x
    rw [hp, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, hcast, map_smul, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul,
      mul_pow]
    ring
  have hbound : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ M := by
    intro x hx
    have hs : |ρ * x| ≤ ρ := by
      rw [abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le hx
    rw [heval, ← Real.norm_eq_abs]
    refine (g.le_opNorm _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans (hM _ hs)
  have hx : |t / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ, div_le_one hρ]
    exact ht
  have hder : p.derivative.eval (t / ρ)
      = ρ * g (∑ k ∈ Finset.range (d + 1), ((k : ℂ) * (t : ℂ) ^ (k - 1)) • a k) := by
    rw [hp, derivative_sum, eval_finsetSum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((k : ℂ) * (t : ℂ) ^ (k - 1)) = (((k : ℝ) * t ^ (k - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [e, hcast, map_smul, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X,
      smul_eq_mul]
    rcases k with _ | k
    · simp
    · have h : ρ ^ k * (t / ρ) ^ k = t ^ k := by
        rw [← mul_pow, mul_div_cancel₀ _ hρ.ne']
      rw [Nat.add_sub_cancel, pow_succ, ← h]
      ring
  have h := abs_derivative_le hdeg hbound hx
  rw [hder, hgD, RCLike.ofReal_real_eq_id, id_eq, abs_mul, abs_of_pos hρ,
    abs_of_nonneg (norm_nonneg _)] at h
  rw [le_div_iff₀ hρ, mul_comm]
  exact h

end Results.Wall.AmpSlow

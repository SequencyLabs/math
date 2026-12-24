/-
Distribution of `N` particles over `q` spin states.
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Distribution of `N` particles over `q` spin states

`spinCount q N j` is `⌊N/q⌋` or `⌊N/q⌋ + 1`, with sum `N`.  For `1 ≤ p ≤ 2`

`∑_j (n_j/N)^p ≤ q^(1-p) (1 + (p-1) (q/N)²)`

(`sum_spinCount_rpow_le`).  The error is of second order in `q/N`, because `∑ (n_j - N/q) = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant

/-- The number of particles in the `j`-th spin state. -/
def spinCount (q N : ℕ) (j : Fin q) : ℕ := N / q + if (j : ℕ) < N % q then 1 else 0

/-- The numbers of particles add up to `N`. -/
theorem sum_spinCount {q : ℕ} (hq : 1 ≤ q) (N : ℕ) : ∑ j, spinCount q N j = N := by
  unfold spinCount
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun j => if j < N % q then 1 else 0) q, ← Finset.sum_filter]
  have h1 : (Finset.range q).filter (fun j => j < N % q) = Finset.range (N % q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Nat.mod_lt N hq
    lia
  rw [h1]
  simp [Nat.div_add_mod]

/-- `|n_j - N/q| ≤ 1`. -/
theorem abs_spinCount_sub_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (j : Fin q) :
    |(spinCount q N j : ℝ) - N / q| ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (N : ℝ) = q * (N / q : ℕ) + (N % q : ℕ) := by exact_mod_cast (Nat.div_add_mod N q).symm
  have h2 : ((N % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt N hq).le
  have h3 : (N : ℝ) / q = (N / q : ℕ) + ((N % q : ℕ) : ℝ) / q := by
    rw [eq_comm, ← mul_right_inj' hq0.ne', mul_add, mul_div_cancel₀ _ hq0.ne',
      mul_div_cancel₀ _ hq0.ne', ← h1]
  have h4 : ((N % q : ℕ) : ℝ) / q ≤ 1 := (div_le_one hq0).2 h2
  have h5 : 0 ≤ ((N % q : ℕ) : ℝ) / q := by positivity
  rw [h3, spinCount, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- If `q ≤ N`, then every spin state has at least `N/(2q)` particles. -/
theorem half_le_spinCount {q N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) (j : Fin q) :
    (N : ℝ) / (2 * q) ≤ spinCount q N j := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : N ≤ 2 * q * spinCount q N j := by
    have h2 := Nat.div_add_mod N q
    have h3 := Nat.mod_lt N hq
    have h4 : 1 ≤ N / q := (Nat.one_le_div_iff hq).2 hqN
    have h5 : N / q ≤ spinCount q N j := Nat.le_add_right _ _
    nlinarith
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast h1

/-- If `N < q`, then every spin state has at most one particle. -/
theorem spinCount_le_one {q N : ℕ} (hqN : N < q) (j : Fin q) : spinCount q N j ≤ 1 := by
  rw [spinCount, Nat.div_eq_of_lt hqN]
  split_ifs <;> simp

/-- `u^p ≤ 1 + p (u - 1) + (p - 1) (u - 1)²` for `u ≥ 0` and `1 ≤ p ≤ 2`. -/
theorem rpow_le_quadratic {u p : ℝ} (hu : 0 ≤ u) (h1 : 1 ≤ p) (h2 : p ≤ 2) :
    u ^ p ≤ 1 + p * (u - 1) + (p - 1) * (u - 1) ^ 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h2) (sub_nonneg.2 h1) hu
    (sq_nonneg u) (by ring)
  have h3 : u ^ (2 - p) * (u ^ 2) ^ (p - 1) = u ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, ← Real.rpow_add_of_nonneg hu (by linarith)
      (by push_cast; linarith)]
    congr 1
    push_cast
    ring
  rw [h3] at h
  linarith

/-- **The loss of the distribution over the spin states is of second order in `q/N`.** -/
theorem sum_spinCount_rpow_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {p : ℝ} (h1 : 1 ≤ p)
    (h2 : p ≤ 2) : ∑ j, ((spinCount q N j : ℝ) / N) ^ p ≤
      (q : ℝ) ^ (1 - p) * (1 + (p - 1) * ((q : ℝ) / N) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ j, (spinCount q N j : ℝ) = N := by exact_mod_cast sum_spinCount hq N
  have h3 (j : Fin q) : ((spinCount q N j : ℝ) / N) ^ p ≤ (q : ℝ) ^ (-p) *
      (1 + p * ((q : ℝ) / N * spinCount q N j - 1) + (p - 1) * ((q : ℝ) / N) ^ 2) := by
    have h4 : (spinCount q N j : ℝ) / N = (q : ℝ)⁻¹ * ((q : ℝ) / N * spinCount q N j) := by
      field_simp
    rw [h4, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hq0.le,
      ← Real.rpow_neg hq0.le]
    gcongr
    refine (rpow_le_quadratic (by positivity) h1 h2).trans ?_
    have h5 : (q : ℝ) / N * spinCount q N j - 1 = (q : ℝ) / N * (spinCount q N j - N / q) := by
      field_simp
    have h6 : ((spinCount q N j : ℝ) - N / q) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 (abs_spinCount_sub_le hq N j)
    have h7 : ((q : ℝ) / N * spinCount q N j - 1) ^ 2 ≤ ((q : ℝ) / N) ^ 2 := by
      rw [h5, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) h6
    have := sub_nonneg.2 h1
    gcongr
  refine (Finset.sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [div_mul_cancel₀ _ hN0.ne', sub_self, mul_zero, add_zero,
    show 1 - p = 1 + -p by ring, Real.rpow_add hq0, Real.rpow_one]
  ring

end Determinant

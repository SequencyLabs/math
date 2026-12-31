/-
D69N formalization, the route to `WitnessHartree`: node K6 of `BLUEPRINT.md`, sums over the cells of
a cubic lattice box.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Node K6: lattice sums

`K6_LatticeSums_holds`: with an absolute `C`, for all `K ≥ 1` and all `ξ ∈ ℝ³`, the sums over the
cells `n` of the box with `|ξ - c_n| ≥ ½` satisfy `∑ |ξ-c_n|⁻³ ≤ C(1 + log K)`,
`∑ |ξ-c_n|⁻⁴ ≤ C`, and over the tie cells `∑ |ξ-c_n|⁻² ≤ C(1 + log K)`; at most `C` centres are
within distance `4` of `ξ`; the box has `(4K)³` cells and the cavity at least `(K-1)³`.

## Proof

* `K6.exists_near`: for every `ξ` there is a cell `n₀` *of the box* (the cell containing the point
  of the box nearest to `ξ`) with `|n_i - n₀_i| - ½ ≤ |ξ_i - (c_n)_i|` for all cells `n` of the box.
  So with `m(n) = |n - n₀|_∞ ≤ 4K` (`K6.dist`) the cells with `|ξ - c_n| ≥ ½` have
  `|ξ - c_n| ≥ (m(n) + 1)/4`.  No separate treatment of far points `ξ` is needed.
* `K6.card_ball`, `K6.card_tie`: at most `(2j+1)³` cells have `m(n) ≤ j`, and at most `12 (2j+1)²`
  of them are tie cells, because these lie in `6` planes (counted twice).
* `K6.sum_le`, summation by parts: if at most `A (j+1)^q` elements have `m ≤ j`, then
  `∑ (m+1)⁻ᵖ ≤ A (J+1)^(q-p) + p A ∑_{j<J} (j+1)^(q-p-1)`.
* The harmonic sum is at most `1 + log(4K)`, and `∑ (j+1)⁻² ≤ 2`.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace D69N
namespace K6

/-! ## Summation by parts -/

/-- `(j+1)⁻ᵖ - (j+2)⁻ᵖ ≤ p (j+1)⁻ᵖ⁻¹`. -/
theorem step (p j : ℕ) :
    1 / ((j : ℝ) + 1) ^ p ≤ 1 / ((j : ℝ) + 1 + 1) ^ p + p / ((j : ℝ) + 1) ^ (p + 1) := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
  have hb : 1 + (p : ℝ) * (-(1 / ((j : ℝ) + 1 + 1))) ≤ (1 + -(1 / ((j : ℝ) + 1 + 1))) ^ p := by
    refine one_add_mul_le_pow ?_ p
    have : 1 / ((j : ℝ) + 1 + 1) ≤ 1 := by
      rw [div_le_one h2]
      linarith
    linarith
  have he : 1 + -(1 / ((j : ℝ) + 1 + 1)) = ((j : ℝ) + 1) / ((j : ℝ) + 1 + 1) := by
    field_simp
    ring
  rw [he, div_pow] at hb
  have hle : (p : ℝ) * (1 / ((j : ℝ) + 1 + 1)) ≤ p * (1 / ((j : ℝ) + 1)) := by
    gcongr
    linarith
  have h3 : 1 ≤ ((j : ℝ) + 1) ^ p / ((j : ℝ) + 1 + 1) ^ p + p * (1 / ((j : ℝ) + 1)) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / ((j : ℝ) + 1) ^ p by positivity)
  rw [mul_one] at h4
  refine h4.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp

/-- `(m+1)⁻ᵖ ≤ (J+1)⁻ᵖ + ∑_{m ≤ j < J} p (j+1)⁻ᵖ⁻¹`. -/
theorem one_div_pow_le (p m J : ℕ) (h : m ≤ J) :
    1 / ((m : ℝ) + 1) ^ p ≤ 1 / ((J : ℝ) + 1) ^ p
      + ∑ j ∈ range J, if m ≤ j then (p : ℝ) / ((j : ℝ) + 1) ^ (p + 1) else 0 := by
  induction J, h using Nat.le_induction with
  | base =>
    have : 0 ≤ ∑ j ∈ range m, if m ≤ j then (p : ℝ) / ((j : ℝ) + 1) ^ (p + 1) else 0 :=
      sum_nonneg fun j _ => by split_ifs <;> positivity
    linarith
  | succ J hJ ih =>
    rw [sum_range_succ, ite_eq_left hJ]
    have := step p J
    push_cast
    linarith

/-- Summation by parts for a finite sum over a set whose balls have polynomial size. -/
theorem sum_le {ι : Type} (S : Finset ι) (m : ι → ℕ) (A : ℝ) (p q J : ℕ)
    (hJ : ∀ n ∈ S, m n ≤ J)
    (hN : ∀ j : ℕ, ((S.filter fun n => m n ≤ j).card : ℝ) ≤ A * ((j : ℝ) + 1) ^ q) :
    ∑ n ∈ S, 1 / ((m n : ℝ) + 1) ^ p ≤ A * ((J : ℝ) + 1) ^ q * (1 / ((J : ℝ) + 1) ^ p)
      + ∑ j ∈ range J, A * ((j : ℝ) + 1) ^ q * (p / ((j : ℝ) + 1) ^ (p + 1)) := by
  refine (sum_le_sum fun n hn => one_div_pow_le p (m n) J (hJ n hn)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  have h0 : (S.card : ℝ) ≤ A * ((J : ℝ) + 1) ^ q := by
    have := hN J
    rwa [filter_true_of_mem hJ] at this
  refine add_le_add (mul_le_mul_of_nonneg_right h0 (by positivity)) (sum_le_sum fun j _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hN j) (by positivity)

/-- `∑_{j<J} 1/(j+1) ≤ 1 + log J`. -/
theorem sum_inv_le (J : ℕ) : ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log J := by
  have h := harmonic_le_one_add_log J
  rw [harmonic] at h
  push_cast at h
  simpa only [one_div] using h

/-- `∑_{j<J} 1/(j+1)² ≤ 2`. -/
theorem sum_inv_sq_le (J : ℕ) :
    ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
    have h : 1 / ((J : ℝ) + 1) ^ 2 ≤ 2 / ((J : ℝ) + 1) - 2 / ((J : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg hJ hJ, mul_nonneg hJ (mul_nonneg hJ hJ)]
    push_cast
    linarith

/-- `log(4K) ≤ 2 + log K`. -/
theorem log_four_mul {K : ℕ} (hK : 1 ≤ K) : Real.log ((4 * K : ℕ) : ℝ) ≤ 2 + Real.log K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  push_cast
  rw [Real.log_mul (by norm_num) hK'.ne']
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-! ## The nearest cell of the box -/

/-- Membership in the box, coordinatewise. -/
theorem mem_box {K : ℕ} {n : Fin 3 → ℤ} :
    n ∈ box K ↔ ∀ i, -(2 * (K : ℤ)) ≤ n i ∧ n i < 2 * K := by
  simp [box, Fintype.mem_piFinset]

/-- The sup distance `|n - n₀|_∞` of two cells. -/
def dist (n₀ n : Fin 3 → ℤ) : ℕ := univ.sup fun i => (n i - n₀ i).natAbs

theorem dist_le {n₀ n : Fin 3 → ℤ} {j : ℕ} : dist n₀ n ≤ j ↔ ∀ i, (n i - n₀ i).natAbs ≤ j := by
  simp [dist]

/-- One coordinate: the integer `a ∈ [-R, R)` nearest to `t - ½` satisfies
`|k - a| - ½ ≤ |t - k - ½|` for all integers `k ∈ [-R, R)`. -/
theorem exists_near_one (R : ℤ) (hR : 0 < R) (t : ℝ) : ∃ a : ℤ, -R ≤ a ∧ a < R ∧
    ∀ k : ℤ, -R ≤ k → k < R → |((k - a : ℤ) : ℝ)| - 1 / 2 ≤ |t - ((k : ℝ) + 1 / 2)| := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases lt_or_ge ⌊t⌋ (-R) with h | h
  · refine ⟨-R, le_rfl, by linarith, fun k hk _ => ?_⟩
    have h' : (⌊t⌋ : ℝ) + 1 ≤ -R := by exact_mod_cast h
    have hk' : (-R : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ k - -R)]
    have := neg_abs_le (t - ((k : ℝ) + 1 / 2))
    linarith
  rcases lt_or_ge ⌊t⌋ R with h' | h'
  · refine ⟨⌊t⌋, h, h', fun k _ _ => ?_⟩
    push_cast
    rcases abs_cases ((k : ℝ) - ⌊t⌋) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · have := neg_abs_le (t - ((k : ℝ) + 1 / 2))
      linarith
    · have := le_abs_self (t - ((k : ℝ) + 1 / 2))
      linarith
  · refine ⟨R - 1, by linarith, by linarith, fun k _ hk => ?_⟩
    have h3 : (R : ℝ) ≤ ⌊t⌋ := by exact_mod_cast h'
    have hk' : (k : ℝ) + 1 ≤ R := by exact_mod_cast hk
    push_cast
    rw [abs_of_nonpos (by linarith : (k : ℝ) - (R - 1) ≤ 0)]
    have := le_abs_self (t - ((k : ℝ) + 1 / 2))
    linarith

/-- For every `ξ` there is a cell `n₀` of the box such that every cell `n` of the box has
`|n - n₀|_∞ ≤ 4K` and `|n - n₀|_∞ - ½ ≤ |ξ - c_n|`. -/
theorem exists_near {K : ℕ} (hK : 1 ≤ K) (ξ : E3) : ∃ n₀ : Fin 3 → ℤ, ∀ n ∈ box K,
    dist n₀ n ≤ 4 * K ∧ (dist n₀ n : ℝ) - 1 / 2 ≤ ‖ξ - ctr n‖ := by
  choose a ha hb hc using fun i => exists_near_one (2 * (K : ℤ)) (by omega) (ξ i)
  refine ⟨a, fun n hn => ?_⟩
  rw [mem_box] at hn
  constructor
  · rw [dist_le]
    intro i
    have := hn i
    have := ha i
    have := hb i
    omega
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty
      fun i => (n i - a i).natAbs
    have hi' : (dist a n : ℝ) = |((n i - a i : ℤ) : ℝ)| := by
      rw [dist, hi, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hi']
    refine (hc i (n i) (hn i).1 (hn i).2).trans ?_
    have := PiLp.norm_apply_le (ξ - ctr n) i
    rwa [Real.norm_eq_abs] at this

/-- `|ξ - c_n| ≥ max(½, m - ½)` gives `|ξ - c_n|⁻ᵖ ≤ 4ᵖ (m+1)⁻ᵖ`. -/
theorem one_div_pow_norm_le {r : ℝ} {m : ℕ} (p : ℕ) (h1 : 1 / 2 ≤ r) (h2 : (m : ℝ) - 1 / 2 ≤ r) :
    1 / r ^ p ≤ 4 ^ p * (1 / ((m : ℝ) + 1) ^ p) := by
  have h : ((m : ℝ) + 1) / 4 ≤ r := by linarith
  have h0 : (0 : ℝ) < ((m : ℝ) + 1) / 4 := by positivity
  refine (one_div_le_one_div_of_le (pow_pos h0 p) (pow_le_pow_left₀ h0.le h p)).trans
    (le_of_eq ?_)
  rw [div_pow]
  field_simp

/-! ## Counting -/

/-- The cells with `|n - n₀|_∞ ≤ j`. -/
def ball (n₀ : Fin 3 → ℤ) (j : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i => Icc (n₀ i - j) (n₀ i + j)

theorem mem_ball {n₀ n : Fin 3 → ℤ} {j : ℕ} : n ∈ ball n₀ j ↔ dist n₀ n ≤ j := by
  rw [dist_le, ball, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [mem_Icc]
  omega

theorem card_interval (a : ℤ) (j : ℕ) : (Icc (a - j) (a + j)).card = 2 * j + 1 := by
  rw [Int.card_Icc]
  omega

/-- A ball has `(2j+1)³` cells. -/
theorem card_ball (n₀ : Fin 3 → ℤ) (j : ℕ) : (ball n₀ j).card = (2 * j + 1) ^ 3 := by
  simp only [ball, Fintype.card_piFinset, card_interval, prod_const, card_univ, Fintype.card_fin]

/-- The cells of a ball with `n_l = n_i` or `n_l = -1 - n_i` (one plane). -/
def plane (n₀ : Fin 3 → ℤ) (j : ℕ) (e : Fin 3 × Fin 3 × Bool) : Finset (Fin 3 → ℤ) :=
  (ball n₀ j).filter fun n => n e.2.1 = if e.2.2 then n e.1 else -1 - n e.1

/-- A plane meets a ball in at most `(2j+1)²` cells: drop the coordinate `l`. -/
theorem card_plane (n₀ : Fin 3 → ℤ) (j : ℕ) (e : Fin 3 × Fin 3 × Bool) (he : e.1 ≠ e.2.1) :
    (plane n₀ j e).card ≤ (2 * j + 1) ^ 2 := by
  obtain ⟨i, l, s⟩ := e
  have h2 : (Fintype.piFinset fun a : Fin 3 =>
      if a = l then ({0} : Finset ℤ) else Icc (n₀ a - j) (n₀ a + j)).card = (2 * j + 1) ^ 2 := by
    have h3 : ∀ a : Fin 3, (if a = l then ({0} : Finset ℤ) else Icc (n₀ a - j) (n₀ a + j)).card
        = if a = l then 1 else 2 * j + 1 := fun a => by
      split_ifs
      · exact card_singleton 0
      · exact card_interval _ _
    simp only [Fintype.card_piFinset, h3, Fin.prod_univ_three]
    fin_cases l <;> simp <;> ring
  rw [← h2]
  refine card_le_card_of_injOn (fun n => Function.update n l 0) (fun n hn => ?_)
    fun n hn n' hn' h => ?_
  · have hn := (mem_filter.1 (mem_coe.1 hn)).1
    rw [ball, Fintype.mem_piFinset] at hn
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun a => ?_)
    by_cases ha : a = l
    · subst ha
      simp
    · simpa [ha] using hn a
  · have h3 : ∀ a, a ≠ l → n a = n' a := fun a ha => by simpa [ha] using congrFun h a
    have e1 : n l = if s then n i else -1 - n i := (mem_filter.1 (mem_coe.1 hn)).2
    have e2 : n' l = if s then n' i else -1 - n' i := (mem_filter.1 (mem_coe.1 hn')).2
    funext a
    by_cases ha : a = l
    · rw [ha, e1, e2, h3 i he]
    · exact h3 a ha

/-- A ball has at most `12 (2j+1)²` tie cells. -/
theorem card_tie (n₀ : Fin 3 → ℤ) (j : ℕ) :
    ((ball n₀ j).filter Tie).card ≤ 12 * (2 * j + 1) ^ 2 := by
  have hs : (ball n₀ j).filter Tie ⊆
      ((univ : Finset (Fin 3 × Fin 3 × Bool)).filter fun e => e.1 ≠ e.2.1).biUnion
        (plane n₀ j) := by
    intro n hn
    obtain ⟨hb, i, l, hil, h1, h2⟩ := mem_filter.1 hn
    have h3 : |2 * n l + 1| = |2 * n i + 1| := h2.trans h1.symm
    rw [mem_biUnion]
    rcases abs_eq_abs.1 h3 with h | h
    · exact ⟨(i, l, true), by simp [hil], mem_filter.2 ⟨hb, by simp; omega⟩⟩
    · exact ⟨(i, l, false), by simp [hil], mem_filter.2 ⟨hb, by simp; omega⟩⟩
  have hc : ((univ : Finset (Fin 3 × Fin 3 × Bool)).filter fun e => e.1 ≠ e.2.1).card = 12 := by
    decide
  refine (card_le_card hs).trans ?_
  rw [← hc]
  exact card_biUnion_le_card_mul _ _ _ fun e he => card_plane n₀ j e (mem_filter.1 he).2

/-- The box has `(4K)³` cells. -/
theorem card_box (K : ℕ) : (box K).card = (4 * K) ^ 3 := by
  have h : (Ico (-(2 * (K : ℤ))) (2 * K)).card = 4 * K := by
    rw [Int.card_Ico]
    omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

/-- The cavity has at least `(K-1)³` cells. -/
theorem card_cavity (K : ℕ) : (K - 1) ^ 3 ≤ (cavity K).card := by
  have h : (Ico (-((K / 2 : ℕ) : ℤ)) ((K / 2 : ℕ) : ℤ)).card = 2 * (K / 2) := by
    rw [Int.card_Ico]
    omega
  have h1 : (Fintype.piFinset fun _ : Fin 3 =>
      Ico (-((K / 2 : ℕ) : ℤ)) ((K / 2 : ℕ) : ℤ)).card = (2 * (K / 2)) ^ 3 := by
    simp only [Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]
  refine (Nat.pow_le_pow_left (by omega : K - 1 ≤ 2 * (K / 2)) 3).trans (h1 ▸ card_le_card ?_)
  intro n hn
  simp only [Fintype.mem_piFinset, mem_Ico] at hn
  have hlt : ∀ i, |2 * n i + 1| < (K : ℤ) := fun i => by
    have := hn i
    rw [abs_lt]
    omega
  refine mem_filter.2 ⟨mem_box.2 fun i => ?_, max_lt (hlt 0) (max_lt (hlt 1) (hlt 2))⟩
  have := hn i
  omega

/-! ## The three sums -/

/-- `∑ |ξ - c_n|⁻³ ≤ C (1 + log K)`. -/
theorem sum_three {K : ℕ} (hK : 1 ≤ K) (ξ : E3) :
    ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖, 1 / ‖ξ - ctr n‖ ^ 3 ≤ 100000 * (1 + Real.log K) := by
  obtain ⟨n₀, h₀⟩ := exists_near hK ξ
  have hlog : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have h1 := sum_le ((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖) (dist n₀) 8 3 3 (4 * K)
    (fun n hn => (h₀ n (mem_filter.1 hn).1).1) fun j => by
      have : ((((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖).filter
          fun n => dist n₀ n ≤ j).card : ℝ) ≤ (2 * j + 1) ^ 3 := by
        exact_mod_cast (card_le_card fun n hn => mem_ball.2 (mem_filter.1 hn).2).trans
          (card_ball n₀ j).le
      refine this.trans ?_
      rw [show (8 : ℝ) * ((j : ℝ) + 1) ^ 3 = (2 * j + 2) ^ 3 by ring]
      gcongr
      norm_num
  have h2 : ∑ j ∈ range (4 * K), (8 : ℝ) * ((j : ℝ) + 1) ^ 3 *
      (((3 : ℕ) : ℝ) / ((j : ℝ) + 1) ^ (3 + 1)) = 24 * ∑ j ∈ range (4 * K), 1 / ((j : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    push_cast
    field_simp
    norm_num
  have h3 : (8 : ℝ) * (((4 * K : ℕ) : ℝ) + 1) ^ 3 * (1 / (((4 * K : ℕ) : ℝ) + 1) ^ 3) = 8 := by
    have : (0 : ℝ) < ((4 * K : ℕ) : ℝ) + 1 := by positivity
    field_simp
  rw [h2, h3] at h1
  have h4 := sum_inv_le (4 * K)
  have h5 := log_four_mul hK
  refine (sum_le_sum fun n hn => one_div_pow_norm_le 3 (mem_filter.1 hn).2
    (h₀ n (mem_filter.1 hn).1).2).trans ?_
  rw [← mul_sum]
  linarith

/-- `∑ |ξ - c_n|⁻⁴ ≤ C`. -/
theorem sum_four {K : ℕ} (hK : 1 ≤ K) (ξ : E3) :
    ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖, 1 / ‖ξ - ctr n‖ ^ 4 ≤ 100000 := by
  obtain ⟨n₀, h₀⟩ := exists_near hK ξ
  have h1 := sum_le ((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖) (dist n₀) 8 4 3 (4 * K)
    (fun n hn => (h₀ n (mem_filter.1 hn).1).1) fun j => by
      have : ((((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖).filter
          fun n => dist n₀ n ≤ j).card : ℝ) ≤ (2 * j + 1) ^ 3 := by
        exact_mod_cast (card_le_card fun n hn => mem_ball.2 (mem_filter.1 hn).2).trans
          (card_ball n₀ j).le
      refine this.trans ?_
      rw [show (8 : ℝ) * ((j : ℝ) + 1) ^ 3 = (2 * j + 2) ^ 3 by ring]
      gcongr
      norm_num
  have h2 : ∑ j ∈ range (4 * K), (8 : ℝ) * ((j : ℝ) + 1) ^ 3 *
      (((4 : ℕ) : ℝ) / ((j : ℝ) + 1) ^ (4 + 1))
      = 32 * ∑ j ∈ range (4 * K), 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    push_cast
    field_simp
    norm_num
  have hp : (0 : ℝ) < ((4 * K : ℕ) : ℝ) + 1 := by positivity
  have h3 : (8 : ℝ) * (((4 * K : ℕ) : ℝ) + 1) ^ 3 * (1 / (((4 * K : ℕ) : ℝ) + 1) ^ 4)
      = 8 / (((4 * K : ℕ) : ℝ) + 1) := by
    field_simp
  have h6 : 8 / (((4 * K : ℕ) : ℝ) + 1) ≤ 8 := by
    refine div_le_self (by norm_num) ?_
    linarith [(4 * K).cast_nonneg (α := ℝ)]
  have h7 : 0 ≤ 2 / (((4 * K : ℕ) : ℝ) + 1) := by positivity
  rw [h2, h3] at h1
  have h4 := sum_inv_sq_le (4 * K)
  refine (sum_le_sum fun n hn => one_div_pow_norm_le 4 (mem_filter.1 hn).2
    (h₀ n (mem_filter.1 hn).1).2).trans ?_
  rw [← mul_sum]
  linarith

/-- `∑ |ξ - c_n|⁻² ≤ C (1 + log K)` over the tie cells. -/
theorem sum_tie {K : ℕ} (hK : 1 ≤ K) (ξ : E3) :
    ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n, 1 / ‖ξ - ctr n‖ ^ 2
      ≤ 100000 * (1 + Real.log K) := by
  obtain ⟨n₀, h₀⟩ := exists_near hK ξ
  have hlog : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have h1 := sum_le ((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n) (dist n₀) 48 2 2 (4 * K)
    (fun n hn => (h₀ n (mem_filter.1 hn).1).1) fun j => by
      have hs : (((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n).filter
          fun n => dist n₀ n ≤ j) ⊆ (ball n₀ j).filter Tie := fun n hn => by
        obtain ⟨h, hj⟩ := mem_filter.1 hn
        exact mem_filter.2 ⟨mem_ball.2 hj, (mem_filter.1 h).2.2⟩
      have : ((((box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n).filter
          fun n => dist n₀ n ≤ j).card : ℝ) ≤ 12 * (2 * j + 1) ^ 2 := by
        exact_mod_cast (card_le_card hs).trans (card_tie n₀ j)
      refine this.trans ?_
      rw [show (48 : ℝ) * ((j : ℝ) + 1) ^ 2 = 12 * (2 * j + 2) ^ 2 by ring]
      gcongr
      norm_num
  have h2 : ∑ j ∈ range (4 * K), (48 : ℝ) * ((j : ℝ) + 1) ^ 2 *
      (((2 : ℕ) : ℝ) / ((j : ℝ) + 1) ^ (2 + 1)) = 96 * ∑ j ∈ range (4 * K), 1 / ((j : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    push_cast
    field_simp
    norm_num
  have h3 : (48 : ℝ) * (((4 * K : ℕ) : ℝ) + 1) ^ 2 * (1 / (((4 * K : ℕ) : ℝ) + 1) ^ 2) = 48 := by
    have : (0 : ℝ) < ((4 * K : ℕ) : ℝ) + 1 := by positivity
    field_simp
  rw [h2, h3] at h1
  have h4 := sum_inv_le (4 * K)
  have h5 := log_four_mul hK
  refine (sum_le_sum fun n hn => one_div_pow_norm_le 2 (mem_filter.1 hn).2.1
    (h₀ n (mem_filter.1 hn).1).2).trans ?_
  rw [← mul_sum]
  linarith

/-- At most `9³ = 729` centres are within distance `4` of `ξ`. -/
theorem card_close {K : ℕ} (hK : 1 ≤ K) (ξ : E3) :
    ((box K).filter fun n => ‖ξ - ctr n‖ < 4).card ≤ 729 := by
  obtain ⟨n₀, h₀⟩ := exists_near hK ξ
  refine (card_le_card fun n hn => ?_).trans (card_ball n₀ 4).le
  obtain ⟨hb, hlt⟩ := mem_filter.1 hn
  have h : (dist n₀ n : ℝ) < ((5 : ℕ) : ℝ) := by
    push_cast
    linarith [(h₀ n hb).2]
  exact mem_ball.2 (Nat.lt_succ_iff.1 (Nat.cast_lt.1 h))

end K6

/-- **K6, lattice sums.**  With an absolute `C`, for all `K ≥ 1` and all `ξ ∈ ℝ³`, the sums being
over the cells `n` of the box with `|ξ - c_n| ≥ ½`: `∑ |ξ-c_n|⁻³ ≤ C(1 + log K)`,
`∑ |ξ-c_n|⁻⁴ ≤ C`, and over the tie cells `∑ |ξ-c_n|⁻² ≤ C(1 + log K)`.  At most `C` centres are
within distance `4` of `ξ`; the box has `(4K)³` cells and the cavity at least `(K-1)³`. -/
theorem K6_LatticeSums_holds : K6_LatticeSums :=
  ⟨100000, by norm_num, fun _ hK => ⟨K6.sum_three hK, K6.sum_four hK, K6.sum_tie hK,
    fun ξ => (Nat.cast_le.2 (K6.card_close hK ξ)).trans (by norm_num), K6.card_box _,
    K6.card_cavity _⟩⟩

end D69N

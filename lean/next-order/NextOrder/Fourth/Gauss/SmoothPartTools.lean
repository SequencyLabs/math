module

public import NextOrder.Fourth.Stub.G6

/-!
# Tools for the smooth part (node B of Theorem G)

Powers of the logarithm, sums of the multiplicities, a Riemann sum up to a threshold, and the
Euler-Maclaurin formula on the grid `ν_l / s`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G8

/-! ### Powers of the logarithm -/

theorem log_pow_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s → Real.log s ^ K ≤ C * s ^ ε := by
  have he : 0 < ε / (K + 1) := by positivity
  refine ⟨(1 / (ε / (K + 1))) ^ K, by positivity, fun s hs => ?_⟩
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ s) he
  have h0 := Real.log_nonneg hs
  calc Real.log s ^ K ≤ (s ^ (ε / (K + 1)) / (ε / (K + 1))) ^ K := by gcongr
    _ = (1 / (ε / (K + 1))) ^ K * s ^ (ε / (K + 1) * K) := by
        rw [div_eq_mul_one_div, mul_pow, ← Real.rpow_natCast (s ^ (ε / (K + 1))),
          ← Real.rpow_mul (by linarith)]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs ?_) (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- A power of the logarithm costs an arbitrarily small power. -/
theorem log_mul_rpow_le (K : ℕ) {a b : ℝ} (h : a < b) :
    ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s → Real.log s ^ K * s ^ a ≤ C * s ^ b := by
  obtain ⟨C, hC, H⟩ := log_pow_le K (sub_pos.2 h)
  refine ⟨C, hC, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  calc _ ≤ C * s ^ (b - a) * s ^ a := by gcongr; exact H s hs
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hs0]; congr 2; ring

/-! ### Angular momenta and multiplicities -/

theorem le_nuu {d : ℕ} (hd : 2 ≤ d) (l : ℕ) : (l : ℝ) ≤ nuu d l := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold nuu; linarith

theorem nuu_nonneg {d : ℕ} (hd : 2 ≤ d) (l : ℕ) : 0 ≤ nuu d l :=
  (Nat.cast_nonneg l).trans (le_nuu hd l)

theorem nuu_le (d l : ℕ) : nuu d l ≤ l + d := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold nuu; linarith

theorem half_le_nuu {d : ℕ} (hd : 2 ≤ d) {l : ℕ} (hl : d = 2 → 1 ≤ l) :
    ((l : ℝ) + 1) / 2 ≤ nuu d l := by
  rcases Nat.lt_or_ge 2 d with h | h
  · have : (3 : ℝ) ≤ d := by exact_mod_cast h
    have := Nat.cast_nonneg (α := ℝ) l
    unfold nuu; linarith
  · have h2 : d = 2 := le_antisymm h hd
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl h2
    subst h2
    unfold nuu; push_cast; linarith

theorem lt_of_mem_range {s : ℝ} {l : ℕ} (hl : l ∈ Finset.range ⌈s⌉₊) : (l : ℝ) < s :=
  Nat.lt_ceil.1 (Finset.mem_range.1 hl)

theorem ceil_le_two_mul {s : ℝ} (hs : 1 ≤ s) : (⌈s⌉₊ : ℝ) ≤ 2 * s := by
  have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ s)).le
  linarith

/-- `∑ (1+ν_l)^e ≤ C s^{e+2}` for every integer `e ≥ -2`. -/
theorem sum_zpow {d : ℕ} (hd : 2 ≤ d) {e : ℤ} {n : ℕ} (he : e = n - 2) :
    ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s → ∑ l ∈ Finset.range ⌈s⌉₊, (1 + nuu d l) ^ e ≤ C * s ^ n := by
  have hsum : Summable fun l : ℕ => 1 / ((l : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  have h0 : 0 ≤ ∑' l : ℕ, 1 / ((l : ℝ) + 1) ^ 2 := tsum_nonneg fun l => by positivity
  refine ⟨(2 + d) ^ n * ∑' l : ℕ, 1 / ((l : ℝ) + 1) ^ 2, by positivity, fun s hs => ?_⟩
  calc _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊, ((2 + d) * s) ^ n * (1 / ((l : ℝ) + 1) ^ 2) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have h1 := nuu_nonneg hd l
        have h2 := le_nuu hd l
        have h3 := nuu_le d l
        have h4 := lt_of_mem_range hl
        have h5 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h6 : (1 + nuu d l) ^ e = (1 + nuu d l) ^ n * (1 / (1 + nuu d l) ^ 2) := by
          rw [he, zpow_sub₀ (by positivity), zpow_natCast]
          norm_num [div_eq_mul_inv]
        rw [h6]
        have h7 : 1 + nuu d l ≤ (2 + d) * s := by nlinarith
        have h8 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
        gcongr ?_ ^ n * (1 / ?_ ^ 2)
        linarith
    _ = ((2 + d) * s) ^ n * ∑ l ∈ Finset.range ⌈s⌉₊, 1 / ((l : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((2 + d) * s) ^ n * ∑' l : ℕ, 1 / ((l : ℝ) + 1) ^ 2 := by
        gcongr
        exact hsum.sum_le_tsum _ fun l _ => by positivity
    _ = _ := by rw [mul_pow]; ring

theorem sum_mult {d : ℕ} (hd : 2 ≤ d) :
    ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s → ∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult d l ≤ C * s ^ (d - 1) := by
  obtain ⟨C, hC⟩ := mult_le d hd
  have hC0 : 0 ≤ C := by simpa using (hC 0).1.trans (hC 0).2
  refine ⟨C * 2 ^ (d - 1), by positivity, fun s hs => ?_⟩
  calc _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊, C * (2 * s) ^ (d - 2) := by
        refine Finset.sum_le_sum fun l hl => (hC l).2.trans ?_
        have h4 := lt_of_mem_range hl
        gcongr
        linarith
    _ = ⌈s⌉₊ * (C * (2 * s) ^ (d - 2)) := by simp
    _ ≤ (2 * s) * (C * (2 * s) ^ (d - 2)) := by gcongr; exact ceil_le_two_mul hs
    _ = _ := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
        rw [show 2 + n - 2 = n by omega, show 2 + n - 1 = n + 1 by omega]; ring

/-- The sum with one power less; for `d = 2` it is harmonic. -/
theorem sum_mult_div {d : ℕ} (hd : 2 ≤ d) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    ∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult d l / (l + 1) ≤ C * s ^ (d - 2) * Real.log s := by
  obtain ⟨C, hC⟩ := mult_le d hd
  have hC0 : 0 ≤ C := by simpa using (hC 0).1.trans (hC 0).2
  refine ⟨C * 2 ^ (d - 2) * 3, by positivity, fun s hs => ?_⟩
  have hl1 : 1 ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hh : ∑ l ∈ Finset.range ⌈s⌉₊, 1 / ((l : ℝ) + 1) ≤ 3 * Real.log s := by
    have h1 := harmonic_le_one_add_log ⌈s⌉₊
    have h2 : ((harmonic ⌈s⌉₊ : ℚ) : ℝ) = ∑ l ∈ Finset.range ⌈s⌉₊, 1 / ((l : ℝ) + 1) := by
      rw [harmonic]; push_cast; simp
    have h3 : (0 : ℝ) < ⌈s⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
    have h4 : Real.log ⌈s⌉₊ ≤ Real.log 2 + Real.log s := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log h3 (ceil_le_two_mul (by linarith))
    have := Real.log_two_lt_d9
    rw [← h2]; linarith
  calc _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊, C * (2 * s) ^ (d - 2) * (1 / ((l : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have h4 := lt_of_mem_range hl
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_right ((hC l).2.trans ?_) (by positivity)
        gcongr
        linarith
    _ = C * (2 * s) ^ (d - 2) * ∑ l ∈ Finset.range ⌈s⌉₊, 1 / ((l : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ C * (2 * s) ^ (d - 2) * (3 * Real.log s) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The leading term of the multiplicity. -/
theorem mult_approx {d : ℕ} (hd : 2 ≤ d) : ∃ C ≥ 0, ∀ l : ℕ,
    |Gauss.mult d l - 2 / (d - 2).factorial * nuu d l ^ (d - 2)| ≤
      C * (1 + nuu d l) ^ ((d : ℤ) - 4) := by
  rcases Nat.lt_or_ge 2 d with h | h
  · obtain ⟨C, hC⟩ := mult_expand d hd
    have hf : (0 : ℝ) < (d - 2).factorial := by positivity
    refine ⟨|C| + 2 / (d - 2).factorial * |mc d|, by positivity, fun l => ?_⟩
    have h1 := hC l (by omega)
    have h2 := nuu_nonneg hd l
    have h3 : |mc d * nuu d l ^ ((d : ℤ) - 4)| ≤ |mc d| * (1 + nuu d l) ^ ((d : ℤ) - 4) := by
      rw [abs_mul]
      rcases Nat.lt_or_ge 3 d with h' | h'
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (zpow_nonneg h2 _)]
        exact zpow_le_zpow_left₀ (by omega) h2 (by linarith)
      · have h3 : d = 3 := by omega
        subst h3
        simp [mc]
    have h4 : (1 + nuu d l) ^ ((d : ℤ) - 6) ≤ (1 + nuu d l) ^ ((d : ℤ) - 4) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    have h5 : Gauss.mult d l - 2 / (d - 2).factorial * nuu d l ^ (d - 2) =
        (Gauss.mult d l - 2 / (d - 2).factorial * (nuu d l ^ (d - 2) -
          mc d * nuu d l ^ ((d : ℤ) - 4))) -
        2 / (d - 2).factorial * (mc d * nuu d l ^ ((d : ℤ) - 4)) := by ring
    rw [h5]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (d - 2).factorial), add_mul]
    refine add_le_add (h1.trans ?_) ?_
    · calc _ ≤ |C| * (1 + nuu d l) ^ ((d : ℤ) - 6) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ _ := by gcongr
    · rw [mul_assoc]; gcongr
  · have h2 : d = 2 := le_antisymm h hd
    subst h2
    refine ⟨1, zero_le_one, fun l => ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [Gauss.mult, nuu]; norm_num
    · rw [mult_two l hl]
      have := nuu_nonneg hd l
      simp; positivity

/-! ### A Riemann sum up to a threshold -/

/-- **Riemann sum** for a function that is Lipschitz on `[0,x₁]` and cut off at `x₁`. -/
theorem riemann {F : ℝ → ℝ} {x₁ M h a : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (ha : 0 ≤ a) (hx : 0 ≤ x₁)
    (bd : ∀ x ∈ Icc 0 x₁, |F x| ≤ M)
    (lip : ∀ x ∈ Icc 0 x₁, ∀ y ∈ Icc 0 x₁, |F x - F y| ≤ M * |x - y|) (N : ℕ)
    (hN : x₁ ≤ h * (N + a)) :
    |h * (∑ l ∈ (Finset.range N).filter (fun l : ℕ => h * (l + a) < x₁), F (h * (l + a))) -
      ∫ x in (0 : ℝ)..x₁, F x| ≤ (a + 1 + h * N) * M * h := by
  have cF : ContinuousOn F (Icc 0 x₁) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x hx y hy => lip x hx y hy).continuousOn
  have hint {u v : ℝ} (hu : u ∈ Icc 0 x₁) (hv : v ∈ Icc 0 x₁) : IntervalIntegrable F volume u v :=
    (cF.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hc {x : ℝ} (h0 : 0 ≤ x) : min x x₁ ∈ Icc 0 x₁ := ⟨le_min h0 hx, min_le_right _ _⟩
  have step (x : ℝ) (h0 : 0 ≤ x) :
      |h * (if x < x₁ then F x else 0) - ∫ t in (min x x₁)..(min (x + h) x₁), F t| ≤
        M * h ^ 2 + M * h * ((if x < x₁ then 1 else 0) - (if x + h < x₁ then 1 else 0)) := by
    rcases lt_or_ge x x₁ with h1 | h1
    · have hm : min x x₁ = x := min_eq_left h1.le
      have hz := hc (x := x + h) (by linarith)
      have hx' : x ∈ Icc 0 x₁ := ⟨h0, h1.le⟩
      set z := min (x + h) x₁ with hzd
      have hxz : x ≤ z := le_min (by linarith) h1.le
      have hzh : z ≤ x + h := min_le_left _ _
      have e : h * F x - ∫ t in x..z, F t =
          (∫ t in x..z, (F x - F t)) + (h - (z - x)) * F x := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hint hx' hz)]
        simp; ring
      have i1 : |∫ t in x..z, (F x - F t)| ≤ M * h ^ 2 := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := z)
          (f := fun t => F x - F t) (C := M * h) fun t ht => by
            rw [uIoc_of_le hxz] at ht
            refine (lip x hx' t ⟨h0.trans ht.1.le, ht.2.trans hz.2⟩).trans ?_
            gcongr
            rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z - x)] at this
        refine this.trans ?_
        have : M * h * (z - x) ≤ M * h * h := by gcongr; linarith
        linarith
      have i2 : |(h - (z - x)) * F x| ≤ M * h * (1 - (if x + h < x₁ then 1 else 0)) := by
        split_ifs with h2
        · have : z = x + h := min_eq_left h2.le
          simp [this]
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          have := bd x hx'
          calc _ ≤ h * M := by gcongr; linarith
            _ = _ := by ring
      rw [ite_eq_left h1, ite_eq_left h1, hm, e]
      exact (abs_add_le _ _).trans (add_le_add i1 i2)
    · have h2 : ¬ x < x₁ := not_lt.2 h1
      have h3 : ¬ x + h < x₁ := not_lt.2 (by linarith)
      rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, min_eq_right h1,
        min_eq_right (by linarith)]
      simp; positivity
  have ind (n : ℕ) : |h * (∑ l ∈ Finset.range n, if h * (l + a) < x₁ then F (h * (l + a)) else 0) -
      ∫ t in (min (h * a) x₁)..(min (h * (n + a)) x₁), F t| ≤ n * (M * h ^ 2) +
        M * h * ((if h * a < x₁ then 1 else 0) - (if h * (n + a) < x₁ then 1 else 0)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : 0 ≤ h * (n + a) := by positivity
      have hs := step _ h0
      have e1 : h * ((n + 1 : ℕ) + a) = h * (n + a) + h := by push_cast; ring
      rw [e1, Finset.sum_range_succ, mul_add,
        ← intervalIntegral.integral_add_adjacent_intervals (b := min (h * (n + a)) x₁)
          (hint (hc (by positivity)) (hc h0)) (hint (hc h0) (hc (by linarith)))]
      have e2 (p q r t : ℝ) : p + q - (r + t) = (p - r) + (q - t) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ((add_le_add ih hs).trans (le_of_eq ?_))
      push_cast; ring
  have h1 := ind N
  rw [min_eq_right hN, ite_eq_right (not_lt.2 hN)] at h1
  have h0 : 0 ≤ h * a := by positivity
  have h2 : |∫ t in (0 : ℝ)..(min (h * a) x₁), F t| ≤ M * (h * a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := min (h * a) x₁)
      (f := F) (C := M) fun t ht => by
        rw [uIoc_of_le (hc h0).1] at ht
        exact bd t ⟨ht.1.le, ht.2.trans (min_le_right _ _)⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hc h0).1] at this
    refine this.trans ?_
    gcongr
    exact min_le_left _ _
  have h3 : (if h * a < x₁ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h4 : M * h * ((if h * a < x₁ then (1 : ℝ) else 0) - 0) ≤ M * h * 1 := by
    gcongr; linarith
  rw [Finset.sum_filter, ← intervalIntegral.integral_add_adjacent_intervals
    (hint ⟨le_rfl, hx⟩ (hc h0)) (hint (hc h0) ⟨hx, le_rfl⟩)]
  have e3 (p q r : ℝ) : p - (q + r) = (p - r) - q := by ring
  rw [e3]
  refine (abs_sub _ _).trans ((add_le_add (h1.trans (add_le_add le_rfl h4)) h2).trans
    (le_of_eq ?_))
  ring

/-! ### Euler-Maclaurin on the grid of the angular momenta -/

theorem sum_range_eq {f : ℕ → ℝ} {M N : ℕ} (hM : ∀ n ≥ M, f n = 0) (hN : ∀ n ≥ N, f n = 0) :
    ∑ n ∈ Finset.range M, f n = ∑ n ∈ Finset.range N, f n := by
  rcases le_total M N with h | h
  · exact Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn =>
      hM n (by simpa using hn)
  · exact (Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn =>
      hN n (by simpa using hn)).symm

/-- **Euler-Maclaurin on the grid `ν_l/s`, `d ≥ 3`.**  The first `l` that are missing for `d ≥ 5`
cost `O(s⁻³)`, because `g` vanishes to second order at `0`. -/
theorem em_grid {d : ℕ} (hd : 3 ≤ d) {g g₁ g₂ g₃ : ℝ → ℝ} {x₀ V W : ℝ} (hx : 0 < x₀)
    (hx1 : x₀ ≤ 1) (c₀ : ContinuousOn g (Icc 0 x₀))
    (c₁ : ContinuousOn g₁ (Icc 0 x₀)) (h₁ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g₁ (g₂ x) x) (h₃ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g₂ (g₃ x) x)
    (hV0 : 0 ≤ V)
    (hV : ∀ x ∈ Ioo 0 x₀, |g₂ x| ≤ V ∧ |g₃ x| ≤ V) (e0 : g x₀ = 0) (e1 : g₁ x₀ = 0)
    (e2 : ∀ x ≥ x₀, g x = 0) (z1 : 4 ≤ d → g₁ 0 = 0) (hW : 0 ≤ W)
    (small : 4 ≤ d → ∀ x ≥ 0, |g x| ≤ W * x ^ 2) {s : ℝ} (hs : 1 ≤ s) :
    |s⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊, g (nuu d l / s)) -
      ((∫ x in (0 : ℝ)..x₀, g x) + if d = 3 then (s⁻¹) ^ 2 / 24 * g₁ 0 else 0)| ≤
        (2 * V + d ^ 3 * W) * (s⁻¹) ^ 3 := by
  have hs0 : 0 < s := by linarith
  have hh : 0 < s⁻¹ := by positivity
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  obtain ⟨E1, E2⟩ := euler_mac hx c₀ c₁ h₁ h₂ h₃ hV e0 e1 e2 hh hh1
  -- both parities
  obtain ⟨k, θ, hk, hk3, hθ, hν, hE⟩ : ∃ (k : ℕ) (θ : ℝ), k + 2 ≤ d ∧ (d = 3 → k = 0) ∧
      (0 ≤ θ ∧ θ ≤ 1) ∧ (∀ l : ℕ, nuu d l = l + k + θ) ∧
      |s⁻¹ * (∑ n ∈ Finset.range ⌈x₀ / s⁻¹⌉₊, g (s⁻¹ * (n + θ))) -
        ((∫ x in (0 : ℝ)..x₀, g x) + if d = 3 then (s⁻¹) ^ 2 / 24 * g₁ 0 else 0)| ≤
          (1 + x₀) * V * (s⁻¹) ^ 3 := by
    rcases Nat.even_or_odd' d with ⟨m, hm | hm⟩
    · refine ⟨m - 2, 1, by omega, by omega, by norm_num, fun l => ?_, ?_⟩
      · rw [Nat.cast_sub (by omega)]; unfold nuu; rw [hm]; push_cast; ring
      · have h4 : 4 ≤ d := by omega
        have g0 : g 0 = 0 := by
          have := small h4 0 le_rfl
          simpa using this
        rw [ite_eq_right (by omega), add_zero]
        rw [z1 h4, g0] at E2
        simpa using E2
    · refine ⟨m - 1, 1 / 2, by omega, by omega, by norm_num, fun l => ?_, ?_⟩
      · rw [Nat.cast_sub (by omega)]; unfold nuu; rw [hm]; push_cast; ring
      · split_ifs with h3
        · exact E1
        · rw [z1 (by omega)] at E1
          simpa using E1
  have zero (n : ℕ) (hn : x₀ ≤ s⁻¹ * (n + θ)) : g (s⁻¹ * (n + θ)) = 0 := e2 _ hn
  have key : ∑ n ∈ Finset.range ⌈x₀ / s⁻¹⌉₊, g (s⁻¹ * (n + θ)) =
      ∑ n ∈ Finset.range k, g (s⁻¹ * (n + θ)) + ∑ l ∈ Finset.range ⌈s⌉₊, g (nuu d l / s) := by
    rw [sum_range_eq (N := k + ⌈s⌉₊) (fun n hn => zero n ?_) (fun n hn => zero n ?_),
      Finset.sum_range_add]
    · congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hν]; congr 1; push_cast; field_simp; ring
    · have : x₀ / s⁻¹ ≤ n := Nat.ceil_le.1 hn
      rw [div_le_iff₀ hh] at this
      have := mul_nonneg hh.le hθ.1
      linarith
    · have h1 : (⌈s⌉₊ : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left _ _).trans hn
      have h2 := (Nat.le_ceil s).trans h1
      have h3 : s⁻¹ * s ≤ s⁻¹ * (n + θ) := by gcongr; linarith [hθ.1]
      rw [inv_mul_cancel₀ hs0.ne'] at h3
      linarith
  have miss : |∑ n ∈ Finset.range k, g (s⁻¹ * (n + θ))| ≤ d ^ 3 * W * (s⁻¹) ^ 2 := by
    rcases Nat.lt_or_ge 3 d with h4 | h4
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range k, W * (s⁻¹ * d) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' : (n : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hn
            have hk' : (k : ℝ) + 2 ≤ d := by exact_mod_cast hk
            have := hθ.1
            have := hθ.2
            refine (small h4 _ (by positivity)).trans ?_
            gcongr
            linarith
        _ = k * (W * (s⁻¹ * d) ^ 2) := by simp
        _ ≤ d * (W * (s⁻¹ * d) ^ 2) := by gcongr; omega
        _ = _ := by ring
    · rw [hk3 (by omega)]; simp; positivity
  rw [key, mul_add] at hE
  have e3 (p q r : ℝ) : q - r = (p + q - r) - p := by ring
  rw [e3 (s⁻¹ * ∑ n ∈ Finset.range k, g (s⁻¹ * (n + θ)))]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hh]
  calc _ ≤ (1 + x₀) * V * (s⁻¹) ^ 3 + s⁻¹ * (d ^ 3 * W * (s⁻¹) ^ 2) := by gcongr
    _ ≤ (1 + 1) * V * (s⁻¹) ^ 3 + s⁻¹ * (d ^ 3 * W * (s⁻¹) ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Products with a power -/

theorem lip_of_deriv {f f' : ℝ → ℝ} {x₀ V : ℝ} (c : ContinuousOn f (Icc 0 x₀))
    (h : ∀ x ∈ Ioo 0 x₀, HasDerivAt f (f' x) x) (hV : ∀ x ∈ Ioo 0 x₀, |f' x| ≤ V) :
    ∀ x ∈ Icc 0 x₀, ∀ y ∈ Icc 0 x₀, |f x - f y| ≤ V * |x - y| := by
  have key : ∀ x ∈ Icc 0 x₀, ∀ y ∈ Icc 0 x₀, x < y → |f x - f y| ≤ V * |x - y| := by
    intro x hx y hy hxy
    obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f f' hxy (c.mono (Icc_subset_Icc hx.1 hy.2))
      fun z hz => h z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
    have h1 := hV z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
    have h2 : f x - f y = f' z * (x - y) := by
      rw [e]; field_simp [(sub_pos.2 hxy).ne']; ring
    rw [h2, abs_mul]
    gcongr
  intro x hx y hy
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact key x hx y hy h1
  · simp [h1]
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y hy x hx h1

theorem hasDerivAt_pow_coeff (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ n) (c * n * x ^ (n - 1)) x := by
  simpa [mul_assoc] using (hasDerivAt_pow n x).const_mul c

/-- A bound for one term of a derivative on `[0,1]`. -/
theorem abs_term_le {c C x y V : ℝ} (hc : |c| ≤ C) (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ V)
    (j : ℕ) : |c * x ^ j * y| ≤ C * V := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  rw [abs_mul]
  refine mul_le_mul ?_ hy (abs_nonneg _) hC
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
  calc _ ≤ C * 1 := mul_le_mul hc (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 _) hC
    _ = C := mul_one C

/-- Derivatives of `L ↦ L^n A(L)` and their bounds. -/
theorem prod_data {A A₁ A₂ A₃ : ℝ → ℝ} {x₀ V : ℝ} (hx : x₀ ≤ 1) (n : ℕ)
    (c₀ : ContinuousOn A (Icc 0 x₀)) (c₁ : ContinuousOn A₁ (Icc 0 x₀))
    (hb : ∀ x ∈ Icc 0 x₀, |A x| ≤ V ∧ |A₁ x| ≤ V)
    (h : ∀ x ∈ Ioo 0 x₀, HasDerivAt A (A₁ x) x ∧ HasDerivAt A₁ (A₂ x) x ∧
      HasDerivAt A₂ (A₃ x) x ∧ |A₂ x| ≤ V ∧ |A₃ x| ≤ V) :
    ∃ g₁ g₂ g₃ : ℝ → ℝ, (∀ x, g₁ x = n * x ^ (n - 1) * A x + x ^ n * A₁ x) ∧
      ContinuousOn (fun x => x ^ n * A x) (Icc 0 x₀) ∧ ContinuousOn g₁ (Icc 0 x₀) ∧
      (∀ x ∈ Icc 0 x₀, |x ^ n * A x| ≤ 8 * (n + 1) ^ 3 * V) ∧
      ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun x => x ^ n * A x) (g₁ x) x ∧ HasDerivAt g₁ (g₂ x) x ∧
        HasDerivAt g₂ (g₃ x) x ∧ |g₁ x| ≤ 8 * (n + 1) ^ 3 * V ∧ |g₂ x| ≤ 8 * (n + 1) ^ 3 * V ∧
        |g₃ x| ≤ 8 * (n + 1) ^ 3 * V := by
  set a₁ : ℝ := (n : ℝ) with ha₁
  set a₂ : ℝ := a₁ * ((n - 1 : ℕ) : ℝ) with ha₂
  set a₃ : ℝ := a₂ * ((n - 1 - 1 : ℕ) : ℝ) with ha₃
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k₁ : |a₁| ≤ (n + 1 : ℝ) ^ 3 := by
    rw [abs_of_nonneg hn]; nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  have b₁ : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have b₂ : ((n - 1 - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have k₂ : |a₂| ≤ (n + 1 : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc a₂ ≤ (n : ℝ) * n := by rw [ha₂]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  have k₃ : |a₃| ≤ (n + 1 : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc a₃ ≤ (n : ℝ) * n * n := by rw [ha₃, ha₂]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  have k₀ : |(1 : ℝ)| ≤ (n + 1 : ℝ) ^ 3 := by
    rw [abs_one]; nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  refine ⟨fun x => a₁ * x ^ (n - 1) * A x + 1 * x ^ n * A₁ x,
    fun x => a₂ * x ^ (n - 1 - 1) * A x + 2 * (a₁ * x ^ (n - 1) * A₁ x) + 1 * x ^ n * A₂ x,
    fun x => a₃ * x ^ (n - 1 - 1 - 1) * A x + 3 * (a₂ * x ^ (n - 1 - 1) * A₁ x) +
      3 * (a₁ * x ^ (n - 1) * A₂ x) + 1 * x ^ n * A₃ x, fun x => by simp only [one_mul],
    by fun_prop, by fun_prop, fun x hx' => ?_, fun x hx' => ?_⟩
  · have hV : 0 ≤ V := (abs_nonneg _).trans (hb x hx').1
    have := abs_term_le k₀ ⟨hx'.1, hx'.2.trans hx⟩ (hb x hx').1 n
    rw [one_mul] at this
    refine this.trans ?_
    have : 0 ≤ (n + 1 : ℝ) ^ 3 * V := by positivity
    linarith
  · obtain ⟨d₀, d₁, d₂, v₂, v₃⟩ := h x hx'
    have hI : x ∈ Icc 0 x₀ := ⟨hx'.1.le, hx'.2.le⟩
    have hI1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.le, hx'.2.le.trans hx⟩
    obtain ⟨v₀, v₁⟩ := hb x hI
    have hV : 0 ≤ V := (abs_nonneg _).trans v₀
    have hP : 0 ≤ (n + 1 : ℝ) ^ 3 * V := by positivity
    have p₀ : HasDerivAt (fun x : ℝ => 1 * x ^ n) (a₁ * x ^ (n - 1)) x := by
      simpa using hasDerivAt_pow_coeff n 1 x
    have p₁ := hasDerivAt_pow_coeff (n - 1) a₁ x
    have p₂ := hasDerivAt_pow_coeff (n - 1 - 1) a₂ x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ((hasDerivAt_pow n x).mul d₀).congr_deriv ?_
      ring
    · refine ((p₁.mul d₀).add (p₀.mul d₁)).congr_deriv ?_
      ring
    · refine (((p₂.mul d₀).add ((p₁.mul d₁).const_mul 2)).add (p₀.mul d₂)).congr_deriv ?_
      ring
    · refine (abs_add_le _ _).trans ?_
      have t1 := abs_term_le k₁ hI1 v₀ (n - 1)
      have t2 := abs_term_le k₀ hI1 v₁ n
      linarith
    · refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have t1 := abs_term_le k₂ hI1 v₀ (n - 1 - 1)
      have t2 := abs_term_le k₁ hI1 v₁ (n - 1)
      have t3 := abs_term_le k₀ hI1 v₂ n
      linarith
    · refine (abs_add_le _ _).trans ((add_le_add_left ((abs_add_le _ _).trans
        (add_le_add_left (abs_add_le _ _) _)) _).trans ?_)
      rw [abs_mul 3, abs_mul 3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have t1 := abs_term_le k₃ hI1 v₀ (n - 1 - 1 - 1)
      have t2 := abs_term_le k₂ hI1 v₁ (n - 1 - 1)
      have t3 := abs_term_le k₁ hI1 v₂ (n - 1)
      have t4 := abs_term_le k₀ hI1 v₃ n
      linarith

/-- A function that vanishes beyond `x₀` has the same integral up to `x₀` and up to `1`. -/
theorem integral_cut {g : ℝ → ℝ} {x₀ : ℝ} (hx : 0 ≤ x₀) (hx1 : x₀ ≤ 1)
    (c : ContinuousOn g (Icc 0 x₀)) (h : ∀ x ≥ x₀, g x = 0) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..x₀, g x := by
  have e : ∀ x ∈ uIcc x₀ 1, g x = (fun _ => (0 : ℝ)) x := fun x hx' => by
    rw [uIcc_of_le hx1] at hx'; exact h x hx'.1
  have i1 : IntervalIntegrable g volume 0 x₀ :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hx])
  have i2 : IntervalIntegrable g volume x₀ 1 :=
    (continuousOn_const.congr e).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr e]
  simp

/-! ### The shift `δ = s^{-8/5}` -/

theorem del_pos {s : ℝ} (hs : 3 ≤ s) : 0 < del s := Real.rpow_pos_of_pos (by linarith) _

theorem del_le_inv {s : ℝ} (hs : 3 ≤ s) : del s ≤ s⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

theorem del_mem {s : ℝ} (hs : 3 ≤ s) : del s ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨del_pos hs, (del_le_inv hs).trans_lt ?_⟩
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]
  linarith

theorem one_le_log {s : ℝ} (hs : 3 ≤ s) : 1 ≤ Real.log s := by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]

theorem log_del {s : ℝ} (hs : 3 ≤ s) : Real.log (1 / del s) = 8 / 5 * Real.log s := by
  rw [one_div, Real.log_inv, del, Real.log_rpow (by linarith)]; ring

theorem del_rpow {s : ℝ} (hs : 3 ≤ s) (a : ℝ) : del s ^ a = s ^ (-(8 / 5) * a) := by
  rw [del, ← Real.rpow_mul (by linarith)]

theorem inv_sq_le_del {s : ℝ} (hs : 3 ≤ s) : 1 / (4 * s ^ 2) ≤ del s := by
  have hs0 : 0 < s := by linarith
  calc _ ≤ (s ^ 2)⁻¹ := by
        rw [one_div]; gcongr; nlinarith [sq_nonneg s]
    _ = s ^ (-2 : ℝ) := by rw [Real.rpow_neg hs0.le]; norm_cast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end NextOrder.Fourth.G8

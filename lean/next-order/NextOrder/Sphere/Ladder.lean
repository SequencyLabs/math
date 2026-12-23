module

public import NextOrder.Sphere.Basis

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! orthogonality, parity, expansion -/

theorem mom_lap_mul {k : ℕ} {p : Poly d} (h : Harm k p) (q : Poly d) : mom (lap p * q) = 0 := by
  simp [mom, ev_mul, h.2]

theorem mom_T {k : ℕ} (hd : 1 ≤ d) {p : Poly d} (h : Harm k p) (a : ℝ) (q : Poly d) : mom ((C a * p - lap p) * q) = a * mom (p * q) := by
  rw [sub_mul, mom_sub hd, mom_lap_mul h, mul_assoc, mom_C_mul, sub_zero]

theorem harm_orth (hd : 2 ≤ d) {k j : ℕ} {p q : Poly d} (hp : Harm k p) (hq : Harm j q) (hkj : k ≠ j) : mom (p * q) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have h := mom_symm hd (euler_of_homogeneous hp.1) (euler_of_homogeneous hq.1)
  rw [mom_T hd1 hp, mul_comm p (_ - _), mom_T hd1 hq, mul_comm q] at h
  have h1 : (lam d k - lam d j) * mom (p * q) = 0 := by linarith
  rw [lam_sub] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hkj (by exact_mod_cast sub_eq_zero.1 h3)
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
  · exact h2

namespace HBasis

variable (B : HBasis d)

include B in
/-- a homogeneous polynomial of degree `n` only sees harmonics of degree `n, n-2, …` -/
theorem offd (hd : 2 ≤ d) {j : ℕ} {h : Poly d} (hh : Harm j h) : ∀ (n : ℕ) (q : Poly d), q.IsHomogeneous n →
    ¬ (j ≤ n ∧ j % 2 = n % 2) → mom (q * h) = 0 := by
  have hd1 : 1 ≤ d := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hj
    obtain ⟨q', h1, h2, h3⟩ := B.split n q hq
    have e : mom (q * h) = mom ((∑ b, mom (q * B.P n b) • B.P n b + q') * h) :=
      mom_congr fun x => by rw [ev_mul, ev_mul, h1 x, ev_add, ev_sum]; simp only [ev_smul]
    rw [e, add_mul, mom_add hd1, Finset.sum_mul, mom_sum hd1]
    have h4 : mom (q' * h) = 0 := by
      by_cases hn : n < 2
      · rw [h2 hn]; simp [mom, ev]
      · exact ih (n - 2) (by omega) q' (h3 _ (by omega)) (by omega)
    rw [h4, add_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [smul_mul_assoc, mom_smul, harm_orth hd (B.harm n b) hh (by rintro rfl; exact hj ⟨le_rfl, rfl⟩), mul_zero]

theorem expand (hd : 2 ≤ d) : ∀ (n : ℕ) (q : Poly d), q.IsHomogeneous n → ∀ x : Pos d,
    ev q x = ∑ j ∈ Finset.range (n + 1), ∑ b, mom (q * B.P j b) * ev (B.P j b) x := by
  have hd1 : 1 ≤ d := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq x
    obtain ⟨q', h1, h2, h3⟩ := B.split n q hq
    rw [h1 x, Finset.sum_range_succ, add_comm]
    congr 1
    by_cases hn : n < 2
    · rw [h2 hn]
      have : ∀ j ∈ Finset.range n, ∑ b, mom (q * B.P j b) * ev (B.P j b) x = 0 := fun j hj => by
        refine Finset.sum_eq_zero fun b _ => ?_
        have := Finset.mem_range.1 hj
        rw [B.offd hd (B.harm j b) n q hq (by omega), zero_mul]
      rw [Finset.sum_eq_zero this]; simp [ev]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [ih m (by omega) q' (h3 m rfl) x, Finset.sum_range_succ _ (m + 1)]
      have h4 : ∑ b, mom (q * B.P (m + 1) b) * ev (B.P (m + 1) b) x = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [B.offd hd (B.harm _ b) _ q hq (by omega), zero_mul]
      rw [h4, add_zero]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hj' := Finset.mem_range.1 hj
      have e : mom (q * B.P j b) = mom ((∑ c, mom (q * B.P (m + 2) c) • B.P (m + 2) c + q') * B.P j b) :=
        mom_congr fun x => by rw [ev_mul, ev_mul, h1 x, ev_add, ev_sum]; simp only [ev_smul]
      rw [e, add_mul, mom_add hd1, Finset.sum_mul, mom_sum hd1, Finset.sum_eq_zero, zero_add]
      intro c _
      rw [smul_mul_assoc, mom_smul, harm_orth hd (B.harm _ c) (B.harm j b) (by omega), mul_zero]

theorem parseval (hd : 2 ≤ d) {n : ℕ} {q : Poly d} (hq : q.IsHomogeneous n) (f : Poly d) :
    mom (q * f) = ∑ j ∈ Finset.range (n + 1), ∑ b, mom (q * B.P j b) * mom (B.P j b * f) := by
  have hd1 : 1 ≤ d := by omega
  have e : mom (q * f) = mom ((∑ j ∈ Finset.range (n + 1), ∑ b, mom (q * B.P j b) • B.P j b) * f) :=
    mom_congr fun x => by rw [ev_mul, ev_mul, B.expand hd n q hq x, ev_sum]; simp only [ev_sum, ev_smul]
  rw [e, Finset.sum_mul, mom_sum hd1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, mom_sum hd1]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc, mom_smul]

/-- coefficient of `X_i p` against the basis -/
noncomputable def cf (i : Fin (d + 1)) (p : Poly d) (j : ℕ) (b : Fin (B.D j)) : ℝ := mom (X i * p * B.P j b)

theorem X_mul_homog {k : ℕ} {p : Poly d} (hp : p.IsHomogeneous k) (i : Fin (d + 1)) : (X i * p).IsHomogeneous (k + 1) := by
  have := hp.mul (isHomogeneous_X ℝ i)
  rwa [mul_comm] at this

theorem cf_eq_zero (hd : 2 ≤ d) {k : ℕ} {p : Poly d} (hp : Harm k p) (i : Fin (d + 1)) {j : ℕ} (h1 : j ≠ k + 1) (h2 : j + 1 ≠ k)
    (b : Fin (B.D j)) : B.cf i p j b = 0 := by
  by_cases h : j ≤ k + 1 ∧ j % 2 = (k + 1) % 2
  · have e : B.cf i p j b = mom (X i * B.P j b * p) := by unfold cf; congr 1; ring
    rw [e]
    exact B.offd hd hp _ _ (X_mul_homog (B.harm j b).1 i) (by omega)
  · exact B.offd hd (B.harm j b) _ _ (X_mul_homog hp.1 i) h

/-- squares of the coefficients of degree `j` -/
noncomputable def lev (i : Fin (d + 1)) (p : Poly d) (j : ℕ) : ℝ := ∑ b, B.cf i p j b ^ 2

/-- the level below, `0` for `k = 0` -/
noncomputable def dn (i : Fin (d + 1)) (p : Poly d) : ℕ → ℝ
  | 0 => 0
  | k + 1 => B.lev i p k

theorem sum_two (hd : 2 ≤ d) {k : ℕ} {p : Poly d} (hp : Harm k p) (i : Fin (d + 1)) (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1 + 1), ∑ b, w j * B.cf i p j b ^ 2 = w (k + 1) * B.lev i p (k + 1) + w (k - 1) * B.dn i p k := by
  have hz (j : ℕ) (h1 : j ≠ k + 1) (h2 : j + 1 ≠ k) : ∑ b, w j * B.cf i p j b ^ 2 = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [B.cf_eq_zero hd hp i h1 h2]; ring
  rw [Finset.sum_range_succ, lev, Finset.mul_sum, add_comm]
  congr 1
  cases k with
  | zero => simp [dn, hz 0 (by norm_num) (by norm_num)]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz (m + 1) (by omega) (by omega), Finset.sum_eq_zero, dn, lev, Finset.mul_sum]
    · simp
    · intro j hj; have := Finset.mem_range.1 hj; exact hz j (by omega) (by omega)

theorem lap_X_mul (i : Fin (d + 1)) (p : Poly d) : lap (X i * p) = X i * lap p + 2 * pderiv i p := by
  have h (j : Fin (d + 1)) : pderiv j (pderiv j (X i * p)) = X i * pderiv j (pderiv j p) + 2 * (if j = i then pderiv i p else 0) := by
    by_cases hj : j = i
    · subst hj; simp only [pderiv_mul, pderiv_X_self, map_add, ite_true, pderiv_one]; ring
    · simp only [pderiv_mul, pderiv_X_of_ne (Ne.symm hj), map_add, map_zero, ite_eq_right hj]; ring
  simp only [lap, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- **Ladder identity.** -/
theorem ladder (hd : 2 ≤ d) {k : ℕ} {p : Poly d} (hp : Harm k p) (i : Fin (d + 1)) :
    (2 * k + d + 1) * B.lev i p (k + 1) - (2 * k + d - 3) * B.dn i p k = mom (p * p) ∧
      B.lev i p (k + 1) + B.dn i p k = mom (X i ^ 2 * (p * p)) := by
  have hd1 : 1 ≤ d := by omega
  have hs := X_mul_homog hp.1 i
  have hs2 := X_mul_homog hs i
  set s := X i * p with hsdef
  have hA : B.lev i p (k + 1) + B.dn i p k = mom (s * s) := by
    rw [B.parseval hd hs s]
    have := B.sum_two hd hp i fun _ => 1
    simp only [one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (B.P j b) s]; simp only [cf, ← hsdef]; ring
  have hE : lam d ((k + 1 : ℕ) : ℝ) * B.lev i p (k + 1) + lam d ((k - 1 : ℕ) : ℝ) * B.dn i p k =
      mom (s * (C (lam d ((k + 1 : ℕ) : ℝ)) * s - lap s)) := by
    rw [B.parseval hd hs, ← B.sum_two hd hp i fun j => lam d (j : ℝ)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← mom_symm hd (euler_of_homogeneous (B.harm j b).1) (euler_of_homogeneous hs), mom_T hd1 (B.harm j b), mul_comm (B.P j b) s]
    simp only [cf, ← hsdef]; ring
  have hB : mom (s * lap s) = 2 * mom (s * pderiv i p) := by
    have : s * lap s = lap p * (X i * s) + C 2 * (s * pderiv i p) := by
      rw [hsdef, lap_X_mul]; simp only [map_ofNat]; ring
    rw [this, mom_add hd1, mom_lap_mul hp, mom_C_mul, zero_add]
  have hS := mom_symm hd (euler_of_homogeneous hs2) (euler_of_homogeneous hp.1)
  have h1 : mom ((C (lam d ((k + 1 + 1 : ℕ) : ℝ)) * (X i * s) - lap (X i * s)) * p) =
      lam d ((k + 1 + 1 : ℕ) : ℝ) * mom (s * s) - 4 * mom (s * pderiv i p) - 2 * mom (p * p) := by
    have : (C (lam d ((k + 1 + 1 : ℕ) : ℝ)) * (X i * s) - lap (X i * s)) * p =
        C (lam d ((k + 1 + 1 : ℕ) : ℝ)) * (s * s) - lap p * (X i * s) - C 4 * (s * pderiv i p) - C 2 * (p * p) := by
      rw [hsdef, lap_X_mul, lap_X_mul, pderiv_mul, pderiv_X_self]; simp only [map_ofNat]; ring
    rw [this, mom_sub hd1, mom_sub hd1, mom_sub hd1, mom_lap_mul hp, mom_C_mul, mom_C_mul, mom_C_mul, sub_zero]
  have h2 : mom (X i * s * (C (lam d (k : ℝ)) * p - lap p)) = lam d (k : ℝ) * mom (s * s) := by
    rw [mul_comm, mom_T hd1 hp]; congr 2; rw [hsdef]; ring
  rw [h1, h2] at hS
  have h3 : mom (s * (C (lam d ((k + 1 : ℕ) : ℝ)) * s - lap s)) = lam d ((k + 1 : ℕ) : ℝ) * mom (s * s) - 2 * mom (s * pderiv i p) := by
    have : s * (C (lam d ((k + 1 : ℕ) : ℝ)) * s - lap s) = C (lam d ((k + 1 : ℕ) : ℝ)) * (s * s) - s * lap s := by ring
    rw [this, mom_sub hd1, mom_C_mul, hB]
  rw [h3, ← hA] at hE
  rw [← hA] at hS
  refine ⟨?_, ?_⟩
  · cases k with
    | zero =>
      have hz : B.dn i p 0 = 0 := rfl
      rw [hz] at hE hS ⊢
      unfold lam at hE hS
      have hn : (d : ℝ) = 2 * nu d + 2 := by unfold nu; ring
      rw [hn]
      push_cast at hE hS ⊢
      linear_combination hE + (1 / 2) * hS
    | succ m =>
      unfold lam at hE hS
      have hn : (d : ℝ) = 2 * nu d + 2 := by unfold nu; ring
      rw [hn]
      simp only [Nat.add_sub_cancel] at hE
      push_cast at hE hS ⊢
      linear_combination hE + (1 / 2) * hS
  · rw [hA, hsdef]; congr 1; ring

end HBasis

end NextOrder.Sphere

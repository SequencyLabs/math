module

public import NextOrder.Sphere.Ladder

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! dimensions and traces -/

/-- `u_k = binom(k+d-1, d-1)` -/
noncomputable def uu (d k : ℕ) : ℝ := ((k + d - 1).choose (d - 1) : ℝ)

theorem uu_zero (d : ℕ) : uu d 0 = 1 := by simp [uu]
theorem uu_succ (hd : 1 ≤ d) (k : ℕ) : ((k : ℝ) + 1) * uu d (k + 1) = (k + d) * uu d k := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h := Nat.choose_mul_succ_eq (k + n) n
  simp only [uu, show k + 1 + (n + 1) - 1 = k + n + 1 by omega, show k + (n + 1) - 1 = k + n by omega, Nat.add_sub_cancel]
  rw [show k + n + 1 - n = k + 1 by omega] at h
  have h' : (((k + n).choose n : ℕ) : ℝ) * (k + n + 1) = ((k + n + 1).choose n : ℕ) * (k + 1) := by exact_mod_cast h
  push_cast; linarith

/-- the expected dimension -/
noncomputable def dm (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => uu d (k + 1) + uu d k

namespace HBasis
variable (B : HBasis d)

theorem D_zero (hd : 2 ≤ d) : B.D 0 = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hc (a : Fin (B.D 0)) : ∃ c : ℝ, B.P 0 a = C c := by
    have := (B.harm 0 a).1
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at this
    exact ⟨_, this⟩
  have h0 : B.D 0 ≠ 0 := by
    intro h
    have : IsEmpty (Fin (B.D 0)) := by rw [h]; infer_instance
    have h1 := B.expand hd 0 1 (isHomogeneous_one _ _) 0
    simp [ev] at h1
  have h1 : B.D 0 ≤ 1 := by
    by_contra h
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin (B.D 0), a ≠ b := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    obtain ⟨s, hs⟩ := hc a
    obtain ⟨t, ht⟩ := hc b
    have e1 := B.orth 0 a b
    have e2 := B.orth 0 a a
    have e3 := B.orth 0 b b
    rw [ite_eq_right hab, hs, ht, mom_C_mul] at e1
    rw [ite_eq_left rfl, hs, mom_C_mul] at e2
    rw [ite_eq_left rfl, ht, mom_C_mul] at e3
    have e4 : mom (C s : Poly d) = s * mom (1 : Poly d) := by rw [← mom_C_mul, mul_one]
    have e5 : mom (C t : Poly d) = t * mom (1 : Poly d) := by rw [← mom_C_mul, mul_one]
    rw [e5] at e1 e3; rw [e4] at e2
    have : (s * (s * mom (1 : Poly d))) * (t * (t * mom (1 : Poly d))) = (s * (t * mom (1 : Poly d))) ^ 2 := by ring
    rw [e1, e2, e3] at this; norm_num at this
  omega

/-- `U_k`: sum of the squares of the matrix elements of `X_i` between degrees `k` and `k+1` -/
noncomputable def UU (i : Fin (d + 1)) (k : ℕ) : ℝ := ∑ a, B.lev i (B.P k a) (k + 1)

theorem sum_dn (i : Fin (d + 1)) (k : ℕ) : ∑ a, B.dn i (B.P (k + 1) a) (k + 1) = B.UU i k := by
  simp only [dn, lev, UU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold cf; congr 2; ring

theorem sum_norm (k : ℕ) : ∑ a, mom (B.P k a * B.P k a) = B.D k := by simp [B.orth]

theorem ladder_zero (hd : 2 ≤ d) (i : Fin (d + 1)) : ((d : ℝ) + 1) * B.UU i 0 = 1 := by
  have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => (B.ladder hd (B.harm 0 a) i).1
  have h1 : (B.D 0 : ℝ) = 1 := by rw [D_zero B hd]; simp
  rw [B.sum_norm, h1] at h
  simp only [dn, CharP.cast_eq_zero, mul_zero, zero_add, sub_zero] at h
  rw [UU, Finset.mul_sum]; simpa using h

theorem ladder_succ (hd : 2 ≤ d) (i : Fin (d + 1)) (k : ℕ) :
    (2 * k + d + 3) * B.UU i (k + 1) - (2 * k + d - 1) * B.UU i k = B.D (k + 1) := by
  have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => (B.ladder hd (B.harm (k + 1) a) i).1
  rw [B.sum_norm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, B.sum_dn] at h
  push_cast at h; rw [← h, UU]; ring

theorem UU_indep (hd : 2 ≤ d) (i : Fin (d + 1)) (k : ℕ) : B.UU i k = B.UU 0 k := by
  induction k with
  | zero =>
    have h1 := B.ladder_zero hd i
    have h2 := B.ladder_zero hd 0
    exact mul_left_cancel₀ (by positivity : ((d : ℝ) + 1) ≠ 0) (h1.trans h2.symm)
  | succ k ih =>
    have h1 := B.ladder_succ hd i k
    have h2 := B.ladder_succ hd 0 k
    rw [ih] at h1
    exact mul_left_cancel₀ (by positivity : (2 * (k : ℝ) + d + 3) ≠ 0) (by linarith)

theorem sum_X_sq_mom (hd : 1 ≤ d) (p : Poly d) : ∑ i, mom (X i ^ 2 * p) = mom p := by
  rw [← mom_sum hd, ← Finset.sum_mul]
  exact mom_congr fun x => by rw [ev_mul, sum_X_sq, one_mul]

theorem D_succ (hd : 2 ≤ d) (k : ℕ) : (d + 1) * (B.UU 0 (k + 1) + B.UU 0 k) = B.D (k + 1) := by
  have h : ∑ i, ∑ a, (B.lev i (B.P (k + 1) a) (k + 1 + 1) + B.dn i (B.P (k + 1) a) (k + 1)) = B.D (k + 1) := by
    rw [Finset.sum_comm, ← B.sum_norm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [(B.ladder hd (B.harm (k + 1) a) _).2]
    exact sum_X_sq_mom (by omega) _
  rw [← h]
  have h2 (i : Fin (d + 1)) : ∑ a, (B.lev i (B.P (k + 1) a) (k + 1 + 1) + B.dn i (B.P (k + 1) a) (k + 1)) = B.UU 0 (k + 1) + B.UU 0 k := by
    rw [Finset.sum_add_distrib, B.sum_dn, ← B.UU_indep hd i, ← B.UU_indep hd i]; rfl
  simp [h2]; ring

theorem UU_eq (hd : 2 ≤ d) (k : ℕ) : (d + 1) * B.UU 0 k = uu d k := by
  induction k with
  | zero => rw [uu_zero]; exact B.ladder_zero hd 0
  | succ k ih =>
    have h1 := B.ladder_succ hd 0 k
    have h2 := B.D_succ hd k
    have h3 := uu_succ (by omega : 1 ≤ d) k
    have h4 : ((k : ℝ) + 1) * ((d + 1) * B.UU 0 (k + 1)) = (k + 1) * uu d (k + 1) := by
      rw [h3, ← ih]; linear_combination ((d : ℝ) + 1) / 2 * (h1 - h2)
    exact mul_left_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0) h4

theorem D_eq (hd : 2 ≤ d) (k : ℕ) : (B.D k : ℝ) = dm d k := by
  cases k with
  | zero => rw [B.D_zero hd]; simp [dm]
  | succ k => rw [← B.D_succ hd, mul_add, B.UU_eq hd, B.UU_eq hd]; rfl

include B in
theorem mom_X_mul_self (hd : 2 ≤ d) {k : ℕ} {p : Poly d} (hp : Harm k p) (i : Fin (d + 1)) : mom (X i * (p * p)) = 0 := by
  rw [← mul_assoc]
  exact B.offd hd hp _ _ (X_mul_homog hp.1 i) (by omega)

include B in
theorem mom_ww (hd : 2 ≤ d) {k : ℕ} {p : Poly d} (hp : Harm k p) : mom (ww d * (p * p)) = mom (p * p) + mom (X 0 ^ 2 * (p * p)) := by
  have hd1 : 1 ≤ d := by omega
  have : ww d * (p * p) = p * p + C 2 * (X 0 * (p * p)) + X 0 ^ 2 * (p * p) := by unfold ww; simp only [map_ofNat]; ring
  rw [this, mom_add hd1, mom_add hd1, mom_C_mul, B.mom_X_mul_self hd hp]; ring

/-- **Trace** `Tr(Π_k W) = (d+2)/(d+1) D_k`. -/
theorem trace_ww (hd : 2 ≤ d) (k : ℕ) : ∑ a, mom (ww d * (B.P k a * B.P k a)) = (d + 2) / (d + 1) * dm d k := by
  simp_rw [B.mom_ww hd (B.harm k _), ← (B.ladder hd (B.harm k _) 0).2]
  rw [Finset.sum_add_distrib, B.sum_norm, Finset.sum_add_distrib, B.D_eq hd]
  have h0 : ((d : ℝ) + 1) ≠ 0 := by positivity
  cases k with
  | zero =>
    have h := B.ladder_zero hd 0
    have : ∑ a, B.dn 0 (B.P 0 a) 0 = 0 := by simp [dn]
    rw [this, dm]; change _ + (B.UU 0 0 + 0) = _
    field_simp; linarith
  | succ k =>
    rw [B.sum_dn]; change _ + (B.UU 0 (k + 1) + _) = _
    have h := B.D_succ hd k
    rw [B.D_eq hd] at h
    field_simp; linarith

end HBasis

end NextOrder.Sphere

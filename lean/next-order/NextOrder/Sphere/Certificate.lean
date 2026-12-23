module

public import NextOrder.Sphere.Trace
public import NextOrder.Sphere.Gap
public import NextOrder.Sphere.Constants

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! the simple certificate `X = A₋` -/

/-- `S = ∑_{k≤m} (Λ-λ_k) D_k` -/
noncomputable def SS (d m : ℕ) (L : ℝ) : ℝ := ∑ k ∈ Finset.range (m + 1), (L - lam d k) * dm d k

theorem lam_mono (hd : 2 ≤ d) {j k : ℕ} (h : j ≤ k) : lam d j ≤ lam d k := by
  have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (j : ℝ) ≤ k := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have := lam_sub d k j
  have h4 : 0 ≤ ((k : ℝ) - j) * (k + j + d - 1) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem integral_phi_sq (p : Poly d) (a : ℝ) : ∫ x : Pos d, (a * (om x ^ 2 * br p x)) ^ 2 = a ^ 2 * mom (ww d * (p * p)) := by
  rw [mom, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [ev_mul, ← om_sq_eq]
  have := br_mul_br p p x
  linear_combination (a ^ 2 * om x ^ 2) * this

theorem lower_basic (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) {γ : OneBody d 1 →L[ℂ] OneBody d 1} (hγ : Admissible γ ρ)
    {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (h1 : lam d m ≤ L) (h2 : L ≤ lam d (m + 1 : ℕ)) :
    ∫⁻ x, ENNReal.ofReal (L * om x ^ 2) * ENNReal.ofReal (ρ x) ≤ kinetic γ + ENNReal.ofReal ((d + 2) / (d + 1) * SS d m L) := by
  obtain ⟨B⟩ := exists_hbasis hd
  have hd1 : 1 ≤ d := by omega
  have hw (k : ℕ) (hk : k < m + 1) : 0 ≤ L - lam d k := sub_nonneg.2 ((lam_mono hd (by omega)).trans h1)
  let φ (s : Σ k : Fin (m + 1), Fin (B.D k)) (x : Pos d) : ℝ := √(L - lam d (s.1 : ℕ)) * (om x ^ 2 * br (B.P s.1 s.2) x)
  have H := weak_duality hρ hγ (V := fun x => L * om x ^ 2) (by have := (continuous_om (d := d)).measurable; fun_prop)
    (fun x => by have := om_pos x; positivity) (C := L * 4)
    (fun x => by have := om_pos x; have := om_le_two x; gcongr; nlinarith) φ
    (fun s => (memLp_om2_br hd1 _).const_mul _) ?_
  · refine H.trans (le_of_eq ?_)
    congr 2
    simp only [φ, integral_phi_sq]
    rw [Fintype.sum_sigma, SS, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (d + 2 : ℝ) / (d + 1) * ((L - lam d k) * dm d k)) (m + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only
    rw [← Finset.mul_sum, B.trace_ww hd, Real.sq_sqrt (hw k k.2)]; ring
  · intro f g hf
    have h := B.gap hd hf (Finset.range (m + 1)) (L := L) fun k hk => h2.trans (lam_mono hd (by have := Finset.mem_range.not.1 hk; omega))
    have e1 : ∫ x, L * om x ^ 2 * f x ^ 2 = L * ∫ x, om x ^ 2 * f x ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    have e2 : ∑ s, (∫ x, φ s x * f x) ^ 2 = -∑ k ∈ Finset.range (m + 1), (lam d k - L) * ∑ a, B.cc f k a ^ 2 := by
      rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun k => -((lam d k - L) * ∑ a, B.cc f k a ^ 2)) (m + 1)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∫ x, φ ⟨k, a⟩ x * f x = √(L - lam d (k : ℕ)) * B.cc f k a := by
        rw [HBasis.cc, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by simp only [φ]; ring)
      rw [this, mul_pow, Real.sq_sqrt (hw k k.2)]; ring
    rw [e1, e2]; linarith

/-! sums -/

theorem sum_dm (hd : 1 ≤ d) (m : ℕ) : (d : ℝ) * ∑ k ∈ Finset.range (m + 1), dm d k = (2 * m + d) * uu d m := by
  induction m with
  | zero => simp [dm, uu_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, dm]
    have := uu_succ hd m
    push_cast; linear_combination (-2) * this

theorem sum_dm_lap (hd : 1 ≤ d) (m : ℕ) :
    ((d : ℝ) + 2) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (k + d - 1) * dm d k = m * (m + d) * (2 * m + d) * uu d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, dm]
    have := uu_succ hd m
    push_cast
    linear_combination (-(2 * (m : ℝ) ^ 2 + 2 * d * m + 2 * m + d + 2)) * this

theorem SS_eq (hd : 1 ≤ d) (m : ℕ) (L : ℝ) :
    SS d m L = (2 * m + d) / d * uu d m * (L - d * (d - 2) / 4 - d / (d + 2) * (m * (m + d))) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have h1 := sum_dm hd m
  have h2 := sum_dm_lap hd m
  have h3 : SS d m L = (L - d * (d - 2) / 4) * ∑ k ∈ Finset.range (m + 1), dm d k - ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (k + d - 1) * dm d k := by
    rw [SS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold lam nu; ring
  have h1' : ∑ k ∈ Finset.range (m + 1), dm d k = (2 * m + d) * uu d m / d := by rw [← h1]; field_simp
  have h2' : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (k + d - 1) * dm d k = m * (m + d) * (2 * m + d) * uu d m / (d + 2) := by rw [← h2]; field_simp
  rw [h3, h1', h2']; field_simp

end NextOrder.Sphere

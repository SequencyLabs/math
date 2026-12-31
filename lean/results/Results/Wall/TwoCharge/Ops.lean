import Results.Wall.Defs

/-! Bounds for `e^{-tM} F e^{tM} - F` when `‖M‖ ≤ 1` and `F` is dominated by an operator that
commutes with `M`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

/-- `‖e^a - 1 - a‖ ≤ e^{‖a‖} - 1 - ‖a‖` in a Banach algebra. -/
theorem norm_exp_sub_two_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) : ‖NormedSpace.exp a - 1 - a‖ ≤ Real.exp ‖a‖ - 1 - ‖a‖ := by
  have hs : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) • a ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) a
  have hr : Summable fun k : ℕ => ‖a‖ ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  have e1 : NormedSpace.exp a - 1 - a = ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • a ^ (k + 2) := by
    have h := hs.sum_add_tsum_nat_add 2
    have h2 := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := A)) a
    rw [h2, ← h]
    simp [Finset.sum_range_succ]
    abel
  have e2 : Real.exp ‖a‖ - 1 - ‖a‖ = ∑' k : ℕ, ‖a‖ ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    have h := hr.sum_add_tsum_nat_add 2
    have h2 : Real.exp ‖a‖ = ∑' k : ℕ, ‖a‖ ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact congrFun NormedSpace.exp_eq_tsum_div ‖a‖
    rw [h2, ← h]
    simp [Finset.sum_range_succ]
    ring
  rw [e1, e2]
  refine tsum_of_norm_bounded ((summable_nat_add_iff 2).2 hr).hasSum fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' a (by omega)) (by positivity)

variable {n : ℕ}

/-- The bounds for the exponential of a contraction at small times. -/
theorem exp_bounds (M : Sec n →L[ℂ] Sec n) (hM : ‖M‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(t : ℂ) • M‖ ≤ |t| ∧ ‖NormedSpace.exp ((t : ℂ) • M) - 1‖ ≤ 2 * |t| ∧
      ‖NormedSpace.exp ((t : ℂ) • M) - 1 - (t : ℂ) • M‖ ≤ t ^ 2 := by
  have h1 : ‖(t : ℂ) • M‖ ≤ |t| := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hM
  have h2 : ‖NormedSpace.exp ((t : ℂ) • M) - 1 - (t : ℂ) • M‖ ≤ t ^ 2 := by
    refine (norm_exp_sub_two_le _).trans ?_
    set u := ‖(t : ℂ) • M‖ with hu
    have hu0 : 0 ≤ u := norm_nonneg _
    have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; exact h1.trans ht
    refine (le_abs_self _).trans ((Real.abs_exp_sub_one_sub_id_le hu1).trans ?_)
    calc u ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hu0 h1 2
      _ = t ^ 2 := sq_abs t
  refine ⟨h1, ?_, h2⟩
  have e : NormedSpace.exp ((t : ℂ) • M) - 1
      = (NormedSpace.exp ((t : ℂ) • M) - 1 - (t : ℂ) • M) + (t : ℂ) • M := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : t ^ 2 ≤ |t| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  linarith

/-- One term: `‖X F Y ψ‖ ≤ x S y ‖N ψ‖` if `Y` commutes with `N`. -/
theorem term_le {X F Y N : Sec n →L[ℂ] Sec n} {S x y : ℝ} (hS : 0 ≤ S)
    (hF : ∀ v, ‖F v‖ ≤ S * ‖N v‖) (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) (hc : Commute Y N)
    (ψ : Sec n) : ‖X (F (Y ψ))‖ ≤ x * S * y * ‖N ψ‖ := by
  have hx : 0 ≤ x := (norm_nonneg _).trans hX
  have h1 : N (Y ψ) = Y (N ψ) := by
    have := congrArg (fun L : Sec n →L[ℂ] Sec n => L ψ) hc.eq
    simpa using this.symm
  calc ‖X (F (Y ψ))‖ ≤ x * ‖F (Y ψ)‖ := X.le_of_opNorm_le hX _
    _ ≤ x * (S * ‖Y (N ψ)‖) := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left (hF _) hx
    _ ≤ x * (S * (y * ‖N ψ‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hS) hx
        exact Y.le_of_opNorm_le hY _
    _ = x * S * y * ‖N ψ‖ := by ring

/-- The first and second order bounds. -/
theorem conj_bounds {M F N : Sec n →L[ℂ] Sec n} (hM : ‖M‖ ≤ 1) (hMN : Commute M N) {S : ℝ}
    (hS : 0 ≤ S) (hF : ∀ v, ‖F v‖ ≤ S * ‖N v‖) {t : ℝ} (ht : |t| ≤ 1) (ψ : Sec n) :
    ‖NormedSpace.exp (((-t : ℝ) : ℂ) • M) (F (NormedSpace.exp ((t : ℂ) • M) ψ)) - F ψ‖
        ≤ 8 * |t| * S * ‖N ψ‖ ∧
      ‖(NormedSpace.exp (((-t : ℝ) : ℂ) • M) (F (NormedSpace.exp ((t : ℂ) • M) ψ)) - F ψ)
          + (NormedSpace.exp ((t : ℂ) • M) (F (NormedSpace.exp (((-t : ℝ) : ℂ) • M) ψ)) - F ψ)‖
        ≤ 12 * t ^ 2 * S * ‖N ψ‖ := by
  obtain ⟨hap, h1p, h2p⟩ := exp_bounds M hM ht
  obtain ⟨-, h1m, h2m⟩ := exp_bounds M hM (t := -t) (by rwa [abs_neg])
  rw [abs_neg] at h1m
  rw [neg_sq] at h2m
  have ha : (((-t : ℝ) : ℂ) • M) = -((t : ℂ) • M) := by push_cast; rw [neg_smul]
  set a : Sec n →L[ℂ] Sec n := (t : ℂ) • M with hadef
  rw [ha] at h1m h2m ⊢
  have haN : Commute a N := hMN.smul_left _
  set P : Sec n →L[ℂ] Sec n := NormedSpace.exp a with hP
  set Q : Sec n →L[ℂ] Sec n := NormedSpace.exp (-a) with hQ
  have hPN : Commute P N := haN.exp_left
  have hQN : Commute Q N := haN.neg_left.exp_left
  set Rp : Sec n →L[ℂ] Sec n := P - 1 - a with hRp
  set Rm : Sec n →L[ℂ] Sec n := Q - 1 - (-a) with hRm
  have hRpN : Commute Rp N := (hPN.sub_left (Commute.one_left N)).sub_left haN
  have hRmN : Commute Rm N := (hQN.sub_left (Commute.one_left N)).sub_left haN.neg_left
  have h1 : ‖(1 : Sec n →L[ℂ] Sec n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hNψ : 0 ≤ ‖N ψ‖ := norm_nonneg _
  have hSN : 0 ≤ S * ‖N ψ‖ := mul_nonneg hS hNψ
  constructor
  · have e : Q (F (P ψ)) - F ψ = Q (F ((P - 1) ψ)) + (Q - 1) (F ((1 : Sec n →L[ℂ] Sec n) ψ)) := by
      simp only [sub_apply, one_apply_eq_self, map_sub]
      abel
    have hQ3 : ‖Q‖ ≤ 3 := by
      have : Q = (Q - 1) + 1 := by abel
      rw [this]
      exact (norm_add_le _ _).trans (by linarith [h1m, h1])
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b1 := term_le (X := Q) (Y := P - 1) hS hF hQ3 h1p (hPN.sub_left (Commute.one_left N)) ψ
    have b2 := term_le (X := Q - 1) (Y := 1) hS hF h1m h1 (Commute.one_left N) ψ
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    ring
  · have hPe : P = 1 + a + Rp := by rw [hRp]; abel
    have hQe : Q = 1 + -a + Rm := by rw [hRm]; abel
    have alg : Q * F * P + P * F * Q - F - F
        = 1 * F * Rp + 1 * F * Rm + Rm * F * 1 + Rp * F * 1 - (a * F * a + a * F * a)
          - a * F * Rp + a * F * Rm + Rm * F * a - Rp * F * a + Rm * F * Rp + Rp * F * Rm := by
      rw [hPe, hQe]
      noncomm_ring
    have e : (Q (F (P ψ)) - F ψ) + (P (F (Q ψ)) - F ψ)
        = (Q * F * P + P * F * Q - F - F) ψ := by
      simp only [sub_apply, add_apply, mul_apply_eq_comp]
      abel
    rw [e, alg]
    simp only [sub_apply, add_apply, mul_apply_eq_comp]
    have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    have ht3 : |t| * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_left ht2 ht
    have ht4 : t ^ 2 * t ^ 2 ≤ t ^ 2 := by
      refine mul_le_of_le_one_left ht2 ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ht
    have htt : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    have le : ∀ {X Y : Sec n →L[ℂ] Sec n} {x y : ℝ}, ‖X‖ ≤ x → ‖Y‖ ≤ y → Commute Y N →
        x * y ≤ t ^ 2 → ‖X (F (Y ψ))‖ ≤ t ^ 2 * (S * ‖N ψ‖) := by
      intro X Y x y hX hY hc hxy
      refine (term_le hS hF hX hY hc ψ).trans ?_
      have : x * S * y * ‖N ψ‖ = (x * y) * (S * ‖N ψ‖) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hxy hSN
    have an : ‖-a‖ ≤ |t| := by rwa [norm_neg]
    have b1 := le h1 h2p hRpN (by rw [one_mul])
    have b2 := le h1 h2m hRmN (by rw [one_mul])
    have b3 := le h2m h1 (Commute.one_left N) (by rw [mul_one])
    have b4 := le h2p h1 (Commute.one_left N) (by rw [mul_one])
    have b5 := le hap hap haN htt.le
    have b6 := le hap h2p hRpN ht3
    have b7 := le hap h2m hRmN ht3
    have b8 := le h2m hap haN (by rwa [mul_comm])
    have b9 := le h2p hap haN (by rwa [mul_comm])
    have b10 := le h2m h2p hRpN ht4
    have b11 := le h2p h2m hRmN ht4
    have tri : ∀ {u v : Sec n} {c d : ℝ}, ‖u‖ ≤ c → ‖v‖ ≤ d → ‖u + v‖ ≤ c + d :=
      fun hu hv => (norm_add_le _ _).trans (add_le_add hu hv)
    have tri' : ∀ {u v : Sec n} {c d : ℝ}, ‖u‖ ≤ c → ‖v‖ ≤ d → ‖u - v‖ ≤ c + d :=
      fun hu hv => (norm_sub_le _ _).trans (add_le_add hu hv)
    refine (tri (tri (tri' (tri (tri (tri' (tri' (tri (tri (tri b1 b2) b3) b4) (tri b5 b5)) b6)
      b7) b8) b9) b10) b11).trans (le_of_eq ?_)
    ring

end Results.Wall.TwoCharge

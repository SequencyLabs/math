/-
D69N formalization, node C9 (`C9_PolarReduction`), part (a): the pieces of a ground state of the
trimer.  Inputs: C1 and C4, as visible hypotheses.
-/
module

public import D69N.Route.PolarReductionAuxLocal

/-!
# C9, part (a): every neutral piece is `κ u₀` plus a small remainder

`C9a_of`: the statement `C9a_PolarPieces` from C1 (used only for `|δ| ≤ γ/16`, `δ = E_P(3) - E_D(2)
+ ½`, for large `b`) and C4.  With `s = R⁻³` the interaction has `‖𝒱 u₀‖ ≤ β₁ s` and the
exponentially small error is `≤ D s²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C9

/-! ## Constants -/

/-- `C e^{-b/C}` is smaller than any power of `1/b`. -/
theorem exp_small {C : ℝ} (hC : 0 < C) (n : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ b : ℝ, 1 ≤ b →
    C * Real.exp (-b / C) ≤ D / b ^ n := by
  refine ⟨C * (C ^ n * n.factorial), by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have h1 := Real.pow_div_factorial_le_exp (b / C) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  have h2 : Real.exp (-b / C) * Real.exp (b / C) = 1 := by
    rw [← Real.exp_add, show -b / C + b / C = 0 by ring, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b / C)).le
  rw [← mul_assoc, h2, one_mul] at h3
  calc C * Real.exp (-b / C) * b ^ n = C * (Real.exp (-b / C) * b ^ n) := by ring
    _ ≤ C * (C ^ n * n.factorial) := by gcongr

theorem exp_mul_mono {C K b : ℝ} (hC : 0 < C) (hCK : C ≤ K) (hb : 0 ≤ b) :
    C * Real.exp (-b / C) ≤ K * Real.exp (-b / K) := by
  refine mul_le_mul hCK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC.le.trans hCK)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hb hC hCK

theorem nSq_le_h1N_sq {N : ℕ} (h : H1Fun N) : h.nSq ≤ h.h1N ^ 2 := by
  rw [← norm_toS, ScalarSpace.norm_toS_sq]
  linarith [ScalarSpace.kin_nonneg h]

theorem h1N_nonneg {N : ℕ} (h : H1Fun N) : 0 ≤ h.h1N := Real.sqrt_nonneg _

/-- The arithmetic of part (a): eight numbers `κ_s ≥ 0`, `n_s = κ_s² + m_s`, with
`3 ∑ n_s = 1 + O(D s²)` and `m_s ≤ (K (β₁ s κ_s + D s²))²`. -/
theorem kappa_sum {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 8) {κ n m : ι → ℝ}
    {K β₁ D s : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β₁) (hD : 0 ≤ D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hDs : D * s ≤ 1) (hκ : ∀ i, 0 ≤ κ i) (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, n i = κ i ^ 2 + m i)
    (h1 : |3 * ∑ i, n i - 1| ≤ D * s ^ 2)
    (h2 : ∀ i, m i ≤ (K * (β₁ * s * κ i + D * s ^ 2)) ^ 2) :
    (∀ i, κ i ≤ 1) ∧ |3 * ∑ i, κ i ^ 2 - 1| ≤ (D + 24 * (K * (β₁ + D)) ^ 2) * s ^ 2 := by
  have hss : s ^ 2 ≤ s := by nlinarith
  have h3 := abs_le.1 h1
  have h4 : D * s ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hss hD).trans hDs
  have h5 : ∀ i, κ i ≤ 1 := fun i => by
    have h6 : n i ≤ ∑ i, n i := Finset.single_le_sum (f := n)
      (fun j _ => by rw [hn]; exact add_nonneg (sq_nonneg _) (hm j)) (Finset.mem_univ i)
    have h7 := hn i
    have h8 := hm i
    refine (sq_le_sq₀ (hκ i) zero_le_one).1 ?_
    linarith [h3.2]
  refine ⟨h5, ?_⟩
  have h6 : ∀ i, m i ≤ (K * (β₁ + D)) ^ 2 * s ^ 2 := fun i => by
    refine (h2 i).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by have := hκ i; positivity) ?_ 2
    have h7 : β₁ * s * κ i ≤ β₁ * s * 1 := mul_le_mul_of_nonneg_left (h5 i) (by positivity)
    have h8 : D * s ^ 2 ≤ D * s := mul_le_mul_of_nonneg_left hss hD
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK
    linarith
  have h7 : ∑ i, m i ≤ 8 * ((K * (β₁ + D)) ^ 2 * s ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => h6 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul]
    norm_num
  have h8 : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
  have h9 : ∑ i, n i = ∑ i, κ i ^ 2 + ∑ i, m i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hn i
  rw [h9] at h3
  rw [abs_le]
  constructor
  · linarith [h3.1]
  · have : 0 ≤ (K * (β₁ + D)) ^ 2 * s ^ 2 := by positivity
    linarith [h3.2]

/-- One of eight numbers with `3 ∑ κ_s² ≥ ½` is at least `1/7`. -/
theorem exists_large {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 8) {κ : ι → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (h : 1 / 2 ≤ 3 * ∑ i, κ i ^ 2) : ∃ i, 1 / 7 ≤ κ i := by
  by_contra hc
  push Not at hc
  have h1 : ∑ i, κ i ^ 2 ≤ ∑ _i : ι, (1 / 49 : ℝ) := Finset.sum_le_sum fun i _ => by
    have := pow_le_pow_left₀ (hκ i) (hc i).le 2
    norm_num at this ⊢
    exact this
  rw [Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h1
  norm_num at h1
  linarith

/-! ## Part (a) -/

/-- **C9, part (a)**, from C1 and C4. -/
theorem C9a_of (h1 : C1_UnionMargins) (h4 : C4_LocalEquation) : C9a_PolarPieces := by
  intro L g c u f A₀ hD hA
  obtain ⟨C₄, hC₄, H4⟩ := local_of h4 hD hA
  obtain ⟨K, hK, HP⟩ := exists_piece hD
  obtain ⟨u', g', c', hU⟩ := exists_hydrogen
  have hγ := gap_pos hD
  set γ : ℝ := min g (3 / 8) with hγdef
  have hγ1 : γ ≤ 3 / 8 := min_le_right _ _
  obtain ⟨_, _, b₁, H1⟩ := h1 (dimer L) {0} 2 1 0 1 u u' g g' c c' _ _ (γ / 16) hD.good hU
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨D, hDpos, HD⟩ := exp_small hC₄ 48
  set β₁ : ℝ := C₄ * Real.sqrt (m4 f) with hβ₁
  have hβ₁0 : 0 ≤ β₁ := by positivity
  set C₅ : ℝ := D + 24 * (K * (β₁ + D)) ^ 2 with hC₅
  set C₆ : ℝ := β₁ + K * β₁ * (β₁ + D) + K * D with hC₆
  have hC₅0 : 0 < C₅ := by positivity
  have hC₆0 : 0 ≤ C₆ := by positivity
  have hx : 0 < 256 * C₄ / γ := by positivity
  have hKb : 0 ≤ K * β₁ := by positivity
  have hKC : 0 ≤ K * C₄ := by positivity
  set C : ℝ := 1 + C₄ + b₁ + D + 2 * C₅ + 7 * C₆ + 256 * C₄ / γ + K * β₁ + K * C₄ with hCdef
  have hb₁ : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
  refine ⟨C, by positivity, fun b hb χ hχ Φ hΦ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨HV, H4⟩ := H4 b (by linarith)
  obtain ⟨-, ψ, e1, e2, e3⟩ := H4 χ hχ Φ hΦ
  obtain ⟨-, H1, -⟩ := H1 b (by exact_mod_cast (by linarith : (b₁ : ℝ) ≤ b))
  rw [pairY_trimer, gsE_one_singleton] at H1
  -- `s = R⁻³`
  set R : ℝ := (b : ℝ) ^ 8 with hR
  have hR0 : 0 < R := by positivity
  set s : ℝ := 1 / R ^ 3 with hs
  have hs0 : 0 < s := by positivity
  have hsb : s ≤ 1 / b := by
    rw [hs, hR, ← pow_mul]
    exact one_div_le_one_div_of_le hb0 (le_self_pow₀ hb1 (by norm_num))
  have hbs : b * s ≤ 1 := by
    rw [le_div_iff₀ hb0] at hsb
    linarith
  have hs1 : s ≤ 1 := hsb.trans ((div_le_one hb0).2 hb1)
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ C → x * s ≤ 1 := fun x _ hxC =>
    (mul_le_mul_of_nonneg_right (hxC.trans hb) hs0.le).trans hbs
  have hs2 : 1 / R ^ 6 = s ^ 2 := by
    rw [hs]
    ring
  set E : ℝ := C₄ * Real.exp (-(b : ℝ) / C₄) with hE
  have hE0 : 0 ≤ E := by positivity
  have hED : E ≤ D * s ^ 2 := by
    refine (HD b hb1).trans (le_of_eq ?_)
    rw [← hs2, hR, ← pow_mul, mul_one_div]
  have hEC : E ≤ C * Real.exp (-(b : ℝ) / C) := exp_mul_mono hC₄ (by linarith) hb0.le
  have hss : s ^ 2 ≤ s := by nlinarith
  set δ : ℝ := gsE 3 (trimer L R) - gsE 2 (dimer L) + 1 / 2 with hδ
  have hδ1 : |δ| ≤ γ / 16 := by
    refine le_of_eq_of_le ?_ H1
    rw [hδ]
    congr 1
    ring
  -- the interaction
  have hVt : ∀ x, |polInt b L R x| ≤ C₄ * s * C10.wt x ^ 2 := fun x => by
    refine (HV x).trans (le_of_eq ?_)
    rw [hs]
    ring
  have hVM := abs_polInt_le hC₄.le hb1 hR0 HV
  have hβ : ‖mulB (measurable_polInt b L R) hVM (scalarIncl 3 (gs f).toS)‖ ≤ β₁ * s := by
    refine (norm_mulB_gs_le hD _ _ (by positivity) hVt).trans (le_of_eq ?_)
    rw [hβ₁]
    ring
  have hMδ : 16 * C₄ * (b : ℝ) ^ 2 / R ^ 3 + |δ| ≤ γ / 8 := by
    have h5 : 16 * C₄ * (b : ℝ) ^ 2 / R ^ 3 ≤ γ / 16 := by
      have h6 : 16 * C₄ * (b : ℝ) ^ 2 / R ^ 3 = 16 * C₄ / (b : ℝ) ^ 22 := by
        rw [hR]
        field_simp
      have h7 : (b : ℝ) ≤ (b : ℝ) ^ 22 := le_self_pow₀ hb1 (by norm_num)
      have h8 : 256 * C₄ / γ ≤ b := by linarith
      rw [h6, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hγ] at h8
      nlinarith
    linarith
  choose κ ξ p1 p2 p3 p4 p5 using fun σ => HP _ (measurable_polInt b L R) _ hVM δ E (β₁ * s) hE0 hβ
    hMδ (ψ σ) (e2 σ)
  have hcard : Fintype.card (Spin 3) = 8 := by simp [Spin]
  obtain ⟨k1, k2⟩ := kappa_sum hcard (κ := fun σ => ‖κ σ‖) (n := fun σ => (ψ σ).nSq)
    (m := fun σ => (ξ σ).nSq) hK.le hβ₁0 hDpos.le hs0.le hs1 (small D hDpos.le (by linarith))
    (fun σ => norm_nonneg _) (fun σ => ScalarSpace.nSq_nonneg _) p5 (e3.trans hED) fun σ => by
      refine (nSq_le_h1N_sq _).trans (pow_le_pow_left₀ (h1N_nonneg _) ((p3 σ).trans ?_) 2)
      gcongr
  have hδs : |δ| ≤ 7 * C₆ * s := by
    obtain ⟨σ, hσ⟩ := exists_large hcard (κ := fun σ => ‖κ σ‖) (fun σ => norm_nonneg _) (by
      have h5 := (abs_le.1 k2).1
      have h6 : C₅ * s ^ 2 ≤ 1 / 2 := by
        have h7 := small (2 * C₅) (by positivity) (by linarith)
        have h8 := mul_le_mul_of_nonneg_left hss hC₅0.le
        linarith
      linarith)
    have hσ : 1 / 7 ≤ ‖κ σ‖ := hσ
    have k1σ : ‖κ σ‖ ≤ 1 := k1 σ
    have h5 : β₁ * s * ‖κ σ‖ ≤ β₁ * s := mul_le_of_le_one_right (by positivity) k1σ
    have h6 : E ≤ D * s := hED.trans (mul_le_mul_of_nonneg_left hss hDpos.le)
    have h7 : β₁ * s * ‖κ σ‖ + E ≤ (β₁ + D) * s := by linarith
    have h8 : K * (β₁ * s) * (β₁ * s * ‖κ σ‖ + E) ≤ K * β₁ * (β₁ + D) * s := by
      calc K * (β₁ * s) * (β₁ * s * ‖κ σ‖ + E) ≤ K * (β₁ * 1) * ((β₁ + D) * s) := by gcongr
        _ = _ := by ring
    have h9 : 1 / 7 * |δ| ≤ ‖κ σ‖ * |δ| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
    have h10 : K * E ≤ K * (D * s) := mul_le_mul_of_nonneg_left h6 hK.le
    have h11 := p4 σ
    have h12 : C₆ * s = β₁ * s + K * β₁ * (β₁ + D) * s + K * (D * s) := by
      rw [hC₆]
      ring
    linarith
  have hexp : 0 < Real.exp (-(b : ℝ) / C) := Real.exp_pos _
  refine ⟨?_, κ, ψ, ξ, e1, p1, p2, fun σ h => (e2 σ h).trans ?_, fun σ => (p3 σ).trans ?_, ?_⟩
  · refine hδs.trans ?_
    rw [div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_right (by linarith) hs0.le
  · exact mul_le_mul_of_nonneg_right hEC (h1N_nonneg h)
  · have h5 : Real.exp (-(b : ℝ) / C₄) ≤ Real.exp (-(b : ℝ) / C) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hb0.le hC₄ (by linarith)
    have h6 : ‖κ σ‖ / R ^ 3 = s * ‖κ σ‖ := by
      rw [hs]
      ring
    have h7 : 0 ≤ s * ‖κ σ‖ := by positivity
    calc K * (β₁ * s * ‖κ σ‖ + E)
        = K * β₁ * (s * ‖κ σ‖) + K * C₄ * Real.exp (-(b : ℝ) / C₄) := by
          rw [hE]
          ring
      _ ≤ C * (s * ‖κ σ‖) + C * Real.exp (-(b : ℝ) / C) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) h7) ?_
          exact mul_le_mul (by linarith) h5 (Real.exp_pos _).le (by positivity)
      _ = _ := by
          rw [h6]
          ring
  · refine k2.trans ?_
    rw [div_eq_mul_one_div C, hs2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)

end C9

end D69N

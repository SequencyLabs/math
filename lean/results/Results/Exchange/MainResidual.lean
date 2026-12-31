import Results.Exchange.MainResidual.Grad
import Results.Exchange.MainResidual.Lip

/-! Package B11 of `notes/B/PLAN.md`: Proposition 8 for the main function.
`geometry` is in `MainResidual/Geometry`, `main_smooth` in `MainResidual/Smooth`,
`grep` and `main_grad` in `MainResidual/Grad`, `main_lip` in `MainResidual/Lip`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange

variable {n : ℕ}

namespace MR

/-- `𝓛 h` has a term for each of the two moving electrons only. -/
theorem Lc_pair {a : ℝ} (ha : 0 < a) {C : Fin n → E3} {p q : Fin n} (hpq : p ≠ q)
    (hc : ‖C p - C q‖ = a) (x : Pos n) :
    Lc C (hfun C a p q) x
      = L3 (C p) (Hone (C p) (C q) a (star a (C q) (x q)) (tau (R0 a) ‖x q - C q‖)) (x p)
        + L3 (C q) (Hone (C q) (C p) a (star a (C p) (x p)) (tau (R0 a) ‖x p - C p‖)) (x q) := by
  have hxi : ∀ (c c' w : E3), ‖c - c'‖ = a → (1 : ℝ) + xij c c' a w ≠ 0 := by
    intro c c' w h
    have h' := norm_sub_le_norm_sub_add_norm_sub w c' c
    rw [norm_sub_rev c' c, h] at h'
    have : 0 ≤ xij c c' a w := by unfold xij; linarith
    positivity
  have hf : ∀ ξ : ℝ, 0 ≤ ξ → frep ξ ≠ 0 := fun ξ h => by
    have := one_le_frep h; positivity
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  -- the function in terms of the two positions
  have hform : ∀ X : Pos n, hfun C a p q X
      = Real.log (frep (‖star a (C q) (X q) - star a (C p) (X p)‖
          + ⟪star a (C q) (X q) - star a (C p) (X p), ax C a p q⟫_ℝ)) - Real.log (frep (2 * a))
        - (Real.log (1 + xij (C p) (C q) a (star a (C p) (X p))) - Real.log (1 + 2 * a))
        - (Real.log (1 + xij (C q) (C p) a (star a (C q) (X q))) - Real.log (1 + 2 * a))
        + Fpq a (tau (R0 a) ‖X p - C p‖) (tau (R0 a) ‖X q - C q‖) := by
    intro X
    have h2a : (1 : ℝ) + 2 * a ≠ 0 := by positivity
    unfold hfun xiS slab stars ti
    rw [Real.log_div (hf _ (X_nonneg he _)) (hf _ (by positivity)),
      Real.log_div (hxi _ _ _ hc) h2a, Real.log_div (hxi _ _ _ hcqp) h2a]
  have hp : (fun y => hfun C a p q (Function.update x p y))
      = fun y => Hone (C p) (C q) a (star a (C q) (x q)) (tau (R0 a) ‖x q - C q‖) y
        + (-Real.log (frep (2 * a)) + Real.log (1 + 2 * a)
          - (Real.log (1 + xij (C q) (C p) a (star a (C q) (x q))) - Real.log (1 + 2 * a))) := by
    funext y
    rw [hform, Function.update_self, Function.update_of_ne hpq.symm]
    unfold Hone gE ax
    ring
  have hq : (fun y => hfun C a p q (Function.update x q y))
      = fun y => Hone (C q) (C p) a (star a (C p) (x p)) (tau (R0 a) ‖x p - C p‖) y
        + (-Real.log (frep (2 * a)) + Real.log (1 + 2 * a)
          - (Real.log (1 + xij (C p) (C q) a (star a (C p) (x p))) - Real.log (1 + 2 * a))) := by
    funext y
    rw [hform, Function.update_self, Function.update_of_ne hpq]
    have e1 : a⁻¹ • (C p - C q) = -ax C a p q := by
      unfold ax; rw [← smul_neg, neg_sub]
    have e2 : ∀ u v : E3, gE (-ax C a p q) (u - v) = Real.log (frep (‖v - u‖
        + ⟪v - u, ax C a p q⟫_ℝ)) := by
      intro u v
      unfold gE
      rw [norm_sub_rev, ← neg_sub v u, inner_neg_neg]
    unfold Hone
    rw [e1, e2, Fpq_comm a (tau (R0 a) ‖y - C q‖)]
    ring
  have h0 : Lc C (hfun C a p q) x
      = ∑ i, L3 (C i) (fun y => hfun C a p q (Function.update x i y)) (x i) := rfl
  rw [h0, Finset.sum_eq_add p q hpq]
  · rw [hp, hq, L3_add_const, L3_add_const]
  · intro i _ hi
    have : (fun y => hfun C a p q (Function.update x i y)) = fun _ => hfun C a p q x := by
      funext y
      rw [hform, hform, Function.update_of_ne hi.1.symm, Function.update_of_ne hi.2.symm]
    rw [this, L3_const]
  · exact fun h => absurd (Finset.mem_univ p) h
  · exact fun h => absurd (Finset.mem_univ q) h

end MR

open MR

/-- (5.3): apart from the two moving electrons `W` is small on `D_f`. -/
theorem MR.W_split (hn : n = 2 ∨ n = 3) {a K : ℝ} (B1 : 256 * Lam a ≤ a) (hlam : 0 ≤ Lam a)
    (ha : 0 < a) (hK : 0 ≤ K * Real.log a) (h80 : 80 * (K * Real.log a) ≤ a) {C : Fin n → E3}
    (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) {x : Pos n} (hx : x ∈ Df C a K p q) :
    |Wpot C a x - Wpair a (C p) (C q) (x p) (x q)| ≤ 200 * (K * Real.log a / a ^ 2) := by
  have inj : Function.Injective C := by
    intro i j h
    by_contra hij
    have := hC i j hij
    rw [h, sub_self, norm_zero] at this
    linarith
  have h0 : 0 ≤ 200 * (K * Real.log a / a ^ 2) :=
    mul_nonneg (by norm_num) (div_nonneg hK (sq_nonneg _))
  rcases hn with rfl | rfl
  · rw [Wpot_two inj a x hpq, sub_self, abs_zero]
    exact h0
  · have key : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k, hkp, hkq⟩ := key p q
    rw [Wpot_three inj a x hpq hkp hkq, add_sub_cancel_left]
    have hz : ‖x k - C k‖ ≤ 10 * K * Real.log a := hx.2.2.2.2.2 k hkp.symm hkq.symm
    have e1 : ‖x p - C p‖ + ‖x p - C q‖ ≤ a + Lam a := by
      have := hx.2.1
      unfold exc at this
      linarith
    have e2 : ‖x q - C q‖ + ‖x q - C p‖ ≤ a + Lam a := by
      have := hx.2.2.1
      unfold exc at this
      linarith
    refine (Wthird_bound (ρ := 10 * K * Real.log a) ha hlam B1 (hC p q hpq) (hC k p hkp.symm)
      (hC k q hkq.symm) e1 e2 hz (by linarith)).trans_eq ?_
    ring

/-- Proposition 8, with the third electron (5.3) included. -/
theorem main_residual_h (hn : n = 2 ∨ n = 3) : ∃ CB : ℝ, 1 ≤ CB ∧ ∀ K : ℝ, 1 ≤ K →
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
    ∀ x ∈ Df C a K p q, x ∉ sing C → x ∉ Ks C a →
      |Wpot C a x + Lc C (hfun C a p q) x| ≤ A0 a / 50 + CB * (Bone a ‖x p - C p‖ ‖x p - C q‖
        + Bone a ‖x q - C q‖ ‖x q - C p‖ + Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖
          (‖x q - x p‖ + slab C a p q x)) := by
  obtain ⟨A, hA⟩ := tau_size
  have T : TauSize A := hA
  refine ⟨40000, by norm_num, fun K hK => ?_⟩
  filter_upwards [ev_big A, ev_margin 2000000 K, ev_log (s := 1) one_pos (80 * K),
    ev_rpow (s := 99 / 100) (by norm_num) 256]
    with a B hmargin h80 h256 C hC p q hpq x hx hsing _
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hlg := B.lg
  have E₁ : Elec a (C p) (C q) (x p) :=
    ⟨hC p q hpq, fun h => hsing (Or.inl ⟨p, p, h⟩), hx.2.1, hx.2.2.2.1⟩
  have E₂ : Elec a (C q) (C p) (x q) :=
    ⟨hC q p hpq.symm, fun h => hsing (Or.inl ⟨q, q, h⟩), hx.2.2.1, hx.2.2.2.2.1⟩
  have h12 : x p ≠ x q := fun h => hsing (Or.inr ⟨p, q, hpq, h⟩)
  have hlam : 0 ≤ Lam a := by linarith
  have hBtwo : 0 ≤ Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖
      (‖x q - x p‖ + slab C a p q x) := Btwo_nonneg (by linarith)
  have hpair : |pairRes a (C p) (C q) (x p) (x q)| ≤ 1000000 * (Real.log a / a ^ 2)
      + 40000 * (Bone a ‖x p - C p‖ ‖x p - C q‖ + Bone a ‖x q - C q‖ ‖x q - C p‖
        + Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖ (‖x q - x p‖ + slab C a p q x)) := by
    rcases lt_or_ge (2 * R0 a) ‖x p - C p‖ with h1 | h1 <;>
      rcases lt_or_ge (2 * R0 a) ‖x q - C q‖ with h2 | h2
    · exact caseA B T E₁ E₂ h1 h2 h12
    · have := caseB B T E₁ E₂ h1 h2
      linarith
    · have := caseB B T E₂ E₁ h2 h1
      rw [pairRes_comm] at this
      linarith
    · have := caseC B T E₁ E₂ h1 h2
      linarith
  have h256' : 256 * Lam a ≤ a := by
    have e : a = a ^ (99 / 100 : ℝ) * Lam a := by
      unfold Lam
      rw [← Real.rpow_add ha]; norm_num
    conv_rhs => rw [e]
    exact mul_le_mul_of_nonneg_right h256 hlam
  have hKl : Real.log a ≤ K * Real.log a := le_mul_of_one_le_left (by linarith) hK
  have h80' : 80 * (K * Real.log a) ≤ a := by
    rw [Real.rpow_one] at h80
    linarith
  have hW := W_split hn (K := K) h256' hlam ha (by linarith) h80' hC hpq hx
  have hLc := Lc_pair ha hpq (hC p q hpq) x
  have hsum : Wpot C a x + Lc C (hfun C a p q) x
      = (Wpot C a x - Wpair a (C p) (C q) (x p) (x q)) + pairRes a (C p) (C q) (x p) (x q) := by
    rw [hLc]; unfold pairRes; ring
  have hl : Real.log a / a ^ 2 ≤ K * Real.log a / a ^ 2 :=
    div_le_div_of_nonneg_right hKl (sq_nonneg _)
  have hl0 : 0 ≤ Real.log a / a ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  linarith

end Results.Exchange

import Results.Exchange.Corrector.Prop9
import Results.Exchange.Corrector.Sizes

/-! Package B12: the corrector and Proposition 9. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Proposition 9 as a property of the constant `C_5`. -/
def MainOK (n : ℕ) (C5 : ℝ) : Prop := 1 ≤ C5 ∧ ∀ K : ℝ, 1 ≤ K → ∀ᶠ a in atTop,
  ∀ C : Fin n → E3, Equi a C → ∀ δ : ℝ, |δ| ≤ A0 a / 1000 → ∀ p q, p ≠ q →
  ∀ x ∈ Df C a K p q, x ∉ sing C → x ∉ Ks C a →
    A0 a / 4 ≤ Wpot C a x - δ + Lc C (fun x => hfun C a p q x + Kcor C5 C a p q x) x ∧
    Wpot C a x - δ + Lc C (fun x => hfun C a p q x - Kcor C5 C a p q x) x ≤ -(A0 a / 4)

/-- Proposition 9. -/
theorem main_residual (hn : n = 2 ∨ n = 3) : ∃ C5 : ℝ, MainOK n C5 := by
  obtain ⟨CB, hCB, H⟩ := main_residual_h hn
  obtain ⟨A, hA⟩ := tau_size
  refine ⟨200 * CB, by linarith, fun K hK => ?_⟩
  filter_upwards [H K hK, Cor.ev_big (10000000 * (200 * CB)) A (by positivity),
    eventually_ge_atTop (10000000 : ℝ)] with a h8 B ha
  intro C hC δ hδ p q hpq x hx hs hKs
  have F : Cor.Fine a (Cor.uu a) (200 * CB) A := by
    refine ⟨B.sc (by linarith), by linarith, B.hu, B.lg, B.hA, B.hL, B.am, ?_, hA⟩
    have h1 : A0 a * a ≤ 1 / 10000000 :=
      B.hA0.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h2 : A0 a ≤ A0 a * a :=
      le_mul_of_one_le_right (Real.rpow_nonneg B.pos.le _) (by linarith)
    exact h2.trans h1
  exact Cor.prop9 hn F hCB hC hδ hpq hx hs hKs (h8 C hC p q hpq x hx hs hKs)

/-- Sizes: `𝒦 = o(1)` on `D_f`; `𝒦 ≥ 0` and `|h| ≤ A a⁻³` on `K_s`; bounds for `h`. -/
theorem main_size (hn : n = 2 ∨ n = 3) (C5 : ℝ) (h5 : 1 ≤ C5) : ∃ A : ℝ, ∀ K : ℝ, 1 ≤ K →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x,
      (x ∈ Df C a K p q → |Kcor C5 C a p q x| ≤ ε) ∧
      (x ∈ Ks C a → 0 ≤ Kcor C5 C a p q x ∧ |hfun C a p q x| ≤ A * a ^ (-3 : ℝ)) ∧
      (x ∈ Df C a K p q → hfun C a p q x ≤ 2 * Real.log a + A ∧
        -(A + Real.log a) ≤ hfun C a p q x) := by
  obtain ⟨A0', hA0'⟩ := tau_size
  obtain ⟨Af, hAf, hf⟩ := frep_size
  refine ⟨2 * |Real.log Af| + 10, fun K hK ε hε => ?_⟩
  set U := max (10000000 * C5) ((C5 * (3 * K * 10 + 40) + 9) / ε) with hU
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have lin : ∀ᶠ a : ℝ in atTop, 10 * K * Real.log a ≤ a := by
    have h := Cor.ev_log (s := 1) one_pos (10 * K)
    simpa only [Real.rpow_one] using h
  filter_upwards [Cor.ev_big U A0' U0, lin, eventually_ge_atTop (10000000 : ℝ)]
    with a B hbig ha
  intro C hC p q hpq x
  have big : 10000000 * C5 ≤ Cor.uu a := (le_max_left _ _).trans B.hu
  have F : Cor.Fine a (Cor.uu a) C5 A0' := by
    have h100 : (100 : ℝ) ≤ 10000000 * C5 := by linarith
    refine ⟨B.sc (h100.trans (le_max_left _ _)), h5, big, B.lg, B.hA, B.hL, B.am, ?_, hA0'⟩
    have h1 : A0 a * a ≤ 1 / 10000000 :=
      B.hA0.trans (one_div_le_one_div_of_le (by norm_num)
        ((by linarith : (10000000 : ℝ) ≤ 10000000 * C5).trans (le_max_left _ _)))
    have h2 : A0 a ≤ A0 a * a :=
      le_mul_of_one_le_right (Real.rpow_nonneg B.pos.le _) (by linarith)
    exact h2.trans h1
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · exact Cor.Kcor_small hn F hK (le_max_right _ _) hε B.hu U0 B.hA0 hbig hC hpq hx
  · obtain ⟨k0, h0⟩ := Cor.Ks_facts F hC hpq hx
    refine ⟨k0, h0.trans ?_⟩
    refine le_mul_of_one_le_left (Real.rpow_nonneg B.pos.le _) ?_
    linarith [abs_nonneg (Real.log Af)]
  · exact Cor.h_bounds F hAf (fun ξ hξ => ⟨(hf ξ hξ).1, (hf ξ hξ).2.1⟩) hC hpq hx

end Results.Exchange

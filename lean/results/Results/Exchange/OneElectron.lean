import Results.Exchange.OneElectron.Far
import Results.Exchange.OneElectron.Sitting
import Results.Exchange.OneElectron.Smooth

/-! Package B13: one-electron residuals (Lemmas 10, 11, 12 and (6.4)).
The definitions `slO`, `slW` of the contract are in `OneElectron/Slope.lean`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- (6.4), the slope bookkeeping. -/
theorem slope_bounds (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∀ᶠ a in atTop, ∀ k ≤ n, ∀ (v : Ver n) (t : ℝ), 0 ≤ t →
      (c.C1 / a ≤ slO c a k v t ∧ slO c a k v t ≤ 1 / 6400 ∧
        |deriv (slO c a k v) t| ≤ slO c a k v t / 6400) ∧
      c.C1 / a ≤ slW c a k v t ∧ slW c a k v t ≤ 1 / 6400 ∧
        |deriv (slW c a k v) t| ≤ slW c a k v t / 6400 := by
  have h1' : 0 ≤ c.C1 := le_trans zero_le_one h1
  have h3' : 0 ≤ c.C3 := le_trans zero_le_one h3
  filter_upwards [OneE.eventually_large c] with a hL k hk v t ht
  have hn1 : 1 ≤ n := by omega
  have ht' : -1 < t := lt_of_lt_of_le neg_one_lt_zero ht
  refine ⟨?_, OneE.slW_bounds c h1' hL.big hL.hC1 hn1 hk v ht⟩
  obtain ⟨b1, b2, -, b4, b5⟩ := OneE.kap_bounds c h1' h3' hL.big hL.hC1 hL.hC3 hn1 hk v ht
  have b0 := (OneE.ke_bounds c hL.big h1' h3' t).1
  rw [OneE.deriv_slO c hL.big hn1 k v ht', OneE.slO_eq c hL.big hn1 k v ht']
  exact ⟨by linarith, b4, b5⟩

/-- The exponents of the one-electron factors are `C²` off the nuclei. -/
theorem factor_smooth (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ (k : ℕ) (i : Fin n) (v : Ver n) (y : E3),
      (∀ l, y ≠ C l) → ContDiffAt ℝ 2 (logO c C a k i v) y ∧
        ContDiffAt ℝ 2 (logQ c C a k i v) y := by
  filter_upwards [OneE.eventually_big] with a hB C hC k i v y hy
  have hn1 : 1 ≤ n := by omega
  exact ⟨OneE.smooth_logO c hB hn1 hC k i v hy, OneE.smooth_logQ c hB hn1 C k i v hy⟩

/-- Lemma 10. -/
theorem own_sitting (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ k ≤ n, ∀ i, ∀ v ≠ Ver.lat i,
    ∀ y, (∀ l, y ≠ C l) → ‖y - C i‖ ≤ R0 a →
      -(∑ j ∈ Finset.univ.erase i, 1 / ‖y - C j‖) - 1 / a ^ 2
        + A0 a * (3 / 4 * wR (Rs a) ‖y - C i‖ - cR (Rs a)) ≤ rho C (logO c C a k i v) y := by
  filter_upwards [OneE.eventually_large c] with a hL C hC k hk i v hv y hy hr
  exact OneE.sitting_at c (le_trans zero_le_one h1) (le_trans zero_le_one h3) hL hn hC hk hv hy hr

/-- Lemma 11, good electrons.  `C_3` first, then `C_1`. -/
theorem own_good (hn : n = 2 ∨ n = 3) : ∃ T3 : ℝ, ∀ C3, T3 ≤ C3 → ∃ T1 : ℝ, ∀ c : Ch,
    c.C3 = C3 → T1 ≤ c.C1 → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ k ≤ n, ∀ i,
    ∀ v ≠ Ver.lat i, ∀ y, (∀ l, y ≠ C l) → R0 a ≤ ‖y - C i‖ → goodO C a i y →
      1 / 2 * slO c a k v (tau (R0 a) ‖y - C i‖) ≤ rho C (logO c C a k i v) y := by
  refine ⟨1000, fun C3 h3 => ⟨1000, fun c hc h1 => ?_⟩⟩
  have h3' : 1000 ≤ c.C3 := by rw [hc]; exact h3
  filter_upwards [OneE.eventually_large c] with a hL C hC k hk i v hv y hy hr hgood
  rcases le_or_gt ‖y - C i‖ (2 * R0 a) with h | h
  · exact OneE.good_near c h1 (le_trans (by norm_num) h3') hL hn hC hk hv hy hr h
  · exact OneE.good_far c h1 h3' hL hn hC hk hv hy h hgood

/-- Lemma 11, bad electrons: a constant that depends on `n` only. -/
theorem own_bad (hn : n = 2 ∨ n = 3) : ∃ Cb : ℝ, ∀ c : Ch, 1 ≤ c.C1 → 1 ≤ c.C3 →
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ k ≤ n, ∀ i, ∀ v ≠ Ver.lat i,
    ∀ y, (∀ l, y ≠ C l) → ¬ goodO C a i y → -Cb ≤ rho C (logO c C a k i v) y := by
  refine ⟨200, fun c h1 h3 => ?_⟩
  filter_upwards [OneE.eventually_large c] with a hL C hC k hk i v hv y hy hbad
  refine OneE.bad_case c (le_trans zero_le_one h1) (le_trans zero_le_one h3) hL hn hC hk hv hy ?_
  unfold goodO at hbad
  push Not at hbad
  obtain ⟨j, hji, -, hx⟩ := hbad
  have h2 := norm_add_le (y - C i) (C i - C j)
  rw [sub_add_sub_cancel, hC i j hji.symm] at h2
  unfold xij at hx
  linarith [norm_nonneg (y - C j)]

/-- Lemma 12. -/
theorem wrong (hn : n = 2 ∨ n = 3) : ∃ Cb : ℝ, ∀ c : Ch, 1 ≤ c.C1 → 1 ≤ c.C3 →
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ k ≤ n, ∀ (j : Fin n) (v : Ver n) (y : E3),
    (∀ l, y ≠ C l) → -Cb ≤ rho C (logQ c C a k j v) y ∧
      ((∀ l, l ≠ j → 1 ≤ ‖y - C l‖) →
        -(∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖)
          + slW c a k v (tau (R0 a) ‖y - C j‖) * (3 / 4 * wR (R0 a) ‖y - C j‖ - cR (R0 a))
          ≤ rho C (logQ c C a k j v) y) := by
  refine ⟨20, fun c h1 _ => ?_⟩
  filter_upwards [OneE.eventually_large c] with a hL C _ k hk j v y hy
  exact OneE.wrong_at c (le_trans zero_le_one h1) hL hn hk j v hy

end Results.Exchange

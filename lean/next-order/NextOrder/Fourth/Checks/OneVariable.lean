module

public import NextOrder.Fourth.Checks.Independent

/-!
# Theorem E: its form with constants, and what it implies

* `hodgesDensity_eq`: the integrand of `T₄` with Mathlib's Laplacian `Δ`;
* `oneVariable_of_bound`: the statement `OneVariable` from a bound `C h⁵` for `0 < h < h₀`;
* `fourthOrder_of_oneVariable`: the expansion through `h⁴` holds with the coefficient `T₄(ρ)` and
  with no other one;
* `expectedTerm_of_oneVariable`: the second term is right for densities of one variable (this is
  proved here without Theorem E).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal ContDiff Topology Laplacian

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

variable {d : ℕ}

/-- The integrand of `T₄` in the usual form, with Mathlib's Laplacian. -/
theorem hodgesDensity_eq (ρ : Pos d → ℝ) (x : Pos d) : hodgesDensity ρ x =
    ρ x ^ (1 - 2 / d : ℝ) * ((Δ ρ x / ρ x) ^ 2
      - (d + 6) / (2 * (d + 1)) * (Δ ρ x * ‖gradient ρ x‖ ^ 2 / ρ x ^ 3)
      + 1 / d * (‖gradient ρ x‖ ^ 4 / ρ x ^ 4)) := by
  rw [hodgesDensity, laplacianAgrees d ρ x]
  ring

/-- **Theorem E from a bound with constants**, for `d = n + 1`. -/
theorem oneVariable_of_bound
    (h : ∀ n : ℕ, 1 ≤ n → ∀ (Λ : ℝ) (ρ : Pos (n + 1) → ℝ) (i : Fin (n + 1)) (r : ℝ → ℝ),
      InClass (.periodic Λ) ρ → (∀ x, ρ x = r (x i)) →
        ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
          |semiT (.periodic Λ) h ρ - (energyB (.periodic Λ) ρ +
            h ^ 2 * (expectedCoeff (n + 1) * energyP (.periodic Λ) ρ) +
              h ^ 4 * hodgesCoeff (.periodic Λ) ρ)| ≤ C * h ^ 5) :
    OneVariable := by
  rintro d hd Λ ρ hρ ⟨i, r, hr⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, h₀, hh₀, h1⟩ := h n (by omega) Λ ρ i r hρ hr
  refine .of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by have := hh.1; positivity)]
  exact h1 h hh.1 hh.2

/-- **Theorem E contains the expansion through `h⁴` with the coefficient of Hodges**, and no other
coefficient is right. -/
theorem fourthOrder_of_oneVariable (h : OneVariable) (hd : 2 ≤ d) {Λ : ℝ} {ρ : Pos d → ℝ}
    (hρ : InClass (.periodic Λ) ρ) (h1 : ∃ (i : Fin d) (r : ℝ → ℝ), ∀ x, ρ x = r (x i)) (c : ℝ) :
    FourthOrder (.periodic Λ) ρ c ↔ c = hodgesCoeff (.periodic Λ) ρ := by
  have h2 : FourthOrder (.periodic Λ) ρ (hodgesCoeff (.periodic Λ) ρ) := by
    have h4 : (fun h : ℝ => h ^ 5) =o[𝓝[>] 0] fun h : ℝ => h ^ 4 :=
      (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 4 < 5)).mono nhdsWithin_le_nhds
    refine ((h d hd Λ ρ hρ h1).trans_isLittleO h4).congr (fun h => ?_) fun _ => rfl
    rw [rest]
    ring
  refine ⟨fun h3 => ?_, fun h3 => h3 ▸ h2⟩
  have h5 := orderFour _ _ _ _ h3
  rw [orderFour _ _ _ _ h2] at h5
  exact_mod_cast h5.symm

/-- The second term is right for periodic densities of one variable. -/
theorem expectedTerm_of_oneVariable (hd : 2 ≤ d) {Λ : ℝ} {ρ : Pos d → ℝ}
    (hρ : InClass (.periodic Λ) ρ) (h1 : ∃ (i : Fin d) (r : ℝ → ℝ), ∀ x, ρ x = r (x i)) :
    ExpectedTerm (.periodic Λ) ρ :=
  expectedTerm_of_null hd hρ (by rw [closedPts_eq_empty_of_oneVariable hd hρ h1, measure_empty])

end NextOrder.Fourth.Checks

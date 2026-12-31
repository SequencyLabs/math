import Results.Exchange.Flux.Lemma7
import Results.Exchange.Flux.Caccio

/-! Package B19: the flux identity and Caccioppoli's inequality. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Lemma 7, an exact identity. -/
theorem flux {C : Fin n → E3} {a : ℝ} (ha : 8 < a) (hC : Equi a C) (G : Ground C a)
    {p q : Fin n} (hpq : p ≠ q) {ζ : ℝ → ℝ} (hζ : IsStep ζ) :
    tex C a G.φ p q = ∫ x, (deriv (deriv ζ) (slab C a p q x) * G.φ x
      + deriv ζ (slab C a p q x) * Dgr G p q x) * G.φ (x ∘ Equiv.swap p q) :=
  Flux.flux_identity ha hC G hpq hζ

/-- Caccioppoli's inequality with the weight `ω`. -/
theorem caccioppoli (n : ℕ) : ∃ A : ℝ, ∀ a : ℝ, 1 ≤ a → ∀ C : Fin n → E3, Equi a C →
    |E1 C a| ≤ n → ∀ (G : Ground C a) (p q : Fin n) (θ θ₁ : Pos n → ℝ), ContDiff ℝ 1 θ →
    Continuous θ₁ → (∀ x, ‖fderiv ℝ θ x‖ ≤ θ₁ x) → (∃ M, ∀ x, |θ x| ≤ M ∧ θ₁ x ≤ M) →
    Integrable (fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) ∧
    ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
      ≤ A * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 :=
  Flux.caccio n

end Results.Exchange

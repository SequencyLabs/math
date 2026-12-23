module

public import NextOrder.Short.Splitting
public import NextOrder.Stub.T2

/-!
# The density at first order

Node P21 of `notes/plan/PACKETS.md`, (F1): `(2πh)^d` times the smoothed density is
`|B₁| U(x)^{d/2}` up to `O(h²)`, uniformly in `x` and in the potential.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

variable {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}

/-- **P21, (F1).**  `Γ⟨χ(hD)δ_x, g(H/h) χ(hD)δ_x⟩ = |B₁| U(x)^{d/2} + O(h²)`, `Γ = (2πh)^d`. -/
theorem density_formula (hF : IsFrame B K v₀ t₀ m χ k) (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      |rhoSm k m χ U h x - volB d * U x ^ (d / 2 : ℝ)| ≤ A * h ^ 2 := by
  obtain ⟨A₁, hA₁, h1⟩ := splitting hF
  obtain ⟨A₂, hA₂, h2⟩ := explicit hF hd
  refine ⟨A₁ + A₂, by positivity, fun U hU h hh hh1 x => ?_⟩
  have h3 := (h1 U hU h hh hh1 x).1
  have h4 := (h2 U hU h hh hh1 x).1
  have h5 : h ^ (5 / 2 : ℝ) ≤ h ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  calc _ ≤ A₁ * h ^ (5 / 2 : ℝ) + A₂ * h ^ 2 :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h4)
    _ ≤ _ := by rw [add_mul]; gcongr

end Op

end NextOrder

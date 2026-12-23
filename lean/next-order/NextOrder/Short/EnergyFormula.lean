module

public import NextOrder.Short.Splitting
public import NextOrder.Stub.T2

/-!
# The energy density at second order

Node P23 of `notes/plan/PACKETS.md`, (F2) pointwise: the density of `χ(hD) H g(H/h) χ(hD)` up to
`O(h^{5/2})`, uniformly in `x` and in the potential.  The terms of order `h²` are the ones of the
Wigner–Kirkwood expansion and the variance of the kernel.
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

/-- **P23, (F2), pointwise.**  `Γ⟨χ(hD)δ_x, H g(H/h) χ(hD)δ_x⟩` up to `O(h^{5/2})`. -/
theorem energy_density_formula (hF : IsFrame B K v₀ t₀ m χ k) (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d, |eneSm k m χ U h x -
      (-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) + h ^ 2 * (vSm k / 2 * dos d (U x)
        - lapl U x / 6 * dos d (U x) - ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)))| ≤
        A * h ^ (5 / 2 : ℝ) := by
  obtain ⟨A₁, hA₁, h1⟩ := splitting hF
  obtain ⟨A₂, hA₂, h2⟩ := explicit hF hd
  refine ⟨A₁ + A₂, by positivity, fun U hU h hh hh1 x => ?_⟩
  have h3 := (h1 U hU h hh hh1 x).2
  have h4 := (h2 U hU h hh hh1 x).2
  have h5 : h ^ 3 ≤ h ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  calc _ ≤ A₁ * h ^ (5 / 2 : ℝ) + A₂ * h ^ 3 :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h4)
    _ ≤ _ := by rw [add_mul]; gcongr

end Op

end NextOrder

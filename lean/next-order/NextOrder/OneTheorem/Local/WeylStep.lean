module

public import NextOrder.OneTheorem.Local.WindowTorus

/-!
# The smoothed ground state in local units (package B4)

`unit_step`: `k^d ∑_i g(e_i/k)|φ_i(x)|² = L₀ u(x)^{d/2} + O(k²)` for `‖x - z‖ ≤ 1/16`, `g = gSm κ`.
By `ker_near_gSm` the sum is the density of `g(K'/k)` on `ℝ^d` up to `O(k²)`, and this density is
given by `Op.density_formula`; `L₀ = |B₁|/(2π)^d`, and `u = u'` near `z`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- **The smoothed ground state**, up to `O(k²)`.  Here `C` may depend on `B`. -/
theorem unit_step (hd : 1 ≤ d) {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}
    {κ : ℝ → ℝ} (hF : LFrame B K v₀ t₀ m χ κ) (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
      LocalAt B K v₀ q ℓ k z u u' e φ → ∀ x, ‖x - z‖ ≤ 1 / 16 →
        |k ^ d * ∑' i, gSm κ (e i / k) * ‖φ i x‖ ^ 2 - L0 d * u x ^ (d / 2 : ℝ)| ≤ C * k ^ 2 := by
  obtain ⟨A₁, hA₁, H₁⟩ := ker_near_gSm hF hd q 2
  obtain ⟨A₂, hA₂, H₂⟩ := Op.density_formula hF.frame hd
  have hcpi := Op.Cell.cPi_pos d
  refine ⟨A₁ + cPi d * A₂, by positivity, fun ℓ k z u u' e φ hk hk1 hL x hx => ?_⟩
  have h1 := B4.abs_dens_sub_le (H₁ ℓ k z u u' e φ hk hk1 hL x x hx hx)
  have h2 := H₂ u' hL.pot k hk hk1 x
  rw [hL.eq x (hx.trans (by norm_num)), Op.Cell.L0_eq]
  have e1 : k ^ d * dens k m u' χ (gSm κ) x = cPi d * Op.rhoSm κ m χ u' k x := by
    rw [Op.rhoSm, cPi, mul_pow (2 * Real.pi) k d, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have h3 : |k ^ d * dens k m u' χ (gSm κ) x - cPi d * Op.volB d * u' x ^ (d / 2 : ℝ)| ≤
      cPi d * (A₂ * k ^ 2) := by
    rw [e1, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hcpi]
    gcongr
  have h4 : |k ^ d * ∑' i, gSm κ (e i / k) * ‖φ i x‖ ^ 2 - k ^ d * dens k m u' χ (gSm κ) x| ≤
      A₁ * k ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk.le hk1)).trans h1
  have h5 := (abs_sub_le _ _ _).trans (add_le_add h4 h3)
  linarith

end NextOrder.OneTheorem.Upper

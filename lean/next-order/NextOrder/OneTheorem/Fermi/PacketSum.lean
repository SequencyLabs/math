module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.Returns.Frame

/-!
# A point is an integral over packets: the kernel `Dk`

Package C3, part 1.  `integral_Fk`: `∫ Fk(ξ) dξ = (2π)^{d+1} h^{d/2} Dk`.  This is the proof of
`Ret.integral_Fh`; the packets start at `y`, the scalar product is taken with the point `x`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- `∫ Fk dξ = (2π)^{d+1} h^{d/2} Dk`: the point vector at `y` is an integral of packets. -/
theorem integral_Fk (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) (x y : Pos d) :
    Integrable (fun ξ => Fk h m U f₁ f₂ w x y ξ) ∧ ∫ ξ, Fk h m U f₁ f₂ w x y ξ =
      (((2 * Real.pi) ^ (d + 1) * h ^ (d / 2 : ℝ) : ℝ) : ℂ) * Dk h m U f₁ f₂ w x y := by
  have hpi := Real.pi_pos
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hr : 0 < (2 * Real.pi * √h)⁻¹ := by positivity
  set T : L2 d →L[ℂ] L2 d := ∫ t : ℝ, w t • Ug h m U t with hT
  have hTi : ∀ u v : L2 d, ∫ t : ℝ, w t * ⟪u, Ug h m U t v⟫_ℂ = ⟪u, T v⟫_ℂ := fun u v =>
    Ret.integral_mul_inner (Op.continuous_Ug h m U) hw hwc u v
  obtain ⟨M, hM, h1, h2⟩ := Ret.exists_symbol
    (ContinuousLinearMap.adjoint T (pt h x f₁)) f₂ hh y
  have hF : ∀ ξ, Fk h m U f₁ f₂ w x y ξ = ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
      (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
        ∫ ζ, M ζ * (𝓕 (gau0 0)) (√h • ζ - (2 * Real.pi * √h)⁻¹ • ξ)) := fun ξ => by
    rw [Fk, hTi, ← ContinuousLinearMap.adjoint_inner_left, h2]
  simp only [hF]
  refine ⟨((Ret.integrable_conv _ _ hM hr).const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, Ret.integral_conv _ _ hM hr, h1,
    Ret.integral_fourier_gau0, ContinuousLinearMap.adjoint_inner_left, Dk, hTi]
  have h3 : h ^ (-(1 / 2 : ℝ) + d / 4) * (h ^ (d / 4 : ℝ) * (((2 * Real.pi * √h)⁻¹) ^ d)⁻¹) =
      (2 * Real.pi) ^ (d + 1) * h ^ (d / 2 : ℝ) *
        (h ^ (((d : ℝ) - 1) / 2) * (2 * Real.pi)⁻¹) := by
    rw [inv_pow, inv_inv, mul_pow, ← Real.rpow_natCast (√h), Ret.sqrt_rpow hh, pow_succ]
    have e : h ^ (-(1 / 2 : ℝ) + d / 4) * (h ^ (d / 4 : ℝ) * h ^ (d / 2 : ℝ)) =
        h ^ (d / 2 : ℝ) * h ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; ring
    have e2 : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (2 * Real.pi) ^ d * e -
      (2 * Real.pi) ^ d * h ^ (d / 2 : ℝ) * h ^ (((d : ℝ) - 1) / 2) * e2
  have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
  push_cast at h4 ⊢
  linear_combination ⟪pt h x f₁, T (pt h y f₂)⟫_ℂ * h4

end NextOrder.OneTheorem.Upper

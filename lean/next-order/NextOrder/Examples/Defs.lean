module

public import NextOrder.Defs

/-!
# Definitions for Theorem 9.1(b)

The abstract form of the variational problem on the closed orbits: a measure space `Om` with the
functions `om = ω`, `S`, `mu = μ`, and a direction `ψ = V̄`.  With `κ` the restriction of
`liouville g W` to `closedPts W` and `ξ = 1/h`, `Gt` is `∫ ω² 𝖡₂(α_h - tψ/ω) dσ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace NextOrder.Ex

/-- The data of the closed orbits that Theorem 9.1 uses: frequency, action and sign exponent. -/
structure PhaseData {Om : Type*} [MeasurableSpace Om] (κ : Measure Om) (om S mu : Om → ℝ) (s₀ : ℝ) :
    Prop where
  om_meas : Measurable om
  om_pos : ∀ᵐ z ∂κ, 0 < om z
  om_sq : Integrable (fun z => om z ^ 2) κ
  S_meas : Measurable S
  s₀_pos : 0 < s₀
  S_ge : ∀ᵐ z ∂κ, s₀ ≤ S z
  mu_meas : Measurable mu
  mu_val : ∀ z, mu z = 0 ∨ mu z = 1

/-- `∫ ω² 𝖡₂(-ξS/(2π) + μ/2 - tψ/ω) dκ`. -/
def Gt {Om : Type*} [MeasurableSpace Om] (κ : Measure Om) (om S mu ψ : Om → ℝ) (t ξ : ℝ) : ℝ :=
  ∫ z, om z ^ 2 * bern2 (-(ξ * S z) / (2 * Real.pi) + mu z / 2 - t * ψ z / om z) ∂κ

/-- `∑_{k ≥ 1} k⁻¹ ∫ (-1)^{kμ} g(kS) e^{-ikξS} ω ψ dκ`. -/
def Ng {Om : Type*} [MeasurableSpace Om] (κ : Measure Om) (om S mu ψ : Om → ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    ℂ :=
  ∑' k : ℕ, (1 / (k + 1 : ℂ)) * ∫ z, (om z * ψ z : ℂ) *
    (-1) ^ ((k + 1) * (if mu z = 1 then 1 else 0)) * g ((k + 1) * S z) *
      cexp (-(I * ((k + 1) * ξ) * S z)) ∂κ

end NextOrder.Ex

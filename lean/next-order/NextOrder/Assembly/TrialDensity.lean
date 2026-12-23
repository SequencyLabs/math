module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.A1
public import NextOrder.Stub.A5
public import NextOrder.Stub.C1
public import NextOrder.Stub.K1
public import NextOrder.Stub.O3

/-!
# The density of the trial operator (node A18 of ASSEMBLY)

Let `g_η = gOf (kscale κ η)` be the smoothed step function, `g_* = gOf (kscale κ t₀⁻¹)`, and
`r_η = g_η - g_*`.  The transform of `r_η` has compact support and vanishes at `0`.  So
`dens g_η = dens g_* + dens r_η`, where the first term is given by the expansion for short times
(`ShortInput`) and the second one by the density theorem (`DensityInput`):

`h^d dens g_η = ρ + h (n₀V + D₀(r_η)) + o(h)`  in `L²` of the cell,

and `n₀V + D₀(r_η)` is the function `resid`, because the sums over the returns are the smoothed
Bernoulli functions (`Asm.ksum_eq`).

* `Asm.D0_gOf_sub`: `n₀V + D₀(r_η) = resid`;
* `Asm.trial_density`: the density up to `O(h)` for every `x`, up to `o(h)` in `L²`, and its
  gradient.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder

variable {d : ℕ} {W V ρ : Pos d → ℝ}

namespace Asm

variable {Λ B t₀ : ℝ} {κ : ℝ → ℝ}

/-- `x ↦ ⟨e_x, f(H/h) e_x⟩` is differentiable. -/
theorem differentiable_dens {h : ℝ} (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ) :
    Differentiable ℝ (dens h m U χ f) := by
  have h1 : Differentiable ℝ fun x : Pos d => pt h x χ :=
    fun x => (Op.hasFDerivAt_pt hh x χ).differentiableAt
  have h2 : Differentiable ℝ fun x : Pos d => fcal f (hamh h m U) (pt h x χ) :=
    ((fcal f (hamh h m U)).restrictScalars ℝ).differentiable.comp h1
  exact reCLM.differentiable.comp (h1.inner ℂ h2)

/-- The contribution of the closed orbits for `r_η = g_η - g_*`, together with `n₀V`, is `resid`. -/
theorem D0_gOf_sub (hκ : IsKernel κ 1) (hW : IsPotential W) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts W, t₀ ≤ period W z) {η : ℝ} (hη : 0 < η) (h : ℝ) (V : Pos d → ℝ)
    (x : Pos d) : levelDensity W x * V x +
      D0 W (fun ε => gOf (kscale κ η) ε - gOf (kscale κ t₀⁻¹) ε) h V x =
        resid W (kscale κ η) h V x := by
  rw [resid, D0]
  congr 2
  exact indicator_congr fun z hz => (ksum_eq hκ hW ht₀ hτ hη h V hz).2.1

/-- A18.  The density of the trial operator is `h^{-d}(ρ + h e₁)`, `e₁ → resid`. -/
theorem trial_density (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1)
    (_hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) (ht₀ : 0 < t₀)
    (hτ : ∀ z ∈ closedPts (potential ρ), t₀ ≤ period (potential ρ) z)
    (_hV : SmoothPer (latt Λ) V)
    (hD : ∀ f, Band f → DensityInput (.periodic Λ) (potential ρ) C V f)
    (hS : ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V) {η : ℝ} (hη : 0 < η) :
    (∃ A h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x, |h ^ d * dens h C.m
      (fun x => potential ρ x + h * V x) C.χS (gOf (kscale κ η)) x - ρ x| ≤ A * h) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun x => h⁻¹ * (h ^ d * dens h C.m
      (fun x => potential ρ x + h * V x) C.χS (gOf (kscale κ η)) x - ρ x) -
        resid (potential ρ) (kscale κ η) h V x) 2
          (volume.restrict (Geom.cell d (.periodic Λ)))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun x => h ^ d • fderiv ℝ (dens h C.m
      (fun x => potential ρ x + h * V x) C.χS (gOf (kscale κ η))) x - fderiv ℝ ρ x) 2
        (volume.restrict (Geom.cell d (.periodic Λ)))) (𝓝[>] 0) (𝓝 0) := by
  have hP := (hρ.adm hd).toIsPotential
  have k₁ : IsKernel (kscale κ t₀⁻¹) (1 / t₀⁻¹) := hκ.scale (inv_pos.2 ht₀)
  have k₂ : IsKernel (kscale κ η) (1 / η) := hκ.scale hη
  set gs := gOf (kscale κ t₀⁻¹)
  set gη := gOf (kscale κ η)
  set r : ℝ → ℝ := fun ε => gη ε - gs ε with hr
  obtain ⟨hrB, hr0, -⟩ := Op.band_gOf_sub k₁ k₂
  have hDr := hD r hrB
  have c₁ : Continuous gs := k₁.continuous_gOf
  have c₂ : Continuous gη := k₂.continuous_gOf
  -- linearity of the density
  have hlin (h : ℝ) (hh : 0 < h) : dens h C.m (fun x => potential ρ x + h * V x) C.χS gη =
      fun x => dens h C.m (fun x => potential ρ x + h * V x) C.χS gs x +
        dens h C.m (fun x => potential ρ x + h * V x) C.χS r x := by
    funext x
    rw [hr, dens_sub C hh c₂ c₁ x]; ring
  have hpow (h : ℝ) : h ^ d = h * h ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A₁, h₁, hh₁, H₁⟩ := hS.bdd
    obtain ⟨A₂, h₂, hh₂, H₂⟩ := hDr.bdd
    refine ⟨A₁ + A₂, min h₁ h₂, lt_min hh₁ hh₂, fun h hh hle x => ?_⟩
    have e1 := H₁ h hh (hle.trans (min_le_left _ _)) x
    have e2 := H₂ h hh (hle.trans (min_le_right _ _)) x
    rw [hlin h hh]
    set a := dens h C.m (fun x => potential ρ x + h * V x) C.χS gs x
    set b := dens h C.m (fun x => potential ρ x + h * V x) C.χS r x
    calc |h ^ d * (a + b) - ρ x| = |(h ^ d * a - ρ x) + h * (h ^ (d - 1) * b)| := by
          rw [hpow h]; ring_nf
      _ ≤ |h ^ d * a - ρ x| + h * (h ^ (d - 1) * |b|) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (pow_pos hh _)]
      _ ≤ A₁ * h + h * A₂ := by gcongr
      _ = (A₁ + A₂) * h := by ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hS.l2.add hDr.l2) (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
    congr 1
    funext x
    rw [Pi.add_apply, hr0, zero_re, zero_mul, sub_zero, hlin h hh,
      ← D0_gOf_sub hκ hP ht₀ hτ hη h V x]
    simp only
    have : h⁻¹ * h ^ d = h ^ (d - 1) := by rw [hpow h]; field_simp
    linear_combination dens h C.m (fun x => potential ρ x + h * V x) C.χS r x * this
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hS.grad.add hDr.grad) (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
    congr 1
    funext x
    rw [Pi.add_apply, hlin h hh, fderiv_fun_add (differentiable_dens hh _ _ _ _ x)
      (differentiable_dens hh _ _ _ _ x), smul_add]
    abel

end Asm

end NextOrder

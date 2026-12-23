module

public import NextOrder.Defs
public import NextOrder.Dynamics.Nodes
public import NextOrder.Locality.Nodes

/-!
# Potentials of densities: periodicity, bounds, analyticity

* `Geom.Invariant.iteratedFDeriv`, `exists_bound_iteratedFDeriv`: the derivatives of a smooth
  `Λℤ^d`-periodic function are periodic, hence bounded;
* `exists_pos_le_of_periodic`: a continuous positive periodic function has a positive lower bound;
* `RealAnalytic.potential` (C10): the potential of a positive analytic density is analytic.

The other statements on the two classes of densities (C1 to C7: `InClass.adm`, `InClass.mult`,
`gradE_eq`, `InClass.gradE_ne_top`, `InClass.mass_ne_top`, `InClass.slow`, `energyP_eq_gradR`,
`energyB_eq_bulkR`, `energyP_pos`, `memH1Loc_of_contDiff`) are proved in `NextOrder/Dynamics/Nodes`,
`NextOrder/Locality/Link` and `NextOrder/Locality/Scaling`, which this file imports.
-/

set_option autoImplicit false

@[expose] public section

open Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ}

/-! ## Periodic functions -/

/-- The derivatives of a periodic function are periodic. -/
theorem Geom.Invariant.iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : ℝ}
    {f : Pos d → F} (hp : Geom.Invariant f (.periodic Λ)) (n : ℕ) :
    Geom.Invariant (iteratedFDeriv ℝ n f) (.periodic Λ) := by
  intro k x
  rw [← iteratedFDeriv_comp_add_right]
  congr 1; funext y; exact hp k y

/-- All derivatives of a smooth periodic function are bounded. -/
theorem exists_bound_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : ℝ}
    (hΛ : 0 < Λ) {f : Pos d → F} (hf : ContDiff ℝ ∞ f) (hp : Geom.Invariant f (.periodic Λ))
    (n : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
  Dyn.bddAbove_of_periodic hΛ (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    fun k x => by rw [hp.iteratedFDeriv n k x]

/-- A continuous positive periodic function has a positive lower bound. -/
theorem exists_pos_le_of_periodic {Λ : ℝ} (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 < f x) (hp : Geom.Invariant f (.periodic Λ)) : ∃ b, 0 < b ∧ ∀ x, b ≤ f x := by
  obtain ⟨B, hB⟩ := Dyn.bddAbove_of_periodic hΛ (hf.inv₀ fun x => (h0 x).ne')
    fun k x => by simp only [Pi.inv_apply, hp k x]
  have hB0 : 0 < B := (inv_pos.2 (h0 0)).trans_le (hB 0)
  exact ⟨B⁻¹, inv_pos.2 hB0, fun x => inv_le_of_inv_le₀ (h0 x) (hB x)⟩

/-- `SmoothPer` for the lattice `Λℤ^d` in the words of the statement file. -/
theorem SmoothPer.invariant {Λ : ℝ} {V : Pos d → ℝ} (hV : SmoothPer (latt Λ) V) :
    Geom.Invariant V (.periodic Λ) := fun k x => hV.per k x

/-! ## Analytic densities -/

/-- C10.  The potential of a positive real analytic density is real analytic. -/
theorem RealAnalytic.potential (h : RealAnalytic ρ) (h0 : ∀ x, 0 < ρ x) :
    AnalyticOnNhd ℝ (NextOrder.potential ρ) univ := by
  intro x hx
  have hL := Dyn.L0_pos d
  have hpos : ∀ x, 0 < ρ x / L0 d := fun x => div_pos (h0 x) hL
  have e : NextOrder.potential ρ =
      fun x => Real.exp (Real.log (ρ x / L0 d) * (2 / d : ℝ)) := by
    funext x
    exact Real.rpow_def_of_pos (hpos x) _
  rw [e]
  have h1 : AnalyticAt ℝ (fun x => ρ x / L0 d) x := (h x hx).div_const
  have h2 : AnalyticAt ℝ (fun x => Real.log (ρ x / L0 d)) x :=
    AnalyticAt.comp (f := fun x => ρ x / L0 d) (analyticAt_log (hpos x)) h1
  exact (h2.mul analyticAt_const).rexp'

end NextOrder

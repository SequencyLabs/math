module

public import NextOrder.Locality.LocGrad
public import NextOrder.Locality.Glue

/-!
# The whole space is the trivial lattice
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Whole

/-- The trivial lattice.  With the cell `univ` it describes the whole space. -/
abbrev triv (d : ℕ) : PUnit →+ Pos d := 0

theorem orbit_triv {ι : Type} (g : ι → L2 d) : orbit (triv d) g = g ∘ Prod.snd := by
  funext ⟨a, n⟩
  simp [orbit, shift_zero]

theorem isBessel_orbit_triv {ι : Type} {g : ι → L2 d} :
    IsBessel (orbit (triv d) g) ↔ IsBessel g := by
  rw [orbit_triv]
  exact isBessel_comp_equiv (Equiv.punitProd ι)

theorem tsum_orbit_triv {ι : Type} (g : ι → L2 d) (x : Pos d) :
    ∑' p, ‖orbit (triv d) g p x‖ₑ ^ 2 = ∑' n, ‖g n x‖ₑ ^ 2 := by
  rw [orbit_triv]
  exact (Equiv.punitProd ι).tsum_eq fun n => ‖g n x‖ₑ ^ 2

/-- For the trivial lattice `latInf` is the functional `T` of the first project. -/
theorem latInf_triv {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) : latInf (triv d) ρ = kineticInf 1 ρ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ hγ => ?_
    obtain ⟨g, h1, h2, h3⟩ := hγ.exists_scalar_bessel le_rfl hρ
    refine (latInf_le (isBessel_orbit_triv.2 h1) ?_).trans_eq (by simpa using h3)
    filter_upwards [h2] with x hx
    rw [tsum_orbit_triv, hx]; simp
  · refine le_iInf fun g => le_iInf fun h1 => le_iInf fun h2 => ?_
    obtain ⟨γ, h3, h4⟩ := exists_admissible_of_scalar_bessel (q := 1) le_rfl
      (isBessel_orbit_triv.1 h1) hρ (h2.mono fun x hx => by rw [← tsum_orbit_triv, hx]; simp)
    refine (iInf₂_le γ h3).trans_eq (by simpa using h4)

theorem bulkOn_univ (ρ : Pos d → ℝ) : bulkOn univ ρ = bulk 1 ρ := by
  rw [bulkOn, bulk_one, Measure.restrict_univ]

theorem lintegral_sqrt_sq {ρ : Pos d → ℝ} (h0 : ∀ᵐ x, 0 ≤ ρ x) (Q : Set (Pos d)) :
    ∫⁻ x in Q, ‖√(ρ x)‖ₑ ^ 2 = ∫⁻ x in Q, ENNReal.ofReal (ρ x) := by
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h0] with x hx
  rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

theorem isLatDensity_triv {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) :
    IsLatDensity (triv d) univ ρ ∧ gradOn univ ρ = gradCost ρ := by
  obtain ⟨G, hG⟩ := hρ.sqrt_memH1
  have e : gradOn univ ρ = gradCost ρ := by
    rw [gradOn_eq hG.loc, gradCost, dirichlet_eq hG]; simp
  refine ⟨⟨hρ.nonneg, fun a => by simp, e ▸ hρ.gradCost_lt_top.ne, ?_⟩, e⟩
  rw [Measure.restrict_univ]; exact hρ.mass_lt_top.ne

theorem isH1Density_of_triv {ρ : Pos d → ℝ} (h : IsLatDensity (triv d) univ ρ) : IsH1Density ρ := by
  obtain ⟨G, hG⟩ := exists_grad_of_gradOn h.grad
  refine ⟨h.nonneg, G, hG.glob ?_ ?_⟩
  · have := lintegral_sqrt_sq h.nonneg univ
    rw [Measure.restrict_univ] at this
    rw [this]; simpa using h.mass
  · have := h.grad
    rw [gradOn_eq hG] at this
    simpa using this

theorem excOn_triv {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) : excOn (triv d) univ ρ = exc ρ := by
  rw [excOn, latInf_triv hρ, bulkOn_univ, exc]

theorem TwoSidedWith.triv {C : ℝ≥0} (h : TwoSidedWith d C) : TwoSidedOn (triv d) univ C :=
  fun ρ hρ => by
    have h1 := isH1Density_of_triv hρ
    rw [latInf_triv h1, bulkOn_univ, excOn_triv h1, (isLatDensity_triv h1).2]
    exact h ρ h1

end Whole

end NextOrder.Loc

module

public import NextOrder.Locality.StatementLink
public import NextOrder.Locality.Smooth
public import NextOrder.Sphere.Main

/-!
# Locality, the two-sided bound per cell, finite energies, constant densities

The propositions `Locality` (Theorem 3.3), `PerCellBound` (Lemma 6.2), `ConstantDensity` and
`FiniteEnergies` of the statement file.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder

open Loc in
/-- There is a density with `P(ρ) > 0`, so a constant in the two-sided bound is not negative. -/
theorem TwoSidedWith.nonneg {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (h : NextOrder.TwoSidedWith d C) :
    0 ≤ C := by
  have h1 := h _ (Sphere.isH1Density_mul hd zero_le_one)
  have h2 : 0 < energyP .whole fun x => 1 * Sphere.rhoInf d x := by
    change 0 < (gradCost _).toReal
    rw [Sphere.gradCost_mul hd one_pos]; positivity
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) h2

namespace Loc

variable {d : ℕ}

/-- The constant of the statement file is a constant in the sense of `Loc.TwoSidedWith`. -/
theorem twoSidedWith_of (hd : 2 ≤ d) {C : ℝ} (h : NextOrder.TwoSidedWith d C) :
    TwoSidedWith d ⟨C, h.nonneg hd⟩ := fun ρ hρ => by
  obtain ⟨C', hC'⟩ := exists_twoSidedWith hd
  obtain ⟨h1, h2, -⟩ := hC' ρ hρ
  exact ⟨h1, h2, h ρ hρ⟩

theorem of_twoSidedWith {C : ℝ≥0} (h : TwoSidedWith d C) : NextOrder.TwoSidedWith d C :=
  fun ρ hρ => (h ρ hρ).2.2

theorem tailE_eq {R : ℝ} {ρ : Pos d → ℝ} (h : ∃ G, IsLocWeakGradient (fun x => √(ρ x)) G) :
    tailE R ρ = tailOn univ R ρ := by
  obtain ⟨G, hG⟩ := h
  rw [tailE, dirichletOn_sqrt, gradOn_eq hG, tailOn_eq hG, univ_inter]

theorem tailE_toReal {R : ℝ} {ρ : Pos d → ℝ} (h : IsH1Density ρ) :
    (tailE R ρ).toReal = tail R ρ := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  rw [tailE_eq ⟨G, hG.loc⟩, tail]

/-- A function that is in `L²` on compact sets has finite integrals over bounded sets. -/
theorem setLIntegral_sq_ne_top {F : Type*} [NormedAddCommGroup F] {f : Pos d → F}
    (h : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) {Q : Set (Pos d)}
    (hQ : Bornology.IsBounded Q) : ∫⁻ x in Q, ‖f x‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨r, hr⟩ := hQ.subset_closedBall 0
  exact ne_top_of_le_ne_top (lintegral_sq_ne_top (h _ (isCompact_closedBall _ r)))
    (lintegral_mono_set hr)

/-- The densities of Lemma 6.2 belong to the class `IsLatDensity`. -/
theorem isLatDensity_of {Λ : ℝ} {ρ : Pos d → ℝ} (hp : Geom.Invariant ρ (.periodic Λ))
    (h0 : ∀ᵐ x, 0 ≤ ρ x) (h1 : MemH1Loc fun x => √(ρ x)) :
    IsLatDensity (latt Λ) (Geom.cell d (.periodic Λ)) ρ := by
  obtain ⟨G, hG⟩ := h1
  have hG' := isLocalWeakGradient_iff.1 hG
  have hb := isBounded_geomCell (d := d) Λ
  refine ⟨h0, fun a => .of_forall fun x => hp a x, ?_, ?_⟩
  · rw [gradOn_eq hG']
    exact (ENNReal.sum_lt_top.2 fun j _ =>
      lt_top_iff_ne_top.2 (setLIntegral_sq_ne_top (hG.memLp_grad j) hb)).ne
  · rw [← lintegral_sqrt_sq h0]
    exact setLIntegral_sq_ne_top hG.memLp hb

/-- The three energies per cell in terms of families of orbitals. -/
theorem periodic_energies {Λ : ℝ} (hΛ : 0 < Λ) {ρ : Pos d → ℝ}
    (hρ : IsLatDensity (latt Λ) (Geom.cell d (.periodic Λ)) ρ) :
    kineticE (.periodic Λ) ρ = latInf (latt Λ) ρ ∧ bulkE (.periodic Λ) ρ = bulkOn (cell d Λ) ρ ∧
      gradE (.periodic Λ) ρ = gradOn (cell d Λ) ρ :=
  ⟨kineticE_periodic_eq hΛ hρ, bulkOn_change (isTiling_geomCell hΛ) (isTiling_latt hΛ) hρ.periodic,
    (dirichletOn_sqrt _ ρ).trans
      (gradOn_change (isTiling_geomCell hΛ) (isTiling_latt hΛ) hρ.periodic)⟩

theorem excess_periodic {Λ : ℝ} (hΛ : 0 < Λ) {ρ : Pos d → ℝ}
    (hρ : IsLatDensity (latt Λ) (Geom.cell d (.periodic Λ)) ρ) :
    excess (.periodic Λ) ρ = excOn (latt Λ) (cell d Λ) ρ := by
  obtain ⟨h1, h2, -⟩ := periodic_energies hΛ hρ
  rw [excess, energyT, energyB, h1, h2, excOn]

theorem memH1Loc_sqrt {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) :
    MemH1Loc fun x => √(ρ x) :=
  ⟨_, isLocalWeakGradient_iff.2 (isLocWeakGradient_of_contDiff (contDiff_sqrt hρ h0))⟩

end Loc

open Loc

/-- **Theorem 3.3 (locality)** of the paper. -/
theorem locality : Locality := fun d hd C hC R ρ ρ' hR hρ hρ' heq N hN => by
  rw [tailE_toReal hρ, tailE_toReal hρ']
  exact Loc.locality (twoSidedWith_of hd hC) hρ hρ' hR heq hN

/-- **Lemma 6.2** of the paper: the two-sided bound per cell, with the constant of the whole space.
-/
theorem perCellBound : PerCellBound := fun d hd C hC Λ ρ hΛ hp h0 h1 => by
  have hρ := isLatDensity_of hp h0 h1
  obtain ⟨e1, e2, e3⟩ := periodic_energies hΛ hρ
  have hρ' := hρ.change (isTiling_geomCell hΛ) (isTiling_latt hΛ)
  obtain ⟨h2, h3, h4⟩ := twoSidedOn_latt (by omega) (twoSidedWith_of hd hC) hΛ ρ hρ'
  refine ⟨⟨e1 ▸ h2, e2 ▸ h3, e3 ▸ hρ'.grad⟩, ?_⟩
  rw [excess_periodic hΛ hρ, energyP, e3]
  exact h4

/-- The energies are finite for all densities of the paper. -/
theorem finiteEnergies : FiniteEnergies := fun d hd => by
  have whole : ∀ ρ : Pos d → ℝ, IsH1Density ρ → Finite3 .whole ρ := fun ρ hρ => by
    obtain ⟨C, hC⟩ := exists_twoSidedWith hd
    exact ⟨(hC ρ hρ).1, (hC ρ hρ).2.1, hρ.gradCost_lt_top.ne⟩
  refine ⟨whole, fun g ρ hρ => ?_⟩
  cases g with
  | whole => exact whole ρ ⟨.of_forall fun x => (hρ.pos x).le, hρ.geom.2⟩
  | periodic Λ =>
    obtain ⟨C, hC⟩ := exists_twoSidedWith hd
    exact (perCellBound d hd C (of_twoSidedWith hC) Λ ρ hρ.geom.1 hρ.geom.2
      (.of_forall fun x => (hρ.pos x).le) (memH1Loc_sqrt hρ.smooth hρ.pos)).1

/-- Constant densities: `P = 0` and `T = B`. -/
theorem constantDensity : ConstantDensity := fun d hd Λ c hΛ hc => by
  obtain ⟨C, hC⟩ := exists_twoSidedWith hd
  have h1 := memH1Loc_sqrt (d := d) (ρ := fun _ => c) contDiff_const fun _ => hc
  obtain ⟨h2, h3⟩ := perCellBound d hd C (of_twoSidedWith hC) Λ (fun _ => c) hΛ
    (fun _ _ => rfl) (.of_forall fun _ => hc.le) h1
  have h4 : energyP (.periodic Λ) (fun _ : Pos d => c) = 0 := by
    have : IsLocWeakGradient (fun _ : Pos d => √c) (pd fun _ => √c) :=
      isLocWeakGradient_of_contDiff contDiff_const
    rw [energyP, gradE, dirichletOn_sqrt, gradOn_eq this]
    simp [pd]
  refine ⟨h2, h4, ?_⟩
  rw [h4, mul_zero, excess] at h3
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

end NextOrder

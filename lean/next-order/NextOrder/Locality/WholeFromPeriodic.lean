module

public import NextOrder.Locality.PeriodicApprox
public import NextOrder.Locality.Headlines

/-!
# Proposition 7.1 and Step 1 of Section 7 for the energies of the statement file

* `localityPeriodic`: Proposition 7.1.
* `exists_periodic_densities`: a density `ρ` of the class `InClass .whole` is approximated by
  densities `σ_R` of the class `InClass (.periodic (8R))` with (7.1), (7.2) and `P(σ_R) → P(ρ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ}

open Loc

/-- `tail_R^per(ρ)`: the integral of `|∇√ρ|² + R⁻² ρ` over the points `x` of the cell `[-Λ/2,Λ/2)^d`
with `|x| > R/2`, in `[0,∞]`. -/
def tailPerE (Λ R : ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  dirichletOn (cell d Λ ∩ {x : Pos d | R / 2 < ‖x‖}) (fun x => √(ρ x)) +
    ∫⁻ x in cell d Λ ∩ {x : Pos d | R / 2 < ‖x‖}, ENNReal.ofReal (ρ x / R ^ 2)

theorem tailPerE_eq {Λ R : ℝ} {ρ : Pos d → ℝ} (h : MemH1Loc fun x => √(ρ x)) :
    tailPerE Λ R ρ = tailOn (cell d Λ) R ρ := by
  obtain ⟨G, hG⟩ := h
  have hG' := isLocalWeakGradient_iff.1 hG
  rw [tailPerE, dirichletOn_sqrt, gradOn_eq hG', tailOn_eq hG']

/-- **Proposition 7.1** of the paper.  `ρ'` is `Λℤ^d`-periodic, `Λ ≥ 4R`, `ρ` is a density on `ℝ^d`,
and they agree for `|x| < 2R`. -/
theorem locality_periodic_cell (hd : 2 ≤ d) {C : ℝ} (hC : NextOrder.TwoSidedWith d C) {R Λ : ℝ}
    (hR : 0 < R) (hΛ : 4 * R ≤ Λ) {ρ ρ' : Pos d → ℝ} (hρ : IsH1Density ρ)
    (hp : Geom.Invariant ρ' (.periodic Λ)) (h0 : ∀ᵐ x, 0 ≤ ρ' x)
    (h1 : MemH1Loc fun x => √(ρ' x)) (heq : ∀ᵐ x, ‖x‖ < 2 * R → ρ' x = ρ x) {N : ℝ} (hN : 0 < N) :
    1 / N * |excess (.periodic Λ) (mult N ρ') - excess .whole (mult N ρ)| ≤
      (8 * C + 5 / 2) * ((tailPerE Λ R ρ').toReal + (tailE R ρ).toReal) := by
  have hΛ0 : 0 < Λ := by linarith
  have hρ' := isLatDensity_of hp h0 h1
  have h2 : excess (.periodic Λ) (mult N ρ') =
      excOn (latt Λ) (cell d Λ) (fun x => N * ρ' x) := excess_periodic hΛ0 (hρ'.const_mul hN)
  rw [h2, tailPerE_eq h1, tailE_toReal hρ]
  exact locality_periodic (by omega) (twoSidedWith_of hd hC) hR hΛ hρ
    (hρ'.change (isTiling_geomCell hΛ0) (isTiling_latt hΛ0)) heq hN

theorem tailPerCell_eq (Λ R : ℝ) (ρ : Pos d → ℝ) : tailPerCell Λ R ρ = tailPerE Λ R ρ := by
  have : {x : Pos d | (∀ i, -Λ / 2 ≤ x i ∧ x i < Λ / 2) ∧ R / 2 < ‖x‖} =
      cell d Λ ∩ {x : Pos d | R / 2 < ‖x‖} := by
    ext x; simp [cell]
  rw [tailPerCell, tailPerE, this]

/-- **Proposition 7.1** in the form of the statement file. -/
theorem localityPeriodic : LocalityPeriodic := by
  intro d hd C hC R Λ hR hΛ ρ ρ' hρ hp h0 h1 heq N hN
  rw [tailPerCell_eq]
  exact locality_periodic_cell hd hC hR hΛ hρ hp h0 h1 heq hN

/-- The class of the paper: bounded smooth `ρ > 0` with `√ρ ∈ H¹`. -/
theorem InClass.isH1Density {ρ : Pos d → ℝ} (h : InClass .whole ρ) : IsH1Density ρ :=
  ⟨.of_forall fun x => (h.pos x).le, h.geom.2⟩

/-- **Section 7, Step 1.**  For `ρ` in the class of the whole space there are smooth, positive
densities `σ_R`, `R ≥ 1`, with period `8R`, bounded uniformly in `R`, equal to `ρ` for `|x| ≤ 2R`,
such that

* (7.1): `∫_{cell, |x|>r} |∇√σ_R|² ≤ 2 ∫_{|x|>r} |∇√ρ|² + E R⁻²` for all `r`, `E` independent of
  `R`, `r`;
* `P(σ_R) → P(ρ)`;
* (7.2): `sup_{N>0} (1/N) |ℰ(Nσ_R) - ℰ(Nρ)| → 0`. -/
theorem exists_periodic_densities (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : InClass .whole ρ) :
    ∃ σ : ℝ → Pos d → ℝ,
      (∀ R ≥ 1, InClass (.periodic (8 * R)) (σ R) ∧ ∀ x, ‖x‖ ≤ 2 * R → σ R x = ρ x) ∧
      (∃ M : ℝ, ∀ R ≥ 1, ∀ x, σ R x ≤ M) ∧
      (∃ E : ℝ, ∀ R ≥ 1, ∀ r : ℝ,
        dirichletOn (cell d (8 * R) ∩ {x | r < ‖x‖}) (fun x => √(σ R x)) ≤
          2 * dirichletOn {x : Pos d | r < ‖x‖} (fun x => √(ρ x)) + ENNReal.ofReal (E / R ^ 2)) ∧
      Tendsto (fun R => energyP (.periodic (8 * R)) (σ R)) atTop (𝓝 (energyP .whole ρ)) ∧
      ∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ N : ℝ, 0 < N →
        1 / N * |excess (.periodic (8 * R)) (mult N (σ R)) - excess .whole (mult N ρ)| ≤ ε := by
  obtain ⟨M, hM⟩ := hρ.geom.1
  have hH := hρ.isH1Density
  obtain ⟨u, h1, ⟨E, h2⟩, h3, h4⟩ := exists_periodic_approx hρ.smooth hρ.pos hM hH
  have cls : ∀ R ≥ 1, InClass (.periodic (8 * R)) fun x => u R x ^ 2 := fun R hR => by
    obtain ⟨a1, a2, -, a4, -⟩ := h1 R hR
    refine ⟨a1.pow 2, fun x => pow_pos (a2 x) 2, by linarith, fun k x => ?_⟩
    simp only [latticeVec_eq, a4]
  have lat : ∀ R ≥ 1, IsLatDensity (latt (8 * R)) (Geom.cell d (.periodic (8 * R)))
      fun x => u R x ^ 2 := fun R hR =>
    isLatDensity_of (cls R hR).geom.2 (.of_forall fun x => sq_nonneg _)
      (memH1Loc_sqrt (cls R hR).smooth (cls R hR).pos)
  have lat' : ∀ R ≥ 1, IsLatDensity (latt (8 * R)) (cell d (8 * R)) fun x => u R x ^ 2 :=
    fun R hR => (lat R hR).change (isTiling_geomCell (by linarith)) (isTiling_latt (by linarith))
  refine ⟨fun R x => u R x ^ 2, fun R hR => ⟨cls R hR, (h1 R hR).2.2.2.2⟩,
    ⟨max M 1, fun R hR => (h1 R hR).2.2.1⟩, ⟨E, fun R hR r => ?_⟩, ?_, fun ε hε => ?_⟩
  · have e1 : ∀ S : Set (Pos d), dirichletOn S (fun x => √(ρ x)) =
        ∫⁻ x in S, ENNReal.ofReal (gradSq (fun y => √(ρ y)) x) := fun S => by
      have h5 : ρ = fun x => √(ρ x) ^ 2 := funext fun x => (Real.sq_sqrt (hρ.pos x).le).symm
      rw [dirichletOn_sqrt]
      conv_lhs => rw [h5]
      exact gradOn_sq (contDiff_sqrt hρ.smooth hρ.pos) fun x => Real.sqrt_nonneg _
    rw [e1, dirichletOn_sqrt, gradOn_sq (h1 R hR).1 fun x => ((h1 R hR).2.1 x).le]
    exact h2 R hR r
  · refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [energyP, (periodic_energies (by linarith) (lat R hR)).2.2]
  · obtain ⟨R₀, hR₀⟩ := approx_exc hd hH lat' (fun R hR => (h1 R hR).2.2.2.2) h3 ε hε
    refine ⟨max R₀ 1, le_max_right _ _, fun R hR N hN => ?_⟩
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have e2 : excess (.periodic (8 * R)) (mult N fun x => u R x ^ 2) =
        excOn (latt (8 * R)) (cell d (8 * R)) (fun x => N * u R x ^ 2) :=
      excess_periodic (by linarith) ((lat R hR1).const_mul hN)
    rw [e2]
    exact hR₀ R ((le_max_left _ _).trans hR) N hN

end NextOrder

module

public import NextOrder.Det.Definitions
public import NextOrder.IntegerParticles
public import NextOrder.Results.Main
public import Kinetic.Sanity.Orbitals

/-!
# Slater determinants: what follows at once from `T ≤ T_S`

A Slater determinant of `n` orthonormal orbitals with density `ρ` is the special case of a density
matrix that is a projection.  So its kinetic energy is at least `T(ρ)`, and every lower bound of the
paper for `T` holds for determinants.  Here the particle number `n` is an integer and
`ρ_N`, `N = n / ∫ ρ`, has mass `n`.

* `kineticE_le_orbitals`: `T(ρ) ≤ ∑ ∫ |∇u_i|²`;
* `determinants_above`: if `c < limsup_N ℰ(ρ_N)/P(ρ_N)`, then for infinitely many `n` **every**
  determinant with density `ρ_N` has kinetic energy above `B(ρ_N) + c P(ρ_N)`;
* `determinants_of_wrong`: if the expected term is wrong for `T` and the actions are bounded from
  below, it is wrong for determinants;
* `determinants_expectedTermFails`: Theorem 1.1 for determinants.

The definitions `IsDeterminant` and `DeterminantsFail` are in the statement file
`NextOrder/Det/Definitions.lean`.

These statements speak about every determinant with the given density.  That there is one is
Harriman's theorem; it is proved in `NextOrder/Det/Harriman.lean`, and for the densities `ρ_N` in
`particleNumbers` (`NextOrder/Det/Basic.lean`).  That there is one with finite energy, and the same
statements for the infimum `T_S`, are in `NextOrder/Det/Whole.lean`.  The opposite estimate, a
determinant with energy `T(ρ_N) + o(N^{1-2/d})`, is proved for a class of densities in
`NextOrder/OneTheorem/` (`OneTheorem.mainUpperBound`, `OneTheorem.OrbitalsExist`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ}

/-- `T(ρ) ≤ ∑ ∫ |∇u_i|²` for every determinant with density `ρ`. -/
theorem kineticE_le_orbitals {n : ℕ} {u : Fin n → OneBody d 1} (hu : IsDeterminant u ρ)
    (h0 : ∀ᵐ x, 0 ≤ ρ x) (hm : AEMeasurable ρ) :
    kineticE .whole ρ ≤ ∑ i, dirichlet (u i) := by
  have hs : Summable fun _ : Fin n => (1 : ℝ) := Summable.of_finite
  have hA : Kinetic.Admissible (Kinetic.orbitalOperator (fun _ => (1 : ℝ)) u) ρ := by
    refine (Kinetic.admissible_orbitalOperator_iff (fun _ => zero_le_one) (fun _ => le_rfl) hs
      hu.1 h0 hm).2 ?_
    filter_upwards [hu.2] with x hx
    rw [← hx]
    simpa only [one_mul] using hasSum_fintype fun i => ‖u i x‖ ^ 2
  change Kinetic.kineticInf 1 ρ ≤ _
  refine (iInf₂_le (Kinetic.orbitalOperator (fun _ => (1 : ℝ)) u) hA).trans_eq ?_
  rw [Kinetic.kinetic_orbitalOperator (fun _ => zero_le_one) hs hu.1, tsum_fintype]
  simp

/-- If `0 ≤ c < limsup_N ℰ(ρ_N)/P(ρ_N)`, then for infinitely many particle numbers `n` every
determinant with density `ρ_N`, `N = n/M`, `M = ∫ ρ`, has kinetic energy above
`B(ρ_N) + c P(ρ_N)`.  (For another `M > 0` there is no determinant with this density, and the
statement is true but empty.) -/
theorem determinants_above (hd : 2 ≤ d) (hρ : InClass .whole ρ) {M c : ℝ} (hM : 0 < M)
    (hc0 : 0 ≤ c) (hc : (c : EReal) < limsupRatio .whole ρ) :
    ∃ᶠ n : ℕ in atTop, ∀ u : Fin n → OneBody d 1, IsDeterminant u (slow ρ (n / M)) →
      ENNReal.ofReal (energyB .whole (slow ρ (n / M)) + c * energyP .whole (slow ρ (n / M))) <
        ∑ i, dirichlet (u i) := by
  rw [← integer_limsup hd hρ hM] at hc
  have h1 := frequently_lt_of_lt_limsup (by isBoundedDefault) hc
  refine (h1.and_eventually (eventually_ge_atTop 1)).mono fun n hn u hu => ?_
  have hN : 0 < (n : ℝ) / M := div_pos (by exact_mod_cast hn.2) hM
  have hs : InClass .whole (slow ρ (n / M)) := hρ.slow (by lia) hN
  have hP := energyP_pos hs (hs.exists_ne (by lia))
  have h2 : c < ratio .whole ρ (n / M) := EReal.coe_lt_coe_iff.1 hn.1
  have h3 : c < excess .whole (slow ρ (n / M)) / energyP .whole (slow ρ (n / M)) := h2
  rw [lt_div_iff₀ hP, excess] at h3
  have hB : 0 ≤ energyB .whole (slow ρ (n / M)) := ENNReal.toReal_nonneg
  have h4 : energyB .whole (slow ρ (n / M)) + c * energyP .whole (slow ρ (n / M)) <
      (kineticE .whole (slow ρ (n / M))).toReal := by
    change _ < energyT .whole (slow ρ (n / M)); linarith
  have h5 : kineticE .whole (slow ρ (n / M)) ≠ ⊤ := fun h => by
    rw [h, ENNReal.toReal_top] at h4
    have := mul_nonneg hc0 hP.le
    linarith
  exact ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h5).2 h4).trans_le
    (kineticE_le_orbitals hu (.of_forall fun x => (hs.pos x).le)
      hs.smooth.continuous.aemeasurable)

/-- If `limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`, then the expected term fails for determinants. -/
theorem determinantsFail_of_limsup (hd : 2 ≤ d) (hρ : InClass .whole ρ)
    (h : ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole ρ) : DeterminantsFail ρ := by
  obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hc1 : expectedCoeff d < c := EReal.coe_lt_coe_iff.1 hc
  have hM : 0 < ∫ x, ρ x := by simpa [Geom.cell] using hρ.integral_pos.2
  have h0 : 0 ≤ expectedCoeff d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by positivity)
  exact ⟨c, hc1, determinants_above hd hρ hM (h0.trans hc1.le) hc'⟩

/-- If the actions of the closed orbits are bounded from below and the expected term is wrong for
`T`, then it is wrong for determinants. -/
theorem determinants_of_wrong (hd : 2 ≤ d) (hρ : InClass .whole ρ)
    (hg : ActionGap .whole (potential ρ)) (h : ¬ ExpectedTerm .whole ρ) : DeterminantsFail ρ :=
  determinantsFail_of_limsup hd hρ (((criterion d hd .whole ρ hρ).2.2.2 hg).2 h)

/-- **Theorem 1.1 for determinants.**  For every `d ≥ 2` the expected term is wrong for Slater
determinants with the density `(1+|x|²)^{-d}`, and with some smooth, strictly positive density with
Gaussian decay. -/
theorem determinants_expectedTermFails (hd : 2 ≤ d) :
    DeterminantsFail (powerDensity d d) ∧
      ∃ ρ : Pos d → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ GaussianDecay ρ ∧ DeterminantsFail ρ := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨determinantsFail_of_limsup hd (inClass_power hd (by linarith))
    (expectedTermFails d hd).1.2, ?_⟩
  obtain ⟨R, hR, h⟩ := (gaussianCounterexample d hd).1
  obtain ⟨h3, h4, -, h5⟩ := cutDensityDecay d hd R hR
  refine ⟨_, h3, h4, h5, determinantsFail_of_limsup hd (inClass_cutFishEye hd hR) ?_⟩
  rw [Loc.limsupRatio_whole_eq (by lia)]
  exact h R le_rfl

end NextOrder

module

public import NextOrder.Det.Periodic.Main
public import NextOrder.PeriodicExample

/-!
# The theorems of the paper for determinants with periodic densities

`detPeriodicTargets : DetPeriodicTargets`.  By `periodicEquality` the energies `T_S` and `T` per
cell are equal, so every statement about `T` for periodic densities is one about `T_S`:

* `energyTDet_periodic`, `semiTDet_periodic`, `ratioDet_periodic`: the energies, for every `ρ`;
* `expectedTermDet_periodic`, `limitPointsDet_periodic`, `limsupRatioDet_periodic`: the statements
  about `N → ∞`, for every `ρ`;
* the expansion, the limit points, the criterion, generic densities, and densities for which the
  expected term is wrong: from `expansion`, `expansionInN`, `limitPointsBounds`, `onePhase`,
  `criterion`, `criterionConsequences`, `genericPeriodic`, `exists_periodic_expectedTerm_fails`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder

variable {d : ℕ} {Λ : ℝ} {ρ : Pos d → ℝ}

/-! ## The limits -/

/-- In the periodic case `N → ∞` through all real numbers. -/
theorem detAtTop_periodic (Λ : ℝ) (ρ : Pos d → ℝ) : detAtTop (.periodic Λ) ρ = atTop := by
  have : {N : ℝ | (slowGeom d (.periodic Λ) N).IntegerMass (slow ρ N)} = univ :=
    eq_univ_of_forall fun _ => trivial
  rw [detAtTop, this, principal_univ, inf_top_eq]

/-- In the periodic case `h ↓ 0` through all positive numbers. -/
theorem detNhdsZero_periodic (Λ : ℝ) (ρ : Pos d → ℝ) : detNhdsZero (.periodic Λ) ρ = 𝓝[>] 0 := by
  have : {h : ℝ | (Geom.periodic Λ).IntegerMass (mult (h ^ d)⁻¹ ρ)} = univ :=
    eq_univ_of_forall fun _ => trivial
  rw [detNhdsZero, this, principal_univ, inf_top_eq]

/-! ## The energies, for every `ρ` -/

theorem energyTDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    energyTDet (.periodic Λ) ρ = energyT (.periodic Λ) ρ := by
  rw [energyTDet, energyT, periodicEquality d hd Λ hΛ ρ]

/-- `T_{S,h}(ρ) = T_h(ρ)` for every `h`. -/
theorem semiTDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (h : ℝ) (ρ : Pos d → ℝ) :
    semiTDet (.periodic Λ) h ρ = semiT (.periodic Λ) h ρ := by
  rw [semiTDet, semiT, energyTDet_periodic hd hΛ]

/-- `T_S(ρ_N) = T(ρ_N)` per cell of `ρ_N`, for every `N > 0`. -/
theorem energyTDet_slow (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    energyTDet (slowGeom d (.periodic Λ) N) (slow ρ N) =
      energyT (slowGeom d (.periodic Λ) N) (slow ρ N) :=
  energyTDet_periodic hd (mul_pos (Real.rpow_pos_of_pos hN _) hΛ) _

theorem ratioDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    ratioDet (.periodic Λ) ρ N = ratio (.periodic Λ) ρ N := by
  rw [ratioDet, ratio, excess, energyTDet_slow hd hΛ ρ hN]

theorem ratioDet_eventuallyEq (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    ratioDet (.periodic Λ) ρ =ᶠ[atTop] ratio (.periodic Λ) ρ :=
  (eventually_gt_atTop 0).mono fun _ hN => ratioDet_periodic hd hΛ ρ hN

/-! ## The statements about `N → ∞`, for every `ρ` -/

/-- The expected term is right for determinants if and only if it is right for mixed states. -/
theorem expectedTermDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    ExpectedTermDet (.periodic Λ) ρ ↔ ExpectedTerm (.periodic Λ) ρ := by
  rw [ExpectedTermDet, ExpectedTerm, detAtTop_periodic]
  refine isLittleO_congr ((eventually_gt_atTop 0).mono fun N hN => ?_) .rfl
  simp only [energyTDet_slow hd hΛ ρ hN]

theorem limitPointsDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    LimitPointsDet (.periodic Λ) ρ = LimitPoints (.periodic Λ) ρ := by
  ext L
  simp only [LimitPointsDet, LimitPoints, detAtTop_periodic, mem_ofPred_eq, MapClusterPt,
    map_congr (ratioDet_eventuallyEq hd hΛ ρ)]

theorem limsupRatioDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    limsupRatioDet (.periodic Λ) ρ = limsupRatio (.periodic Λ) ρ := by
  rw [limsupRatioDet, limsupRatio, detAtTop_periodic]
  exact limsup_congr ((ratioDet_eventuallyEq hd hΛ ρ).mono fun N hN => by rw [hN])

/-! ## The theorems of the paper -/

/-- **The expansion for determinants.** -/
theorem periodicExpansionDet : PeriodicExpansionDet := fun d hd Λ ρ hρ => by
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 < Λ := hρ.geom.1
  obtain ⟨-, f1, e1, -⟩ := expansion d hd (.periodic Λ) ρ hρ
  obtain ⟨-, f2, e2, -⟩ := expansionInN d hd (.periodic Λ) ρ hρ
  refine ⟨fun h hh => ?_, fun N hN => ?_, ?_, ?_⟩
  · rw [periodicEquality d hd1 Λ hΛ]; exact (f1 h hh).1
  · exact (periodicEquality d hd1 _ (mul_pos (Real.rpow_pos_of_pos hN _) hΛ) _).trans_ne (f2 N hN).1
  · rw [ExpansionDet, detNhdsZero_periodic]
    simpa only [semiTDet_periodic hd1 hΛ] using e1
  · rw [ExpansionDetInN, detAtTop_periodic]
    refine e2.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_) .rfl
    simp only [energyTDet_slow hd1 hΛ ρ hN]

/-- **The limit points for determinants.** -/
theorem periodicLimitPointsDet : PeriodicLimitPointsDet := fun d hd Λ ρ hρ => by
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 < Λ := hρ.geom.1
  have e := limitPointsDet_periodic hd1 hΛ ρ
  obtain ⟨h1, h2⟩ := limitPointsBounds d hd (.periodic Λ) ρ hρ
  refine ⟨e, fun hne => ?_, fun h0 => (expectedTermDet_periodic hd1 hΛ ρ).2 (h2 h0),
    fun hp hS => ?_⟩
  · rw [e]; exact (h1 hne).1
  · rw [e]; exact onePhase d hd (.periodic Λ) ρ hρ hp hS

/-- **The criterion for determinants.** -/
theorem periodicCriterionDet : PeriodicCriterionDet := fun d hd Λ ρ hρ => by
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 < Λ := hρ.geom.1
  obtain ⟨-, -, hg, hc⟩ := criterion d hd (.periodic Λ) ρ hρ
  have hgap := hg ⟨Λ, rfl⟩
  obtain ⟨h1, h2⟩ := criterionConsequences d hd (.periodic Λ) ρ hρ
  simp only [expectedTermDet_periodic hd1 hΛ, limsupRatioDet_periodic hd1 hΛ]
  exact ⟨(hc hgap).1, (hc hgap).2, (h1 hgap).1, fun ha => (h2 ha ⟨Λ, rfl⟩).2⟩

/-- **Generic periodic densities, for determinants.** -/
theorem genericPeriodicDet : GenericPeriodicDet := fun d hd Λ hΛ => by
  obtain ⟨G, h1, h2, h3⟩ := genericPeriodic d hd Λ hΛ
  exact ⟨G, h1, h2, fun ρ hρ =>
    ⟨(h3 ρ hρ).1, (expectedTermDet_periodic (by omega) hΛ ρ.1).2 (h3 ρ hρ).2⟩⟩

/-- **Not all periodic densities.** -/
theorem periodicDetFails : PeriodicDetFails := fun d hd Λ hΛ => by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨-, ρ, -, h1, -, h2, h3⟩ := exists_periodic_expectedTerm_fails hd hΛ
  refine ⟨ρ, h1, ?_, ?_⟩
  · rwa [expectedTermDet_periodic (by omega) hΛ0]
  · rwa [limsupRatioDet_periodic (by omega) hΛ0]

/-- **All results on determinants with periodic densities.** -/
theorem detPeriodicTargets : DetPeriodicTargets :=
  ⟨periodicEquality, periodicExpansionDet, periodicLimitPointsDet, periodicCriterionDet,
    genericPeriodicDet, periodicDetFails⟩

end NextOrder

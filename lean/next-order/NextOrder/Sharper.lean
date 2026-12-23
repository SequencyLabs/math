module

public import NextOrder.Results.Main

/-!
# The constants of Lemma 4.3 and Corollary 8.1 with the factor `1 - 1/d`

The paper states Lemma 4.3 with the constant `8(d-1)/d²` and Corollary 8.1 with the interval
`[β_d - (d-1)/(3d²), β_d + 2(d-1)/(3d²)]`.  The statement file has the weaker constants `8/d` and
`((d-3)/(3d), 1/3)`.  Here the sharper versions are derived.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-- **Lemma 4.3**, the local form (4.8) as printed in the paper: for every Borel set `D` (in the
periodic case a periodic one) `(2π)^{-d} ∫_{𝒵_D} ω² dσ ≤ (8(d-1)/d²) ∫_D |∇√ρ|² dx`. -/
theorem weight_le_local (hd : 2 ≤ d) (h : InClass g ρ) {D : Set (Pos d)} (hD : MeasurableSet D)
    (hDi : g.Invariant fun x => x ∈ D) :
    ENNReal.ofReal (cPi d) * ∫⁻ z in closedPtsIn (potential ρ) D,
        ENNReal.ofReal (frequency (potential ρ) z ^ 2) ∂liouville g (potential ρ) ≤
      ENNReal.ofReal (8 * (d - 1) / d ^ 2) *
        ∫⁻ x in D ∩ g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  have hW := Dyn.isPotential_of_inClass h
  have h1 := Dyn.lintegral_frequency_le (by omega) hW (fun Λ hg => by subst hg; exact h.geom.1)
    (Dyn.invariant_potential h) hD hDi
  have h2 := ((closedOrbitWeight d hd g ρ h).1 D hD hDi).2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (0 : ℝ) ≤ 1 - 1 / d := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  calc _ ≤ ENNReal.ofReal (cPi d) * (ENNReal.ofReal (1 - 1 / d) * _) := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (1 - 1 / d) * (ENNReal.ofReal (8 / d) * _) := by rw [mul_left_comm, h2]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h3]
      congr 2; field_simp

/-- **Lemma 4.3**, total weight: `𝒜(ρ) ≤ (8(d-1)/d²) P(ρ)`. -/
theorem orbitWeight_le_sharp (hd : 2 ≤ d) (h : InClass g ρ) :
    orbitWeight g (potential ρ) ≤ 8 * ((d : ℝ) - 1) / d ^ 2 * energyP g ρ := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h1 : (0 : ℝ) ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one hd0]; exact_mod_cast (by omega : 1 ≤ d)
  have h2 := Dyn.orbitWeightE_le (by omega) h
  have h3 : gradE g ρ ≠ ⊤ := (finiteEnergies d hd).2 g ρ h |>.2.2
  have h4 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal (by positivity)] at h4
  refine h4.trans (le_of_eq ?_)
  rw [energyP]; field_simp

/-- **Corollary 8.1**: for non-constant `ρ` of the class all limit points of `ℰ(ρ_N)/P(ρ_N)` lie in
`[β_d - (d-1)/(3d²), β_d + 2(d-1)/(3d²)]`. -/
theorem limitPoints_subset_sharp (hd : 2 ≤ d) (h : InClass g ρ) (hc : ∃ x y, ρ x ≠ ρ y) :
    LimitPoints g ρ ⊆ Icc (expectedCoeff d - ((d : ℝ) - 1) / (3 * d ^ 2))
      (expectedCoeff d + 2 * ((d : ℝ) - 1) / (3 * d ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    rw [sub_nonneg]; exact_mod_cast (by omega : 1 ≤ d)
  have h1 := ((limitPointsBounds d hd g ρ h).1 hc).1
  have h2 := orbitWeight_le_sharp hd h
  have hP : 0 ≤ energyP g ρ := ENNReal.toReal_nonneg
  refine h1.trans (Icc_subset_Icc ?_ ?_)
  · refine sub_le_sub_left ?_ _
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [mul_zero, div_zero]; positivity
    · rw [div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_); field_simp; ring
  · refine add_le_add_right ?_ _
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [mul_zero, div_zero]; positivity
    · rw [div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_); field_simp; ring

/-- In dimension three all limit points lie in `[1/27, 7/27]`. -/
theorem limitPoints_subset_three {ρ : Pos 3 → ℝ} (h : InClass g ρ) (hc : ∃ x y, ρ x ≠ ρ y) :
    LimitPoints g ρ ⊆ Icc (1 / 27) (7 / 27) := by
  refine (limitPoints_subset_sharp (by norm_num) h hc).trans (le_of_eq ?_)
  norm_num [expectedCoeff]

end NextOrder

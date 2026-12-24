/-
The field `S` of a round, cut off with the angle `mixAngle`: Gram matrix and energy.
-/
module

public import Determinant.Angle.Lower
public import Determinant.Angle.Source

/-!
# Cutting off with the angle

Let `S` be the orthonormal functions of a round, `v = S / |S|` and `t = mixAngle N e k`.  The field
`U = √ρ cos t v` is shorter than `S`, its Gram matrix is `1 - ∫ ρ w v vᵀ` with the weight
`w = e + sin² t ≥ 0`, and its energy is almost that of `S`.  There is an auxiliary field `Y` of
length `√ρ` with a small Gram matrix for which `sin t Y` has a small energy.

* `Determinant/Angle/Point.lean`: the angle at one point (`cos_sq_ang_le`, `weight_nonneg`,
  `weight_le`, `sin_sq_ang_le`, `sin_sq_le_weight`, `four_mul_le_ang`, `six_mul_sq_le`,
  `sin_sq_ang_sub`, `abs_weight_sub_le`);
* `Determinant/Angle/Field.lean`: `dir`, `cut`, `weight`; `IsRound.measurable_cut`,
  `IsRound.norm_cut`;
* `Determinant/Angle/Gram.lean`: `IsRound.gram_dir_le`, `IsRound.gram_dir_weight_le`,
  `IsRound.gram_cut`, `IsRound.integral_weight`;
* `Determinant/Angle/Lower.lean`, `Determinant/Angle/Source.lean`: lower bound for the energy of
  `cos t Y`, and the field `Y`;
* this file: the energies of the cut field (`energy_cut_le`) and of `sin t Y`
  (`exists_source_cut`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- **The energy of the cut field.** -/
theorem energy_cut_le (d : ℕ) (A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (X : ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ), IsRound A N ρ G X S e k →
        energy (cut ρ S e k) ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) := by
  refine ⟨2 * A + 1, by positivity, fun N _ ρ G hD X S e k h => ?_⟩
  set f : Rd d → ℝ := fun x => Real.cos (mixAngle N e k x) * √(ρ x)
  have h1 : energy (cut ρ S e k) ≤ ENNReal.ofReal 1 * (energy S + energy (oneField f)) := by
    refine energy_le_of_sq_le (h.memLp_two_cut hD) h.memLp
      (memLp_oneField (h.memLp_cos_mul_sqrt hD)) zero_le_one fun x y => ?_
    rw [cut_eq_div_smul, cut_eq_div_smul, one_mul, one_mul, norm_oneField_sub, sq_abs,
      mul_comm _ √(ρ x), mul_comm _ √(ρ y)]
    exact norm_cutFac_smul_sub_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (h.angle_arg_nonneg x) (h.angle_arg_nonneg y) (h.norm_sq_eq_sqrt hD x)
      (h.norm_sq_eq_sqrt hD y)
  have h2 := hD.zero_le_errJ
  have h3 : 0 ≤ A * errJ N ρ G := mul_nonneg hA h2
  have h4 := hD.errJ_parts.1
  have h5 := hD.errJ_parts.2.2.1
  rw [ENNReal.ofReal_one, one_mul, energy_oneField] at h1
  calc energy (cut ρ S e k) ≤ _ := h1
    _ ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G) +
        ENNReal.ofReal ((∑ j, ∫ x, G j x ^ 2) + A * errJ N ρ G) :=
        add_le_add h.energy_le (h.dirichlet_cos_le hD hA)
    _ = ENNReal.ofReal (B 1 ρ + A * errJ N ρ G + ((∑ j, ∫ x, G j x ^ 2) + A * errJ N ρ G)) :=
        (ENNReal.ofReal_add (add_nonneg (B_nonneg 1 hD.admissible.nonneg) h3)
          (add_nonneg h4 h3)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The auxiliary field.**  It has a Gram matrix of size `η`, and `sin t Y` has a small energy. -/
theorem exists_source_cut {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (A : ℝ)
    (hA : 0 ≤ A) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (X : ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ), IsRound A N ρ G X S e k →
        ∃ (n : ℕ) (Y : Rd d → Vec n), Measurable Y ∧ (∀ x, ‖Y x‖ = √(ρ x)) ∧
          (∀ c : Vec n, ∫ x, ⟪c, Y x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2) ∧
          energy (fun x => Real.sin (mixAngle N e k x) • Y x) ≤
            ENNReal.ofReal (C * errJ N ρ G) := by
  obtain ⟨C₁, N₀, hC₁, hsource⟩ := exists_source_eta hd η hη hη1
  obtain ⟨C₂, hC₂, hlow⟩ := exists_energy_cos_ge hd η hη A hA
  refine ⟨C₁ + A + C₂, N₀, by positivity, fun N hN hN1 ρ G hD X S e k h => ?_⟩
  obtain ⟨n, Y, hY, hY1, hYL, hYg, hYE⟩ := hsource N hN hN1 ρ G hD
  refine ⟨n, Y, hY, hY1, hYg, ?_⟩
  have h1 := h.cost n Y hYL fun x => (hY1 x).le
  have hJ := hD.zero_le_errJ
  have h2 : 0 ≤ η ^ (-(2 : ℝ) / d) * B 1 ρ :=
    mul_nonneg (Real.rpow_nonneg hη.le _) (B_nonneg 1 hD.admissible.nonneg)
  have h3 := h1.trans (add_le_add_left hYE _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  set Es := energy fun x => Real.sin (mixAngle N e k x) • Y x
  set Ec := energy fun x => Real.cos (mixAngle N e k x) • Y x with hEc
  have h4 : Ec ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h3)
  have h5 : Es ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans h3)
  have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_add h4 h5, ENNReal.toReal_ofReal (by positivity)] at h6
  have h7 := hlow N ρ G hD X S e k h n Y hY hY1 hYg h4
  rw [← ENNReal.ofReal_toReal h5]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Determinant

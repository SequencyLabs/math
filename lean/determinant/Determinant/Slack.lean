/-
How much slack an almost optimal state can have.
-/
module

public import Determinant.Slack.Far

/-!
# The slack of an almost optimal state

`excess ρ G W = max (T(W) - B(ρ)) 0 + ∫ |∇√ρ|²` measures the distance of the energy from the
semiclassical value.

* `energy_lower`: the lower bound for a field with any density.
* `slack_potential`, `slack_energy`: the slack field of a state is small.
* `far_coupling`: a state couples points with very different densities only weakly.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ}

/-- The distance of the energy from the semiclassical value, plus the gradient term. -/
def excess (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) (W : Rd d → Vec n) : ℝ :=
  max ((energy W).toReal - B 1 ρ) 0 + ∑ j, ∫ x, G j x ^ 2

/-- **Lower bound for a field with any density.** -/
theorem energy_lower (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (S : Rd d → Vec n), Measurable S → MemLp S 2 volume →
        (∀ u : Vec n, ∫ x, ⟪S x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → energy S ≠ ⊤ →
        B 1 ρ ≤ (energy S).toReal + C * (∑ j, ∫ x, G j x ^ 2) +
          C * ∫ x, ρ x ^ ((2 : ℝ) / d) * max (ρ x - ‖S x‖ ^ 2) 0 :=
  exists_energy_lower hd

/-- **The slack of an almost optimal state is small** in the potential energy. -/
theorem slack_potential (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam → energy W ≠ ⊤ →
        ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 ≤
          C * (√(excess ρ G W * B 1 ρ) + excess ρ G W) := by
  obtain ⟨C, hC, h⟩ := exists_slackDens_le hd
  refine ⟨C, hC, fun ρ G hρm hρ n W lam hW hE => ?_⟩
  simp_rw [hW.norm_slack_sq hρ]
  exact h ρ G hρm hρ n W hW.measurable hW.norm_eq (hW.gram_le hρ) hE _ le_rfl

/-- The kinetic energy of the slack field is controlled by its potential energy. -/
theorem slack_energy (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam → energy W ≠ ⊤ →
        (energy (slack lam W)).toReal ≤ C * (excess ρ G W +
          ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_energy_lower hd
  refine ⟨2 + 2 * C, by positivity, fun ρ G hρm hρ n W lam hW hE => ?_⟩
  have hσ : |(-1 : ℝ)| ≤ 1 := by simp
  have hWL := hW.memLp hρ
  have hSm := measurable_scale (slackHalf lam (-1)) hW.measurable
  have hz0 := slackDens_nonneg (hW.gram_le hρ)
  have h1 := h ρ G hρm hρ n (scale (slackHalf lam (-1)) W) hSm
    (memLp_of_norm_sq_le hρ hSm zero_le_one fun x => by
      rw [slackHalf_norm_sq hW hρ hσ]; linarith [hz0 x])
    (slackHalf_gram hW hρ hσ) (energy_scale_ne_top hWL hE _)
  have h2 (x : Rd d) : max (ρ x - ‖scale (slackHalf lam (-1)) W x‖ ^ 2) 0 =
      1 / 2 * slackDens W x := by
    rw [slackHalf_norm_sq hW hρ hσ, max_eq_left (by linarith [hz0 x])]
    ring
  have h3 : ∫ x, ρ x ^ ((2 : ℝ) / d) * (1 / 2 * slackDens W x) =
      1 / 2 * ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [slackHalf_energy hW hρ hE hσ] at h1
  simp_rw [h2, h3] at h1
  simp_rw [hW.norm_slack_sq hρ]
  have h4 : 0 ≤ ∫ x, ρ x ^ ((2 : ℝ) / d) * slackDens W x :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hρ.nonneg x) _) (hz0 x)
  have h5 := gradTerm_nonneg G
  have h6 := le_max_left ((energy W).toReal - B 1 ρ) 0
  have h7 := le_max_right ((energy W).toReal - B 1 ρ) 0
  rw [excess]
  nlinarith [mul_nonneg hC h4, mul_nonneg hC h7, mul_nonneg hC h5]

/-- **Weak coupling of points with different densities.** -/
theorem far_coupling (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam → energy W ≠ ⊤ →
        ∫⁻ x, ∫⁻ y, {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator
            (fun y => ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2)) y ≤
          ENNReal.ofReal (C * (√(excess ρ G W * B 1 ρ) + excess ρ G W)) := by
  obtain ⟨C, hC, h⟩ := exists_far_coupling hd
  exact ⟨C, hC, fun ρ G hρm hρ n W lam hW hE =>
    h ρ G hρm hρ n W hW.measurable hW.norm_eq (hW.gram_le hρ) hE _ le_rfl⟩

end Determinant

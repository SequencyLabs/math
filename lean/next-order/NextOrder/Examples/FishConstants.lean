module

public import NextOrder.Defs
public import NextOrder.Sphere.Main

/-!
# The constants for the fish-eye density (node X29)

* `ball_mul_ball`: `|B^{n+1}| |B^n| (n+1)! = 2^{n+1} π^n`, from the volume of the balls and
  Legendre's duplication formula for the Gamma function.
* `energyP_fishEye`: `P(ρ_∞) = d³/(2(d+1)!)`, from `Sphere/Constants.lean`.
* `fish_const`: `(2π)^{-d} |S^{d-1}| |S^{d-2}| 4π/(d+2) = 12 q_d P(ρ_∞)`.  Both sides are equal to
  `4/((d-2)! (d+2))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open Kinetic (Pos)

namespace NextOrder

variable {d : ℕ}

namespace Ex

/-- The volume of the unit ball of `ℝ^n`, as a real number. -/
theorem volume_real_ball {n : ℕ} (hn : 1 ≤ n) :
    volume.real (Metric.ball (0 : Pos n) 1) = √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  exact ENNReal.toReal_ofReal (by positivity)

/-- `|B^{n+1}| |B^n| (n+1)! = 2^{n+1} π^n`. -/
theorem ball_mul_ball {n : ℕ} (hn : 1 ≤ n) :
    volume.real (Metric.ball (0 : Pos (n + 1)) 1) * volume.real (Metric.ball (0 : Pos n) 1) *
      (n + 1).factorial = 2 ^ (n + 1) * Real.pi ^ n := by
  rw [volume_real_ball hn, volume_real_ball (Nat.le_add_left 1 n)]
  have g1 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have g2 : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h := Real.Gamma_mul_Gamma_add_half ((n : ℝ) / 2 + 1)
  have e1 : (n : ℝ) / 2 + 1 + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2 + 1 := by push_cast; ring
  have e2 : 2 * ((n : ℝ) / 2 + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (1 : ℝ) - (((n + 1 : ℕ) : ℝ) + 1) = -((n + 1 : ℕ) : ℝ) := by ring
  rw [e1, e2, e3, Real.Gamma_nat_eq_factorial, Real.rpow_neg zero_le_two, Real.rpow_natCast] at h
  have h' : ((n + 1).factorial : ℝ) * √Real.pi =
      2 ^ (n + 1) * (Real.Gamma ((n : ℝ) / 2 + 1) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)) := by
    rw [h]; field_simp
  clear h e1 e2 e3
  generalize Real.Gamma ((n : ℝ) / 2 + 1) = G₁ at *
  generalize Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) = G₂ at *
  have e4 : √Real.pi ^ (n + 1) * √Real.pi ^ n = Real.pi ^ n * √Real.pi := by
    rw [← hsq, Real.sqrt_sq hp.le]; ring
  field_simp
  linear_combination ((n + 1).factorial : ℝ) * e4 + Real.pi ^ n * h'

/-- `P(ρ_∞) = d³/(2(d+1)!)`. -/
theorem energyP_fishEye (hd : 2 ≤ d) :
    energyP .whole (fishEye d) = d ^ 3 / (2 * (d + 1).factorial) := by
  have e : (fishEye d : Pos d → ℝ) = Sphere.rhoInf d := funext fun x => (Sphere.rhoInf_eq x).symm
  rw [energyP, gradE, e, Sphere.gradCost_rho hd]
  exact ENNReal.toReal_ofReal (by positivity)

/-- X29.  The constants for `ρ_∞`; `P(ρ_∞) = d³/(2(d+1)!)` is `Sphere/Constants.lean`. -/
theorem fish_const (hd : 2 ≤ d) : cPi d * sphC d * (4 * Real.pi / (d + 2)) =
    12 * qCoeff d * energyP .whole (fishEye d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have h := ball_mul_ball hn
  have es : sphC (n + 1) = ((n + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : Pos (n + 1)) 1) *
      ((n : ℝ) * volume.real (Metric.ball (0 : Pos n) 1)) := rfl
  rw [energyP_fishEye hd, Nat.factorial_succ (n + 1), cPi, es, qCoeff]
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp := Real.pi_pos
  have hab : volume.real (Metric.ball (0 : Pos (n + 1)) 1) *
      volume.real (Metric.ball (0 : Pos n) 1) = 2 ^ (n + 1) * Real.pi ^ n / (n + 1).factorial := by
    rw [eq_div_iff hf.ne', h]
  have e : ((2 * Real.pi) ^ (n + 1))⁻¹ * (((n + 1 : ℕ) : ℝ) *
      volume.real (Metric.ball (0 : Pos (n + 1)) 1) *
        ((n : ℝ) * volume.real (Metric.ball (0 : Pos n) 1))) *
          (4 * Real.pi / (((n + 1 : ℕ) : ℝ) + 2)) =
      ((2 * Real.pi) ^ (n + 1))⁻¹ * (((n + 1 : ℕ) : ℝ) * n *
        (volume.real (Metric.ball (0 : Pos (n + 1)) 1) *
          volume.real (Metric.ball (0 : Pos n) 1))) *
            (4 * Real.pi / (((n + 1 : ℕ) : ℝ) + 2)) := by ring
  rw [e, hab, mul_pow, pow_succ Real.pi n]
  push_cast
  field_simp
  ring

end Ex

end NextOrder

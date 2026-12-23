module

public import NextOrder.Statement
public import NextOrder.Sphere.Main

/-!
# Theorem 2.1 and the first half of Theorem 1.1 in the form of the statement file
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder
open Sphere in
/-- **Theorem 2.1** of the paper. -/
theorem elementaryCounterexample : ElementaryCounterexample := by
  have e (d : ℕ) (c : ℝ) : Sphere.ratio (fun x : Kinetic.Pos d => c * rhoInf d x) = ratioMult .whole (fishEye d) c := by
    have : (fun x : Kinetic.Pos d => c * rhoInf d x) = mult c (fishEye d) := by
      funext x; rw [rhoInf_eq]; rfl
    rw [this]; rfl
  refine ⟨fun d hd => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun n hn => ?_, fun n hn => ?_⟩
  · have h := limsup_ge hd
    simp_rw [e] at h; exact h
  · have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold expectedCoeff
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 3 * (d : ℝ) * (d - 2) * 2 := by
      have : 0 < (d : ℝ) - 2 := by linarith
      positivity
    nlinarith
  · have h := limsup_two
    simp_rw [e] at h; exact h
  · norm_num [expectedCoeff]
  · rw [← e]; exact ratio_three hn
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith
    unfold expectedCoeff
    rw [← sub_pos]
    have : 5 / 27 * (1 - 3 / (2 * (n : ℝ)) - 9 / (10 * (n : ℝ) ^ 2)) - ((3 : ℕ) - 2) / (3 * (3 : ℕ)) =
        (20 * (n : ℝ) ^ 2 - 75 * n - 45) / (270 * n ^ 2) := by push_cast; field_simp; ring
    rw [this]
    exact div_pos (by nlinarith) (by positivity)

open Sphere in
/-- **Theorem 1.1**, first half: the expected term is wrong for `(1+|x|²)^{-d}`. -/
theorem expectedTerm_fails_power (d : ℕ) (hd : 2 ≤ d) : ¬ ExpectedTerm .whole (powerDensity d d) ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole (powerDensity d d) :=
  ⟨expected_false hd, limsup_slow hd⟩
end NextOrder

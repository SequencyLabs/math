/-
Powers of the number of particles.
-/
module

public import Determinant.NextState.Bounds

/-!
# Powers of `N`

The threshold for the error is `b = N^(-1/6)`.  For large `N` all conditions of the estimates hold,
and all terms in the potential energy of the slack are at most `C N^(1/6) J`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

/-- The conditions on `N`. -/
structure IsLarge (A : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ N
  tau : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2
  threshold : 16 * (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 / 2
  moment : A * (A * (N : ℝ) ^ (-3 : ℝ)) ≤ (1 / 2) ^ 12

/-- All large `N` satisfy the conditions. -/
theorem exists_isLarge (A : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → IsLarge A N := by
  have ht (s : ℝ) (hs : 0 < s) (c : ℝ) :
      Tendsto (fun N : ℕ => c * (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul c
  have h1 := (ht (2 / 3) (by norm_num) 1).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := (ht (1 / 6) (by norm_num) 16).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 := (ht 3 (by norm_num) (A * A)).eventually_le_const
    (by norm_num : (0 : ℝ) < (1 / 2) ^ 12)
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨N₀, fun N hN hN1 => ⟨hN1, ?_, ?_, ?_⟩⟩
  · have := (h N hN).1
    rwa [one_mul, show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring] at this
  · have := (h N hN).2.1
    rwa [show -((1 : ℝ) / 6) = -(1 : ℝ) / 6 by ring] at this
  · have := (h N hN).2.2
    rwa [mul_assoc] at this

variable {d N : ℕ} {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

/-- The contribution of the points with a large error. -/
theorem IsData.bad_term_le (hD : IsData N ρ G) (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hX : X ≤ A * (N : ℝ) ^ (-3 : ℝ)) :
    17 / ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 11 * ((tfConst d 1)⁻¹ * B 1 ρ *
        (2 ^ 11 * (A * X + (N : ℝ) ^ (-7 : ℝ)))) ≤
      17 * 2 ^ 11 * (tfConst d 1)⁻¹ * (A ^ 2 + 1) * errJ N ρ G := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 0 ≤ B 1 ρ := B_nonneg 1 hD.admissible.nonneg
  have ht : 0 ≤ (tfConst d 1)⁻¹ := inv_nonneg.2 tfConst_nonneg
  have h1 : 17 / ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 11 = 17 * (N : ℝ) ^ ((11 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, div_eq_mul_inv, ← Real.rpow_neg hN0.le]
    norm_num
  have h2 (s : ℝ) (hs : s ≤ -3) :
      (N : ℝ) ^ ((11 : ℝ) / 6) * (N : ℝ) ^ s ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3 : (N : ℝ) ^ ((11 : ℝ) / 6) * (A * X + (N : ℝ) ^ (-7 : ℝ)) ≤
      (A ^ 2 + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    have h4 : A * X ≤ A ^ 2 * (N : ℝ) ^ (-3 : ℝ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hX hA
    have h5 : (0 : ℝ) ≤ (N : ℝ) ^ ((11 : ℝ) / 6) := by positivity
    calc _ ≤ (N : ℝ) ^ ((11 : ℝ) / 6) * (A ^ 2 * (N : ℝ) ^ (-3 : ℝ) + (N : ℝ) ^ (-7 : ℝ)) := by
          gcongr
      _ = A ^ 2 * ((N : ℝ) ^ ((11 : ℝ) / 6) * (N : ℝ) ^ (-3 : ℝ)) +
          (N : ℝ) ^ ((11 : ℝ) / 6) * (N : ℝ) ^ (-7 : ℝ) := by ring
      _ ≤ A ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3) + (N : ℝ) ^ (-(2 : ℝ) / 3) := by
          gcongr
          · exact h2 _ le_rfl
          · exact h2 _ (by norm_num)
      _ = _ := by ring
  rw [h1]
  calc _ = 17 * 2 ^ 11 * (tfConst d 1)⁻¹ * B 1 ρ *
        ((N : ℝ) ^ ((11 : ℝ) / 6) * (A * X + (N : ℝ) ^ (-7 : ℝ))) := by ring
    _ ≤ 17 * 2 ^ 11 * (tfConst d 1)⁻¹ * B 1 ρ * ((A ^ 2 + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by
        gcongr
    _ = 17 * 2 ^ 11 * (tfConst d 1)⁻¹ * (A ^ 2 + 1) * ((N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ) := by
        ring
    _ ≤ _ := by
        gcongr
        exact hD.rpow_mul_B_le_errJ

/-- The constant of the potential energy; `c` belongs to `radPot`, `f` to the far coupling. -/
def potConst (d : ℕ) (A c f : ℝ) : ℝ :=
  2 * (17 * 2 ^ 11 * (tfConst d 1)⁻¹ * (A ^ 2 + 1) + (34 * c + (68 * c + 68 * f))) + 32 * c

/-- The constant of the potential energy is not negative. -/
theorem potConst_nonneg (d : ℕ) (A : ℝ) {c f : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) :
    0 ≤ potConst d A c f := by
  have ht : 0 ≤ (tfConst d 1)⁻¹ := inv_nonneg.2 tfConst_nonneg
  unfold potConst
  positivity

/-- **All terms of the potential energy of the slack.** -/
theorem IsData.sum_terms_le (hD : IsData N ρ G) (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hX : X ≤ A * (N : ℝ) ^ (-3 : ℝ)) {c : ℝ} (hc : 0 ≤ c) (f : ℝ) :
    2 * (17 / ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 11 * ((tfConst d 1)⁻¹ * B 1 ρ *
        (2 ^ 11 * (A * X + (N : ℝ) ^ (-7 : ℝ)))) + (34 * (c * errJ N ρ G) +
          (68 * (N : ℝ) ^ (-(1 : ℝ) / 6) * (c * errJ N ρ G) + 68 * (N : ℝ) ^ (-(1 : ℝ) / 6) *
            (f * ((N : ℝ) ^ ((1 : ℝ) / 3) * errJ N ρ G))))) + 32 * (c * errJ N ρ G) ≤
      potConst d A c f * (N : ℝ) ^ ((1 : ℝ) / 6) * errJ N ρ G := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJ := hD.errJ_nonneg
  have ht : 0 ≤ (tfConst d 1)⁻¹ := inv_nonneg.2 tfConst_nonneg
  have h0 := hD.bad_term_le hN hA hX
  have h1 : (N : ℝ) ^ (-(1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have h2 : (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h3 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hN1 (by norm_num)
  set J := errJ N ρ G
  set a := (N : ℝ) ^ ((1 : ℝ) / 6)
  set b := (N : ℝ) ^ (-(1 : ℝ) / 6)
  have h4 : J ≤ a * J := le_mul_of_one_le_left hJ h3
  have h5 : 68 * b * (c * J) ≤ 68 * c * (a * J) := by
    calc 68 * b * (c * J) ≤ 68 * 1 * (c * J) := by gcongr
      _ = 68 * c * J := by ring
      _ ≤ _ := by gcongr
  have h6 : 68 * b * (f * ((N : ℝ) ^ ((1 : ℝ) / 3) * J)) = 68 * f * (a * J) := by
    rw [← h1]
    ring
  have h7 : c * J ≤ c * (a * J) := by gcongr
  have h8 : 17 * 2 ^ 11 * (tfConst d 1)⁻¹ * (A ^ 2 + 1) * J ≤
      17 * 2 ^ 11 * (tfConst d 1)⁻¹ * (A ^ 2 + 1) * (a * J) := by gcongr
  rw [h6, potConst]
  linarith

end Determinant

/-
From orthonormal functions with a very small error of the density to a Slater determinant.
-/
module

public import Determinant.Angle
public import Determinant.Core
public import Determinant.Finish.Numbers

/-!
# The end of the proof

If the error of the density is small enough, then the field `cos t √ρ S/|S|` is completed to
exactly orthonormal functions `cos t √ρ S/|S| + i sin t √ρ y` with density `ρ`.

* `Finish/Gram.lean`: the Gram matrix of a square integrable field as an operator;
* `Finish/Complete.lean`, `Finish/Slater.lean`: the completion of a cut field with `second_step`;
* `Finish/Estimates.lean`: the Gram matrices of a round with a small error;
* `Finish/Numbers.lean`: the choice of the numbers.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

namespace Finish

variable {d N n : ℕ} {A X α β : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- The cut field of a round and a source field satisfy the assumptions of the completion. -/
theorem cutData_of_round (hs : Small A X N α (β * α ^ 2))
    (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (hY : Measurable Y)
    (hY1 : ∀ x, ‖Y x‖ = √(ρ x)) {c : ℝ} (hc0 : 0 < c)
    (hc : ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 = c * N) :
    CutData N ρ (mixAngle N e k) (4 * α) c (cut ρ S e k) Y where
  hρ := hD.measurable
  h0 := hD.admissible.nonneg
  hs := hD.admissible.sqrt_memLp
  mass := hD.mass
  hθ := measurable_mix h
  pos := mul_pos four_pos hs.pos
  lt := by linarith [hs.le, Real.two_le_pi]
  ge x := by rw [hs.mix]; exact four_mul_le_ang (h.k_nonneg x) hs.pos.le hs.le'
  le x := min_le_left _ _
  hc := hc0
  c_eq := hc
  hU := h.measurable_cut hD
  nU := h.norm_cut hD
  hY := hY
  nY := hY1

/-- **The last step for given numbers.** -/
theorem exists_slater_of_small (hN : 1 ≤ N) (hs : Small A X N α (β * α ^ 2))
    (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) {η c₀ C : ℝ} (hη : η ≤ 1)
    (hc₀ : 0 ≤ c₀) (hstep : StepAt η c₀ C N) (hβ : β ≤ 1 / 1000) (hβη : 32 * β ≤ 3 * η)
    (hβc : 17 * β ≤ c₀) (hY : Measurable Y) (hY1 : ∀ x, ‖Y x‖ = √(ρ x))
    (hYg : ∀ b : Vec n, ∫ x, ⟪b, Y x⟫_ℝ ^ 2 ≤ η / 2 * ‖b‖ ^ 2) :
    ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ energy (cut ρ S e k) + ENNReal.ofReal C *
        (energy (fun x => Real.sin (mixAngle N e k x) • Y x) +
          ENNReal.ofReal (Real.tan (4 * α) ^ 2) * energy (cut ρ S e k)) := by
  have hα := hs.pos
  have hs0 := hs.s_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm6 := six_mul_sq_le hα.le hs.le'
  have hm16 := sin_sq_four_le hα hs.le
  have hquad := abs_quad_sub_le hs h hD
  have hsource := source_gram_le hs h hD (by linarith : η / 2 ≤ 1) hY hY1 hYg
  have htan := tan_sq_eq (4 * α)
  obtain ⟨hl, hu⟩ := mean_sin_sq hs h hD
  set m := Real.sin (4 * α) ^ 2
  set I := ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 with hI
  have hα2 : 0 < α ^ 2 := by positivity
  have hα3 : α ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hα.le hs.le 2
  have hm : 0 < m := by linarith
  have hm1 : m ≤ 1 / 16 := by linarith
  have hcm : m ≤ I / N := (le_div_iff₀ hN0).2 hl
  have hcm' : I / N ≤ m + 51 * (β * α ^ 2) := (div_le_iff₀ hN0).2 hu
  have hsm : 51 * (β * α ^ 2) ≤ m / 100 := by
    have h1 : β * α ^ 2 ≤ 1 / 1000 * α ^ 2 := by gcongr
    linarith
  have hη0 : 0 < η := by
    have : 0 < β := pos_of_mul_pos_left hs0 hα2.le
    linarith
  have hsη : 32 * (β * α ^ 2) ≤ η / 2 * m := by
    calc 32 * (β * α ^ 2) = 32 * β * α ^ 2 := by ring
      _ ≤ 3 * η * α ^ 2 := by gcongr
      _ = η / 2 * (6 * α ^ 2) := by ring
      _ ≤ η / 2 * m := by gcongr
  have hsc : 102 * (β * α ^ 2) ≤ c₀ * m := by
    calc 102 * (β * α ^ 2) = 17 * β * (6 * α ^ 2) := by ring
      _ ≤ c₀ * m := by gcongr
  have H := cutData_of_round (c := I / N) hs h hD hY hY1 (hm.trans_le hcm)
    (by rw [div_mul_cancel₀ _ hN0.ne'])
  refine H.exists_slater hc₀ hstep (fun b => ?_) (fun b => ?_) (fun b => ?_) fun a => ?_
  · refine (hsource b).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc m * (η / 2) + 32 * (β * α ^ 2) ≤ m * (η / 2) + η / 2 * m := by gcongr
      _ = η * m := by ring
      _ ≤ η * (I / N) := by gcongr
  · rw [htan]
    exact tan_low hm hm1 hcm hcm' hsm (sq_nonneg _) (hquad b)
  · rw [htan]
    exact tan_up hm hm1 hcm hsm (sq_nonneg _) (hquad b)
  · exact close_of_close hcm hcm' hsc hc₀ (sq_nonneg _) (hquad a)

end Finish

/-- **The last step.** -/
theorem exists_slater_of_round {d : ℕ} (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (X : ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ), IsRound A N ρ G X S e k →
        X ≤ A * (N : ℝ) ^ (-9 : ℝ) →
        ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
          slaterKinetic ψ ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) := by
  obtain ⟨η, c₀, C₂, N₂, hη, hη1, hc₀, hC₂, hstep⟩ := second_step
  obtain ⟨CU, hCU, hU⟩ := energy_cut_le d A hA
  obtain ⟨CY, NY, hCY, hY⟩ := exists_source_cut hd (η / 2) (by positivity) (by linarith) A hA
  set β : ℝ := min (1 / 1000) (min (3 * η / 32) (c₀ / 17)) with hβ
  have hβ0 : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ1 : β ≤ 1 / 1000 := min_le_left _ _
  have hβη : β ≤ 3 * η / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hβc : β ≤ c₀ / 17 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨NS, hS⟩ := Finish.exists_small A hA hβ0 (hβ1.trans (by norm_num))
  refine ⟨CU + C₂ * (CY + 32 * (1 + CU)), max N₂ (max NY NS), by positivity, ?_⟩
  intro N hN hN1 ρ G hD X S e k h hX
  obtain ⟨α, hs⟩ := hS N (((le_max_right _ _).trans (le_max_right _ _)).trans hN) hN1 X hX
  obtain ⟨n, Y, hYm, hY1, hYg, hYE⟩ := hY N
    (((le_max_left _ _).trans (le_max_right _ _)).trans hN) hN1 ρ G hD X S e k h
  obtain ⟨ψ, hψ, hψE⟩ := Finish.exists_slater_of_small hN1 hs h hD hη1 hc₀.le
    (hstep N ((le_max_left _ _).trans hN) hN1) hβ1 (by linarith) (by linarith) hYm hY1 hYg
  refine ⟨ψ, hψ, hψE.trans ?_⟩
  have hUE := hU N hN1 ρ G hD X S e k h
  have hb : 0 ≤ B 1 ρ := B_nonneg 1 hD.admissible.nonneg
  have hP : 0 ≤ ∑ j, ∫ x, G j x ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have hJ1 : α ^ 2 * B 1 ρ ≤ errJ N ρ G := by
    rw [errJ, hs.sq]; exact le_add_of_nonneg_left hP
  have hJ : 0 ≤ errJ N ρ G := (mul_nonneg (sq_nonneg _) hb).trans hJ1
  have htan := Finish.tan_sq_four_le hs.pos hs.le
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hs.pos.le (hs.le.trans (by norm_num))
  set J := errJ N ρ G
  have h1 : Real.tan (4 * α) ^ 2 * (B 1 ρ + CU * J) ≤ 32 * (1 + CU) * J := by
    calc Real.tan (4 * α) ^ 2 * (B 1 ρ + CU * J) ≤ 32 * α ^ 2 * (B 1 ρ + CU * J) := by gcongr
      _ = 32 * (α ^ 2 * B 1 ρ + α ^ 2 * (CU * J)) := by ring
      _ ≤ 32 * (J + 1 * (CU * J)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal (B 1 ρ + CU * J) + ENNReal.ofReal C₂ * (ENNReal.ofReal (CY * J) +
        ENNReal.ofReal (Real.tan (4 * α) ^ 2) * ENNReal.ofReal (B 1 ρ + CU * J)) := by gcongr
    _ = ENNReal.ofReal (B 1 ρ + CU * J +
        C₂ * (CY * J + Real.tan (4 * α) ^ 2 * (B 1 ρ + CU * J))) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul hC₂, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ B 1 ρ + CU * J + C₂ * (CY * J + 32 * (1 + CU) * J) := by gcongr
        _ = _ := by ring

end Determinant

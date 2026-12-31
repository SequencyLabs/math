import Results.Wall.Weights.PartC
import Results.Wall.Weights.Quad
import Results.Wall.Weights.Rest

/-! Pointwise estimates for the Carleman weight (package A43). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open Wts

/-- `ℓ` is smooth with bounded derivatives, symmetric and local, and `ℓ > 0` forces the pair
near the window and the spectators away from it. -/
theorem ell_smooth {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : SmoothBdd (ell ρ : Pos (n + 2) → ℝ) ∧
    Blind ρ (ell ρ : Pos (n + 2) → ℝ) ∧ ∀ z : Pos (n + 2), 0 < ell ρ z →
      ell ρ z ≤ 1 ∧ ‖z 1‖ < 2 * ρ ∧ ∀ a, 5 * ρ < ‖spec z a‖ :=
  ⟨ell_sb hρ, ell_blind hρ, fun z h => ell_pos_facts hρ z h⟩

/-- `𝖷 = G ∇φ`. -/
theorem carX_eq {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {z : Pos (n + 2)} (h0 : z 0 ≠ 0) (h : 0 < ell ρ z)
    (j : Fin (n + 2)) (a : Fin 3) : carX ρ z j a = carG j z * pd (phi ρ) j a z :=
  carG_pd_phi hρ ⟨h, h0⟩ j a

/-- The pointwise estimates for the Carleman weight. -/
theorem weight_bounds {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ C : ℝ, 0 < δ ∧ δ < ρ / 4 ∧ δ ≤ 1 / 4 ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (z : Pos (n + 2)), 0 < ‖z 0‖ → 0 < ell ρ z → ‖z 0‖ < δ * ell ρ z →
      (∀ ξ : Fin (n + 2) → Fin 3 → ℂ,
        3 * qq ρ z * ‖∑ a, (z 0 a : ℂ) * ξ 0 a‖ ^ 2
            + 4 * (1 - qq ρ z) * ‖z 0‖ ^ 2 * (∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖ξ j.succ a‖ ^ 2)
            - C * qq ρ z * ‖z 0‖ ^ 2 * nearSq ρ z ξ
          ≤ 4 * (∑ j, ∑ a, ∑ k, ∑ b, carG j z * pd (fun z => carX ρ z k b) j a z
              * (starRingEnd ℂ (ξ j a) * ξ k b).re)
            - 2 * ∑ j, ∑ a, fderiv ℝ (carG j) z (carX ρ z) * ‖ξ j a‖ ^ 2) ∧
      |∑ j, ∑ a, pd (fun z => carG j z * pd (dvg (carX ρ)) j a z) j a z|
        ≤ C * (qq ρ z + qq ρ z * ‖z 0‖ * nn (6 * ρ) z
          + qq ρ z ^ 2 * ‖z 0‖ ^ 2 * nn (6 * ρ) z ^ 2) ∧
      qq ρ z ≤ fderiv ℝ (carE ρ) z (carX ρ z) ∧
      ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (1 - qq ρ z)) z ≤ C * qq ρ z ^ 4 ∧
      ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (‖z 0‖ * qq ρ z)) z ≤ C * ‖z 0‖ * qq ρ z ^ 3 ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ → ‖z 0‖ < δ' * ell ρ z →
        ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (4 * δ' ^ 2 - ‖z 0‖ * qq ρ z)) z
          ≤ C * ‖z 0‖ * qq ρ z ^ 3 := by
  obtain ⟨Bb, hBb, pb⟩ := part_b hρ
  obtain ⟨Bc, hBc, pc⟩ := part_c hρ
  obtain ⟨B, hB, bs⟩ := ell_bounds hρ
  have hB1 : 0 < 8 * (B + 1) := by positivity
  set δ : ℝ := min (ρ / 8) (1 / (8 * (B + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos one_pos hB1)
  have hδρ : δ ≤ ρ / 8 := min_le_left _ _
  have hδB : δ ≤ 1 / (8 * (B + 1)) := min_le_right _ _
  have hδ8 : δ ≤ 1 / 8 :=
    hδB.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδBm : δ * B ≤ 1 / 8 := by
    rw [le_div_iff₀ hB1] at hδB
    nlinarith
  have hC : 0 ≤ Bb + Bc + B := by positivity
  refine ⟨δ, Bb + Bc + B, hδ0, by linarith, by linarith, hC, fun n z h0 hl hr => ?_⟩
  have h0' : z 0 ≠ 0 := norm_pos_iff.1 h0
  have hV : z ∈ Vpos ρ n := ⟨hl, h0'⟩
  have hl1 := (ell_pos_facts hρ z hl).1
  have hq : qq ρ z < δ := (div_lt_iff₀ hl).2 hr
  have hq0 : 0 < qq ρ z := qq_pos hV
  have hrδ : ‖z 0‖ < δ := hr.trans_le (mul_le_of_le_one_right hδ0.le hl1)
  obtain ⟨-, hL0, hL, -, -, -, -, hM⟩ := bs n z hl
  have le_b : Bb ≤ Bb + Bc + B := by linarith
  have le_c : Bc ≤ Bb + Bc + B := by linarith
  have le_B : B ≤ Bb + Bc + B := by linarith
  have hr0 : 0 ≤ ‖z 0‖ := h0.le
  have hN : 0 ≤ nn (6 * ρ) z := zero_le_one.trans (one_le_nn z)
  refine ⟨fun ξ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (sub_le_sub_left ?_ _)
      (pb n z h0 hl (by linarith) (by linarith) ξ)
    have hn : 0 ≤ nearSq ρ z ξ := by
      rw [nearSq_eq]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (ind_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le_b hq0.le) (sq_nonneg _)) hn
  · refine (pc n z h0 hl (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right le_c ?_)
    exact add_nonneg (add_nonneg hq0.le (mul_nonneg (mul_nonneg hq0.le hr0) hN))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  · have hqB : qq ρ z * B ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hq.le hB).trans hδBm
    exact part_d hρ hV (by linarith) (by linarith) hqB hL0 hL hM
  · exact (part_e hρ hV (by linarith) hL0 hL).trans
      (mul_le_mul_of_nonneg_right le_B (pow_nonneg hq0.le _))
  · exact (part_f hρ hV hL0 hL).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le_B hr0) (pow_nonneg hq0.le _))
  · intro δ' hδ' _ hr'
    have hq' : qq ρ z < δ' := (div_lt_iff₀ hl).2 hr'
    have hrr : ‖z 0‖ < δ' := hr'.trans_le (mul_le_of_le_one_right hδ'.le hl1)
    exact (part_g hρ hV hrr.le hq'.le hδ' hL0 hL).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le_B hr0) (pow_nonneg hq0.le _))

end Results.Wall

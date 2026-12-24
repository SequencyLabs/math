/-
From one spin state to `q` spin states.
-/
module

public import Determinant.Few
public import Determinant.Spin.Split

/-!
# From one spin state to `q` spin states

`toleranceBound_of_one`: the density is distributed over the spin states in the proportions
`n_j/N` with `n_j ∈ {⌊N/q⌋, ⌊N/q⌋+1}`.  If `q/N` is small, the bound for one spin state is used for
every part, and the loss in the semiclassical term is of order `(q/N)²`.  Otherwise the numbers
`n_j` are bounded and `few_particles` is used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- The bound with a tolerance for `q = 1`. -/
def ToleranceOne (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal ((1 + ε) * B 1 ρ + C * ∑ j, ∫ x, G j x ^ 2)

/-- The bound for `q = 1` gives the bound for all `q`, with a constant independent of `q`. -/
theorem toleranceBound_of_one {d : ℕ} (hd : 2 ≤ d) (h : ToleranceOne d) : ToleranceBound d := by
  intro ε hε
  obtain ⟨C₁, hC₁, H₁⟩ := h (ε / 3) (by positivity)
  obtain ⟨C₂, hC₂, H₂⟩ := few_particles (d := d) (by lia)
  set s : ℝ := 2 * ε / (3 + ε) with hs
  have hs0 : 0 < s := by positivity
  have hsε : (1 + ε / 3) * (1 + s) = 1 + ε := by
    rw [hs]
    field_simp
    ring
  set K : ℝ := (√s)⁻¹ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C₁ + C₂ * K ^ 2, fun q hq N hN ρ G hρ hm => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 := sum_integral_sq_nonneg G
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hB0 : 0 ≤ B q ρ := B_nonneg q hρ.nonneg
  have hc (j : Fin q) : 0 ≤ (spinCount q N j : ℝ) / N := by positivity
  have hR0 : 0 ≤ (1 + ε) * B q ρ + (C₁ + C₂ * K ^ 2) * P := by positivity
  suffices H : ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal ((1 + ε) * B q ρ + (C₁ + C₂ * K ^ 2) * P) by
    obtain ⟨ψ, h1, h2⟩ := H
    exact ⟨ψ, h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2,
      ENNReal.toReal_le_of_le_ofReal hR0 h2⟩
  rcases le_or_gt (((q : ℝ) / N) ^ 2) s with hqN | hqN
  · -- many particles in every spin state
    obtain ⟨Ψ, h1, h2⟩ := exists_slater_of_parts hq hN (ρ := ρ) (fun j => ENNReal.ofReal
        ((1 + ε / 3) * B 1 (fun x => (spinCount q N j : ℝ) / N * ρ x) +
          C₁ * ((spinCount q N j : ℝ) / N * P))) fun j hj => by
      have h3 := H₁ _ hj _ _ (admissible_const_mul hρ (hc j)) (integral_part hN hm _)
      rwa [sum_integral_sq_const_mul G (hc j)] at h3
    refine ⟨Ψ, h1, h2.trans ?_⟩
    have hB1 (j : Fin q) : 0 ≤ B 1 (fun x => (spinCount q N j : ℝ) / N * ρ x) :=
      B_nonneg 1 fun x => mul_nonneg (hc j) (hρ.nonneg x)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => add_nonneg (mul_nonneg (by positivity) (hB1 j))
      (mul_nonneg hC₁ (mul_nonneg (hc j) hP0))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_spinCount_div hq hN, one_mul, ← hsε, mul_assoc (1 + ε / 3)]
    have h4 : (2 : ℝ) / d ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hd)
    have h5 : 2 / (d : ℝ) * ((q : ℝ) / N) ^ 2 ≤ s :=
      (mul_le_of_le_one_left (sq_nonneg _) h4).trans hqN
    have h6 : 0 ≤ C₂ * K ^ 2 * P := by positivity
    have h7 : ∑ j, B 1 (fun x => (spinCount q N j : ℝ) / N * ρ x) ≤ (1 + s) * B q ρ :=
      (sum_B_part_le hd hq hN hρ.nonneg).trans (by gcongr)
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1 + ε / 3)
    linarith
  · -- few particles in every spin state
    have hNq : (N : ℝ) / q ≤ (√s)⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ (Real.sqrt_pos.2 hs0) (Real.sqrt_le_iff.2 ⟨by positivity, hqN.le⟩)
    have hn (j : Fin q) : (spinCount q N j : ℝ) ≤ K := by
      have := (abs_le.1 (abs_spinCount_sub_le hq N j)).2
      linarith
    obtain ⟨Ψ, h1, h2⟩ := exists_slater_of_parts hq hN (ρ := ρ) (fun j => ENNReal.ofReal
        (C₂ * K ^ 2 * ((spinCount q N j : ℝ) / N * P))) fun j hj => by
      obtain ⟨ψ, h3, h4⟩ :=
        H₂ _ hj _ _ (admissible_const_mul hρ (hc j)) (integral_part hN hm _)
      rw [sum_integral_sq_const_mul G (hc j)] at h4
      refine ⟨ψ, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have := hn j
      have := hc j
      gcongr
    refine ⟨Ψ, h1, h2.trans ?_⟩
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (by positivity) (mul_nonneg (hc j) hP0)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_spinCount_div hq hN, one_mul]
    have h6 : 0 ≤ C₁ * P := by positivity
    have h7 : 0 ≤ (1 + ε) * B q ρ := by positivity
    linarith

end Determinant

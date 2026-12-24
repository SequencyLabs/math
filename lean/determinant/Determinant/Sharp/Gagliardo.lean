/-
The semiclassical energy is at most `C N^(2/d) ∫ |∇√ρ|²`.
-/
module

public import Determinant.Few

/-!
# The semiclassical energy and the gradient term

* `B_le_of_mass_one`: for a density of mass one, `B 1 σ ≤ C ∫ |∇√σ|²`.  This is the lower bound of
  the kinetic energy for the operator of rank one with density `σ`.
* `B_le_rpow_mul_grad`: for mass `N` the constant is `C N^(2/d)`, by scaling.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-- There is a density matrix of rank one with density `σ` and energy at most `2 d ∫ |∇√σ|²`. -/
theorem exists_rank_one (hd : 1 ≤ d) {σ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible σ G)
    (hm : ∫ x, σ x = 1) : ∃ γ : DensityMatrix d 1, γ.HasDensity σ ∧
      γ.kinetic ≤ ENNReal.ofReal (2 * d * ∑ j, ∫ x, G j x ^ 2) := by
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hP0 : 0 ≤ P := sum_integral_sq_nonneg G
  set g : Rd d → ℝ := fun x => √(σ x) with hg
  have hg2 (x : Rd d) : g x ^ 2 = σ x := Real.sq_sqrt (h.nonneg x)
  have h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1 := by
    have h2 (x : Rd d) : ‖g x‖ₑ ^ 2 = ENNReal.ofReal (σ x) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, hg2]
    simp_rw [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal h.isH1Density.integrable
      (Filter.Eventually.of_forall h.nonneg), hm, ENNReal.ofReal_one]
  set a : NNReal := (√P).toNNReal with ha
  have ha2 : (a : ℝ) ^ 2 = P := by
    rw [ha, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hP0]
  have hgc : Kinetic.IsGradConst g ((a : ℝ≥0∞) ^ 2) := by
    have h2 := Kinetic.isGradConst_sqrt σ
    rwa [gradCost_eq_ofReal h, ← hP, ← ha2, ENNReal.ofReal_pow a.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] at h2
  let i : Fin d := ⟨0, hd⟩
  have hv : ‖(EuclideanSpace.single 0 1 : Cq 1)‖ = 1 := by simp
  refine ⟨⟨wave h.sqrt_memLp h1 hgc i hv, fun k => if k = 0 then 1 else 0,
    orthonormal_wave h.sqrt_memLp h1 hgc i hv, fun k => by positivity,
    fun k => by split_ifs <;> norm_num, (hasSum_ite_eq 0 (1 : ℝ)).summable⟩, ?_, ?_⟩
  · filter_upwards [norm_wave_sq h.sqrt_memLp h1 hgc i hv 0] with x hx
    have h2 := hasSum_ite_eq (0 : ℕ) (σ x)
    refine h2.congr_fun fun k => ?_
    split_ifs with hk
    · rw [hk, hx, one_mul, hg2]
    · rw [zero_mul]
  · rw [DensityMatrix.kinetic, tsum_eq_single 0 fun k hk => by simp [hk]]
    simp only [ite_true, ENNReal.ofReal_one, one_mul]
    rw [dirichlet_eq (Lp.memLp _)]
    refine (dirichlet_wave_le h.sqrt_memLp h1 hgc i hv 0).trans (le_of_eq ?_)
    rw [ha2]
    congr 1
    push_cast
    ring

/-- For a density of mass one the semiclassical energy is at most `C ∫ |∇√σ|²`. -/
theorem B_le_of_mass_one (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible σ G → ∫ x, σ x = 1 →
      B 1 σ ≤ C * ∑ j, ∫ x, G j x ^ 2 := by
  obtain ⟨C, hC⟩ := lower d hd
  refine ⟨|C| + 2 * d, by positivity, fun σ G h hm => ?_⟩
  obtain ⟨γ, hγ, hE⟩ := exists_rank_one (by lia) h hm
  have hP0 := sum_integral_sq_nonneg G
  have h1 := hC 1 le_rfl σ G h γ hγ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) hP0
  rw [add_mul]
  linarith

/-- **The semiclassical energy is at most `C N^(2/d) ∫ |∇√ρ|²`.** -/
theorem B_le_rpow_mul_grad (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      B 1 ρ ≤ C * (N : ℝ) ^ ((2 : ℝ) / d) * ∑ j, ∫ x, G j x ^ 2 := by
  obtain ⟨C, hC, h1⟩ := B_le_of_mass_one hd
  refine ⟨C, hC, fun N hN ρ G h hm => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have h2 := h1 _ _ (admissible_const_mul h hc) (by
    rw [integral_const_mul, hm, inv_mul_cancel₀ hN0.ne'])
  rw [B_const_mul 1 h.nonneg hc, sum_integral_sq_const_mul G hc, Real.inv_rpow hN0.le,
    inv_mul_le_iff₀ (by positivity), Real.rpow_add hN0, Real.rpow_one] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

end Determinant

/-
The proof of the second statement of the bound with a tolerance.
-/
module

public import Determinant.SecondStatement
public import Determinant.Tolerance
public import Kinetic.Textbook.Main

/-!
# The bound with a tolerance, stated a second time

`Statement` in `Determinant/SecondStatement.lean` is this bound, written with Mathlib only from its
informal text.

* `statement_holds` proves it from `Determinant.toleranceHeadline`.
* `statement_real` is the same bound between real numbers, with all quantities finite.
* `TS_eq` and `isWeakGradient_iff` are the links to the definitions of the project.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Determinant.PC5584

/-! ## Links to the definitions of the project -/

open MeasureTheory
open scoped ENNReal NNReal
open Kinetic.Textbook

variable {d q N : ℕ}

/-- The weak gradient of the project consists of the weak partial derivatives defined here. -/
theorem isWeakGradient_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Rd d → F}
    {G : Fin d → Rd d → F} : IsWeakGradient u G ↔ ∀ j, IsWeakPartial j u (G j) := by
  refine forall_congr' fun j => forall_congr' fun η => forall_congr' fun hη => ?_
  have h (x : Rd d) : lineDeriv ℝ η x (EuclideanSpace.single j 1) =
      fderiv ℝ η x (EuclideanSpace.single j 1) :=
    (hη.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [h]

/-- The constant `cTF` is half of the constant of the project, which is for `-Δ`. -/
theorem tfConst_eq_cTF (d q : ℕ) : tfConst d q = 2 * (cTF d * (q : ℝ) ^ (-(2 : ℝ) / d)) := by
  unfold tfConst cTF
  ring

/-- The constant `cTF` is not negative. -/
theorem cTF_nonneg (d : ℕ) : 0 ≤ cTF d := by unfold cTF; positivity

/-- For `φ ∈ L²` with weak partial derivatives `g j ∈ L²` the Dirichlet integral of the project is
`∫ ∑_j |g_j|²`. -/
theorem dirichlet_eq_lintegral {φ : Lp (Cq q) 2 (volume : Measure (Rd d))}
    {g : Fin d → Rd d → Cq q} (hg : ∀ j, MemLp (g j) 2 volume)
    (hw : ∀ j, IsWeakPartial j (φ : Rd d → Cq q) (g j)) :
    dirichlet (φ : Rd d → Cq q) = ∫⁻ x, ∑ j, ‖g j x‖ₑ ^ 2 := by
  rw [dirichlet_eq (Lp.memLp φ),
    Kinetic.dirichlet_eq ⟨Lp.memLp φ, hg, isWeakGradient_iff.2 hw⟩,
    lintegral_finsetSum' _ fun j _ => (hg j).aestronglyMeasurable.eNorm.pow_const 2]

/-- **The two infima agree**: `T_S` is half of `slaterInf`, for every function `ρ`. -/
theorem TS_eq (ρ : Rd d → ℝ) : TS q N ρ = 1 / 2 * slaterInf q N ρ := by
  have h2 : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have h2' : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  simp_rw [slaterInf, ENNReal.mul_iInf_of_ne h2 h2']
  refine le_antisymm (le_iInf₂ fun ψ hψ => ?_) ?_
  · by_cases hT : slaterKinetic ψ = ⊤
    · rw [hT, ENNReal.mul_top h2]
      exact le_top
    have h3 (i : Fin N) : Kinetic.MemH1 (ψ i : Rd d → Cq q) := by
      rw [← Kinetic.dirichlet_lt_top_iff, ← dirichlet_eq (Lp.memLp (ψ i))]
      exact lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.1 hT i (Finset.mem_univ i))
    choose g hg using h3
    have hw (i : Fin N) := isWeakGradient_iff.1 (hg i).integral_eq
    refine iInf_le_of_le ψ (iInf_le_of_le hψ.orthonormal (iInf_le_of_le hψ.density
      (iInf_le_of_le g (iInf_le_of_le (fun i => (hg i).memLp_grad) (iInf_le_of_le hw ?_)))))
    rw [slaterKinetic, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [dirichlet_eq_lintegral (hg i).memLp_grad (hw i)])
  · refine le_iInf fun φ => le_iInf fun ho => le_iInf fun hd => le_iInf fun g => le_iInf fun hg =>
      le_iInf fun hw => iInf₂_le_of_le φ ⟨ho, hd⟩ ?_
    rw [slaterKinetic, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [dirichlet_eq_lintegral (hg i) (hw i)])

/-- Changing `ρ` where it is negative gives an admissible density of the project. -/
theorem admissible_max {ρ : Rd d → ℝ} (hs : MemLp (fun x => √(ρ x)) 2 volume) {g : Rd d → Rd d}
    (hg : MemLp g 2 volume) (hw : ∀ j, IsWeakPartial j (fun x => √(ρ x)) fun x => g x j) :
    Admissible (fun x => max (ρ x) 0) fun j x => g x j := by
  have h1 : (fun x => √(max (ρ x) 0)) = fun x => √(ρ x) := by
    funext x
    rcases le_total 0 (ρ x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  refine ⟨fun x => le_max_right _ _, h1 ▸ hs, fun j => ?_, h1 ▸ isWeakGradient_iff.2 hw⟩
  refine hg.of_le ?_ (.of_forall fun x => PiLp.norm_apply_le (g x) j)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable

/-- The gradient term of the project is `∫ |g|²`, as a real number. -/
theorem sum_integral_sq_eq {g : Rd d → Rd d} (hg : MemLp g 2 volume) :
    ∑ j, ∫ x, g x j ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h1 (j : Fin d) : MemLp (fun x => g x j) 2 volume :=
    hg.of_le ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable) (.of_forall fun x => PiLp.norm_apply_le (g x) j)
  rw [← integral_finsetSum _ fun j _ => (h1 j).integrable_sq]
  exact integral_congr_ae (.of_forall fun x => (EuclideanSpace.real_norm_sq_eq (g x)).symm)

/-- `∫ f ≤ ∫⁻ f` for `f ≥ 0`, with equality if `f` is integrable. -/
theorem ofReal_integral_le {f : Rd d → ℝ} (h0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  by_cases h : Integrable f
  · exact (ofReal_integral_eq_lintegral_ofReal h (.of_forall h0)).le
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

/-! ## The proof -/

/-- The bound for `T_S` between real numbers inside `[0, ∞]`. -/
theorem TS_le_ofReal (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q →
    ∀ N : ℕ, 1 ≤ N → ∀ ρ : Rd d → ℝ, (∀ᵐ x, 0 ≤ ρ x) → MemLp (fun x => √(ρ x)) 2 volume →
      ∀ g : Rd d → Rd d, MemLp g 2 volume →
      (∀ j, IsWeakPartial j (fun x => √(ρ x)) fun x => g x j) → ∫ x, ρ x = N →
        TS q N ρ ≤ ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d *
          (∫ x, max (ρ x) 0 ^ (1 + (2 : ℝ) / d)) + C * ∫ x, ‖g x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := toleranceHeadline d hd ε hε
  refine ⟨(C / 2).toNNReal, fun q hq N hN ρ h0 hs g hg hw hm => ?_⟩
  have hmax : (fun x => max (ρ x) 0) =ᵐ[volume] ρ := h0.mono fun x hx => max_eq_left hx
  obtain ⟨ψ, hψ, hT, hle⟩ := hC q hq N hN _ _ (admissible_max hs hg hw)
    ((integral_congr_ae hmax).trans hm)
  have hψ' : IsSlater ψ ρ := by
    refine ⟨hψ.orthonormal, ?_⟩
    filter_upwards [hψ.density, hmax] with x h1 h2
    rw [h1, h2]
  rw [sum_integral_sq_eq hg] at hle
  have hP : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [TS_eq]
  calc 1 / 2 * slaterInf q N ρ ≤ 1 / 2 * slaterKinetic ψ := by
        gcongr
        exact iInf₂_le ψ hψ'
    _ = ENNReal.ofReal (1 / 2 * (slaterKinetic ψ).toReal) := by
        rw [ENNReal.ofReal_mul (by norm_num), ← h2, ENNReal.ofReal_toReal hT]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : C / 2 * ∫ x, ‖g x‖ ^ 2 ≤ ((C / 2).toNNReal : ℝ) * ∫ x, ‖g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) hP
        rw [B, tfConst_eq_cTF] at hle
        linarith

/-- **The second statement holds**, by `Determinant.toleranceHeadline`. -/
theorem statement_holds : Statement := by
  intro d hd q hq ε hε
  obtain ⟨C, hC⟩ := TS_le_ofReal hd hε
  refine ⟨C, fun N hN ρ h0 hs g hg hw hm => (hC q hq N hN ρ h0 hs g hg hw hm).trans ?_⟩
  have hc := cTF_nonneg d
  have hK : 0 ≤ (1 + ε) * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d := by positivity
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_mul hK]
    gcongr
    refine (ofReal_integral_le fun x => by positivity).trans (le_of_eq ?_)
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by positivity), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  · rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    refine (ofReal_integral_le fun x => sq_nonneg _).trans (le_of_eq ?_)
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The same bound between real numbers.**  All quantities are finite, in particular
`∫ ρ^(1+2/d)`, and the constant does not depend on `q`. -/
theorem statement_real (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N → ∀ ρ : Rd d → ℝ, (∀ᵐ x, 0 ≤ ρ x) →
      MemLp (fun x => √(ρ x)) 2 volume → ∀ g : Rd d → Rd d, MemLp g 2 volume →
      (∀ j, IsWeakPartial j (fun x => √(ρ x)) fun x => g x j) → ∫ x, ρ x = N →
        TS q N ρ ≠ ⊤ ∧ Integrable (fun x => ρ x ^ (1 + (2 : ℝ) / d)) ∧
          Integrable (fun x => ‖g x‖ ^ 2) ∧
          (TS q N ρ).toReal ≤ (1 + ε) * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d *
            (∫ x, ρ x ^ (1 + (2 : ℝ) / d)) + C * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := TS_le_ofReal hd hε
  refine ⟨C, C.coe_nonneg, fun q hq N hN ρ h0 hs g hg hw hm => ?_⟩
  have h := hC q hq N hN ρ h0 hs g hg hw hm
  have hmax : (fun x => max (ρ x) 0 ^ (1 + (2 : ℝ) / d)) =ᵐ[volume]
      fun x => ρ x ^ (1 + (2 : ℝ) / d) := h0.mono fun x hx => by simp only [max_eq_left hx]
  have hc := cTF_nonneg d
  have hR : 0 ≤ (1 + ε) * (q : ℝ) ^ (-(2 : ℝ) / d) * cTF d *
      (∫ x, max (ρ x) 0 ^ (1 + (2 : ℝ) / d)) + C * ∫ x, ‖g x‖ ^ 2 := by
    have h1 : 0 ≤ ∫ x, max (ρ x) 0 ^ (1 + (2 : ℝ) / d) := integral_nonneg fun x => by positivity
    positivity
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h, ?_, hg.integrable_norm_pow two_ne_zero, ?_⟩
  · exact ((mainTheorem d hd).1 _ _ (admissible_max hs hg hw)).congr hmax
  · rw [← integral_congr_ae hmax]
    exact ENNReal.toReal_le_of_le_ofReal hR h

end Determinant.PC5584

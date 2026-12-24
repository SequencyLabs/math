/-
The Slater determinant made from a cut field.
-/
module

public import Determinant.Finish.Complete

/-!
# The Slater determinant made from a cut field

`exists_slater_of_cutData`: the operator `D = c⁻¹ (1 - ∫ U Uᵀ)` has trace `N` and is close to one.
The second field `y` with the Gram matrix `D`, orthogonal to `U`, completes `U` to the orthonormal
functions `U + i √(c ρ') y`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant.Finish

variable {d N n : ℕ}

/-- The operator `c⁻¹ (1 - ∫ U Uᵀ)`. -/
def defect (U : Rd d → Vec N) (c : ℝ) : Vec N →L[ℝ] Vec N := c⁻¹ • (1 - gramL U)

namespace CutData

variable {ρ θ : Rd d → ℝ} {θ₀ c : ℝ} {U : Rd d → Vec N} {Y : Rd d → Vec n}

/-- The matrix elements of `defect U c`. -/
theorem inner_defect (U : Rd d → Vec N) (c : ℝ) (a b : Vec N) :
    ⟪a, defect U c b⟫_ℝ = c⁻¹ * (⟪a, b⟫_ℝ - ⟪a, gramL U b⟫_ℝ) := by
  change ⟪a, c⁻¹ • (b - gramL U b)⟫_ℝ = _
  rw [inner_smul_right, inner_sub_right]

/-- `defect U c` is symmetric. -/
theorem defect_symm (H : CutData N ρ θ θ₀ c U Y) (a b : Vec N) :
    ⟪defect U c a, b⟫_ℝ = ⟪a, defect U c b⟫_ℝ := by
  rw [real_inner_comm, inner_defect, inner_defect, real_inner_comm b a, ← gramL_symm H.memLp_U a b,
    real_inner_comm (gramL U a) b]

/-- `defect U c` has the trace `N`. -/
theorem trace_defect (H : CutData N ρ θ θ₀ c U Y) :
    LinearMap.trace ℝ (Vec N) (defect U c : Vec N →ₗ[ℝ] Vec N) = N := by
  have h1 : (defect U c : Vec N →ₗ[ℝ] Vec N) =
      c⁻¹ • (LinearMap.id - (gramL U : Vec N →ₗ[ℝ] Vec N)) := by ext x; simp [defect]
  rw [h1, map_smul, map_sub, trace_gramL H.memLp_U, H.integral_norm_sq_U, LinearMap.trace_id]
  have := H.hc.ne'
  simp
  field_simp
  ring

/-- `defect U c` is close to one if the Gram matrix of `U` is close to `1 - c`. -/
theorem norm_defect_sub_one_le (H : CutData N ρ θ θ₀ c U Y) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ a : Vec N, |(∫ x, ⟪a, U x⟫_ℝ ^ 2) - (1 - c) * ‖a‖ ^ 2| ≤ c₀ * c * ‖a‖ ^ 2) :
    ‖defect U c - 1‖ ≤ c₀ := by
  refine norm_le_of_quadratic (fun a b => ?_) hc₀ fun a => ?_
  · change ⟪defect U c a - a, b⟫_ℝ = ⟪a, defect U c b - b⟫_ℝ
    rw [inner_sub_left, inner_sub_right, H.defect_symm]
  · have hc := H.hc
    have h2 : ⟪a, (defect U c - 1) a⟫_ℝ =
        -(c⁻¹ * ((∫ x, ⟪a, U x⟫_ℝ ^ 2) - (1 - c) * ‖a‖ ^ 2)) := by
      change ⟪a, defect U c a - a⟫_ℝ = _
      rw [inner_sub_right, inner_defect, inner_gramL H.memLp_U, real_inner_self_eq_norm_sq]
      simp_rw [← sq]
      field_simp
      ring
    rw [h2, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
    refine (h a).trans (le_of_eq (by ring))

/-- The source field `c^(-1/2) sin θ Y` of the density `ρ'` has the energy of `sin θ Y`, up to the
factor `c⁻¹`. -/
theorem ofReal_mul_energy_source_le (H : CutData N ρ θ θ₀ c U Y) :
    ENNReal.ofReal c * energy (fun x => (√c)⁻¹ • Real.sin (θ x) • Y x) ≤
      energy fun x => Real.sin (θ x) • Y x := by
  refine (mul_le_mul_right (energy_const_smul_le H.memLp_sin_Y _) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul H.hc.le, inv_pow, H.sqrt_c_sq, mul_inv_cancel₀ H.hc.ne',
    ENNReal.ofReal_one, one_mul]

/-- The energy of `√ρ' v̂` is that of `tan θ₀ U`, up to the factor `c⁻¹`. -/
theorem ofReal_mul_energy_fieldCut_le (H : CutData N ρ θ θ₀ c U Y) :
    ENNReal.ofReal c * energy (fun x => √(densCut ρ θ c x) • fieldCut ρ θ θ₀ U x) ≤
      ENNReal.ofReal (Real.tan θ₀ ^ 2) * energy U := by
  simp_rw [H.sqrt_smul_fieldCut]
  refine (mul_le_mul_right (energy_const_smul_le H.memLp_U _) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul H.hc.le, mul_pow, inv_pow, H.sqrt_c_sq,
    mul_inv_cancel_left₀ H.hc.ne']

/-- **Completion.**  If the Gram matrix of `U` is close to `1 - c` and that of `sin θ Y` is small,
then there is a Slater determinant with density `ρ` whose energy is that of `U`, up to multiples of
the energies of `sin θ Y` and `tan θ₀ U`. -/
theorem exists_slater (H : CutData N ρ θ θ₀ c U Y) {η c₀ C : ℝ} (hc₀ : 0 ≤ c₀)
    (hstep : StepAt η c₀ C N)
    (hY : ∀ b : Vec n, ∫ x, Real.sin (θ x) ^ 2 * ⟪b, Y x⟫_ℝ ^ 2 ≤ η * c * ‖b‖ ^ 2)
    (hlow : ∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ c⁻¹ * Real.tan θ₀ ^ 2 * ∫ x, ⟪b, U x⟫_ℝ ^ 2)
    (hup : ∀ b : Vec N, c⁻¹ * Real.tan θ₀ ^ 2 * ∫ x, ⟪b, U x⟫_ℝ ^ 2 ≤ 2 * ‖b‖ ^ 2)
    (hU : ∀ a : Vec N, |(∫ x, ⟪a, U x⟫_ℝ ^ 2) - (1 - c) * ‖a‖ ^ 2| ≤ c₀ * c * ‖a‖ ^ 2) :
    ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ energy U + ENNReal.ofReal C *
        (energy (fun x => Real.sin (θ x) • Y x) + ENNReal.ofReal (Real.tan θ₀ ^ 2) * energy U) := by
  have hc := H.hc
  have hρ' := H.measurable_densCut
  have h0' := H.densCut_nonneg
  have hs' := H.memLp_sqrt_densCut
  have hZ : Measurable fun x => (√c)⁻¹ • Real.sin (θ x) • Y x :=
    (H.hθ.sin.smul H.hY).const_smul (√c)⁻¹
  obtain ⟨y, hy, hy1, hyg, hyc, hyE⟩ := hstep d (densCut ρ θ c) hρ' h0' hs'
    (H.integrable_sin.const_mul _) H.integral_densCut n
    (fun x => (√c)⁻¹ • Real.sin (θ x) • Y x) hZ
    (fun x => by
      rw [H.sqrt_densCut, norm_smul, norm_smul, H.nY, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_of_pos (H.sin_pos x)]
      ring)
    (fun b => by
      have h1 (x : Rd d) : ⟪b, (√c)⁻¹ • Real.sin (θ x) • Y x⟫_ℝ ^ 2 =
          c⁻¹ * (Real.sin (θ x) ^ 2 * ⟪b, Y x⟫_ℝ ^ 2) := by
        rw [inner_smul_right, inner_smul_right, mul_pow, mul_pow, inv_pow, H.sqrt_c_sq]
      simp_rw [h1]
      rw [integral_const_mul, inv_mul_le_iff₀ hc]
      exact (hY b).trans (le_of_eq (by ring)))
    (fieldCut ρ θ θ₀ U) H.measurable_fieldCut H.norm_fieldCut_le
    (fun b => by rw [H.gram_fieldCut]; exact hlow b) (fun b => by rw [H.gram_fieldCut]; exact hup b)
    (defect U c) H.defect_symm H.trace_defect (H.norm_defect_sub_one_le hc₀ hU)
  have hcomp {f g : Rd d → Vec N} (j k : Fin N) :
      ∫ x, (√(densCut ρ θ c x) • f x) j * (√(densCut ρ θ c x) • g x) k =
        ∫ x, ⟪(EuclideanSpace.single j 1 : Vec N), f x⟫_ℝ *
          ⟪(EuclideanSpace.single k 1 : Vec N), g x⟫_ℝ ∂dens (densCut ρ θ c) := by
    rw [← integral_smul_components hρ' h0']
    simp_rw [inner_single_one]
  have hr : (√c)⁻¹ * Real.tan θ₀ ≠ 0 :=
    (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hc)) H.tan_pos).ne'
  have hcross (j k : Fin N) : ∫ x, (√(densCut ρ θ c x) • y x) j * U x k = 0 := by
    have h1 := hcomp (f := y) (g := fieldCut ρ θ θ₀ U) j k
    rw [hyc] at h1
    simp_rw [H.sqrt_smul_fieldCut] at h1
    have h2 (x : Rd d) : (√(densCut ρ θ c x) • y x) j * (((√c)⁻¹ * Real.tan θ₀) • U x) k =
        ((√c)⁻¹ * Real.tan θ₀) * ((√(densCut ρ θ c x) • y x) j * U x k) := by
      have h3 : (((√c)⁻¹ * Real.tan θ₀) • U x) k = (√c)⁻¹ * Real.tan θ₀ * U x k := rfl
      rw [h3]; ring
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hr
  obtain ⟨ψ, hψ, hψE⟩ := exists_slater_of_fields (s := 1) (t := √c) (ρ := ρ) H.memLp_U
    (memLp_sqrt_smul hs' hy hy1) (.of_forall fun x => by
      rw [norm_sqrt_smul hy1, H.sqrt_c_sq, H.nU, Real.sq_sqrt (h0' x), mul_pow,
        Real.sq_sqrt (H.h0 x), densCut, mul_inv_cancel_left₀ hc.ne', Real.cos_sq']
      ring)
    (fun j k => by
      rw [hcomp, hyg, inner_defect, inner_gramL H.memLp_U, H.sqrt_c_sq, ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_pow, one_mul, one_mul]
      simp_rw [inner_single_one]
      rw [add_sub_cancel, PiLp.single_apply])
    (fun j k => by
      rw [hcross]
      exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (hcross k j))
  refine ⟨ψ, hψ, hψE.trans ?_⟩
  rw [one_pow, ENNReal.ofReal_one, one_mul, H.sqrt_c_sq]
  refine add_le_add le_rfl ((mul_le_mul_right hyE _).trans ?_)
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_right
    (add_le_add H.ofReal_mul_energy_source_le H.ofReal_mul_energy_fieldCut_le) _

end CutData

end Determinant.Finish

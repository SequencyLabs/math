/-
Completion of a field that is shorter than the square root of the density.
-/
module

public import Determinant.Finish.Gram

/-!
# Completion of a cut field

Let `U` have the length `√ρ cos θ` with an angle `θ₀ ≤ θ ≤ π/2`, and let the Gram matrix of `U` be
close to `1 - c`, where `c N = ∫ ρ sin² θ`.  The second field, applied to the density
`ρ' = c⁻¹ ρ sin² θ`, gives a unit field `y` such that the functions `U + i √(c ρ') y` are
orthonormal with density `ρ` (`exists_slater_of_cutData`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant.Finish

/-- The conclusion of `second_step` for one value of `N`. -/
def StepAt (η c₀ C : ℝ) (N : ℕ) : Prop :=
  ∀ (d : ℕ) (ρ : Rd d → ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
      MemLp (fun x => √(ρ x)) 2 volume → Integrable ρ → ∫ x, ρ x = N →
      ∀ (n : ℕ) (Y : Rd d → Vec n), Measurable Y → (∀ x, ‖Y x‖ = √(ρ x)) →
      (∀ b : Vec n, ∫ x, ⟪b, Y x⟫_ℝ ^ 2 ≤ η * ‖b‖ ^ 2) →
      ∀ v : Rd d → Vec N, Measurable v → (∀ x, ‖v x‖ ≤ 1) →
      (∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ) →
      (∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ ≤ 2 * ‖b‖ ^ 2) →
      ∀ D : Vec N →L[ℝ] Vec N, (∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = N → ‖D - 1‖ ≤ c₀ →
      ∃ y : Rd d → Vec N, Measurable y ∧ (∀ x, ‖y x‖ = 1) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, y x⟫_ℝ ∂dens ρ = ⟪a, D b⟫_ℝ) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, v x⟫_ℝ ∂dens ρ = 0) ∧
        energy (fun x => √(ρ x) • y x) ≤
          ENNReal.ofReal C * (energy Y + energy fun x => √(ρ x) • v x)

variable {d N n : ℕ}

/-- A density `ρ`, an angle `θ₀ ≤ θ ≤ π/2`, the number `c = N⁻¹ ∫ ρ sin² θ`, a field `U` of length
`√ρ cos θ` and a field `Y` of length `√ρ`. -/
structure CutData (N : ℕ) (ρ θ : Rd d → ℝ) (θ₀ c : ℝ) (U : Rd d → Vec N) (Y : Rd d → Vec n) :
    Prop where
  hρ : Measurable ρ
  h0 : ∀ x, 0 ≤ ρ x
  hs : MemLp (fun x => √(ρ x)) 2 volume
  mass : ∫ x, ρ x = N
  hθ : Measurable θ
  pos : 0 < θ₀
  lt : θ₀ < Real.pi / 2
  ge : ∀ x, θ₀ ≤ θ x
  le : ∀ x, θ x ≤ Real.pi / 2
  hc : 0 < c
  c_eq : ∫ x, ρ x * Real.sin (θ x) ^ 2 = c * N
  hU : Measurable U
  nU : ∀ x, ‖U x‖ = √(ρ x) * Real.cos (θ x)
  hY : Measurable Y
  nY : ∀ x, ‖Y x‖ = √(ρ x)

/-- The density `c⁻¹ ρ sin² θ`. -/
def densCut (ρ θ : Rd d → ℝ) (c : ℝ) (x : Rd d) : ℝ := c⁻¹ * (ρ x * Real.sin (θ x) ^ 2)

/-- The field `tan θ₀ cot θ U / |U|`. -/
def fieldCut (ρ θ : Rd d → ℝ) (θ₀ : ℝ) (U : Rd d → Vec N) (x : Rd d) : Vec N :=
  (Real.tan θ₀ / (√(ρ x) * Real.sin (θ x))) • U x

namespace CutData

variable {ρ θ : Rd d → ℝ} {θ₀ c : ℝ} {U : Rd d → Vec N} {Y : Rd d → Vec n}

/-- `sin θ > 0`. -/
theorem sin_pos (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) : 0 < Real.sin (θ x) :=
  Real.sin_pos_of_pos_of_lt_pi (H.pos.trans_le (H.ge x))
    (by linarith [H.le x, Real.pi_pos])

/-- `cos θ ≥ 0`. -/
theorem cos_nonneg (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) : 0 ≤ Real.cos (θ x) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [H.pos, H.ge x, Real.pi_pos], H.le x⟩

/-- `tan θ₀ > 0`. -/
theorem tan_pos (H : CutData N ρ θ θ₀ c U Y) : 0 < Real.tan θ₀ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two H.pos H.lt

/-- The density `ρ` is integrable. -/
theorem integrable (H : CutData N ρ θ θ₀ c U Y) : Integrable ρ :=
  H.hs.integrable_sq.congr (.of_forall fun x => Real.sq_sqrt (H.h0 x))

/-- `ρ sin² θ` is integrable. -/
theorem integrable_sin (H : CutData N ρ θ θ₀ c U Y) :
    Integrable fun x => ρ x * Real.sin (θ x) ^ 2 := by
  refine H.integrable.mul_bdd (c := 1) (H.hθ.sin.pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Real.sin_sq_le_one _

/-- The density `ρ'` is nonnegative. -/
theorem densCut_nonneg (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) : 0 ≤ densCut ρ θ c x :=
  mul_nonneg (inv_nonneg.2 H.hc.le) (mul_nonneg (H.h0 x) (sq_nonneg _))

/-- The density `ρ'` is measurable. -/
theorem measurable_densCut (H : CutData N ρ θ θ₀ c U Y) : Measurable (densCut ρ θ c) :=
  (H.hρ.mul (H.hθ.sin.pow_const 2)).const_mul _

/-- `√ρ' = c^(-1/2) √ρ sin θ`. -/
theorem sqrt_densCut (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) :
    √(densCut ρ θ c x) = (√c)⁻¹ * (√(ρ x) * Real.sin (θ x)) := by
  rw [densCut, Real.sqrt_mul (inv_nonneg.2 H.hc.le), Real.sqrt_inv, Real.sqrt_mul (H.h0 x),
    Real.sqrt_sq (H.sin_pos x).le]

/-- `√ρ'` is square integrable. -/
theorem memLp_sqrt_densCut (H : CutData N ρ θ θ₀ c U Y) :
    MemLp (fun x => √(densCut ρ θ c x)) 2 volume := by
  refine H.hs.of_le_mul (c := (√c)⁻¹) H.measurable_densCut.sqrt.aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h := (H.sin_pos x).le
  rw [H.sqrt_densCut, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sin_le_one _)

/-- The density `ρ'` has the mass `N`. -/
theorem integral_densCut (H : CutData N ρ θ θ₀ c U Y) : ∫ x, densCut ρ θ c x = N := by
  simp only [densCut, integral_const_mul]
  rw [H.c_eq, inv_mul_cancel_left₀ H.hc.ne']

/-- `U` is square integrable. -/
theorem memLp_U (H : CutData N ρ θ θ₀ c U Y) : MemLp U 2 volume := by
  refine H.hs.of_le_mul (c := 1) H.hU.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [H.nU, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)

/-- `Y` is square integrable. -/
theorem memLp_Y (H : CutData N ρ θ θ₀ c U Y) : MemLp Y 2 volume := by
  refine H.hs.of_le_mul (c := 1) H.hY.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [H.nY, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `sin θ Y` is square integrable. -/
theorem memLp_sin_Y (H : CutData N ρ θ θ₀ c U Y) :
    MemLp (fun x => Real.sin (θ x) • Y x) 2 volume := by
  refine H.memLp_Y.of_le_mul (c := 1) (H.hθ.sin.smul H.hY).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_smul]
  gcongr
  exact Real.abs_sin_le_one _

/-- `∫ |U|² = (1 - c) N`. -/
theorem integral_norm_sq_U (H : CutData N ρ θ θ₀ c U Y) :
    ∫ x, ‖U x‖ ^ 2 = (1 - c) * N := by
  have h1 (x : Rd d) : ‖U x‖ ^ 2 = ρ x - ρ x * Real.sin (θ x) ^ 2 := by
    rw [H.nU, mul_pow, Real.sq_sqrt (H.h0 x), Real.cos_sq']; ring
  simp_rw [h1]
  rw [integral_sub H.integrable H.integrable_sin, H.mass, H.c_eq]
  ring

/-- The field `v̂` is measurable. -/
theorem measurable_fieldCut (H : CutData N ρ θ θ₀ c U Y) : Measurable (fieldCut ρ θ θ₀ U) :=
  (measurable_const.div (H.hρ.sqrt.mul H.hθ.sin)).smul H.hU

/-- `tan θ₀ cot θ ≤ 1`. -/
theorem norm_fieldCut_le (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) :
    ‖fieldCut ρ θ θ₀ U x‖ ≤ 1 := by
  have h1 := H.sin_pos x
  have h2 := H.tan_pos
  have h3 : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [H.pos, Real.pi_pos], H.lt⟩
  rw [fieldCut, norm_smul, H.nU, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases (Real.sqrt_nonneg (ρ x)).eq_or_lt with h4 | h4
  · rw [← h4]; simp
  have h5 : Real.tan θ₀ * Real.cos (θ x) ≤ Real.sin (θ x) := by
    have h6 : 0 ≤ Real.sin (θ x - θ₀) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [H.ge x]) (by linarith [H.le x, H.pos, Real.pi_pos])
    rw [Real.sin_sub] at h6
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ h3]
    linarith
  calc Real.tan θ₀ / (√(ρ x) * Real.sin (θ x)) * (√(ρ x) * Real.cos (θ x))
      = Real.tan θ₀ * Real.cos (θ x) / Real.sin (θ x) := by field_simp
    _ ≤ 1 := (div_le_one h1).2 h5

/-- `√ρ' v̂` is a multiple of `U`. -/
theorem sqrt_smul_fieldCut (H : CutData N ρ θ θ₀ c U Y) (x : Rd d) :
    √(densCut ρ θ c x) • fieldCut ρ θ θ₀ U x = ((√c)⁻¹ * Real.tan θ₀) • U x := by
  rcases (Real.sqrt_nonneg (ρ x)).eq_or_lt with h4 | h4
  · have h5 : U x = 0 := norm_eq_zero.1 (by rw [H.nU, ← h4, zero_mul])
    rw [fieldCut, h5, smul_zero, smul_zero, smul_zero]
  · rw [fieldCut, H.sqrt_densCut, smul_smul]
    have h1 := (H.sin_pos x).ne'
    congr 1
    field_simp

/-- `(√c)² = c`. -/
theorem sqrt_c_sq (H : CutData N ρ θ θ₀ c U Y) : √c ^ 2 = c := Real.sq_sqrt H.hc.le

/-- The Gram matrix of `v̂` with respect to `ρ' dx`. -/
theorem gram_fieldCut (H : CutData N ρ θ θ₀ c U Y) (b : Vec N) :
    ∫ x, ⟪b, fieldCut ρ θ θ₀ U x⟫_ℝ ^ 2 ∂dens (densCut ρ θ c) =
      c⁻¹ * Real.tan θ₀ ^ 2 * ∫ x, ⟪b, U x⟫_ℝ ^ 2 := by
  have h := integral_smul_components H.measurable_densCut H.densCut_nonneg (fieldCut ρ θ θ₀ U)
    (fieldCut ρ θ θ₀ U) b b
  simp_rw [H.sqrt_smul_fieldCut, ← sq] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [inner_smul_right, mul_pow, mul_pow, inv_pow, H.sqrt_c_sq]

end CutData

end Determinant.Finish

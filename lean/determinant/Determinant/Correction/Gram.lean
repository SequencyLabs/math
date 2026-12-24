/-
Gram operators of bounded vector fields.
-/
module

public import Determinant.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gram operators

`gram μ f g` is the operator on `ℝᴺ` with `⟪a, gram μ f g b⟫ = ∫ ⟪a, f⟫ ⟪b, g⟫ dμ`.  We also bound
operator norms by bilinear forms, and by the quadratic form for symmetric operators.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace Determinant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}

/-- The Gram operator `∫ f(x) ⟪g(x), ·⟫ dμ(x)`. -/
def gram (μ : Measure Ω) (f g : Ω → Vec N) : Vec N →L[ℝ] Vec N := ∫ x, rankOne ℝ (f x) (g x) ∂μ

/-- A measurable field with values in the unit ball. -/
structure UnitBdd (μ : Measure Ω) (f : Ω → Vec N) : Prop where
  meas : AEStronglyMeasurable f μ
  norm_le : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1

section

variable [IsFiniteMeasure μ] {f g : Ω → Vec N}

/-- The integrand of the Gram operator is integrable. -/
theorem integrable_rankOne (hf : UnitBdd μ f) (hg : UnitBdd μ g) :
    Integrable (fun x => rankOne ℝ (f x) (g x)) μ := by
  have hc : Continuous fun p : Vec N × Vec N => rankOne ℝ p.1 p.2 :=
    ((rankOne ℝ (E := Vec N) (F := Vec N)).continuous.comp continuous_fst).clm_apply continuous_snd
  have hp : AEStronglyMeasurable (fun x => (f x, g x)) μ := hf.meas.prodMk hg.meas
  have hm : AEStronglyMeasurable (fun x => rankOne ℝ (f x) (g x)) μ :=
    Continuous.comp_aestronglyMeasurable (g := fun p : Vec N × Vec N => rankOne ℝ p.1 p.2)
      (f := fun x => (f x, g x)) hc hp
  refine Integrable.of_bound hm 1 ?_
  filter_upwards [hf.norm_le, hg.norm_le] with x h1 h2
  rw [norm_rankOne]
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The bilinear form of the Gram operator. -/
theorem inner_gram (hf : UnitBdd μ f) (hg : UnitBdd μ g) (a b : Vec N) :
    ⟪a, gram μ f g b⟫_ℝ = ∫ x, ⟪a, f x⟫_ℝ * ⟪b, g x⟫_ℝ ∂μ := by
  have hi := integrable_rankOne hf hg
  rw [gram, ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [rankOne_apply, inner_smul_right]
  rw [mul_comm, real_inner_comm b]

/-- `gram μ f f` is symmetric. -/
theorem gram_symm (hf : UnitBdd μ f) (a b : Vec N) :
    ⟪gram μ f f a, b⟫_ℝ = ⟪a, gram μ f f b⟫_ℝ := by
  rw [real_inner_comm, inner_gram hf hf, inner_gram hf hf]
  simp only [mul_comm]

/-- The trace of `gram μ f f` is `∫ ‖f‖²`, here for a unit field. -/
theorem trace_gram (hf : AEStronglyMeasurable f μ) (h1 : ∀ᵐ x ∂μ, ‖f x‖ = 1) :
    LinearMap.trace ℝ (Vec N) (gram μ f f : Vec N →ₗ[ℝ] Vec N) = μ.real Set.univ := by
  have hb : UnitBdd μ f := ⟨hf, h1.mono fun x hx => hx.le⟩
  let L : (Vec N →L[ℝ] Vec N) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (Vec N)) ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hL : ∀ A : Vec N →L[ℝ] Vec N, L A = LinearMap.trace ℝ (Vec N) (A : Vec N →ₗ[ℝ] Vec N) :=
    fun A => rfl
  rw [← hL, gram, ← L.integral_comp_comm (integrable_rankOne hb hb)]
  have : (fun x => L (rankOne ℝ (f x) (f x))) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with x hx
    rw [hL, trace_rankOne, real_inner_self_eq_norm_sq, hx, one_pow]
  rw [integral_congr_ae this]
  simp

end

/-- An operator norm bound from a bound of the bilinear form. -/
theorem opNorm_le_of_inner {A : Vec N →L[ℝ] Vec N} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, |⟪a, A b⟫_ℝ| ≤ C * (‖a‖ * ‖b‖)) : ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy => ?_
  have := (abs_le.1 (h y x)).2
  rw [hx, hy, mul_one, mul_one, real_inner_comm] at this
  exact this

/-- Polarization: for a symmetric operator the quadratic form controls the bilinear form. -/
theorem abs_inner_le_of_symm {A : Vec N →L[ℝ] Vec N} {C : ℝ}
    (hA : ∀ a b, ⟪A a, b⟫_ℝ = ⟪a, A b⟫_ℝ) (h : ∀ a, |⟪a, A a⟫_ℝ| ≤ C * ‖a‖ ^ 2) (a b : Vec N) :
    |⟪a, A b⟫_ℝ| ≤ C * (‖a‖ * ‖b‖) := by
  have key : ∀ a b : Vec N, ‖a‖ = 1 → ‖b‖ = 1 → |⟪a, A b⟫_ℝ| ≤ C := by
    intro a b ha hb
    have e : 4 * ⟪a, A b⟫_ℝ = ⟪a + b, A (a + b)⟫_ℝ - ⟪a - b, A (a - b)⟫_ℝ := by
      have : ⟪b, A a⟫_ℝ = ⟪a, A b⟫_ℝ := by rw [← hA, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, this]
      ring
    have h1 := abs_le.1 (h (a + b))
    have h2 := abs_le.1 (h (a - b))
    have p := parallelogram_law_with_norm ℝ a b
    have p' : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by rw [ha, hb] at p; linarith
    have p2 : C * ‖a + b‖ ^ 2 + C * ‖a - b‖ ^ 2 = 4 * C := by rw [← mul_add, p']; ring
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have := key (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (by simp [norm_smul, ha'.ne'])
    (by simp [norm_smul, hb'.ne'])
  rw [map_smul, inner_smul_left, inner_smul_right, abs_mul, abs_mul, RCLike.conj_to_real,
    abs_of_pos (inv_pos.2 ha'), abs_of_pos (inv_pos.2 hb'), ← mul_assoc, ← mul_inv,
    inv_mul_le_iff₀ (mul_pos ha' hb')] at this
  linarith

/-- For a symmetric operator the quadratic form controls the norm. -/
theorem opNorm_le_of_symm {A : Vec N →L[ℝ] Vec N} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ = ⟪a, A b⟫_ℝ) (h : ∀ a, |⟪a, A a⟫_ℝ| ≤ C * ‖a‖ ^ 2) : ‖A‖ ≤ C :=
  opNorm_le_of_inner hC (abs_inner_le_of_symm hA h)

end Determinant

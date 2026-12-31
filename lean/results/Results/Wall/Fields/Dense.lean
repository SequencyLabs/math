import Results.Wall.Fields.Det
import Results.Wall.Fields.Relations

/-! Package A1: the smeared annihilator as an integral of the field, Bessel's inequality and the
empty determinant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Results.Wall.FieldsAux

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} [SigmaFinite μ] {n : ℕ}

section Ket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `conj f · G` is integrable. -/
theorem integrable_conj_smul (f : Lp ℂ 2 μ) (G : Lp H 2 μ) :
    Integrable (fun x => conj (f x) • G x) μ := by
  have h : Integrable (fun x => ‖f x‖ * ‖G x‖) μ :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp G).norm
  refine h.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)).smul (Lp.aestronglyMeasurable G)
  · rw [norm_smul, RCLike.norm_conj]

/-- `(f ⊗ ·)* G = ∫ conj f(x) G(x)`. -/
theorem adjoint_fket_apply (f : Lp ℂ 2 μ) (G : Lp H 2 μ) :
    ContinuousLinearMap.adjoint (fket (H := H) f) G = ∫ x, conj (f x) • G x ∂μ := by
  refine ext_inner_left ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_ket,
    ← integral_inner (integrable_conj_smul f G)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (inner_smul_right _ _ _).symm

/-- The inner product of two tensor products. -/
theorem inner_fket_fket (e e' : Lp ℂ 2 μ) (h h' : H) :
    (inner ℂ (fket e h) (fket e' h') : ℂ) = inner ℂ e e' * inner ℂ h h' := by
  rw [← ContinuousLinearMap.adjoint_inner_right, bra_ket, inner_smul_right]

/-- Bessel's inequality for the maps `h ↦ e_i ⊗ h`. -/
theorem sum_norm_adjoint_fket_sq_le {m : ℕ} {e : Fin m → Lp ℂ 2 μ}
    (he : Orthonormal ℂ e) (G : Lp H 2 μ) :
    ∑ i, ‖ContinuousLinearMap.adjoint (fket (H := H) (e i)) G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  set h : Fin m → H := fun i => ContinuousLinearMap.adjoint (fket (H := H) (e i)) G with hh
  set v : Lp H 2 μ := ∑ i, fket (e i) (h i) with hv
  set S : ℝ := ∑ i, ‖h i‖ ^ 2 with hS
  have h1 : (inner ℂ v v : ℂ) = (S : ℂ) := by
    rw [hv, sum_inner, hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_fket_fket, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he.1 i]
      simp
    · intro j _ hj
      rw [inner_fket_fket, he.2 hj.symm, zero_mul]
    · simp
  have h2 : (inner ℂ v G : ℂ) = (S : ℂ) := by
    rw [hv, sum_inner, hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp [hh]
  have h3 : ‖v‖ ^ 2 = S := by
    have := h1
    rw [inner_self_eq_norm_sq_to_K] at this
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact this)
  have h4 : S ≤ ‖v‖ * ‖G‖ := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have := norm_inner_le_norm (𝕜 := ℂ) v G
    rwa [h2, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  nlinarith [sq_nonneg (‖v‖ - ‖G‖), norm_nonneg v, norm_nonneg G]

end Ket

/-- A vector of the empty sector that is orthogonal to the empty determinant is zero. -/
theorem eq_zero_of_inner_slD_zero (g : Fin 0 → Lp ℂ 2 μ) (ψ : Ferm μ 0)
    (h : (inner ℂ (slD g) ψ : ℂ) = 0) : ψ = 0 := by
  have hμ : pw μ 0 = Measure.dirac fun i : Fin 0 => i.elim0 :=
    Measure.pi_of_empty (fun _ : Fin 0 => μ) _
  have h1 : (inner ℂ (slD g) ψ : ℂ) = (ψ : Lp ℂ 2 (pw μ 0)) fun i => i.elim0 := by
    rw [inner_ferm]
    have e : ∀ᵐ z ∂pw μ 0, conj ((slD g : Lp ℂ 2 (pw μ 0)) z) * (ψ : Lp ℂ 2 (pw μ 0)) z
        = (ψ : Lp ℂ 2 (pw μ 0)) z := by
      filter_upwards [slD_ae g] with z hz
      rw [hz]
      simp [detF, fc]
    rw [integral_congr_ae e]
    have key : ∀ F : (Fin 0 → X) → ℂ, StronglyMeasurable F →
        ∫ z, F z ∂pw μ 0 = F fun i => i.elim0 := fun F hF => by
      rw [hμ, integral_dirac' _ _ hF]
    exact key _ (Lp.stronglyMeasurable _)
  refine Subtype.ext (Lp.ext ?_)
  have h2 : ∀ᵐ z ∂pw μ 0, ((ψ : Ferm μ 0) : Lp ℂ 2 (pw μ 0)) z = 0 := by
    refine Eventually.of_forall fun z => ?_
    have : z = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    rw [this, ← h1, h]
  filter_upwards [h2, Lp.coeFn_zero ℂ 2 (pw μ 0)] with z a b
  rw [a]
  exact b.symm

end Results.Wall.FieldsAux

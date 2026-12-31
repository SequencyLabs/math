import Results.Wall.Defs

/-! Package A49: facts in a general Hilbert space (no project objects). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Results.Wall.DenseAux

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

/-- Bessel's identity for a field with values in a Hilbert space: what is left after the modes
`e` have been removed from `F`. -/
theorem residual_identity (F : Fin 2 → X → H) (hF : ∀ σ, MemLp (F σ) 2 μ)
    (e : ι → Fin 2 → X → ℂ) (he : ∀ a σ, MemLp (e a σ) 2 μ) [DecidableEq ι]
    (horth : ∀ a b, (∑ σ, ∫ x, conj (e a σ x) * e b σ x ∂μ) = if a = b then 1 else 0)
    {U : Set X} (hU : ∀ a σ, ∀ᵐ x ∂μ, x ∉ U → e a σ x = 0)
    (c : ι → H) (hc : ∀ a, c a = ∑ σ, ∫ x, conj (e a σ x) • F σ x ∂μ) :
    ∑ σ, ∫ x in U, ‖F σ x - ∑ a, e a σ x • c a‖ ^ 2 ∂μ
      = (∑ σ, ∫ x in U, ‖F σ x‖ ^ 2 ∂μ) - ∑ a, ‖c a‖ ^ 2 := by
  set G : Fin 2 → X → H := fun σ x => ∑ a, e a σ x • c a with hGdef
  have hG : ∀ σ, MemLp (G σ) 2 μ := fun σ => by
    refine memLp_finsetSum _ fun a _ => ?_
    exact (ContinuousLinearMap.toSpanSingleton ℂ (c a)).comp_memLp' (he a σ)
  have hint : ∀ a σ, Integrable (fun x => conj (e a σ x) • F σ x) μ := fun a σ => by
    have h1 : MemLp (fun x => conj (e a σ x)) 2 μ := (he a σ).star
    have h2 : MemLp ((fun x => conj (e a σ x)) • F σ) 1 μ := h1.smul (hF σ)
    exact memLp_one_iff_integrable.1 h2
  have hFsq : ∀ σ, Integrable (fun x => ‖F σ x‖ ^ 2) (μ.restrict U) := fun σ =>
    ((hF σ).restrict U).integrable_norm_pow two_ne_zero
  have hGsq : ∀ σ, Integrable (fun x => ‖G σ x‖ ^ 2) (μ.restrict U) := fun σ =>
    ((hG σ).restrict U).integrable_norm_pow two_ne_zero
  have hGF : ∀ σ, Integrable (fun x => (inner ℂ (G σ x) (F σ x) : ℂ)) (μ.restrict U) := by
    intro σ
    have h1 := (hG σ).restrict U
    have h2 := (hF σ).restrict U
    refine (L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)).congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x e1 e2
    rw [e1, e2]
  -- the cross term
  have hcross : (∑ σ, ∫ x in U, (inner ℂ (G σ x) (F σ x) : ℂ) ∂μ)
      = ∑ a, (inner ℂ (c a) (c a) : ℂ) := by
    have h1 : ∀ σ, ∫ x in U, (inner ℂ (G σ x) (F σ x) : ℂ) ∂μ
        = ∑ a, (inner ℂ (c a) (∫ x, conj (e a σ x) • F σ x ∂μ) : ℂ) := by
      intro σ
      have h2 : ∀ x, (inner ℂ (G σ x) (F σ x) : ℂ)
          = ∑ a, (inner ℂ (c a) (conj (e a σ x) • F σ x) : ℂ) := fun x => by
        simp only [hGdef, sum_inner, inner_smul_left, inner_smul_right]
      simp only [h2]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [setIntegral_eq_integral_of_ae_compl_eq_zero, integral_inner (hint a σ)]
        filter_upwards [hU a σ] with x hx hxU
        rw [hx hxU, map_zero, zero_smul, inner_zero_right]
      · exact fun a _ => ((hint a σ).const_inner (c a)).restrict
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← inner_sum, ← hc a]
  -- the square of the projection
  have hself : (∑ σ, ∫ x in U, (inner ℂ (G σ x) (G σ x) : ℂ) ∂μ)
      = ∑ a, (inner ℂ (c a) (c a) : ℂ) := by
    have hee : ∀ a b σ, Integrable (fun x => conj (e a σ x) * e b σ x) μ := fun a b σ => by
      have h1 : MemLp (fun x => conj (e a σ x)) 2 μ := (he a σ).star
      exact h1.integrable_mul (he b σ)
    have h1 : ∀ σ, ∫ x in U, (inner ℂ (G σ x) (G σ x) : ℂ) ∂μ
        = ∑ a, ∑ b, (∫ x, conj (e a σ x) * e b σ x ∂μ) * (inner ℂ (c a) (c b) : ℂ) := by
      intro σ
      have h2 : ∀ x, (inner ℂ (G σ x) (G σ x) : ℂ)
          = ∑ a, ∑ b, (conj (e a σ x) * e b σ x) * (inner ℂ (c a) (c b) : ℂ) := fun x => by
        simp only [hGdef]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_smul_left, inner_smul_right]
        ring
      simp only [h2]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, setIntegral_eq_integral_of_ae_compl_eq_zero]
          filter_upwards [hU a σ] with x hx hxU
          rw [hx hxU, map_zero, zero_mul]
        · exact fun b _ => ((hee a b σ).mul_const _).restrict
      · exact fun a _ => integrable_finsetSum _ fun b _ => ((hee a b σ).mul_const _).restrict
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, horth a, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hre : ∀ σ, ∫ x in U, ‖F σ x - G σ x‖ ^ 2 ∂μ
      = (∫ x in U, ‖F σ x‖ ^ 2 ∂μ) - 2 * (∫ x in U, (inner ℂ (G σ x) (F σ x) : ℂ) ∂μ).re
        + (∫ x in U, (inner ℂ (G σ x) (G σ x) : ℂ) ∂μ).re := by
    intro σ
    have h1 : (∫ x in U, (inner ℂ (G σ x) (F σ x) : ℂ) ∂μ).re
        = ∫ x in U, (inner ℂ (G σ x) (F σ x) : ℂ).re ∂μ := (integral_re (hGF σ)).symm
    have h2 : (∫ x in U, (inner ℂ (G σ x) (G σ x) : ℂ) ∂μ).re = ∫ x in U, ‖G σ x‖ ^ 2 ∂μ := by
      have h3 : ∀ x, (inner ℂ (G σ x) (G σ x) : ℂ) = ((‖G σ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      simp only [h3]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have h4 : ∀ x, ‖F σ x - G σ x‖ ^ 2
        = ‖F σ x‖ ^ 2 - 2 * (inner ℂ (G σ x) (F σ x) : ℂ).re + ‖G σ x‖ ^ 2 := fun x => by
      rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm]
      rfl
    have hr : Integrable (fun x => 2 * (inner ℂ (G σ x) (F σ x) : ℂ).re) (μ.restrict U) :=
      ((hGF σ).re).const_mul 2
    rw [h1, h2]
    simp only [h4]
    rw [integral_add, integral_sub (hFsq σ) hr, integral_const_mul]
    · exact (hFsq σ).sub hr
    · exact hGsq σ
  have hnorm : ∀ a, (inner ℂ (c a) (c a) : ℂ).re = ‖c a‖ ^ 2 := fun a =>
    (norm_sq_eq_re_inner (𝕜 := ℂ) (c a)).symm
  have hc1 := congrArg Complex.re hcross
  have hc2 := congrArg Complex.re hself
  simp only [Complex.re_sum, hnorm] at hc1 hc2
  change ∑ σ, ∫ x in U, ‖F σ x - G σ x‖ ^ 2 ∂μ = _
  simp only [hre]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc1, hc2]
  ring

/-- The form of `A* Γ A` for a projection `Γ`. -/
theorem re_inner_sandwich {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A : H →L[ℂ] K) {Γ : K →L[ℂ] K} (hΓ : IsStarProjection Γ) (x : H) :
    (inner ℂ x ((ContinuousLinearMap.adjoint A ∘L Γ ∘L A) x) : ℂ).re = ‖Γ (A x)‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 : Γ (Γ (A x)) = Γ (A x) := DFunLike.congr_fun hΓ.isIdempotentElem.eq (A x)
  have h2 : ContinuousLinearMap.adjoint Γ = Γ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hΓ.isSelfAdjoint.star_eq
  have h3 : (inner ℂ (A x) (Γ (A x)) : ℂ) = inner ℂ (Γ (A x)) (Γ (A x)) := by
    conv_lhs => rw [← h1]
    rw [← ContinuousLinearMap.adjoint_inner_left, h2]
  rw [h3]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- The form of `Σ A_{il}* Γ A_{il}`. -/
theorem re_inner_sum_sandwich {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {κ κ' : Type*} [Fintype κ] [Fintype κ'] (A : κ → κ' → H →L[ℂ] K)
    {Γ : K →L[ℂ] K} (hΓ : IsStarProjection Γ) (x : H) :
    (inner ℂ x ((∑ i, ∑ l, ContinuousLinearMap.adjoint (A i l) ∘L Γ ∘L A i l) x) : ℂ).re
      = ∑ i, ∑ l, ‖Γ (A i l x)‖ ^ 2 := by
  simp only [sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    re_inner_sandwich (A i l) hΓ x

/-- The form of `r (Σ A_i)* Γ (Σ A_i)`. -/
theorem re_inner_smul_sandwich {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {κ : Type*} [Fintype κ] (r : ℝ) (A : κ → H →L[ℂ] K)
    {Γ : K →L[ℂ] K} (hΓ : IsStarProjection Γ) (x : H) :
    (inner ℂ x (((r : ℂ) • (ContinuousLinearMap.adjoint (∑ i, A i) ∘L Γ ∘L ∑ i, A i)) x) : ℂ).re
      = r * ‖Γ (∑ i, A i x)‖ ^ 2 := by
  rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul, re_inner_sandwich _ hΓ, sum_apply]

/-- The form of `a A - b B` for real `a`, `b`. -/
theorem re_inner_sub_smul (a b : ℝ) (A B : H →L[ℂ] H) (x : H) :
    (inner ℂ x (((a : ℂ) • A - (b : ℂ) • B) x) : ℂ).re
      = a * (inner ℂ x (A x) : ℂ).re - b * (inner ℂ x (B x) : ℂ).re := by
  rw [sub_apply, smul_apply, smul_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end Results.Wall.DenseAux

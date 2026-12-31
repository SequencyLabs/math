import Results.Wall.Defs

/-! Package A36, helper: bounded sesquilinear forms as operators, and the square root of a
coercive form. -/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Results.Wall.Motions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator of a form, as a function of the form. -/
def opFun (B : F →L⋆[ℂ] F →L[ℂ] ℂ) : F →L[ℂ] F :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin B)

/-- `⟪u, B v⟫` is the value of the form. -/
theorem inner_opFun (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (u v : F) : ⟪u, opFun B v⟫_ℂ = B u v := by
  rw [opFun, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

/-- The norm of the operator of a form. -/
theorem norm_opFun_apply_le (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (v : F) : ‖opFun B v‖ ≤ ‖B‖ * ‖v‖ := by
  have h : ‖opFun B v‖ ^ 2 ≤ ‖B‖ * ‖v‖ * ‖opFun B v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine (RCLike.re_le_norm _).trans ?_
    rw [inner_opFun]
    refine (B.le_opNorm₂ _ _).trans (le_of_eq ?_)
    ring
  rcases (norm_nonneg (opFun B v)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

/-- The operator of a form, linear and bounded in the form. -/
def opL : (F →L⋆[ℂ] F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := opFun
      map_add' := fun B B' => by
        refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
        rw [add_apply (opFun B), inner_add_right, inner_opFun, inner_opFun, inner_opFun,
          add_apply, add_apply]
      map_smul' := fun c B => by
        refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
        change ⟪u, opFun (c • B) v⟫_ℂ = ⟪u, c • opFun B v⟫_ℂ
        rw [inner_smul_right, inner_opFun, inner_opFun, smul_apply, smul_apply, smul_eq_mul] }
    1 fun B => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) (norm_opFun_apply_le B)

/-- `⟪u, (opL B) v⟫ = B u v`. -/
theorem inner_opL (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (u v : F) : ⟪u, opL B v⟫_ℂ = B u v :=
  inner_opFun B u v

/-- A coercive hermitian form is the inner product of `S u` and `S v` for an invertible `S`. -/
theorem exists_sqrt (Q : F →L⋆[ℂ] F →L[ℂ] ℂ) (hh : ∀ u v, Q u v = conj (Q v u))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ (Q u u).re) :
    ∃ S : F ≃L[ℂ] F, ∀ u v, Q u v = ⟪S u, S v⟫_ℂ := by
  obtain ⟨c, hc0, hc⟩ := hc
  set A : F →L[ℂ] F := opL Q with hA
  have hAv : ∀ u v, ⟪u, A v⟫_ℂ = Q u v := fun u v => inner_opL Q u v
  have hvA : ∀ u v, ⟪A u, v⟫_ℂ = Q u v := fun u v => by
    rw [← inner_conj_symm, hAv, ← hh]
  have hpos : A.IsPositive := by
    refine (ContinuousLinearMap.isPositive_def).2 ⟨fun u v => ?_, fun u => ?_⟩
    · exact (hvA u v).trans (hAv u v).symm
    · rw [ContinuousLinearMap.reApplyInnerSelf, hvA]
      exact le_trans (mul_nonneg hc0.le (sq_nonneg _)) (hc u)
  have hA0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.2 hpos
  have hunit : IsUnit A := by
    refine A.isUnit_of_forall_le_norm_inner_map (c := c.toNNReal) (Real.toNNReal_pos.2 hc0)
      fun u => ?_
    rw [Real.coe_toNNReal _ hc0.le, mul_comm, hvA]
    exact (hc u).trans (Complex.re_le_norm _)
  set R := CFC.sqrt A with hR
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA0
  have hRu : IsUnit R := by
    rw [← isUnit_pow_iff two_ne_zero, sq, hRR]
    exact hunit
  have hRsa : IsSelfAdjoint R := (CFC.sqrt_nonneg A).isSelfAdjoint
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ F hRu.unit, fun u v => ?_⟩
  change Q u v = ⟪R u, R v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hRsa.adjoint_eq, ← hAv, ← hRR]
  rfl

end Results.Wall.Motions

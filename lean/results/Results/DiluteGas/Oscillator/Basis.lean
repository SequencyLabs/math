import Results.DiluteGas.Defs

/-! Package C7: orthogonal changes of coordinates from `ℝ^(3N)` to `(ℝ³)^N`. -/

set_option autoImplicit false

open MeasureTheory Matrix
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Osc

/-- The configuration with the flat coordinates `y`. -/
def toPos (N : ℕ) : (Fin N × Fin 3 → ℝ) →ₗ[ℝ] Pos N where
  toFun y i := WithLp.toLp 2 fun a => y (i, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flat coordinates of a configuration. -/
def flat {N : ℕ} (x : Pos N) : Fin N × Fin 3 → ℝ := fun p => x p.1 p.2

/-- `toPos` preserves the Lebesgue measure. -/
theorem measurePreserving_toPos (N : ℕ) : MeasurePreserving (toPos N) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm volume volume := by
    refine ⟨(MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm.measurable, ?_⟩
    rw [volume_pi (α := fun _ : Fin N × Fin 3 => ℝ)]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have e : (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm ⁻¹' Set.univ.pi s
        = Set.univ.pi fun i => Set.univ.pi fun a => s (i, a) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i a => h (i, a), fun h p => h p.1 p.2⟩
    rw [e, volume_pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => volume_pi_pi _
  have h2 : MeasurePreserving
      (fun (y : Fin N → Fin 3 → ℝ) (i : Fin N) => (WithLp.toLp 2 (y i) : E3)) volume volume :=
    volume_preserving_pi fun _ => PiLp.volume_preserving_toLp (Fin 3)
  exact h2.comp (h1.symm _)

variable {N : ℕ} (U : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)

/-- The configuration with the coordinates `z` in the basis given by the columns of `U`. -/
def rot : (Fin N × Fin 3 → ℝ) →ₗ[ℝ] Pos N := (toPos N).comp (toLin' U)

theorem flat_rot (z : Fin N × Fin 3 → ℝ) : flat (rot U z) = U *ᵥ z := rfl

/-- An orthogonal change of coordinates preserves the Lebesgue measure. -/
theorem measurePreserving_rot (hU : Uᵀ * U = 1) : MeasurePreserving (rot U) volume volume := by
  have hdet : U.det * U.det = 1 := by
    have := congrArg det hU
    rwa [det_mul, det_transpose, det_one] at this
  have h0 : U.det ≠ 0 := fun h => by simp [h] at hdet
  have habs : |(U.det)⁻¹| = 1 := by
    rw [abs_inv, inv_eq_one]
    nlinarith [abs_mul_abs_self U.det, abs_nonneg U.det]
  have h1 : MeasurePreserving (toLin' U) volume volume := by
    refine ⟨(toLin' U).continuous_of_finiteDimensional.measurable, ?_⟩
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
    rw [habs, ENNReal.ofReal_one, one_smul] at this
    exact this
  exact (measurePreserving_toPos N).comp h1

/-- The coordinates are recovered with the transposed matrix. -/
theorem transpose_mulVec_flat_rot (hU : Uᵀ * U = 1) (z : Fin N × Fin 3 → ℝ) :
    Uᵀ *ᵥ flat (rot U z) = z := by
  rw [flat_rot, mulVec_mulVec, hU, one_mulVec]

/-- A basis vector of the new coordinates, expanded in the unit vectors. -/
theorem rot_single (k : Fin N × Fin 3) : rot U (Pi.single k 1) = ∑ p, U p k • unit p := by
  funext i
  refine PiLp.ext fun a => ?_
  change (U *ᵥ Pi.single k 1) (i, a) = _
  rw [mulVec_single_one, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single (i, a)]
  · simp [unit, col]
  · intro p _ hp
    by_cases h1 : i = p.1
    · have h2 : a ≠ p.2 := fun h2 => hp (Prod.ext h1.symm h2.symm)
      subst h1
      simp [unit, h2]
    · simp [unit, h1]
  · simp

/-- Orthogonal matrices preserve sums of squared norms of complex vectors. -/
theorem sum_norm_sq_rot (hU : U * Uᵀ = 1) (d : Fin N × Fin 3 → ℂ) :
    ∑ k, ‖∑ p, U p k • d p‖ ^ 2 = ∑ p, ‖d p‖ ^ 2 := by
  have real : ∀ r : Fin N × Fin 3 → ℝ, ∑ k, (∑ p, U p k * r p) ^ 2 = ∑ p, r p ^ 2 := by
    intro r
    have e : (Uᵀ *ᵥ r) ⬝ᵥ (Uᵀ *ᵥ r) = r ⬝ᵥ r := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU, one_mulVec]
    simpa only [dotProduct, mulVec, transpose_apply, ← pow_two] using e
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  simp only [hn, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Finset.sum_add_distrib, real]

/-- The quadratic form in coordinates which diagonalise the matrix. -/
theorem dot_rot (A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) (l : Fin N × Fin 3 → ℝ)
    (hd : Uᵀ * A * U = diagonal l) (z : Fin N × Fin 3 → ℝ) :
    (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) = ∑ k, l k * z k ^ 2 := by
  have e : (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) = z ⬝ᵥ (Uᵀ *ᵥ (A *ᵥ (U *ᵥ z))) := by
    rw [dotProduct_mulVec z, vecMul_transpose]
  rw [e, mulVec_mulVec, mulVec_mulVec, hd]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal]
  ring

end Results.DiluteGas.Osc

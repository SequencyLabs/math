module

public import NextOrder.Returns.Lagrangian

/-!
# Continuous square roots of a determinant

Node ROOT of `notes/plan/RETURNS.md`.  Let `P(t)` be a `C¹` path of invertible matrices.

* `hasDerivAt_det`, `hasDerivAt_inv_apply`: the derivatives of `det P` and of `P⁻¹`.
* `rootOf P P' t = exp(½ ∫₀ᵗ tr(P⁻¹P'))` is continuous, starts at `1`, and `ρ² det P(0) = det P`,
  `ρ' = ½ tr(P⁻¹P') ρ`; such a root is unique (`root_unique`).
* For a `C¹` path `M(t)` of symplectic maps with `M(0) = 1` there is exactly one `r` with
  `IsRootAlong M r` (`exists_isRootAlong`, `isRootAlong_unique`), and it satisfies
  `r' = ½ tr(P⁻¹P') r` with `P = cornerP M` (`isRootAlong_hasDerivAt`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. Derivatives of determinants, products and inverses -/

/-- Jacobi's formula along a path. -/
theorem hasDerivAt_det {P : ℝ → CMat d} {P' : CMat d} {t : ℝ}
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (P' i j) t) (hu : IsUnit (P t).det) :
    HasDerivAt (fun s => (P s).det) ((P t).det * ((P t)⁻¹ * P').trace) t := by
  have h1 : HasDerivAt (fun s => (P s).det)
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, P t (σ j) j) • P' (σ i) i) t := by
    simp only [Matrix.det_apply']
    exact HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hP (σ i) i).const_mul _
  refine h1.congr_deriv ?_
  have h2 : (P t).det * ((P t)⁻¹ * P').trace = ((P t).adjugate * P').trace := by
    rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      Ring.mul_inverse_cancel _ hu, one_mul]
  have h3 : ((P t).adjugate * P').trace = ∑ i, ((P t).updateCol i (fun k => P' k i)).det := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.diag_apply,
      Matrix.mul_apply]
    rfl
  rw [h2, h3]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateCol_self, smul_eq_mul,
    mul_comm (P' (σ i) i)]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- The derivative of the inverse matrix, entry by entry. -/
theorem hasDerivAt_inv_apply {P : ℝ → CMat d} {P' : CMat d} {t : ℝ}
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (P' i j) t) (hu : IsUnit (P t).det) (i j : Fin d) :
    HasDerivAt (fun s => (P s)⁻¹ i j) (-((P t)⁻¹ * P' * (P t)⁻¹) i j) t := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (α := ℂ) (R := ℝ)
  have h1 : HasDerivAt P P' t := by
    have : HasDerivAt (fun s => (fun i j => P s i j : Fin d → Fin d → ℂ)) (fun i j => P' i j) t :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hP i j
    exact this
  obtain ⟨u, hu'⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu'] at h2
  have h3 := h2.comp_hasDerivAt t h1
  have h4 : HasDerivAt (fun s => (fun i j => (P s)⁻¹ i j : Fin d → Fin d → ℂ))
      (fun i j => (-((P t)⁻¹ * P' * (P t)⁻¹)) i j) t := by
    have e : (fun s => (P s)⁻¹) = Ring.inverse ∘ P := by
      funext s; exact Matrix.nonsing_inv_eq_ringInverse _
    have e2 : (-ContinuousLinearMap.mulLeftRight ℝ (CMat d) (↑u⁻¹) (↑u⁻¹)) P' =
        -((P t)⁻¹ * P' * (P t)⁻¹) := by
      rw [← hu', Matrix.coe_units_inv]; rfl
    rw [e2, ← e] at h3
    exact h3
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 i) j

/-- The derivative of a product of matrices, entry by entry. -/
theorem hasDerivAt_mul_apply {M N : ℝ → CMat d} {M' N' : CMat d} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (N' i j) t) (i j : Fin d) :
    HasDerivAt (fun s => (M s * N s) i j) ((M' * N t + M t * N') i j) t := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul (hN k j)

/-- The derivative of the imaginary part of a matrix, entry by entry. -/
theorem hasDerivAt_imPart_apply {M : ℝ → CMat d} {M' : CMat d} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (i j : Fin d) :
    HasDerivAt (fun s => imPart (M s) i j) (imPart M' i j) t :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hM i j)))

/-- The derivative of a bilinear expression in the matrix. -/
theorem hasDerivAt_dotProduct_mulVec {M : ℝ → CMat d} {M' : CMat d} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (a b : Fin d → ℂ) :
    HasDerivAt (fun s => a ⬝ᵥ M s *ᵥ b) (a ⬝ᵥ M' *ᵥ b) t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.fun_sum fun j _ => (hM i j).mul_const (b j)).const_mul (a i)

/-- The derivative of `cornerP` along a path. -/
theorem hasDerivAt_cornerP {M : ℝ → Phase d →L[ℝ] Phase d} {M' : Phase d →L[ℝ] Phase d} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin d) :
    HasDerivAt (fun s => cornerP (M s) i j) (cornerP M' i j) t := by
  have h1 : ∀ v : Phase d, HasDerivAt (fun s => (((M s v).1 i : ℝ) : ℂ)) (((M' v).1 i : ℝ) : ℂ) t :=
    fun v => ((Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.apply ℝ (Phase d) v)))
        ).hasFDerivAt.comp_hasDerivAt t hM)
  exact (h1 _).add ((h1 _).const_mul I)

/-- The derivative of `cornerR` along a path. -/
theorem hasDerivAt_cornerR {M : ℝ → Phase d →L[ℝ] Phase d} {M' : Phase d →L[ℝ] Phase d} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin d) :
    HasDerivAt (fun s => cornerR (M s) i j) (cornerR M' i j) t := by
  have h1 : ∀ v : Phase d, HasDerivAt (fun s => (((M s v).2 i : ℝ) : ℂ)) (((M' v).2 i : ℝ) : ℂ) t :=
    fun v => ((Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.apply ℝ (Phase d) v)))
        ).hasFDerivAt.comp_hasDerivAt t hM)
  exact (h1 _).add ((h1 _).const_mul I)

/-- The entries of `cornerP` depend continuously on the map. -/
theorem continuous_cornerP_apply (i j : Fin d) :
    Continuous fun M : Phase d →L[ℝ] Phase d => cornerP M i j := by
  simp only [cornerP, Matrix.of_apply]
  fun_prop

/-- The entries of `cornerR` depend continuously on the map. -/
theorem continuous_cornerR_apply (i j : Fin d) :
    Continuous fun M : Phase d →L[ℝ] Phase d => cornerR M i j := by
  simp only [cornerR, Matrix.of_apply]
  fun_prop

/-- The entries of `P⁻¹` depend continuously on a parameter, if those of `P` do. -/
theorem continuous_inv_apply {X : Type*} [TopologicalSpace X] {P : X → CMat d}
    (hP : ∀ i j, Continuous fun x => P x i j) (hu : ∀ x, IsUnit (P x).det) (i j : Fin d) :
    Continuous fun x => (P x)⁻¹ i j := by
  have h : Continuous P := continuous_matrix hP
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (h.matrix_det.inv₀ fun x => (hu x).ne_zero).mul (h.matrix_adjugate.matrix_elem i j)

/-! ## 2. The root -/

/-- `exp(½ ∫₀ᵗ tr(P⁻¹P'))`. -/
def rootOf (P P' : ℝ → CMat d) (t : ℝ) : ℂ :=
  cexp (1 / 2 * ∫ s in (0 : ℝ)..t, ((P s)⁻¹ * P' s).trace)

/-- ROOT, existence.  `P'` is the derivative of `P`. -/
theorem root_exists {P P' : ℝ → CMat d} (hP : ∀ t i j, HasDerivAt (fun s => P s i j) (P' t i j) t)
    (hc : ∀ i j, Continuous fun t => P' t i j) (hu : ∀ t, IsUnit (P t).det) :
    Continuous (rootOf P P') ∧ rootOf P P' 0 = 1 ∧
    (∀ t, rootOf P P' t ^ 2 * (P 0).det = (P t).det) ∧
    ∀ t, HasDerivAt (rootOf P P') (rootOf P P' t * ((P t)⁻¹ * P' t).trace / 2) t := by
  have hPc : ∀ i j, Continuous fun t => P t i j := fun i j =>
    continuous_iff_continuousAt.2 fun t => (hP t i j).continuousAt
  have hcont : Continuous fun s => ((P s)⁻¹ * P' s).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_inv_apply hPc hu i j).mul (hc j i)
  have hd : ∀ t, HasDerivAt (rootOf P P') (rootOf P P' t * ((P t)⁻¹ * P' t).trace / 2) t :=
      fun t => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_mul (1 / 2 : ℂ)
    refine h1.cexp.congr_deriv ?_
    rw [rootOf]; ring
  have h0 : rootOf P P' 0 = 1 := by simp [rootOf]
  refine ⟨continuous_iff_continuousAt.2 fun t => (hd t).continuousAt, h0, fun t => ?_, hd⟩
  have h2 : ∀ t, HasDerivAt (fun t => rootOf P P' t ^ 2 * (P t).det⁻¹) 0 t := fun t => by
    have hne := (hu t).ne_zero
    have h := ((hd t).pow 2).mul ((hasDerivAt_det (hP t) (hu t)).inv hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.inv_apply]
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
    (fun t => (h2 t).deriv) t 0
  rw [h0, one_pow, one_mul] at h3
  have hne := (hu t).ne_zero
  have hne0 := (hu 0).ne_zero
  field_simp at h3
  exact h3

/-- ROOT, uniqueness. -/
theorem root_unique {D r r' : ℝ → ℂ} (hD : ∀ t, D t ≠ 0) (hr : Continuous r) (hr' : Continuous r')
    (h : ∀ t, r t ^ 2 = D t) (h' : ∀ t, r' t ^ 2 = D t) {t₀ : ℝ} (h0 : r t₀ = r' t₀) : r = r' := by
  have h1 := isPreconnected_univ.eq_of_sq_eq hr.continuousOn hr'.continuousOn
    (fun t _ => (h t).trans (h' t).symm)
    (fun {t} _ h2 => hD t (by rw [← h' t, h2]; simp)) (mem_univ t₀) h0
  exact funext fun t => h1 (mem_univ t)

/-! ## 3. Roots along a path of symplectic maps -/

section path

variable {M M' : ℝ → Phase d →L[ℝ] Phase d} {r r' : ℝ → ℂ}

theorem isRootAlong_sq (hr : IsRootAlong M r) (t : ℝ) : r t ^ 2 = (cornerP (M t)).det := hr.sq t

theorem isRootAlong_ne_zero (hr : IsRootAlong M r) (hs : ∀ t, IsSympl (M t)) (t : ℝ) : r t ≠ 0 :=
  fun h => (hs t).isLagr.det_ne_zero (by rw [← isRootAlong_sq hr, h]; simp)

/-- There is at most one root. -/
theorem isRootAlong_unique (hs : ∀ t, IsSympl (M t)) (hr : IsRootAlong M r)
    (hr' : IsRootAlong M r') : r = r' :=
  root_unique (fun t => (hs t).isLagr.det_ne_zero) hr.continuous hr'.continuous
    (isRootAlong_sq hr) (isRootAlong_sq hr') (t₀ := 0) (hr.start.trans hr'.start.symm)

/-- `rootOf` is the root of a `C¹` path of symplectic maps. -/
theorem isRootAlong_rootOf (hM : ∀ t, HasDerivAt M (M' t) t) (hc : Continuous M') (h0 : M 0 = 1)
    (hs : ∀ t, IsSympl (M t)) :
    IsRootAlong M (rootOf (fun t => cornerP (M t)) fun t => cornerP (M' t)) := by
  obtain ⟨h1, h2, h3, -⟩ := root_exists (P := fun t => cornerP (M t))
    (P' := fun t => cornerP (M' t)) (fun t => hasDerivAt_cornerP (hM t))
    (fun i j => (continuous_cornerP_apply i j).comp hc)
    fun t => (hs t).isLagr.isUnit
  exact ⟨h1, h2, fun t => by simpa [h0, gaussDet_eq] using h3 t⟩

/-- There is a root. -/
theorem exists_isRootAlong (hM : ∀ t, HasDerivAt M (M' t) t) (hc : Continuous M') (h0 : M 0 = 1)
    (hs : ∀ t, IsSympl (M t)) : ∃ r, IsRootAlong M r :=
  ⟨_, isRootAlong_rootOf hM hc h0 hs⟩

/-- The differential equation of the root: `r' = ½ tr(P⁻¹P') r`, `P = cornerP M`. -/
theorem isRootAlong_hasDerivAt (hM : ∀ t, HasDerivAt M (M' t) t) (hc : Continuous M') (h0 : M 0 = 1)
    (hs : ∀ t, IsSympl (M t)) (hr : IsRootAlong M r) (t : ℝ) :
    HasDerivAt r (r t * ((cornerP (M t))⁻¹ * cornerP (M' t)).trace / 2) t := by
  rw [isRootAlong_unique hs hr (isRootAlong_rootOf hM hc h0 hs)]
  exact (root_exists (P := fun t => cornerP (M t)) (P' := fun t => cornerP (M' t))
    (fun t => hasDerivAt_cornerP (hM t)) (fun i j => (continuous_cornerP_apply i j).comp hc)
    fun t => (hs t).isLagr.isUnit).2.2.2 t

end path

end Ret

end NextOrder

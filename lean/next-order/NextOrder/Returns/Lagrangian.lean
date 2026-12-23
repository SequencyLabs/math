module

public import NextOrder.Defs

/-!
# Lagrangian pairs of matrices

Node LAGR of `notes/plan/RETURNS.md`.  For a symplectic map `M` of `ℝ^{2d}` with the blocks
`M(y,η) = (ay+bη, cy+eη)` the matrices `P = a+ib` (`cornerP M`) and `R = c+ie` (`cornerR M`) form a
Lagrangian pair: `PᵀR = RᵀP`, `PᴴR - RᴴP = 2i`.  For such a pair

* `P` is invertible (`IsLagr.isUnit`), and `Z = RP⁻¹` is symmetric (`IsLagr.symm_gamma`);
* `Im (y·Zy) = |P⁻¹y|²` for real `y` (`IsLagr.im_quad`);
* `Im R - Z Im P = (P⁻¹)ᵀ` (`IsLagr.inv_transpose`).

The last part describes the matrices of `L ∘ M` and their derivatives along a path.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix
open Kinetic (Pos)
open scoped ComplexConjugate InnerProductSpace

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. Real vectors as complex vectors -/

@[simp] theorem cv_apply (y : Pos d) (j : Fin d) : cv y j = (y j : ℂ) := rfl

@[simp] theorem cv_zero : cv (0 : Pos d) = 0 := by ext j; simp

theorem cv_add (x y : Pos d) : cv (x + y) = cv x + cv y := by ext j; simp

theorem cv_sub (x y : Pos d) : cv (x - y) = cv x - cv y := by ext j; simp

theorem cv_neg (x : Pos d) : cv (-x) = -cv x := by ext j; simp

theorem cv_smul (a : ℝ) (y : Pos d) : cv (a • y) = (a : ℂ) • cv y := by ext j; simp

theorem cv_eb (j : Fin d) : cv (eb j) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp] theorem star_cv (y : Pos d) : star (cv y) = cv y := by
  ext j; simp [Complex.conj_ofReal]

/-- The bilinear product of real vectors is the scalar product. -/
theorem cv_dotProduct_cv (x y : Pos d) : cv x ⬝ᵥ cv y = ((⟪x, y⟫_ℝ : ℝ) : ℂ) := by
  simp only [dotProduct, cv_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `|y|²` as a bilinear product. -/
theorem cv_dotProduct_self (y : Pos d) : cv y ⬝ᵥ cv y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  rw [cv_dotProduct_cv, real_inner_self_eq_norm_sq]

/-! ## 2. Symplectic maps give Lagrangian pairs -/

theorem omega_eq_sum (u v : Phase d) : omega u v = ∑ i, (u.1 i * v.2 i - u.2 i * v.1 i) := by
  simp only [omega, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- LAGR (a).  The corner matrices of a symplectic map are a Lagrangian pair. -/
theorem _root_.NextOrder.IsSympl.isLagr {M : Phase d →L[ℝ] Phase d} (hM : IsSympl M) :
    IsLagr (cornerP M) (cornerR M) := by
  have h11 : ∀ j k : Fin d, ∑ i, ((M (eb j, 0)).1 i * (M (eb k, 0)).2 i -
      (M (eb j, 0)).2 i * (M (eb k, 0)).1 i) = 0 := fun j k => by
    rw [← omega_eq_sum, hM]; simp [omega]
  have h22 : ∀ j k : Fin d, ∑ i, ((M (0, eb j)).1 i * (M (0, eb k)).2 i -
      (M (0, eb j)).2 i * (M (0, eb k)).1 i) = 0 := fun j k => by
    rw [← omega_eq_sum, hM]; simp [omega]
  have h12 : ∀ j k : Fin d, ∑ i, ((M (eb j, 0)).1 i * (M (0, eb k)).2 i -
      (M (eb j, 0)).2 i * (M (0, eb k)).1 i) = if j = k then 1 else 0 := fun j k => by
    rw [← omega_eq_sum, hM]
    simp [omega, EuclideanSpace.inner_single_left]
  have h21 : ∀ j k : Fin d, ∑ i, ((M (0, eb j)).1 i * (M (eb k, 0)).2 i -
      (M (0, eb j)).2 i * (M (eb k, 0)).1 i) = -if j = k then 1 else 0 := fun j k => by
    rw [← omega_eq_sum, hM]
    simp [omega, EuclideanSpace.inner_single_left]
  have c11 := fun j k => congrArg (fun x : ℝ => (x : ℂ)) (h11 j k)
  have c22 := fun j k => congrArg (fun x : ℝ => (x : ℂ)) (h22 j k)
  have c12 := fun j k => congrArg (fun x : ℝ => (x : ℂ)) (h12 j k)
  have c21 := fun j k => congrArg (fun x : ℝ => (x : ℂ)) (h21 j k)
  push_cast at c11 c22 c12 c21
  constructor
  · ext j k
    rw [← sub_eq_zero]
    have := congrArg₂ (· + ·) (congrArg₂ (· - ·) (c11 j k) (c22 j k))
      (congrArg₂ (fun x y : ℂ => I * (x + y)) (c12 j k) (c21 j k))
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cornerP, cornerR, Matrix.of_apply,
      ← Finset.sum_sub_distrib]
    rw [add_neg_cancel, mul_zero, add_zero, sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
    rw [I_sq]; ring
  · ext j k
    have := congrArg₂ (· + ·) (congrArg₂ (· + ·) (c11 j k) (c22 j k))
      (congrArg₂ (fun x y : ℂ => I * (x - y)) (c12 j k) (c21 j k))
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at this
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cornerP, cornerR,
      Matrix.of_apply, ← Finset.sum_sub_distrib, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (this.trans ?_)
    · simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
      rw [I_sq]; ring
    · split_ifs <;> push_cast <;> ring

/-- The pair `(1, i)` of the initial Gaussian. -/
theorem isLagr_one : IsLagr (1 : CMat d) (I • 1) := by
  constructor
  · simp
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      RCLike.star_def, Complex.conj_I, ← sub_smul]
    congr 1; ring

@[simp] theorem cornerP_one : cornerP (1 : Phase d →L[ℝ] Phase d) = 1 := by
  ext j k
  by_cases h : j = k <;> simp [cornerP, Matrix.one_apply, h]

@[simp] theorem cornerR_one : cornerR (1 : Phase d →L[ℝ] Phase d) = I • 1 := by
  ext j k
  by_cases h : j = k <;> simp [cornerR, h]

/-! ## 3. Properties of Lagrangian pairs -/

/-- LAGR (b).  `det P ≠ 0`. -/
theorem _root_.NextOrder.IsLagr.isUnit {P R : CMat d} (h : IsLagr P R) : IsUnit P.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  by_contra hP
  have : ∃ v, v ≠ 0 ∧ P *ᵥ v = 0 := by
    by_contra hv
    push Not at hv
    exact hP (Matrix.mulVec_injective_iff_isUnit.1 (fun a b hab => by
      by_contra hne
      exact hv (a - b) (sub_ne_zero.2 hne) (by
        rw [Matrix.mulVec_sub]; simpa [sub_eq_zero] using hab)))
  obtain ⟨v, hv, hv0⟩ := this
  have h1 := congrArg (fun M : CMat d => star v ⬝ᵥ (M *ᵥ v)) h.pos
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero, sub_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h1
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv0, star_zero, zero_dotProduct] at h1
  have h2 : star v ⬝ᵥ v ≠ 0 := by
    open scoped ComplexOrder in exact (dotProduct_star_self_eq_zero (v := v)).not.2 hv
  exact h2 (by simpa using h1.symm)

theorem _root_.NextOrder.IsLagr.det_ne_zero {P R : CMat d} (h : IsLagr P R) : P.det ≠ 0 :=
  h.isUnit.ne_zero

/-- LAGR (c).  `Z = RP⁻¹` is symmetric. -/
theorem _root_.NextOrder.IsLagr.symm_gamma {P R : CMat d} (h : IsLagr P R) :
    (R * P⁻¹)ᵀ = R * P⁻¹ := by
  have hP := h.isUnit
  have hPt : IsUnit (Pᵀ).det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have := h.symm
  calc (Pᵀ)⁻¹ * Rᵀ = (Pᵀ)⁻¹ * (Rᵀ * P) * P⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = _ := by rw [← this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPt, Matrix.one_mul]

/-- LAGR (d).  `Im (y·Zy) = |P⁻¹y|²` for real `y`, `Z = RP⁻¹`. -/
theorem _root_.NextOrder.IsLagr.im_quad {P R : CMat d} (h : IsLagr P R) (y : Pos d) :
    (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y).im = ∑ j, ‖(P⁻¹ *ᵥ cv y) j‖ ^ 2 := by
  set v := P⁻¹ *ᵥ cv y with hv
  have hPv : P *ᵥ v = cv y := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit, Matrix.one_mulVec]
  have hRv : (R * P⁻¹) *ᵥ cv y = R *ᵥ v := by rw [hv, Matrix.mulVec_mulVec]
  have h1 := congrArg (fun M : CMat d => star v ⬝ᵥ (M *ᵥ v)) h.pos
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_sub, hPv] at h1
  rw [Matrix.dotProduct_mulVec (star v), ← Matrix.star_mulVec, hPv, star_cv,
    Matrix.dotProduct_mulVec (star v), ← Matrix.star_mulVec] at h1
  have h2 : star (R *ᵥ v) ⬝ᵥ cv y = conj (cv y ⬝ᵥ R *ᵥ v) := by
    rw [← RCLike.star_def, ← star_dotProduct_star, star_cv, dotProduct_comm]
  have h3 : star v ⬝ᵥ v = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [h2, h3] at h1
  rw [hRv]
  have h4 := congrArg Complex.im h1
  simp only [Complex.sub_im, Complex.conj_im, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re] at h4
  norm_num at h4
  linarith

theorem imPart_apply (P : CMat d) (i j : Fin d) : imPart P i j = ((P i j).im : ℂ) := rfl

/-- `Pᵀ - Pᴴ = 2i (Im P)ᵀ`. -/
theorem transpose_sub_conjTranspose (P : CMat d) : Pᵀ - Pᴴ = (2 * I) • (imPart P)ᵀ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, imPart_apply, smul_eq_mul, RCLike.star_def, Complex.sub_conj]
  push_cast; ring

/-- LAGR (e).  `Im R - Z Im P = (P⁻¹)ᵀ`, `Z = RP⁻¹`. -/
theorem _root_.NextOrder.IsLagr.inv_transpose {P R : CMat d} (h : IsLagr P R) :
    imPart R - R * P⁻¹ * imPart P = (P⁻¹)ᵀ := by
  have h1 : (2 * I) • ((imPart R)ᵀ * P - (imPart P)ᵀ * R) = (2 * I) • (1 : CMat d) := by
    rw [smul_sub, ← Matrix.smul_mul, ← Matrix.smul_mul, ← transpose_sub_conjTranspose,
      ← transpose_sub_conjTranspose, ← h.pos, Matrix.sub_mul, Matrix.sub_mul, h.symm]
    abel
  have h2 : (imPart R)ᵀ * P - (imPart P)ᵀ * R = 1 := smul_right_injective _ (by simp) h1
  have h3 : (imPart R)ᵀ - (imPart P)ᵀ * (R * P⁻¹) = P⁻¹ := by
    have := congrArg (· * P⁻¹) h2
    simpa only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, Matrix.mul_one,
      Matrix.one_mul] using this
  have h4 := congrArg Matrix.transpose h3
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, h.symm_gamma] at h4
  exact h4

/-! ## 4. Products and derivatives of the corner matrices -/

/-- The corner matrices of `L ∘ M`, upper half: `L(y,η)` has the first component `By + Aη`. -/
theorem cornerP_comp {L M : Phase d →L[ℝ] Phase d} {A B : CMat d}
    (h : ∀ v : Phase d, cv (L v).1 = B *ᵥ cv v.1 + A *ᵥ cv v.2) :
    cornerP (L.comp M) = B * cornerP M + A * cornerR M := by
  ext j k
  have h1 := congrFun (h (M (eb k, 0))) j
  have h2 := congrFun (h (M (0, eb k))) j
  simp only [cv_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at h1 h2
  simp only [cornerP, cornerR, Matrix.of_apply, ContinuousLinearMap.comp_apply, h1, h2,
    Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_left_comm I]
  ring

/-- The corner matrices of `L ∘ M`, lower half: `L(y,η)` has the second component `Cy + Dη`. -/
theorem cornerR_comp {L M : Phase d →L[ℝ] Phase d} {C D : CMat d}
    (h : ∀ v : Phase d, cv (L v).2 = C *ᵥ cv v.1 + D *ᵥ cv v.2) :
    cornerR (L.comp M) = C * cornerP M + D * cornerR M := by
  ext j k
  have h1 := congrFun (h (M (eb k, 0))) j
  have h2 := congrFun (h (M (0, eb k))) j
  simp only [cv_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at h1 h2
  simp only [cornerP, cornerR, Matrix.of_apply, ContinuousLinearMap.comp_apply, h1, h2,
    Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_left_comm I]
  ring

end Ret

end NextOrder

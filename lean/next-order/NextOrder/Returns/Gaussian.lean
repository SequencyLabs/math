module

public import NextOrder.Returns.Root

/-!
# The explicit Gaussians

Node GAU of `notes/plan/RETURNS.md`.  Let `(P,R)` be a Lagrangian pair, `Z = RP⁻¹`,
`G = gau r P R η` and `g = Zy + P⁻ᵀη` (`gvec P R η y`).  Then

* `∂_j G = i g_j G` (`hasFDerivAt_gau`, `hasLineDerivAt_gau`);
* `ΔG = (i tr Z - g·g) G` (`laplacian_gau`);
* if `P' = BP + AR`, `R' = -CP - BᵀR` (the flow of the quadratic form
  `½ y·Cy + η·By + ½ η·Aη`) and `r' = ½ tr(P⁻¹P') r`, then
  `∂_t G = (-½ tr(B+AZ) - (i/2) y·Cy - i g·By - (i/2) g·Ag) G` (`hasDerivAt_gau`; with a moving
  point `y(t)`: `hasDerivAt_gau_moving`; along a path of symplectic maps: `hasDerivAt_gau_path`).

By the first point the right side of the last formula is `-i` times the Weyl quantisation of the
quadratic form, applied to `G`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix
open Kinetic (Pos)
open scoped ComplexConjugate InnerProductSpace ContDiff

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. Bilinear forms -/

/-- The real-linear map `v ↦ g·v`, for a complex vector `g`. -/
def dotL : (Fin d → ℂ) →L[ℝ] Pos d →L[ℝ] ℂ :=
  ∑ j, (((EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).smulRightL ℝ (Pos d) ℂ).comp
    (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℂ) →L[ℝ] ℂ))

@[simp] theorem dotL_apply (g : Fin d → ℂ) (v : Pos d) : dotL g v = g ⬝ᵥ cv v := by
  simp [dotL, dotProduct, _root_.sum_apply, mul_comm]

/-- `y ↦ cv y` as a real-linear map. -/
def cvL : Pos d →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)

@[simp] theorem cvL_apply (y : Pos d) : cvL y = cv y := rfl

theorem continuous_cv : Continuous (cv : Pos d → Fin d → ℂ) := (cvL (d := d)).continuous

/-- Multiplication by a complex matrix as a real-linear map. -/
def mulVecR (Z : CMat d) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Z.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem mulVecR_apply (Z : CMat d) (v : Fin d → ℂ) : mulVecR Z v = Z *ᵥ v := rfl

/-- `u·Mv = v·Mᵀu`. -/
theorem dotProduct_mulVec_comm (u v : Fin d → ℂ) (M : CMat d) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ Mᵀ *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

/-- `(Mu)·v = u·Mᵀv`. -/
theorem mulVec_dotProduct_eq (u v : Fin d → ℂ) (M : CMat d) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ Mᵀ *ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec_comm]

theorem hasFDerivAt_dotProduct_cv (g : Fin d → ℂ) (y : Pos d) :
    HasFDerivAt (fun y : Pos d => g ⬝ᵥ cv y) (dotL g) y := by
  have e : (fun y : Pos d => g ⬝ᵥ cv y) = dotL g := funext fun y => (dotL_apply g y).symm
  rw [e]; exact (dotL g).hasFDerivAt

/-- The derivative of a quadratic form with a symmetric matrix. -/
theorem hasFDerivAt_quad {Z : CMat d} (hZ : Zᵀ = Z) (y : Pos d) :
    HasFDerivAt (fun y : Pos d => cv y ⬝ᵥ Z *ᵥ cv y) (dotL ((2 : ℂ) • Z *ᵥ cv y)) y := by
  have h1 : HasFDerivAt (fun y : Pos d => ∑ i, (y i : ℂ) * (Z *ᵥ cv y) i)
      (∑ i, ((y i : ℂ) • ((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℂ) →L[ℝ] ℂ).comp
        ((mulVecR Z).comp cvL)) + (Z *ᵥ cv y) i •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ)))) y :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.mul
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ)).hasFDerivAt)
      (((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℂ) →L[ℝ] ℂ).comp
        ((mulVecR Z).comp cvL)).hasFDerivAt)
  refine h1.congr_fderiv ?_
  ext v
  have h2 : cv v ⬝ᵥ Z *ᵥ cv y = cv y ⬝ᵥ Z *ᵥ cv v := by rw [dotProduct_mulVec_comm, hZ]
  have h3 : ((2 : ℂ) • Z *ᵥ cv y) ⬝ᵥ cv v = cv y ⬝ᵥ Z *ᵥ cv v + cv v ⬝ᵥ Z *ᵥ cv y := by
    rw [smul_dotProduct, dotProduct_comm, h2, smul_eq_mul, two_mul]
  rw [dotL_apply, h3]
  simp only [_root_.sum_apply, _root_.add_apply, dotProduct,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ## 2. The Gaussian and its derivatives in space -/

/-- The exponent of `gau`. -/
def gauExp (P R : CMat d) (η y : Pos d) : ℂ :=
  I / 2 * (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y) + I * (cv η ⬝ᵥ P⁻¹ *ᵥ cv y)
    - I / 2 * (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η)

theorem gau_eq (r : ℂ) (P R : CMat d) (η y : Pos d) :
    gau r P R η y = r⁻¹ * cexp (gauExp P R η y) := rfl

/-- The Gaussian at time `0`: `e^{iη·y - |y|²/2}`. -/
theorem gau_one (η y : Pos d) :
    gau 1 1 (I • 1) η y = cexp (I * ((⟪η, y⟫_ℝ : ℝ) : ℂ) - ((‖y‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have h : imPart (1 : CMat d) = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [imPart_apply, hij]
  rw [gau_eq, gauExp, h, inv_one, one_mul, inv_one, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    cv_dotProduct_self, cv_dotProduct_cv, smul_eq_mul]
  congr 1
  push_cast
  linear_combination ((‖y‖ : ℂ) ^ 2 / 2) * I_sq

/-- The vector `g = Zy + P⁻ᵀη`, `Z = RP⁻¹`; `∂_j gau = i g_j gau`. -/
def gvec (P R : CMat d) (η y : Pos d) : Fin d → ℂ := (R * P⁻¹) *ᵥ cv y + (P⁻¹)ᵀ *ᵥ cv η

theorem hasFDerivAt_gauExp {P R : CMat d} (hL : IsLagr P R) (η y : Pos d) :
    HasFDerivAt (gauExp P R η) (I • dotL (gvec P R η y)) y := by
  have h1 := ((hasFDerivAt_quad hL.symm_gamma y).const_mul (I / 2)).add
    ((hasFDerivAt_dotProduct_cv ((P⁻¹)ᵀ *ᵥ cv η) y).const_mul I)
  have h2 := h1.sub_const (I / 2 * (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η))
  have e : gauExp P R η = fun y => I / 2 * (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y) +
      I * (((P⁻¹)ᵀ *ᵥ cv η) ⬝ᵥ cv y) - I / 2 * (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η) := by
    funext y
    have h : cv η ⬝ᵥ P⁻¹ *ᵥ cv y = ((P⁻¹)ᵀ *ᵥ cv η) ⬝ᵥ cv y := by
      rw [dotProduct_mulVec_comm, dotProduct_comm]
    rw [gauExp, h]
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, dotL_apply, gvec,
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- GAU (a).  `dG(y)v = i (g·v) G(y)`. -/
theorem hasFDerivAt_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η y : Pos d) :
    HasFDerivAt (gau r P R η) (gau r P R η y • I • dotL (gvec P R η y)) y := by
  have h := ((hasFDerivAt_gauExp hL η y).cexp).const_mul r⁻¹
  refine h.congr_fderiv ?_
  rw [gau_eq, smul_smul]

theorem fderiv_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η y : Pos d) :
    fderiv ℝ (gau r P R η) y = gau r P R η y • I • dotL (gvec P R η y) :=
  (hasFDerivAt_gau hL r η y).fderiv

/-- GAU (a).  `∂_j G = i g_j G`. -/
theorem hasLineDerivAt_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η y : Pos d) (j : Fin d) :
    HasLineDerivAt ℝ (gau r P R η) (I * gvec P R η y j * gau r P R η y) y (eb j) := by
  refine ((hasFDerivAt_gau hL r η y).hasLineDerivAt (eb j)).congr_deriv ?_
  simp only [_root_.smul_apply, dotL_apply, cv_eb, dotProduct_single, smul_eq_mul]
  ring

theorem contDiff_gauExp (P R : CMat d) (η : Pos d) : ContDiff ℝ ∞ (gauExp P R η) := by
  have h : ContDiff ℝ ∞ (cv : Pos d → Fin d → ℂ) := (cvL (d := d)).contDiff
  have h1 : ∀ (Z : CMat d) (a : Pos d → Fin d → ℂ), ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ fun y : Pos d => a y ⬝ᵥ Z *ᵥ cv y := fun Z a ha =>
    ContDiff.sum fun i _ => (contDiff_pi.1 ha i).mul
      (contDiff_pi.1 ((mulVecR Z).contDiff.comp h) i)
  exact ((contDiff_const.mul (h1 _ _ h)).add (contDiff_const.mul (h1 _ _ contDiff_const))).sub
    contDiff_const

theorem contDiff_gau (r : ℂ) (P R : CMat d) (η : Pos d) : ContDiff ℝ ∞ (gau r P R η) :=
  contDiff_const.mul (contDiff_gauExp P R η).cexp

/-- `∂_j g_k = Z_{kj}`. -/
theorem hasFDerivAt_gvec (P R : CMat d) (η y : Pos d) (k : Fin d) :
    HasFDerivAt (fun y => gvec P R η y k) (dotL ((R * P⁻¹) k)) y := by
  have h := (hasFDerivAt_dotProduct_cv ((R * P⁻¹) k) y).add_const (((P⁻¹)ᵀ *ᵥ cv η) k)
  exact h

/-- The Hessian of the Gaussian. -/
theorem fderiv_fderiv_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η y : Pos d) (j k : Fin d) :
    fderiv ℝ (fderiv ℝ (gau r P R η)) y (eb j) (eb k) =
      (I * (R * P⁻¹) k j - gvec P R η y j * gvec P R η y k) * gau r P R η y := by
  have h0 : ContDiff ℝ 1 (fderiv ℝ (gau r P R η)) :=
    (contDiff_gau r P R η).fderiv_right (by simp)
  have h1 : fderiv ℝ (fderiv ℝ (gau r P R η)) y (eb j) (eb k) =
      fderiv ℝ (fun y => fderiv ℝ (gau r P R η) y (eb k)) y (eb j) := by
    rw [fderiv_clm_apply ((h0.differentiable one_ne_zero) y) (differentiableAt_const _)]
    simp
  have h2 : (fun y => fderiv ℝ (gau r P R η) y (eb k)) =
      fun y => I * gvec P R η y k * gau r P R η y := by
    funext y
    rw [fderiv_gau hL]
    simp only [_root_.smul_apply, dotL_apply, cv_eb, dotProduct_single, smul_eq_mul]
    ring
  rw [h1, h2,
    (((hasFDerivAt_gvec P R η y k).const_mul I).fun_mul (hasFDerivAt_gau hL r η y)).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, dotL_apply, cv_eb,
    dotProduct_single, smul_eq_mul]
  linear_combination (gvec P R η y j * gvec P R η y k * gau r P R η y) * I_sq

/-- GAU (b).  `ΔG = (i tr Z - g·g) G`. -/
theorem laplacian_gau {P R : CMat d} (hL : IsLagr P R) (r : ℂ) (η y : Pos d) :
    Laplacian.laplacian (gau r P R η) y =
      (I * (R * P⁻¹).trace - gvec P R η y ⬝ᵥ gvec P R η y) * gau r P R η y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (gau r P R η)
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Finset.sum_congr rfl fun j _ => fderiv_fderiv_gau hL r η y j j, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

/-! ## 3. The derivative in time -/

theorem imPart_mul_of_real {B : CMat d} (hB : B.map conj = B) (P : CMat d) :
    imPart (B * P) = B * imPart P := by
  have hB' : ∀ i j, ((B i j).re : ℂ) = B i j := fun i j =>
    Complex.conj_eq_iff_re.1 (congrFun (congrFun hB i) j)
  ext i j
  rw [imPart_apply, Matrix.mul_apply, Matrix.mul_apply, Complex.im_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [imPart_apply, ← hB' i k, Complex.im_ofReal_mul, Complex.ofReal_mul]

theorem imPart_add (P Q : CMat d) : imPart (P + Q) = imPart P + imPart Q := by
  ext i j; simp [imPart_apply]

/-- The derivative of `a·Mb` if all three factors depend on the time. -/
theorem hasDerivAt_dotProduct_mulVec_moving {M : ℝ → CMat d} {M' : CMat d} {a b : ℝ → Fin d → ℂ}
    {a' b' : Fin d → ℂ} {t : ℝ} (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) t)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (b' i) t) :
    HasDerivAt (fun s => a s ⬝ᵥ M s *ᵥ b s)
      (a' ⬝ᵥ M t *ᵥ b t + a t ⬝ᵥ M' *ᵥ b t + a t ⬝ᵥ M t *ᵥ b') t := by
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun i _ => (ha i).fun_mul
    (HasDerivAt.fun_sum fun j _ => (hM i j).fun_mul (hb j))).congr_deriv ?_
  simp only [Finset.sum_add_distrib, mul_add, add_assoc]

theorem hasDerivAt_cv_apply {y : ℝ → Pos d} {y' : Pos d} {t : ℝ} (hy : HasDerivAt y y' t)
    (i : Fin d) : HasDerivAt (fun s => cv (y s) i) (cv y' i) t :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ)
    ).hasFDerivAt.comp_hasDerivAt t hy

/-- GAU (c) with a moving point `y(s)`: the Gaussian solves the Schrödinger equation of the
quadratic form `½ y·Cy + η·By + ½ η·Aη`, and the motion of the point gives the term `i g·y'`.  The
matrices `A`, `B` are real and `A` is symmetric.  (In the applications `C` is real and symmetric
too; the calculation does not use it.) -/
theorem hasDerivAt_gau_moving {P R : ℝ → CMat d} {A B C : CMat d} {r : ℝ → ℂ} {y : ℝ → Pos d}
    {y' : Pos d} {t : ℝ}
    (hL : IsLagr (P t) (R t)) (hA : Aᵀ = A) (hA' : A.map conj = A) (hB' : B.map conj = B)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) ((B * P t + A * R t) i j) t)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) ((-(C * P t) - Bᵀ * R t) i j) t)
    (hr0 : r t ≠ 0)
    (hr : HasDerivAt r (r t * ((P t)⁻¹ * (B * P t + A * R t)).trace / 2) t)
    (hy : HasDerivAt y y' t) (η : Pos d) :
    HasDerivAt (fun s => gau (r s) (P s) (R s) η (y s))
      ((-(1 / 2) * (B + A * (R t * (P t)⁻¹)).trace - I / 2 * (cv (y t) ⬝ᵥ C *ᵥ cv (y t))
        - I * (gvec (P t) (R t) η (y t) ⬝ᵥ B *ᵥ cv (y t))
        - I / 2 * (gvec (P t) (R t) η (y t) ⬝ᵥ A *ᵥ gvec (P t) (R t) η (y t))
        + I * (gvec (P t) (R t) η (y t) ⬝ᵥ cv y')) * gau (r t) (P t) (R t) η (y t)) t := by
  have hu := hL.isUnit
  set Z := R t * (P t)⁻¹ with hZ
  set K := (P t)⁻¹ with hK
  have hPK : P t * K = 1 := Matrix.mul_nonsing_inv _ hu
  have hZs : Zᵀ = Z := hL.symm_gamma
  -- the derivatives of the three matrices
  have hKe : -(K * (B * P t + A * R t) * K) = -(K * (B + A * Z)) := by
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPK, Matrix.mul_one]
  have hKd : ∀ i j, HasDerivAt (fun s => (P s)⁻¹ i j) ((-(K * (B + A * Z))) i j) t := fun i j => by
    rw [← hKe]; exact hasDerivAt_inv_apply hP hu i j
  have hZe : (-(C * P t) - Bᵀ * R t) * K + R t * -(K * (B + A * Z)) =
      -C - Bᵀ * Z - Z * B - Z * A * Z := by
    rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPK, Matrix.mul_one,
      Matrix.mul_neg, ← Matrix.mul_assoc (R t), ← hZ, Matrix.mul_add, ← Matrix.mul_assoc Z]
    abel
  have hZd : ∀ i j, HasDerivAt (fun s => (R s * (P s)⁻¹) i j)
      ((-C - Bᵀ * Z - Z * B - Z * A * Z) i j) t := fun i j => by
    rw [← hZe]; exact hasDerivAt_mul_apply hR hKd i j
  have hbe : -(K * (B + A * Z)) * imPart (P t) + K * imPart (B * P t + A * R t) = K * A * Kᵀ := by
    rw [imPart_add, imPart_mul_of_real hB', imPart_mul_of_real hA', ← hL.inv_transpose, ← hK, ← hZ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc,
      neg_add]
    abel
  have hbd : ∀ i j, HasDerivAt (fun s => ((P s)⁻¹ * imPart (P s)) i j) ((K * A * Kᵀ) i j) t :=
    fun i j => by
    rw [← hbe]; exact hasDerivAt_mul_apply hKd (hasDerivAt_imPart_apply hP) i j
  -- the derivative of the exponent
  have hyc := hasDerivAt_cv_apply hy
  have h1 := (((hasDerivAt_dotProduct_mulVec_moving hyc hZd hyc).const_mul (I / 2)).fun_add
    ((hasDerivAt_dotProduct_mulVec_moving (fun i => hasDerivAt_const t (cv η i)) hKd hyc).const_mul
      I)).fun_sub
    ((hasDerivAt_dotProduct_mulVec hbd (cv η) (cv η)).const_mul (I / 2))
  have h2 := (hr.fun_inv hr0).fun_mul h1.cexp
  refine h2.congr_deriv ?_
  -- algebra
  have htr : (K * (B * P t + A * R t)).trace = (B + A * Z).trace := by
    rw [Matrix.trace_mul_comm, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPK,
      Matrix.mul_one]
  have e3 : ∀ w : Fin d → ℂ, gvec (P t) (R t) η (y t) ⬝ᵥ w = cv (y t) ⬝ᵥ Z *ᵥ w + cv η ⬝ᵥ K *ᵥ w :=
    fun w => by
    rw [gvec, add_dotProduct, mulVec_dotProduct_eq, mulVec_dotProduct_eq,
      Matrix.transpose_transpose, ← hK, ← hZ, hZs]
  have e1 : gvec (P t) (R t) η (y t) ⬝ᵥ B *ᵥ cv (y t) =
      cv (y t) ⬝ᵥ (Z * B) *ᵥ cv (y t) + cv η ⬝ᵥ (K * B) *ᵥ cv (y t) := by
    rw [e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e2 : gvec (P t) (R t) η (y t) ⬝ᵥ A *ᵥ gvec (P t) (R t) η (y t) =
      cv (y t) ⬝ᵥ (Z * A * Z) *ᵥ cv (y t) + 2 * (cv η ⬝ᵥ (K * A * Z) *ᵥ cv (y t)) +
        cv η ⬝ᵥ (K * A * Kᵀ) *ᵥ cv η := by
    have e4 : cv (y t) ⬝ᵥ (Z * A * Kᵀ) *ᵥ cv η = cv η ⬝ᵥ (K * A * Z) *ᵥ cv (y t) := by
      rw [dotProduct_mulVec_comm]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, hZs, Matrix.mul_assoc]
    rw [e3, gvec, ← hK, ← hZ]
    simp only [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [e4]
    ring
  have e5 : cv (y t) ⬝ᵥ (Bᵀ * Z) *ᵥ cv (y t) = cv (y t) ⬝ᵥ (Z * B) *ᵥ cv (y t) := by
    rw [dotProduct_mulVec_comm, Matrix.transpose_mul, Matrix.transpose_transpose, hZs]
  have e6 : cv y' ⬝ᵥ Z *ᵥ cv (y t) = cv (y t) ⬝ᵥ Z *ᵥ cv y' := by
    rw [dotProduct_mulVec_comm, hZs]
  have e7 : (fun i => (0 : ℂ)) ⬝ᵥ K *ᵥ cv (y t) = 0 := zero_dotProduct _
  rw [e1, e2, e3, htr, gau_eq, gauExp, ← hK, ← hZ, e6, e7]
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, e5,
    Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, ← Matrix.mul_assoc]
  field_simp
  ring

/-- GAU (c).  The Gaussian solves the Schrödinger equation of the quadratic form
`½ y·Cy + η·By + ½ η·Aη` with real matrices `A`, `B` and a symmetric matrix `A`. -/
theorem hasDerivAt_gau {P R : ℝ → CMat d} {A B C : CMat d} {r : ℝ → ℂ} {t : ℝ}
    (hL : IsLagr (P t) (R t)) (hA : Aᵀ = A) (hA' : A.map conj = A) (hB' : B.map conj = B)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) ((B * P t + A * R t) i j) t)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) ((-(C * P t) - Bᵀ * R t) i j) t)
    (hr0 : r t ≠ 0)
    (hr : HasDerivAt r (r t * ((P t)⁻¹ * (B * P t + A * R t)).trace / 2) t) (η y : Pos d) :
    HasDerivAt (fun s => gau (r s) (P s) (R s) η y)
      ((-(1 / 2) * (B + A * (R t * (P t)⁻¹)).trace - I / 2 * (cv y ⬝ᵥ C *ᵥ cv y)
        - I * (gvec (P t) (R t) η y ⬝ᵥ B *ᵥ cv y)
        - I / 2 * (gvec (P t) (R t) η y ⬝ᵥ A *ᵥ gvec (P t) (R t) η y)) *
          gau (r t) (P t) (R t) η y) t := by
  have h := hasDerivAt_gau_moving hL hA hA' hB' hP hR hr0 hr (hasDerivAt_const t y) η
  rwa [cv_zero, dotProduct_zero, mul_zero, add_zero] at h

/-- GAU (c) along a path `M(s)` of symplectic maps with `M(0) = 1` and `M'(t) = L ∘ M(t)`, where
`L(y,η) = (By + Aη, -Cy - Bᵀη)` is the linear field of the quadratic form; `r` is the continuous
root of `det (cornerP M(s))`, and the point `y(s)` moves. -/
theorem hasDerivAt_gau_path {M M' : ℝ → Phase d →L[ℝ] Phase d} {r : ℝ → ℂ} {A B C : CMat d}
    {L : Phase d →L[ℝ] Phase d} {y : ℝ → Pos d} {y' : Pos d} {t : ℝ}
    (hM : ∀ s, HasDerivAt M (M' s) s) (hc : Continuous M') (h0 : M 0 = 1)
    (hs : ∀ s, IsSympl (M s)) (hr : IsRootAlong M r)
    (hA : Aᵀ = A) (hA' : A.map conj = A) (hB' : B.map conj = B) (hL : M' t = L.comp (M t))
    (h1 : ∀ v : Phase d, cv (L v).1 = B *ᵥ cv v.1 + A *ᵥ cv v.2)
    (h2 : ∀ v : Phase d, cv (L v).2 = -(C *ᵥ cv v.1) - Bᵀ *ᵥ cv v.2)
    (hy : HasDerivAt y y' t) (η : Pos d) :
    HasDerivAt (fun s => gau (r s) (cornerP (M s)) (cornerR (M s)) η (y s))
      ((-(1 / 2) * (B + A * (cornerR (M t) * (cornerP (M t))⁻¹)).trace
        - I / 2 * (cv (y t) ⬝ᵥ C *ᵥ cv (y t))
        - I * (gvec (cornerP (M t)) (cornerR (M t)) η (y t) ⬝ᵥ B *ᵥ cv (y t))
        - I / 2 * (gvec (cornerP (M t)) (cornerR (M t)) η (y t) ⬝ᵥ
            A *ᵥ gvec (cornerP (M t)) (cornerR (M t)) η (y t))
        + I * (gvec (cornerP (M t)) (cornerR (M t)) η (y t) ⬝ᵥ cv y')) *
          gau (r t) (cornerP (M t)) (cornerR (M t)) η (y t)) t := by
  have e1 : cornerP (M' t) = B * cornerP (M t) + A * cornerR (M t) := by
    rw [hL]; exact cornerP_comp h1
  have e2 : cornerR (M' t) = -(C * cornerP (M t)) - Bᵀ * cornerR (M t) := by
    rw [hL, cornerR_comp (C := -C) (D := -Bᵀ) fun v => by
      rw [h2, Matrix.neg_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]]
    rw [Matrix.neg_mul, Matrix.neg_mul, sub_eq_add_neg]
  have hr' := isRootAlong_hasDerivAt hM hc h0 hs hr t
  have hP := hasDerivAt_cornerP (hM t)
  have hR := hasDerivAt_cornerR (hM t)
  rw [e1] at hr' hP
  rw [e2] at hR
  exact hasDerivAt_gau_moving (P := fun s => cornerP (M s)) (R := fun s => cornerR (M s))
    (hs t).isLagr hA hA' hB' hP hR (isRootAlong_ne_zero hr hs t) hr' hy η

end Ret

end NextOrder

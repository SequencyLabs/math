module

public import NextOrder.OneTheorem.Moser.Transport
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The energy after a change of variables

Package F5; `notes/onetheorem/PROOF.md`, Section 10, Step 1 and Step 2.

* `F5.exists_log_det`: `|log det(1-B)| ≤ C |B|` and `det(1-B) ≤ C` for `|B| ≤ 1/4`;
* `F5.div_flux`: (10.4).  For `-h²Δu - Uu = Eu` the divergence of the vector field
  `2h² Re (∇ conj u) (w·∇u) - h² |∇u|² w + (U+E)|u|² w` is
  `2h² ∑_a Re ∂_a conj(u) Du(∂_a w) + |u|² w·∇U - (h²/2) Δ|u|² div w`; `E` has dropped out;
* `F5.integral_linear`: (10.5), the integral of the linear term;
* `F5.sum_sq_expand`: (10.3), the expansion of `|(1-Dw)^{-T} ∇u|²` with a quadratic remainder;
* `F5.integral_cross`: the term with `log det Dφ'` in (10.2);
* `transport_energy`: the energy of the orbitals `v_i`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F5

variable {ℓ : ℝ} {w φ' : Pos d → Pos d} {f g U : Pos d → ℝ}

/-! ## The determinant -/

/-- The determinant on `Pos d` in terms of the matrix. -/
theorem det_eq (B : Pos d →L[ℝ] Pos d) :
    B.det = Matrix.det (Matrix.of fun i j => (B (eb j)) i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  congr 1

theorem contDiff_det : ContDiff ℝ ∞ fun B : Pos d →L[ℝ] Pos d => (1 + B).det := by
  have h1 : (fun B : Pos d →L[ℝ] Pos d => (1 + B).det) = fun B => ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℝ) * ∏ i, ((1 + B) (eb i)) (σ i) := by
    funext B
    rw [det_eq, Matrix.det_apply']
    simp
  rw [h1]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  have h2 : ContDiff ℝ ∞ fun B : Pos d →L[ℝ] Pos d => (1 + B) (eb i) :=
    (contDiff_const.add contDiff_id).clm_apply contDiff_const
  exact (contDiff_piLp_apply (p := 2)).comp h2

theorem exists_det_lip (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Pos d →L[ℝ] Pos d, ‖B‖ ≤ 1 →
    |(1 + B).det - 1| ≤ C * ‖B‖ := by
  have hF := contDiff_det (d := d)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos d →L[ℝ] Pos d) 1).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun B hB => ?_⟩
  have h1 := (convex_closedBall (0 : Pos d →L[ℝ] Pos d) 1).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun B _ => (hF.differentiable (by simp)) B)
    (fun B hB => (hC B hB).trans (le_max_left _ 0)) (x := 0) (y := B) (by simp) (by simpa using hB)
  have h2 : (1 : Pos d →L[ℝ] Pos d).det = 1 := by
    rw [ContinuousLinearMap.det]; exact LinearMap.det_id
  simpa only [sub_zero, add_zero, h2, Real.norm_eq_abs] using h1

theorem det_mul (A B : Pos d →L[ℝ] Pos d) : (A * B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det]
  exact LinearMap.det_comp _ _

/-- `|log det(1 - B)| ≤ C|B|` and `det(1 - B) ≤ C` if `|B| ≤ 1/4`. -/
theorem exists_log_det (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B N : Pos d →L[ℝ] Pos d, ‖B‖ ≤ 1 / 4 →
    ‖N‖ ≤ 4 / 3 → (1 - B) * N = 1 → N = 1 + B * N → 0 < (1 - B).det →
    |Real.log (1 - B).det| ≤ C * ‖B‖ ∧ (1 - B).det ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_det_lip d
  refine ⟨1 + 2 * C, by positivity, fun B N hB hN h1 h2 h3 => ?_⟩
  have h4 : (1 - B).det * N.det = 1 := by
    rw [← det_mul, h1, ContinuousLinearMap.det]; exact LinearMap.det_id
  have h5 : 0 < N.det := pos_of_mul_pos_right (by rw [h4]; exact one_pos) h3.le
  have h6 : Real.log (1 - B).det = -Real.log N.det := by
    rw [eq_neg_iff_add_eq_zero, ← Real.log_mul h3.ne' h5.ne', h4, Real.log_one]
  have h7 : ‖B * N‖ ≤ 4 / 3 * ‖B‖ := (norm_mul_le _ _).trans (by
    rw [mul_comm]; gcongr)
  have h8 := hC (-B) (by rw [norm_neg]; linarith)
  rw [← sub_eq_add_neg, norm_neg] at h8
  have h9 := hC (B * N) (by linarith)
  rw [← h2] at h9
  have h10 : C * ‖B * N‖ ≤ C * (4 / 3 * ‖B‖) := by gcongr
  have h11 := Real.log_le_sub_one_of_pos h3
  have h12 := Real.log_le_sub_one_of_pos h5
  have h13 := (abs_le.1 h8).2
  have h14 := (abs_le.1 h9).2
  have h15 : 0 ≤ C * ‖B‖ := by positivity
  have h16 : C * ‖B‖ ≤ C * 1 := by gcongr; linarith
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith [norm_nonneg B]

/-! ## The linear term -/

/-- The Laplacian in coordinates. -/
theorem laplacian_eq (u : Pos d → ℂ) (x : Pos d) :
    Δ u x = ∑ a, fderiv ℝ (fderiv ℝ u) x (eb a) (eb a) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [eb]

theorem eq_sum_eb (x : Pos d) : x = ∑ a, x a • eb a := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- `Δ|u|² = 2 ∑_a (|∂_a u|² + Re conj(u) ∂_a² u)`. -/
noncomputable def lapSq (u : Pos d → ℂ) (x : Pos d) : ℝ :=
  2 * ∑ a, (‖fderiv ℝ u x (eb a)‖ ^ 2 + ⟪u x, fderiv ℝ (fderiv ℝ u) x (eb a) (eb a)⟫_ℝ)

/-- The vector field of (10.4). -/
noncomputable def flux (h E : ℝ) (U : Pos d → ℝ) (u : Pos d → ℂ) (w : Pos d → Pos d) (a : Fin d)
    (y : Pos d) : ℝ :=
  2 * h ^ 2 * ⟪fderiv ℝ u y (eb a), fderiv ℝ u y (w y)⟫_ℝ +
    ((U y + E) * ‖u y‖ ^ 2 - h ^ 2 * ∑ b, ‖fderiv ℝ u y (eb b)‖ ^ 2) * w y a

theorem contDiff_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Pos d → E}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)

theorem contDiff_coord (hw : ContDiff ℝ ∞ w) (a : Fin d) : ContDiff ℝ ∞ fun y => w y a :=
  (contDiff_piLp_apply (p := 2)).comp hw

theorem contDiff_flux {h E : ℝ} {u : Pos d → ℂ} (hU : ContDiff ℝ ∞ U) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (a : Fin d) : ContDiff ℝ ∞ (flux h E U u w a) := by
  have h1 := contDiff_fderiv hu
  exact (contDiff_const.mul ((h1.clm_apply contDiff_const).inner ℝ (h1.clm_apply hw))).add
    ((((hU.add contDiff_const).mul (hu.norm_sq ℝ)).sub (contDiff_const.mul
      (ContDiff.sum fun b _ => (h1.clm_apply contDiff_const).norm_sq ℝ))).mul (contDiff_coord hw a))

theorem fderiv_flux {h E : ℝ} {u : Pos d → ℂ} (hU : ContDiff ℝ ∞ U) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (a : Fin d) (x e : Pos d) : fderiv ℝ (flux h E U u w a) x e =
      2 * h ^ 2 * (⟪fderiv ℝ u x (eb a), fderiv ℝ (fderiv ℝ u) x e (w x) +
        fderiv ℝ u x (fderiv ℝ w x e)⟫_ℝ +
        ⟪fderiv ℝ (fderiv ℝ u) x e (eb a), fderiv ℝ u x (w x)⟫_ℝ) +
      ((U x + E) * ‖u x‖ ^ 2 - h ^ 2 * ∑ b, ‖fderiv ℝ u x (eb b)‖ ^ 2) * fderiv ℝ w x e a +
      w x a * (((U x + E) * (2 * ⟪u x, fderiv ℝ u x e⟫_ℝ) + ‖u x‖ ^ 2 * fderiv ℝ U x e) -
        h ^ 2 * ∑ b, 2 * ⟪fderiv ℝ u x (eb b), fderiv ℝ (fderiv ℝ u) x e (eb b)⟫_ℝ) := by
  have d0 := ((hU.differentiable (by simp)) x).hasFDerivAt
  have d1 := ((hu.differentiable (by simp)) x).hasFDerivAt
  have d2 := (((contDiff_fderiv hu).differentiable (by simp)) x).hasFDerivAt
  have d3 := ((hw.differentiable (by simp)) x).hasFDerivAt
  have d4 : ∀ b : Fin d, HasFDerivAt (fun y => fderiv ℝ u y (eb b)) _ x := fun b =>
    d2.clm_apply (hasFDerivAt_const (eb b) x)
  have d5 := (EuclideanSpace.proj a : Pos d →L[ℝ] ℝ).hasFDerivAt.comp x d3
  have d6 : HasFDerivAt (flux h E U u w a) _ x :=
    (((d4 a).inner ℝ (d2.clm_apply d3)).const_mul (2 * h ^ 2)).add
      ((((d0.add_const E).mul d1.norm_sq).sub ((HasFDerivAt.fun_sum (u := Finset.univ)
        fun b _ => (d4 b).norm_sq).const_mul (h ^ 2))).mul d5)
  rw [d6.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
    _root_.zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, fderivInnerCLM_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, map_zero, zero_add, PiLp.proj_apply,
    Pi.sub_apply, Pi.mul_apply]
  ring_nf

/-- `h²Δu = -(U+E)u`, for the inner product with a vector. -/
theorem inner_laplacian {h E : ℝ} {u : Pos d → ℂ}
    (he : ∀ x, -(h ^ 2 : ℂ) * Δ u x - U x * u x = E * u x) (x : Pos d) (z : ℂ) :
    h ^ 2 * ⟪z, Δ u x⟫_ℝ = -(U x + E) * ⟪z, u x⟫_ℝ := by
  have h4 : ((h ^ 2 : ℝ) : ℂ) * Δ u x = ((-(U x + E) : ℝ) : ℂ) * u x := by
    push_cast
    linear_combination -(he x)
  rw [← real_inner_smul_right, ← real_inner_smul_right]
  exact congrArg (fun y => ⟪z, y⟫_ℝ) (by simpa only [Complex.real_smul] using h4)

/-- **(10.4)**, multiplied by `w`: the divergence of the vector field `flux`. -/
theorem div_flux {h E : ℝ} {u : Pos d → ℂ} (hU : ContDiff ℝ ∞ U) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (he : ∀ x, -(h ^ 2 : ℂ) * Δ u x - U x * u x = E * u x) (x : Pos d) :
    ∑ a, fderiv ℝ (flux h E U u w a) x (eb a) =
      2 * h ^ 2 * ∑ a, ⟪fderiv ℝ u x (eb a), fderiv ℝ u x (fderiv ℝ w x (eb a))⟫_ℝ +
        ‖u x‖ ^ 2 * fderiv ℝ U x (w x) -
          h ^ 2 / 2 * (lapSq u x * ∑ a, fderiv ℝ w x (eb a) a) := by
  set D := fderiv ℝ u x with hD
  set H := fderiv ℝ (fderiv ℝ u) x with hH
  have hsym : ∀ a b, H a b = H b a := fun a b =>
    second_derivative_symmetric (fun y => ((hu.differentiable (by simp)) y).hasFDerivAt)
      (((contDiff_fderiv hu).differentiable (by simp)) x).hasFDerivAt a b
  have hlin : ∀ (L : Pos d →L[ℝ] ℂ), L (w x) = ∑ a, w x a • L (eb a) := fun L => by
    conv_lhs => rw [eq_sum_eb (w x)]
    simp only [map_sum, map_smul]
  have s2 : ∑ a, w x a * (2 * ∑ b, ⟪D (eb b), H (eb a) (eb b)⟫_ℝ) =
      2 * ∑ b, ⟪D (eb b), H (eb b) (w x)⟫_ℝ := by
    simp_rw [hlin, inner_sum, real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hsym]; ring
  have s3 : ∑ a, ⟪H (eb a) (eb a), D (w x)⟫_ℝ = ⟪D (w x), Δ u x⟫_ℝ := by
    rw [laplacian_eq, ← sum_inner, real_inner_comm]
  have s4 : ∑ a, w x a * ⟪u x, D (eb a)⟫_ℝ = ⟪D (w x), u x⟫_ℝ := by
    rw [hlin D, real_inner_comm, inner_sum]
    simp_rw [real_inner_smul_right]
  have s5 : ∑ a, w x a * fderiv ℝ U x (eb a) = fderiv ℝ U x (w x) := by
    conv_rhs => rw [eq_sum_eb (w x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have s6 : lapSq u x = 2 * (∑ a, ‖D (eb a)‖ ^ 2 + ⟪u x, Δ u x⟫_ℝ) := by
    rw [laplacian_eq, inner_sum, lapSq, Finset.sum_add_distrib]
  have e1 := inner_laplacian he x (D (w x))
  have e2 := inner_laplacian he x (u x)
  rw [real_inner_self_eq_norm_sq] at e2
  have h1 : ∀ a, fderiv ℝ (flux h E U u w a) x (eb a) =
      2 * h ^ 2 * ⟪D (eb a), H (eb a) (w x)⟫_ℝ +
      2 * h ^ 2 * ⟪D (eb a), D (fderiv ℝ w x (eb a))⟫_ℝ +
      2 * h ^ 2 * ⟪H (eb a) (eb a), D (w x)⟫_ℝ +
      ((U x + E) * ‖u x‖ ^ 2 - h ^ 2 * ∑ b, ‖D (eb b)‖ ^ 2) * fderiv ℝ w x (eb a) a +
      2 * (U x + E) * (w x a * ⟪u x, D (eb a)⟫_ℝ) + ‖u x‖ ^ 2 * (w x a * fderiv ℝ U x (eb a)) -
      h ^ 2 * (w x a * (2 * ∑ b, ⟪D (eb b), H (eb a) (eb b)⟫_ℝ)) := fun a => by
    rw [fderiv_flux hU hu hw, inner_add_right, ← Finset.mul_sum]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s2, s3, s4, s5, s6]
  linear_combination 2 * e1 + (∑ a, fderiv ℝ w x (eb a) a) * e2

/-- **(10.5) for one eigenfunction**, integrated over the torus. -/
theorem integral_linear {h E : ℝ} (hℓ : 0 < ℓ) {u : Pos d → ℂ} (hU : ContDiff ℝ ∞ U)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hUp : Geom.Invariant U (.periodic ℓ))
    (hup : Geom.Invariant u (.periodic ℓ)) (hwp : Geom.Invariant w (.periodic ℓ))
    (he : ∀ x, -(h ^ 2 : ℂ) * Δ u x - U x * u x = E * u x) :
    ∫ x in tcell d ℓ, (2 * h ^ 2 *
        ∑ a, ⟪fderiv ℝ u x (eb a), fderiv ℝ u x (fderiv ℝ w x (eb a))⟫_ℝ +
        ‖u x‖ ^ 2 * fderiv ℝ U x (w x) -
          h ^ 2 / 2 * (lapSq u x * ∑ a, fderiv ℝ w x (eb a) a)) = 0 := by
  simp_rw [← div_flux hU hu hw he]
  rw [integral_finsetSum _ fun a _ => intT
    (((contDiff_flux hU hu hw a).continuous_fderiv (by simp)).clm_apply continuous_const)]
  refine Finset.sum_eq_zero fun a _ => Op.Cell.integral_fderiv_eq_zero
    (isTiling_statementCell (d := d) hℓ) (isBounded_tcell d ℓ) (fun k x => ?_)
    ((contDiff_flux hU hu hw a).of_le (by simp)) (eb a)
  have h1 : U (x + latt ℓ k) = U x := hUp k x
  have h2 : u (x + latt ℓ k) = u x := hup k x
  have h3 : w (x + latt ℓ k) = w x := hwp k x
  have h4 : fderiv ℝ u (x + latt ℓ k) = fderiv ℝ u x := per_fderiv hup k x
  simp only [flux, h1, h2, h3, h4]

/-- The integrand of `integral_linear` is continuous. -/
theorem continuous_linear {h E : ℝ} {u : Pos d → ℂ} (hU : ContDiff ℝ ∞ U)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (he : ∀ x, -(h ^ 2 : ℂ) * Δ u x - U x * u x = E * u x) :
    Continuous fun x => 2 * h ^ 2 *
        ∑ a, ⟪fderiv ℝ u x (eb a), fderiv ℝ u x (fderiv ℝ w x (eb a))⟫_ℝ +
        ‖u x‖ ^ 2 * fderiv ℝ U x (w x) -
          h ^ 2 / 2 * (lapSq u x * ∑ a, fderiv ℝ w x (eb a) a) := by
  simp_rw [← div_flux hU hu hw he]
  exact continuous_finsetSum _ fun a _ =>
    ((contDiff_flux hU hu hw a).continuous_fderiv (by simp)).clm_apply continuous_const

/-- `Δg = h^d ∑_i Δ|u_i|²`. -/
theorem lapl_dens {h : ℝ} {n : ℕ} {u : Fin n → Pos d → ℂ} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hg : ∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) (x : Pos d) :
    lapl g x = h ^ d * ∑ i, lapSq (u i) x := by
  have h1 : ∀ a : Fin d, pd a (pd a g) x = h ^ d * ∑ i, 2 * (‖fderiv ℝ (u i) x (eb a)‖ ^ 2 +
      ⟪u i x, fderiv ℝ (fderiv ℝ (u i)) x (eb a) (eb a)⟫_ℝ) := fun a => by
    have h2 : pd a g = fun y => h ^ d * ∑ i, 2 * ⟪u i y, fderiv ℝ (u i) y (eb a)⟫_ℝ :=
      funext fun y => fderiv_dens hu hg y (eb a)
    have h3 : ∀ i, HasFDerivAt (fun y => fderiv ℝ (u i) y (eb a)) _ x := fun i =>
      (((contDiff_fderiv (hu i)).differentiable (by simp)) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const (eb a) x)
    have h4 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((((hu i).differentiable (by simp)) x).hasFDerivAt.inner ℝ (h3 i)).const_mul 2).const_mul
        (h ^ d)
    rw [h2, pd, h4.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, _root_.zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.flip_apply, fderivInnerCLM_apply, smul_eq_mul, map_zero, zero_add,
      real_inner_self_eq_norm_sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  simp only [lapl, h1, lapSq, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ## The quadratic form -/

/-- **(10.3)**: `∑ |L N e_a|² ≤ ∑ |L e_a|² + 2 ∑ Re conj(L e_a) L B e_a + C |B|² ∑ |L e_a|²` for
`N = (1-B)^{-1}`. -/
theorem sum_sq_expand (L : Pos d →L[ℝ] ℂ) {B N : Pos d →L[ℝ] Pos d} (h1 : N = 1 + B * N)
    (hN : ‖N‖ ≤ 4 / 3) :
    ∑ a, ‖L (N (eb a))‖ ^ 2 ≤ ∑ a, ‖L (eb a)‖ ^ 2 + 2 * ∑ a, ⟪L (eb a), L (B (eb a))⟫_ℝ +
      5 * d * ((∑ a, ‖L (eb a)‖ ^ 2) * ‖B‖ ^ 2) := by
  set T := ∑ a, ‖L (eb a)‖ ^ 2 with hT
  have h2 : ∀ a : Fin d, ‖L (N (eb a))‖ ^ 2 ≤ ‖L (eb a)‖ ^ 2 + 2 * ⟪L (eb a), L (B (eb a))⟫_ℝ +
      5 * (T * ‖B‖ ^ 2) := fun a => by
    have e0 : N (eb a) = eb a + B (N (eb a)) := by
      conv_lhs => rw [h1]
      rfl
    have e1 : L (N (eb a)) = L (eb a) + L (B (N (eb a))) := by rw [← map_add, ← e0]
    have e2 : L (B (N (eb a))) = L (B (eb a)) + L (B (B (N (eb a)))) := by
      rw [← map_add, ← map_add, ← e0]
    have n0 : ‖eb a‖ = 1 := by simp [eb]
    have n1 : ‖N (eb a)‖ ≤ 4 / 3 := by
      simpa only [n0, mul_one] using N.le_of_opNorm_le hN (eb a)
    have n2 : ‖B (N (eb a))‖ ≤ ‖B‖ * (4 / 3) := (B.le_opNorm _).trans (by gcongr)
    have n3 : ‖L (B (N (eb a)))‖ ≤ ‖L‖ * (‖B‖ * (4 / 3)) := (L.le_opNorm _).trans (by gcongr)
    have n4 : ‖L (B (B (N (eb a))))‖ ≤ ‖L‖ * (‖B‖ * (‖B‖ * (4 / 3))) :=
      (L.le_opNorm _).trans (by gcongr; exact (B.le_opNorm _).trans (by gcongr))
    have n5 : ‖L (eb a)‖ ≤ ‖L‖ := by simpa only [n0, mul_one] using L.le_opNorm (eb a)
    have n6 := opNorm_sq_le L
    have n7 : ⟪L (eb a), L (B (B (N (eb a))))⟫_ℝ ≤ ‖L‖ * (‖L‖ * (‖B‖ * (‖B‖ * (4 / 3)))) :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have n8 := pow_le_pow_left₀ (norm_nonneg _) n3 2
    have n9 : ‖L‖ ^ 2 * ‖B‖ ^ 2 ≤ T * ‖B‖ ^ 2 := by gcongr
    rw [e1, norm_add_sq_real]
    conv_lhs => rw [e2]
    rw [inner_add_right, ← e2]
    nlinarith [mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg ‖B‖)]
  refine (Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hT]
  simp
  ring

/-! ## The term with the logarithm of the determinant -/

/-- `log det Dφ' = log (f/g(φ'))`. -/
noncomputable def logJ (f g : Pos d → ℝ) (φ' : Pos d → Pos d) (x : Pos d) : ℝ :=
  Real.log (f x / g (φ' x))

theorem contDiff_logJ (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ')
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) : ContDiff ℝ ∞ (logJ f g φ') :=
  (hf.div (hg.comp hφ) fun _ => (hpos _).2.ne').log fun _ => (div_pos (hpos _).1 (hpos _).2).ne'

/-- The second term of `kinD_vT` is `(1/2)∇f·∇log Jac - (1/4) f |∇ log Jac|²`. -/
theorem cross_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ')
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) (x e : Pos d) :
    qF f g φ' x * fderiv ℝ (qF f g φ') x e * fderiv ℝ (g ∘ φ') x e +
      fderiv ℝ (qF f g φ') x e ^ 2 * g (φ' x) ≤
        1 / 2 * (fderiv ℝ f x e * fderiv ℝ (logJ f g φ') x e) := by
  have h1 : logJ f g φ' = fun x => 2 * Real.log (qF f g φ' x) := by
    funext x
    rw [logJ, ← qF_sq hpos, Real.log_pow]
    norm_num
  have h2 := qF_pos (φ' := φ') hpos x
  have h3 := (hpos (φ' x)).2
  have h4 := ((((contDiff_qF hf hg hφ hpos).differentiable (by simp)) x).hasFDerivAt.log
    h2.ne').const_mul 2
  rw [h1, h4.fderiv, fderiv_f hf hg hφ hpos x e]
  simp only [_root_.smul_apply, smul_eq_mul]
  have h5 : 1 / 2 * ((2 * qF f g φ' x * fderiv ℝ (qF f g φ') x e * g (φ' x) +
      qF f g φ' x ^ 2 * fderiv ℝ (g ∘ φ') x e) *
        (2 * ((qF f g φ' x)⁻¹ * fderiv ℝ (qF f g φ') x e))) =
      2 * fderiv ℝ (qF f g φ') x e ^ 2 * g (φ' x) +
        qF f g φ' x * fderiv ℝ (qF f g φ') x e * fderiv ℝ (g ∘ φ') x e := by
    field_simp
  rw [h5]
  nlinarith [mul_nonneg (sq_nonneg (fderiv ℝ (qF f g φ') x e)) h3.le]

/-- `∫ ∇f·∇log Jac = -∫ Δf log Jac ≤ C ∫ |Δf(ψ)| |Dw|`. -/
theorem integral_cross (hℓ : 0 < ℓ) (hT : TMap ℓ w φ') (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < f x ∧ 0 < g x) (hfp : Geom.Invariant f (.periodic ℓ))
    (hgp : Geom.Invariant g (.periodic ℓ))
    (hfg : ∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = g y) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, |Real.log (1 - fderiv ℝ w y).det| ≤ C * ‖fderiv ℝ w y‖ ∧
      (1 - fderiv ℝ w y).det ≤ C) :
    ∫ x in tcell d ℓ, ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a) ≤
      C ^ 2 * ∫ x in tcell d ℓ, |lapl f (x - w x)| * ‖fderiv ℝ w x‖ := by
  have hL := contDiff_logJ hf hg hT.smooth' hpos
  have hLp : Geom.Invariant (logJ f g φ') (.periodic ℓ) := fun k x => by
    simp only [logJ, per_phi hT, hfp k, hgp k]
  have hlp : Geom.Invariant (lapl f) (.periodic ℓ) := fun k x => by
    have h1 : ∀ a : Fin d, Geom.Invariant (pd a f) (.periodic ℓ) := fun a k x => by
      simp only [pd, per_fderiv hfp k x]
    simp only [lapl, pd]
    exact Finset.sum_congr rfl fun a _ => by
      have := per_fderiv (h1 a) k x
      exact congrArg (fun L => L (eb a)) this
  have hJ : ∀ y, 0 < (1 - fderiv ℝ w y).det := fun y =>
    pos_of_mul_pos_right (by rw [hfg]; exact (hpos y).2) (hpos _).1.le
  have cl := Op.Cell.continuous_lapl hf
  have cL := hL.continuous
  have cD := hT.smooth.continuous_fderiv (by simp)
  have cψ : Continuous fun y => y - w y := continuous_id.sub hT.smooth.continuous
  have c1 : Continuous fun x => ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a) :=
    continuous_finsetSum _ fun a _ => ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).mul ((hL.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hF : ∀ a : Fin d, ContDiff ℝ 1 fun y => pd a f y * logJ f g φ' y := fun a =>
    ((Op.Cell.contDiff_pd hf a).mul hL).of_le (by simp)
  have h1 : ∫ x in tcell d ℓ, (lapl f x * logJ f g φ' x +
      ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a)) = 0 := by
    have h2 : ∀ x, lapl f x * logJ f g φ' x +
        ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a) =
        ∑ a, fderiv ℝ (fun y => pd a f y * logJ f g φ' y) x (eb a) := fun x => by
      rw [lapl, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h3 : HasFDerivAt (fun y => pd a f y * logJ f g φ' y) _ x :=
        (((Op.Cell.contDiff_pd hf a).differentiable (by simp)) x).hasFDerivAt.mul
          ((hL.differentiable (by simp)) x).hasFDerivAt
      rw [h3.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, pd]
      ring
    simp_rw [h2]
    rw [integral_finsetSum _ fun a _ => intT
      (((hF a).continuous_fderiv (by simp)).clm_apply continuous_const)]
    refine Finset.sum_eq_zero fun a _ => Op.Cell.integral_fderiv_eq_zero
      (isTiling_statementCell (d := d) hℓ) (isBounded_tcell d ℓ) (fun k x => ?_) (hF a) (eb a)
    have h3 : logJ f g φ' (x + latt ℓ k) = logJ f g φ' x := hLp k x
    have h4 : fderiv ℝ f (x + latt ℓ k) = fderiv ℝ f x := per_fderiv hfp k x
    simp only [pd, h3, h4]
  have c0 : Continuous fun x => lapl f x * logJ f g φ' x := cl.mul cL
  rw [integral_add (intT c0) (intT c1)] at h1
  have h2 : -∫ x in tcell d ℓ, lapl f x * logJ f g φ' x ≤
      ∫ x in tcell d ℓ, |lapl f x| * |logJ f g φ' x| := by
    rw [← integral_neg]
    refine setIntegral_mono (intT (cl.mul cL).neg) (intT (cl.abs.mul cL.abs)) fun x => ?_
    change -(lapl f x * logJ f g φ' x) ≤ |lapl f x| * |logJ f g φ' x|
    rw [← abs_mul]; exact neg_le_abs _
  have h3 := hT.integral_comp hℓ hJ (G := fun x => |lapl f x| * |logJ f g φ' x|)
    (cl.abs.mul cL.abs) fun k x => by simp only [hlp k x, hLp k x]
  have h4 : ∫ y in tcell d ℓ, (1 - fderiv ℝ w y).det •
      (|lapl f (y - w y)| * |logJ f g φ' (y - w y)|) ≤
      ∫ y in tcell d ℓ, C ^ 2 * (|lapl f (y - w y)| * ‖fderiv ℝ w y‖) := by
    have hd : Continuous fun y => (1 - fderiv ℝ w y).det := by
      simp only [sub_eq_add_neg]
      exact (contDiff_det (d := d)).continuous.comp cD.neg
    refine setIntegral_mono
      (intT (hd.smul ((cl.comp cψ).abs.mul (cL.comp cψ).abs)))
      (intT (continuous_const.mul ((cl.comp cψ).abs.mul cD.norm))) fun y => ?_
    have h5 : logJ f g φ' (y - w y) = -Real.log (1 - fderiv ℝ w y).det := by
      rw [logJ, hT.left, ← hfg y, ← Real.log_inv]
      congr 1
      have := (hpos (y - w y)).1.ne'
      have := (hJ y).ne'
      field_simp
    have h6 := hC y
    simp only [h5, abs_neg, smul_eq_mul]
    calc _ ≤ C * (|lapl f (y - w y)| * (C * ‖fderiv ℝ w y‖)) := by
          gcongr
          · exact h6.2
          · exact h6.1
      _ = _ := by ring
  rw [integral_const_mul] at h4
  linarith

end F5

open F5

/-- **The energy after the map**, for eigenfunctions `u_i` of `-h²Δ - U` (their eigenvalues drop
out): (10.2), (10.3), (10.5).  `C` depends on `d` only. -/
theorem transport_energy (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h ℓ : ℝ) (n : ℕ) (f g U : Pos d → ℝ)
    (u : Fin n → Pos d → ℂ) (E : Fin n → ℝ) (w φ' : Pos d → Pos d), 0 < h → 0 < ℓ →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ U → (∀ x, 0 < f x ∧ 0 < g x) →
    Geom.Invariant f (.periodic ℓ) → Geom.Invariant g (.periodic ℓ) →
    Geom.Invariant U (.periodic ℓ) → (∀ i, ContDiff ℝ ∞ (u i)) →
    (∀ i, Geom.Invariant (u i) (.periodic ℓ)) →
    (∀ i x, -(h ^ 2 : ℂ) * Δ (u i) x - U x * u i x = E i * u i x) →
    (∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) → TMap ℓ w φ' →
    (∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = g y) → (∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4) →
    ETT h ℓ n (vT f g φ' u) ≤
      (∫ x in tcell d ℓ, kinD h u x) - (∫ x in tcell d ℓ, g x * fderiv ℝ U x (w x)) +
      h ^ 2 / 2 * (∫ x in tcell d ℓ, lapl g x * ∑ i, pd i (fun y => w y i) x) +
      C * ((∫ x in tcell d ℓ, kinD h u x * ‖fderiv ℝ w x‖ ^ 2) +
        h ^ 2 * ∫ x in tcell d ℓ, |lapl f (x - w x)| * ‖fderiv ℝ w x‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_log_det d
  refine ⟨5 * d + C ^ 2, by positivity, fun h ℓ n f g U u E w φ' hh hℓ hf hg hU hpos hfp hgp hUp hu
    hup he hug hT hfg hw => ?_⟩
  have hv : ∀ i, ContDiff ℝ ∞ (vT f g φ' u i) := fun i => by
    rw [vT_eq]
    exact (contDiff_qF hf hg hT.smooth' hpos).smul ((hu i).comp hT.smooth')
  have cφ := hT.smooth'.continuous
  have cψ : Continuous fun y => y - w y := continuous_id.sub hT.smooth.continuous
  have cD : Continuous (fderiv ℝ w) := hT.smooth.continuous_fderiv (by simp)
  have ckin : ∀ {u : Fin n → Pos d → ℂ}, (∀ i, ContDiff ℝ ∞ (u i)) → Continuous (kinD h u) :=
    fun hu => continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun _ _ => (((contDiff_fderiv (hu i)).continuous.clm_apply continuous_const).norm.pow 2))
  -- the energy as an integral
  have e1 : ETT h ℓ n (vT f g φ' u) = ∫ x in tcell d ℓ, kinD h (vT f g φ' u) x := by
    have c0 : ∀ i, Continuous fun x => ∑ a, ‖fderiv ℝ (vT f g φ' u i) x (eb a)‖ ^ 2 := fun i =>
      continuous_finsetSum _ fun _ _ =>
        ((contDiff_fderiv (hv i)).continuous.clm_apply continuous_const).norm.pow 2
    simp only [ETT, kinD]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => intT (c0 i)]
  -- the two terms of (10.2)
  set K : Pos d → ℝ := fun y => h ^ (d + 2) *
    ∑ i, ∑ a, ‖fderiv ℝ (u i) y (fderiv ℝ φ' (y - w y) (eb a))‖ ^ 2 with hK
  have cK : Continuous K := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun _ _ => ((contDiff_fderiv (hu i)).continuous.clm_apply
      (((contDiff_fderiv hT.smooth').continuous.comp cψ).clm_apply continuous_const)).norm.pow 2)
  have hKp : Geom.Invariant K (.periodic ℓ) := fun k y => by
    have h1 : fderiv ℝ φ' (y + latticeVec ℓ k - w (y + latticeVec ℓ k)) =
        fderiv ℝ φ' (y - w y) := by
      rw [hT.per k, add_sub_right_comm, ← fderiv_comp_add_right]
      simp only [per_phi hT, fderiv_add_const]
    simp only [hK, h1, per_fderiv (hup _) k y]
  have cL := (contDiff_logJ hf hg hT.smooth' hpos).continuous_fderiv (by simp)
  have c1 : Continuous fun x => ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a) :=
    continuous_finsetSum _ fun a _ => ((contDiff_fderiv hf).continuous.clm_apply
      continuous_const).mul (cL.clm_apply continuous_const)
  have c2 : Continuous fun x => (f x / g (φ' x)) • K (φ' x) :=
    (hf.continuous.div (hg.continuous.comp cφ) fun x => (hpos _).2.ne').smul (cK.comp cφ)
  have c1' : Continuous fun x => h ^ 2 / 2 *
      ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a) := continuous_const.mul c1
  have e2 : ∫ x in tcell d ℓ, kinD h (vT f g φ' u) x ≤ ∫ x in tcell d ℓ,
      ((f x / g (φ' x)) • K (φ' x) + h ^ 2 / 2 *
        ∑ a, fderiv ℝ f x (eb a) * fderiv ℝ (logJ f g φ') x (eb a)) := by
    refine setIntegral_mono (intT (ckin hv)) (intT (c2.add c1')) fun x => ?_
    simp only [kinD_vT hf hg hT.smooth' hpos hu hug, hK, hT.right, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      cross_le hf hg hT.smooth' hpos x (eb a)) (sq_nonneg h)
    rw [← Finset.mul_sum] at h1
    linarith
  rw [integral_add (intT c2) (intT c1'), integral_const_mul,
    integral_pull hℓ hT hf.continuous hg.continuous hpos hfp hgp hfg cK hKp] at e2
  have e3 := integral_cross hℓ hT hf hg hpos hfp hgp hfg hC0 fun y => by
    have h1 := mul_fderiv_phi hT (y - w y)
    have h2 := fderiv_phi_eq hT (y - w y)
    rw [hT.left] at h1 h2
    exact hC _ _ (hw y) (norm_fderiv_phi hT hw _) h1 h2
      (pos_of_mul_pos_right (by rw [hfg]; exact (hpos y).2) (hpos _).1.le)
  -- the linear term
  have hdiv : ∀ x, ∑ i, pd i (fun y => w y i) x = ∑ a, fderiv ℝ w x (eb a) a := fun x =>
    Finset.sum_congr rfl fun a _ => by
      have h1 : HasFDerivAt (fun y => w y a) _ x :=
        (EuclideanSpace.proj a : Pos d →L[ℝ] ℝ).hasFDerivAt.comp x
          ((hT.smooth.differentiable (by simp)) x).hasFDerivAt
      rw [pd, h1.fderiv]
      rfl
  set Lin : Pos d → ℝ := fun x => h ^ (d + 2) *
    ∑ i, 2 * ∑ a, ⟪fderiv ℝ (u i) x (eb a), fderiv ℝ (u i) x (fderiv ℝ w x (eb a))⟫_ℝ with hLin
  have cLin : Continuous Lin := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((contDiff_fderiv (hu i)).continuous.clm_apply continuous_const).inner
        ((contDiff_fderiv (hu i)).continuous.clm_apply (cD.clm_apply continuous_const))))
  have c3 : Continuous fun x => g x * fderiv ℝ U x (w x) :=
    hg.continuous.mul ((contDiff_fderiv hU).continuous.clm_apply hT.smooth.continuous)
  have c4 : Continuous fun x => lapl g x * ∑ i, pd i (fun y => w y i) x := by
    refine (Op.Cell.continuous_lapl hg).mul (continuous_finsetSum _ fun a _ => ?_)
    exact (Op.Cell.contDiff_pd (contDiff_coord hT.smooth a) a).continuous
  have c4' : Continuous fun x => h ^ 2 / 2 * (lapl g x * ∑ i, pd i (fun y => w y i) x) :=
    continuous_const.mul c4
  have c34 : Continuous fun x => Lin x + g x * fderiv ℝ U x (w x) := cLin.add c3
  have e4 : ∫ x in tcell d ℓ, (Lin x + g x * fderiv ℝ U x (w x) -
      h ^ 2 / 2 * (lapl g x * ∑ i, pd i (fun y => w y i) x)) = 0 := by
    have h1 : ∀ x, Lin x + g x * fderiv ℝ U x (w x) -
        h ^ 2 / 2 * (lapl g x * ∑ i, pd i (fun y => w y i) x) = h ^ d * ∑ i, (2 * h ^ 2 *
          ∑ a, ⟪fderiv ℝ (u i) x (eb a), fderiv ℝ (u i) x (fderiv ℝ w x (eb a))⟫_ℝ +
          ‖u i x‖ ^ 2 * fderiv ℝ U x (w x) -
            h ^ 2 / 2 * (lapSq (u i) x * ∑ a, fderiv ℝ w x (eb a) a)) := fun x => by
      simp only [hLin]
      rw [hdiv, lapl_dens hu hug, ← hug x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        pow_add]
      ring
    simp_rw [h1]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      intT (continuous_linear hU (hu i) hT.smooth (he i)), Finset.sum_eq_zero fun i _ =>
        integral_linear hℓ hU (hu i) hT.smooth hUp (hup i) hT.per (he i), mul_zero]
  rw [integral_sub (intT c34) (intT c4'),
    integral_add (intT cLin) (intT c3), integral_const_mul (h ^ 2 / 2)] at e4
  -- the quadratic form
  have c5 : Continuous fun x => kinD h u x * ‖fderiv ℝ w x‖ ^ 2 := (ckin hu).mul (cD.norm.pow 2)
  have c5' : Continuous fun x => 5 * d * (kinD h u x * ‖fderiv ℝ w x‖ ^ 2) :=
    continuous_const.mul c5
  have c6 : Continuous fun x => kinD h u x + Lin x := (ckin hu).add cLin
  have e5 : ∫ y in tcell d ℓ, K y ≤ ∫ y in tcell d ℓ,
      (kinD h u y + Lin y + 5 * d * (kinD h u y * ‖fderiv ℝ w y‖ ^ 2)) := by
    refine setIntegral_mono (intT cK)
      (intT (c6.add c5')) fun y => ?_
    have h1 := fderiv_phi_eq hT (y - w y)
    rw [hT.left] at h1
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      sum_sq_expand (fderiv ℝ (u i) y) h1 (norm_fderiv_phi hT hw _)) (pow_pos hh (d + 2)).le
    refine h2.trans (le_of_eq ?_)
    simp only [hLin, kinD]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (5 * d : ℝ),
      ← Finset.sum_mul]
    ring
  rw [integral_add (intT c6) (intT c5'),
    integral_add (intT (ckin hu)) (intT cLin), integral_const_mul (5 * d : ℝ)] at e5
  have p1 : 0 ≤ ∫ x in tcell d ℓ, |lapl f (x - w x)| * ‖fderiv ℝ w x‖ :=
    integral_nonneg fun x => by positivity
  have p2 : 0 ≤ ∫ x in tcell d ℓ, kinD h u x * ‖fderiv ℝ w x‖ ^ 2 :=
    integral_nonneg fun x => by unfold kinD; positivity
  have e6 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ h ^ 2 / 2)
  rw [e1]
  set I1 := ∫ x in tcell d ℓ, |lapl f (x - w x)| * ‖fderiv ℝ w x‖
  set I2 := ∫ x in tcell d ℓ, kinD h u x * ‖fderiv ℝ w x‖ ^ 2
  have p3 : 0 ≤ C ^ 2 * I2 := by positivity
  have p4 : 0 ≤ 5 * d * (h ^ 2 * I1) := by positivity
  have p5 : 0 ≤ C ^ 2 * (h ^ 2 * I1) := by positivity
  linarith

end NextOrder.OneTheorem.Upper

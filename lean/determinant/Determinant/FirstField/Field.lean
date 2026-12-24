/-
The random matrix `L = Ω^{1/2} G D`: square root of the resolvent, Gram identity, measurability.
-/
module

public import Determinant.FirstField.Resolvent
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Determinant.First

variable {N n : ℕ}

/-- The square root of an operator on `ℝ^N`. -/
def rt (R : Vec N →L[ℝ] Vec N) : Vec N →L[ℝ] Vec N :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
    (CFC.sqrt ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm R))

/-- The square root is symmetric. -/
theorem rt_symm (R : Vec N →L[ℝ] Vec N) (x y : Vec N) : ⟪rt R x, y⟫_ℝ = ⟪x, rt R y⟫_ℝ := by
  have h : IsSelfAdjoint (rt R) := (CFC.sqrt_nonneg _).isSelfAdjoint.map _
  have := ContinuousLinearMap.adjoint_inner_left (rt R) y x
  rwa [h.adjoint_eq] at this

/-- The square root of a positive operator, squared. -/
theorem rt_mul_self {R : Vec N →L[ℝ] Vec N} (h : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ)
    (h0 : ∀ x, 0 ≤ ⟪x, R x⟫_ℝ) : rt R * rt R = R := by
  set e := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) with he
  have hs : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact fun x y => h x y
  have hp : (e.symm R).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact hs.map e.symm
    · have := h0 (WithLp.toLp 2 x)
      rw [← e.apply_symm_apply R, he, Matrix.inner_toEuclideanCLM] at this
      simpa using this
  have h1 : CFC.sqrt (e.symm R) * CFC.sqrt (e.symm R) = e.symm R :=
    CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have h2 := congrArg e h1
  rwa [map_mul, e.apply_symm_apply] at h2

/-- The entries of the matrix of an operator. -/
theorem toEuclideanCLM_symm_apply (R : Vec N →L[ℝ] Vec N) (i j : Fin N) :
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm R i j =
      R (EuclideanSpace.single j 1) i := by
  set e := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) with he
  conv_rhs => rw [← e.apply_symm_apply R]
  rw [he, Matrix.ofLp_toEuclideanCLM]
  simp

/-- The square root is a measurable function of the operator. -/
theorem measurable_rt : Measurable (rt : (Vec N →L[ℝ] Vec N) → Vec N →L[ℝ] Vec N) := by
  have h1 : Continuous (fun S => Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) S) :=
    continuous_clm_apply.2 fun y => by fun_prop
  have h2 : Measurable fun R : Vec N →L[ℝ] Vec N =>
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm R := by
    refine Matrix.measurable_iff.2 fun i j => ?_
    simp only [toEuclideanCLM_symm_apply]
    exact Continuous.measurable (by fun_prop)
  exact h1.measurable.comp (CFC.measurable_sqrt.comp h2)

/-! ### Continuity and measurability of the resolvent -/

/-- `A + b` is continuous in the matrix. -/
theorem continuous_opT (c : Fin n → ℝ) (b : ℝ) : Continuous (opT (N := N) c b) := by
  refine continuous_clm_apply.2 fun x => ?_
  simp only [opT_apply, opA_apply]
  fun_prop

/-- The resolvent is continuous in the matrix. -/
theorem continuous_res {c : Fin n → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i) (hb : 0 < b) :
    Continuous (res (N := N) c b) := by
  refine continuous_iff_continuousAt.2 fun G => ?_
  obtain ⟨u, hu⟩ := isUnit_opT hc hb G
  have h := NormedRing.inverse_continuousAt u
  rw [hu] at h
  exact ContinuousAt.comp h (continuous_opT c b).continuousAt

/-- `q_β = ⟪G β, Ω G β⟫`. -/
def quad (c : Fin n → ℝ) (b : ℝ) (β : Vec n) (G : Mat N n) : ℝ :=
  ⟪app β G, res c b G (app β G)⟫_ℝ

section

variable {c : Fin n → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- `q_β` is continuous in the matrix. -/
theorem continuous_quad (β : Vec n) : Continuous (quad (N := N) c b β) := by
  have := continuous_res (N := N) hc hb
  unfold quad
  fun_prop

/-- `τ_i` is continuous in the matrix. -/
theorem continuous_tau (i : Fin n) : Continuous (tau (N := N) c b i) := by
  have := continuous_res (N := N) (update_nonneg hc i) hb
  unfold tau
  fun_prop

/-- `Tr Ω` is continuous in the matrix. -/
theorem continuous_tr_res : Continuous fun G : Mat N n => tr (res c b G) := by
  have := continuous_res (N := N) hc hb
  unfold tr
  fun_prop

/-- `q_β ≥ 0`. -/
theorem quad_nonneg' (β : Vec n) (G : Mat N n) : 0 ≤ quad c b β G :=
  inner_res_nonneg hc hb G _

/-- `q_β ≤ |G β|²/b`. -/
theorem quad_le (β : Vec n) (G : Mat N n) : quad c b β G ≤ ‖app β G‖ ^ 2 / b :=
  inner_res_le hc hb G _

/-! ### The square root of the resolvent -/

/-- `Ω^{1/2} Ω^{1/2} = Ω`. -/
theorem rt_res_mul_self (G : Mat N n) : rt (res c b G) * rt (res c b G) = res c b G :=
  rt_mul_self (res_symm hc hb G) (inner_res_nonneg hc hb G)

/-- `|Ω^{1/2} x|² = ⟪x, Ω x⟫`. -/
theorem norm_rt_res_sq (G : Mat N n) (x : Vec N) :
    ‖rt (res c b G) x‖ ^ 2 = ⟪x, res c b G x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, rt_symm]
  congr 1
  exact DFunLike.congr_fun (rt_res_mul_self hc hb G) x

/-- `Ω^{1/2} (A + b) Ω^{1/2} = 1`. -/
theorem rt_opT_rt (G : Mat N n) : rt (res c b G) * opT c b G * rt (res c b G) = 1 := by
  set S := rt (res c b G)
  set T := opT c b G
  have h : S * S = res c b G := rt_res_mul_self hc hb G
  have h1 : T * (S * S) = 1 := by rw [h]; exact opT_mul_res hc hb G
  have h2 : (S * S) * T = 1 := by rw [h]; exact res_mul_opT hc hb G
  have h3 : S * T = T * S := by
    calc S * T = T * (S * S) * (S * T) := by rw [h1, one_mul]
      _ = T * S * (S * S * T) := by simp only [mul_assoc]
      _ = T * S := by rw [h2, mul_one]
  rw [h3, mul_assoc, h1]

/-- The Gram identity `Ω^{1/2} A Ω^{1/2} = 1 - b Ω`. -/
theorem gram_identity (G : Mat N n) (a : Vec N) :
    ∑ i, c i * ⟪col i G, rt (res c b G) a⟫_ℝ ^ 2 + b * ⟪a, res c b G a⟫_ℝ = ‖a‖ ^ 2 := by
  have h := DFunLike.congr_fun (rt_opT_rt hc hb G) a
  have h1 : ⟪a, rt (res c b G) (opT c b G (rt (res c b G) a))⟫_ℝ = ⟪a, a⟫_ℝ := congrArg _ h
  rw [← rt_symm, inner_opT_self, norm_rt_res_sq hc hb, real_inner_self_eq_norm_sq] at h1
  exact h1

end

/-! ### The random matrix -/

/-- The matrix `G` as a linear map. -/
def mat (G : Mat N n) : Vec n →L[ℝ] Vec N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β => app β G
      map_add' := fun _ _ => by simp [app_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r β => by simp [app_smul] }

/-- `mat G β = G β`. -/
@[simp] theorem mat_apply (G : Mat N n) (β : Vec n) : mat G β = app β G := rfl

/-- The diagonal matrix with entries `d_i`. -/
def dil (d : Fin n → ℝ) : Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun i => d i * w i
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun r β => by ext; simp; ring }

/-- The entries of `D w`. -/
@[simp] theorem dil_apply (d : Fin n → ℝ) (w : Vec n) (i : Fin n) : dil d w i = d i * w i := rfl

/-- `D e_i = d_i e_i`. -/
theorem dil_single (d : Fin n → ℝ) (i : Fin n) :
    dil d (EuclideanSpace.single i 1) = d i • EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `|D w|² ≤ K |w|²` if `d_i² ≤ K`. -/
theorem norm_dil_sq_le {d : Fin n → ℝ} {K : ℝ} (hd : ∀ i, d i ^ 2 ≤ K) (w : Vec n) :
    ‖dil d w‖ ^ 2 ≤ K * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dil_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- `D w ≠ 0` if `w ≠ 0` and all `d_i ≠ 0`. -/
theorem dil_ne_zero {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) {w : Vec n} (hw : w ≠ 0) :
    dil d w ≠ 0 := by
  refine fun h => hw ?_
  ext i
  have := congrArg (fun v : Vec n => v i) h
  simpa [hd i] using this

/-- `L = Ω^{1/2} G D`. -/
def fieldL (c : Fin n → ℝ) (b : ℝ) (d : Fin n → ℝ) (G : Mat N n) : Vec n →L[ℝ] Vec N :=
  (rt (res c b G)).comp ((mat G).comp (dil d))

/-- `L w = Ω^{1/2} G D w`. -/
theorem fieldL_apply (c : Fin n → ℝ) (b : ℝ) (d : Fin n → ℝ) (G : Mat N n) (w : Vec n) :
    fieldL c b d G w = rt (res c b G) (app (dil d w) G) := rfl

/-- The columns of `L`. -/
theorem fieldL_single (c : Fin n → ℝ) (b : ℝ) (d : Fin n → ℝ) (G : Mat N n) (i : Fin n) :
    fieldL c b d G (EuclideanSpace.single i 1) = d i • rt (res c b G) (col i G) := by
  rw [fieldL_apply, dil_single, app_smul]
  simp [app_single]

variable {c : Fin n → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- `|L w|² = q_{D w}`. -/
theorem norm_fieldL_sq (d : Fin n → ℝ) (G : Mat N n) (w : Vec n) :
    ‖fieldL c b d G w‖ ^ 2 = quad c b (dil d w) G := norm_rt_res_sq hc hb G _

/-- `L` is a measurable function of the matrix. -/
theorem measurable_fieldL (d : Fin n → ℝ) : Measurable (fieldL (N := N) c b d) := by
  have h1 : Continuous (mat : Mat N n → Vec n →L[ℝ] Vec N) :=
    continuous_clm_apply.2 fun β => (app β).continuous
  have h2 : Continuous fun G : Mat N n => (mat G).comp (dil d) := by fun_prop
  exact isBoundedBilinearMap_comp.continuous.measurable.comp
    ((measurable_rt.comp (continuous_res hc hb).measurable).prodMk h2.measurable)

/-- The Gram matrix of the columns of `L`. -/
theorem gram_fieldL {d lam : Fin n → ℝ} (hd : ∀ i, lam i * d i ^ 2 = c i) (G : Mat N n)
    (a : Vec N) :
    ∑ i, lam i * ⟪a, fieldL c b d G (EuclideanSpace.single i 1)⟫_ℝ ^ 2 =
      ‖a‖ ^ 2 - b * ⟪a, res c b G a⟫_ℝ := by
  rw [← gram_identity hc hb G a, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fieldL_single, real_inner_smul_right, ← rt_symm, real_inner_comm, mul_pow, ← mul_assoc, hd]

end Determinant.First

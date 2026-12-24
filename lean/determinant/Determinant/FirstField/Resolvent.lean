/-
The resolvent `(∑ c_i g_i g_iᵀ + b)⁻¹` of a fixed matrix: bounds, trace, removal of one column.
-/
module

public import Determinant.FirstField.GaussMatrix

set_option autoImplicit false

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Determinant.First

variable {N n : ℕ}

/-- `A = ∑ c_i g_i g_iᵀ`. -/
def opA (c : Fin n → ℝ) (G : Mat N n) : Vec N →L[ℝ] Vec N :=
  ∑ i, c i • (innerSL ℝ (col i G)).smulRight (col i G)

/-- `A x = ∑ c_i ⟪g_i, x⟫ g_i`. -/
theorem opA_apply (c : Fin n → ℝ) (G : Mat N n) (x : Vec N) :
    opA c G x = ∑ i, (c i * ⟪col i G, x⟫_ℝ) • col i G := by
  simp [opA, smul_smul]

/-- The bilinear form of `A`. -/
theorem inner_opA (c : Fin n → ℝ) (G : Mat N n) (x y : Vec N) :
    ⟪x, opA c G y⟫_ℝ = ∑ i, c i * (⟪col i G, x⟫_ℝ * ⟪col i G, y⟫_ℝ) := by
  rw [opA_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm x]; ring

/-- `T = A + b`. -/
def opT (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) : Vec N →L[ℝ] Vec N := opA c G + b • 1

/-- `T x = A x + b x`. -/
theorem opT_apply (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) (x : Vec N) :
    opT c b G x = opA c G x + b • x := by simp [opT]

/-- The bilinear form of `T`. -/
theorem inner_opT (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) (x y : Vec N) :
    ⟪x, opT c b G y⟫_ℝ = ∑ i, c i * (⟪col i G, x⟫_ℝ * ⟪col i G, y⟫_ℝ) + b * ⟪x, y⟫_ℝ := by
  rw [opT_apply, inner_add_right, inner_opA, real_inner_smul_right]

/-- The quadratic form of `T`. -/
theorem inner_opT_self (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) (x : Vec N) :
    ⟪x, opT c b G x⟫_ℝ = ∑ i, c i * ⟪col i G, x⟫_ℝ ^ 2 + b * ‖x‖ ^ 2 := by
  rw [inner_opT, real_inner_self_eq_norm_sq]; simp only [pow_two]

/-- `T` is symmetric. -/
theorem opT_symm (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) (x y : Vec N) :
    ⟪opT c b G x, y⟫_ℝ = ⟪x, opT c b G y⟫_ℝ := by
  rw [real_inner_comm, inner_opT, inner_opT, real_inner_comm x y]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Ω = (A + b)⁻¹`. -/
def res (c : Fin n → ℝ) (b : ℝ) (G : Mat N n) : Vec N →L[ℝ] Vec N := Ring.inverse (opT c b G)

/-- `∑_k ⟪e_k, R e_k⟫`. -/
def tr (R : Vec N →L[ℝ] Vec N) : ℝ :=
  ∑ k, ⟪EuclideanSpace.basisFun (Fin N) ℝ k, R (EuclideanSpace.basisFun (Fin N) ℝ k)⟫_ℝ

section

variable {c : Fin n → ℝ} {b : ℝ}

/-- The quadratic form of `A` is nonnegative. -/
theorem quad_nonneg (hc : ∀ i, 0 ≤ c i) (G : Mat N n) (x : Vec N) :
    0 ≤ ∑ i, c i * ⟪col i G, x⟫_ℝ ^ 2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

/-- `T` is invertible. -/
theorem isUnit_opT (hc : ∀ i, 0 ≤ c i) (hb : 0 < b) (G : Mat N n) : IsUnit (opT c b G) := by
  have hinj : Function.Injective (opT c b G) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h := inner_opT_self c b G x
    rw [hx, inner_zero_right] at h
    have h1 := quad_nonneg hc G x
    have h2 : b * ‖x‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa [hb.ne'] using h2
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (opT c b G : Vec N →ₗ[ℝ] Vec N)).1 hinj⟩

variable (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- `T Ω = 1`. -/
theorem opT_mul_res (G : Mat N n) : opT c b G * res c b G = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_opT hc hb G)

/-- `Ω T = 1`. -/
theorem res_mul_opT (G : Mat N n) : res c b G * opT c b G = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_opT hc hb G)

/-- `T (Ω x) = x`. -/
theorem opT_res (G : Mat N n) (x : Vec N) : opT c b G (res c b G x) = x :=
  DFunLike.congr_fun (opT_mul_res hc hb G) x

/-- `Ω (T x) = x`. -/
theorem res_opT (G : Mat N n) (x : Vec N) : res c b G (opT c b G x) = x :=
  DFunLike.congr_fun (res_mul_opT hc hb G) x

/-- `Ω` is symmetric. -/
theorem res_symm (G : Mat N n) (x y : Vec N) : ⟪res c b G x, y⟫_ℝ = ⟪x, res c b G y⟫_ℝ := by
  conv_lhs => rw [← opT_res hc hb G y]
  rw [← opT_symm, opT_res hc hb]

/-- The quadratic form of the resolvent. -/
theorem inner_res_eq (G : Mat N n) (x : Vec N) : ⟪x, res c b G x⟫_ℝ =
    ∑ i, c i * ⟪col i G, res c b G x⟫_ℝ ^ 2 + b * ‖res c b G x‖ ^ 2 := by
  rw [← inner_opT_self, opT_res hc hb, real_inner_comm]

/-- `b |Ω x|² ≤ ⟪x, Ω x⟫`. -/
theorem norm_res_sq_le (G : Mat N n) (x : Vec N) :
    b * ‖res c b G x‖ ^ 2 ≤ ⟪x, res c b G x⟫_ℝ := by
  rw [inner_res_eq hc hb]
  linarith [quad_nonneg hc G (res c b G x)]

/-- `Ω ≥ 0`. -/
theorem inner_res_nonneg (G : Mat N n) (x : Vec N) : 0 ≤ ⟪x, res c b G x⟫_ℝ :=
  le_trans (by positivity) (norm_res_sq_le hc hb G x)

omit hc hb in
/-- If `k |u|² ≤ ⟪x, u⟫` then `⟪x, u⟫ ≤ |x|²/k`. -/
theorem inner_le_div {k : ℝ} (hk : 0 < k) {x u : Vec N} (h : k * ‖u‖ ^ 2 ≤ ⟪x, u⟫_ℝ) :
    ⟪x, u⟫_ℝ ≤ ‖x‖ ^ 2 / k := by
  have h1 := real_inner_le_norm x u
  rw [le_div_iff₀ hk]
  nlinarith [sq_nonneg (‖x‖ - k * ‖u‖), norm_nonneg x, norm_nonneg u]

/-- `Ω ≤ 1/b`. -/
theorem inner_res_le (G : Mat N n) (x : Vec N) : ⟪x, res c b G x⟫_ℝ ≤ ‖x‖ ^ 2 / b :=
  inner_le_div hb (norm_res_sq_le hc hb G x)

/-- If `A ≥ k` then `Ω ≤ 1/k`. -/
theorem inner_res_le_of_coercive {k : ℝ} (hk : 0 < k) {G : Mat N n}
    (hG : ∀ x : Vec N, k * ‖x‖ ^ 2 ≤ ∑ i, c i * ⟪col i G, x⟫_ℝ ^ 2) (x : Vec N) :
    ⟪x, res c b G x⟫_ℝ ≤ ‖x‖ ^ 2 / k := by
  refine inner_le_div hk ?_
  rw [inner_res_eq hc hb]
  have := hG (res c b G x)
  have : 0 ≤ b * ‖res c b G x‖ ^ 2 := by positivity
  linarith

/-- The variational inequality for `Ω`. -/
theorem inner_res_ge (G : Mat N n) (x y : Vec N) :
    2 * ⟪x, y⟫_ℝ - ⟪y, opT c b G y⟫_ℝ ≤ ⟪x, res c b G x⟫_ℝ := by
  have h : 0 ≤ ⟪res c b G x - y, opT c b G (res c b G x - y)⟫_ℝ := by
    rw [inner_opT_self]
    have := quad_nonneg hc G (res c b G x - y)
    positivity
  rw [map_sub, opT_res hc hb, inner_sub_left, inner_sub_right, inner_sub_right,
    ← opT_symm c b G (res c b G x) y, opT_res hc hb, real_inner_comm x (res c b G x),
    real_inner_comm x y] at h
  linarith

/-- `Ω ≥ 1 / (∑ c_i |g_i|² + b)`. -/
theorem inner_res_lower (G : Mat N n) (x : Vec N) :
    ‖x‖ ^ 2 / (∑ i, c i * ‖col i G‖ ^ 2 + b) ≤ ⟪x, res c b G x⟫_ℝ := by
  set M := ∑ i, c i * ‖col i G‖ ^ 2 + b with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ i, c i * ‖col i G‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
    positivity
  have h1 : ⟪x, opT c b G x⟫_ℝ ≤ M * ‖x‖ ^ 2 := by
    rw [inner_opT_self, hM, add_mul, Finset.sum_mul]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (hc i)
    rw [← sq_abs]
    gcongr
    exact abs_real_inner_le_norm _ _
  have h2 := inner_res_ge hc hb G x (M⁻¹ • x)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h2
  refine le_trans ?_ h2
  have h3 : M⁻¹ * (M⁻¹ * ⟪x, opT c b G x⟫_ℝ) ≤ M⁻¹ * (M⁻¹ * (M * ‖x‖ ^ 2)) := by gcongr
  have h4 : M⁻¹ * (M⁻¹ * (M * ‖x‖ ^ 2)) = ‖x‖ ^ 2 / M := by field_simp
  have h5 : M⁻¹ * ‖x‖ ^ 2 = ‖x‖ ^ 2 / M := by field_simp
  rw [h5]; linarith

/-! ### The trace -/

omit hc hb in
/-- Parseval for the standard basis. -/
theorem sum_inner_basis (u v : Vec N) :
    ∑ k, ⟪EuclideanSpace.basisFun (Fin N) ℝ k, u⟫_ℝ * ⟪EuclideanSpace.basisFun (Fin N) ℝ k, v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  rw [← OrthonormalBasis.sum_inner_mul_inner (EuclideanSpace.basisFun (Fin N) ℝ) u v]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm u]

/-- `Tr Ω ≥ 0`. -/
theorem tr_res_nonneg (G : Mat N n) : 0 ≤ tr (res c b G) :=
  Finset.sum_nonneg fun _ _ => inner_res_nonneg hc hb G _

/-- `Tr Ω ≤ N/b`. -/
theorem tr_res_le (G : Mat N n) : tr (res c b G) ≤ N / b := by
  refine (Finset.sum_le_sum fun k _ => inner_res_le hc hb G _).trans_eq ?_
  simp [div_eq_mul_inv]

/-- `Tr Ω ≤ N/k` if `A ≥ k`. -/
theorem tr_res_le_of_coercive {k : ℝ} (hk : 0 < k) {G : Mat N n}
    (hG : ∀ x : Vec N, k * ‖x‖ ^ 2 ≤ ∑ i, c i * ⟪col i G, x⟫_ℝ ^ 2) :
    tr (res c b G) ≤ N / k := by
  refine (Finset.sum_le_sum fun k _ => inner_res_le_of_coercive hc hb hk hG _).trans_eq ?_
  simp [div_eq_mul_inv]

/-- `Tr(Ω (A + b)) = N`. -/
theorem trace_identity (G : Mat N n) :
    ∑ i, c i * ⟪col i G, res c b G (col i G)⟫_ℝ + b * tr (res c b G) = N := by
  have h : ∀ x : Vec N, ⟪x, x⟫_ℝ =
      ∑ i, c i * (⟪col i G, x⟫_ℝ * ⟪x, res c b G (col i G)⟫_ℝ) + b * ⟪x, res c b G x⟫_ℝ := by
    intro x
    conv_lhs => rw [← opT_res hc hb G x, inner_opT]
    rw [opT_res hc hb]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← res_symm hc hb G x, real_inner_comm (col i G) (res c b G x)]
  have h2 : ∑ k, ⟪EuclideanSpace.basisFun (Fin N) ℝ k, EuclideanSpace.basisFun (Fin N) ℝ k⟫_ℝ
      = N := by simp
  rw [← h2, Finset.sum_congr rfl fun k _ => h _, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← sum_inner_basis (col i G)]
  simp only [real_inner_comm (col i G)]

end

/-! ### Removing one column -/

/-- The quantity `τ_i = ⟪g_i, Ω_i g_i⟫`, where `Ω_i` is the resolvent without the column `i`. -/
def tau (c : Fin n → ℝ) (b : ℝ) (i : Fin n) (G : Mat N n) : ℝ :=
  ⟪col i G, res (Function.update c i 0) b G (col i G)⟫_ℝ

variable {c : Fin n → ℝ} {b : ℝ}

/-- The weights stay nonnegative if one is replaced by zero. -/
theorem update_nonneg (hc : ∀ i, 0 ≤ c i) (i : Fin n) : ∀ j, 0 ≤ Function.update c i 0 j := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h, hc j]

/-- `T` is `T` without the column `i` plus a rank-one term. -/
theorem opT_update (i : Fin n) (G : Mat N n) (x : Vec N) :
    opT c b G x = opT (Function.update c i 0) b G x + (c i * ⟪col i G, x⟫_ℝ) • col i G := by
  have h : ∀ j, (c j * ⟪col j G, x⟫_ℝ) • col j G =
      (Function.update c i 0 j * ⟪col j G, x⟫_ℝ) • col j G +
        if j = i then (c i * ⟪col i G, x⟫_ℝ) • col i G else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [opT_apply, opT_apply, opA_apply, opA_apply, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

/-- `T` depends only on the columns with nonzero weight, up to their signs. -/
theorem opT_congr {c' : Fin n → ℝ} {G G' : Mat N n}
    (h : ∀ i, c' i = 0 ∨ col i G = col i G' ∨ col i G = -col i G') :
    opT c' b G = opT c' b G' := by
  ext1 x
  rw [opT_apply, opT_apply, opA_apply, opA_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h | h | h <;> simp [h]

/-- `Ω_i` does not depend on the column `i`. -/
theorem res_update_repl (i : Fin n) (p : Mat N n × Vec N) :
    res (Function.update c i 0) b (repl i p) = res (Function.update c i 0) b p.1 := by
  unfold res
  rw [opT_congr fun j => ?_]
  by_cases h : j = i
  · subst h; simp
  · exact Or.inr (Or.inl (col_repl_ne h p))

/-- `Ω` does not change if the sign of a column is reversed. -/
theorem res_flip (i : Fin n) (G : Mat N n) : res c b (flip i G) = res c b G := by
  unfold res
  rw [opT_congr fun j => ?_]
  by_cases h : j = i
  · subst h; exact Or.inr (Or.inr (col_flip_self j G))
  · exact Or.inr (Or.inl (col_flip_ne h G))

variable (hc : ∀ i, 0 ≤ c i) (hb : 0 < b)
include hc hb

/-- `τ_i ≥ 0`. -/
theorem tau_nonneg (i : Fin n) (G : Mat N n) : 0 ≤ tau c b i G :=
  inner_res_nonneg (update_nonneg hc i) hb G _

/-- Sherman-Morrison for the column itself. -/
theorem res_col (i : Fin n) (G : Mat N n) : (1 + c i * tau c b i G) • res c b G (col i G) =
    res (Function.update c i 0) b G (col i G) := by
  have h := opT_update (c := c) (b := b) i G (res (Function.update c i 0) b G (col i G))
  rw [opT_res (update_nonneg hc i) hb] at h
  have h2 := congrArg (res c b G) h
  rw [res_opT hc hb] at h2
  rw [h2, add_smul, map_add, map_smul, one_smul]
  rfl

/-- `⟪g_i, Ω g_i⟫ = τ_i / (1 + c_i τ_i)`. -/
theorem inner_res_col (i : Fin n) (G : Mat N n) :
    ⟪col i G, res c b G (col i G)⟫_ℝ = tau c b i G / (1 + c i * tau c b i G) := by
  have h0 := tau_nonneg hc hb i G
  have h1 : 0 < 1 + c i * tau c b i G := by have := hc i; positivity
  rw [eq_div_iff h1.ne', mul_comm, ← real_inner_smul_right, res_col hc hb]
  rfl

/-- Sherman-Morrison for the quadratic form. -/
theorem inner_res_update_sub (i : Fin n) (G : Mat N n) (x : Vec N) :
    ⟪x, res (Function.update c i 0) b G x⟫_ℝ - ⟪x, res c b G x⟫_ℝ =
      c i * ⟪x, res (Function.update c i 0) b G (col i G)⟫_ℝ ^ 2 / (1 + c i * tau c b i G) := by
  have h0 := tau_nonneg hc hb i G
  have h1 : 0 < 1 + c i * tau c b i G := by have := hc i; positivity
  have h := opT_update (c := c) (b := b) i G (res (Function.update c i 0) b G x)
  rw [opT_res (update_nonneg hc i) hb] at h
  have h2 := congrArg (fun y => ⟪x, res c b G y⟫_ℝ) h
  simp only [res_opT hc hb, map_add, map_smul, inner_add_right, real_inner_smul_right] at h2
  have h3 : ⟪x, res c b G (col i G)⟫_ℝ =
      ⟪x, res (Function.update c i 0) b G (col i G)⟫_ℝ / (1 + c i * tau c b i G) := by
    rw [eq_div_iff h1.ne', mul_comm, ← real_inner_smul_right, res_col hc hb]
  rw [h2, h3, ← res_symm (update_nonneg hc i) hb, real_inner_comm x]
  ring

/-- The trace changes by at most `1/b` if one column is removed. -/
theorem abs_tr_update_sub_le (i : Fin n) (G : Mat N n) :
    |tr (res (Function.update c i 0) b G) - tr (res c b G)| ≤ 1 / b := by
  have h0 := tau_nonneg hc hb i G
  have hci := hc i
  have h1 : 0 < 1 + c i * tau c b i G := by positivity
  have h : tr (res (Function.update c i 0) b G) - tr (res c b G) =
      c i * ‖res (Function.update c i 0) b G (col i G)‖ ^ 2 / (1 + c i * tau c b i G) := by
    rw [tr, tr, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun k _ => inner_res_update_sub hc hb i G _, ← Finset.sum_div,
      ← Finset.mul_sum, ← real_inner_self_eq_norm_sq, ← sum_inner_basis]
    simp only [pow_two]
  have h2 : b * ‖res (Function.update c i 0) b G (col i G)‖ ^ 2 ≤ tau c b i G :=
    norm_res_sq_le (update_nonneg hc i) hb G _
  rw [h, abs_of_nonneg (by positivity), div_le_div_iff₀ h1 hb]
  nlinarith [mul_le_mul_of_nonneg_left h2 hci]

end Determinant.First

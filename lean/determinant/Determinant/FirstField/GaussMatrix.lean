/-
The space of `N × n` matrices with its standard Gaussian measure: columns, images of vectors.
-/
module

public import Determinant.Gaussian.Quadratic

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.First

/-- The space of `N × n` matrices with the Hilbert-Schmidt norm. -/
abbrev Mat (N n : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

variable {N n : ℕ}

/-- The `i`-th column. -/
def col (i : Fin n) : Mat N n →L[ℝ] Vec N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => WithLp.toLp 2 fun a => G (a, i)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }

/-- The entries of a column. -/
@[simp] theorem col_apply (i : Fin n) (G : Mat N n) (a : Fin N) : col i G a = G (a, i) := rfl

/-- The product `G β`. -/
def app (β : Vec n) : Mat N n →L[ℝ] Vec N := ∑ i, β i • col i

/-- `G β = ∑ β_i g_i`. -/
theorem app_apply (β : Vec n) (G : Mat N n) : app β G = ∑ i, β i • col i G := by
  simp [app]

/-- The vector `(⟪x, g_i⟫)_i`. -/
def row (x : Vec N) : Mat N n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => WithLp.toLp 2 fun i => ⟪x, col i G⟫_ℝ
      map_add' := fun _ _ => by ext; simp [inner_add_right]
      map_smul' := fun _ _ => by ext; simp [real_inner_smul_right] }

/-- The entries of `Gᵀ x`. -/
@[simp] theorem row_apply (x : Vec N) (G : Mat N n) (i : Fin n) : row x G i = ⟪x, col i G⟫_ℝ := rfl

/-- The matrix `x βᵀ`. -/
def outer (x : Vec N) (β : Vec n) : Mat N n := WithLp.toLp 2 fun p => x p.1 * β p.2

/-- `|x βᵀ| = |x| |β|`. -/
theorem norm_outer (x : Vec N) (β : Vec n) : ‖outer x β‖ = ‖x‖ * ‖β‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [outer, mul_pow]

/-- `⟪x, G β⟫ = ∑ β_i ⟪x, g_i⟫`. -/
theorem inner_app (x : Vec N) (β : Vec n) (G : Mat N n) :
    ⟪x, app β G⟫_ℝ = ∑ i, β i * ⟪x, col i G⟫_ℝ := by
  simp [app_apply, inner_sum, real_inner_smul_right]

/-- `⟪x βᵀ, G⟫ = ⟪x, G β⟫`. -/
theorem inner_outer (x : Vec N) (β : Vec n) (G : Mat N n) :
    ⟪outer x β, G⟫_ℝ = ⟪x, app β G⟫_ℝ := by
  rw [inner_app]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, col_apply, Fintype.sum_prod_type,
    outer, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- `⟪β, Gᵀ x⟫ = ⟪x, G β⟫`. -/
theorem inner_row (x : Vec N) (β : Vec n) (G : Mat N n) :
    ⟪β, row x G⟫_ℝ = ⟪x, app β G⟫_ℝ := by
  rw [inner_app]
  simp only [PiLp.inner_apply (𝕜 := ℝ) β, RCLike.inner_apply, conj_trivial, row_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The adjoint of `G ↦ G β`. -/
theorem adjoint_app (x : Vec N) (β : Vec n) :
    ContinuousLinearMap.adjoint (app (N := N) β) x = outer x β := by
  refine ext_inner_right ℝ fun G => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_outer]

/-- The adjoint of `G ↦ Gᵀ x`. -/
theorem adjoint_row (x : Vec N) (β : Vec n) :
    ContinuousLinearMap.adjoint (row (n := n) x) β = outer x β := by
  refine ext_inner_right ℝ fun G => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_outer, inner_row]

/-- `|G β| ≤ |G| |β|`. -/
theorem norm_app_le (β : Vec n) (G : Mat N n) : ‖app β G‖ ≤ ‖G‖ * ‖β‖ := by
  rcases eq_or_ne (app β G) 0 with h | h
  · rw [h, norm_zero]; positivity
  · refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 h)
    rw [← real_inner_self_eq_norm_mul_norm, ← inner_outer]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_outer]; ring

/-- `∑ |g_i|² = |G|²`. -/
theorem sum_norm_col_sq (G : Mat N n) : ∑ i, ‖col i G‖ ^ 2 = ‖G‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, col_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- `G (r β) = r G β`. -/
theorem app_smul (r : ℝ) (β : Vec n) : app (N := N) (r • β) = r • app β := by
  ext1 G; simp [app_apply, Finset.smul_sum, mul_smul]

/-- `G (β - β') = G β - G β'`. -/
theorem app_sub (β β' : Vec n) (G : Mat N n) : app (β - β') G = app β G - app β' G := by
  simp [app_apply, sub_smul]

/-- `G e_i = g_i`. -/
theorem app_single (i : Fin n) (G : Mat N n) : app (EuclideanSpace.single i 1) G = col i G := by
  simp [app_apply, ite_smul]

/-- `G β` is a standard Gaussian vector if `|β| = 1`. -/
theorem map_app {β : Vec n} (hβ : ‖β‖ = 1) :
    (stdGaussian (Mat N n)).map (app β) = stdGaussian (Vec N) :=
  stdGaussian_map_coisometry _ fun x => by rw [adjoint_app, norm_outer, hβ, mul_one]

/-- `Gᵀ x` is a standard Gaussian vector if `|x| = 1`. -/
theorem map_row {x : Vec N} (hx : ‖x‖ = 1) :
    (stdGaussian (Mat N n)).map (row x) = stdGaussian (Vec n) :=
  stdGaussian_map_coisometry _ fun β => by rw [adjoint_row, norm_outer, hx, one_mul]

/-- `|T g|²` summed over a basis, for `T = app β`. -/
theorem sum_norm_app_single (β : Vec n) :
    ∑ p, ‖app (N := N) β (EuclideanSpace.basisFun (Fin N × Fin n) ℝ p)‖ ^ 2 = N * ‖β‖ ^ 2 := by
  have h : ∀ p : Fin N × Fin n, app (N := N) β (EuclideanSpace.basisFun (Fin N × Fin n) ℝ p) =
      EuclideanSpace.single p.1 (β p.2) := by
    rintro ⟨a, i⟩
    ext a'
    simp only [app_apply, EuclideanSpace.basisFun_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, col_apply, smul_eq_mul, PiLp.single_apply, Prod.mk.injEq]
    by_cases ha : a' = a <;> simp [ha]
  simp only [h, PiLp.norm_single, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.real_norm_sq_eq]

/-! ### Changing the sign of one column, and replacing one column -/

/-- The matrix with the sign of the column `i` reversed. -/
def flip (i : Fin n) : Mat N n →L[ℝ] Mat N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => WithLp.toLp 2 fun p => if p.2 = i then -G p else G p
      map_add' := fun _ _ => by ext p; by_cases h : p.2 = i <;> simp [h, add_comm]
      map_smul' := fun _ _ => by ext p; by_cases h : p.2 = i <;> simp [h] }

/-- The entries of `flip i G`. -/
theorem flip_apply (i : Fin n) (G : Mat N n) (p : Fin N × Fin n) :
    flip i G p = if p.2 = i then -G p else G p := rfl

/-- The column `i` changes its sign. -/
theorem col_flip_self (i : Fin n) (G : Mat N n) : col i (flip i G) = -col i G := by
  ext a; simp [flip_apply]

/-- The other columns do not change. -/
theorem col_flip_ne {i j : Fin n} (h : j ≠ i) (G : Mat N n) : col j (flip i G) = col j G := by
  ext a; simp [flip_apply, h]

/-- `flip i` is an isometry. -/
theorem norm_flip (i : Fin n) (G : Mat N n) : ‖flip i G‖ = ‖G‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [flip_apply]; split_ifs <;> ring

/-- Changing the sign of one column preserves the Gaussian measure. -/
theorem map_flip (i : Fin n) : (stdGaussian (Mat N n)).map (flip i) = stdGaussian (Mat N n) := by
  refine stdGaussian_map_coisometry _ fun x => ?_
  have h : ContinuousLinearMap.adjoint (flip i) x = flip i x := by
    refine ext_inner_right ℝ fun G => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flip_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [h, norm_flip]

/-- The matrix with the column `i` replaced by `h`. -/
def repl (i : Fin n) (p : Mat N n × Vec N) : Mat N n :=
  WithLp.toLp 2 fun q => if q.2 = i then p.2 q.1 else p.1 q

/-- The entries of `repl i p`. -/
theorem repl_apply (i : Fin n) (p : Mat N n × Vec N) (q : Fin N × Fin n) :
    repl i p q = if q.2 = i then p.2 q.1 else p.1 q := rfl

/-- The column `i` is the new one. -/
theorem col_repl_self (i : Fin n) (p : Mat N n × Vec N) : col i (repl i p) = p.2 := by
  ext a; simp [repl_apply]

/-- The other columns are the old ones. -/
theorem col_repl_ne {i j : Fin n} (h : j ≠ i) (p : Mat N n × Vec N) :
    col j (repl i p) = col j p.1 := by
  ext a; simp [repl_apply, h]

/-- `repl i` is continuous. -/
theorem continuous_repl (i : Fin n) : Continuous (repl (N := N) i) := by
  unfold repl
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)
  split_ifs <;> fun_prop

/-- The norm splits into the column `i` and the rest. -/
theorem norm_repl_sq (i : Fin n) (t : Mat N n) : ‖repl i (t, 0)‖ ^ 2 + ‖col i t‖ ^ 2 = ‖t‖ ^ 2 := by
  simp only [← sum_norm_col_sq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ) (fun j => ‖col j t‖ ^ 2) (Finset.mem_univ i),
    col_repl_self]
  rw [Finset.sum_congr rfl fun j hj => by rw [col_repl_ne (Finset.ne_of_mem_erase hj)]]
  simp [add_comm]

/-- The inner product splits into the column `i` and the rest. -/
theorem inner_repl (i : Fin n) (p : Mat N n × Vec N) (t : Mat N n) :
    ⟪repl i p, t⟫_ℝ = ⟪p.1, repl i (t, 0)⟫_ℝ + ⟪p.2, col i t⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, col_apply, repl_apply,
    Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : t (a, i) * p.2 a = ∑ j, if j = i then t (a, i) * p.2 a else 0 := by simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h]

/-- An independent copy of one column does not change the law. -/
theorem map_repl (i : Fin n) :
    ((stdGaussian (Mat N n)).prod (stdGaussian (Vec N))).map (repl i) = stdGaussian (Mat N n) := by
  have hm : Measurable (repl (N := N) i) := (continuous_repl i).measurable
  have : IsProbabilityMeasure
      (((stdGaussian (Mat N n)).prod (stdGaussian (Vec N))).map (repl i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [inner_repl, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun G => Complex.exp (⟪G, repl i (t, 0)⟫_ℝ * Complex.I))
    (fun g => Complex.exp (⟪g, col i t⟫_ℝ * Complex.I)), ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h := congrArg (fun r : ℝ => (r : ℂ)) (norm_repl_sq i t)
  push_cast at h
  rw [← h]
  ring

/-- `repl i` preserves the Gaussian measures. -/
theorem measurePreserving_repl (i : Fin n) : MeasurePreserving (repl i)
    ((stdGaussian (Mat N n)).prod (stdGaussian (Vec N))) (stdGaussian (Mat N n)) :=
  ⟨(continuous_repl i).measurable, map_repl i⟩

/-! ### No atoms -/

/-- A standard Gaussian vector in `ℝ^N`, `N ≥ 1`, is almost surely nonzero. -/
theorem ae_ne_zero (hN : 0 < N) : ∀ᵐ g ∂stdGaussian (Vec N), g ≠ 0 := by
  let e : Vec N := EuclideanSpace.single ⟨0, hN⟩ 1
  have hmap : (stdGaussian (Vec N)).map (innerSL ℝ e) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    congr
    · exact integral_strongDual_stdGaussian _
    · rw [variance_dual_stdGaussian]; simp [e]
  have h0 : ∀ᵐ r ∂(stdGaussian (Vec N)).map (innerSL ℝ e), r ≠ 0 := by
    rw [hmap]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact Measure.ae_ne _ 0
  have h1 := ae_of_ae_map (innerSL ℝ e).continuous.aemeasurable h0
  filter_upwards [h1] with g hg h
  exact hg (by simp [h])

/-- `G β ≠ 0` almost surely if `β ≠ 0`. -/
theorem ae_app_ne_zero (hN : 0 < N) {β : Vec n} (hβ : β ≠ 0) :
    ∀ᵐ G ∂stdGaussian (Mat N n), app β G ≠ 0 := by
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have h1 : ‖‖β‖⁻¹ • β‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  have h2 := ae_ne_zero hN
  rw [← map_app (n := n) h1] at h2
  filter_upwards [ae_of_ae_map (app _).continuous.aemeasurable h2] with G hG h
  exact hG (by rw [app_smul]; simp [h])

end Determinant.First

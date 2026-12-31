import Results.Exchange.Defs
import Results.Exchange.Imports

/-! Helpers of package B7: chain rule for gradient and Laplacian, the norm, one variable. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Calculus

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian as the sum of the second derivatives along an orthonormal basis. -/
theorem lap_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (y : E) :
    Laplacian.laplacian f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (b i) (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp [iteratedFDeriv_two_apply]

/-- The inner product with the gradient is the derivative. -/
theorem inner_grad (f : E → ℝ) (y v : E) : inner ℝ (gradient f y) v = fderiv ℝ f y v := by
  simp [gradient]

/-- The squares of the partial derivatives add up to the square of the gradient. -/
theorem sum_sq_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (y : E) :
    ∑ i, fderiv ℝ f y (b i) * fderiv ℝ f y (b i) = ‖gradient f y‖ ^ 2 := by
  have h := b.sum_inner_mul_inner (gradient f y) (gradient f y)
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient f y) (b i), inner_grad]

/-- Gradient and Laplacian of `k ∘ g`. -/
theorem comp {k : ℝ → ℝ} {g : E → ℝ} {y : E} (hk : ContDiffAt ℝ 2 k (g y))
    (hg : ContDiffAt ℝ 2 g y) :
    gradient (fun z => k (g z)) y = deriv k (g y) • gradient g y ∧
    Laplacian.laplacian (fun z => k (g z)) y
      = deriv k (g y) * Laplacian.laplacian g y + deriv (deriv k) (g y) * ‖gradient g y‖ ^ 2 := by
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 g z ∧ ContDiffAt ℝ 2 k (g z) :=
    (hg.eventually (by simp)).and (hg.continuousAt.eventually (hk.eventually (by simp)))
  have h1 : fderiv ℝ (fun z => k (g z)) =ᶠ[𝓝 y] fun z => deriv k (g z) • fderiv ℝ g z := by
    filter_upwards [hev] with z hz
    exact ((hz.2.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
      (hz.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  constructor
  · simp only [gradient, h1.eq_of_nhds, map_smulₛₗ]
    simp
  · have hdk : DifferentiableAt ℝ (deriv k) (g y) := by
      have : ContDiffAt ℝ 1 (fun t => fderiv ℝ k t 1) (g y) :=
        (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      simpa only [fderiv_apply_one_eq_deriv] using this.differentiableAt one_ne_zero
    have hc : HasFDerivAt (fun z => deriv k (g z))
        (deriv (deriv k) (g y) • fderiv ℝ g y) y :=
      hdk.hasDerivAt.comp_hasFDerivAt y (hg.differentiableAt (by simp)).hasFDerivAt
    have hf : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun z => deriv k (g z) • fderiv ℝ g z)
        (deriv k (g y) • fderiv ℝ (fderiv ℝ g) y
          + (deriv (deriv k) (g y) • fderiv ℝ g y).smulRight (fderiv ℝ g y)) y := hc.smul hf
    have h3 := h1.fderiv_eq.trans h2.fderiv
    rw [lap_eq_sum (stdOrthonormalBasis ℝ E), lap_eq_sum (stdOrthonormalBasis ℝ E),
      ← sum_sq_fderiv (stdOrthonormalBasis ℝ E) g y, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring

omit [FiniteDimensional ℝ E] in
/-- The squared distance to `c` is smooth. -/
theorem contDiff_sq (c : E) : ContDiff ℝ 2 (fun z : E => ‖z - c‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

/-- Gradient and Laplacian of the squared distance. -/
theorem sq_dist (c y : E) :
    gradient (fun z : E => ‖z - c‖ ^ 2) y = (2 : ℝ) • (y - c) ∧
    Laplacian.laplacian (fun z : E => ‖z - c‖ ^ 2) y = 2 * Module.finrank ℝ E := by
  have h1 : fderiv ℝ (fun z : E => ‖z - c‖ ^ 2) = fun z => (2 : ℝ) • innerSL ℝ (z - c) := by
    funext z
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c).norm_sq
    refine h.fderiv.trans ?_
    ext v
    simp
  constructor
  · refine ext_inner_right ℝ fun v => ?_
    rw [inner_grad, h1]
    simp [inner_smul_left, inner_sub_left]
  · have h2 : HasFDerivAt (fun z : E => (2 : ℝ) • innerSL ℝ (z - c))
        ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
      have h := ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c)).const_smul (2 : ℝ)
      exact h
    have h3 : ∀ i, fderiv ℝ (fderiv ℝ (fun z : E => ‖z - c‖ ^ 2)) y
        (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = 2 := by
      intro i
      rw [h1, h2.fderiv]
      have h4 : inner ℝ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 i, one_pow]
      have h5 : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (stdOrthonormalBasis ℝ E i)
          (stdOrthonormalBasis ℝ E i) = 1 := h4
      simp only [smul_apply, h5]
      norm_num
    rw [lap_eq_sum (stdOrthonormalBasis ℝ E), Finset.sum_congr rfl fun i _ => h3 i]
    simp [mul_comm]

end Hilbert

/-- The distance to `c` is `C²` away from `c`. -/
theorem contDiffAt_dist {c y : E3} (hy : y ≠ c) : ContDiffAt ℝ 2 (fun z : E3 => ‖z - c‖) y :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)

/-- Gradient and Laplacian of the distance to `c` in three dimensions. -/
theorem dist_E3 {c y : E3} (hy : y ≠ c) :
    gradient (fun z : E3 => ‖z - c‖) y = ‖y - c‖⁻¹ • (y - c) ∧
    Laplacian.laplacian (fun z : E3 => ‖z - c‖) y = 2 / ‖y - c‖ := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hq : 0 < ‖y - c‖ ^ 2 := pow_pos hr 2
  have hsqrt : Real.sqrt (‖y - c‖ ^ 2) = ‖y - c‖ := Real.sqrt_sq hr.le
  have hfun : (fun z : E3 => ‖z - c‖) = fun z => Real.sqrt (‖z - c‖ ^ 2) :=
    funext fun z => (Real.sqrt_sq (norm_nonneg _)).symm
  have hd : ∀ t : ℝ, 0 < t → deriv Real.sqrt t = 1 / (2 * Real.sqrt t) := fun t ht =>
    (Real.hasDerivAt_sqrt ht.ne').deriv
  have hdd : deriv (deriv Real.sqrt) (‖y - c‖ ^ 2)
      = -(1 / (4 * ‖y - c‖ ^ 3)) := by
    have he : deriv Real.sqrt =ᶠ[𝓝 (‖y - c‖ ^ 2)] fun t => (2 * Real.sqrt t)⁻¹ := by
      filter_upwards [eventually_gt_nhds hq] with t ht
      rw [hd t ht, one_div]
    have h2 : HasDerivAt (fun t => (2 * Real.sqrt t)⁻¹)
        (-(2 * (1 / (2 * Real.sqrt (‖y - c‖ ^ 2)))) / (2 * Real.sqrt (‖y - c‖ ^ 2)) ^ 2)
        (‖y - c‖ ^ 2) :=
      ((Real.hasDerivAt_sqrt hq.ne').const_mul 2).inv (by rw [hsqrt]; positivity)
    rw [he.deriv_eq, h2.deriv, hsqrt]
    field_simp
    ring
  have h := comp (k := Real.sqrt) (g := fun z : E3 => ‖z - c‖ ^ 2) (y := y)
    (Real.contDiffAt_sqrt hq.ne') (contDiff_sq c).contDiffAt
  obtain ⟨s1, s2⟩ := sq_dist c y
  rw [hfun, h.1, h.2, s1, s2, hd _ hq, hdd, hsqrt, norm_smul, finrank_euclideanSpace_fin]
  constructor
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [Real.norm_ofNat]
    push_cast
    field_simp
    ring

/-! ### One electron variable -/

variable {n : ℕ}

/-- Freezing all electrons but `i` is smooth. -/
theorem contDiffAt_slice {G : Pos n → ℝ} {x : Pos n} (hG : ContDiffAt ℝ 2 G x) (i : Fin n) :
    ContDiffAt ℝ 2 (fun y => G (Function.update x i y)) (x i) := by
  have h : ContDiffAt ℝ 2 G (Function.update x i (x i)) := by rwa [Function.update_eq_self]
  exact h.comp (x i) (contDiff_update 2 x i).contDiffAt

/-- Second derivatives of a slice are second derivatives along the directions of electron `i`. -/
theorem fderiv2_slice {G : Pos n → ℝ} {x : Pos n} (hG : ContDiffAt ℝ 2 G x) (i : Fin n)
    (v w : E3) :
    fderiv ℝ (fderiv ℝ (fun y => G (Function.update x i y))) (x i) v w
      = fderiv ℝ (fderiv ℝ G) x (Pi.single i v) (Pi.single i w) := by
  set S : E3 →L[ℝ] Pos n := ContinuousLinearMap.single ℝ (fun _ : Fin n => E3) i with hS
  have hu : ∀ y : E3, HasFDerivAt (Function.update x i) S y := by
    intro y
    refine (hasFDerivAt_update x y).congr_fderiv ?_
    ext v j : 2
    rcases eq_or_ne j i with rfl | hj
    · simp [hS]
    · simp [hS, hj]
  have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
  have hev : ∀ᶠ y in 𝓝 (x i), DifferentiableAt ℝ G (Function.update x i y) := by
    have h1 : ∀ᶠ z in 𝓝 (Function.update x i (x i)), DifferentiableAt ℝ G z := by
      rw [h0]
      exact (hG.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    exact (hu (x i)).continuousAt.eventually h1
  have h1 : fderiv ℝ (fun y => G (Function.update x i y))
      =ᶠ[𝓝 (x i)] fun y => (fderiv ℝ G (Function.update x i y)).comp S := by
    filter_upwards [hev] with y hy
    exact (hy.hasFDerivAt.comp y (hu y)).fderiv
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (Function.update x i (x i)) := by
    rw [h0]
    exact ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ E3 (Pos n) ℝ).flip S).hasFDerivAt.comp (x i)
    (h2.comp (x i) (hu (x i)))
  have h4 := h1.fderiv_eq.trans (show fderiv ℝ
    (fun y => (fderiv ℝ G (Function.update x i y)).comp S) (x i) = _ from h3.fderiv)
  rw [h4]
  simp [hS]

end Results.Exchange.Calculus

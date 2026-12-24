module

public import NextOrder.OneTheorem.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A representation of a function by means over balls and its Laplacian

Package F2.  With the Gaussian `p_t` one has `u = p_T*u - ∫_0^T p_t*Δu dt`.  In the variable
`s = (2t)^{1/2}` this is

  `u(x) = ∫ u(x+Sy) G(y) dy - ∫_0^S s ∫ Δu(x+sy) H(y) dy ds`,  `G = H` the normal density.

The only property of the Gaussian that is used is `∇H(y) = -y G(y)`.  Such pairs exist also with
**compact support**: `H(y) = η(|y|²)`, `G(y) = -2η'(|y|²)`.  So no cut-off function is needed for
estimates in a ball.

* `F2.Ker φ`: `φ` is smooth and vanishes outside the closed unit ball;
* `F2.exists_ker`: a pair `G, H` with `∇H = -yG` and `∫ G = 1`;
* `F2.ibp`: integration by parts, `∫ s ∂_i f(x+sy) φ(y) dy = -∫ f(x+sy) ∂_i φ(y) dy`;
* `F2.rep`: the representation;
* `F2.rep_pd`: the same for `∂_i z`, with the derivative of `Δz` on the kernel.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.F2

variable {d : ℕ}

/-! ## Partial derivatives -/

theorem smooth_pd {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (j : Fin d) : ContDiff ℝ ∞ (pd j U) :=
  (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem abs_pd_le (U : Pos d → ℝ) (j : Fin d) (x : Pos d) : |pd j U x| ≤ ‖fderiv ℝ U x‖ := by
  have h := (fderiv ℝ U x).le_opNorm (eb j)
  simpa [pd] using h

theorem apply_eq_sum (L : Pos d →L[ℝ] ℝ) (y : Pos d) : L y = ∑ i, y i * L (eb i) := by
  have hy : y = ∑ j, y j • eb j := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum]

/-- The norm of a linear map is at most the sum of the norms of its coefficients. -/
theorem norm_le_sum_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pos d →L[ℝ] E) : ‖L‖ ≤ ∑ j, ‖L (eb j)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ j, x j • eb j := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le x j

theorem pd_pd (U : Pos d → ℝ) (hU : ContDiff ℝ ∞ U) (i j : Fin d) (x : Pos d) :
    pd i (pd j U) x = fderiv ℝ (fderiv ℝ U) x (eb i) (eb j) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ U) x :=
    ((hU.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (eb j) x)).fderiv
  rw [pd, show pd j U = fun y => fderiv ℝ U y (eb j) from rfl, h]
  simp

/-- Second derivatives commute. -/
theorem pd_comm {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (i j : Fin d) :
    pd i (pd j U) = pd j (pd i U) := by
  funext x
  rw [pd_pd U hU, pd_pd U hU]
  exact (hU.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → Pos d → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (j : Fin d) (x : Pos d) : pd j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd j (f i) x := by
  simp only [pd]
  rw [fderiv_fun_sum fun i _ => ((hf i).differentiable (by simp)) x]
  simp

theorem pd_mul {u v : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Fin d)
    (x : Pos d) : pd j (fun y => u y * v y) x = u x * pd j v x + v x * pd j u x := by
  have h : HasFDerivAt (fun y => u y * v y) _ x :=
    ((hu.differentiable (by simp)) x).hasFDerivAt.mul ((hv.differentiable (by simp)) x).hasFDerivAt
  rw [pd, h.fderiv]
  rfl

/-- `Δu` as the sum of the second derivatives. -/
def lap (u : Pos d → ℝ) (x : Pos d) : ℝ := ∑ i, pd i (pd i u) x

theorem smooth_lap {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) :=
  ContDiff.sum fun i _ => smooth_pd (smooth_pd hu i) i

theorem lap_pd {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin d) (x : Pos d) :
    lap (pd j u) x = pd j (lap u) x := by
  rw [show lap u = fun y => ∑ i, pd i (pd i u) y from rfl,
    pd_sum _ fun i => smooth_pd (smooth_pd hu i) i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_comm hu i j, pd_comm (smooth_pd hu i) i j]

/-! ## Kernels with compact support -/

/-- A smooth function that vanishes outside the closed unit ball. -/
structure Ker (φ : Pos d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  zero : ∀ y, 1 < ‖y‖ → φ y = 0

namespace Ker

variable {φ : Pos d → ℝ}

theorem pd (h : Ker φ) (i : Fin d) : Ker (pd i φ) := by
  refine ⟨smooth_pd h.smooth i, fun y hy => ?_⟩
  have h1 : φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
    exact h.zero w hw
  rw [NextOrder.pd, h1.fderiv_eq]
  simp

theorem hcs (h : Ker φ) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => h.zero y (by simpa using hy)

theorem integrable_mul (h : Ker φ) {f : Pos d → ℝ} (hf : Continuous f) :
    Integrable fun y => f y * φ y :=
  (hf.mul h.smooth.continuous).integrable_of_hasCompactSupport h.hcs.mul_left

theorem integrable (h : Ker φ) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.hcs

theorem coord_mul (h : Ker φ) (i : Fin d) : Ker fun y => y i * φ y :=
  ⟨ContDiff.mul (by fun_prop) h.smooth, fun y hy => by rw [h.zero y hy, mul_zero]⟩

/-- If `|f| ≤ K` on the closed unit ball, then `|∫ fφ| ≤ K ∫ |φ|`. -/
theorem bound (h : Ker φ) {f : Pos d → ℝ} {K : ℝ} (hK : ∀ y, ‖y‖ ≤ 1 → |f y| ≤ K) :
    |∫ y, f y * φ y| ≤ K * ∫ y, |φ y| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.abs.const_mul K) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact mul_le_mul_of_nonneg_right (hK y hy) (abs_nonneg _)
  · simp [h.zero y hy]

/-- Integrals against a kernel depend continuously on a parameter. -/
theorem continuous_param (h : Ker φ) {f : ℝ → Pos d → ℝ} (hf : Continuous f.uncurry) :
    Continuous fun s => ∫ y, f s y * φ y := by
  have h1 : Continuous fun s => ∫ y in Metric.closedBall (0 : Pos d) 1, f s y * φ y := by
    refine continuous_parametric_integral_of_continuous
      (f := fun s y => f s y * φ y) ?_ (isCompact_closedBall 0 1)
    exact hf.mul (h.smooth.continuous.comp continuous_snd)
  convert h1 using 2 with s
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [h.zero y (by simpa using hy), mul_zero]

/-- The integral of a derivative vanishes. -/
theorem integral_pd (h : Ker φ) (i : Fin d) : ∫ y, NextOrder.pd i φ y = 0 := by
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pos d)))
    (f := fun _ => (1 : ℝ)) (g := φ) (v := eb i) (by simp)
    (by simp only [one_mul]; exact (h.pd i).integrable) (by simpa using h.integrable)
    (fun _ _ => differentiableAt_const _) (fun x _ => (h.smooth.differentiable (by simp)) x)
  simpa [NextOrder.pd] using h1

end Ker

/-- **A pair of kernels** `G, H` with `∇H(y) = -y G(y)`, `∫ G = 1`, and compact support. -/
theorem exists_ker (hd : 1 ≤ d) : ∃ G H : Pos d → ℝ, Ker G ∧ Ker H ∧ ∫ y, G y = 1 ∧
    ∀ i y, pd i H y = -(y i * G y) := by
  set e : ℝ → ℝ := expNegInvGlue with he
  have hes : ContDiff ℝ ∞ e := expNegInvGlue.contDiff
  have hd1 : ∀ t, HasDerivAt e (deriv e t) t := fun t =>
    ((hes.differentiable (by simp)) t).hasDerivAt
  have hd0 : ∀ t ≤ 0, deriv e t = 0 := fun t ht => by
    refine IsLocalMin.deriv_eq_zero (.of_forall fun s => ?_)
    rw [he, expNegInvGlue.zero_of_nonpos ht]
    exact expNegInvGlue.nonneg s
  have hdn : ∀ t, 0 ≤ deriv e t := fun t => expNegInvGlue.monotone.deriv_nonneg
  have hds : ContDiff ℝ ∞ (deriv e) := (contDiff_infty_iff_deriv.1 hes).2
  have hq : ContDiff ℝ ∞ fun y : Pos d => 1 - ‖y‖ ^ 2 :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  set H : Pos d → ℝ := fun y => e (1 - ‖y‖ ^ 2) with hH
  set G : Pos d → ℝ := fun y => 2 * deriv e (1 - ‖y‖ ^ 2) with hG
  have hneg : ∀ y : Pos d, 1 < ‖y‖ → 1 - ‖y‖ ^ 2 ≤ 0 := fun y hy => by nlinarith
  have kH : Ker H := ⟨hes.comp hq, fun y hy => expNegInvGlue.zero_of_nonpos (hneg y hy)⟩
  have kG : Ker G := ⟨contDiff_const.mul (hds.comp hq), fun y hy => by
    simp only [hG, hd0 _ (hneg y hy), mul_zero]⟩
  have hGH : ∀ i y, pd i H y = -(y i * G y) := fun i y => by
    have h1 : HasFDerivAt (fun y : Pos d => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
    have h2 := (hd1 (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y h1
    have h3 : fderiv ℝ H y = deriv e (1 - ‖y‖ ^ 2) • -(2 • innerSL ℝ y) := h2.fderiv
    rw [pd, h3]
    simp [hG, EuclideanSpace.inner_single_right]
    ring
  have hG0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg zero_le_two (hdn _)
  have hpos : 0 < ∫ y, G y := by
    refine (integral_nonneg hG0).lt_of_ne fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg hG0 kG.integrable).1 h0.symm
    have h2 : G = fun _ => 0 := (kG.smooth.continuous.ae_eq_iff_eq volume continuous_const).1 h1
    have h3 : ∀ y, fderiv ℝ H y = 0 := fun y => by
      ext w
      rw [apply_eq_sum]
      have h4 : ∀ i, fderiv ℝ H y (eb i) = 0 := fun i => by
        have := hGH i y
        rw [h2, mul_zero, neg_zero] at this
        exact this
      simp [h4]
    have h4 := is_const_of_fderiv_eq_zero (kH.smooth.differentiable (by simp)) h3 0
      (eb ⟨0, by omega⟩)
    simp only [hH] at h4
    rw [he] at h4
    have h5 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
    simp at h4
    linarith
  refine ⟨fun y => (∫ y, G y)⁻¹ * G y, fun y => (∫ y, G y)⁻¹ * H y,
    ⟨contDiff_const.mul kG.smooth, fun y hy => by rw [kG.zero y hy, mul_zero]⟩,
    ⟨contDiff_const.mul kH.smooth, fun y hy => by rw [kH.zero y hy, mul_zero]⟩, ?_, fun i y => ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · rw [pd_mul contDiff_const kH.smooth, hGH]
    simp [pd]
    ring

/-! ## Integration by parts and the representation -/

theorem hasFDerivAt_shift {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Pos d) (s : ℝ) (y : Pos d) :
    HasFDerivAt (fun y => f (x + s • y)) (s • fderiv ℝ f (x + s • y)) y := by
  have h1 : HasFDerivAt (fun y : Pos d => x + s • y) (s • ContinuousLinearMap.id ℝ (Pos d)) y :=
    ((hasFDerivAt_id y).const_smul s).const_add x
  have h2 := ((hf.differentiable (by simp)) (x + s • y)).hasFDerivAt.comp y h1
  have h3 : s • fderiv ℝ f (x + s • y) =
      (fderiv ℝ f (x + s • y)).comp (s • ContinuousLinearMap.id ℝ (Pos d)) := by
    ext w; simp
  rw [h3]
  exact h2

/-- **Integration by parts**: `∫ s ∂_i f(x+sy) φ(y) dy = -∫ f(x+sy) ∂_i φ(y) dy`. -/
theorem ibp {φ f : Pos d → ℝ} (hφ : Ker φ) (hf : ContDiff ℝ ∞ f) (x : Pos d) (s : ℝ) (i : Fin d) :
    ∫ y, s * pd i f (x + s • y) * φ y = -∫ y, f (x + s • y) * pd i φ y := by
  have hs : ContDiff ℝ ∞ fun y : Pos d => x + s • y := by fun_prop
  have e1 : ∀ y, fderiv ℝ (fun y => f (x + s • y)) y (eb i) = s * pd i f (x + s • y) := fun y => by
    rw [(hasFDerivAt_shift hf x s y).fderiv]; simp [pd]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pos d)))
    (f := fun y => f (x + s • y)) (g := φ) (v := eb i)
    (by
      simp only [e1]
      exact hφ.integrable_mul (continuous_const.mul
        ((smooth_pd hf i).continuous.comp hs.continuous)))
    ((hφ.pd i).integrable_mul (hf.continuous.comp hs.continuous))
    (hφ.integrable_mul (hf.continuous.comp hs.continuous))
    (fun y _ => (hasFDerivAt_shift hf x s y).differentiableAt)
    (fun y _ => (hφ.smooth.differentiable (by simp)) y)
  simp only [e1] at h
  simp only [pd] at h ⊢
  linarith

/-- The derivative of the mean `∫ u(x+sy) G(y) dy` in `s`. -/
theorem hasDerivAt_mean {G H : Pos d → ℝ} (hG : Ker G) (hH : Ker H)
    (hGH : ∀ i y, pd i H y = -(y i * G y)) {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (x : Pos d)
    (s : ℝ) : HasDerivAt (fun s => ∫ y, u (x + s • y) * G y)
      (s * ∫ y, lap u (x + s • y) * H y) s := by
  have hs : ∀ s : ℝ, Continuous fun y : Pos d => x + s • y := fun s => by fun_prop
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall x (|s| + 1)).exists_bound_of_continuousOn
    hdu.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Pos d)))
    (F := fun s y => u (x + s • y) * G y) (F' := fun s y => fderiv ℝ u (x + s • y) y * G y)
    (bound := fun y => K * |G y|) (x₀ := s) (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun s => ((hu.continuous.comp (hs s)).mul
      hG.smooth.continuous).aestronglyMeasurable)
    (hG.integrable_mul (hu.continuous.comp (hs s)))
    (((hdu.comp (hs s)).clm_apply continuous_id).mul hG.smooth.continuous).aestronglyMeasurable
    (.of_forall fun y t ht => ?_) (hG.integrable.abs.const_mul K) (.of_forall fun y t _ => ?_)
  · convert key.2 using 1
    have e1 : ∀ y, fderiv ℝ u (x + s • y) y * G y =
        ∑ i, -(pd i u (x + s • y) * pd i H y) := fun y => by
      rw [apply_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hGH, pd]; ring
    have i1 : ∀ i, Integrable fun y => -(pd i u (x + s • y) * pd i H y) := fun i =>
      ((hH.pd i).integrable_mul ((smooth_pd hu i).continuous.comp (hs s))).neg
    have i2 : ∀ i, Integrable fun y => s * pd i (pd i u) (x + s • y) * H y := fun i =>
      hH.integrable_mul (continuous_const.mul
        ((smooth_pd (smooth_pd hu i) i).continuous.comp (hs s)))
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => i1 i, ← integral_const_mul]
    simp only [integral_neg, ← ibp hH (smooth_pd hu _) x s]
    rw [← integral_finsetSum _ fun i _ => i2 i]
    congr 1; funext y
    rw [lap, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [norm_mul, Real.norm_eq_abs (G y)]
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 : |t| ≤ |s| + 1 := by
        have h2 : |t - s| < 1 := by simpa [Real.dist_eq] using ht
        have h3 := abs_add_le (t - s) s
        rw [sub_add_cancel] at h3
        linarith
      have h2 : ‖fderiv ℝ u (x + t • y)‖ ≤ K := by
        refine hK _ ?_
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        nlinarith [abs_nonneg t, norm_nonneg y]
      calc ‖fderiv ℝ u (x + t • y) y‖ ≤ ‖fderiv ℝ u (x + t • y)‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ u (x + t • y)‖ * 1 := by gcongr
        _ ≤ K := by rwa [mul_one]
    · simp [hG.zero y hy]
  · have h1 : HasDerivAt (fun t : ℝ => x + t • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    exact (((hu.differentiable (by simp)) (x + t • y)).hasFDerivAt.comp_hasDerivAt t h1).mul_const _

/-- **The representation** `u(x) = ∫ u(x+Sy) G(y) dy - ∫_0^S s ∫ Δu(x+sy) H(y) dy ds`. -/
theorem rep {G H : Pos d → ℝ} (hG : Ker G) (hH : Ker H) (h1 : ∫ y, G y = 1)
    (hGH : ∀ i y, pd i H y = -(y i * G y)) {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (x : Pos d)
    (S : ℝ) : u x = (∫ y, u (x + S • y) * G y) -
      ∫ s in (0 : ℝ)..S, s * ∫ y, lap u (x + s • y) * H y := by
  have hc : Continuous fun s : ℝ => s * ∫ y, lap u (x + s • y) * H y :=
    continuous_id.mul (hH.continuous_param (f := fun s y => lap u (x + s • y))
      ((smooth_lap hu).continuous.comp (by fun_prop)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := S)
    (fun s _ => hasDerivAt_mean hG hH hGH hu x s) (hc.intervalIntegrable _ _)
  rw [h]
  simp [integral_const_mul, h1]

/-- The representation of `∂_j z`; the derivative of `Δz` is on the kernel. -/
theorem rep_pd {G H : Pos d → ℝ} (hG : Ker G) (hH : Ker H) (h1 : ∫ y, G y = 1)
    (hGH : ∀ i y, pd i H y = -(y i * G y)) {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) (x : Pos d)
    (S : ℝ) (j : Fin d) : pd j z x = (∫ y, pd j z (x + S • y) * G y) +
      ∫ s in (0 : ℝ)..S, ∫ y, lap z (x + s • y) * pd j H y := by
  rw [rep hG hH h1 hGH (smooth_pd hz j) x S, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 2; funext s
  rw [← neg_eq_iff_eq_neg.2 (ibp hH (smooth_lap hz) x s j), ← integral_const_mul]
  congr 2; funext y
  rw [lap_pd hz]; ring

end NextOrder.OneTheorem.Upper.F2

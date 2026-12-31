import Results.Wall.Regularity.Basic
import D69N.Foundations.Mollify

/-! Package A37, helpers: convolution of an `L²` function with a smooth compactly supported
kernel. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal Convolution
open D69N (E3 Pos IsTestFunction partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {m : ℕ}

/-- A smooth compactly supported real kernel. -/
structure Ker (k : Pos m → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  comp : HasCompactSupport k

/-- Convolution with a real kernel. -/
def conv (k : Pos m → ℝ) (f : Pos m → ℂ) (x : Pos m) : ℂ := ∫ t, (k (x - t) : ℂ) * f t

/-- A partial derivative of a kernel is a kernel. -/
theorem Ker.pd {k : Pos m → ℝ} (hk : Ker k) (j : Fin m) (a : Fin 3) : Ker (Results.Wall.pd k j a) :=
  ⟨contDiff_pd hk.smooth j a, hk.comp.fderiv_apply ℝ _⟩

/-- A difference of kernels is a kernel. -/
theorem Ker.sub {k l : Pos m → ℝ} (hk : Ker k) (hl : Ker l) : Ker (k - l) :=
  ⟨hk.smooth.sub hl.smooth, by
    rw [sub_eq_add_neg]
    exact hk.comp.add (hl.comp.comp_left (g := Neg.neg) neg_zero)⟩

/-- The mollifiers of D69N are kernels. -/
theorem ker_mollifier (n : ℕ) : Ker (D69N.mollifier m n) :=
  ⟨D69N.mollifier_contDiff m n, D69N.mollifier_hasCompactSupport m n⟩

/-- `mollify` is a convolution. -/
theorem mollify_eq_conv (n : ℕ) (f : Pos m → ℂ) :
    D69N.mollify n f = conv (D69N.mollifier m n) f := rfl

/-- The integrand of a convolution is integrable. -/
theorem conv_integrable {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) (x : Pos m) :
    Integrable fun t => (k (x - t) : ℂ) * f t := by
  have h := hf.integrable_smul_left_of_hasCompactSupport (g := fun t => k (x - t))
    (hk.smooth.continuous.comp (continuous_const.sub continuous_id))
    (hk.comp.comp_homeomorph (Homeomorph.subLeft x))
  simpa only [Complex.real_smul] using h

/-- `conv` as Mathlib's convolution. -/
theorem conv_eq_convolution (k : Pos m → ℝ) (f : Pos m → ℂ) :
    conv k f = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  simp only [conv, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

/-- The convolution is smooth. -/
theorem conv_contDiff {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (conv k f) := by
  rw [conv_eq_convolution]
  exact hk.comp.contDiff_convolution_left _ hk.smooth hf

/-- Linearity of the convolution in the kernel. -/
theorem conv_sub_ker {k l : Pos m → ℝ} (hk : Ker k) (hl : Ker l) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) : conv (k - l) f = conv k f - conv l f := by
  funext x
  simp only [conv, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  exact integral_sub (conv_integrable hk hf x) (conv_integrable hl hf x)

/-- A finite sum of kernels. -/
theorem conv_sum_ker {ι : Type*} (s : Finset ι) {k : ι → Pos m → ℝ} (hk : ∀ i, Ker (k i))
    {f : Pos m → ℂ} (hf : LocallyIntegrable f volume) (x : Pos m) :
    conv (fun y => ∑ i ∈ s, k i y) f x = ∑ i ∈ s, conv (k i) f x := by
  simp only [conv, Complex.ofReal_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => conv_integrable (hk i) hf x

/-- Cauchy–Schwarz for a nonnegative weight. -/
theorem sq_integral_weight_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w g : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hwi : Integrable w μ) (h1 : Integrable (fun t => w t * g t) μ)
    (h2 : Integrable (fun t => w t * g t ^ 2) μ) :
    (∫ t, w t * g t ∂μ) ^ 2 ≤ (∫ t, w t ∂μ) * ∫ t, w t * g t ^ 2 ∂μ := by
  have h : ∀ s : ℝ, 0 ≤ (∫ t, w t ∂μ) * (s * s) + (-2 * ∫ t, w t * g t ∂μ) * s
      + ∫ t, w t * g t ^ 2 ∂μ := by
    intro s
    have i1 : Integrable (fun t => (s * s) * w t) μ := hwi.const_mul _
    have i2 : Integrable (fun t => (-2 * s) * (w t * g t)) μ := h1.const_mul _
    have i3 : Integrable (fun t => (s * s) * w t + (-2 * s) * (w t * g t)) μ := i1.add i2
    have e : ∫ t, ((s * s) * w t + (-2 * s) * (w t * g t) + w t * g t ^ 2) ∂μ
        = (∫ t, w t ∂μ) * (s * s) + (-2 * ∫ t, w t * g t ∂μ) * s
          + ∫ t, w t * g t ^ 2 ∂μ := by
      rw [integral_add i3 h2, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    refine integral_nonneg fun t => ?_
    have : (s * s) * w t + (-2 * s) * (w t * g t) + w t * g t ^ 2 = w t * (g t - s) ^ 2 := by
      ring
    simpa only [this, Pi.zero_apply] using mul_nonneg (hw t) (sq_nonneg _)
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- Young's inequality: the convolution of an `L²` function is in `L²`. -/
theorem conv_memLp {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ} (hf : MemLp f 2 volume) :
    MemLp (conv k f) 2 volume := by
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hsq : Integrable fun t => ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  set w : Pos m → ℝ := fun t => ‖k t‖ with hwdef
  have hw : Integrable w := (hk.smooth.continuous.integrable_of_hasCompactSupport hk.comp).norm
  have hF : Integrable fun x => ∫ t, w (x - t) * ‖f t‖ ^ 2 := by
    have h := hsq.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [convolution, ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have hc := (conv_contDiff hk hloc).continuous
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (hF.const_mul (∫ t, w t)).mono' (hc.norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : HasCompactSupport fun t => w (x - t) :=
    (hk.comp.norm.comp_homeomorph (Homeomorph.subLeft x))
  have hcn : Continuous fun t => w (x - t) :=
    hk.smooth.continuous.norm.comp (continuous_const.sub continuous_id)
  have i0 : Integrable fun t => w (x - t) := hcn.integrable_of_hasCompactSupport hcs
  have i1 : Integrable fun t => w (x - t) * ‖f t‖ := by
    have := (conv_integrable hk hloc x).norm
    simpa only [norm_mul, Complex.norm_real] using this
  have i2 : Integrable fun t => w (x - t) * ‖f t‖ ^ 2 := by
    simpa only [smul_eq_mul] using
      hsq.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hcn hcs
  have hle : ‖conv k f x‖ ≤ ∫ t, w (x - t) * ‖f t‖ := by
    have := norm_integral_le_integral_norm (μ := volume) (fun t => (k (x - t) : ℂ) * f t)
    simpa only [conv, norm_mul, Complex.norm_real] using this
  have hI : ∫ t, w (x - t) = ∫ t, w t := integral_sub_left_eq_self w volume x
  calc ‖conv k f x‖ ^ 2 ≤ (∫ t, w (x - t) * ‖f t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ (∫ t, w (x - t)) * ∫ t, w (x - t) * ‖f t‖ ^ 2 :=
        sq_integral_weight_le (fun t => norm_nonneg _) i0 i1 i2
    _ = (∫ t, w t) * ∫ t, w (x - t) * ‖f t‖ ^ 2 := by rw [hI]

/-- The derivative of a convolution falls on the kernel. -/
theorem partialDeriv_conv {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) (j : Fin m) (a : Fin 3) :
    partialDeriv (conv k f) j a = conv (pd k j a) f := by
  funext x
  have hd := hk.comp.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) (hk.smooth.of_le (by simp)) hf x
  have hex : ConvolutionExistsAt (fderiv ℝ k) f x
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (Pos m)) volume :=
    (hk.comp.fderiv ℝ).convolutionExists_left _ (hk.smooth.continuous_fderiv (by simp)) hf x
  rw [partialDeriv, conv_eq_convolution, hd.fderiv, convolution_eq_swap,
    ContinuousLinearMap.integral_apply hex.integrable_swap]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul]
  rfl

/-- The derivative of a reflected kernel. -/
theorem partialDeriv_reflect {k : Pos m → ℝ} (hk : ContDiff ℝ ∞ k) (x : Pos m) (j : Fin m)
    (a : Fin 3) : partialDeriv (fun t => (k (x - t) : ℂ)) j a
      = fun t => -((pd k j a (x - t) : ℝ) : ℂ) := by
  funext t
  have hψ : ContDiff ℝ ∞ fun t => k (x - t) := hk.comp (contDiff_const.sub contDiff_id)
  rw [D69N.partialDeriv_ofReal (hψ.differentiable (by simp))]
  have h1 : HasFDerivAt (fun t : Pos m => x - t) (-(ContinuousLinearMap.id ℝ (Pos m))) t :=
    (hasFDerivAt_id t).const_sub x
  have h2 := ((hk.differentiable (by simp)) (x - t)).hasFDerivAt.comp t h1
  have h3 : (k ∘ fun t : Pos m => x - t) = fun t => k (x - t) := rfl
  rw [h3] at h2
  rw [h2.fderiv]
  simp [pd]

/-- The Laplacian of a real function. -/
def lapR (k : Pos m → ℝ) (y : Pos m) : ℝ := ∑ j, ∑ a, pd (pd k j a) j a y

/-- The Laplacian of a complex function. -/
def lapC (φ : Pos m → ℂ) (y : Pos m) : ℂ := ∑ j, ∑ a, partialDeriv (partialDeriv φ j a) j a y

/-- The sum of the second derivatives of a convolution. -/
theorem sum_conv_pd_pd {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) (x : Pos m) :
    ∑ j, ∑ a, conv (pd (pd k j a) j a) f x = conv (lapR k) f x := by
  unfold lapR
  rw [conv_sum_ker Finset.univ (k := fun j y => ∑ a, pd (pd k j a) j a y) (fun j =>
    ⟨ContDiff.sum fun a _ => (((hk.pd j a).pd j a).smooth), by
      simpa [← Finset.sum_fn] using HasCompactSupport.finset_sum (s := Finset.univ)
        (f := fun a => pd (pd k j a) j a) fun a _ => ((hk.pd j a).pd j a).comp⟩) hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (conv_sum_ker Finset.univ (k := fun a => pd (pd k j a) j a)
    (fun a => (hk.pd j a).pd j a) hf x).symm

/-- The equation `Δu = g`, mollified. -/
theorem conv_lap_eq {u g : Pos m → ℂ}
    (h : ∀ φ : Pos m → ℂ, IsTestFunction φ → ∫ x, u x * lapC φ x = ∫ x, g x * φ x)
    {k : Pos m → ℝ} (hk : Ker k) : conv (lapR k) u = conv k g := by
  funext x
  have hφ : IsTestFunction (fun t => (k (x - t) : ℂ)) :=
    D69N.isTestFunction_ofReal (hk.smooth.comp (contDiff_const.sub contDiff_id))
      (hk.comp.comp_homeomorph (Homeomorph.subLeft x))
  have e : ∀ t, lapC (fun t => (k (x - t) : ℂ)) t = (lapR k (x - t) : ℂ) := by
    intro t
    simp only [lapC, lapR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_reflect hk.smooth]
    have hneg : (fun t => -((pd k j a (x - t) : ℝ) : ℂ))
        = fun t => (((-(pd k j a)) (x - t) : ℝ) : ℂ) := by
      funext s
      simp
    rw [hneg, partialDeriv_reflect (k := -(pd k j a)) (contDiff_pd hk.smooth j a).neg]
    have : pd (-(pd k j a)) j a = -(pd (pd k j a) j a) := by
      funext y
      change fderiv ℝ (-(pd k j a)) y _ = -(fderiv ℝ (pd k j a) y _)
      rw [fderiv_neg]
      rfl
    simp [this]
  have hw := h _ hφ
  simp only [e] at hw
  simpa only [conv, mul_comm] using hw

end Results.Wall.Reg

import Results.Exchange.Comparison.Tools
import D69N.Foundations.Mollify
import D69N.Foundations.Cutoff

/-! Package B3: from a pointwise supersolution to the weak inequality. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Cmp

variable {n : ℕ}

/-- The real part of the weak gradient, indexed by the coordinates. -/
def gr (w : H1Fun n) (p : Fin n × Fin 3) (x : Pos n) : ℝ := (w.grad p.1 p.2 x).re

/-- The real gradient is in `L²`. -/
theorem memLp_gr (w : H1Fun n) (p : Fin n × Fin 3) : MemLp (gr w p) 2 volume :=
  (w.grad_memLp p.1 p.2).re

/-- The weak gradient vanishes a.e. outside a closed set that carries the function. -/
theorem grad_zero_outside {K : Set (Pos n)} (hK : IsClosed K) (w : H1Fun n)
    (h0 : ∀ x ∉ K, w.ψ x = 0) (p : Fin n × Fin 3) :
    ∀ᵐ x, x ∉ K → gr w p x = 0 := by
  have h : ∀ᵐ x, x ∈ Kᶜ → w.grad p.1 p.2 x = 0 := by
    refine hK.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((w.grad_memLp p.1 p.2).locallyIntegrable one_le_two).locallyIntegrableOn _)
      fun φ hφ hφc hs => ?_
    have h1 := w.weak p.1 p.2 _ (isTestFunction_ofReal hφ hφc)
    have h2 : ∀ x, w.ψ x * partialDeriv (fun x => (φ x : ℂ)) p.1 p.2 x = 0 := fun x => by
      by_cases hx : x ∈ K
      · have hx' : x ∉ tsupport φ := fun hc => hs hc hx
        rw [partialDeriv_ofReal (hφ.differentiable (by simp)),
          fderiv_of_notMem_tsupport ℝ hx']
        simp
      · rw [h0 x hx, zero_mul]
    simp only [h2, integral_zero] at h1
    rw [zero_eq_neg] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.real_smul, mul_comm]
  filter_upwards [h] with x hx hxK
  rw [gr, hx hxK, Complex.zero_re]

/-- The weight times a product of two `H¹` functions is integrable. -/
theorem integrable_Qw_mul (C : Fin n → E3) (w₁ w₂ : H1Fun n) :
    Integrable fun x => Qw C x * (‖w₁.ψ x‖ * ‖w₂.ψ x‖) := by
  have h1 := (isWeight_Qw C).integrable w₁
  have h2 := (isWeight_Qw C).integrable w₂
  refine (h1.add h2).mono' (((isWeight_Qw C).measurable.aestronglyMeasurable).mul
    (w₁.ψ_memLp.aestronglyMeasurable.norm.mul w₂.ψ_memLp.aestronglyMeasurable.norm))
    (.of_forall fun x => ?_)
  have hQ := Qw_nonneg C x
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  nlinarith [sq_nonneg (‖w₁.ψ x‖ - ‖w₂.ψ x‖), norm_nonneg (w₁.ψ x), norm_nonneg (w₂.ψ x)]

/-- The norms of two `H¹` functions have an integrable product. -/
theorem integrable_norm_mul (w₁ w₂ : H1Fun n) :
    Integrable fun x => ‖w₁.ψ x‖ * ‖w₂.ψ x‖ :=
  w₁.ψ_memLp.norm.integrable_mul w₂.ψ_memLp.norm

/-- A potential bounded by the weight gives a finite potential term. -/
theorem integrable_V_mul (C : Fin n → E3) {V : Pos n → ℝ} (hVm : Measurable V) {c : ℝ}
    (hV : ∀ x, |V x| ≤ Qw C x + c) (w₁ w₂ : H1Fun n) :
    Integrable fun x => V x * ((w₁.ψ x).re * (w₂.ψ x).re) := by
  refine ((integrable_Qw_mul C w₁ w₂).add ((integrable_norm_mul w₁ w₂).const_mul c)).mono'
    (hVm.aestronglyMeasurable.mul
      ((Complex.continuous_re.comp_aestronglyMeasurable w₁.ψ_memLp.aestronglyMeasurable).mul
        (Complex.continuous_re.comp_aestronglyMeasurable w₂.ψ_memLp.aestronglyMeasurable)))
    (.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [← add_mul, norm_mul, norm_mul, Real.norm_eq_abs]
  have h0 : 0 ≤ Qw C x + c := (abs_nonneg _).trans (hV x)
  exact mul_le_mul (hV x)
    (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _)
      (norm_nonneg _)) (by positivity) h0

/-! ## Mollification of a real function -/

/-- The real part of the mollification. -/
def mol (m : ℕ) (w : H1Fun n) (x : Pos n) : ℝ := (mollify m w.ψ x).re

/-- The mollification of a real nonnegative function is nonnegative. -/
theorem mol_nonneg (m : ℕ) (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x)
    (h0 : ∀ x, 0 ≤ f x) (x : Pos n) : 0 ≤ mol m w x := by
  have e : mollify m w.ψ x = ((∫ t, mollifier n m (x - t) * f t : ℝ) : ℂ) := by
    rw [mollify, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hf, Complex.ofReal_mul]
  rw [mol, e, Complex.ofReal_re]
  exact integral_nonneg fun t => mul_nonneg (mollifier_nonneg _ _ _) (h0 t)

/-- The mollification is smooth. -/
theorem contDiff_mol (m : ℕ) (w : H1Fun n) : ContDiff ℝ ∞ (mol m w) :=
  Complex.reCLM.contDiff.comp (mollify_contDiff m (w.ψ_memLp.locallyIntegrable one_le_two))

/-- The derivative of the mollification is the mollification of the weak derivative. -/
theorem fderiv_mol (m : ℕ) (w : H1Fun n) (p : Fin n × Fin 3) (x : Pos n) :
    fderiv ℝ (mol m w) x (bv p) = (mollify m (w.grad p.1 p.2) x).re := by
  have hl := w.ψ_memLp.locallyIntegrable one_le_two
  have hd := ((mollify_contDiff m hl).differentiable (by simp) x).hasFDerivAt
  have h := Complex.reCLM.hasFDerivAt.comp x hd
  have e : (⇑Complex.reCLM ∘ mollify m w.ψ) = mol m w := rfl
  rw [e] at h
  have h2 := congrFun (partialDeriv_mollify_of_hasWeakPartial m hl (w.weak p.1 p.2)) x
  rw [h.fderiv, ← h2]
  rfl

/-- The mollification vanishes away from the support. -/
theorem mol_eq_zero (m : ℕ) (w : H1Fun n) {K : Set (Pos n)} (h0 : ∀ x ∉ K, w.ψ x = 0)
    {x : Pos n} (hx : x ∉ Metric.cthickening (1 / ((m : ℝ) + 1)) K) : mol m w x = 0 := by
  have e : mollify m w.ψ x = 0 := by
    rw [mollify]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ K
    · have h1 : mollifier n m (x - t) = 0 := by
        by_contra hc
        have h2 := support_mollifier_subset n m (Function.mem_support.2 hc)
        rw [mem_closedBall_zero_iff] at h2
        exact hx (Metric.mem_cthickening_of_dist_le x t _ K ht (by rwa [dist_eq_norm]))
      simp [h1]
    · simp [h0 t ht]
  rw [mol, e, Complex.zero_re]

/-- `L²` convergence passes to real parts. -/
theorem tendsto_re {u : ℕ → Pos n → ℂ} {v : Pos n → ℂ} (hu : ∀ m, MemLp (u m) 2 volume)
    (hv : MemLp v 2 volume)
    (h : Tendsto (fun m => eLpNorm (u m - v) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm ((fun x => (u m x).re) - fun x => (v x).re) 2 volume)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => eLpNorm_mono ((hu m).re.sub hv.re).aestronglyMeasurable fun x => ?_
  simp only [Pi.sub_apply, ← Complex.sub_re, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- Pairings with the mollification converge. -/
theorem tendsto_mol (w : H1Fun n) {h : Pos n → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun m => ∫ x, mol m w x * h x) atTop (𝓝 (∫ x, (w.ψ x).re * h x)) :=
  tendsto_integral_mul_L2 (u := fun m => mol m w) (f := fun x => (w.ψ x).re)
    (fun m => (mollify_memLp m w.ψ_memLp).re) w.ψ_memLp.re hh
    (tendsto_re (fun m => mollify_memLp m w.ψ_memLp) w.ψ_memLp
      (tendsto_eLpNorm_mollify_sub w.ψ_memLp))

/-- Pairings with the derivatives of the mollification converge. -/
theorem tendsto_fderiv_mol (w : H1Fun n) (p : Fin n × Fin 3) {h : Pos n → ℝ}
    (hh : MemLp h 2 volume) :
    Tendsto (fun m => ∫ x, fderiv ℝ (mol m w) x (bv p) * h x) atTop
      (𝓝 (∫ x, gr w p x * h x)) := by
  simp only [fderiv_mol]
  exact tendsto_integral_mul_L2 (u := fun m x => (mollify m (w.grad p.1 p.2) x).re)
    (f := gr w p) (fun m => (mollify_memLp m (w.grad_memLp p.1 p.2)).re) (memLp_gr w p) hh
    (tendsto_re (fun m => mollify_memLp m (w.grad_memLp p.1 p.2)) (w.grad_memLp p.1 p.2)
      (tendsto_eLpNorm_mollify_sub (w.grad_memLp p.1 p.2)))

end Cmp
end Results.Exchange

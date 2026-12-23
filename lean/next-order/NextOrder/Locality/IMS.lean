module

public import NextOrder.Locality.Defs

/-!
# The localisation formula for the partition `cos² V + sin² V = 1`
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

theorem pd_ofReal {χ : Pos d → ℝ} (hχ : ContDiff ℝ ∞ χ) (j : Fin d) (x : Pos d) :
    fderiv ℝ (fun y => (χ y : ℂ)) x (EuclideanSpace.single j 1) = (pd χ j x : ℂ) := by
  have h : HasFDerivAt (fun y => (χ y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ χ x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hχ.differentiable (by simp)) x).hasFDerivAt
  rw [h.fderiv]; rfl

theorem isWeakGradient_mulR {χ : Pos d → ℝ} (hχ : ContDiff ℝ ∞ χ) {c c' : ℝ} (hc : ∀ x, |χ x| ≤ c)
    (hc' : ∀ j x, |pd χ j x| ≤ c') {f : Pos d → ℂ} {G : Fin d → Pos d → ℂ}
    (h : IsWeakGradient f G) :
    IsWeakGradient (mulR χ f) fun j x => (χ x : ℂ) * G j x + (pd χ j x : ℂ) * f x := by
  have h1 := h.smooth_smul (w := fun x => (χ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ)
    (c := c) (c' := c') (by simpa using hc) (fun j x => by rw [pd_ofReal hχ]; simpa using hc' j x)
  simp_rw [pd_ofReal hχ] at h1
  exact h1

theorem aemeasurable_gradSq_mul {V : Pos d → ℝ} (hV : ContDiff ℝ ∞ V) (f : L2 d) :
    AEMeasurable (fun x => ENNReal.ofReal (gradSq V x) * ‖f x‖ₑ ^ 2) := by
  have h1 : Continuous (gradSq V) := by
    unfold gradSq pd
    exact continuous_finsetSum _ fun j _ =>
      ((hV.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  exact h1.measurable.ennreal_ofReal.aemeasurable.mul (aemeasurable_enorm_sq f)

/-- The localisation formula: for the partition `cos² V + sin² V = 1` the energies of the two parts
add up to at most the energy of `f` plus `∫ |∇V|² |f|²`. -/
theorem dirichlet_cos_add_sin_le {V : Pos d → ℝ} (hV : ContDiff ℝ ∞ V) {c : ℝ}
    (hc : ∀ j x, |pd V j x| ≤ c) (f : L2 d) :
    dirichlet (mulR (fun x => Real.cos (V x)) f) + dirichlet (mulR (fun x => Real.sin (V x)) f) ≤
      dirichlet (f : Pos d → ℂ) + ∫⁻ x, ENNReal.ofReal (gradSq V x) * ‖f x‖ₑ ^ 2 := by
  by_cases hf : MemH1 (f : Pos d → ℂ)
  swap
  · rw [dirichlet_eq_top hf, top_add]; exact le_top
  obtain ⟨G, hG⟩ := hf
  have hd := fun x => (hV.differentiable (by simp) x).hasFDerivAt
  have p1 : ∀ j x, pd (fun x => Real.cos (V x)) j x = -Real.sin (V x) * pd V j x := fun j x => by
    simp only [pd]; rw [(hd x).cos.fderiv]; simp
  have p2 : ∀ j x, pd (fun x => Real.sin (V x)) j x = Real.cos (V x) * pd V j x := fun j x => by
    simp only [pd]; rw [(hd x).sin.fderiv]; simp
  have b : ∀ {s t : ℝ}, |s| ≤ 1 → |t| ≤ c → |s * t| ≤ c := fun {s t} hs ht => by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg t]
  have e1 := isWeakGradient_mulR (hV.cos) (c := 1) (c' := c) (fun x => Real.abs_cos_le_one _)
    (fun j x => by rw [p1]; exact b (by rw [abs_neg]; exact Real.abs_sin_le_one _) (hc j x)) hG
  have e2 := isWeakGradient_mulR (hV.sin) (c := 1) (c' := c) (fun x => Real.abs_sin_le_one _)
    (fun j x => by rw [p2]; exact b (Real.abs_cos_le_one _) (hc j x)) hG
  have hm1 : ∀ j, AEMeasurable (fun x => ‖G j x‖ₑ ^ 2) := fun j =>
    (hG.memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2
  have hm2 : ∀ j, AEMeasurable (fun x => ENNReal.ofReal (pd V j x ^ 2) * ‖f x‖ₑ ^ 2) := fun j => by
    have h1 : Continuous fun x => pd V j x ^ 2 :=
      ((hV.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    exact h1.measurable.ennreal_ofReal.aemeasurable.mul (aemeasurable_enorm_sq f)
  rw [dirichlet_eq e1, dirichlet_eq e2, dirichlet_eq hG, ← Finset.sum_add_distrib]
  have e3 : ∫⁻ x, ENNReal.ofReal (gradSq V x) * ‖f x‖ₑ ^ 2 =
      ∑ j, ∫⁻ x, ENNReal.ofReal (pd V j x ^ 2) * ‖f x‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ => hm2 j]
    refine lintegral_congr fun x => ?_
    rw [gradSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]
  rw [e3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← lintegral_add_left' ((e1.memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2),
    ← lintegral_add_left' (hm1 j)]
  refine le_of_eq (lintegral_congr fun x => ?_)
  rw [p1, p2]
  simp_rw [← ofReal_norm_sq]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ((G j x).re ^ 2 + (G j x).im ^ 2 +
    pd V j x ^ 2 * ((f x).re ^ 2 + (f x).im ^ 2)) * Real.cos_sq_add_sin_sq (V x)

end NextOrder.Loc

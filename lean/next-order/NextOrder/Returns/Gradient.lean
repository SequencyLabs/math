module

public import NextOrder.Returns.Frame
public import NextOrder.Stub.O3

/-!
# The gradient of the density

Node GRAD of `notes/plan/RETURNS.md`.  `D_h[f,f](x)` is a quadratic form of the vector `f(hD)δ_x`,
and `∂_j f(hD)δ_x = -(i/h) f_j(hD)δ_x`, `f_j(p) = p_j f(p)`.  So `D_h[f,f]` is `C¹` and
`h ∂_j D_h[f,f] = i (D_h[f_j,f] - D_h[f,f_j])`.

* `hasFDerivAt_Dh`, `continuous_Dh`;
* `fderiv_Dh`: the form that `Returns/Output` uses.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-- The derivative of a quadratic form `c ⟨u(x), T u(x)⟩`. -/
theorem hasFDerivAt_quadForm {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] (T : E →L[ℂ] E) (c : ℂ) {u : F → E}
    {p : ι → F →L[ℝ] ℝ} {a : ι → E} {x : F}
    (hu : HasFDerivAt u (∑ j, (p j).smulRight (a j)) x) :
    HasFDerivAt (fun x => c * ⟪u x, T (u x)⟫_ℂ)
      (∑ j, (p j).smulRight (c * (⟪u x, T (a j)⟫_ℂ + ⟪a j, T (u x)⟫_ℂ))) x := by
  have h1 : HasFDerivAt (fun x => T (u x)) _ x := (T.restrictScalars ℝ).hasFDerivAt.comp x hu
  refine ((hu.inner ℂ h1).const_mul c).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  have h2 : (∑ j, (p j).smulRight (a j)) y = ∑ j, ((p j y : ℝ) : ℂ) • a j := by
    simp [sum_apply]
  have h3 : (T.restrictScalars ℝ) (∑ j, ((p j y : ℝ) : ℂ) • a j) =
      ∑ j, ((p j y : ℝ) : ℂ) • T (a j) :=
    (map_sum T _ _).trans (Finset.sum_congr rfl fun j _ => map_smul T _ _)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, sum_apply, ContinuousLinearMap.smulRight_apply] at h2 ⊢
  rw [h2, h3, inner_sum, sum_inner, ← Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.real_smul]
  ring

/-- `D_h` is continuous. -/
theorem continuous_Dh (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (h : ℝ) : Continuous (Dh m W V f₁ f₂ w h) := by
  have e : Dh m W V f₁ f₂ w h = fun x => (h : ℂ) ^ (d - 1) * ((2 * Real.pi : ℂ)⁻¹ *
      ⟪pt h x f₁, avgU m W V w h (pt h x f₂)⟫_ℂ) := funext fun x => Dh_eq m W V f₁ f₂ hw hwc h x
  rw [e]
  exact continuous_const.mul (continuous_const.mul ((Kinetic.continuous_shift _).inner
    ((avgU m W V w h).continuous.comp (Kinetic.continuous_shift _))))

/-- `h ∂_j D_h[f,f] = i (D_h[f_j,f] - D_h[f,f_j])`. -/
theorem hasFDerivAt_Dh (m W V : Pos d → ℝ) (f : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    HasFDerivAt (Dh m W V f f w h) (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).smulRight
      ((I / h) * (Dh m W V (mulp j f) f w h x - Dh m W V f (mulp j f) w h x))) x := by
  have e : Dh m W V f f w h = fun x => ((h : ℂ) ^ (d - 1) * (2 * Real.pi : ℂ)⁻¹) *
      ⟪pt h x f, avgU m W V w h (pt h x f)⟫_ℂ := funext fun x => by
    rw [Dh_eq m W V f f hw hwc, mul_assoc]
  rw [e]
  refine (hasFDerivAt_quadForm (avgU m W V w h) ((h : ℂ) ^ (d - 1) * (2 * Real.pi : ℂ)⁻¹)
    (Op.hasFDerivAt_pt hh x f)).congr_fderiv (Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  rw [Dh_eq m W V _ _ hw hwc, Dh_eq m W V _ _ hw hwc, map_smul, inner_smul_right, inner_smul_left]
  simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

set_option linter.unusedVariables false in
/-- GRAD.  `D_h[f,f]` is `C¹`, and `h ∂_j D_h[f,f] = i (D_h[f_j,f] - D_h[f,f_j])`. -/
theorem fderiv_Dh {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 1 (Dh C.m W V f f w h) ∧ ∀ x j, fderiv ℝ (Dh C.m W V f f w h) x (eb j) =
      (I / h) * (Dh C.m W V (mulp j f) f w h x - Dh C.m W V f (mulp j f) w h x) := by
  have h1 := hasFDerivAt_Dh C.m W V f hw.continuous hwc hh
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (h1 x).differentiableAt, ?_⟩, fun x j => ?_⟩
  · have hc : ∀ j, Continuous fun x => (I / h) * (Dh C.m W V (mulp j f) f w h x -
        Dh C.m W V f (mulp j f) w h x) := fun j => continuous_const.mul
      ((continuous_Dh C.m W V _ _ hw.continuous hwc h).sub
        (continuous_Dh C.m W V _ _ hw.continuous hwc h))
    refine Continuous.congr (continuous_finsetSum _ fun j _ => ?_) fun x => (h1 x).fderiv.symm
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j : Pos d →L[ℝ] ℝ).smulRightL ℝ (Pos d) ℂ
      ).continuous.comp (hc j)
  · rw [(h1 x).fderiv, sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

end Ret

end NextOrder

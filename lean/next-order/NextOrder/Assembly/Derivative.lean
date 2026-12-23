module

public import NextOrder.Stub.A1
public import NextOrder.Stub.O3

/-!
# The densities `⟨e_x, f(H/h) e_x⟩` are `C¹` (node A13 of ASSEMBLY)

`e_x = χ(hD)δ_x` is a `C¹` function of `x` with values in `L²` (`Op.hasFDerivAt_pt`), with the
derivative `v ↦ -(i/h) ((v·p)χ)(hD)δ_x`.  So `x ↦ dens h m U χ f x = ⟨e_x, f(H/h) e_x⟩` is `C¹`.

* `Asm.contDiff_pt`: `x ↦ e_x` is `C¹`;
* `Asm.contDiff_dens`: `dens h m U χ f` is `C¹`, for every function `f`;
* `Asm.fderiv_dens_apply`: the derivative in the direction `v` is `2 Re ⟨∂_v e_x, f(H/h) e_x⟩`;
* `Asm.exists_norm_fderiv_dens_le`: `h^d |∇ dens h m U χ f| ≤ A c h⁻¹`, if `‖f(H/h)‖ ≤ c`.  The
  constant `A` depends on `χ` only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

open Op.Point (ptD)

variable {d : ℕ}

namespace Asm

variable {h : ℝ} {m U : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}

/-- The derivative of `x ↦ χ(hD)δ_x` depends continuously on `x`. -/
theorem continuous_ptD (h : ℝ) (χ : 𝓢(Pos d, ℂ)) : Continuous fun x : Pos d => ptD h x χ := by
  unfold ptD
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun x : Pos d => -(I / h) • pt h x (mulp j χ) :=
    (Op.Point.continuous_pt h (mulp j χ)).const_smul (-(I / h : ℂ))
  exact (StrongDual.smulRightL ℝ (Pos d) (L2 d) (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous.comp h1

/-- `x ↦ χ(hD)δ_x` is a `C¹` function with values in `L²`. -/
theorem contDiff_pt (hh : 0 < h) (χ : 𝓢(Pos d, ℂ)) : ContDiff ℝ 1 fun x : Pos d => pt h x χ :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨fun x => ptD h x χ, continuous_ptD h χ, fun x => Op.hasFDerivAt_pt hh x χ⟩

/-- **A13.**  The density `dens h m U χ f` is `C¹`. -/
theorem contDiff_dens (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ) :
    ContDiff ℝ 1 (dens h m U χ f) := by
  have h1 := contDiff_pt hh χ
  have h2 : ContDiff ℝ 1 fun x : Pos d => fcal f (hamh h m U) (pt h x χ) :=
    ((fcal f (hamh h m U)).restrictScalars ℝ).contDiff.comp h1
  exact reCLM.contDiff.comp (h1.inner ℂ h2)

/-- `∂_v ⟨e_x, f(H/h) e_x⟩ = 2 Re ⟨∂_v e_x, f(H/h) e_x⟩`. -/
theorem fderiv_dens_apply (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (f : ℝ → ℝ)
    (x v : Pos d) : fderiv ℝ (dens h m U χ f) x v =
      2 * (⟪ptD h x χ v, fcal f (hamh h m U) (pt h x χ)⟫_ℂ).re := by
  set F := fcal f (hamh h m U) with hF
  have hFs : ContinuousLinearMap.adjoint F = F := adjoint_fcal f (hamh h m U)
  have h1 : HasFDerivAt (fun x : Pos d => pt h x χ) (ptD h x χ) x := Op.hasFDerivAt_pt hh x χ
  have h2 : HasFDerivAt (fun x : Pos d => F (pt h x χ)) ((F.restrictScalars ℝ).comp (ptD h x χ))
      x := (F.restrictScalars ℝ).hasFDerivAt.comp x h1
  have h3 := reCLM.hasFDerivAt.comp x (h1.inner ℂ h2)
  have h4 : fderiv ℝ (dens h m U χ f) x v =
      (⟪pt h x χ, F (ptD h x χ v)⟫_ℂ + ⟪ptD h x χ v, F (pt h x χ)⟫_ℂ).re := by
    rw [show dens h m U χ f = reCLM ∘ fun x => ⟪pt h x χ, F (pt h x χ)⟫_ℂ from rfl, h3.fderiv]
    rfl
  have h5 : (⟪pt h x χ, F (ptD h x χ v)⟫_ℂ).re = (⟪ptD h x χ v, F (pt h x χ)⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hFs]
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [h4, add_re, h5]
  ring

/-- `‖∂_v e_x‖ ≤ h⁻¹ |v| ∑_j ‖(p_jχ)(hD)δ_x‖`. -/
theorem norm_ptD_le (hh : 0 < h) (x v : Pos d) (χ : 𝓢(Pos d, ℂ)) :
    ‖ptD h x χ v‖ ≤ h⁻¹ * (∑ j, ‖pt h x (mulp j χ)‖) * ‖v‖ := by
  rw [ptD, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, norm_neg, norm_div, norm_I,
    norm_real, Real.norm_of_nonneg hh.le, one_div, mul_comm]
  gcongr
  exact PiLp.norm_apply_le v j

/-- `(2πh)^d ‖f(hD)δ_x‖ ‖g(hD)δ_x‖ = ‖f‖₂ ‖g‖₂`. -/
theorem norm_pt_mul_norm_pt (hh : 0 < h) (x : Pos d) (f g : 𝓢(Pos d, ℂ)) :
    (2 * Real.pi * h) ^ d * (‖pt h x f‖ * ‖pt h x g‖) =
      ‖f.toLp 2 (volume : Measure (Pos d))‖ * ‖g.toLp 2 (volume : Measure (Pos d))‖ := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow _ _ 2, mul_pow ‖f.toLp 2 (volume : Measure (Pos d))‖, ← Op.Point.norm_pt_sq hh x f,
    ← Op.Point.norm_pt_sq hh x g]
  ring

/-- **A13, the bound.**  `h^d |∇ dens h m U χ f| ≤ A c h⁻¹`, if `‖f(H/h)‖ ≤ c`.  The constant `A`
depends on `χ` only. -/
theorem exists_norm_fderiv_dens_le (χ : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ) (_ : 0 < h)
    (m U : Pos d → ℝ) (f : ℝ → ℝ) (c : ℝ), ‖fcal f (hamh h m U)‖ ≤ c → ∀ x,
      h ^ d * ‖fderiv ℝ (dens h m U χ f) x‖ ≤ A * c * h⁻¹ := by
  set S : ℝ := ∑ j, ‖(mulp j χ).toLp 2 (volume : Measure (Pos d))‖ *
    ‖χ.toLp 2 (volume : Measure (Pos d))‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hpi := Real.pi_pos
  refine ⟨2 * ((2 * Real.pi) ^ d)⁻¹ * S, by positivity, fun h hh m U f c hc x => ?_⟩
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have h1 : ‖fderiv ℝ (dens h m U χ f) x‖ ≤
      2 * (h⁻¹ * (∑ j, ‖pt h x (mulp j χ)‖) * (c * ‖pt h x χ‖)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_dens_apply hh, Real.norm_eq_abs, abs_mul, abs_two]
    have h2 := (abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (ptD h x χ v) (fcal f (hamh h m U) (pt h x χ)))
    have h3 := norm_ptD_le hh x v χ
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ hc (pt h x χ)
    calc _ ≤ 2 * (h⁻¹ * (∑ j, ‖pt h x (mulp j χ)‖) * ‖v‖ * (c * ‖pt h x χ‖)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le_two
          exact mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : (2 * Real.pi * h) ^ d * ((∑ j, ‖pt h x (mulp j χ)‖) * ‖pt h x χ‖) = S := by
    rw [Finset.sum_mul, Finset.mul_sum, hS]
    exact Finset.sum_congr rfl fun j _ => norm_pt_mul_norm_pt hh x _ _
  have h3 : h ^ d = ((2 * Real.pi) ^ d)⁻¹ * (2 * Real.pi * h) ^ d := by
    rw [mul_pow (2 * Real.pi) h d, inv_mul_cancel_left₀ (by positivity)]
  calc h ^ d * ‖fderiv ℝ (dens h m U χ f) x‖
      ≤ h ^ d * (2 * (h⁻¹ * (∑ j, ‖pt h x (mulp j χ)‖) * (c * ‖pt h x χ‖))) := by gcongr
    _ = 2 * ((2 * Real.pi) ^ d)⁻¹ *
        ((2 * Real.pi * h) ^ d * ((∑ j, ‖pt h x (mulp j χ)‖) * ‖pt h x χ‖)) * c * h⁻¹ := by
      rw [h3]; ring
    _ = _ := by rw [h2]

end Asm

end NextOrder

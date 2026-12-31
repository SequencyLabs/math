/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for node H3
(`D69N/Route/OperatorCore.lean`).  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Dilation
public import D69N.Route.OddCoulomb
public import D69N.Spectrum.HamiltonianAux

/-!
# Mollification and cutoff for the Laplacian

* `OperatorCore.sum_partialDeriv_mollify`: if `Σ_{j,a} ∂_{j,a} g_{j,a} = L` weakly, then
  `Σ_{j,a} ∂_{j,a}(ρ_n ⋆ g_{j,a}) = ρ_n ⋆ L` at every point.  With `g = ∇f` this says that the
  Laplacian of `ρ_n ⋆ f` is the mollification of the weak Laplacian of `f`.
* `OperatorCore.exists_cutoff_deriv2_bound`: the second derivatives of the cutoff are `O(R⁻²)`.
* `OperatorCore.partialDeriv_partialDeriv_mul`: the second derivatives of a product.
* Limits in `L²` of products with the cutoff and with its derivatives, for sequences of functions
  (`OperatorCore.tendsto_cutoff_mul_sub`, `OperatorCore.tendsto_small_mul`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

namespace OperatorCore

variable {N : ℕ}

/-! ## The Laplacian of a mollification -/

/-- The derivative of the recentred kernel: `∂_{t_{j,a}} ρ_n(x − t) = −(∂_{j,a}ρ_n)(x − t)`. -/
theorem partialDeriv_mollifier_sub (n : ℕ) (x : Pos N) (j : Fin N) (a : Fin 3) (t : Pos N) :
    partialDeriv (fun t => ((mollifier N n (x - t) : ℝ) : ℂ)) j a t
      = -(fderiv ℝ (mollifier N n) (x - t)
          (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℂ) := by
  have hρs : ContDiff ℝ ∞ (mollifier N n) := mollifier_contDiff N n
  have hψs : ContDiff ℝ ∞ fun t => mollifier N n (x - t) :=
    hρs.comp (contDiff_const.sub contDiff_id)
  rw [partialDeriv_ofReal (hψs.differentiable (by simp))]
  have h1 : HasFDerivAt (fun t : Pos N => x - t) (-(ContinuousLinearMap.id ℝ (Pos N))) t :=
    (hasFDerivAt_id t).const_sub x
  have h2 := ((hρs.differentiable (by simp)) (x - t)).hasFDerivAt.comp t h1
  have h3 : (mollifier N n ∘ fun t : Pos N => x - t) = fun t => mollifier N n (x - t) := rfl
  rw [h3] at h2
  rw [h2.fderiv]
  simp

/-- **Mollification commutes with the weak divergence.**  If `Σ_{j,a} ∂_{j,a} g_{j,a} = L` weakly,
that is `Σ_{j,a} ∫ g_{j,a} ∂_{j,a}φ = -∫ L φ` for all test functions `φ`, then
`Σ_{j,a} ∂_{j,a}(ρ_n ⋆ g_{j,a}) = ρ_n ⋆ L` at every point.  For `g = ∇f` the left side is the
Laplacian of `ρ_n ⋆ f`; the single second derivatives of `f` need not be functions. -/
theorem sum_partialDeriv_mollify (n : ℕ) {g : Fin N → Fin 3 → Pos N → ℂ} {L : Pos N → ℂ}
    (hg : ∀ j a, LocallyIntegrable (g j a) volume)
    (h : ∀ φ, IsTestFunction φ →
      ∑ j, ∑ a, ∫ x, g j a x * partialDeriv φ j a x = -∫ x, L x * φ x) (x : Pos N) :
    ∑ j, ∑ a, partialDeriv (mollify n (g j a)) j a x = mollify n L x := by
  have hψs : ContDiff ℝ ∞ fun t => mollifier N n (x - t) :=
    (mollifier_contDiff N n).comp (contDiff_const.sub contDiff_id)
  -- test the equation against `t ↦ ρ_n(x − t)`
  have hw := h _ (isTestFunction_ofReal hψs (mollifier_sub_hasCompactSupport N n x))
  simp only [partialDeriv_mollifier_sub, mul_neg, integral_neg, Finset.sum_neg_distrib,
    neg_inj] at hw
  simp only [partialDeriv_mollify_eq_integral n (hg _ _), mollify]
  simpa only [mul_comm] using hw

/-! ## The second derivatives of the cutoff -/

/-- The cutoff at radius `R` is the dilation of the cutoff at radius `1`. -/
theorem cutoff_eq_dilate (R : ℝ) (x : Pos N) : cutoff N R x = cutoff N 1 (R⁻¹ • x) := by
  simp [cutoff]

/-- `|∂²(cutoff N R)/∂x_{j,a}² (x)| ≤ C / R²` with `C` independent of `R > 0`, `x`, `j`, `a`. -/
theorem exists_cutoff_deriv2_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R →
    ∀ (x : Pos N) (j : Fin N) (a : Fin 3),
      ‖partialDeriv (partialDeriv (fun x => (cutoff N R x : ℂ)) j a) j a x‖ ≤ C / R ^ 2 := by
  have h1 : ∀ p : Fin N × Fin 3, ∃ C : ℝ, ∀ x : Pos N,
      ‖partialDeriv (partialDeriv (fun x => (cutoff N 1 x : ℂ)) p.1 p.2) p.1 p.2 x‖ ≤ C :=
    fun p => by
      have ht := ((isTestFunction_cutoff N one_pos).partialDeriv p.1 p.2).partialDeriv p.1 p.2
      exact ht.2.exists_bound_of_continuous ht.1.continuous
  choose C hC using h1
  refine ⟨∑ p, |C p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun R hR x j a => ?_⟩
  have e : partialDeriv (fun x : Pos N => (cutoff N R x : ℂ)) j a
      = fun x => ((R⁻¹ : ℝ) : ℂ)
        * partialDeriv (fun x : Pos N => (cutoff N 1 x : ℂ)) j a (R⁻¹ • x) := by
    funext x
    rw [← partialDeriv_dilate]
    simp only [← cutoff_eq_dilate]
  have hd : DifferentiableAt ℝ
      (fun x => partialDeriv (fun x : Pos N => (cutoff N 1 x : ℂ)) j a (R⁻¹ • x)) x :=
    ((((isTestFunction_cutoff N one_pos).partialDeriv j a).1.comp
      (contDiff_const_smul R⁻¹)).differentiable (by simp)) x
  have e2 : partialDeriv (partialDeriv (fun x : Pos N => (cutoff N R x : ℂ)) j a) j a x
      = ((R⁻¹ : ℝ) : ℂ) * (((R⁻¹ : ℝ) : ℂ)
        * partialDeriv (partialDeriv (fun x : Pos N => (cutoff N 1 x : ℂ)) j a) j a (R⁻¹ • x)) := by
    rw [← partialDeriv_dilate, e, partialDeriv, partialDeriv, fderiv_const_mul hd]
    simp
  have hb : ‖partialDeriv (partialDeriv (fun x : Pos N => (cutoff N 1 x : ℂ)) j a) j a (R⁻¹ • x)‖
      ≤ ∑ p, |C p| :=
    (hC (j, a) _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun p => |C p|) (fun p _ => abs_nonneg _)
        (Finset.mem_univ (j, a))))
  rw [e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hR).le]
  calc R⁻¹ * (R⁻¹ * ‖partialDeriv (partialDeriv (fun x : Pos N => (cutoff N 1 x : ℂ)) j a) j a
          (R⁻¹ • x)‖) ≤ R⁻¹ * (R⁻¹ * ∑ p, |C p|) := by gcongr
    _ = (∑ p, |C p|) / R ^ 2 := by field_simp

/-! ## Second derivatives of a product -/

/-- `∂²(χ v) = χ ∂²v + 2 ∂χ ∂v + ∂²χ v` for smooth `χ`, `v`. -/
theorem partialDeriv_partialDeriv_mul {χ v : Pos N → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hv : ContDiff ℝ ∞ v) (j : Fin N) (a : Fin 3) (x : Pos N) :
    partialDeriv (partialDeriv (fun x => χ x * v x) j a) j a x
      = χ x * partialDeriv (partialDeriv v j a) j a x
        + 2 * (partialDeriv χ j a x * partialDeriv v j a x)
        + partialDeriv (partialDeriv χ j a) j a x * v x := by
  have hsm : ∀ {w : Pos N → ℂ}, ContDiff ℝ ∞ w → ContDiff ℝ ∞ (partialDeriv w j a) := fun hw =>
    (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd : ∀ {w : Pos N → ℂ}, ContDiff ℝ ∞ w → Differentiable ℝ w := fun hw =>
    hw.differentiable (by simp)
  have e : partialDeriv (fun x => χ x * v x) j a
      = fun x => χ x * partialDeriv v j a x + partialDeriv χ j a x * v x :=
    funext fun x => partialDeriv_mul (hd hχ x) (hd hv x) j a
  have e2 : partialDeriv (fun x => χ x * partialDeriv v j a x + partialDeriv χ j a x * v x) j a x
      = partialDeriv (fun x => χ x * partialDeriv v j a x) j a x
        + partialDeriv (fun x => partialDeriv χ j a x * v x) j a x := by
    have h1 : DifferentiableAt ℝ (fun x => χ x * partialDeriv v j a x) x :=
      (hd hχ x).mul (hd (hsm hv) x)
    have h2 : DifferentiableAt ℝ (fun x => partialDeriv χ j a x * v x) x :=
      (hd (hsm hχ) x).mul (hd hv x)
    rw [partialDeriv, partialDeriv, partialDeriv, fderiv_fun_add h1 h2, add_apply]
  rw [e, e2, partialDeriv_mul (hd hχ x) (hd (hsm hv) x),
    partialDeriv_mul (hd (hsm hχ) x) (hd hv x)]
  ring

/-! ## Limits in `L²` -/

/-- If `a_m → 0` and `b_m → 0` in `L²` then `a_m + b_m → 0` in `L²`. -/
theorem tendsto_add {a b : ℕ → Pos N → ℂ}
    (ha : Filter.Tendsto (fun m => eLpNorm (a m) 2 volume) Filter.atTop (nhds 0))
    (hb : Filter.Tendsto (fun m => eLpNorm (b m) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => eLpNorm (a m + b m) 2 volume) Filter.atTop (nhds 0) := by
  have h := ha.add hb
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_add_le one_le_two

/-- If `a_m → 0` in `L²` and `|b_m| ≤ C |a_m|` pointwise then `b_m → 0` in `L²`. -/
theorem tendsto_of_le_mul {a b : ℕ → Pos N → ℂ} (C : ℝ)
    (hbm : ∀ m, AEStronglyMeasurable (b m) volume) (hab : ∀ m x, ‖b m x‖ ≤ C * ‖a m x‖)
    (ha : Filter.Tendsto (fun m => eLpNorm (a m) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => eLpNorm (b m) 2 volume) Filter.atTop (nhds 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ha (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hbm m) (Filter.Eventually.of_forall (hab m)) 2

/-- If `v_m` is bounded in `L²` and `|c_m| ≤ C/(m+1)` pointwise then `c_m v_m → 0` in `L²`. -/
theorem tendsto_small_mul {c v : ℕ → Pos N → ℂ} {f : Pos N → ℂ} (C : ℝ)
    (hc : ∀ m, AEStronglyMeasurable (c m) volume) (hv : ∀ m, AEStronglyMeasurable (v m) volume)
    (hcb : ∀ m x, ‖c m x‖ ≤ C / ((m : ℝ) + 1))
    (hvb : ∀ m, eLpNorm (v m) 2 volume ≤ eLpNorm f 2 volume) (hf : MemLp f 2 volume) :
    Filter.Tendsto (fun m => eLpNorm (fun x => c m x * v m x) 2 volume) Filter.atTop (nhds 0) := by
  have hle : ∀ m : ℕ, eLpNorm (fun x => c m x * v m x) 2 volume
      ≤ ENNReal.ofReal (C / ((m : ℝ) + 1)) * eLpNorm f 2 volume := fun m => by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hc m).mul (hv m))
      (Filter.Eventually.of_forall fun x => ?_) 2).trans (mul_le_mul_right (hvb m) _)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcb m x) (norm_nonneg _)
  have hlim : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm f 2 volume)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hf.eLpNorm_ne_top)
    rwa [zero_mul] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

/-- If `v_m → f` in `L²` then `χ_m v_m → f` in `L²`, `χ_m` the cutoff at radius `m + 1`. -/
theorem tendsto_cutoff_mul_sub {v : ℕ → Pos N → ℂ} {f : Pos N → ℂ}
    (hv : ∀ m, AEStronglyMeasurable (v m) volume) (hf : MemLp f 2 volume)
    (h : Filter.Tendsto (fun m => eLpNorm (v m - f) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m : ℕ => eLpNorm (fun x => (cutoff N ((m : ℝ) + 1) x : ℂ) * v m x - f x) 2 volume)
      Filter.atTop (nhds 0) := by
  have hc : ∀ m : ℕ, AEStronglyMeasurable
      (fun x : Pos N => (cutoff N ((m : ℝ) + 1) x : ℂ)) volume := fun m =>
    (Complex.continuous_ofReal.comp (cutoff_contDiff' N _).continuous).aestronglyMeasurable
  have h1 : Filter.Tendsto (fun m : ℕ => eLpNorm
      (fun x => (cutoff N ((m : ℝ) + 1) x : ℂ) * (v m - f) x) 2 volume) Filter.atTop (nhds 0) := by
    refine tendsto_of_le_mul 1 (fun m => (hc m).mul ((hv m).sub hf.aestronglyMeasurable))
      (fun m x => ?_) h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cutoff_le_one N _ x) (norm_nonneg _)
  refine (tendsto_add h1 (tendsto_eLpNorm_cutoff_mul_sub hf)).congr fun m => ?_
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- If `∫ |u_m|² → 0` then `‖u_m‖₂ → 0`. -/
theorem tendsto_eLpNorm_of_integral_sq {u : ℕ → Pos N → ℂ} (hu : ∀ m, MemLp (u m) 2 volume)
    (h : Filter.Tendsto (fun m => ∫ x, ‖u m x‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => eLpNorm (u m) 2 volume) Filter.atTop (nhds 0) := by
  have e : ∀ m, eLpNorm (u m) 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, ‖u m x‖ ^ 2)) :=
    fun m => by
      rw [← toReal_eLpNorm_two_sq (hu m), Real.sqrt_sq ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hu m).eLpNorm_ne_top]
  have h1 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h1
  simpa only [e, Function.comp_def] using h1

/-! ## Parity -/

/-- Mollification keeps functions that are even in the coordinate `a`: if `f(refl_a x) = f(x)` for
almost every `x`, then `(ρ_n ⋆ f)(refl_a x) = (ρ_n ⋆ f)(x)` for every `x`. -/
theorem mollify_refl_of_even (n : ℕ) {f : Pos N → ℂ} {a : Fin 3}
    (hf : ∀ᵐ x, f (refl a x) = f x) (x : Pos N) :
    mollify n f (refl a x) = mollify n f x := by
  have h1 := congrFun (OddCoulomb.mollify_comp_refl n a f) x
  rw [mollify_congr_ae n hf] at h1
  exact h1.symm

end OperatorCore

end D69N

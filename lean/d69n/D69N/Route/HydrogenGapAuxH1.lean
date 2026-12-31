/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for node H4
(`D69N/Route/HydrogenGap.lean`) about functions in `H¹`: reflections, functions without a gradient,
and the solutions of `∇f = -x̂ f`.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Bochner
public import D69N.Route.OddCoulomb
public import D69N.Route.ScalarSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Reflections on `H¹` and the equation `∇f = -x̂ f`

* `HydrogenGap.reflH a f`: the function `f ∘ refl_a` in `H¹((ℝ³)^N)`; `HydrogenGap.reflS a`: the
  same as a linear map on the Hilbert space `ScalarSpace N`.  The maps `reflS a` are commuting
  involutions; they preserve the inner product of `L²` (`inner_reflS`) and every labelled Coulomb
  form whose potential is invariant (`labForm_reflS`).
* `HydrogenGap.ae_const_of_hasWeakPartial_zero`: a locally integrable function on `(ℝ³)^N` whose
  weak partial derivatives all vanish is constant almost everywhere.  Proof: its convolutions with
  smooth bump functions have derivative zero and converge almost everywhere.
* `HydrogenGap.ae_eq_exp_of_grad`: if `f ∈ H¹(ℝ³)` and `∇f = -x̂ f`, `x̂ = x/|x|`, then
  `f = c e^{-|x|}`.  Proof: `e^{√(|x|²+ε²)} f` has the weak gradient
  `(x/√(|x|²+ε²) - x̂) e^{√(|x|²+ε²)} f`, which tends to `0` as `ε → 0`; so `e^{|x|} f` is constant.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate Convolution

namespace D69N


namespace HydrogenGap

open OddCoulomb

variable {N : ℕ}

/-! ## Reflections on `H¹` -/

theorem refl_refl (a : Fin 3) (x : Pos N) : refl a (refl a x) = x := by
  funext j
  rw [refl_apply, refl_apply, reflIsom, Submodule.reflection_reflection]

/-- The reflections in the three coordinates commute. -/
theorem refl_comm (a b : Fin 3) (x : Pos N) : refl a (refl b x) = refl b (refl a x) := by
  funext j
  ext i
  by_cases h : b = a
  · rw [h]
  · simp [refl, h, Ne.symm h]
    ring

/-- `refl a` as a continuous linear map. -/
noncomputable def reflL (a : Fin 3) : Pos N →L[ℝ] Pos N :=
  ContinuousLinearMap.pi fun j =>
    ((reflIsom a).toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (ContinuousLinearMap.proj j)

theorem reflL_apply (a : Fin 3) (x : Pos N) : reflL a x = refl a x :=
  funext fun j => (refl_apply a x j).symm

theorem coe_reflL (a : Fin 3) : (reflL a : Pos N → Pos N) = refl a := funext (reflL_apply a)

/-- The sign of the derivative `∂_b` under the reflection of the coordinate `a`. -/
noncomputable def sgn (a b : Fin 3) : ℂ := if b = a then -1 else 1

theorem sgn_mul_self (a b : Fin 3) : sgn a b * sgn a b = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem conj_sgn (a b : Fin 3) : conj (sgn a b) = sgn a b := by
  unfold sgn; split_ifs <;> simp

theorem norm_sgn (a b : Fin 3) : ‖sgn a b‖ = 1 := by
  unfold sgn; split_ifs <;> simp

theorem reflL_single (a b : Fin 3) (j : Fin N) :
    reflL a (Pi.single j (EuclideanSpace.single b (1 : ℝ)))
      = (if b = a then (-1 : ℝ) else 1) • Pi.single j (EuclideanSpace.single b (1 : ℝ)) := by
  rw [reflL_apply]
  funext i
  ext c
  by_cases hi : i = j
  · subst hi
    by_cases hb : b = a
    · subst hb
      by_cases hc : c = b <;> simp [refl, hc]
      norm_num
    · simp [refl, hb, Ne.symm hb]
  · simp [refl, hi]

/-- Reflections preserve test functions. -/
theorem isTestFunction_comp_refl {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (a : Fin 3) :
    IsTestFunction fun x => φ (refl a x) := by
  constructor
  · have h := hφ.1.comp (reflL a).contDiff
    rwa [coe_reflL] at h
  · have hc : Continuous (refl a : Pos N → Pos N) := by
      rw [← coe_reflL]; exact (reflL a).continuous
    let e : Pos N ≃ₜ Pos N :=
      { toFun := refl a, invFun := refl a, left_inv := refl_refl a, right_inv := refl_refl a,
        continuous_toFun := hc, continuous_invFun := hc }
    exact hφ.2.comp_homeomorph e

/-- `∂_b (φ ∘ refl_a) = ± (∂_b φ) ∘ refl_a`. -/
theorem partialDeriv_comp_refl {φ : Pos N → ℂ} (hφ : Differentiable ℝ φ) (a : Fin 3) (j : Fin N)
    (b : Fin 3) (x : Pos N) :
    partialDeriv (fun x => φ (refl a x)) j b x = sgn a b * partialDeriv φ j b (refl a x) := by
  have h := (hφ (reflL a x)).hasFDerivAt.comp x (reflL a).hasFDerivAt
  have e : φ ∘ (reflL a) = fun x => φ (refl a x) := by rw [coe_reflL]; rfl
  rw [e] at h
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, reflL_single, map_smul, reflL_apply,
    partialDeriv, sgn]
  split_ifs <;> simp

/-- The function `f ∘ refl_a` of `H¹`. -/
noncomputable def reflH (a : Fin 3) (f : H1Fun N) : H1Fun N where
  ψ := fun x => f.ψ (refl a x)
  grad := fun j b x => sgn a b * f.grad j b (refl a x)
  ψ_memLp := f.ψ_memLp.comp_measurePreserving (measurePreserving_refl a)
  grad_memLp := fun j b =>
    ((f.grad_memLp j b).comp_measurePreserving (measurePreserving_refl a)).const_mul _
  weak := fun j b φ hφ => by
    have h := f.weak j b _ (isTestFunction_comp_refl hφ a)
    simp only [partialDeriv_comp_refl (hφ.1.differentiable (by simp))] at h
    rw [← integral_comp_refl a, ← integral_comp_refl a fun x => f.grad j b x * φ (refl a x)] at h
    simp only [refl_refl] at h
    have h1 := congrArg (fun z => sgn a b * z) h
    simp only [mul_neg, ← integral_const_mul] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · refine integral_congr_ae (.of_forall fun x => ?_)
      linear_combination (-(f.ψ (refl a x) * partialDeriv φ j b x)) * sgn_mul_self a b
    · simp only [mul_assoc]

/-- On classes in `L²` the map `f ↦ f ∘ refl_a` is a linear isometry. -/
theorem incl_reflH_choose (a : Fin 3) (u : ScalarSpace N) :
    scalarIncl N (reflH a (ScalarSpace.exists_h1Fun u).choose).toS
      = Lp.compMeasurePreservingₗ ℂ (refl a) (measurePreserving_refl a) (scalarIncl N u) := by
  conv_rhs => rw [← (ScalarSpace.exists_h1Fun u).choose_spec]
  rfl

/-- The reflection `f ↦ f ∘ refl_a` on the Hilbert space `H¹`. -/
noncomputable def reflS (a : Fin 3) : ScalarSpace N →ₗ[ℂ] ScalarSpace N where
  toFun := fun u => (reflH a (ScalarSpace.exists_h1Fun u).choose).toS
  map_add' := fun u v => scalarIncl_injective N <| by
    rw [map_add, incl_reflH_choose, incl_reflH_choose, incl_reflH_choose, map_add, map_add]
  map_smul' := fun c u => scalarIncl_injective N <| by
    rw [RingHom.id_apply, map_smul, incl_reflH_choose, incl_reflH_choose, map_smul, map_smul]

theorem reflS_toS (a : Fin 3) (f : H1Fun N) : reflS a f.toS = (reflH a f).toS := by
  refine (ScalarSpace.toS_eq_iff _ _).2 ?_
  exact (measurePreserving_refl a).quasiMeasurePreserving.ae_eq_comp
    ((ScalarSpace.toS_eq_iff _ _).1 (ScalarSpace.exists_h1Fun f.toS).choose_spec)

theorem reflS_reflS (a : Fin 3) (u : ScalarSpace N) : reflS a (reflS a u) = u := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  rw [reflS_toS, reflS_toS, ScalarSpace.toS_eq_iff]
  exact .of_forall fun x => congrArg f.ψ (refl_refl a x)

theorem reflS_comm (a b : Fin 3) (u : ScalarSpace N) :
    reflS a (reflS b u) = reflS b (reflS a u) := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  rw [reflS_toS, reflS_toS, reflS_toS, reflS_toS, ScalarSpace.toS_eq_iff]
  exact .of_forall fun x => congrArg f.ψ (refl_comm b a x)

theorem inner_reflS (a : Fin 3) (u v : ScalarSpace N) :
    (inner ℂ (scalarIncl N (reflS a u)) (scalarIncl N (reflS a v)) : ℂ)
      = inner ℂ (scalarIncl N u) (scalarIncl N v) := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  obtain ⟨g, rfl⟩ := ScalarSpace.exists_h1Fun v
  rw [reflS_toS, reflS_toS, ScalarSpace.inner_incl_toS, ScalarSpace.inner_incl_toS]
  exact integral_comp_refl a fun x => conj (f.ψ x) * g.ψ x

/-- A labelled Coulomb form is invariant under a reflection that preserves its potential. -/
theorem labForm_reflS (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ) (a : Fin 3)
    (hV : ∀ x, labPot C R c (refl a x) = labPot C R c x) (u v : ScalarSpace N) :
    ScalarSpace.labForm C R c (reflS a u) (reflS a v) = ScalarSpace.labForm C R c u v := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  obtain ⟨g, rfl⟩ := ScalarSpace.exists_h1Fun v
  rw [reflS_toS, reflS_toS, ScalarSpace.labForm_toS, ScalarSpace.labForm_toS]
  congr 1
  · refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [← integral_comp_refl a fun x => conj (f.grad j b x) * g.grad j b x]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [reflH, map_mul, conj_sgn]
    linear_combination (conj (f.grad j b (refl a x)) * g.grad j b (refl a x)) * sgn_mul_self a b
  · rw [← integral_comp_refl a fun x => (labPot C R c x : ℂ) * (conj (f.ψ x) * g.ψ x)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [reflH, hV]

/-- `R u = u` means that the function is even almost everywhere. -/
theorem reflS_eq_self_iff (a : Fin 3) (f : H1Fun N) :
    reflS a f.toS = f.toS ↔ ∀ᵐ x, f.ψ (refl a x) = f.ψ x := by
  rw [reflS_toS, ScalarSpace.toS_eq_iff]
  exact Iff.rfl

/-- `R u = -u` means that the function is odd almost everywhere. -/
theorem ae_odd_of_reflS_eq_neg {a : Fin 3} {f : H1Fun N} (h : reflS a f.toS = -f.toS) :
    ∀ᵐ x, f.ψ (refl a x) = -f.ψ x := by
  have h1 := congrArg (scalarIncl N) h
  rw [reflS_toS, map_neg, ScalarSpace.incl_toS, ScalarSpace.incl_toS, ← MemLp.toLp_neg] at h1
  exact (MemLp.toLp_eq_toLp_iff _ _).1 h1

/-! ## Functions without a gradient are constant -/

/-- A linear map on `(ℝ³)^N` that vanishes on the coordinate vectors is `0`. -/
theorem clm_eq_zero {L : Pos N →L[ℝ] ℂ}
    (h : ∀ j a, L (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = 0) : L = 0 := by
  ext v
  have e : v = ∑ j, ∑ a, v j a • Pi.single j (EuclideanSpace.single a (1 : ℝ)) := by
    funext i
    ext b
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  rw [e]
  simp [h]

/-- If all weak partial derivatives of a locally integrable function vanish, the function is almost
everywhere constant. -/
theorem ae_const_of_hasWeakPartial_zero {w : Pos N → ℂ} (hw : LocallyIntegrable w volume)
    (h : ∀ j a, HasWeakPartial w (fun _ => 0) j a) : ∃ c : ℂ, ∀ᵐ x, w x = c := by
  let φ : ℕ → ContDiffBump (0 : Pos N) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 * (1 / ((n : ℝ) + 1)), by positivity,
      by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  have hφ : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rwa [mul_zero] at h1
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (g := w) hφ (K := 2) (.of_forall fun n => le_rfl) hw
  -- the convolutions are constant
  have hconst : ∀ n x y, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x
      = ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) y := fun n => by
    have hc := (φ n).hasCompactSupport_normed (μ := volume)
    have hs : ContDiff ℝ ∞ ((φ n).normed volume) := (φ n).contDiff_normed
    have h1 := fun x => hc.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip hw (hs.of_le (by simp)) x
    rw [convolution_flip] at h1
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (h1 x).differentiableAt) fun x => ?_
    rw [(h1 x).fderiv]
    refine clm_eq_zero fun j a => ?_
    rw [convolution_precompR_apply _ hw (hc.fderiv (𝕜 := ℝ)) (hs.continuous_fderiv (by simp)),
      convolution_def]
    -- the kernel as a test function
    have hη : IsTestFunction fun t => (((φ n).normed volume (x - t) : ℝ) : ℂ) := by
      refine ⟨Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_const.sub contDiff_id)), ?_⟩
      have h2 := hc.comp_homeomorph (Homeomorph.subLeft x)
      exact h2.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    have hd : ∀ t, partialDeriv (fun t => (((φ n).normed volume (x - t) : ℝ) : ℂ)) j a t
        = -(fderiv ℝ ((φ n).normed volume) (x - t)
            (Pi.single j (EuclideanSpace.single a (1 : ℝ))) : ℂ) := fun t => by
      have h2 : HasFDerivAt (fun t : Pos N => x - t) (-(ContinuousLinearMap.id ℝ (Pos N))) t :=
        (hasFDerivAt_id t).const_sub x
      have h3 := ((hs.differentiable (by simp)) (x - t)).hasFDerivAt.comp t h2
      have h4 := Complex.ofRealCLM.hasFDerivAt.comp t h3
      rw [partialDeriv]
      refine (congrArg (fun L : Pos N →L[ℝ] ℂ => L _) h4.fderiv).trans ?_
      simp
    have h2 := h j a _ hη
    simp only [hd, mul_neg, integral_neg, zero_mul, integral_zero, neg_zero, neg_eq_zero] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, Complex.real_smul]
    ring
  obtain ⟨x₀, hx₀⟩ := hae.exists
  refine ⟨w x₀, ?_⟩
  filter_upwards [hae] with x hx
  exact tendsto_nhds_unique hx (by simpa only [hconst _ x x₀] using hx₀)

/-! ## The kernel of `∇ + x̂` -/

open CoulombSmooth Bochner

/-- The smooth function `exp √(|x|² + ε²)`. -/
noncomputable def expReg (ε : ℝ) (x : Pos 1) : ℂ := (Real.exp (regNorm ε (x 0)) : ℂ)

theorem contDiff_regNorm {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regNorm ε) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun z => by positivity

theorem contDiff_expReg {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (expReg ε) := by
  have h0 : ContDiff ℝ ∞ fun x : Pos 1 => x 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_regNorm hε).comp h0).exp

/-- `∂_b exp √(|x|² + ε²) = x_b/√(|x|² + ε²) · exp √(|x|² + ε²)`. -/
theorem partialDeriv_expReg {ε : ℝ} (hε : 0 < ε) (b : Fin 3) (x : Pos 1) :
    partialDeriv (expReg ε) 0 b x = (regField ε b (x 0) : ℂ) * expReg ε x := by
  have hs : (0 : ℝ) < ‖x 0‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasFDerivAt (fun z : E3 => ‖z‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ (x 0)) (x 0) :=
    (hasStrictFDerivAt_norm_sq (x 0)).hasFDerivAt.add_const _
  have h2 := (h1.sqrt hs.ne').comp x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x)
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp x h2.exp
  rw [partialDeriv]
  refine (congrArg (fun L : Pos 1 →L[ℝ] ℂ => L _) h3.fderiv).trans ?_
  have hq : Real.sqrt (‖x 0‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  simp [expReg, regField, regNorm, EuclideanSpace.inner_single_right]
  field_simp

theorem regNorm_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (z : E3) : regNorm ε z ≤ ‖z‖ + 1 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg z]

theorem norm_expReg_le (n : ℕ) (x : Pos 1) :
    ‖expReg (epsSeq n) x‖ ≤ Real.exp (‖x 0‖ + 1) := by
  rw [expReg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (regNorm_le (epsSeq_pos n).le
    (by unfold epsSeq; exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
    (x 0))

theorem tendsto_expReg (x : Pos 1) :
    Filter.Tendsto (fun n => expReg (epsSeq n) x) Filter.atTop (nhds (Real.exp ‖x 0‖ : ℂ)) := by
  have hc : ContinuousAt (fun ε : ℝ => (Real.exp (regNorm ε (x 0)) : ℂ)) 0 := by
    unfold regNorm
    fun_prop
  have h := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [regNorm_zero] at h
  exact h

/-- If `∇f = -x̂ f` for `f ∈ H¹(ℝ³)`, then `f` is a multiple of `e^{-|x|}`. -/
theorem ae_eq_exp_of_grad {f : H1Fun 1} (h : ∀ a, ∀ᵐ x, f.grad 0 a x = -(uhat a x * f.ψ x)) :
    ∃ c : ℂ, ∀ᵐ x, f.ψ x = c * Real.exp (-‖x 0‖) := by
  have hfl := f.ψ_memLp.locallyIntegrable one_le_two
  have hEc : Continuous fun x : Pos 1 => (Real.exp ‖x 0‖ : ℂ) := by fun_prop
  have hwl : LocallyIntegrable (fun x : Pos 1 => (Real.exp ‖x 0‖ : ℂ) * f.ψ x) volume :=
    hfl.continuous_mul hEc
  -- `e^{|x|} f` has no gradient
  have hweak : ∀ j a, HasWeakPartial (fun x : Pos 1 => (Real.exp ‖x 0‖ : ℂ) * f.ψ x)
      (fun _ => 0) j a := by
    intro j a η hη
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hA : Continuous fun x : Pos 1 => Real.exp (‖x 0‖ + 1) := by fun_prop
    -- domination
    have hdom : ∀ {ζ : Pos 1 → ℂ}, Continuous ζ → HasCompactSupport ζ → ∀ {F : ℕ → Pos 1 → ℂ}
        {F' : Pos 1 → ℂ} (M : ℝ), (∀ n, AEStronglyMeasurable (F n) volume) →
        (∀ n x, ‖F n x‖ ≤ M * (‖f.ψ x‖ * (Real.exp (‖x 0‖ + 1) * ‖ζ x‖))) →
        (∀ᵐ x, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (F' x))) →
        Filter.Tendsto (fun n => ∫ x, F n x) Filter.atTop (nhds (∫ x, F' x)) := by
      intro ζ hζ hζc F F' M hF hb hl
      have hi : Integrable fun x : Pos 1 => f.ψ x * ((Real.exp (‖x 0‖ + 1) : ℂ) * ζ x) :=
        hfl.integrable_smul_right_of_hasCompactSupport
          ((Complex.continuous_ofReal.comp hA).mul hζ) hζc.mul_left
      refine tendsto_integral_of_dominated_convergence _ hF (hi.norm.const_mul M)
        (fun n => .of_forall fun x => ?_) hl
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb n x
    have hEm : ∀ n, AEStronglyMeasurable (expReg (epsSeq n)) volume := fun n =>
      (contDiff_expReg (epsSeq_pos n)).continuous.aestronglyMeasurable
    have l1 := hdom (hη.partialDeriv 0 a).1.continuous (hη.partialDeriv 0 a).2
      (F := fun n x => expReg (epsSeq n) x * f.ψ x * partialDeriv η 0 a x)
      (F' := fun x => (Real.exp ‖x 0‖ : ℂ) * f.ψ x * partialDeriv η 0 a x) 1
      (fun n => ((hEm n).mul f.ψ_memLp.aestronglyMeasurable).mul
        (hη.partialDeriv 0 a).1.continuous.aestronglyMeasurable)
      (fun n x => by
        rw [norm_mul, norm_mul, one_mul]
        calc ‖expReg (epsSeq n) x‖ * ‖f.ψ x‖ * ‖partialDeriv η 0 a x‖
            = ‖expReg (epsSeq n) x‖ * (‖f.ψ x‖ * ‖partialDeriv η 0 a x‖) := by ring
          _ ≤ Real.exp (‖x 0‖ + 1) * (‖f.ψ x‖ * ‖partialDeriv η 0 a x‖) :=
              mul_le_mul_of_nonneg_right (norm_expReg_le n x) (by positivity)
          _ = _ := by ring)
      (.of_forall fun x => ((tendsto_expReg x).mul_const _).mul_const _)
    have l2 := hdom hη.1.continuous hη.2
      (F := fun n x => (cfield (epsSeq n) a x - uhat a x) * (expReg (epsSeq n) x * (f.ψ x * η x)))
      (F' := fun _ => 0) 2
      (fun n => ((contDiff_cfield (epsSeq_pos n) a).continuous.aestronglyMeasurable.sub
          (dom_uhat a).meas_lim).mul ((hEm n).mul
        (f.ψ_memLp.aestronglyMeasurable.mul hη.1.continuous.aestronglyMeasurable)))
      (fun n x => by
        have h1 : ‖cfield (epsSeq n) a x - uhat a x‖ ≤ 2 := by
          have h2 : ‖cfield (epsSeq n) a x‖ ≤ 1 := by
            rw [cfield, Complex.norm_real, Real.norm_eq_abs]
            exact abs_regField_le_one (epsSeq_pos n) a (x 0)
          have h3 : ‖uhat a x‖ ≤ 1 := by
            rw [uhat, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
            exact div_le_one_of_le₀ (PiLp.norm_apply_le (x 0) a) (norm_nonneg _)
          linarith [norm_sub_le (cfield (epsSeq n) a x) (uhat a x)]
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖cfield (epsSeq n) a x - uhat a x‖ * (‖expReg (epsSeq n) x‖ * (‖f.ψ x‖ * ‖η x‖))
            ≤ 2 * (Real.exp (‖x 0‖ + 1) * (‖f.ψ x‖ * ‖η x‖)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right (norm_expReg_le n x) (by positivity))
                (by positivity) two_pos.le
          _ = _ := by ring)
      (by
        filter_upwards [Dom.ae_ne] with x hx
        have h1 := ((dom_uhat a).lim x hx).sub_const (uhat a x)
        have h2 := h1.mul ((tendsto_expReg x).mul_const (f.ψ x * η x))
        simpa using h2)
    simp only [integral_zero, zero_mul, neg_zero] at l2 ⊢
    refine tendsto_nhds_unique l1 ?_
    have l3 := l2.neg
    rw [neg_zero] at l3
    refine l3.congr fun n => ?_
    have h1 := (f.weak 0 a).smooth_mul _ (contDiff_expReg (epsSeq_pos n)) hfl
      ((f.grad_memLp 0 a).locallyIntegrable one_le_two) η hη
    rw [h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h a] with x hx
    rw [hx, partialDeriv_expReg (epsSeq_pos n), cfield]
    ring
  obtain ⟨c, hc⟩ := ae_const_of_hasWeakPartial_zero hwl hweak
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  rw [← hx, Real.exp_neg]
  push_cast
  field_simp

end HydrogenGap

end D69N

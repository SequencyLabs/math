module

public import NextOrder.Returns.PacketSchwartz

/-!
# The point is cut into packets

Node FRAME of `notes/plan/RETURNS.md`.  The density `Dh` at the point `x` is the integral over `ξ`
of the contributions `Fh` of the packets that start at `(x,ξ)`; the momentum is written in polar
coordinates, `ξ = (√W(x) + √h u) ζ`, `|ζ| = 1`.

* `polar`: `∫ F(ξ) dξ = ∫_{S^{d-1}} ∫_0^∞ r^{d-1} F(rζ) dr dζ`;
* `avgU`: the operator `∫ w(t) e^{itH/h} dt`, and `Dh_eq`, `Fh_eq`: `Dh` and `Fh` are matrix
  elements of it;
* `exists_symbol`: `⟨a, f(hD)U_{(x,ξ)}v⟩` is the convolution of an integrable function with `v^`;
* `frame`, `continuous_Fh`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul checkLp fourier_fourierMul_ae)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-! ## 1. Polar coordinates -/

/-- Polar coordinates: `∫ F(ξ) dξ = ∫_{S^{d-1}} ∫_0^∞ r^{d-1} F(rζ) dr dζ`. -/
theorem polar {F : Pos d → ℂ} (hd : 1 ≤ d) (hF : Integrable F) :
    ∫ ξ, F ξ = ∫ ζ : Sph d, (∫ r in Ioi (0 : ℝ), ((r ^ (d - 1) : ℝ) : ℂ) * F (r • (ζ : Pos d)))
      ∂sphMeas d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Pos d) := inferInstance
  have hdim : Module.finrank ℝ (Pos d) = d := by simp
  have hmp := (volume : Measure (Pos d)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have hme : MeasurableEmbedding (homeomorphUnitSphereProd (Pos d)) :=
    Homeomorph.measurableEmbedding _
  set G : Sph d × Ioi (0 : ℝ) → ℂ := fun y => F ((y.2 : ℝ) • (y.1 : Pos d)) with hG
  have hcomp : ∀ ξ : ({0}ᶜ : Set (Pos d)), G (homeomorphUnitSphereProd (Pos d) ξ) = F ξ := by
    intro ξ
    have h0 : ‖(ξ : Pos d)‖ ≠ 0 := norm_ne_zero_iff.2 ξ.2
    simp only [hG, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hsc : MeasurableSet ({0}ᶜ : Set (Pos d)) := (measurableSet_singleton _).compl
  have h1 : ∫ ξ, F ξ = ∫ ξ : ({0}ᶜ : Set (Pos d)), F ξ
      ∂((volume : Measure (Pos d)).comap (Subtype.val : ({0}ᶜ : Set (Pos d)) → Pos d)) := by
    rw [integral_subtype_comap hsc, restrict_compl_singleton]
  have hF' : Integrable (fun ξ : ({0}ᶜ : Set (Pos d)) => F ξ)
      ((volume : Measure (Pos d)).comap (Subtype.val : ({0}ᶜ : Set (Pos d)) → Pos d)) :=
    (integrableOn_iff_comap_subtypeVal hsc).1 hF.integrableOn
  have hGi : Integrable G
      ((volume : Measure (Pos d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb hme]
    exact hF'.congr (.of_forall fun ξ => (hcomp ξ).symm)
  rw [h1, ← integral_congr_ae (.of_forall hcomp), hmp.integral_comp hme, integral_prod _ hGi]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    ← integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ((r ^ (d - 1) : ℝ) : ℂ) * F (r • (ζ : Pos d)))]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have : (0 : ℝ) ≤ (r : ℝ) ^ (d - 1) := pow_nonneg (le_of_lt r.2) _
  simp only [ENNReal.toReal_ofReal this, hG, Complex.real_smul]

/-- The substitution `r = s + b u` on the half line. -/
theorem integral_Ioi_affine (φ : ℝ → ℂ) (s : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), φ r = (b : ℂ) * ∫ u in Ioi (-(s / b)), φ (s + b * u) := by
  rw [← Complex.real_smul, integral_comp_mul_left_Ioi' (fun r => φ (s + r)) _ hb]
  have e : b * -(s / b) = -s := by field_simp
  rw [e, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (0 : ℝ)).indicator φ) s]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have h1 : s + r ∈ Ioi (0 : ℝ) ↔ r ∈ Ioi (-s) := by
    simp only [mem_Ioi]; constructor <;> intro h <;> linarith
  by_cases h2 : r ∈ Ioi (-s)
  · simp only [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]
  · simp only [indicator_of_notMem h2, indicator_of_notMem (mt h1.1 h2)]

/-! ## 2. The average over the time -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem integrable_smul_clm {T : ℝ → E →L[ℂ] E} (hT : Continuous T) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) : Integrable fun t : ℝ => w t • T t :=
  (hw.smul hT).integrable_of_hasCompactSupport hwc.smul_right

/-- Matrix elements of an integral of operators. -/
theorem integral_mul_inner {T : ℝ → E →L[ℂ] E} (hT : Continuous T) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (u v : E) :
    ∫ t : ℝ, w t * ⟪u, T t v⟫_ℂ = ⟪u, (∫ t : ℝ, w t • T t) v⟫_ℂ := by
  have hi := integrable_smul_clm hT hw hwc
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap v)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_apply, inner_smul_right]

end General

/-- The operator `∫ w(t) e^{itH/h} dt`, `H = m(hD) - W - hV`. -/
def avgU (m W V : Pos d → ℝ) (w : ℝ → ℂ) (h : ℝ) : L2 d →L[ℂ] L2 d :=
  ∫ t : ℝ, w t • Ug h m (fun x => W x + h * V x) t

/-- Matrix elements of the average. -/
theorem inner_avgU (m W V : Pos d → ℝ) {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (h : ℝ) (u v : L2 d) : ∫ t : ℝ, w t * ⟪u, Ug h m (fun x => W x + h * V x) t v⟫_ℂ =
      ⟪u, avgU m W V w h v⟫_ℂ :=
  integral_mul_inner (Op.continuous_Ug h m _) hw hwc u v

theorem Dh_eq (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (h : ℝ) (x : Pos d) :
    Dh m W V f₁ f₂ w h x = (h : ℂ) ^ (d - 1) * ((2 * Real.pi : ℂ)⁻¹ *
      ⟪pt h x f₁, avgU m W V w h (pt h x f₂)⟫_ℂ) := by
  rw [Dh, inner_avgU m W V hw hwc]

theorem Fh_eq (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (h : ℝ) (x ξ : Pos d) :
    Fh m W V f₁ f₂ w h x ξ = ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
      ⟪ContinuousLinearMap.adjoint (avgU m W V w h) (pt h x f₁), pkf h (x, ξ) f₂ (gau0 0)⟫_ℂ := by
  rw [Fh, inner_avgU m W V hw hwc, ContinuousLinearMap.adjoint_inner_left]

/-! ## 3. A convolution with a Schwartz function -/

section Conv

variable {M : Pos d → ℂ} (G : 𝓢(Pos d, ℂ)) (s : ℝ) {r : ℝ}

theorem continuous_conv (hM : Integrable M) (r : ℝ) :
    Continuous fun ξ : Pos d => ∫ ζ, M ζ * G (s • ζ - r • ξ) := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz G
  refine continuous_of_dominated (bound := fun ζ => ‖M ζ‖ * C) (fun ξ => ?_)
    (fun ξ => .of_forall fun ζ => ?_) (hM.norm.mul_const C) (.of_forall fun ζ => ?_)
  · exact hM.aestronglyMeasurable.mul
      (G.continuous.comp (by fun_prop : Continuous fun ζ : Pos d => s • ζ - r • ξ)
        ).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact continuous_const.mul (G.continuous.comp (by fun_prop))

theorem integral_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : Pos d → F)
    (hr : 0 < r) (y : Pos d) : ∫ ξ, H (y - r • ξ) = (r ^ d)⁻¹ • ∫ ξ, H ξ := by
  rw [Measure.integral_comp_smul volume (fun ξ => H (y - ξ)), finrank_euclideanSpace_fin,
    integral_sub_left_eq_self H volume y, abs_of_pos (by positivity)]

theorem integrable_conv_prod (hM : Integrable M) (hr : 0 < r) :
    Integrable (Function.uncurry fun ζ ξ : Pos d => M ζ * G (s • ζ - r • ξ))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun ζ ξ : Pos d => M ζ * G (s • ζ - r • ξ))
      (volume.prod volume) := hM.aestronglyMeasurable.comp_fst.mul
    (G.continuous.comp (by fun_prop : Continuous fun p : Pos d × Pos d => s • p.1 - r • p.2)
      ).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨.of_forall fun ζ => ?_, ?_⟩
  · exact ((G.integrable.comp_sub_left (s • ζ)).comp_smul hr.ne').const_mul (M ζ)
  · simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul]
    simp only [integral_affine (fun y => ‖G y‖) hr]
    exact hM.norm.mul_const _

theorem integrable_conv (hM : Integrable M) (hr : 0 < r) :
    Integrable fun ξ : Pos d => ∫ ζ, M ζ * G (s • ζ - r • ξ) :=
  (integrable_conv_prod G s hM hr).integral_prod_right

theorem integral_conv (hM : Integrable M) (hr : 0 < r) :
    ∫ ξ : Pos d, ∫ ζ, M ζ * G (s • ζ - r • ξ) = ((r ^ d)⁻¹ : ℝ) * ((∫ ζ, M ζ) * ∫ y, G y) := by
  rw [← integral_integral_swap (integrable_conv_prod G s hM hr)]
  simp only [integral_const_mul, integral_affine (fun y => G y) hr, Complex.real_smul]
  rw [integral_mul_const]
  ring

end Conv

/-! ## 4. The point as an integral over packets -/

/-- `⟨a, f(hD)U_{(x,ξ)}v⟩` is a convolution with `v^`; the other factor `M` is the product of the
transforms of `a` and of `f(hD)δ_x`. -/
theorem exists_symbol (a : L2 d) (f : 𝓢(Pos d, ℂ)) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    ∃ M : Pos d → ℂ, Integrable M ∧ ∫ ζ, M ζ = ⟪a, pt h x f⟫_ℂ ∧
      ∀ (ξ : Pos d) (v : 𝓢(Pos d, ℂ)), ⟪a, pkf h (x, ξ) f v⟫_ℂ =
        ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
          ∫ ζ, M ζ * (𝓕 v) (√h • ζ - (2 * Real.pi * √h)⁻¹ • ξ) := by
  refine ⟨fun ζ => ⟪(𝓕 a : L2 d) ζ, (𝓕 (pt h x f) : L2 d) ζ⟫_ℂ, L2.integrable_inner _ _, ?_,
    fun ξ v => ?_⟩
  · rw [← L2.inner_def, Lp.inner_fourier_eq]
  · rw [← Lp.inner_fourier_eq, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [fourier_pt_ae hh x f, fourier_pk_ae hh (x, ξ) v,
      fourier_fourierMul_ae (memLp_top_schwartz_smul f (2 * Real.pi * h)) (pk h (x, ξ) v)]
      with ζ h1 h2 h3
    rw [pkf, h3, h2, h1, RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul]
    ring

theorem integral_fourier_gau0 : ∫ κ : Pos d, (𝓕 (gau0 0)) κ = 1 := by
  have h1 : 𝓕⁻ (𝓕 (gau0 0 : 𝓢(Pos d, ℂ))) 0 = (gau0 0 : 𝓢(Pos d, ℂ)) 0 := by
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, gau0_apply] at h1
  simpa using h1

set_option linter.unusedVariables false in
/-- FRAME.  The part of the density that belongs to `ξ` is continuous in `ξ`. -/
theorem continuous_Fh {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h)
    (x : Pos d) : Continuous fun ξ => Fh C.m W V f₁ f₂ w h x ξ := by
  obtain ⟨M, hM, -, h2⟩ := exists_symbol
    (ContinuousLinearMap.adjoint (avgU C.m W V w h) (pt h x f₁)) f₂ hh x
  simp only [Fh_eq C.m W V f₁ f₂ hw.continuous hwc, h2]
  exact continuous_const.mul (continuous_const.mul (continuous_conv _ _ hM _))

/-- FRAME, without polar coordinates: `∫ F_h(x,ξ) dξ = √h (2π)^{d+1} D_h(x)`. -/
theorem integral_Fh (hd : 1 ≤ d) (m W V : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ}
    (hw : Continuous w) (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    Integrable (fun ξ => Fh m W V f₁ f₂ w h x ξ) ∧
      ∫ ξ, Fh m W V f₁ f₂ w h x ξ =
        (√h : ℂ) * (2 * Real.pi : ℂ) ^ (d + 1) * Dh m W V f₁ f₂ w h x := by
  have hpi := Real.pi_pos
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hr : 0 < (2 * Real.pi * √h)⁻¹ := by positivity
  obtain ⟨M, hM, h1, h2⟩ := exists_symbol
    (ContinuousLinearMap.adjoint (avgU m W V w h) (pt h x f₁)) f₂ hh x
  simp only [Fh_eq m W V f₁ f₂ hw hwc, h2]
  refine ⟨((integrable_conv _ _ hM hr).const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_conv _ _ hM hr, h1, integral_fourier_gau0,
    ContinuousLinearMap.adjoint_inner_left, Dh_eq m W V f₁ f₂ hw hwc]
  have h3 : h ^ (-(1 / 2 : ℝ) + d / 4) * (h ^ (d / 4 : ℝ) * (((2 * Real.pi * √h)⁻¹) ^ d)⁻¹) =
      √h * (2 * Real.pi) ^ (d + 1) * (h ^ (d - 1) * (2 * Real.pi)⁻¹) := by
    rw [inv_pow, inv_inv, mul_pow, ← Real.rpow_natCast (√h), sqrt_rpow hh, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast h (d - 1), Nat.cast_sub hd, pow_succ]
    have e : h ^ (-(1 / 2 : ℝ) + d / 4) * (h ^ (d / 4 : ℝ) * h ^ (d / 2 : ℝ)) =
        h ^ (1 / 2 : ℝ) * h ^ ((d : ℝ) - (1 : ℕ)) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; push_cast; ring
    have e2 : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (2 * Real.pi) ^ d * e -
      (2 * Real.pi) ^ d * h ^ (1 / 2 : ℝ) * h ^ ((d : ℝ) - (1 : ℕ)) * e2
  have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
  push_cast at h4 ⊢
  linear_combination ⟪pt h x f₁, avgU m W V w h (pt h x f₂)⟫_ℂ * h4

set_option linter.unusedVariables false in
/-- FRAME.  The point is cut into packets; polar coordinates in the momentum. -/
theorem frame (hd : 2 ≤ d) {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    (hf₂ : HasCompactSupport f₂) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {h : ℝ} (hh : 0 < h) (x : Pos d) :
    Dh C.m W V f₁ f₂ w h x = ((2 * Real.pi : ℂ) ^ (d + 1))⁻¹ *
      ∫ ζ : Sph d, (∫ u in Ioi (-(√(W x) / √h)), (((√(W x) + √h * u) ^ (d - 1) : ℝ) : ℂ) *
        Fh C.m W V f₁ f₂ w h x ((√(W x) + √h * u) • (ζ : Pos d))) ∂sphMeas d := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs' : (√h : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpi : (2 * Real.pi : ℂ) ^ (d + 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0))
  obtain ⟨h1, h2⟩ := integral_Fh (by omega) C.m W V f₁ f₂ hw.continuous hwc hh x
  rw [polar (by omega) h1] at h2
  simp only [fun ζ : Sph d => integral_Ioi_affine (fun r => ((r ^ (d - 1) : ℝ) : ℂ) *
    Fh C.m W V f₁ f₂ w h x (r • (ζ : Pos d))) (√(W x)) hs] at h2
  rw [integral_const_mul, mul_assoc] at h2
  rw [mul_left_cancel₀ hs' h2, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

end Ret

end NextOrder

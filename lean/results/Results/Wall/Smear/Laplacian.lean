import Results.Wall.Smear.Newton

/-! Smoothness, derivative and Laplacian of the potential of a radial density. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ContDiff Convolution
open D69N (E3)
open D69N.K8 (ballFun integrable_ballFun)

noncomputable section

namespace Results.Wall.Sm

variable {a : ℝ} {ρ : E3 → ℝ}

/-- The Coulomb kernel is locally integrable. -/
theorem locInt_inv : LocallyIntegrable (fun t : E3 => 1 / ‖t‖) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E3)
  have h : IntegrableOn (fun t : E3 => 1 / ‖t‖) (Metric.ball 0 R) := by
    rw [← integrable_indicator_iff measurableSet_ball]
    refine (integrable_ballFun R 0).congr (.of_forall fun z => ?_)
    simp only [ballFun, indicator, mem_ball_zero_iff, zero_sub, norm_neg]
  exact h.mono_set hR

/-- The potential as a convolution. -/
theorem pot_eq_conv (ρ : E3 → ℝ) :
    pot ρ = ((fun t : E3 => 1 / ‖t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) := by
  funext x
  rw [pot, convolution_def]
  rw [← integral_sub_left_eq_self (fun t : E3 => (ContinuousLinearMap.mul ℝ ℝ) (1 / ‖t‖)
    (ρ (x - t))) volume x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply', sub_sub_cancel]
  ring

/-- The potential is smooth. -/
theorem Rad.pot_smooth (h : Rad a ρ) : ContDiff ℝ ∞ (pot ρ) := by
  rw [pot_eq_conv]
  exact h.compact.contDiff_convolution_right _ locInt_inv h.smooth

/-- The integrand is integrable for every `x`. -/
theorem Rad.pot_integrable (h : Rad a ρ) (x : E3) :
    Integrable fun y => ρ y * (1 / ‖x - y‖) := by
  have hl : LocallyIntegrable (fun y : E3 => 1 / ‖x - y‖) := by
    have := locInt_inv
    rw [locallyIntegrable_iff] at this ⊢
    intro K hK
    have hK' : IsCompact ((fun y => x - y) '' K) := hK.image (by fun_prop)
    have h2 := this _ hK'
    have mp : MeasurePreserving (fun y : E3 => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have me : MeasurableEmbedding (fun y : E3 => x - y) :=
      (Homeomorph.subLeft x).measurableEmbedding
    exact (mp.integrableOn_image me).1 h2
  have := hl.integrable_smul_left_of_hasCompactSupport h.smooth.continuous h.compact
  simpa only [smul_eq_mul] using this

/-- The charge inside the radius `R`, computed from outside. -/
def inner₀ (ρ : E3 → ℝ) (R : ℝ) : ℝ :=
  (∫ y, ρ y) - ∫ t in Ioi R, prof ρ t * (4 * Real.pi * t ^ 2)

/-- The radial function of the potential. -/
def radialPot (ρ : E3 → ℝ) (R : ℝ) : ℝ :=
  inner₀ ρ R / R + ∫ t in Ioi R, prof ρ t * (4 * Real.pi * t)

/-- The potential is the radial function of the norm. -/
theorem Rad.pot_eq_radial (h : Rad a ρ) {x : E3} (hx : x ≠ 0) : pot ρ x = radialPot ρ ‖x‖ := by
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  have i1 : Integrable fun t => prof ρ t * (4 * Real.pi * t ^ 2) :=
    (h.prof_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      h.prof_compact.mul_right
  have i2 : Integrable fun t => prof ρ t * (4 * Real.pi * t) :=
    (h.prof_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      h.prof_compact.mul_right
  have e : tail ρ ‖x‖ = (∫ t in Ioi ‖x‖, prof ρ t * (4 * Real.pi * t ^ 2)) / ‖x‖
      - ∫ t in Ioi ‖x‖, prof ρ t * (4 * Real.pi * t) := by
    rw [tail, ← integral_div, ← integral_sub (i1.integrableOn.div_const _) i2.integrableOn]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    field_simp
  rw [h.newton hx, e, radialPot, inner₀]
  ring

/-- The derivative of a tail integral. -/
theorem hasDerivAt_tail {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (R : ℝ) :
    HasDerivAt (fun R => ∫ t in Ioi R, f t) (-f R) R := by
  have e : (fun R => ∫ t in Ioi R, f t)
      = fun R => (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0)..R, f t := by
    funext R
    have := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := R) (μ := volume)
      hi.integrableOn hi.integrableOn
    linarith
  rw [e]
  exact ((hf.integral_hasStrictDerivAt 0 R).hasDerivAt).const_sub _

/-- The derivative of the inner charge. -/
theorem Rad.hasDerivAt_inner (h : Rad a ρ) (R : ℝ) :
    HasDerivAt (inner₀ ρ) (prof ρ R * (4 * Real.pi * R ^ 2)) R := by
  have i1 : Integrable fun t => prof ρ t * (4 * Real.pi * t ^ 2) :=
    (h.prof_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      h.prof_compact.mul_right
  have := (hasDerivAt_tail (h.prof_smooth.continuous.mul (by fun_prop)) i1 R).const_sub (∫ y, ρ y)
  rw [neg_neg] at this
  exact this

/-- The derivative of the radial function. -/
theorem Rad.hasDerivAt_radialPot (h : Rad a ρ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (radialPot ρ) (-(inner₀ ρ R) / R ^ 2) R := by
  have i2 : Integrable fun t => prof ρ t * (4 * Real.pi * t) :=
    (h.prof_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      h.prof_compact.mul_right
  have h1 := (h.hasDerivAt_inner R).div (hasDerivAt_id R) hR
  have h2 := hasDerivAt_tail (h.prof_smooth.continuous.mul (by fun_prop)) i2 R
  refine (h1.add h2).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp
  ring

/-- The first derivative in the variable `u = ‖x‖²`. -/
def H1 (ρ : E3 → ℝ) (u : ℝ) : ℝ := -(inner₀ ρ (√u)) / (2 * √u ^ 3)

/-- The derivative of the potential in the variable `u = ‖x‖²`. -/
theorem Rad.hasDerivAt_H0 (h : Rad a ρ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => radialPot ρ (√u)) (H1 ρ u) u := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have h1 := (h.hasDerivAt_radialPot hs.ne').comp u (Real.hasDerivAt_sqrt hu.ne')
  refine h1.congr_deriv ?_
  rw [H1]
  field_simp

/-- The second derivative in the variable `u = ‖x‖²`. -/
theorem Rad.hasDerivAt_H1 (h : Rad a ρ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (H1 ρ) (-Real.pi * prof ρ (√u) / √u ^ 2 + 3 * inner₀ ρ (√u) / (4 * √u ^ 5)) u := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have hd := Real.hasDerivAt_sqrt hu.ne'
  have hn := ((h.hasDerivAt_inner (√u)).comp u hd).neg
  have hm := (hd.pow 3).const_mul 2
  have := hn.div hm (by positivity : (2 : ℝ) * √u ^ 3 ≠ 0)
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply, Function.comp, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp
  ring

/-- Near a point other than the origin the potential is a function of the square of the norm. -/
theorem Rad.pot_eventually (h : Rad a ρ) {x : E3} (hx : x ≠ 0) :
    pot ρ =ᶠ[𝓝 x] fun y => radialPot ρ (√(‖y‖ ^ 2)) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [h.pot_eq_radial hy, Real.sqrt_sq (norm_nonneg y)]

/-- The derivative of the potential away from the origin. -/
theorem Rad.hasFDerivAt_pot (h : Rad a ρ) {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (pot ρ) (H1 ρ (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
  have hu : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  have h2 := (h.hasDerivAt_H0 hu).comp_hasFDerivAt x h1
  exact h2.congr_of_eventuallyEq (h.pot_eventually hx)

/-- The derivative of the potential in a direction, for a point charge form. -/
theorem Rad.fderiv_pot (h : Rad a ρ) {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ (pot ρ) x v = -(inner₀ ρ ‖x‖) / ‖x‖ ^ 3 * inner ℝ x v := by
  rw [(h.hasFDerivAt_pot hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, H1,
    Real.sqrt_sq (norm_nonneg x)]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp

/-- Second derivative of the potential along a direction. -/
theorem Rad.second (h : Rad a ρ) {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ (fderiv ℝ (pot ρ)) x v v
      = 2 * H1 ρ (‖x‖ ^ 2) * ‖v‖ ^ 2
        + 4 * (-Real.pi * prof ρ ‖x‖ / ‖x‖ ^ 2 + 3 * inner₀ ρ ‖x‖ / (4 * ‖x‖ ^ 5))
          * (inner ℝ x v) ^ 2 := by
  have hu : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext w
    simp
  have h2 := (h.hasDerivAt_H1 hu).comp_hasFDerivAt x h1
  have h3 := h2.smul ((2 : ℝ) • innerSL ℝ (E := E3)).hasFDerivAt
  have e : fderiv ℝ (pot ρ) =ᶠ[𝓝 x]
      fun y => H1 ρ (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (E := E3)) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [(h.hasFDerivAt_pot hy).fderiv]
    rfl
  rw [e.fderiv_eq]
  erw [h3.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp,
    Real.sqrt_sq (norm_nonneg x)]
  have e1 : (innerSL ℝ v) v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have e2 : (innerSL ℝ x) v = inner ℝ x v := rfl
  rw [e1, e2]
  ring

/-- The Laplacian away from the origin. -/
theorem Rad.laplacian_ne (h : Rad a ρ) {x : E3} (hx : x ≠ 0) :
    Laplacian.laplacian (pot ρ) x = -(4 * Real.pi) * ρ x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (pot ρ)
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [h.second hx, OrthonormalBasis.norm_eq_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs : ∑ i, (inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 = ‖x‖ ^ 2 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left x
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← h.prof_norm x]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [H1, Real.sqrt_sq (norm_nonneg x)]
  simp only [nsmul_eq_mul]
  field_simp
  ring

/-- `Δ (ρ * 1/|x|) = -4πρ`. -/
theorem Rad.laplacian_pot (h : Rad a ρ) (x : E3) :
    Laplacian.laplacian (pot ρ) x = -(4 * Real.pi) * ρ x := by
  have hc : Continuous (Laplacian.laplacian (pot ρ)) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (pot ρ)
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) ℝ _).continuous.comp
      (h.pot_smooth.continuous_iteratedFDeriv (by norm_cast))
  have hc2 : Continuous fun x => -(4 * Real.pi) * ρ x :=
    continuous_const.mul h.smooth.continuous
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : E3)) hc hc2
    fun y hy => h.laplacian_ne hy) x

end Results.Wall.Sm

import Results.Wall.Locality

/-! Package A33: elementary facts on motions of space and the change of variables. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin)

noncomputable section

namespace Results.Wall.MovedAux

variable {U : Set E3} {m g : E3 → E3} {n : ℕ}

/-- A motion is differentiable. -/
theorem diff (hm : IsMotion U m) : Differentiable ℝ m := hm.smooth.differentiable (by simp)

/-- The inverse of a motion is a motion. -/
theorem motion_inv (hm : IsMotion U m) :
    ∃ g : E3 → E3, IsMotion U g ∧ (∀ x, g (m x) = x) ∧ ∀ x, m (g x) = x := by
  have hd : ∀ x, HasFDerivAt m (fderiv ℝ m x) x := fun x => (diff hm x).hasFDerivAt
  let D : E3 → E3 ≃L[ℝ] E3 := fun x => ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
    (fderiv ℝ m x) (hm.det x)
  have hD : ∀ x, HasFDerivAt m (D x : E3 →L[ℝ] E3) x := fun x => by
    have : (D x : E3 →L[ℝ] E3) = fderiv ℝ m x := by ext v; rfl
    rw [this]; exact hd x
  have hs : ∀ x, HasStrictFDerivAt m (D x : E3 →L[ℝ] E3) x := fun x =>
    hm.smooth.contDiffAt.hasStrictFDerivAt (hD x) (by simp)
  have ho : IsOpenMap m := isOpenMap_iff_nhds_le.2 fun x => ((hs x).map_nhds_eq_of_equiv).ge
  let e : E3 ≃ₜ E3 := (Equiv.ofBijective m hm.bij).toHomeomorphOfContinuousOpen
    hm.smooth.continuous ho
  have hl : ∀ x, e.symm (m x) = x := fun x => e.symm_apply_apply x
  have hr : ∀ x, m (e.symm x) = x := fun x => e.apply_symm_apply x
  have hc : ContDiff ℝ ∞ e.symm := e.contDiff_symm (f₀' := D) hD hm.smooth
  refine ⟨e.symm, ⟨hc, e.symm.bijective, fun x h0 => ?_, fun x hx => ?_⟩, hl, hr⟩
  · have h1 : HasFDerivAt (fun y => m (e.symm y))
        ((fderiv ℝ m (e.symm x)).comp (fderiv ℝ e.symm x)) x :=
      (hd (e.symm x)).comp x (hc.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => m (e.symm y)) (ContinuousLinearMap.id ℝ E3) x := by
      simp only [hr]; exact hasFDerivAt_id x
    have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
    have h4 : ((fderiv ℝ m (e.symm x)).comp (fderiv ℝ e.symm x)).det
        = (fderiv ℝ m (e.symm x)).det * (fderiv ℝ e.symm x).det := LinearMap.det_comp _ _
    rw [h4, h0, mul_zero] at h3
    have h5 : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
    rw [h5] at h3
    exact zero_ne_one h3
  · have := hl x
    rwa [hm.off x hx] at this

/-- `jac` of the inverse motion is the inverse of `jac`. -/
theorem jac_mul_jac (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (x : E3) :
    jac g x * jac m (g x) = 1 := by
  have h1 : HasFDerivAt (fun y => m (g y)) ((fderiv ℝ m (g x)).comp (fderiv ℝ g x)) x :=
    (diff hm (g x)).hasFDerivAt.comp x (diff hg x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => m (g y)) (ContinuousLinearMap.id ℝ E3) x := by
    simp only [h]; exact hasFDerivAt_id x
  have h3 := congrArg ContinuousLinearMap.det (h1.unique h2)
  have h4 : ((fderiv ℝ m (g x)).comp (fderiv ℝ g x)).det
      = (fderiv ℝ m (g x)).det * (fderiv ℝ g x).det := LinearMap.det_comp _ _
  have h5 : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  rw [h4, h5] at h3
  rw [jac, jac, ← Real.sqrt_mul (abs_nonneg _), ← abs_mul, mul_comm, h3, abs_one, Real.sqrt_one]

/-- A left inverse of an injective motion is a right inverse. -/
theorem left_of_right (hm : IsMotion U m) (h : ∀ x, m (g x) = x) (x : E3) : g (m x) = x :=
  hm.bij.injective (h (m x))

/-- A motion maps `U` into `U`. -/
theorem maps (hm : IsMotion U m) {x : E3} (hx : x ∈ U) : m x ∈ U := by
  by_contra h
  have h1 : m (m x) = m x := hm.off _ h
  have h2 : m x = x := hm.bij.injective h1
  exact h (h2.symm ▸ hx)

/-- `jac` is positive. -/
theorem jac_pos (hm : IsMotion U m) (x : E3) : 0 < jac m x :=
  Real.sqrt_pos.2 (abs_pos.2 (hm.det x))

/-- `jac ^ 2 = |det Dm|`. -/
theorem jac_sq (x : E3) : jac m x ^ 2 = |(fderiv ℝ m x).det| :=
  Real.sq_sqrt (abs_nonneg _)

/-- The determinant of a smooth family of linear maps is smooth. -/
theorem contDiff_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E3 →L[ℝ] E3} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (f x).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have e : (fun x => (f x).det) = fun x => ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, EuclideanSpace.proj (𝕜 := ℝ) (σ i) (f x (b i)) := by
    funext x
    change LinearMap.det (f x : E3 →ₗ[ℝ] E3) = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    simp [b]
  rw [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).contDiff.comp (hf.clm_apply contDiff_const)

/-- `jac` of a motion is smooth. -/
theorem contDiff_jac (hm : IsMotion U m) : ContDiff ℝ ∞ (jac m) := by
  have h : ContDiff ℝ ∞ fun x => (fderiv ℝ m x).det :=
    contDiff_det (hm.smooth.fderiv_right (by simp))
  have e : jac m = fun x => Real.sqrt (Real.sqrt ((fderiv ℝ m x).det ^ 2)) := by
    funext x; rw [Real.sqrt_sq_eq_abs]; rfl
  rw [e]
  refine ((h.pow 2).sqrt fun x => pow_ne_zero 2 (hm.det x)).sqrt fun x => ?_
  rw [Real.sqrt_sq_eq_abs]
  exact abs_ne_zero.2 (hm.det x)

/-- All electrons moved by `m`. -/
def pm (m : E3 → E3) (x : Pos n) : Pos n := fun i => m (x i)

/-- The product of the factors `jac`. -/
def pj (m : E3 → E3) (x : Pos n) : ℝ := ∏ i, jac m (x i)

/-- `pj` is positive. -/
theorem pj_pos (hm : IsMotion U m) (x : Pos n) : 0 < pj m x :=
  Finset.prod_pos fun _ _ => jac_pos hm _

/-- `pm m` is continuous. -/
theorem continuous_pm (hm : IsMotion U m) : Continuous (pm m : Pos n → Pos n) :=
  continuous_pi fun i => hm.smooth.continuous.comp (continuous_apply i)

/-- `pj m` is continuous. -/
theorem continuous_pj (hm : IsMotion U m) : Continuous (pj m : Pos n → ℝ) :=
  continuous_finsetProd _ fun i _ => (contDiff_jac hm).continuous.comp (continuous_apply i)

/-- The derivative of `pm m`. -/
def dpm (m : E3 → E3) (x : Pos n) : Pos n →L[ℝ] Pos n :=
  ContinuousLinearMap.pi fun i => (fderiv ℝ m (x i)).comp (ContinuousLinearMap.proj i)

/-- `dpm` is the derivative. -/
theorem hasFDerivAt_pm (hm : IsMotion U m) (x : Pos n) : HasFDerivAt (pm m) (dpm m x) x :=
  hasFDerivAt_pi.2 fun i => (diff hm (x i)).hasFDerivAt.comp x (hasFDerivAt_apply i x)

/-- The determinant of `dpm`. -/
theorem abs_det_dpm (x : Pos n) : |(dpm m x).det| = pj m x ^ 2 := by
  have h : (dpm m x).det = ∏ i, (fderiv ℝ m (x i)).det :=
    LinearMap.det_pi fun i => (fderiv ℝ m (x i) : E3 →ₗ[ℝ] E3)
  rw [h, pj, ← Finset.prod_pow, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => (jac_sq _).symm

/-- The measure with density `pj²`. -/
def nu (m : E3 → E3) (n : ℕ) : Measure (Pos n) :=
  volume.withDensity fun x => ENNReal.ofReal (pj m x ^ 2)

/-- `pm m` carries `nu` to the Lebesgue measure. -/
theorem mp_pm (hm : IsMotion U m) : MeasurePreserving (pm m) (nu m n) volume := by
  refine ⟨(continuous_pm hm).measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (Pos n))
    (s := Set.univ) (f := pm m) (f' := dpm m) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hasFDerivAt_pm hm x).hasFDerivWithinAt)
    (fun x _ y _ h => funext fun i => hm.bij.injective (congrFun h i))
  have hs : (pm m : Pos n → Pos n) '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro y
    choose f hf using fun i => hm.bij.surjective (y i)
    exact ⟨f, funext hf⟩
  rw [hs, Measure.restrict_univ] at h
  simp only [abs_det_dpm] at h
  exact h

/-- The density of `nu` is measurable. -/
theorem meas_dens (hm : IsMotion U m) :
    Measurable fun x : Pos n => ENNReal.ofReal (pj m x ^ 2) :=
  Measurable.ennreal_ofReal ((continuous_pj hm).pow 2).measurable

/-- `pm m` preserves null sets. -/
theorem qmp_pm (hm : IsMotion U m) :
    QuasiMeasurePreserving (pm m : Pos n → Pos n) volume volume := by
  have h : (volume : Measure (Pos n)) ≪ nu m n := by
    refine withDensity_absolutelyContinuous'
      (meas_dens hm).aemeasurable
      (Eventually.of_forall fun x => ?_)
    exact (ENNReal.ofReal_pos.2 (pow_pos (pj_pos hm x) 2)).ne'
  refine ⟨(continuous_pm hm).measurable.aemeasurable, ?_⟩
  have := (h.map (continuous_pm (n := n) hm).measurable)
  rwa [(mp_pm hm).map_eq] at this

/-- Change of variables in all electrons. -/
theorem integral_pm (hm : IsMotion U m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Pos n → F) (hK : AEStronglyMeasurable K volume) :
    ∫ x, pj m x ^ 2 • K (pm m x) = ∫ y, K y := by
  have h1 : ∫ y, K y = ∫ x, K (pm m x) ∂nu m n := by
    conv_lhs => rw [← (mp_pm (n := n) hm).map_eq]
    exact integral_map (continuous_pm hm).aemeasurable (by rwa [(mp_pm hm).map_eq])
  rw [h1, nu, integral_withDensity_eq_integral_toReal_smul
    (meas_dens hm)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)])

/-- The pullback with the factor `pj` keeps `L²`. -/
theorem memLp_pull (hm : IsMotion U m) {f : Pos n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => ((pj m x : ℝ) : ℂ) * f (pm m x)) 2 volume := by
  have haes : AEStronglyMeasurable (fun x => ((pj m x : ℝ) : ℂ) * f (pm m x)) volume :=
    (Complex.continuous_ofReal.comp (continuous_pj hm)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_pm hm))
  rw [memLp_two_iff_integrable_sq_norm haes]
  have h1 : Integrable (fun y => ‖f y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 : Integrable (fun x => ‖f (pm m x)‖ ^ 2) (nu m n) :=
    (mp_pm hm).integrable_comp_of_integrable h1
  rw [nu, integrable_withDensity_iff_integrable_smul'
    (meas_dens hm)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pj_pos hm x).le, mul_pow]

/-- Change of variables for one electron. -/
theorem integral_m (hm : IsMotion U m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E3 → F) : ∫ x, jac m x ^ 2 • K (m x) = ∫ y, K y := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E3)
    (s := Set.univ) (f := m) (f' := fderiv ℝ m) MeasurableSet.univ
    (fun x _ => (diff hm x).hasFDerivAt.hasFDerivWithinAt) hm.bij.injective.injOn K
  rw [Set.image_univ, hm.bij.surjective.range_eq, Measure.restrict_univ] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [jac_sq])

/-- `m` preserves null sets. -/
theorem qmp_m (hm : IsMotion U m) : QuasiMeasurePreserving m volume volume := by
  refine ⟨hm.smooth.continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm.smooth.continuous.measurable hs]
  obtain ⟨g, hg, hgm, hmg⟩ := motion_inv hm
  have h : m ⁻¹' s = g '' s := by
    ext x
    exact ⟨fun hx => ⟨m x, hx, hgm x⟩, fun ⟨y, hy, e⟩ => by
      rw [Set.mem_preimage, ← e, hmg]; exact hy⟩
  rw [h]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure E3) (diff hg).differentiableOn h0

/-- Off `U` the derivative of a motion is the identity, almost everywhere. -/
theorem ae_fderiv_off (hU : MeasurableSet U) (hm : IsMotion U m) :
    ∀ᵐ x, x ∉ U → fderiv ℝ m x = ContinuousLinearMap.id ℝ E3 := by
  have h : ApproximatesLinearOn m (ContinuousLinearMap.id ℝ E3) Uᶜ 0 := by
    intro x hx y hy
    simp [hm.off x hx, hm.off y hy]
  have h' := h.norm_fderiv_sub_le (volume : Measure E3) hU.compl (fderiv ℝ m)
    (fun x _ => (diff hm x).hasFDerivAt.hasFDerivWithinAt)
  rw [ae_restrict_iff' hU.compl] at h'
  filter_upwards [h'] with x hx hxU
  have h0 := hx hxU
  rw [nonpos_iff_eq_zero, nnNorm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Off `U` the factor `jac` is one, almost everywhere. -/
theorem ae_jac_off (hU : MeasurableSet U) (hm : IsMotion U m) :
    ∀ᵐ x, x ∉ U → jac m x = 1 := by
  filter_upwards [ae_fderiv_off hU hm] with x hx hxU
  have h5 : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  rw [jac, hx hxU, h5, abs_one, Real.sqrt_one]

end Results.Wall.MovedAux

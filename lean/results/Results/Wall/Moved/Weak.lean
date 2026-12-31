import Results.Wall.Moved.Pullback

/-! Package A33: the chain rule for weak derivatives under a motion. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin AntisymL2 L2Spin H1State FormSpace formIncl HasWeakPartial partialDeriv
  IsTestFunction)

noncomputable section

namespace Results.Wall.MovedAux

variable {U : Set E3} {m g : E3 → E3} {n : ℕ}

/-- The unit vector `e_a` of `ℝ³`. -/
def ev (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

/-- The entries of the derivative of `m`. -/
def al (m : E3 → E3) (a b : Fin 3) (z : E3) : ℝ := fderiv ℝ m z (ev a) b

/-- The coefficient of the test function after the change of variables. -/
def ka (m g : E3 → E3) (a b : Fin 3) (z : E3) : ℝ := al m a b (g z) * jac g z

/-- The divergence of `ka`. -/
def dv (m g : E3 → E3) (a : Fin 3) (z : E3) : ℝ := ∑ b, fderiv ℝ (ka m g a b) z (ev b)

/-- The coefficient of the function itself in the new gradient. -/
def be (m g : E3 → E3) (a : Fin 3) (z : E3) : ℝ := jac m z * dv m g a (m z)

/-- `al` is smooth. -/
theorem contDiff_al (hm : IsMotion U m) (a b : Fin 3) : ContDiff ℝ ∞ (al m a b) :=
  (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp
    ((hm.smooth.fderiv_right (by simp)).clm_apply contDiff_const)

/-- `ka` is smooth. -/
theorem contDiff_ka (hm : IsMotion U m) (hg : IsMotion U g) (a b : Fin 3) :
    ContDiff ℝ ∞ (ka m g a b) :=
  ((contDiff_al hm a b).comp hg.smooth).mul (contDiff_jac hg)

/-- `dv` is continuous. -/
theorem continuous_dv (hm : IsMotion U m) (hg : IsMotion U g) (a : Fin 3) :
    Continuous (dv m g a) :=
  continuous_finsetSum _ fun b _ =>
    ((contDiff_ka hm hg a b).continuous_fderiv (by simp)).clm_apply continuous_const

/-- `be` is continuous. -/
theorem continuous_be (hm : IsMotion U m) (hg : IsMotion U g) (a : Fin 3) :
    Continuous (be m g a) :=
  (contDiff_jac hm).continuous.mul ((continuous_dv hm hg a).comp hm.smooth.continuous)

/-- Outside the closure of `U` a motion has the identity as derivative. -/
theorem fderiv_off (hm : IsMotion U m) {z : E3} (hz : z ∉ closure U) :
    fderiv ℝ m z = ContinuousLinearMap.id ℝ E3 := by
  have h : m =ᶠ[𝓝 z] id := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy
    exact hm.off y fun h => hy (subset_closure h)
  rw [h.fderiv_eq, fderiv_id]

/-- Outside the closure of `U` the factor `jac` is one. -/
theorem jac_off (hm : IsMotion U m) {z : E3} (hz : z ∉ closure U) : jac m z = 1 := by
  have h5 : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  rw [jac, fderiv_off hm hz, h5, abs_one, Real.sqrt_one]

/-- `al` is constant outside the closure of `U`. -/
theorem al_off (hm : IsMotion U m) (a b : Fin 3) {z : E3} (hz : z ∉ closure U) :
    al m a b z = ev a b := by
  rw [al, fderiv_off hm hz, ContinuousLinearMap.id_apply]

/-- `be` vanishes outside the closure of `U`. -/
theorem be_off (hm : IsMotion U m) (hg : IsMotion U g) (a : Fin 3) {z : E3}
    (hz : z ∉ closure U) : be m g a z = 0 := by
  have hmz : m z = z := hm.off z fun h => hz (subset_closure h)
  have hk : ∀ b, fderiv ℝ (ka m g a b) z = 0 := fun b => by
    have h : ka m g a b =ᶠ[𝓝 z] fun _ => ev a b := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy
      have hgy : g y = y := hg.off y fun h => hy (subset_closure h)
      rw [ka, hgy, jac_off hg hy, mul_one, al_off hm a b hy]
    rw [h.fderiv_eq, fderiv_fun_const]
  simp [be, hmz, dv, hk]

/-- A continuous function that is constant outside a compact set is bounded. -/
theorem bdd_of_const_off {f : E3 → ℝ} (hf : Continuous f) {K : Set E3} (hK : IsCompact K) (c : ℝ)
    (h : ∀ z ∉ K, f z = c) : ∃ C, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C ‖c‖, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hC z hz).trans (le_max_left _ _)
  · rw [h z hz]; exact le_max_right _ _

/-- A bounded continuous multiplier keeps `L²`. -/
theorem memLp_bdd {c : Pos n → ℝ} (hc : Continuous c) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    {f : Pos n → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => (c x : ℂ) * f x) 2 volume := by
  refine hf.of_le_mul (c := C)
    ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The product of an `L²` function and a continuous function of compact support. -/
theorem integrable_l2_cc {f φ : Pos n → ℂ} (hf : MemLp f 2 volume) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun x => f x * φ x) volume :=
  hf.integrable_mul (hφ.memLp_of_hasCompactSupport (p := 2) hs)

/-- The product of the factors `jac g` of all electrons but `j`. -/
def pe (g : E3 → E3) (j : Fin n) (y : Pos n) : ℝ := ∏ i ∈ Finset.univ.erase j, jac g (y i)

/-- The multiplier of the test function. -/
def cf (m g : E3 → E3) (j : Fin n) (a b : Fin 3) (y : Pos n) : ℝ := ka m g a b (y j) * pe g j y

/-- `pe` is smooth. -/
theorem contDiff_pe (hg : IsMotion U g) (j : Fin n) : ContDiff ℝ ∞ (pe g j) :=
  contDiff_prod fun i _ => (contDiff_jac hg).comp (contDiff_apply ℝ (fun _ : Fin n => E3) i)

/-- `cf` is smooth. -/
theorem contDiff_cf (hm : IsMotion U m) (hg : IsMotion U g) (j : Fin n) (a b : Fin 3) :
    ContDiff ℝ ∞ (cf m g j a b) :=
  ((contDiff_ka hm hg a b).comp (contDiff_apply ℝ (fun _ : Fin n => E3) j)).mul (contDiff_pe hg j)

/-- The derivative of `cf` in the variable of electron `j`. -/
theorem fderiv_cf (hm : IsMotion U m) (hg : IsMotion U g) (j : Fin n) (a b : Fin 3) (y : Pos n) :
    fderiv ℝ (cf m g j a b) y (Pi.single j (ev b))
      = fderiv ℝ (ka m g a b) (y j) (ev b) * pe g j y := by
  have h1 : HasFDerivAt (fun y : Pos n => ka m g a b (y j))
      ((fderiv ℝ (ka m g a b) (y j)).comp (ContinuousLinearMap.proj j)) y := by
    have h0 : HasFDerivAt (ka m g a b) (fderiv ℝ (ka m g a b) (y j)) (y j) :=
      ((contDiff_ka hm hg a b).differentiable (by simp) (y j)).hasFDerivAt
    exact h0.comp y (hasFDerivAt_apply (𝕜 := ℝ) j y)
  have h2 : HasFDerivAt (pe g j) (∑ i ∈ Finset.univ.erase j,
      (∏ k ∈ (Finset.univ.erase j).erase i, jac g (y k)) •
        (fderiv ℝ (jac g) (y i)).comp (ContinuousLinearMap.proj i)) y :=
    HasFDerivAt.finsetProd fun i _ => by
      have h0 : HasFDerivAt (jac g) (fderiv ℝ (jac g) (y i)) (y i) :=
        ((contDiff_jac hg).differentiable (by simp) (y i)).hasFDerivAt
      exact h0.comp y (hasFDerivAt_apply (𝕜 := ℝ) i y)
  have h3 : HasFDerivAt (cf m g j a b) _ y := h1.mul h2
  have h4 : (∑ i ∈ Finset.univ.erase j, (∏ k ∈ (Finset.univ.erase j).erase i, jac g (y k)) •
      (fderiv ℝ (jac g) (y i)).comp (ContinuousLinearMap.proj i)) (Pi.single j (ev b)) = 0 := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [Pi.single_eq_of_ne hij]
  rw [h3.fderiv, add_apply, smul_apply, smul_apply, h4]
  simp [mul_comm]

/-- `jac` of the inverse at the image point. -/
theorem jac_inv (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (z : E3) :
    jac g (m z) = (jac m z)⁻¹ := by
  have h1 := jac_mul_jac hm hg h (m z)
  rw [left_of_right hm h] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- `pe g j` at the image point, times `pj m`. -/
theorem pj_mul_pe (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (j : Fin n)
    (x : Pos n) : pj m x * pe g j (pm m x) = jac m (x j) := by
  have h1 : pe g j (pm m x) = (∏ i ∈ Finset.univ.erase j, jac m (x i))⁻¹ := by
    rw [pe, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => jac_inv hm hg h _
  have h2 : pj m x = jac m (x j) * ∏ i ∈ Finset.univ.erase j, jac m (x i) :=
    (Finset.mul_prod_erase _ (fun i => jac m (x i)) (Finset.mem_univ j)).symm
  have h3 : (∏ i ∈ Finset.univ.erase j, jac m (x i)) ≠ 0 :=
    (Finset.prod_pos fun i _ => jac_pos hm (x i)).ne'
  rw [h1, h2, mul_assoc, mul_inv_cancel₀ h3, mul_one]

/-- The multiplier after the change of variables. -/
theorem pj_cf (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (j : Fin n)
    (a b : Fin 3) (x : Pos n) : pj m x ^ 2 * cf m g j a b (pm m x) = pj m x * al m a b (x j) := by
  have h1 : cf m g j a b (pm m x) = al m a b (x j) * (jac m (x j))⁻¹ * pe g j (pm m x) := by
    rw [cf, ka]
    change al m a b (g (m (x j))) * jac g (m (x j)) * _ = _
    rw [left_of_right hm h, jac_inv hm hg h]
  have h2 := pj_mul_pe hm hg h j x
  have h3 : jac m (x j) ≠ 0 := (jac_pos hm (x j)).ne'
  calc pj m x ^ 2 * cf m g j a b (pm m x)
      = pj m x * al m a b (x j) * ((jac m (x j))⁻¹ * (pj m x * pe g j (pm m x))) := by
        rw [h1]; ring
    _ = pj m x * al m a b (x j) := by rw [h2, inv_mul_cancel₀ h3, mul_one]

/-- The divergence of the multiplier after the change of variables. -/
theorem pj_dv (hm : IsMotion U m) (hg : IsMotion U g) (h : ∀ x, m (g x) = x) (j : Fin n)
    (a : Fin 3) (x : Pos n) :
    pj m x ^ 2 * (dv m g a (m (x j)) * pe g j (pm m x)) = pj m x * be m g a (x j) := by
  have h2 := pj_mul_pe hm hg h j x
  calc pj m x ^ 2 * (dv m g a (m (x j)) * pe g j (pm m x))
      = pj m x * (dv m g a (m (x j)) * (pj m x * pe g j (pm m x))) := by ring
    _ = pj m x * be m g a (x j) := by rw [h2, be, mul_comm (jac m (x j))]

/-- The chain rule for the test function. -/
theorem partialDeriv_comp (hm : IsMotion U m) (ψ : Pos n → ℂ) (hψ : Differentiable ℝ ψ)
    (j : Fin n) (a : Fin 3) (x : Pos n) :
    partialDeriv (fun x => ψ (pm m x)) j a x
      = ∑ b, (al m a b (x j) : ℂ) * partialDeriv ψ j b (pm m x) := by
  have h1 : HasFDerivAt (fun x => ψ (pm m x)) ((fderiv ℝ ψ (pm m x)).comp (dpm m x)) x :=
    (hψ (pm m x)).hasFDerivAt.comp x (hasFDerivAt_pm hm x)
  have h2 : dpm m x (Pi.single j (ev a))
      = ∑ b, al m a b (x j) • (Pi.single j (ev b) : Pos n) := by
    have h3 : dpm m x (Pi.single j (ev a)) = Pi.single j (fderiv ℝ m (x j) (ev a)) := by
      funext i
      change fderiv ℝ m (x i) ((Pi.single j (ev a) : Pos n) i) = _
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    have h4 : fderiv ℝ m (x j) (ev a) = ∑ b, al m a b (x j) • ev b := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (fderiv ℝ m (x j) (ev a))]
      simp [al, ev]
    have h5 : ∀ v : E3, (Pi.single j v : Pos n)
        = ContinuousLinearMap.single ℝ (fun _ : Fin n => E3) j v := fun _ => rfl
    rw [h3, h4, h5, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, h5]
  change fderiv ℝ (fun x => ψ (pm m x)) x (Pi.single j (ev a)) = _
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, h2, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Complex.real_smul]
  rfl

/-- The product rule for the new test function. -/
theorem partialDeriv_cf (hm : IsMotion U m) (hg : IsMotion U g) (j : Fin n) (a b : Fin 3)
    (ψ : Pos n → ℂ) (hψ : Differentiable ℝ ψ) (y : Pos n) :
    partialDeriv (fun y => (cf m g j a b y : ℂ) * ψ y) j b y
      = (cf m g j a b y : ℂ) * partialDeriv ψ j b y
        + ((fderiv ℝ (ka m g a b) (y j) (ev b) * pe g j y : ℝ) : ℂ) * ψ y := by
  have h1 : HasFDerivAt (fun y => (cf m g j a b y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (cf m g j a b) y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y
      ((contDiff_cf hm hg j a b).differentiable (by simp) y).hasFDerivAt
  have h2 := h1.mul (hψ y).hasFDerivAt
  have h3 : fderiv ℝ (fun y => (cf m g j a b y : ℂ) * ψ y) y = _ := h2.fderiv
  change fderiv ℝ (fun y => (cf m g j a b y : ℂ) * ψ y) y (Pi.single j (ev b)) = _
  rw [h3, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, fderiv_cf hm hg]
  rw [Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul, mul_comm (ψ y)]
  rfl

/-- The new weak derivative. -/
def grd (m g : E3 → E3) (j : Fin n) (a : Fin 3) (f : Pos n → ℂ) (d : Fin 3 → Pos n → ℂ)
    (x : Pos n) : ℂ :=
  (∑ b, (al m a b (x j) : ℂ) * (((pj m x : ℝ) : ℂ) * d b (pm m x)))
    + (be m g a (x j) : ℂ) * (((pj m x : ℝ) : ℂ) * f (pm m x))

/-- The new weak derivative is square integrable. -/
theorem memLp_grd (hU : Bornology.IsBounded U) (hm : IsMotion U m) (hg : IsMotion U g)
    (j : Fin n) (a : Fin 3) {f : Pos n → ℂ} {d : Fin 3 → Pos n → ℂ} (hf : MemLp f 2 volume)
    (hd : ∀ b, MemLp (d b) 2 volume) : MemLp (grd m g j a f d) 2 volume := by
  have hK := hU.isCompact_closure
  refine (memLp_finsetSum _ fun b _ => ?_).add ?_
  · obtain ⟨C, hC⟩ := bdd_of_const_off (contDiff_al hm a b).continuous hK (ev a b)
      fun z hz => al_off hm a b hz
    exact memLp_bdd ((contDiff_al hm a b).continuous.comp (continuous_apply j))
      (fun x => hC (x j)) (memLp_pull hm (hd b))
  · obtain ⟨C, hC⟩ := bdd_of_const_off (continuous_be hm hg a) hK 0
      fun z hz => be_off hm hg a hz
    exact memLp_bdd ((continuous_be hm hg a).comp (continuous_apply j))
      (fun x => hC (x j)) (memLp_pull hm hf)

/-- The chain rule for weak derivatives under a motion. -/
theorem weak_pull (hm : IsMotion U m) (hg : IsMotion U g) (hr : ∀ x, m (g x) = x) (j : Fin n)
    (a : Fin 3) {f : Pos n → ℂ} {d : Fin 3 → Pos n → ℂ} (hf : MemLp f 2 volume)
    (hd : ∀ b, MemLp (d b) 2 volume) (hw : ∀ b, HasWeakPartial f (d b) j b) :
    HasWeakPartial (fun x => ((pj m x : ℝ) : ℂ) * f (pm m x)) (grd m g j a f d) j a := by
  intro φ hφ
  let h : Pos n ≃ₜ Pos n :=
    { toFun := pm g
      invFun := pm m
      left_inv := fun x => funext fun i => hr (x i)
      right_inv := fun x => funext fun i => left_of_right hm hr (x i)
      continuous_toFun := continuous_pm hg
      continuous_invFun := continuous_pm hm }
  set ψ : Pos n → ℂ := fun y => φ (pm g y) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    hφ.1.comp (contDiff_pi.2 fun i => hg.smooth.comp (contDiff_apply ℝ (fun _ : Fin n => E3) i))
  have hψc : HasCompactSupport ψ := hφ.2.comp_homeomorph h
  have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hφψ : ∀ x, ψ (pm m x) = φ x := fun x => by
    have : pm g (pm m x) = x := funext fun i => left_of_right hm hr (x i)
    simp only [hψ, this]
  have hpd : ∀ b, Continuous (partialDeriv ψ j b) := fun b =>
    (hψs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpc : ∀ b, HasCompactSupport (partialDeriv ψ j b) := fun b => hψc.fderiv_apply ℝ _
  have hcf : ∀ b, Continuous fun y => (cf m g j a b y : ℂ) := fun b =>
    Complex.continuous_ofReal.comp (contDiff_cf hm hg j a b).continuous
  have hdc : ∀ b, Continuous fun y : Pos n =>
      ((fderiv ℝ (ka m g a b) (y j) (ev b) * pe g j y : ℝ) : ℂ) := fun b =>
    Complex.continuous_ofReal.comp
      (((((contDiff_ka hm hg a b).continuous_fderiv (by simp)).comp
        (continuous_apply j)).clm_apply continuous_const).mul (contDiff_pe hg j).continuous)
  -- the three integrands after the change of variables
  set A : Fin 3 → Pos n → ℂ := fun b y =>
    f y * ((cf m g j a b y : ℂ) * partialDeriv ψ j b y) with hA
  set B : Fin 3 → Pos n → ℂ := fun b y => d b y * ((cf m g j a b y : ℂ) * ψ y) with hB
  set C : Fin 3 → Pos n → ℂ := fun b y =>
    f y * (((fderiv ℝ (ka m g a b) (y j) (ev b) * pe g j y : ℝ) : ℂ) * ψ y) with hC
  have iA : ∀ b, Integrable (A b) volume := fun b =>
    integrable_l2_cc hf ((hcf b).mul (hpd b)) ((hpc b).mul_left)
  have iB : ∀ b, Integrable (B b) volume := fun b =>
    integrable_l2_cc (hd b) ((hcf b).mul hψs.continuous) (hψc.mul_left)
  have iC : ∀ b, Integrable (C b) volume := fun b =>
    integrable_l2_cc hf ((hdc b).mul hψs.continuous) (hψc.mul_left)
  have key : ∀ b, ∫ y, A b y = -(∫ y, B b y) - ∫ y, C b y := by
    intro b
    have htest : IsTestFunction fun y => (cf m g j a b y : ℂ) * ψ y :=
      ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_cf hm hg j a b)).mul hψs, hψc.mul_left⟩
    have h1 := hw b _ htest
    have h2 : ∫ y, f y * partialDeriv (fun y => (cf m g j a b y : ℂ) * ψ y) j b y
        = (∫ y, A b y) + ∫ y, C b y := by
      rw [← integral_add (iA b) (iC b)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [partialDeriv_cf hm hg j a b ψ hψd, hA, hC, mul_add]
    rw [h2] at h1
    exact eq_sub_of_add_eq h1
  have cov : ∀ K : Pos n → ℂ, Integrable K volume →
      ∫ x, pj m x ^ 2 • K (pm m x) = ∫ y, K y := fun K hK =>
    integral_pm hm K hK.aestronglyMeasurable
  have icov : ∀ K : Pos n → ℂ, Integrable K volume →
      Integrable (fun x => pj m x ^ 2 • K (pm m x)) volume := fun K hK => by
    have h2 : Integrable (fun x => K (pm m x)) (nu m n) :=
      (mp_pm hm).integrable_comp_of_integrable hK
    rw [nu, integrable_withDensity_iff_integrable_smul' (meas_dens hm)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h2
  -- the left side
  have hL : ∫ x, ((pj m x : ℝ) : ℂ) * f (pm m x) * partialDeriv φ j a x
      = ∑ b, ∫ y, A b y := by
    have e : ∀ x, ((pj m x : ℝ) : ℂ) * f (pm m x) * partialDeriv φ j a x
        = ∑ b, pj m x ^ 2 • A b (pm m x) := by
      intro x
      have hfun : φ = fun x => ψ (pm m x) := funext fun x => (hφψ x).symm
      conv_lhs => rw [hfun, partialDeriv_comp hm ψ hψd]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) (pj_cf hm hg hr j a b x)
      push_cast at h1
      simp only [hA, Complex.real_smul]
      push_cast
      linear_combination (-(f (pm m x)) * partialDeriv ψ j b (pm m x)) * h1
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_finsetSum _ fun b _ => icov _ (iA b)]
    exact Finset.sum_congr rfl fun b _ => cov _ (iA b)
  -- the right side
  have hR : ∫ x, grd m g j a f d x * φ x = ∑ b, ((∫ y, B b y) + ∫ y, C b y) := by
    have e : ∀ x, grd m g j a f d x * φ x
        = ∑ b, pj m x ^ 2 • (B b (pm m x) + C b (pm m x)) := by
      intro x
      have h2 : ∑ b, ((fderiv ℝ (ka m g a b) ((pm m x) j) (ev b) * pe g j (pm m x) : ℝ) : ℂ)
          = ((dv m g a (m (x j)) * pe g j (pm m x) : ℝ) : ℂ) := by
        rw [dv, Finset.sum_mul, Complex.ofReal_sum]
        rfl
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) (pj_dv hm hg hr j a x)
      simp only [Complex.ofReal_mul (pj m x ^ 2), Complex.ofReal_mul (pj m x)] at h3
      rw [← h2] at h3
      push_cast at h3
      have h4 : ∀ b, ((pj m x : ℝ) : ℂ) ^ 2 * (cf m g j a b (pm m x) : ℂ)
          = ((pj m x : ℝ) : ℂ) * (al m a b (x j) : ℂ) := fun b => by
        exact_mod_cast pj_cf hm hg hr j a b x
      simp only [hB, hC, Complex.real_smul, hφψ, Complex.ofReal_pow, Complex.ofReal_mul,
        smul_add, Finset.sum_add_distrib]
      rw [grd, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        linear_combination (-(d b (pm m x)) * φ x) * h4 b
      · have h5 : ∑ b, ((pj m x : ℝ) : ℂ) ^ 2 * (f (pm m x) *
              ((fderiv ℝ (ka m g a b) ((pm m x) j) (ev b) : ℂ) * (pe g j (pm m x) : ℂ) * φ x))
            = (((pj m x : ℝ) : ℂ) ^ 2 * ∑ b,
                (fderiv ℝ (ka m g a b) ((pm m x) j) (ev b) : ℂ) * (pe g j (pm m x) : ℂ))
              * (f (pm m x) * φ x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h5, h3]
        ring
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_finsetSum _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← integral_add (iB b) (iC b)]
      exact cov (fun y => B b y + C b y) ((iB b).add (iC b))
    · exact icov (fun y => B b y + C b y) ((iB b).add (iC b))
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [key b, neg_add, sub_eq_add_neg]

/-- The pullback of a state of `H¹` is in `H¹`. -/
theorem moved_h1' (hU : Bornology.IsBounded U) (hm : IsMotion U m) (Φ : H1State n) :
    ∃ Φ' : H1State n, Φ'.toL2 = moved m Φ.toL2 := by
  obtain ⟨g, hg, -, hr⟩ := motion_inv hm
  have hG : ∀ (j : Fin n) (a : Fin 3) (s : Spin n),
      MemLp (grd m g j a (Φ.ψ s) fun b => Φ.grad j b s) 2 volume := fun j a s =>
    memLp_grd hU hm hg j a (Φ.ψ_memLp s) fun b => Φ.grad_memLp j b s
  have hfst : ∀ s, ∀ᵐ x, wf (moved m Φ.toL2) s x = ((pj m x : ℝ) : ℂ) * Φ.ψ s (pm m x) := by
    intro s
    have h : ∀ᵐ x : Pos n, wf Φ.toL2 s (pm m x) = Φ.ψ s (pm m x) :=
      (qmp_pm hm).ae (Φ.coeFn_toL2 s)
    filter_upwards [moved_ae hm Φ.toL2 s, h] with x h1 h2
    rw [h1, h2]
  let u : FormSpace n :=
    ⟨WithLp.toLp 2 (moved m Φ.toL2, WithLp.toLp 2 fun p =>
        WithLp.toLp 2 fun s => (hG p.1 p.2 s).toLp _),
      (moved m Φ.toL2).2, fun j a s =>
        (weak_pull hm hg hr j a (Φ.ψ_memLp s) (fun b => Φ.grad_memLp j b s)
          (fun b => Φ.weak j b s)).congr_ae (EventuallyEq.symm (hfst s))
          (hG j a s).coeFn_toLp.symm⟩
  obtain ⟨Φ', h⟩ := D69N.FormSpace.exists_state u
  refine ⟨Φ', ?_⟩
  rw [← Φ'.formIncl_toForm, h]
  rfl

end Results.Wall.MovedAux

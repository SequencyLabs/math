import Results.Wall.MovedKin.Chain

/-! Package A34: the derivative of `t ↦ T_t Φ` in `L²` for `Φ ∈ H¹`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BoundedContinuousFunction ENNReal
open D69N (E3 Pos Spin Molecule H1State FormSpace L2Spin AntisymL2 partialDeriv IsTestFunction)
open Results.Wall.MovedAux (ev pm pj memLp_pull integral_pm)

noncomputable section

namespace Results.Wall.MovedKinAux

variable {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} {n : ℕ} {t : ℝ}

/-! ### The pullback on `L²` -/

/-- `√det` of all electrons. -/
def pP (w : E3 → ℝ) (e : E3) (t : ℝ) (x : Pos n) : ℝ := ∏ i, Real.sqrt (1 + t * de w e (x i))

/-- `T_t f` as a function. -/
def fm (w : E3 → ℝ) (e : E3) (t : ℝ) (f : Pos n → ℂ) (x : Pos n) : ℂ :=
  (pP w e t x : ℂ) * f (pm (push w e t) x)

/-- The product of the factors `jac` as a product of square roots. -/
theorem pj_push (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (x : Pos n) :
    pj (push w e t) x = pP w e t x :=
  Finset.prod_congr rfl fun i _ => jac_push h ht (x i)

/-- `T_t` keeps `L²`. -/
theorem memLp_fm (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) {f : Pos n → ℂ}
    (hf : MemLp f 2 volume) : MemLp (fm w e t f) 2 volume := by
  refine (memLp_pull (motion h ht) hf).ae_eq (Eventually.of_forall fun x => ?_)
  simp only [fm, pj_push h ht]

open Classical in
/-- `T_t` on `L²`. -/
def tT (w : E3 → ℝ) (e : E3) (t : ℝ) (F : L2 n) : L2 n :=
  if h : MemLp (fm w e t F) 2 volume then h.toLp _ else 0

/-- `tT` as a function. -/
theorem coeFn_tT (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (F : L2 n) :
    (tT w e t F : Pos n → ℂ) =ᵐ[volume] fm w e t F := by
  have h1 := memLp_fm h ht (Lp.memLp F)
  rw [tT, dite_eq_left h1]
  exact h1.coeFn_toLp

/-- `T_t` respects equality almost everywhere. -/
theorem fm_congr (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) {f f' : Pos n → ℂ}
    (hf : f =ᵐ[volume] f') : fm w e t f =ᵐ[volume] fm w e t f' := by
  have h1 : ∀ᵐ x : Pos n, f (pm (push w e t) x) = f' (pm (push w e t) x) :=
    (MovedAux.qmp_pm (motion h ht)).ae hf
  filter_upwards [h1] with x hx
  rw [fm, fm, hx]

/-- `tT` of the class of a function. -/
theorem coeFn_tT_toLp (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) {f : Pos n → ℂ}
    (hf : MemLp f 2 volume) : (tT w e t (hf.toLp f) : Pos n → ℂ) =ᵐ[volume] fm w e t f :=
  (coeFn_tT h ht _).trans (fm_congr h ht hf.coeFn_toLp)

/-- `tT` is additive. -/
theorem tT_sub (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (F G : L2 n) :
    tT w e t F - tT w e t G = tT w e t (F - G) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (tT w e t F) (tT w e t G), coeFn_tT h ht F, coeFn_tT h ht G,
    coeFn_tT h ht (F - G), fm_congr h ht (Lp.coeFn_sub F G)] with x h1 h2 h3 h4 h5
  rw [h1, h4, h5, Pi.sub_apply, h2, h3]
  simp only [fm, Pi.sub_apply, mul_sub]

/-- `tT` is an isometry. -/
theorem norm_tT (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (F : L2 n) : ‖tT w e t F‖ = ‖F‖ := by
  have hm := motion h ht
  have key : ∀ G : L2 n, ‖G‖ ^ 2 = ∫ x, ‖(G : Pos n → ℂ) x‖ ^ 2 := fun G => by
    rw [← D69N.norm_toLp_sq (Lp.memLp G), Lp.toLp_coeFn]
  have h1 : ∫ x, ‖(tT w e t F : Pos n → ℂ) x‖ ^ 2 = ∫ y, ‖(F : Pos n → ℂ) y‖ ^ 2 := by
    have h2 : AEStronglyMeasurable (fun y => ‖(F : Pos n → ℂ) y‖ ^ 2) volume :=
      (Lp.aestronglyMeasurable F).norm.pow 2
    rw [← integral_pm hm _ h2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tT h ht F] with x hx
    rw [hx, fm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pj_push h ht,
      smul_eq_mul]
  rw [← key, ← key] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-! ### The generator on `L²` -/

/-- `∂_e √det / √det`. -/
def bD (h : IsPush U mol w e) (t : ℝ) (j : Fin n) : Pos n →ᵇ ℂ :=
  (1 / 2 : ℂ) • (bWe h j * bI h (t : ℂ) j)

/-- `Σ_j (w_j T_t (∂_{je} f) + δ_j T_t f)`. -/
def sS (h : IsPush U mol w e) (t : ℝ) (F : L2 n) (D : Fin n → L2 n) : L2 n :=
  ∑ j, (mulB (bW h j) (tT w e t (D j)) + mulB (bD h t j) (tT w e t F))

/-- The values of `bD`. -/
theorem bD_apply (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (j : Fin n) (x : Pos n) :
    bD h t j x = (1 / 2 : ℂ) * ((de w e (x j) : ℂ) * (1 + (t : ℂ) * (de w e (x j) : ℂ))⁻¹) := by
  change (1 / 2 : ℂ) * ((de w e (x j) : ℂ) * bI h (t : ℂ) j x) = _
  rw [bI_apply h (norm_le_of_quarter ht)]

/-- `sS` as a function. -/
theorem coeFn_sS (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (F : L2 n) (D : Fin n → L2 n) :
    (sS h t F D : Pos n → ℂ) =ᵐ[volume] fun x => ∑ j, ((w (x j) : ℂ) * fm w e t (D j) x
      + bD h t j x * fm w e t F x) := by
  have h1 : ∀ j, ((mulB (bW h j) (tT w e t (D j)) + mulB (bD h t j) (tT w e t F) : L2 n)
      : Pos n → ℂ) =ᵐ[volume]
      fun x => (w (x j) : ℂ) * fm w e t (D j) x + bD h t j x * fm w e t F x := by
    intro j
    filter_upwards [Lp.coeFn_add (mulB (bW h j) (tT w e t (D j))) (mulB (bD h t j) (tT w e t F)),
      coeFn_mulB (bW h j) (tT w e t (D j)), coeFn_mulB (bD h t j) (tT w e t F),
      coeFn_tT h ht (D j), coeFn_tT h ht F] with x a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, a4, a5]
    rfl
  have h2 := eventually_all.2 h1
  filter_upwards [h2, Lp.coeFn_finsetSum Finset.univ fun j =>
    mulB (bW h j) (tT w e t (D j)) + mulB (bD h t j) (tT w e t F)] with x a1 a2
  rw [sS]
  rw [a2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => a1 j

/-- The bound of `sS`. -/
theorem sS_sub (h : IsPush U mol w e) (ht : |t| ≤ 1 / 4) (F G : L2 n) (D E : Fin n → L2 n) :
    ‖sS h t F D - sS h t G E‖ ≤ ∑ j, (‖D j - E j‖ + ‖F - G‖) := by
  rw [sS, sS, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [add_sub_add_comm, ← map_sub, ← map_sub, tT_sub h ht, tT_sub h ht]
  have h1 : ‖bW h j‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun x =>
    nr (abs_w h (x j))
  have h2 : ‖bD h t j‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun x => by
    rw [bD_apply h ht]
    have h3 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
    refine (nm h3 (nm (nr (abs_de h (x j)))
      (norm_den_inv h (norm_le_of_quarter ht) (x j)))).trans ?_
    norm_num
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_mulB _ _).trans ?_
    rw [norm_tT h ht]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · refine (norm_mulB _ _).trans ?_
    rw [norm_tT h ht]
    exact mul_le_of_le_one_left (norm_nonneg _) h2

/-! ### Test functions -/

/-- The derivative of `T_t φ (x)` in `t`. -/
def dF (w : E3 → ℝ) (e : E3) (φ : Pos n → ℂ) (t : ℝ) (x : Pos n) : ℂ :=
  ∑ j, ((w (x j) : ℂ) * fm w e t (fun y => ∑ a, (e a : ℂ) * partialDeriv φ j a y) x
    + (((de w e (x j) / (2 * (1 + t * de w e (x j))) : ℝ)) : ℂ) * fm w e t φ x)

/-- The pointwise derivative of `T_t φ`. -/
theorem hasDerivAt_fm (h : IsPush U mol w e) (ht : |t| < 1 / 4) {φ : Pos n → ℂ}
    (hφ : Differentiable ℝ φ) (x : Pos n) :
    HasDerivAt (fun τ => fm w e τ φ x) (dF w e φ t x) t := by
  have hD : ∀ i, 0 < 1 + t * de w e (x i) := fun i => den_pos h ht.le _
  have hs : ∀ i, Real.sqrt (1 + t * de w e (x i)) ≠ 0 := fun i => (Real.sqrt_pos.2 (hD i)).ne'
  have h1 : ∀ i, HasDerivAt (fun τ => Real.sqrt (1 + τ * de w e (x i)))
      (Real.sqrt (1 + t * de w e (x i)) * (de w e (x i) / (2 * (1 + t * de w e (x i))))) t := by
    intro i
    have h0 : HasDerivAt (fun τ => 1 + τ * de w e (x i)) (de w e (x i)) t := by
      simpa using ((hasDerivAt_id t).mul_const (de w e (x i))).const_add 1
    refine (h0.sqrt (hD i).ne').congr_deriv ?_
    have h2 := Real.sq_sqrt (hD i).le
    have h3 := hs i
    generalize Real.sqrt (1 + t * de w e (x i)) = r at h2 h3 ⊢
    rw [← h2]
    field_simp
  have hP : HasDerivAt (fun τ => pP w e τ x)
      (pP w e t x * ∑ i, de w e (x i) / (2 * (1 + t * de w e (x i)))) t := by
    have h2 := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h1 i
    refine h2.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← mul_assoc, pP,
      Finset.prod_erase_mul _ (fun k => Real.sqrt (1 + t * de w e (x k))) (Finset.mem_univ i)]
  set W : Pos n := fun i => w (x i) • e with hW
  have hM : HasDerivAt (fun τ => pm (push w e τ) x) W t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have h2 : HasDerivAt (fun τ => x i + (τ * w (x i)) • e) (w (x i) • e) t := by
      simpa using (((hasDerivAt_id t).mul_const (w (x i))).smul_const e).const_add (x i)
    exact h2
  have hφd : HasDerivAt (fun τ => φ (pm (push w e τ) x))
      (fderiv ℝ φ (pm (push w e t) x) W) t :=
    (hφ (pm (push w e t) x)).hasFDerivAt.comp_hasDerivAt t hM
  have hWs : W = ∑ i, ∑ a, (w (x i) * e a) • (Pi.single i (ev a) : Pos n) := by
    have he : ∑ a, e a • ev a = e := by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e]
      simp [ev]
    conv_lhs => rw [← Finset.univ_sum_single W]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : ∀ v : E3, (Pi.single i v : Pos n)
        = ContinuousLinearMap.single ℝ (fun _ : Fin n => E3) i v := fun _ => rfl
    simp only [h5, ← map_smul, ← map_sum]
    congr 1
    rw [hW]
    change w (x i) • e = _
    conv_lhs => rw [← he]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _)
  have hfd : fderiv ℝ φ (pm (push w e t) x) W
      = ∑ i, (w (x i) : ℂ) * ∑ a, (e a : ℂ) * partialDeriv φ i a (pm (push w e t) x) := by
    rw [hWs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    rfl
  have h6 := (hP.ofReal_comp).mul hφd
  refine h6.congr_deriv ?_
  rw [hfd, dF, Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fm]
    ring
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, mul_comm (∑ i, _), ← mul_assoc,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fm]
    ring

/-- A derivative in `L²` from a continuous pointwise derivative with a fixed compact support. -/
theorem hasDerivAt_L2 {X : Type*} [MeasureSpace X] [MetricSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (G : ℝ → Lp ℂ 2 (volume : Measure X)) (G' : Lp ℂ 2 (volume : Measure X))
    (F F' : ℝ → X → ℂ) {K : Set X} (hK : IsCompact K) {r t : ℝ} (ht : |t| < r)
    (hd : ∀ τ, |τ| < r → ∀ x, HasDerivAt (fun τ => F τ x) (F' τ x) τ)
    (hc : ContinuousOn (Function.uncurry F') (Set.Icc (-r) r ×ˢ K))
    (h0 : ∀ τ, |τ| < r → ∀ x ∉ K, F τ x = 0 ∧ F' τ x = 0)
    (hG : ∀ τ, |τ| < r → (G τ : X → ℂ) =ᵐ[volume] F τ) (hG' : (G' : X → ℂ) =ᵐ[volume] F' t) :
    HasDerivAt G G' t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKf : volume K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  set C : ℝ := volume.real K ^ (1 / (2 : ℝ≥0∞).toReal) with hC
  have hC0 : 0 ≤ C := Real.rpow_nonneg measureReal_nonneg _
  set ε := c / (C + 1) with hε
  have hε0 : 0 < ε := div_pos hc0 (by linarith)
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1 hu ε hε0
  have hρ : 0 < min δ (r - |t|) := lt_min hδ (by linarith)
  filter_upwards [Metric.ball_mem_nhds t hρ] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hτ
  have hsub : ∀ s ∈ Set.uIcc t τ, |s| < r ∧ |s - t| ≤ δ := by
    intro s hs
    have h1 : |s - t| ≤ |τ - t| := Set.abs_sub_left_of_mem_uIcc hs
    refine ⟨?_, by linarith [hτ.1]⟩
    have h2 := abs_sub_abs_le_abs_sub s t
    linarith [hτ.2]
  have hτr : |τ| < r := (hsub τ Set.right_mem_uIcc).1
  have key : ∀ x, ‖F τ x - F t x - (τ - t) • F' t x‖
      ≤ K.indicator (fun _ => ε * ‖τ - t‖) x := by
    intro x
    by_cases hx : x ∈ K
    swap
    · rw [Set.indicator_of_notMem hx, (h0 τ hτr x hx).1, (h0 t ht x hx).1, (h0 t ht x hx).2]
      simp
    rw [Set.indicator_of_mem hx]
    have h1 : ∀ s ∈ Set.uIcc t τ, HasDerivWithinAt (fun s => F s x - s • F' t x)
        (F' s x - F' t x) (Set.uIcc t τ) s := fun s hs => by
      have h2 := (hd s (hsub s hs).1 x).sub ((hasDerivAt_id s).smul_const (F' t x))
      rw [one_smul] at h2
      exact h2.hasDerivWithinAt
    have h3 : ∀ s ∈ Set.uIcc t τ, ‖F' s x - F' t x‖ ≤ ε := fun s hs => by
      have hmem : ∀ s, |s| < r → (s, x) ∈ Set.Icc (-r) r ×ˢ K := fun s hs =>
        ⟨⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩, hx⟩
      have h4 := huc (s, x) (hmem s (hsub s hs).1) (t, x) (hmem t ht) (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_le (hsub s hs).2 hδ.le)
      rwa [dist_eq_norm] at h4
    have h5 := (convex_uIcc t τ).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h3
      Set.left_mem_uIcc Set.right_mem_uIcc
    have h6 : F τ x - τ • F' t x - (F t x - t • F' t x) = F τ x - F t x - (τ - t) • F' t x := by
      rw [sub_smul]; abel
    rwa [h6] at h5
  have hle : ‖G τ - G t - (τ - t) • G'‖
      ≤ ‖indicatorConstLp 2 hKm hKf (ε * ‖τ - t‖)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (G τ - G t) ((τ - t) • G'), Lp.coeFn_sub (G τ) (G t),
      Lp.coeFn_smul (τ - t) G', hG τ hτr, hG t ht, hG',
      indicatorConstLp_coeFn (p := 2) (hs := hKm) (hμs := hKf) (c := ε * ‖τ - t‖)]
      with x a1 a2 a3 a4 a5 a6 a7
    rw [a1, Pi.sub_apply, a2, a3, Pi.sub_apply, Pi.smul_apply, a4, a5, a6, a7]
    refine (key x).trans (le_of_eq ?_)
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (show 0 ≤ ε * ‖τ - t‖ by positivity)]
    · rw [Set.indicator_of_notMem hx, norm_zero]
  refine hle.trans ?_
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, ← hC,
    Real.norm_of_nonneg (show 0 ≤ ε * ‖τ - t‖ by positivity)]
  have h7 : ε * C ≤ c := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc ε * ‖τ - t‖ * C = ε * C * ‖τ - t‖ := by ring
    _ ≤ c * ‖τ - t‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)

/-- The derivative in `L²` for test functions. -/
theorem deriv_test (h : IsPush U mol w e) (ht : |t| < 1 / 4) {φ : Pos n → ℂ}
    (hφ : IsTestFunction φ) (hf : MemLp φ 2 volume)
    (hdf : ∀ j : Fin n, MemLp (fun y => ∑ a, (e a : ℂ) * partialDeriv φ j a y) 2 volume) :
    HasDerivAt (fun τ => tT w e τ (hf.toLp φ)) (sS h t (hf.toLp φ) fun j => (hdf j).toLp _) t := by
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Pos n)
  set K : Set (Pos n) := Metric.closedBall 0 (R + 1) with hKd
  have hfar : ∀ (τ : ℝ), |τ| ≤ 1 / 4 → ∀ x ∉ K, pm (push w e τ) x ∉ tsupport φ := by
    intro τ hτ x hx hmem
    apply hx
    have h1 := hR hmem
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖x - pm (push w e τ) x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      change ‖x i - (x i + (τ * w (x i)) • e)‖ ≤ 1
      rw [sub_add_cancel_left, norm_neg, norm_smul, norm_mul, h.unit, mul_one, Real.norm_eq_abs]
      calc |τ| * ‖w (x i)‖ ≤ 1 / 4 * 1 :=
            mul_le_mul hτ (abs_w h _) (norm_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    rw [hKd, mem_closedBall_zero_iff]
    calc ‖x‖ ≤ ‖x - pm (push w e τ) x‖ + ‖pm (push w e τ) x‖ := norm_le_norm_sub_add _ _
      _ ≤ R + 1 := by linarith
  have hpd : ∀ (j : Fin n) (a : Fin 3), Continuous (partialDeriv φ j a) := fun j a =>
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine hasDerivAt_L2 (fun τ => tT w e τ (hf.toLp φ)) _ (fun τ => fm w e τ φ) (dF w e φ)
    (K := K) (isCompact_closedBall _ _) ht (fun τ hτ x => hasDerivAt_fm h hτ hφd x) ?_ ?_
    (fun τ hτ => coeFn_tT_toLp h hτ.le hf) ?_
  · have hde := (contDiff_de h).continuous
    have hw := h.smooth.continuous
    have hM : Continuous fun p : ℝ × Pos n => pm (push w e p.1) p.2 := by
      refine continuous_pi fun i => ?_
      change Continuous fun p : ℝ × Pos n => p.2 i + (p.1 * w (p.2 i)) • e
      fun_prop
    have hfm : ∀ g : Pos n → ℂ, Continuous g →
        Continuous fun p : ℝ × Pos n => fm w e p.1 g p.2 := by
      intro g hg
      unfold fm pP
      refine (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => ?_)).mul
        (hg.comp hM)
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.mul
        (hde.comp ((continuous_apply i).comp continuous_snd))))
    unfold Function.uncurry dF
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.add ?_ ?_
    · have hwj : Continuous fun p : ℝ × Pos n => (w (p.2 j) : ℂ) := by fun_prop
      refine Continuous.continuousOn (Continuous.mul hwj (hfm _ ?_))
      exact continuous_finsetSum _ fun a _ => continuous_const.mul (hpd j a)
    · have hdj : Continuous fun p : ℝ × Pos n => de w e (p.2 j) :=
        hde.comp ((continuous_apply j).comp continuous_snd)
      have hden : Continuous fun p : ℝ × Pos n => 2 * (1 + p.1 * de w e (p.2 j)) :=
        continuous_const.mul (continuous_const.add (continuous_fst.mul hdj))
      refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
        (hfm _ hφ.1.continuous).continuousOn
      refine ContinuousOn.div hdj.continuousOn hden.continuousOn fun p hp => ?_
      have h1 : |p.1| ≤ 1 / 4 := abs_le.2 hp.1
      exact mul_ne_zero two_ne_zero (den_pos h h1 _).ne'
  · intro τ hτ x hx
    have h1 := hfar τ hτ.le x hx
    have h2 : φ (pm (push w e τ) x) = 0 := image_eq_zero_of_notMem_tsupport h1
    have h3 : ∀ (j : Fin n) (a : Fin 3), partialDeriv φ j a (pm (push w e τ) x) = 0 := by
      intro j a
      rw [partialDeriv, fderiv_of_notMem_tsupport ℝ h1, zero_apply]
    refine ⟨by rw [fm, h2, mul_zero], ?_⟩
    rw [dF]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [fm, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
  · refine (coeFn_sS h ht.le _ _).trans ?_
    have h1 := eventually_all.2 fun j => fm_congr h ht.le (hdf j).coeFn_toLp
    filter_upwards [h1, fm_congr h ht.le hf.coeFn_toLp] with x a1 a2
    rw [dF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [a1 j, a2, bD_apply h ht.le]
    congr 2
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-! ### All of `H¹` -/

/-- `∂_{je} Φ(·, s)`. -/
def dPhi (e : E3) (Φ : H1State n) (j : Fin n) (s : Spin n) (x : Pos n) : ℂ :=
  ∑ a, (e a : ℂ) * Φ.grad j a s x

/-- `∂_{je} Φ` is square integrable. -/
theorem memLp_dPhi (Φ : H1State n) (j : Fin n) (s : Spin n) : MemLp (dPhi e Φ j s) 2 volume :=
  memLp_finsetSum _ fun a _ => (Φ.grad_memLp j a s).const_mul _

/-- The derivative in `L²` for a state of `H¹`. -/
theorem deriv_state (h : IsPush U mol w e) (ht : |t| < 1 / 4) (Φ : H1State n) (s : Spin n) :
    HasDerivAt (fun τ => tT w e τ ((Φ.ψ_memLp s).toLp (Φ.ψ s)))
      (sS h t ((Φ.ψ_memLp s).toLp (Φ.ψ s)) fun j => (memLp_dPhi (e := e) Φ j s).toLp _) t := by
  obtain ⟨ψ, hψ, -, hv, hg⟩ := D69N.exists_core_approx_eLpNorm Φ
  have hf : ∀ k, MemLp (ψ k s) 2 volume := fun k =>
    (hψ k s).1.continuous.memLp_of_hasCompactSupport (hψ k s).2
  have hdf : ∀ (k : ℕ) (j : Fin n),
      MemLp (fun y => ∑ a, (e a : ℂ) * partialDeriv (ψ k s) j a y) 2 volume := fun k j =>
    memLp_finsetSum _ fun a _ => (((hψ k s).1.continuous_fderiv (by simp)).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport ((hψ k s).2.fderiv_apply ℝ _)).const_mul _
  have hF : Tendsto (fun k => (hf k).toLp (ψ k s)) atTop (𝓝 ((Φ.ψ_memLp s).toLp (Φ.ψ s))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => ψ k s) hf (Φ.ψ s) (Φ.ψ_memLp s)).2 (hv s)
  have hD : ∀ j, Tendsto (fun k => (hdf k j).toLp _) atTop
      (𝓝 ((memLp_dPhi (e := e) Φ j s).toLp _)) := by
    intro j
    have h1 : ∀ a, Tendsto (fun k => (((hψ k s).1.continuous_fderiv (by simp)).clm_apply
        continuous_const |>.memLp_of_hasCompactSupport (μ := volume) (p := 2)
          ((hψ k s).2.fderiv_apply ℝ (Pi.single j (EuclideanSpace.single a (1 : ℝ))))).toLp
            (partialDeriv (ψ k s) j a)) atTop
        (𝓝 ((Φ.grad_memLp j a s).toLp (Φ.grad j a s))) := fun a =>
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => partialDeriv (ψ k s) j a) _ _
        (Φ.grad_memLp j a s)).2 (hg j a s)
    have h2 := tendsto_finsetSum Finset.univ fun a _ => (h1 a).const_smul (e a : ℂ)
    have e1 : ∀ (f : Fin 3 → Pos n → ℂ) (hf : ∀ a, MemLp (f a) 2 volume)
        (hs : MemLp (fun y => ∑ a, (e a : ℂ) * f a y) 2 volume),
        hs.toLp _ = ∑ a, (e a : ℂ) • (hf a).toLp (f a) := by
      intro f hf hs
      refine Lp.ext (hs.coeFn_toLp.trans ?_)
      have h3 := eventually_all.2 fun a => (Lp.coeFn_smul (e a : ℂ) ((hf a).toLp (f a)))
      have h4 := eventually_all.2 fun a => (hf a).coeFn_toLp
      filter_upwards [h3, h4, Lp.coeFn_finsetSum Finset.univ fun a => (e a : ℂ) • (hf a).toLp (f a)]
        with x a1 a2 a3
      rw [a3, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [a1 a, Pi.smul_apply, a2 a, smul_eq_mul]
    refine (h2.congr fun k => (e1 _ _ (hdf k j)).symm).trans (le_of_eq (congrArg _ ?_))
    exact (e1 _ (fun a => Φ.grad_memLp j a s) (memLp_dPhi Φ j s)).symm
  have hsum : Tendsto (fun k => ∑ j, (‖(hdf k j).toLp _ - (memLp_dPhi (e := e) Φ j s).toLp _‖
      + ‖(hf k).toLp (ψ k s) - (Φ.ψ_memLp s).toLp (Φ.ψ s)‖)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hD j)).add (tendsto_iff_norm_sub_tendsto_zero.1 hF)
    simpa using h1
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Metric.ball (0 : ℝ) (1 / 4))
    (f := fun k τ => tT w e τ ((hf k).toLp (ψ k s)))
    (f' := fun k τ => sS h τ ((hf k).toLp (ψ k s)) fun j => (hdf k j).toLp _)
    (g := fun τ => tT w e τ ((Φ.ψ_memLp s).toLp (Φ.ψ s)))
    (g' := fun τ => sS h τ ((Φ.ψ_memLp s).toLp (Φ.ψ s)) fun j => (memLp_dPhi Φ j s).toLp _)
    Metric.isOpen_ball ?_ ?_ ?_ (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hsum.eventually_lt_const hε] with k hk τ hτ
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (sS_sub h hτ.le _ _ _ _) hk
  · refine Eventually.of_forall fun k τ hτ => ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ
    exact deriv_test h hτ (hψ k s) (hf k) (hdf k)
  · intro τ hτ
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hF
    refine h1.congr fun k => ?_
    rw [tT_sub h hτ.le, norm_tT h hτ.le]

end Results.Wall.MovedKinAux

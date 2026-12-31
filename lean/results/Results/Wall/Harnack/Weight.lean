import Results.Wall.Defs

/-! A radial weight on `ℝ³` and the derivative of weighted spherical averages. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.Harnack

/-- The radial profile. -/
def k (t : ℝ) : ℝ := expNegInvGlue (1 - t)

/-- The primitive of the profile which vanishes at `1`. -/
def g (t : ℝ) : ℝ := ∫ u in (1 : ℝ)..t, k u

/-- The radial weight, supported in the unit ball. -/
def w (z : E3) : ℝ := k (‖z‖ ^ 2)

/-- The radial potential of the weight: `∇χ = 2 w(z) z`. -/
def χ (z : E3) : ℝ := g (‖z‖ ^ 2)

/-- The total weight. -/
def Iw : ℝ := ∫ z, w z

/-- The closed unit ball. -/
abbrev B1 : Set E3 := Metric.closedBall 0 1

/-- The standard basis. -/
abbrev bs : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The profile is smooth. -/
theorem contDiff_k {n : ℕ∞} : ContDiff ℝ n k :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The profile is continuous. -/
theorem continuous_k : Continuous k := (contDiff_k (n := 0)).continuous

/-- The profile is nonnegative. -/
theorem k_nonneg (t : ℝ) : 0 ≤ k t := expNegInvGlue.nonneg _

/-- The profile vanishes beyond `1`. -/
theorem k_zero {t : ℝ} (h : 1 ≤ t) : k t = 0 := expNegInvGlue.zero_of_nonpos (by linarith)

/-- The profile is positive below `1`. -/
theorem k_pos {t : ℝ} (h : t < 1) : 0 < k t := expNegInvGlue.pos_of_pos (by linarith)

/-- The profile decreases. -/
theorem k_anti {s t : ℝ} (h : s ≤ t) : k t ≤ k s := expNegInvGlue.monotone (by linarith)

/-- The profile is at most `1` on nonnegative numbers. -/
theorem k_le_one {t : ℝ} (ht : 0 ≤ t) : k t ≤ 1 := by
  refine (k_anti ht).trans ?_
  have : k 0 = Real.exp (-1) := by
    simp [k, expNegInvGlue]
  rw [this]
  exact Real.exp_le_one_iff.2 (by norm_num)

/-- The weight is smooth. -/
theorem contDiff_w {n : ℕ∞} : ContDiff ℝ n w := contDiff_k.comp (contDiff_norm_sq ℝ)

/-- The weight is continuous. -/
theorem continuous_w : Continuous w := (contDiff_w (n := 0)).continuous

/-- The weight is nonnegative. -/
theorem w_nonneg (z : E3) : 0 ≤ w z := k_nonneg _

/-- The weight is at most `1`. -/
theorem w_le_one (z : E3) : w z ≤ 1 := k_le_one (by positivity)

/-- The weight vanishes outside the unit ball. -/
theorem w_zero {z : E3} (h : 1 ≤ ‖z‖) : w z = 0 := k_zero (by nlinarith)

/-- The weight is even. -/
theorem w_neg (z : E3) : w (-z) = w z := by simp [w]

/-- A vector outside `B1` has norm above `1`. -/
theorem one_lt_of_notMem {z : E3} (h : z ∉ B1) : 1 < ‖z‖ := by
  simpa [Metric.mem_closedBall, dist_zero_right] using h

/-- Membership in `B1`. -/
theorem mem_B1 {z : E3} : z ∈ B1 ↔ ‖z‖ ≤ 1 := by
  simp [Metric.mem_closedBall, dist_zero_right]

/-- The weight has compact support. -/
theorem hasCompactSupport_w : HasCompactSupport w :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1)
    fun _ h => w_zero (one_lt_of_notMem h).le

/-- The total weight is positive. -/
theorem Iw_pos : 0 < Iw :=
  continuous_w.integral_pos_of_hasCompactSupport_nonneg_ne_zero hasCompactSupport_w w_nonneg
    (x := 0) (ne_of_gt (by simpa [w] using k_pos zero_lt_one))

/-- The derivative of the primitive. -/
theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (k t) t :=
  (continuous_k.integral_hasStrictDerivAt 1 t).hasDerivAt

/-- The primitive is continuous. -/
theorem continuous_g : Continuous g :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_g t).continuousAt

/-- The primitive vanishes beyond `1`. -/
theorem g_zero {t : ℝ} (h : 1 ≤ t) : g t = 0 := by
  refine intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu => ?_)
  rw [Set.uIoc_of_le h] at hu
  exact k_zero hu.1.le

/-- The primitive is nonpositive. -/
theorem g_nonpos (t : ℝ) : g t ≤ 0 := by
  rcases le_total 1 t with h | h
  · exact (g_zero h).le
  · have : 0 ≤ ∫ u in t..(1 : ℝ), k u :=
      intervalIntegral.integral_nonneg h fun u _ => k_nonneg u
    rw [g, intervalIntegral.integral_symm]
    linarith

/-- The primitive is negative at `0`. -/
theorem g_zero_neg : g 0 < 0 := by
  have : 0 < ∫ u in (0 : ℝ)..1, k u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_k.intervalIntegrable _ _)
      (fun u hu => k_pos hu.2) zero_lt_one
  rw [g, intervalIntegral.integral_symm]
  linarith

/-- The potential is continuous. -/
theorem continuous_χ : Continuous χ := continuous_g.comp (continuous_norm.pow 2)

/-- The potential vanishes outside the unit ball. -/
theorem χ_zero {z : E3} (h : 1 ≤ ‖z‖) : χ z = 0 := g_zero (by nlinarith)

/-- The potential has compact support. -/
theorem hasCompactSupport_χ : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1)
    fun _ h => χ_zero (one_lt_of_notMem h).le

/-- The integral of the potential is negative. -/
theorem integral_χ_neg : ∫ z, χ z < 0 := by
  have : 0 < ∫ z, -χ z :=
    continuous_χ.neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hasCompactSupport_χ.neg
      (fun z => neg_nonneg.2 (g_nonpos _)) (x := 0)
      (by
        have h0 : χ 0 = g 0 := by simp [χ]
        simpa [h0] using g_zero_neg.ne)
  rw [integral_neg] at this
  linarith

/-- The derivative of the potential. -/
theorem hasFDerivAt_χ (z : E3) :
    HasFDerivAt χ (k (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
  (hasDerivAt_g _).comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt

/-- The partial derivatives of the potential. -/
theorem fderiv_χ (z : E3) (i : Fin 3) : fderiv ℝ χ z (bs i) = 2 * w z * z i := by
  rw [(hasFDerivAt_χ z).fderiv]
  have : inner ℝ z (bs i) = z i := by
    rw [real_inner_comm, ← bs.repr_apply_apply, EuclideanSpace.basisFun_repr]
  show k (‖z‖ ^ 2) * ((2 : ℕ) • inner ℝ z (bs i)) = _
  rw [this]
  simp only [w, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Differentiation of a weighted average of a `C¹` function. -/
theorem hasDerivAt_avg {H : E3 → ℝ} (hH : ContDiff ℝ 1 H) (c v : ℝ → E3)
    (hc : ∀ t, HasDerivAt c (v t) t) (hv : Continuous v) (ρ : ℝ → ℝ) (ρ' : ℝ → ℝ)
    (hρ : ∀ t, HasDerivAt ρ (ρ' t) t) (hρ' : Continuous ρ') (s : ℝ) :
    HasDerivAt (fun t => ∫ z, H (c t + ρ t • z) * w z)
      (∫ z, fderiv ℝ H (c s + ρ s • z) (v s + ρ' s • z) * w z) s := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun t => (hρ t).continuousAt
  have hHc : Continuous H := hH.continuous
  have hDc : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  let F' : ℝ → E3 → ℝ := fun t z => fderiv ℝ H (c t + ρ t • z) (v t + ρ' t • z) * w z
  have hF' : Continuous (Function.uncurry F') := by
    have h1 : Continuous fun p : ℝ × E3 => c p.1 + ρ p.1 • p.2 :=
      (hcc.comp continuous_fst).add ((hρc.comp continuous_fst).smul continuous_snd)
    have h2 : Continuous fun p : ℝ × E3 => v p.1 + ρ' p.1 • p.2 :=
      (hv.comp continuous_fst).add ((hρ'.comp continuous_fst).smul continuous_snd)
    exact ((hDc.comp h1).clm_apply h2).mul (continuous_w.comp continuous_snd)
  have hK := (isCompact_closedBall s 1).prod (isCompact_closedBall (0 : E3) 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have haff : ∀ t, Continuous fun z : E3 => c t + ρ t • z := fun t => by fun_prop
  have hint : ∀ t, Continuous fun z => H (c t + ρ t • z) * w z := fun t =>
    (hHc.comp (haff t)).mul continuous_w
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
    (bound := B1.indicator fun _ => C) (Metric.closedBall_mem_nhds s one_pos)
    (Eventually.of_forall fun t => (hint t).aestronglyMeasurable)
    ((hint s).integrable_of_hasCompactSupport hasCompactSupport_w.mul_left)
    (hF'.comp (Continuous.prodMk_right s)).aestronglyMeasurable
    (ae_of_all _ fun z t ht => ?_) ?_ (ae_of_all _ fun z t _ => ?_)).2
  · by_cases hz : z ∈ B1
    · rw [Set.indicator_of_mem hz]
      exact hC (t, z) ⟨ht, hz⟩
    · simp [F', Set.indicator_of_notMem hz, w_zero (one_lt_of_notMem hz).le]
  · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (isCompact_closedBall (0 : E3) 1).measure_lt_top.ne
  · have hd : HasDerivAt (fun t => c t + ρ t • z) (v t + ρ' t • z) t :=
      (hc t).add ((hρ t).smul_const z)
    exact (((hH.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hd).mul_const _

/-- The Laplacian through the second derivative in the standard basis. -/
theorem laplacian_eq_sum {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (y : E3) :
    Laplacian.laplacian H y = ∑ i, fderiv ℝ (fun x => fderiv ℝ H x (bs i)) y (bs i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H bs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ H) y :=
    ((hH.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) y
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The Laplacian of a `C²` function is continuous. -/
theorem continuous_laplacian {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) :
    Continuous (Laplacian.laplacian H) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H bs]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) ℝ
    ![bs i, bs i]).continuous.comp (hH.continuous_iteratedFDeriv le_rfl)

/-- Green's identity for the weighted average of a `C²` function. -/
theorem integral_radial {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (x : E3) (a : ℝ) :
    ∫ z, fderiv ℝ H (x + a • z) z * w z
      = -(a / 2) * ∫ z, Laplacian.laplacian H (x + a • z) * χ z := by
  have hD : ∀ i : Fin 3, ContDiff ℝ 1 fun y => fderiv ℝ H y (bs i) := fun i =>
    (hH.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have haff : Continuous fun z : E3 => x + a • z := by fun_prop
  set f : Fin 3 → E3 → ℝ := fun i z => fderiv ℝ H (x + a • z) (bs i) with hf
  have hg : ∀ z : E3, HasFDerivAt (fun z : E3 => x + a • z) (a • ContinuousLinearMap.id ℝ E3) z :=
    fun z => ((hasFDerivAt_id z).const_smul a).const_add x
  have hfd : ∀ i z, HasFDerivAt (f i)
      ((fderiv ℝ (fun y => fderiv ℝ H y (bs i)) (x + a • z)).comp
        (a • ContinuousLinearMap.id ℝ E3)) z := fun i z => by
    have h1 := (((hD i).differentiable one_ne_zero) (x + a • z)).hasFDerivAt
    exact h1.comp (f := fun z : E3 => x + a • z) z (hg z)
  have hfc : ∀ i, Continuous (f i) := fun i => (hD i).continuous.comp haff
  have hdf : ∀ i z, fderiv ℝ (f i) z (bs i)
      = a * fderiv ℝ (fun y => fderiv ℝ H y (bs i)) (x + a • z) (bs i) := fun i z => by
    rw [(hfd i z).fderiv]
    simp
  have hdfc : ∀ i, Continuous fun z => fderiv ℝ (f i) z (bs i) := fun i => by
    simp only [hdf]
    exact continuous_const.mul
      ((((hD i).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp haff)
  have hχc : ∀ i : Fin 3, Continuous fun z => fderiv ℝ χ z (bs i) := fun i => by
    simp only [fderiv_χ]
    exact (continuous_const.mul continuous_w).mul (PiLp.continuous_apply 2 _ i)
  have hχs : ∀ i : Fin 3, HasCompactSupport fun z => fderiv ℝ χ z (bs i) := fun i =>
    hasCompactSupport_χ.fderiv_apply ℝ (bs i)
  have ibp : ∀ i, ∫ z, f i z * fderiv ℝ χ z (bs i) = -∫ z, fderiv ℝ (f i) z (bs i) * χ z := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun z _ => (hfd i z).differentiableAt) (fun z _ => (hasFDerivAt_χ z).differentiableAt)
    · exact ((hdfc i).mul continuous_χ).integrable_of_hasCompactSupport
        hasCompactSupport_χ.mul_left
    · exact ((hfc i).mul (hχc i)).integrable_of_hasCompactSupport (hχs i).mul_left
    · exact ((hfc i).mul continuous_χ).integrable_of_hasCompactSupport
        hasCompactSupport_χ.mul_left
  have e1 : ∀ z, fderiv ℝ H (x + a • z) z * w z
      = ∑ i, (1 / 2 : ℝ) * (f i z * fderiv ℝ χ z (bs i)) := by
    intro z
    have hL : ∀ L : E3 →L[ℝ] ℝ, L z = ∑ i, z i * L (bs i) := fun L => by
      conv_lhs => rw [← bs.sum_repr z]
      rw [map_sum]
      simp only [map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_χ]
    ring
  have e2 : ∀ z, Laplacian.laplacian H (x + a • z) * χ z * a
      = ∑ i, fderiv ℝ (f i) z (bs i) * χ z := by
    intro z
    rw [laplacian_eq_sum hH, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdf]
    ring
  simp_rw [e1]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (((hfc i).mul (hχc i)).integrable_of_hasCompactSupport
      (hχs i).mul_left).const_mul _
  simp_rw [integral_const_mul, ibp]
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← integral_finsetSum]
  swap
  · exact fun i _ => ((hdfc i).mul continuous_χ).integrable_of_hasCompactSupport
      hasCompactSupport_χ.mul_left
  simp_rw [← e2]
  rw [integral_mul_const]
  ring

end Results.Wall.Harnack

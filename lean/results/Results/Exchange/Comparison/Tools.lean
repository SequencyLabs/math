import Results.Exchange.Comparison.Cutoff
import D69N.Route.Statements

/-! Package B3: elementary tools (`L²` pairings, real mollification, integration by parts). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Cmp

variable {n : ℕ}

/-- The unit vector of the coordinate `p.2` of electron `p.1`. -/
def bv (p : Fin n × Fin 3) : Pos n := Pi.single p.1 (EuclideanSpace.single p.2 (1 : ℝ))

/-- The pairing of `L²` functions is continuous in the first factor. -/
theorem tendsto_integral_mul_L2 {u : ℕ → Pos n → ℝ} {f h : Pos n → ℝ}
    (hu : ∀ m, MemLp (u m) 2 volume) (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (ht : Tendsto (fun m => eLpNorm (u m - f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, u m x * h x) atTop (𝓝 (∫ x, f x * h x)) := by
  have h1 : Tendsto (fun m => (hu m).toLp (u m)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hu _ hf).2 ht
  have h2 := (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hh.toLp h)) h1)
  have key : ∀ (g : Pos n → ℝ) (hg : MemLp g 2 volume),
      inner ℝ (hh.toLp h) (hg.toLp g) = ∫ x, g x * h x := fun g hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hg.coeFn_toLp] with x h3 h4
    rw [h3, h4]
    rfl
  rw [key f hf] at h2
  exact h2.congr fun m => key _ (hu m)

/-- A bounded measurable function that vanishes outside a compact set is in `L²`. -/
theorem memLp_of_bound_compact {K : Set (Pos n)} (hK : IsCompact K) {g : Pos n → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x ∈ K, |g x| ≤ M)
    (h0 : ∀ x ∉ K, g x = 0) : MemLp g 2 volume := by
  have h := memLp_indicator_const (μ := (volume : Measure (Pos n))) 2
    hK.measurableSet.nullMeasurableSet (|M|)
    (Or.inr hK.measure_lt_top.ne)
  refine h.mono hg (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact (hb x hx).trans (le_abs_self _)
  · rw [h0 x hx, norm_zero]
    exact norm_nonneg _

/-- The classical derivative of a locally Lipschitz function is bounded on compact sets. -/
theorem exists_fderiv_bound {Ω K : Set (Pos n)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {S : Pos n → ℝ} (hS : LocallyLipschitzOn Ω S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ v : Pos n, |fderiv ℝ S x v| ≤ L * ‖v‖ := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨L, hL⟩ := (hS.mono hsub).exists_lipschitzOnWith_of_compact (hK.cthickening)
  refine ⟨L, L.coe_nonneg, fun x hx v => ?_⟩
  have hnhds : Metric.cthickening δ K ∈ 𝓝 x := by
    refine mem_of_superset (Metric.ball_mem_nhds x hδ) fun y hy => ?_
    exact Metric.mem_cthickening_of_dist_le y x δ K hx (Metric.mem_ball.1 hy).le
  have h := norm_fderiv_le_of_lipschitzOn ℝ hnhds hL
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-! ## Integration by parts -/

/-- The integral of a derivative of a `C¹` function with compact support vanishes. -/
theorem integral_fderiv_zero {h : Pos n → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (v : Pos n) : ∫ x, fderiv ℝ h x v = 0 := by
  have h1 : Continuous fun x => fderiv ℝ h x v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => fderiv ℝ h x v :=
    h1.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have i2 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hc
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pos n)))
    (f := fun _ => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using i1) (by simpa using i2)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hh.differentiable one_ne_zero _)
  simpa using e

/-- A product with a factor supported in an open set where the other factor is continuous. -/
theorem continuous_mul_of_support {U : Set (Pos n)} (hU : IsOpen U) {g b : Pos n → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ U) (hb : ContinuousOn b U) :
    Continuous fun x => g x * b x := by
  refine continuous_of_tsupport fun x hx => ?_
  have hxU : x ∈ U := hs (tsupport_mul_subset_left hx)
  exact (hg.continuousAt).mul (hb.continuousAt (hU.mem_nhds hxU))

/-- `∫ ∂g ∂S = -∫ g ∂²S` for `g` supported where `S` is `C²`. -/
theorem ibp_one {U : Set (Pos n)} (hU : IsOpen U) {S g : Pos n → ℝ}
    (hS : ∀ x ∈ U, ContDiffAt ℝ 2 S x) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ U) (v : Pos n) :
    Integrable (fun x => fderiv ℝ g x v * fderiv ℝ S x v) ∧
    Integrable (fun x => g x * fderiv ℝ (fderiv ℝ S) x v v) ∧
    ∫ x, fderiv ℝ g x v * fderiv ℝ S x v = -∫ x, g x * fderiv ℝ (fderiv ℝ S) x v v := by
  have hS1 : ∀ x ∈ U, ContDiffAt ℝ 1 (fderiv ℝ S) x := fun x hx =>
    (hS x hx).fderiv_right (by norm_num)
  have hd1 : ContinuousOn (fun x => fderiv ℝ S x v) U := fun x hx =>
    ((hS1 x hx).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hd2 : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ S) x v v) U := fun x hx =>
    ((((hS1 x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast)
  have hgd : Continuous fun x => fderiv ℝ g x v :=
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => fderiv ℝ g x v * fderiv ℝ S x v :=
    (continuous_mul_of_support hU hgd ((tsupport_fderiv_apply_subset ℝ v).trans hs)
      hd1).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right
  have i2 : Integrable fun x => g x * fderiv ℝ (fderiv ℝ S) x v v :=
    (continuous_mul_of_support hU hg.continuous hs hd2).integrable_of_hasCompactSupport
      hc.mul_right
  refine ⟨i1, i2, ?_⟩
  set h : Pos n → ℝ := fun x => g x * fderiv ℝ S x v with hh
  have h0 : ∀ x ∉ tsupport g, h =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hh, hy]
  have hC : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport g
    · exact hg1.contDiffAt.mul ((hS1 x (hs hx)).clm_apply contDiffAt_const)
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 x hx)
  have hder : ∀ x, fderiv ℝ h x v
      = fderiv ℝ g x v * fderiv ℝ S x v + g x * fderiv ℝ (fderiv ℝ S) x v v := fun x => by
    by_cases hx : x ∈ tsupport g
    · have d1 : DifferentiableAt ℝ (fderiv ℝ S) x := (hS1 x (hs hx)).differentiableAt one_ne_zero
      have d2 : DifferentiableAt ℝ (fun x => fderiv ℝ S x v) x :=
        d1.clm_apply (differentiableAt_const v)
      have e : fderiv ℝ (fun x => fderiv ℝ S x v) x v = fderiv ℝ (fderiv ℝ S) x v v := by
        rw [fderiv_clm_apply d1 (differentiableAt_const v)]
        simp
      rw [hh, fderiv_fun_mul (hg1.differentiable one_ne_zero x) d2]
      simp only [add_apply, smul_apply, smul_eq_mul, e]
      ring
    · have e1 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      have e2 : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ hx
      rw [(h0 x hx).fderiv_eq, e1, e2]
      simp
  have hz := integral_fderiv_zero hC hc.mul_right v
  simp only [hder] at hz
  rw [integral_add i1 i2] at hz
  linarith

/-- The Laplacian as a sum of second derivatives. -/
theorem lapR_eq (S : Pos n → ℝ) (x : Pos n) :
    lapR S x = ∑ p : Fin n × Fin 3, fderiv ℝ (fderiv ℝ S) x (bv p) (bv p) := by
  rw [lapR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- The Laplacian is continuous where the function is `C²`. -/
theorem continuousOn_lapR {U : Set (Pos n)} {S : Pos n → ℝ}
    (hS : ∀ x ∈ U, ContDiffAt ℝ 2 S x) : ContinuousOn (lapR S) U := by
  intro x hx
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ S) x := (hS x hx).fderiv_right (by norm_num)
  have h : ContinuousAt (fun y => ∑ p : Fin n × Fin 3, fderiv ℝ (fderiv ℝ S) y (bv p) (bv p)) x :=
    tendsto_finsetSum _ fun p _ =>
      ((h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
        continuousAt_const
  refine (h.congr (.of_forall fun y => ?_)).continuousWithinAt
  exact (lapR_eq S y).symm

/-- `∫ ∇g·∇S = -∫ g ΔS` for `g` supported where `S` is `C²`. -/
theorem ibp {U : Set (Pos n)} (hU : IsOpen U) {S g : Pos n → ℝ}
    (hS : ∀ x ∈ U, ContDiffAt ℝ 2 S x) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ U) :
    Integrable (fun x => g x * lapR S x) ∧
    ∑ p, ∫ x, fderiv ℝ g x (bv p) * fderiv ℝ S x (bv p) = -∫ x, g x * lapR S x := by
  have h := fun p : Fin n × Fin 3 => ibp_one hU hS hg hc hs (bv p)
  have e : (fun x => g x * lapR S x)
      = fun x => ∑ p, g x * fderiv ℝ (fderiv ℝ S) x (bv p) (bv p) := by
    funext x
    rw [lapR_eq, Finset.mul_sum]
  rw [e]
  refine ⟨integrable_finsetSum _ fun p _ => (h p).2.1, ?_⟩
  rw [integral_finsetSum _ fun p _ => (h p).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => (h p).2.2

end Cmp
end Results.Exchange

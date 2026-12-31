import Results.Wall.Defs
import Results.Wall.Smear

/-! Newton's potential: local integrability of `1/|x|` and `Δ (1/|x| ⋆ f) = -4π f`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

/-- The `a`-th basis vector of `ℝ³`. -/
def bv (a : Fin 3) : E3 := EuclideanSpace.single a 1

/-- The partial derivative in direction `a`. -/
def pdv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Fin 3) (f : E3 → G) : E3 → G :=
  fun x => fderiv ℝ f x (bv a)

/-- The Laplacian as the sum of the second partial derivatives. -/
def lap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E3 → G) : E3 → G :=
  fun x => ∑ a, pdv a (pdv a f) x

/-- `1/|x|` is locally integrable on `ℝ³`. -/
theorem locallyIntegrable_cou : LocallyIntegrable cou (volume : Measure E3) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [finrank_euclideanSpace_fin]; norm_num
  · refine ae_of_all _ fun x => ?_
    rw [Real.rpow_neg_one, one_mul, cou, one_div, norm_inv, norm_norm]
  · exact (measurable_const.div measurable_norm).aestronglyMeasurable

/-- The norm of `bv a` is one. -/
theorem norm_bv (a : Fin 3) : ‖bv a‖ = 1 := by simp [bv]

/-- Partial derivatives of smooth functions are smooth. -/
theorem contDiff_pdv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : ContDiff ℝ ∞ f) (a : Fin 3) : ContDiff ℝ ∞ (pdv a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Partial derivatives keep compact support. -/
theorem compact_pdv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : HasCompactSupport f) (a : Fin 3) : HasCompactSupport (pdv a f) :=
  HasCompactSupport.fderiv_apply ℝ hf (bv a)

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_lap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun a _ => contDiff_pdv (contDiff_pdv hf a) a

/-- The Laplacian keeps compact support. -/
theorem compact_lap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : HasCompactSupport f) : HasCompactSupport (lap f) := by
  have h : ∀ a, HasCompactSupport (pdv a (pdv a f)) := fun a => compact_pdv (compact_pdv hf a) a
  have e : lap f = pdv 0 (pdv 0 f) + pdv 1 (pdv 1 f) + pdv 2 (pdv 2 f) := by
    funext x; simp [lap, Fin.sum_univ_three]
  rw [e]
  exact ((h 0).add (h 1)).add (h 2)

/-- Mathlib's Laplacian is `lap` for smooth functions. -/
theorem laplacian_eq_lap {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E3) :
    Laplacian.laplacian f x = lap f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  unfold lap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (bv a)) x (bv a)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [bv]

/-- Integration by parts in one direction. -/
theorem integral_mul_pdv {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (a : Fin 3) :
    ∫ x, f x * pdv a g x = -∫ x, pdv a f x * g x := by
  have i1 : Integrable (fun x => pdv a f x * g x) :=
    ((contDiff_pdv hf a).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have i2 : Integrable (fun x => f x * pdv a g x) :=
    (hf.continuous.mul (contDiff_pdv hg a).continuous).integrable_of_hasCompactSupport
      (compact_pdv hc a).mul_left
  have i3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := bv a) i1 i2 i3
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- The Laplacian can be moved to the other factor. -/
theorem integral_mul_lap {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∫ x, f x * lap g x = ∫ x, lap f x * g x := by
  have i1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => f x * pdv a (pdv a g) x) := fun a _ =>
    (hf.continuous.mul (contDiff_pdv (contDiff_pdv hg a) a).continuous
      ).integrable_of_hasCompactSupport (compact_pdv (compact_pdv hc a) a).mul_left
  have i2 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => pdv a (pdv a f) x * g x) := fun a _ =>
    ((contDiff_pdv (contDiff_pdv hf a) a).continuous.mul hg.continuous
      ).integrable_of_hasCompactSupport hc.mul_left
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_pdv hf (contDiff_pdv hg a) (compact_pdv hc a),
    integral_mul_pdv (contDiff_pdv hf a) hg hc, neg_neg]

/-- `∫ g Δψ = -4π ∫ s ψ` for the smeared Coulomb potential `g`. -/
theorem integral_g_lap (σ : Smear) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, σ.g x * lap ψ x = -(4 * Real.pi) * ∫ x, σ.s x * ψ x := by
  rw [integral_mul_lap (Smear.g_smooth σ) hψ hc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← laplacian_eq_lap (Smear.g_smooth σ), Smear.laplacian_g]
  ring

/-- The smeared Green identity, with the smearing moved to the test function. -/
theorem smear_green (σ : Smear) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, σ.s z * (∫ u, cou u * lap ψ (u + z)) = -(4 * Real.pi) * ∫ x, σ.s x * ψ x := by
  obtain ⟨hs, hs0, hs1, hsz, -, hsr⟩ := Smear.s_props σ
  have hscomp : HasCompactSupport σ.s :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) σ.η)
      (fun x hx => by
        rw [mem_closedBall_zero_iff]
        by_contra h
        exact hx (hsz x (le_of_lt (not_le.1 h))))
  have hsint : Integrable σ.s := hs.continuous.integrable_of_hasCompactSupport hscomp
  have hlc : Continuous (lap ψ) := (contDiff_lap hψ).continuous
  have hlcomp : HasCompactSupport (lap ψ) := compact_lap hc
  -- the double integral
  have hint : Integrable (fun p : E3 × E3 => σ.s p.1 * (cou (p.2 - p.1) * lap ψ p.2))
      (volume.prod volume) := by
    obtain ⟨C, hC⟩ := hlc.bounded_above_of_compact_support hlcomp
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨R, hR⟩ := hlcomp.isCompact.isBounded.subset_closedBall (0 : E3)
    have hb : Integrable ((closedBall (0 : E3) (R + σ.η)).indicator cou) :=
      (locallyIntegrable_cou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have hdom := (hsint.mul_prod (hb.const_mul C))
    have hmeas : AEStronglyMeasurable
        (fun p : E3 × E3 => σ.s p.1 * (cou (p.2 - p.1) * lap ψ p.2)) (volume.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      refine (hs.continuous.measurable.comp measurable_fst).mul (Measurable.mul ?_
        (hlc.measurable.comp measurable_snd))
      exact measurable_const.div (measurable_snd.sub measurable_fst).norm
    have hsh : Integrable (fun p : E3 × E3 => σ.s p.1 *
        (C * (closedBall (0 : E3) (R + σ.η)).indicator cou (p.2 - p.1))) (volume.prod volume) :=
      (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hdom
    refine hsh.mono' hmeas (ae_of_all _ fun p => ?_)
    rcases eq_or_ne (σ.s p.1) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (lap ψ p.2) 0 with h1 | h1
    · simp only [h1, mul_zero, norm_zero]
      refine mul_nonneg (hs0 _) (mul_nonneg hC0 (indicator_nonneg (fun _ _ => ?_) _))
      unfold cou; positivity
    have hp1 : ‖p.1‖ ≤ σ.η := by
      by_contra h
      exact h0 (hsz _ (le_of_lt (not_le.1 h)))
    have hp2 : ‖p.2‖ ≤ R := by
      have := hR (subset_tsupport _ h1)
      rwa [mem_closedBall_zero_iff] at this
    have hmem : p.2 - p.1 ∈ closedBall (0 : E3) (R + σ.η) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add hp2 hp1)
    have hcou : 0 ≤ cou (p.2 - p.1) := by unfold cou; positivity
    rw [indicator_of_mem hmem, norm_mul, norm_mul, Real.norm_of_nonneg (hs0 _),
      Real.norm_of_nonneg hcou, mul_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) hcou) (hs0 _)
  have hsw : ∫ z, ∫ x, σ.s z * (cou (x - z) * lap ψ x)
      = ∫ x, ∫ z, σ.s z * (cou (x - z) * lap ψ x) := integral_integral_swap hint
  have h1 : ∫ z, σ.s z * (∫ u, cou u * lap ψ (u + z))
      = ∫ z, ∫ x, σ.s z * (cou (x - z) * lap ψ x) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [integral_const_mul, ← integral_add_right_eq_self (fun x => cou (x - z) * lap ψ x) z]
    simp
  have h2 : ∫ x, ∫ z, σ.s z * (cou (x - z) * lap ψ x) = ∫ x, σ.g x * lap ψ x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Smear.g, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [cou]
    ring
  rw [h1, hsw, h2, integral_g_lap σ hψ hc]

/-- **Green's identity** for the Coulomb kernel: `∫ |u|⁻¹ Δψ(u) du = -4π ψ(0)`. -/
theorem green_zero {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ u, cou u * lap ψ u = -(4 * Real.pi) * ψ 0 := by
  set W : E3 → ℝ := fun z => ∫ u, cou u * lap ψ (u + z) with hW
  have hWc : Continuous W := by
    set G : E3 → ℝ := fun y => lap ψ (-y) with hG
    have hGc : Continuous G := (contDiff_lap hψ).continuous.comp continuous_neg
    have hGs : HasCompactSupport G :=
      (compact_lap hc).comp_homeomorph (Homeomorph.neg E3)
    have h := hGs.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      locallyIntegrable_cou hGc
    have e : W = fun z => (cou ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) (-z) := by
      funext z
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [hG, add_comm]
    rw [e]
    exact h.comp continuous_neg
  have key : W 0 = -(4 * Real.pi) * ψ 0 := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hε' : 0 < ε / (1 + 4 * Real.pi) := by
      have := Real.pi_pos
      positivity
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 (hWc.continuousAt (x := 0)) _ hε'
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 (hψ.continuous.continuousAt (x := 0)) _ hε'
    obtain ⟨σ, hσ⟩ := exists_smear (η := min (min d1 d2) 1)
      (lt_min (lt_min hd1 hd2) one_pos) (min_le_right _ _)
    obtain ⟨hs, hs0, hs1, hsz, -, -⟩ := Smear.s_props σ
    have hsint : Integrable σ.s := by
      refine hs.continuous.integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) σ.η)
        (fun x hx => by
          rw [mem_closedBall_zero_iff]
          by_contra h
          exact hx (hsz x (le_of_lt (not_le.1 h))))
    have approx : ∀ F : E3 → ℝ, Continuous F →
        (∀ x, ‖x‖ < σ.η → dist (F x) (F 0) ≤ ε / (1 + 4 * Real.pi)) →
        dist (∫ x, σ.s x * F x) (F 0) ≤ ε / (1 + 4 * Real.pi) := by
      intro F hF hclose
      have i1 : Integrable (fun x => σ.s x * F x) := by
        refine (hs.continuous.mul hF).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.mul_right ?_
        exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) σ.η)
          (fun x hx => by
            rw [mem_closedBall_zero_iff]
            by_contra h
            exact hx (hsz x (le_of_lt (not_le.1 h))))
      have e : (∫ x, σ.s x * F x) - F 0 = ∫ x, σ.s x * (F x - F 0) := by
        have : (fun x => σ.s x * (F x - F 0)) = fun x => σ.s x * F x - σ.s x * F 0 := by
          funext x; ring
        rw [this, integral_sub i1 (hsint.mul_const _), integral_mul_const, hs1, one_mul]
      rw [dist_eq_norm, e]
      refine (norm_integral_le_of_norm_le (hsint.mul_const (ε / (1 + 4 * Real.pi)))
        (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hs0 x)]
        by_cases hx : ‖x‖ < σ.η
        · exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hclose x hx) (hs0 x)
        · simp [hsz x (not_lt.1 hx)]
      · rw [integral_mul_const, hs1, one_mul]
    have hη1 : σ.η ≤ d1 := hσ ▸ (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : σ.η ≤ d2 := hσ ▸ (min_le_left _ _).trans (min_le_right _ _)
    have a1 := approx W hWc (fun x hx => (h1 (by rw [dist_zero_right]; linarith)).le)
    have a2 := approx ψ hψ.continuous (fun x hx => (h2 (by rw [dist_zero_right]; linarith)).le)
    have g := smear_green σ hψ hc
    change (∫ z, σ.s z * W z) = _ at g
    rw [g] at a1
    have a3 : dist (-(4 * Real.pi) * ∫ x, σ.s x * ψ x) (-(4 * Real.pi) * ψ 0)
        ≤ 4 * Real.pi * (ε / (1 + 4 * Real.pi)) := by
      rw [dist_eq_norm, ← mul_sub, norm_mul, norm_neg,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left a2 (by positivity)
    have := dist_triangle_left (W 0) (-(4 * Real.pi) * ψ 0) (-(4 * Real.pi) * ∫ x, σ.s x * ψ x)
    have h4 : ε / (1 + 4 * Real.pi) + 4 * Real.pi * (ε / (1 + 4 * Real.pi)) = ε := by
      have : (1 : ℝ) + 4 * Real.pi ≠ 0 := by positivity
      field_simp
    linarith
  simpa [hW] using key

end Results.Wall.TwoCharge

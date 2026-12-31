import Results.Wall.Fields

/-! Package A6: Poincaré's inequality on a cube for functions with values in a Banach space,
first for smooth functions. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.SlicesAux

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Jensen's inequality for the square of the norm of a mean. -/
theorem enorm_integral_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {h : α → H} (hm : AEStronglyMeasurable h ν) :
    ‖∫ x, h x ∂ν‖ₑ ^ 2 ≤ ∫⁻ x, ‖h x‖ₑ ^ 2 ∂ν := by
  have h1 : ‖∫ x, h x ∂ν‖ₑ ≤ eLpNorm h 2 ν :=
    (eNorm_integral_le_lintegral_eNorm h).trans
      ((eLpNorm_one_eq_lintegral_eNorm hm).symm.le.trans
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  refine (pow_le_pow_left h1 2).trans (FieldsAux.sq_eLpNorm hm).le

/-! ### Cubes -/

/-- The cube is open. -/
theorem isOpen_cell (s : ℝ) (q : E3) : IsOpen (cell s q) := by
  have e : cell s q = ⋂ a, (fun y : E3 => y a) ⁻¹' Set.Ioo (q a) (q a + s) := by
    ext y
    simp [cell]
  rw [e]
  exact isOpen_iInter_of_finite fun a =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)

/-- The cube is measurable. -/
theorem measurableSet_cell (s : ℝ) (q : E3) : MeasurableSet (cell s q) :=
  (isOpen_cell s q).measurableSet

/-- The cube is convex. -/
theorem convex_cell (s : ℝ) (q : E3) : Convex ℝ (cell s q) := by
  intro x hx y hy a b ha hb hab i
  have h := (convex_Ioo (q i) (q i + s)) (hx i) (hy i) ha hb hab
  simpa using h

/-- The volume of the cube. -/
theorem volume_cell (s : ℝ) (q : E3) (hs : 0 ≤ s) : volume (cell s q) = ENNReal.ofReal (s ^ 3) := by
  have e : cell s q = (WithLp.ofLp : E3 → (Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi fun a => Set.Ioo (q a) (q a + s) := by
    ext y
    simp only [cell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioo, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

/-- Two points of the cube have distance at most `√3 s`. -/
theorem norm_sq_sub_le_of_mem {s : ℝ} {q x z : E3} (hx : x ∈ cell s q) (hz : z ∈ cell s q) :
    ‖x - z‖ ^ 2 ≤ 3 * s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : ∀ a, ‖(x - z) a‖ ^ 2 ≤ s ^ 2 := by
    intro a
    obtain ⟨h1, h2⟩ := hx a
    obtain ⟨h3, h4⟩ := hz a
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    exact sq_le_sq' (by linarith) (by linarith)
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  simp

/-- A contraction of the cube towards one of its points, by a factor at least `1/2`. -/
theorem lintegral_contract_le {s : ℝ} {q p : E3} (hp : p ∈ cell s q) {c : ℝ} (h1 : 1 / 2 ≤ c)
    (h2 : c ≤ 1) {f : E3 → ENNReal} (hf : Measurable f) :
    ∫⁻ x in cell s q, f (c • x + (1 - c) • p) ≤ 8 * ∫⁻ w in cell s q, f w := by
  have hc : 0 < c := by linarith
  set F : E3 → ENNReal := (cell s q).indicator f with hF
  have hFm : Measurable F := hf.indicator (measurableSet_cell s q)
  have le : ∫⁻ x in cell s q, f (c • x + (1 - c) • p)
      ≤ ∫⁻ x, F (c • x + (1 - c) • p) := by
    rw [← lintegral_indicator (measurableSet_cell s q)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ cell s q
    · have hm : c • x + (1 - c) • p ∈ cell s q :=
        convex_cell s q hx hp hc.le (by linarith) (by ring)
      rw [Set.indicator_of_mem hx, hF, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have eq : ∫⁻ x, F (c • x + (1 - c) • p)
      = ENNReal.ofReal |(c ^ 3)⁻¹| * ∫⁻ w, F w := by
    have m : Measurable fun y : E3 => F (y + (1 - c) • p) :=
      hFm.comp (measurable_add_const _)
    rw [← lintegral_map m (measurable_const_smul c),
      Measure.map_addHaar_smul volume hc.ne', finrank_euclideanSpace_fin,
      lintegral_smul_measure, lintegral_add_right_eq_self F, smul_eq_mul]
  refine le.trans (eq.le.trans ?_)
  rw [hF, lintegral_indicator (measurableSet_cell s q)]
  refine mul_le_mul_left ?_ _
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [abs_of_nonneg (by positivity), ENNReal.toReal_ofNat]
  have h3 : (1 / 2 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  refine (inv_anti₀ (by norm_num) h3).trans_eq ?_
  norm_num

/-- The same on the whole cube squared, for the points of the segment between `z` and `x`. -/
theorem lintegral_segment_le {s : ℝ} (hs : 0 ≤ s) {q : E3} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {f : E3 → ENNReal} (hf : Measurable f) :
    ∫⁻ x in cell s q, ∫⁻ z in cell s q, f (z + t • (x - z))
      ≤ 8 * ENNReal.ofReal (s ^ 3) * ∫⁻ w in cell s q, f w := by
  have e : ∀ x z : E3, z + t • (x - z) = t • x + (1 - t) • z := fun x z => by module
  have m : Measurable fun p : E3 × E3 => f (p.2 + t • (p.1 - p.2)) := by
    fun_prop
  have bound : ∀ (g : E3 → ENNReal), (∀ p ∈ cell s q, g p ≤ 8 * ∫⁻ w in cell s q, f w) →
      ∫⁻ p in cell s q, g p ≤ 8 * ENNReal.ofReal (s ^ 3) * ∫⁻ w in cell s q, f w := by
    intro g hg
    refine (setLIntegral_mono measurable_const hg).trans_eq ?_
    rw [setLIntegral_const, volume_cell s q hs]
    ring
  by_cases h : 1 / 2 ≤ t
  · rw [lintegral_lintegral_swap m.aemeasurable]
    refine bound _ fun z hz => ?_
    simp only [e]
    exact lintegral_contract_le hz h t1 hf
  · refine bound _ fun x hx => ?_
    have h' : ∀ z, z + t • (x - z) = (1 - t) • z + (1 - (1 - t)) • x := fun z => by module
    simp only [h']
    exact lintegral_contract_le hx (by linarith) (by linarith) hf

/-! ### Smooth functions -/

/-- A linear map in terms of the coordinate directions. -/
theorem enorm_sq_clm_le (L : E3 →L[ℝ] H) (h : E3) :
    ‖L h‖ ^ 2 ≤ ‖h‖ ^ 2 * ∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ ^ 2 := by
  have e : h = ∑ a : Fin 3, h a • EuclideanSpace.single a (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr h
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using this.symm
  have le : ‖L h‖ ≤ ∑ a : Fin 3, ‖h a‖ * ‖L (EuclideanSpace.single a 1)‖ := by
    conv_lhs => rw [e]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul]
    exact (norm_smul (h a) (L (EuclideanSpace.single a 1))).le
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
  rw [EuclideanSpace.norm_sq_eq h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The difference of two values along the segment. -/
theorem enorm_sub_sq_le {v : E3 → H} (hv : ContDiff ℝ 1 v) {s : ℝ} {q x z : E3}
    (hx : x ∈ cell s q) (hz : z ∈ cell s q) :
    ‖v x - v z‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * s ^ 2) * ∫⁻ t in Set.Ioc (0 : ℝ) 1,
      ∑ a : Fin 3, ‖fderiv ℝ v (z + t • (x - z)) (EuclideanSpace.single a 1)‖ₑ ^ 2 := by
  set D : ℝ → H := fun t => fderiv ℝ v (z + t • (x - z)) (x - z) with hD
  have hDc : Continuous D :=
    ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have ftc : ∫ t in Set.Ioc (0 : ℝ) 1, D t = v x - v z := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have d : ∀ t : ℝ, HasDerivAt (fun t => v (z + t • (x - z))) (D t) t := by
      intro t
      have l : HasDerivAt (fun t : ℝ => z + t • (x - z)) (x - z) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - z)).const_add z
      exact ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t l
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (hDc.intervalIntegrable _ _)]
    simp
  have prob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [← ftc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_sq_le hDc.aestronglyMeasurable).trans (lintegral_mono fun t => ?_)
  have h1 := enorm_sq_clm_le (fderiv ℝ v (z + t • (x - z))) (x - z)
  have h2 : ‖D t‖ ^ 2 ≤ (3 * s ^ 2)
      * ∑ a : Fin 3, ‖fderiv ℝ v (z + t • (x - z)) (EuclideanSpace.single a 1)‖ ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right (norm_sq_sub_le_of_mem hx hz)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

/-- The segment variable can be integrated last. -/
theorem lintegral_segment_swap {g : E3 → ENNReal} (hg : Measurable g) (S : Set E3) :
    ∫⁻ x in S, ∫⁻ z in S, ∫⁻ t in Set.Ioc (0 : ℝ) 1, g (z + t • (x - z))
      = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x in S, ∫⁻ z in S, g (z + t • (x - z)) := by
  have m3 : Measurable fun p : (E3 × E3) × ℝ => g (p.1.2 + p.2 • (p.1.1 - p.1.2)) :=
    hg.comp (by fun_prop)
  have e1 : ∀ x : E3, ∫⁻ z in S, ∫⁻ t in Set.Ioc (0 : ℝ) 1, g (z + t • (x - z))
      = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ z in S, g (z + t • (x - z)) := fun x => by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have m : Measurable fun p : E3 × ℝ => g (p.1 + p.2 • (x - p.1)) := hg.comp (by fun_prop)
    exact m
  simp only [e1]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have m4 : Measurable fun p : (E3 × ℝ) × E3 => g (p.2 + p.1.2 • (p.1.1 - p.2)) :=
    hg.comp (by fun_prop)
  exact m4.lintegral_prod_right'

/-- Poincaré's inequality for a smooth function, as a double integral. -/
theorem poincare_smooth {v : E3 → H} (hv : ContDiff ℝ 1 v) {s : ℝ} (hs : 0 ≤ s) (q : E3) :
    ∫⁻ x in cell s q, ∫⁻ z in cell s q, ‖v x - v z‖ₑ ^ 2
      ≤ ENNReal.ofReal (24 * s ^ 2) * ENNReal.ofReal (s ^ 3)
        * ∑ a : Fin 3, ∫⁻ w in cell s q, ‖fderiv ℝ v w (EuclideanSpace.single a 1)‖ₑ ^ 2 := by
  borelize H
  set g : E3 → ENNReal := fun w =>
    ∑ a : Fin 3, ‖fderiv ℝ v w (EuclideanSpace.single a 1)‖ₑ ^ 2 with hg
  have hc : ∀ a : Fin 3, Continuous fun w => fderiv ℝ v w (EuclideanSpace.single a 1) := fun a =>
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : Continuous g := continuous_finsetSum _ fun a _ =>
    (ENNReal.continuous_pow 2).comp (hc a).eNorm
  have hgm : Measurable g := hgc.measurable
  have step : ∫⁻ x in cell s q, ∫⁻ z in cell s q, ‖v x - v z‖ₑ ^ 2
      ≤ ENNReal.ofReal (3 * s ^ 2) * ∫⁻ x in cell s q, ∫⁻ z in cell s q,
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, g (z + t • (x - z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_cell s q) fun x hx => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (measurableSet_cell s q) fun z hz => enorm_sub_sq_le hv hx hz
  have bound : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x in cell s q, ∫⁻ z in cell s q,
        g (z + t • (x - z))
      ≤ 8 * ENNReal.ofReal (s ^ 3) * ∫⁻ w in cell s q, g w := by
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht =>
      lintegral_segment_le hs ht.1.le ht.2 hgm).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    simp
  have sum : ∫⁻ w in cell s q, g w
      = ∑ a : Fin 3, ∫⁻ w in cell s q, ‖fderiv ℝ v w (EuclideanSpace.single a 1)‖ₑ ^ 2 :=
    lintegral_finsetSum _ fun a _ => ((ENNReal.continuous_pow 2).comp (hc a).eNorm).measurable
  refine step.trans ?_
  rw [lintegral_segment_swap hgm (cell s q), ← sum]
  refine (mul_le_mul_right bound _).trans_eq ?_
  have c : ENNReal.ofReal (24 * s ^ 2) = ENNReal.ofReal (3 * s ^ 2) * 8 := by
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [c]
  ring

end Results.Wall.SlicesAux

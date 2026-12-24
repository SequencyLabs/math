/-
Outside an event of probability at most one half the normalized random field is spread out.
-/
module

public import Determinant.RandomField.Events

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Determinant.Second

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N J : ℕ}
  {w : Ω → Vec J} {v : Ω → Vec N} {η τ : ℝ}

/-- On unit vectors `renorm L` is the direction of `L y`. -/
theorem renorm_eq_dir (L : Vec J →L[ℝ] Vec N) {y : Vec J} (hy : ‖y‖ = 1) :
    renorm L y = dir (L y) := by
  rw [renorm, dir, hy, one_div]

/-- Almost surely the field vanishes almost nowhere. -/
theorem Data.ae_ne_zero (D : Data μ w v η τ) :
    ∀ᵐ Z ∂stdGaussian (Mat N J), ∀ᵐ x ∂μ, fieldL Z (w x) ≠ 0 := by
  have hr : (√(N : ℝ))⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 D.castN)).ne'
  have hm : MeasurableSet {p : Mat N J × Ω | fieldL p.1 (w p.2) ≠ 0} :=
    (measurableSet_eq_fun (measurable_field_uncurry (N := N) D.hw) measurable_const).compl
  rw [Measure.ae_ae_comm hm]
  refine .of_forall fun x => ?_
  filter_upwards [ae_mat_ne_zero' (N := N) D.hN (D.hw1 x)] with Z hZ
  rw [fieldL_apply]
  exact smul_ne_zero hr hZ

/-- The event that the normalized field is not spread out has probability at most one half. -/
theorem Data.measure_bad_le (D : Data μ w v η τ) {s t m α : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10)
    (ht : 0 ≤ t) (hm : 0 < m) (hτs : 20 * τ ≤ s) (hτt : 6 * τ ≤ t)
    (hlarge : ∀ a : Vec N, ‖a‖ = 1 →
      ∫⁻ Z : Mat N J, ENNReal.ofReal (∫ x, max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0 ^ 2 ∂μ)
        ∂stdGaussian (Mat N J) ≤ ENNReal.ofReal ((t / 2) ^ 2))
    (hradius : ∫⁻ g, ENNReal.ofReal (|‖(√(N : ℝ))⁻¹ • g‖ ^ 2 - 1| - s) ∂stdGaussian (Vec N) ≤
      ENNReal.ofReal (s / 20 / N))
    (h6 : 6 * s ≤ α) (hα : 4 * t ^ 2 + 3 * s + 3 * (4 * m ^ 2 * N) * s ≤ α) :
    stdGaussian (Mat N J) {Z | ¬ ((∀ᵐ x ∂μ, fieldL Z (w x) ≠ 0) ∧
      Spread μ (fun x => renorm (fieldL Z) (w x)) v α)} ≤ ENNReal.ofReal (1 / 2) := by
  have hN' := D.castN
  have hτ0 := D.hτ0
  obtain ⟨A, hA1, hAc, hA⟩ := exists_net_sphere (Vec N) D.hτ0 (by linarith [D.hτ1])
  rw [finrank_euclideanSpace_fin] at hAc
  have e0 : stdGaussian (Mat N J) {Z | ¬ ∀ᵐ x ∂μ, fieldL Z (w x) ≠ 0} = 0 := D.ae_ne_zero
  have e1 := D.event_gram hA1 hAc
  have e2 := D.event_large hA1 hAc hm.le ht hlarge
  have e3 := D.event_cross hA1 hAc
  have e4 := D.event_quad
  have e5 := D.event_lin
  have e6 := D.event_radius hs hradius
  set E0 := {Z : Mat N J | ¬ ∀ᵐ x ∂μ, fieldL Z (w x) ≠ 0} with hE0
  set E1 := {Z : Mat N J | ¬ ∀ a ∈ A, |l2 μ (fun x => ⟪a, fieldL Z (w x)⟫_ℝ) - 1| ≤ 2 * τ} with hE1
  set E2 := {Z : Mat N J | ¬ ∀ a ∈ A,
      l2 μ (fun x => max (|⟪a, fieldL Z (w x)⟫_ℝ| - m) 0) ≤ t / 2 + τ} with hE2
  set E3 := {Z : Mat N J | ¬ ∀ a ∈ A, ∀ b ∈ A,
      |∫ x, ⟪a, fieldL Z (w x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ τ} with hE3
  set E4 := {Z : Mat N J | ¬ ∀ H : Vec N →L[ℝ] Vec N, (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0 → ‖H‖ ≤ 1 →
      ∫ x, |⟪clip (fieldL Z (w x)), H (clip (fieldL Z (w x)))⟫_ℝ| ∂μ ≤ 3 * τ * N} with hE4
  set E5 := {Z : Mat N J | ¬ ∀ T : Vec N →L[ℝ] Vec N, ‖T‖ ≤ 1 →
      ∫ x, |⟪clip (fieldL Z (w x)), T (v x)⟫_ℝ| ∂μ ≤ 3 * τ * N} with hE5
  set E6 := {Z : Mat N J | ¬ ∫ x, max (|‖fieldL Z (w x)‖ ^ 2 - 1| - s) 0 ∂μ ≤ s} with hE6
  have hsub : {Z : Mat N J | ¬ ((∀ᵐ x ∂μ, fieldL Z (w x) ≠ 0) ∧
      Spread μ (fun x => renorm (fieldL Z) (w x)) v α)} ⊆
        E0 ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6))))) := by
    intro Z hZ
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨h0, h1, h2, h3, h4, h5, h6'⟩ := hcon
    simp only [hE0, hE1, hE2, hE3, hE4, hE5, hE6, Set.mem_ofPred_eq, not_not]
      at h0 h1 h2 h3 h4 h5 h6'
    refine hZ ⟨h0, ?_⟩
    have hX := measurable_field (N := N) D.hw Z
    have hB := norm_field_le (N := N) D.hw1 Z
    have hall := l2_inner_le_two (μ := μ) hX hB D.hN D.hτ1 D.hτ1 hA fun a ha => by
      linarith [(abs_le.1 (h1 a ha)).2]
    have hτN : 3 * τ * N ≤ s * N := by gcongr; linarith
    have hF : FieldBounds μ (fun x => fieldL Z (w x)) v s t m := by
      refine ⟨fun a ha => ?_, fun a b ha hb => ?_, fun a ha => ?_, fun H hs ht hH => ?_,
        fun T hT => ?_, h6'⟩
      · exact (gram_of_net hX hB hall hA h1 ha).trans (by linarith)
      · exact (cross_of_net hX hB hall hA D.hv D.hv1 D.hv2 hA1 h3 ha hb).trans (by linarith)
      · exact (large_of_net hX hB hall hA hm.le h2 ha).trans (by linarith)
      · exact (h4 H hs ht hH).trans hτN
      · exact (h5 T hT).trans hτN
    have key := spread_of_fieldBounds hX hB hF D.hN D.hμ D.hv D.hv1 D.hv2 hs.le hs1 hm.le h6 hα
    simpa only [renorm_eq_dir (fieldL Z) (D.hw1 _)] using key
  refine (measure_mono hsub).trans ?_
  calc stdGaussian (Mat N J) (E0 ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ E6))))))
      ≤ stdGaussian (Mat N J) E0 + (stdGaussian (Mat N J) E1 + (stdGaussian (Mat N J) E2 +
          (stdGaussian (Mat N J) E3 + (stdGaussian (Mat N J) E4 +
            (stdGaussian (Mat N J) E5 + stdGaussian (Mat N J) E6))))) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact measure_union_le _ _
    _ ≤ 0 + (ENNReal.ofReal (1 / 20) + (ENNReal.ofReal (1 / 20) + (ENNReal.ofReal (1 / 20) +
          (ENNReal.ofReal (1 / 20) + (ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20)))))) := by
        rw [e0]
        gcongr
    _ ≤ ENNReal.ofReal (1 / 2) := by
        rw [zero_add]
        simp only [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 20)
          (by norm_num : (0 : ℝ) ≤ 1 / 20)]
        repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

end Determinant.Second

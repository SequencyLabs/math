import Results.DiluteGas.Stability.Bg
import Mathlib.Probability.Independence.Basic

/-! The mean of `jell S` over `S^M` is negative: there is a good configuration in `S`. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Stab

/-- There are `M` distinct points of `S`, of volume `M`, with `U_S ≤ 0`. -/
theorem exists_config {M : ℕ} (hM : 1 ≤ M) {S : Set E3} (hm : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hv : volume S = M) :
    ∃ x : Pos M, Function.Injective x ∧ (∀ i, x i ∈ S) ∧ jell S x ≤ 0 := by
  set c : ℝ≥0∞ := (M : ℝ≥0∞)⁻¹ with hc
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by omega)
  have hMr : (M : ℝ) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by omega)
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 hM0
  have hcr : c.toReal = (M : ℝ)⁻¹ := by
    rw [hc, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  set μ : Measure E3 := c • volume.restrict S with hμ
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, smul_apply, Measure.restrict_apply_univ, hv, smul_eq_mul, hc,
      ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)]⟩
  have hac : μ ≪ volume :=
    (Measure.restrict_le_self.absolutelyContinuous).smul_left c
  have : NullSingletonClass μ := ⟨fun y => hac (measure_singleton y)⟩
  set ν : Measure (Pos M) := Measure.pi fun _ : Fin M => μ with hν
  have hev : ∀ i, MeasurePreserving (fun x : Pos M => x i) ν μ := fun i =>
    measurePreserving_eval (fun _ : Fin M => μ) i
  have hpair : ∀ i j : Fin M, i ≠ j →
      MeasurePreserving (fun x : Pos M => (x i, x j)) ν (μ.prod μ) := by
    intro i j hij
    have hind : iIndepFun (fun (k : Fin M) (x : Pos M) => x k) ν :=
      iIndepFun_pi (μ := fun _ : Fin M => μ) (X := fun _ => id) fun _ => aemeasurable_id
    have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).1 (hind.indepFun hij)
    rw [(hev i).map_eq, (hev j).map_eq] at h
    exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), h⟩
  -- the two integrals
  set J : ℝ≥0∞ := ∫⁻ y in S, pot S y with hJ
  have hJt : J ≠ ⊤ := lintegral_pot_ne_top hm hb
  have hK : ∫ y in S, bg S y = J.toReal := integral_bg hb
  have hbgS : IntegrableOn (bg S) S := by
    refine ⟨(measurable_bg hb).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun y => by rw [bg_eq hb]; exact ENNReal.toReal_nonneg)]
    have e : ∀ y, ENNReal.ofReal (bg S y) = pot S y := fun y => by
      rw [bg_eq hb, ENNReal.ofReal_toReal (pot_ne_top hb y)]
    simp only [e]
    exact hJt.lt_top
  have hbg : Integrable (bg S) μ := hbgS.smul_measure hct
  have hbgi : ∫ y, bg S y ∂μ = J.toReal / M := by
    rw [hμ, integral_smul_measure, hcr, hK, smul_eq_mul, inv_mul_eq_div]
  set g : E3 × E3 → ℝ := fun p => 1 / ‖p.1 - p.2‖ with hg
  have hgm : Measurable g := by rw [hg]; fun_prop
  have hg0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ g p := .of_forall fun p => by rw [hg]; positivity
  have hgl : ∫⁻ p, ENNReal.ofReal (g p) ∂μ.prod μ = c * (c * J) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (g p)) hgm.ennreal_ofReal.aemeasurable]
    have e : ∀ y, ∫⁻ z, ENNReal.ofReal (g (y, z)) ∂μ = c * pot S y := by
      intro y
      have hae : ∀ᵐ z ∂μ, ENNReal.ofReal (g (y, z)) = gk y z := by
        have : ∀ᵐ z ∂μ, z ≠ y := by simp [ae_iff, measure_singleton]
        exact this.mono fun z hz => ofReal_one_div hz.symm
      rw [lintegral_congr_ae hae, hμ, lintegral_smul_measure, pot, smul_eq_mul]
    simp only [e]
    rw [lintegral_const_mul' _ _ hct, hμ, lintegral_smul_measure, smul_eq_mul, ← hJ]
  have hgi : Integrable g (μ.prod μ) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg0, hgl]
    exact (ENNReal.mul_ne_top hct (ENNReal.mul_ne_top hct hJt)).lt_top
  have hgv : ∫ p, g p ∂μ.prod μ = J.toReal / M ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm.aestronglyMeasurable, hgl,
      ENNReal.toReal_mul, ENNReal.toReal_mul, hcr]
    field_simp
  -- the mean of `jell S`
  have hpi : ∀ i j : Fin M, i ≠ j → Integrable (fun x : Pos M => g (x i, x j)) ν ∧
      ∫ x, g (x i, x j) ∂ν = J.toReal / M ^ 2 := by
    intro i j hij
    refine ⟨(hpair i j hij).integrable_comp_of_integrable hgi, ?_⟩
    rw [← hgv, ← (hpair i j hij).map_eq, integral_map (hpair i j hij).aemeasurable]
    exact hgm.aestronglyMeasurable
  have hbi : ∀ i, Integrable (fun x : Pos M => bg S (x i)) ν ∧
      ∫ x, bg S (x i) ∂ν = J.toReal / M := by
    intro i
    refine ⟨(hev i).integrable_comp_of_integrable hbg, ?_⟩
    rw [← hbgi]
    conv_rhs => rw [← (hev i).map_eq]
    rw [integral_map (hev i).aemeasurable]
    exact (measurable_bg hb).aestronglyMeasurable
  have hne : ∀ i : Fin M, ∀ j ∈ Finset.univ.filter (i < ·), i ≠ j := fun i j hj =>
    (Finset.mem_filter.1 hj).2.ne
  have hrow : ∀ i, Integrable (fun x : Pos M => ∑ j with i < j, g (x i, x j)) ν := fun i =>
    integrable_finsetSum _ fun j hj => (hpi i j (hne i j hj)).1
  have h1 : Integrable (fun x : Pos M => ∑ i, ∑ j with i < j, g (x i, x j)) ν :=
    integrable_finsetSum _ fun i _ => hrow i
  have h2 : Integrable (fun x : Pos M => ∑ i, bg S (x i)) ν :=
    integrable_finsetSum _ fun i _ => (hbi i).1
  have hf : (fun x : Pos M => jell S x) = fun x =>
      (∑ i, ∑ j with i < j, g (x i, x j)) - (∑ i, bg S (x i)) + J.toReal / 2 := by
    funext x
    rw [jell, coul, hK]
  have h3 : Integrable (fun x : Pos M => (∑ i, ∑ j with i < j, g (x i, x j))
      - ∑ i, bg S (x i)) ν := h1.sub h2
  have hfi : Integrable (fun x : Pos M => jell S x) ν := by
    rw [hf]
    exact h3.add (integrable_const _)
  have hmean : ∫ x, jell S x ∂ν ≤ 0 := by
    have e1 : ∫ x : Pos M, ∑ i, ∑ j with i < j, g (x i, x j) ∂ν
        = ∑ i : Fin M, ∑ j with i < j, J.toReal / (M : ℝ) ^ 2 := by
      rw [integral_finsetSum _ fun i _ => hrow i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => (hpi i j (hne i j hj)).1]
      exact Finset.sum_congr rfl fun j hj => (hpi i j (hne i j hj)).2
    have e2 : ∫ x : Pos M, ∑ i, bg S (x i) ∂ν = J.toReal := by
      rw [integral_finsetSum _ fun i _ => (hbi i).1,
        Finset.sum_congr rfl fun i _ => (hbi i).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hMr]
    have count : 2 * ∑ i : Fin M, ∑ j with i < j, J.toReal / (M : ℝ) ^ 2
        = (M : ℝ) * ((M : ℝ) * (J.toReal / (M : ℝ) ^ 2))
          - (M : ℝ) * (J.toReal / (M : ℝ) ^ 2) := by
      rw [two_mul_pairs (N := M) (fun _ _ => J.toReal / (M : ℝ) ^ 2) fun _ _ => rfl]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e3 : (M : ℝ) * ((M : ℝ) * (J.toReal / (M : ℝ) ^ 2)) = J.toReal := by
      field_simp
    rw [e3] at count
    rw [hf, integral_add h3 (integrable_const _), integral_sub h1 h2, e1, e2,
      integral_const, probReal_univ, one_smul]
    have : 0 ≤ (M : ℝ) * (J.toReal / (M : ℝ) ^ 2) := by positivity
    linarith
  -- a configuration off the null set
  set bad : Set (Pos M) :=
    (⋃ (i : Fin M) (j : Fin M) (_ : i ≠ j), {x | x i = x j}) ∪ ⋃ i, {x | x i ∉ S} with hbad
  have hbad0 : ν bad = 0 := by
    refine measure_union_null ?_ (measure_iUnion_null fun i => ?_)
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => ?_
      have hd : MeasurableSet {p : E3 × E3 | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      have h0 : (μ.prod μ) {p : E3 × E3 | p.1 = p.2} = 0 := by
        rw [Measure.prod_apply hd]
        have : ∀ y : E3, μ (Prod.mk y ⁻¹' {p : E3 × E3 | p.1 = p.2}) = 0 := fun y => by
          have : Prod.mk y ⁻¹' {p : E3 × E3 | p.1 = p.2} = {y} := by
            ext z; simp [eq_comm]
          rw [this, measure_singleton]
        simp only [this, lintegral_zero]
      exact ((hpair i j hij).measure_preimage hd.nullMeasurableSet).trans h0
    · have h0 : μ Sᶜ = 0 := by
        rw [hμ, smul_apply, Measure.restrict_apply hm.compl, compl_inter_self,
          measure_empty, smul_zero]
      exact ((hev i).measure_preimage hm.compl.nullMeasurableSet).trans h0
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_integral hfi hbad0
  rw [hbad, mem_union, not_or] at hx
  refine ⟨x, fun i j h => ?_, fun i => ?_, hle.trans hmean⟩
  · by_contra hij
    exact hx.1 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, h⟩⟩⟩)
  · by_contra hi
    exact hx.2 (mem_iUnion.2 ⟨i, hi⟩)

end Results.DiluteGas.Stab

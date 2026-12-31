import Results.Wall.Defs

/-! Package A47: the probability that one electron is in a slab of width `2η`, bounded by `η` times
its `H¹` norm, uniformly in the other electrons. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin Wavefn H1State IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.BaseAux

/-- A `C¹` function of compact support on the line is bounded at `0` by its `H¹` norm. -/
theorem line_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ‖f 0‖ₑ ^ 2 ≤ ∫⁻ t, (‖f t‖ₑ ^ 2 + ‖deriv f t‖ₑ ^ 2) := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  set g : ℝ → ℝ := fun t => ‖f t‖ ^ 2 with hg
  have hg1 : ContDiff ℝ 1 g := hf.norm_sq ℝ
  have hg2 : HasCompactSupport g := hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hder : ∀ t, ‖deriv g t‖ ≤ ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2 := by
    intro t
    have h := ((hf.differentiable one_ne_zero) t).hasDerivAt.norm_sq
    rw [show deriv g t = _ from h.deriv, norm_mul]
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (f t) (deriv f t)
    have h2 := two_mul_le_add_sq ‖f t‖ ‖deriv f t‖
    rw [show ‖(2 : ℝ)‖ = 2 by norm_num]
    nlinarith [h1, h2]
  have hi : Integrable (fun t => ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) := by
    refine Integrable.add (hg1.continuous.integrable_of_hasCompactSupport hg2) ?_
    have hcd : HasCompactSupport (fun t => ‖deriv f t‖ ^ 2) :=
      hc.deriv.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    exact (hd.norm.pow 2).integrable_of_hasCompactSupport hcd
  have h0 : g 0 ≤ ∫ t, (‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) := by
    rw [← hg2.integral_Iic_deriv_eq hg1 0]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi.restrict (Eventually.of_forall hder)).trans ?_
    exact setIntegral_le_integral hi (Eventually.of_forall fun t => by positivity)
  have h3 := ENNReal.ofReal_le_ofReal h0
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => by positivity)] at h3
  have e : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hg, e] at h3
  refine h3.trans (le_of_eq (lintegral_congr fun t => ?_))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), e, e]

/-- Averaging along a direction: translation invariance of the Lebesgue measure. -/
theorem slab_average {N : ℕ} (v : Pos N) (ℓ c : Pos N → ℝ) (G h : Pos N → ℝ≥0∞)
    (hℓ : Measurable ℓ) (hc : Measurable c) (hG : Measurable G) (hh : Measurable h)
    (hℓv : ∀ x (t : ℝ), ℓ (x + t • v) = ℓ x + t) (hcv : ∀ x (t : ℝ), c (x + t • v) = c x)
    (hGv : ∀ x (t : ℝ), G (x + t • v) = G x) (η : ℝ) :
    ∫⁻ x, G x * {x | |ℓ x - c x| < η}.indicator 1 x * (∫⁻ t : ℝ, h (x + t • v))
      = ENNReal.ofReal (2 * η) * ∫⁻ x, G x * h x := by
  set S : Set (Pos N) := {x | |ℓ x - c x| < η} with hS
  have hSm : MeasurableSet S := measurableSet_lt ((hℓ.sub hc).norm) measurable_const
  have hind : Measurable (S.indicator (1 : Pos N → ℝ≥0∞)) := measurable_one.indicator hSm
  set F : Pos N → ℝ → ℝ≥0∞ := fun x t => G x * S.indicator 1 x * h (x + t • v) with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine ((hG.comp measurable_fst).mul (hind.comp measurable_fst)).mul (hh.comp ?_)
    exact measurable_fst.add (measurable_snd.smul_const v)
  have h1 : ∫⁻ x, G x * S.indicator 1 x * (∫⁻ t : ℝ, h (x + t • v))
      = ∫⁻ x, ∫⁻ t : ℝ, F x t := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul]
    exact hh.comp (measurable_const.add (measurable_id.smul_const v))
  have h2 : ∀ t : ℝ, ∫⁻ x, F x t
      = ∫⁻ x, G x * h x * (Set.Ioo (ℓ x - c x - η) (ℓ x - c x + η)).indicator 1 t := by
    intro t
    rw [← lintegral_sub_right_eq_self (fun x => F x t) (t • v)]
    refine lintegral_congr fun x => ?_
    have e : x - t • v = x + (-t) • v := by rw [neg_smul, sub_eq_add_neg]
    have e2 : x - t • v + t • v = x := sub_add_cancel _ _
    simp only [hF, e2]
    rw [e, hGv, mul_right_comm]
    congr 1
    have : (x + (-t) • v ∈ S) ↔ t ∈ Set.Ioo (ℓ x - c x - η) (ℓ x - c x + η) := by
      simp only [hS, Set.mem_ofPred_eq, hℓv, hcv, Set.mem_Ioo, abs_lt]
      constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases hx : t ∈ Set.Ioo (ℓ x - c x - η) (ℓ x - c x + η)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.2 hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt this.1 hx)]
  rw [h1, lintegral_lintegral_swap hFm.aemeasurable]
  simp only [h2]
  have hm2 : Measurable (Function.uncurry fun (t : ℝ) (x : Pos N) =>
      G x * h x * (Set.Ioo (ℓ x - c x - η) (ℓ x - c x + η)).indicator 1 t) := by
    refine ((hG.mul hh).comp measurable_snd).mul ?_
    have hs : MeasurableSet {p : ℝ × Pos N |
        p.1 ∈ Set.Ioo (ℓ p.2 - c p.2 - η) (ℓ p.2 - c p.2 + η)} := by
      have m : Measurable fun p : ℝ × Pos N => ℓ p.2 - c p.2 :=
        (hℓ.comp measurable_snd).sub (hc.comp measurable_snd)
      exact (measurableSet_lt (m.sub_const η) measurable_fst).inter
        (measurableSet_lt measurable_fst (m.add_const η))
    exact measurable_one.indicator hs
  rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_const_mul _ (hG.fun_mul hh)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioo),
    lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, mul_comm]
  ring_nf

end Results.Wall.BaseAux

/-
Choice of a realization of a random matrix with a small energy.
-/
module

public import Determinant.Energy.Basic

/-!
# The mean of the energy of `renorm (L ω) ∘ Y` and the choice of `ω`

The difference quotients of `renorm (L ω) ∘ Y` have a controlled mean (Tonelli).  By Fatou's lemma
the mean of their lower limit is controlled too, and on a set of probability at least `1 - p` some
value is at most the mean divided by `1 - p`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

/-- First moment method on an event of probability at least `1 - p`, which need not be
measurable. -/
theorem exists_mem_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞}
    (hM : ∫⁻ ω, f ω ∂P ≤ M) {good : Set Ω} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1)
    (hgood : P goodᶜ ≤ ENNReal.ofReal p) :
    ∃ ω ∈ good, f ω ≤ ENNReal.ofReal (1 - p)⁻¹ * M := by
  set s : Set Ω := (toMeasurable P goodᶜ)ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hsg : s ⊆ good := Set.compl_subset_comm.1 (subset_toMeasurable P goodᶜ)
  have hPs : ENNReal.ofReal (1 - p) ≤ P s := by
    rw [hs, prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable,
      ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hgood _
  have h1 : 0 < ENNReal.ofReal (1 - p) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨ω, hω, hle⟩ := exists_le_setLAverage (μ := P) (s := s) (f := f)
    (h1.trans_le hPs).ne' (measure_ne_top _ _) hf.aemeasurable
  refine ⟨ω, hsg hω, hle.trans ?_⟩
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.ofReal_inv_of_pos (by linarith)]
  gcongr
  exact (setLIntegral_le_lintegral _ _).trans hM

/-- `(L, y) ↦ renorm L y` is measurable. -/
theorem measurable_renorm {n N : ℕ} :
    Measurable fun q : (Vec n →L[ℝ] Vec N) × Vec n => renorm q.1 q.2 := by
  have h : Measurable fun q : (Vec n →L[ℝ] Vec N) × Vec n => q.1 q.2 :=
    ContinuousLinearMap.measurable_apply₂
  have h1 : Measurable fun q : (Vec n →L[ℝ] Vec N) × Vec n => ‖q.2‖ / ‖q.1 q.2‖ :=
    Measurable.div (measurable_norm.comp measurable_snd) (measurable_norm.comp h)
  exact Measurable.smul h1 h

/-- `a ↦ renorm (f a) (g a)` is measurable if `f` and `g` are. -/
theorem measurable_renorm_comp {n N : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Vec n →L[ℝ] Vec N} {g : α → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => renorm (f a) (g a) := by
  have h := measurable_renorm.comp (hf.prodMk hg)
  exact h

/-- `renorm L ∘ Y` is in `L²` if `Y` is. -/
theorem memLp_renorm {d n N : ℕ} {Y : Rd d → Vec n} (hY : MemLp Y 2 volume)
    (L : Vec n →L[ℝ] Vec N) : MemLp (fun x => renorm L (Y x)) 2 volume := by
  have hm : Measurable fun y : Vec n => renorm L y :=
    measurable_renorm_comp measurable_const measurable_id
  have hm' : AEStronglyMeasurable (fun x => renorm L (Y x)) :=
    (hm.comp_aemeasurable hY.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact MemLp.mono hY hm' (.of_forall fun x => norm_renorm_le L (Y x))

section Mean

variable {d n N : ℕ} {Y : Rd d → Vec n} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : Ω → Vec n →L[ℝ] Vec N}

/-- Joint measurability of the squared difference in `(ω, x)`. -/
theorem measurable_renorm_diff (hYm : Measurable Y) (hL : Measurable L) (z : Rd d) :
    Measurable fun q : Ω × Rd d =>
      ‖renorm (L q.1) (Y (q.2 + z)) - renorm (L q.1) (Y q.2)‖ₑ ^ 2 := by
  have h1 : Measurable fun q : Ω × Rd d => renorm (L q.1) (Y (q.2 + z)) :=
    measurable_renorm_comp (hL.comp measurable_fst) (hYm.comp (measurable_snd.add_const z))
  have h2 : Measurable fun q : Ω × Rd d => renorm (L q.1) (Y q.2) :=
    measurable_renorm_comp (hL.comp measurable_fst) (hYm.comp measurable_snd)
  exact (h1.sub h2).eNorm.pow_const 2

/-- `ω ↦ ∫ |Δ_z (renorm (L ω) ∘ Y)|²` is measurable. -/
theorem measurable_diffSq_renorm (hYm : Measurable Y) (hL : Measurable L) (z : Rd d) :
    Measurable fun ω => Kinetic.diffSq (fun x => renorm (L ω) (Y x)) z :=
  (measurable_renorm_diff hYm hL z).lintegral_prod_right'

/-- The mean of the difference quotients (Tonelli). -/
theorem lintegral_diffSq_renorm_le [IsProbabilityMeasure P] (hYm : Measurable Y)
    (hL : Measurable L) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ y y' : Vec n, ∫⁻ ω, ‖renorm (L ω) y - renorm (L ω) y'‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (A * ‖y - y'‖ ^ 2 + C * (‖y‖ - ‖y'‖) ^ 2)) (z : Rd d) :
    ∫⁻ ω, Kinetic.diffSq (fun x => renorm (L ω) (Y x)) z ∂P ≤
      ENNReal.ofReal A * Kinetic.diffSq Y z +
        ENNReal.ofReal C * Kinetic.diffSq (fun x => ‖Y x‖) z := by
  unfold Kinetic.diffSq
  rw [lintegral_lintegral_swap (measurable_renorm_diff hYm hL z).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left' ((Kinetic.aemeasurable_diff
      hYm.aestronglyMeasurable z).const_mul _)]
  refine lintegral_mono fun x => (h _ _).trans ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_add (by positivity) (by positivity), Real.norm_eq_abs, sq_abs]

/-- `exists_realization` for a measurable function `Y`. -/
theorem exists_realization_of_measurable [IsProbabilityMeasure P] (hYm : Measurable Y)
    (hY : MemLp Y 2 volume) (hL : Measurable L) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ y y' : Vec n, ∫⁻ ω, ‖renorm (L ω) y - renorm (L ω) y'‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (A * ‖y - y'‖ ^ 2 + C * (‖y‖ - ‖y'‖) ^ 2))
    {good : Set Ω} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) (hgood : P goodᶜ ≤ ENNReal.ofReal p) :
    ∃ ω ∈ good, energy (fun x => renorm (L ω) (Y x)) ≤
      ENNReal.ofReal (1 - p)⁻¹ *
        (ENNReal.ofReal A * energy Y + ENNReal.ofReal C * dirichlet fun x => ‖Y x‖) := by
  set M : ℝ≥0∞ := ENNReal.ofReal A * energy Y + ENNReal.ofReal C * dirichlet fun x => ‖Y x‖
  -- the difference quotient for `t = 1 / (k + 1)`
  set t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with ht
  have ht0 (k : ℕ) : t k ≠ 0 := by simp only [ht]; positivity
  have htlim : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ht0⟩
  have hte (k : ℕ) : ‖t k‖ₑ ^ 2 ≠ 0 := by simpa using ht0 k
  have hte' (k : ℕ) : ‖t k‖ₑ ^ 2 ≠ ⊤ := by finiteness
  set a : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    (‖t k‖ₑ ^ 2)⁻¹ * ∑ j, Kinetic.diffSq (fun x => renorm (L ω) (Y x)) (t k • ev j) with ha
  have ham (k : ℕ) : Measurable (a k) :=
    (Finset.measurable_sum _ fun j _ => measurable_diffSq_renorm hYm hL _).const_mul _
  have hmean (k : ℕ) : ∫⁻ ω, a k ω ∂P ≤ M := by
    have hsm : Measurable fun ω => ∑ j, Kinetic.diffSq (fun x => renorm (L ω) (Y x)) (t k • ev j) :=
      Finset.measurable_sum _ fun j _ => measurable_diffSq_renorm hYm hL _
    rw [ha, lintegral_const_mul _ hsm,
      lintegral_finsetSum _ fun j _ => measurable_diffSq_renorm hYm hL _,
      ENNReal.inv_mul_le_iff (hte k) (hte' k)]
    calc _ ≤ ∑ j, (ENNReal.ofReal A * Kinetic.diffSq Y (t k • ev j) +
          ENNReal.ofReal C * Kinetic.diffSq (fun x => ‖Y x‖) (t k • ev j)) :=
          Finset.sum_le_sum fun j _ => lintegral_diffSq_renorm_le hYm hL hA hC h _
      _ = ENNReal.ofReal A * ∑ j, Kinetic.diffSq Y (t k • ev j) +
          ENNReal.ofReal C * ∑ j, Kinetic.diffSq (fun x => ‖Y x‖) (t k • ev j) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ENNReal.ofReal A * (‖t k‖ₑ ^ 2 * energy Y) +
          ENNReal.ofReal C * (‖t k‖ₑ ^ 2 * dirichlet fun x => ‖Y x‖) := by
          gcongr
          · exact sum_diffSq_le_energy hY _
          · exact sum_diffSq_le_dirichlet hY.norm _
      _ = ‖t k‖ₑ ^ 2 * M := by ring
  have hliminf : ∫⁻ ω, liminf (fun k => a k ω) atTop ∂P ≤ M :=
    (lintegral_liminf_le ham).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hmean).frequently)
  obtain ⟨ω, hω, hle⟩ := exists_mem_le_of_lintegral_le (Measurable.liminf ham) hliminf hp0 hp
    hgood
  refine ⟨ω, hω, le_trans ?_ hle⟩
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  refine lt_of_le_of_lt ?_ hc2
  refine energy_le_of_frequently (memLp_renorm hY _) ?_
  refine htlim.frequently ((frequently_lt_of_liminf_lt (by isBoundedDefault) hc1).mono
    fun k hk => ?_)
  exact (ENNReal.inv_mul_le_iff (hte k) (hte' k)).1 hk.le

end Mean

end Determinant

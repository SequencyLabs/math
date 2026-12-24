/-
The functional of the rounding argument: finiteness, continuity, existence of a minimiser.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.Matrix
public import Determinant.Rounding.Reduce.Matrix

/-!
# The functional and its minimiser

`Psi(M) = Tr (L M) + 2 √48 Tr (L (M - M²)) / √V + K ∑ ∫ c (val² + 48 slackVal / V) ^ r + δ V` with
`V = Tr (M - M²)` is continuous on the compact set of all `0 ≤ M ≤ 1` with `Tr M = N`, `V ≥ 48`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Determinant.Rounding

variable {n : ℕ} {Ω : Type}

/-- The scale `|y|² |y'|²` of a test. -/
def Test.scale (T : Test Ω n) (x : Ω) : ℝ := (T.y x ⬝ᵥ T.y x) * (T.y' x ⬝ᵥ T.y' x)

/-- The quantity `(y · (M - C₀) y')² + 48 slackVal / V`. -/
def Test.qVal (T : Test Ω n) (C₀ M : Matrix (Fin n) (Fin n) ℝ) (x : Ω) : ℝ :=
  T.val (M - C₀) x ^ 2 + 48 * T.slackVal M x / (slackMat M).trace

/-- The admissible matrices with trace `N` and `Tr (M - M²) ≥ 48`. -/
def feas (n N : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = N ∧ 48 ≤ (slackMat M).trace}

/-- The functional which is minimised. -/
def roundPsi {ι : Type} [Fintype ι] [MeasurableSpace Ω] (L C₀ : Matrix (Fin n) (Fin n) ℝ) (K δ : ℝ)
    (μ : Measure Ω) (T : ι → Test Ω n) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (L * M).trace + 2 * √48 * ((L * slackMat M).trace / √(slackMat M).trace) +
    K * ∑ i, ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ + δ * (slackMat M).trace

/-- `slackVal` in terms of `slackMat`. -/
theorem Test.slackVal_eq (T : Test Ω n) (M : Matrix (Fin n) (Fin n) ℝ) (x : Ω) :
    T.slackVal M x = (T.y x ⬝ᵥ slackMat M *ᵥ T.y x) * (T.y' x ⬝ᵥ slackMat M *ᵥ T.y' x) := rfl

/-- A vector has a nonnegative square. -/
theorem scale_dot_nonneg (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

section Bounds

variable {M C₀ : Matrix (Fin n) (Fin n) ℝ}

/-- The scale is nonnegative. -/
theorem Test.scale_nonneg (T : Test Ω n) (x : Ω) : 0 ≤ T.scale x :=
  mul_nonneg (scale_dot_nonneg _) (scale_dot_nonneg _)

/-- Bound of `slackVal` by the scale. -/
theorem Test.slackVal_bounds (T : Test Ω n) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef)
    (x : Ω) : 0 ≤ T.slackVal M x ∧ T.slackVal M x ≤ T.scale x := by
  have a := dot_slack_bounds h0 h1 (T.y x)
  have b := dot_slack_bounds h0 h1 (T.y' x)
  rw [T.slackVal_eq]
  exact ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (scale_dot_nonneg _)⟩

/-- Bound of the matrix elements by the scale. -/
theorem Test.val_sq_le (T : Test Ω n) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef)
    (c0 : C₀.PosSemidef) (c1 : (1 - C₀).PosSemidef) (x : Ω) :
    T.val (M - C₀) x ^ 2 ≤ 4 * T.scale x := by
  have a := dot_mulVec_sq_le h0 h1 (T.y x) (T.y' x)
  have b := dot_mulVec_sq_le c0 c1 (T.y x) (T.y' x)
  rw [Test.val, dot_sub_mulVec, Test.scale]
  nlinarith [sq_nonneg (T.y x ⬝ᵥ M *ᵥ T.y' x + T.y x ⬝ᵥ C₀ *ᵥ T.y' x)]

/-- Bound of `qVal` by the scale. -/
theorem Test.qVal_bounds (T : Test Ω n) (h0 : M.PosSemidef) (h1 : (1 - M).PosSemidef)
    (c0 : C₀.PosSemidef) (c1 : (1 - C₀).PosSemidef) (hV : 48 ≤ (slackMat M).trace) (x : Ω) :
    0 ≤ T.qVal C₀ M x ∧ T.qVal C₀ M x ≤ 5 * T.scale x := by
  have a := T.val_sq_le h0 h1 c0 c1 x
  have b := T.slackVal_bounds h0 h1 x
  have hV0 : 0 < (slackMat M).trace := by linarith
  have c : 48 * T.slackVal M x / (slackMat M).trace ≤ T.scale x := by
    rw [div_le_iff₀ hV0]
    nlinarith [T.scale_nonneg x]
  have d : 0 ≤ 48 * T.slackVal M x / (slackMat M).trace := div_nonneg (by linarith [b.1]) hV0.le
  rw [Test.qVal]
  exact ⟨add_nonneg (sq_nonneg _) d, by linarith⟩

end Bounds

section Measurability

variable [MeasurableSpace Ω] {μ : Measure Ω} {T : Test Ω n}

/-- Measurability of a matrix element. -/
theorem measurable_matrix_elt {f g : Ω → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g)
    (M : Matrix (Fin n) (Fin n) ℝ) : Measurable fun x => f x ⬝ᵥ M *ᵥ g x := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hg).const_mul _)

/-- Measurability of the value of a test. -/
theorem Test.Adm.measurable_val (h : T.Adm μ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (T.val M) := measurable_matrix_elt h.y_meas h.y'_meas M

/-- Measurability of `slackVal`. -/
theorem Test.Adm.measurable_slackVal (h : T.Adm μ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (T.slackVal M) :=
  (measurable_matrix_elt h.y_meas h.y_meas _).mul (measurable_matrix_elt h.y'_meas h.y'_meas _)

/-- Measurability of `qVal`. -/
theorem Test.Adm.measurable_qVal (h : T.Adm μ) (C₀ M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (T.qVal C₀ M) :=
  ((h.measurable_val _).pow_const 2).add (((h.measurable_slackVal M).const_mul 48).div_const _)

/-- Integrability from a bound by the scale. -/
theorem Test.Adm.integrable (h : T.Adm μ) {g : Ω → ℝ} (hg : Measurable g) {B : ℝ}
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ B * T.scale x) :
    Integrable (fun x => T.c x * g x ^ T.r) μ := by
  refine (h.moment.const_mul (B ^ T.r)).mono' (h.c_meas.mul (hg.pow_const _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h.c_nonneg x) (pow_nonneg (h0 x) _))]
  calc T.c x * g x ^ T.r ≤ T.c x * (B * T.scale x) ^ T.r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x) (h1 x) _) (h.c_nonneg x)
    _ = _ := by rw [mul_pow, Test.scale]; ring

end Measurability

/-- Continuity of `slackMat`. -/
theorem continuous_slack : Continuous (slackMat : Matrix (Fin n) (Fin n) ℝ → _) := by
  unfold slackMat
  fun_prop

/-- The set `feas` is compact. -/
theorem isCompact_feas (n N : ℕ) : IsCompact (feas n N) := by
  have hc : IsClosed (feas n N) := by
    have h1 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} :=
      isClosed_setOfPred_posSemidef
    have h2 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | (1 - M).PosSemidef} :=
      h1.preimage (continuous_const.sub continuous_id)
    have h3 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.trace = N} :=
      isClosed_eq (continuous_id.matrix_trace) continuous_const
    have h4 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | 48 ≤ (slackMat M).trace} :=
      isClosed_le continuous_const continuous_slack.matrix_trace
    exact h1.inter (h2.inter (h3.inter h4))
  have hb : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (X := Matrix (Fin n) (Fin n) ℝ) hb hc ?_
  intro M hM i _ j _
  have h := dot_mulVec_sq_le hM.1 hM.2.1 (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply, Pi.single_eq_same,
    mul_one] at h
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact h))

/-- Continuity of `qVal` in the matrix. -/
theorem continuousOn_qVal {N : ℕ} (T : Test Ω n) (C₀ : Matrix (Fin n) (Fin n) ℝ) (x : Ω) :
    ContinuousOn (fun M => T.qVal C₀ M x) (feas n N) := by
  have hd : ∀ (y y' : Fin n → ℝ) (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
      Continuous f → Continuous fun M => y ⬝ᵥ f M *ᵥ y' := fun y y' f hf =>
    Continuous.dotProduct continuous_const (hf.matrix_mulVec continuous_const)
  have h1 : Continuous fun M => T.val (M - C₀) x ^ 2 :=
    (hd _ _ _ (continuous_id.sub continuous_const)).pow 2
  have h2 : Continuous fun M => 48 * T.slackVal M x :=
    continuous_const.mul ((hd _ _ _ continuous_slack).mul (hd _ _ _ continuous_slack))
  refine h1.continuousOn.add (h2.continuousOn.div continuous_slack.matrix_trace.continuousOn ?_)
  intro M hM h
  have := hM.2.2.2
  linarith

section Continuity

variable [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}

/-- **Continuity of the functional.** -/
theorem continuousOn_psi {ι : Type} [Fintype ι] (L : Matrix (Fin n) (Fin n) ℝ)
    {C₀ : Matrix (Fin n) (Fin n) ℝ} (c0 : C₀.PosSemidef) (c1 : (1 - C₀).PosSemidef) (K δ : ℝ)
    {T : ι → Test Ω n} (hT : ∀ i, (T i).Adm μ) :
    ContinuousOn (roundPsi L C₀ K δ μ T) (feas n N) := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  have ht : ∀ f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous f →
      Continuous fun M => (L * f M).trace := fun f hf =>
    (continuous_const.matrix_mul hf).matrix_trace
  have hV := (continuous_slack (n := n)).matrix_trace
  have h1 : ContinuousOn (fun M => (L * slackMat M).trace / √(slackMat M).trace) (feas n N) := by
    refine (ht _ continuous_slack).continuousOn.div hV.sqrt.continuousOn ?_
    intro M hM
    have := hM.2.2.2
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have h2 : ∀ i, ContinuousOn (fun M => ∫ x, (T i).c x * (T i).qVal C₀ M x ^ (T i).r ∂μ)
      (feas n N) := by
    intro i
    refine continuousOn_of_dominated (bound := fun x => 5 ^ (T i).r *
      ((T i).c x * (T i).scale x ^ (T i).r)) ?_ ?_ ((hT i).moment.const_mul _) ?_
    · exact fun M _ => ((hT i).c_meas.mul
        (((hT i).measurable_qVal C₀ M).pow_const _)).aestronglyMeasurable
    · refine fun M hM => Filter.Eventually.of_forall fun x => ?_
      have hq := (T i).qVal_bounds hM.1 hM.2.1 c0 c1 hM.2.2.2 x
      rw [Real.norm_of_nonneg (mul_nonneg ((hT i).c_nonneg x) (pow_nonneg hq.1 _))]
      calc _ ≤ (T i).c x * (5 * (T i).scale x) ^ (T i).r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 _) ((hT i).c_nonneg x)
        _ = _ := by rw [mul_pow]; ring
    · exact Filter.Eventually.of_forall fun x =>
        continuousOn_const.mul ((continuousOn_qVal (T i) C₀ x).pow _)
  exact (((ht _ continuous_id).continuousOn.add (continuousOn_const.mul h1)).add
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => h2 i))).add
    (continuousOn_const.mul hV.continuousOn)

/-- **Existence of a minimiser.** -/
theorem exists_minimiser {ι : Type} [Fintype ι] (L : Matrix (Fin n) (Fin n) ℝ)
    {C₀ : Matrix (Fin n) (Fin n) ℝ} (hC : C₀ ∈ feas n N) (K δ : ℝ)
    {T : ι → Test Ω n} (hT : ∀ i, (T i).Adm μ) :
    ∃ M ∈ feas n N, ∀ M' ∈ feas n N, roundPsi L C₀ K δ μ T M ≤ roundPsi L C₀ K δ μ T M' := by
  obtain ⟨M, hM, h⟩ := (isCompact_feas n N).exists_isMinOn ⟨C₀, hC⟩
    (continuousOn_psi L hC.1 hC.2.1 K δ hT)
  exact ⟨M, hM, fun M' hM' => h hM'⟩

end Continuity

end Determinant.Rounding

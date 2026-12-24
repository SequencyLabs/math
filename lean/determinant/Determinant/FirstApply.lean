/-
The first random matrix applied to a unit field: Gram matrix of a realization.
-/
module

public import Determinant.FirstField

/-!
# Application of the first random matrix

`w` is a unit field on a measure space of mass `N` with a diagonal Gram matrix `lam`, and `L` is
the random matrix of `firstField`.  With probability at least `1 - 2ζ` the unit field `renorm L ∘ w`
has a Gram matrix that differs from one by at most `4ζ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Determinant

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_apply_clm {n N : ℕ} {L : Ω → Vec n →L[ℝ] Vec N} (hL : Measurable L)
    {w : X → Vec n} (hw : Measurable w) : Measurable fun p : Ω × X => L p.1 (w p.2) := by
  have h : Continuous fun q : (Vec n →L[ℝ] Vec N) × Vec n => q.1 q.2 := by fun_prop
  exact h.measurable.comp ((hL.comp measurable_fst).prodMk (hw.comp measurable_snd))

/-- Integrability of a product of two components of bounded fields. -/
theorem integrable_inner_mul_inner {n m : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → Vec n} {v : X → Vec m} (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) {C C' : ℝ} (hu1 : ∀ᵐ x ∂μ, ‖u x‖ ≤ C)
    (hv1 : ∀ᵐ x ∂μ, ‖v x‖ ≤ C') (a : Vec n) (b : Vec m) :
    Integrable (fun x => ⟪a, u x⟫_ℝ * ⟪b, v x⟫_ℝ) μ := by
  refine Integrable.of_bound (C := ‖a‖ * C * (‖b‖ * C'))
    ((aestronglyMeasurable_const.inner hu).mul (aestronglyMeasurable_const.inner hv)) ?_
  filter_upwards [hu1, hv1] with x h1 h2
  rw [norm_mul]
  have h3 : ‖⟪a, u x⟫_ℝ‖ ≤ ‖a‖ * C := (norm_inner_le_norm _ _).trans (by gcongr)
  have h4 : ‖⟪b, v x⟫_ℝ‖ ≤ ‖b‖ * C' := (norm_inner_le_norm _ _).trans (by gcongr)
  exact mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)

/-- The Gram matrix of `L ∘ w` when that of `w` is diagonal. -/
theorem integral_inner_clm_sq {n N : ℕ} {μ : Measure X} [IsFiniteMeasure μ] {w : X → Vec n}
    (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1) {lam : Fin n → ℝ}
    (hgram : ∀ i j, ∫ x, w x i * w x j ∂μ = if i = j then lam i else 0)
    (L : Vec n →L[ℝ] Vec N) (a : Vec N) :
    ∫ x, ⟪a, L (w x)⟫_ℝ ^ 2 ∂μ = ∑ i, lam i * ⟪a, L (EuclideanSpace.single i 1)⟫_ℝ ^ 2 := by
  have h1 (x : X) : ⟪a, L (w x)⟫_ℝ = ∑ i, w x i * ⟪a, L (EuclideanSpace.single i 1)⟫_ℝ := by
    have h2 : w x = ∑ i, w x i • (EuclideanSpace.single i (1 : ℝ) : Vec n) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    simp [map_sum, inner_sum, inner_smul_right]
  have hint (i j : Fin n) : Integrable (fun x => w x i * w x j) μ := by
    have h3 := integrable_inner_mul_inner (μ := μ) hw.aestronglyMeasurable
      hw.aestronglyMeasurable (.of_forall fun x => (hw1 x).le) (.of_forall fun x => (hw1 x).le)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [EuclideanSpace.inner_single_left] using h3
  have h4 (x : X) : ⟪a, L (w x)⟫_ℝ ^ 2 = ∑ i, ∑ j, (w x i * w x j) *
      (⟪a, L (EuclideanSpace.single i 1)⟫_ℝ * ⟪a, L (EuclideanSpace.single j 1)⟫_ℝ) := by
    rw [h1, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h4]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  simp_rw [integral_mul_const, hgram, ite_mul, zero_mul]
  simp [sq]

/-- A deterministic comparison: if `∑ lam_i L_i L_iᵀ` is between `1 - ζ` and `1` and the length of
`L w` is close to one on average, then the Gram matrix of `renorm L ∘ w` is close to one. -/
theorem gram_renorm_close {n N : ℕ} {μ : Measure X} [IsFiniteMeasure μ] {w : X → Vec n}
    (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1) {lam : Fin n → ℝ}
    (hgram : ∀ i j, ∫ x, w x i * w x j ∂μ = if i = j then lam i else 0) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1 / 4) (L : Vec n →L[ℝ] Vec N)
    (h1 : ∀ a : Vec N, (1 - ζ) * ‖a‖ ^ 2 ≤ ∑ i, lam i * ⟪a, L (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ∧
      ∑ i, lam i * ⟪a, L (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2)
    (h2 : ∫⁻ x, ENNReal.ofReal (|‖L (w x)‖ ^ 2 - 1| - ζ) ∂μ ≤ ENNReal.ofReal ζ)
    (h3 : ∀ᵐ x ∂μ, L (w x) ≠ 0) (a : Vec N) :
    |∫ x, ⟪a, renorm L (w x)⟫_ℝ ^ 2 ∂μ - ‖a‖ ^ 2| ≤ 4 * ζ * ‖a‖ ^ 2 := by
  have hr : Measurable fun x => renorm L (w x) := by unfold renorm; fun_prop
  have hr1 (x : X) : ‖renorm L (w x)‖ ≤ 1 := (norm_renorm_le L _).trans (hw1 x).le
  have hiv : Integrable (fun x => ⟪a, renorm L (w x)⟫_ℝ ^ 2) μ := by
    simpa [sq] using integrable_inner_mul_inner (μ := μ) hr.aestronglyMeasurable
      hr.aestronglyMeasurable (.of_forall hr1) (.of_forall hr1) a a
  have hLb (x : X) : ‖L (w x)‖ ≤ ‖L‖ := by simpa [hw1 x] using L.le_opNorm (w x)
  have hLm : Measurable fun x => L (w x) := by fun_prop
  have hiS : Integrable (fun x => ⟪a, L (w x)⟫_ℝ ^ 2) μ := by
    simpa [sq] using integrable_inner_mul_inner (μ := μ) hLm.aestronglyMeasurable
      hLm.aestronglyMeasurable (.of_forall hLb) (.of_forall hLb) a a
  set e : X → ℝ := fun x => max (|‖L (w x)‖ ^ 2 - 1| - ζ) 0 with he
  have hem : Measurable e := by unfold e; fun_prop
  have hie : Integrable e μ := by
    refine Integrable.of_bound (C := ‖L‖ ^ 2 + 1) hem.aestronglyMeasurable (.of_forall fun x => ?_)
    have h5 : ‖L (w x)‖ ^ 2 ≤ ‖L‖ ^ 2 := by gcongr; exact hLb x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have h6 : |‖L (w x)‖ ^ 2 - 1| ≤ ‖L‖ ^ 2 + 1 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg ‖L (w x)‖, sq_nonneg ‖L‖], by linarith⟩
    linarith
  have he0 : ∫ x, e x ∂μ ≤ ζ := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := e) (.of_forall fun x => le_max_right _ _)
      hem.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hζ.le ?_
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h2
    simp [he, ENNReal.ofReal_max]
  have hkey : ∀ᵐ x ∂μ, |⟪a, L (w x)⟫_ℝ ^ 2 - ⟪a, renorm L (w x)⟫_ℝ ^ 2| ≤
      ζ * ⟪a, renorm L (w x)⟫_ℝ ^ 2 + ‖a‖ ^ 2 * e x := by
    filter_upwards [h3] with x hx
    have h7 : ‖L (w x)‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h8 : ⟪a, L (w x)⟫_ℝ = ‖L (w x)‖ * ⟪a, renorm L (w x)⟫_ℝ := by
      rw [renorm, hw1 x, inner_smul_right]; field_simp
    have h9 : ⟪a, renorm L (w x)⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg a)]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hr1 x))
    have h10 : ⟪a, L (w x)⟫_ℝ ^ 2 - ⟪a, renorm L (w x)⟫_ℝ ^ 2 =
        (‖L (w x)‖ ^ 2 - 1) * ⟪a, renorm L (w x)⟫_ℝ ^ 2 := by rw [h8]; ring
    rw [h10, abs_mul, abs_of_nonneg (sq_nonneg ⟪a, renorm L (w x)⟫_ℝ)]
    have h11 : |‖L (w x)‖ ^ 2 - 1| ≤ ζ + e x := by
      have := le_max_left (|‖L (w x)‖ ^ 2 - 1| - ζ) 0
      simp only [he]; linarith
    have h12 : 0 ≤ e x := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h11 (sq_nonneg ⟪a, renorm L (w x)⟫_ℝ),
      mul_le_mul_of_nonneg_left h9 h12]
  have h13 : |∫ x, ⟪a, L (w x)⟫_ℝ ^ 2 ∂μ - ∫ x, ⟪a, renorm L (w x)⟫_ℝ ^ 2 ∂μ| ≤
      ζ * ∫ x, ⟪a, renorm L (w x)⟫_ℝ ^ 2 ∂μ + ‖a‖ ^ 2 * ζ := by
    rw [← integral_sub hiS hiv]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (hiS.sub hiv).abs ((hiv.const_mul ζ).add (hie.const_mul _))
      hkey).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hiv.const_mul ζ) (hie.const_mul _), integral_const_mul, integral_const_mul]
    gcongr
  rw [integral_inner_clm_sq hw hw1 hgram] at h13
  obtain ⟨h14, h15⟩ := h1 a
  obtain ⟨h16, h17⟩ := abs_le.1 h13
  set I := ∫ x, ⟪a, renorm L (w x)⟫_ℝ ^ 2 ∂μ
  have ha := sq_nonneg ‖a‖
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hζa : 0 ≤ ζ * ‖a‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hζ.le hI, mul_nonneg hζ.le hζa]

/-- **The first random matrix applied to a unit field.** -/
theorem exists_good_first {n N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → Vec n →L[ℝ] Vec N} (hL : Measurable L) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ = N) {w : X → Vec n} (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1)
    {lam : Fin n → ℝ} (hgram : ∀ i j, ∫ x, w x i * w x j ∂μ = if i = j then lam i else 0)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) (h0 : ∀ w, w ≠ 0 → ∀ᵐ ω ∂P, L ω w ≠ 0)
    (h1 : P {ω | ¬ ∀ a : Vec N,
          (1 - ζ) * ‖a‖ ^ 2 ≤ ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ∧
          ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2} ≤
            ENNReal.ofReal ζ)
    (h2 : ∀ w : Vec n, ‖w‖ = 1 →
      ∫⁻ ω, ENNReal.ofReal (|‖L ω w‖ ^ 2 - 1| - ζ) ∂P ≤ ENNReal.ofReal (ζ ^ 2 / N)) :
    ∃ good : Set Ω, P goodᶜ ≤ ENNReal.ofReal (2 * ζ) ∧ ∀ ω ∈ good,
      (∀ᵐ x ∂μ, L ω (w x) ≠ 0) ∧
      ∀ a : Vec N, |∫ x, ⟪a, renorm (L ω) (w x)⟫_ℝ ^ 2 ∂μ - ‖a‖ ^ 2| ≤ 4 * ζ * ‖a‖ ^ 2 := by
  have hm := measurable_apply_clm hL hw
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, ENNReal.ofReal (|‖L ω (w x)‖ ^ 2 - 1| - ζ) ∂μ with hF
  have hmF : Measurable fun p : Ω × X => ENNReal.ofReal (|‖L p.1 (w p.2)‖ ^ 2 - 1| - ζ) := by
    have h := ((hm.norm.pow_const 2).sub_const 1).norm
    simp only [Real.norm_eq_abs] at h
    exact (h.sub_const ζ).ennreal_ofReal
  have hEF : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (ζ ^ 2) := by
    rw [hF, lintegral_lintegral_swap hmF.aemeasurable]
    calc ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (|‖L ω (w x)‖ ^ 2 - 1| - ζ) ∂P ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (ζ ^ 2 / N) ∂μ := lintegral_mono fun x => h2 _ (hw1 x)
      _ = ENNReal.ofReal (ζ ^ 2 / N) * ENNReal.ofReal N := by
          rw [lintegral_const, ← hμ, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (ζ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · simp [sq_nonneg]
          · have : (0 : ℝ) < N := by exact_mod_cast hN
            exact (div_mul_cancel₀ _ this.ne').le
  have hP2 : P {ω | ENNReal.ofReal ζ ≤ F ω} ≤ ENNReal.ofReal ζ := by
    have hne : ENNReal.ofReal ζ ≠ 0 := by simpa using hζ
    refine (meas_ge_le_lintegral_div hmF.lintegral_prod_right'.aemeasurable hne
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hEF _).trans (le_of_eq ?_)
    rw [sq, ENNReal.ofReal_mul hζ.le]
    exact ENNReal.mul_div_cancel_right hne ENNReal.ofReal_ne_top
  have hP3 : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, L ω (w x) ≠ 0 := by
    have hms : MeasurableSet {p : Ω × X | L p.1 (w p.2) ≠ 0} :=
      (hm (measurableSet_singleton 0)).compl
    refine Measure.ae_ae_comm hms |>.2 (.of_forall fun x => h0 _ ?_)
    exact norm_ne_zero_iff.1 (by simp [hw1 x])
  set A : Set Ω := {ω | ¬ ∀ a : Vec N,
    (1 - ζ) * ‖a‖ ^ 2 ≤ ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ∧
    ∑ i, lam i * ⟪a, L ω (EuclideanSpace.single i 1)⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2} with hA
  refine ⟨Aᶜ ∩ {ω | ENNReal.ofReal ζ ≤ F ω}ᶜ ∩ {ω | ∀ᵐ x ∂μ, L ω (w x) ≠ 0}, ?_, ?_⟩
  · rw [Set.compl_inter, Set.compl_inter, compl_compl, compl_compl]
    refine (measure_union_le _ _).trans ?_
    have h4 : P {ω | ∀ᵐ x ∂μ, L ω (w x) ≠ 0}ᶜ = 0 := hP3
    rw [h4, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add h1 hP2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hζ.le hζ.le]; congr 1; ring
  · rintro ω ⟨⟨hω1, hω2⟩, hω3⟩
    refine ⟨hω3, fun a => gram_renorm_close hw hw1 hgram hζ hζ1 (L ω) (by simpa [hA] using hω1) ?_
      hω3 a⟩
    exact (not_le.1 hω2).le

end Determinant

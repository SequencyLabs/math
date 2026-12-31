import D69N.Foundations.Cutoff
import Results.Wall.PairDeriv.Family

/-! Linear combinations of `ZState`s, the parallelogram law of the form, polarisation. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-- `w + c v`. -/
def comb (w v : ZState r n) (c : ℂ) : ZState r n where
  w l z := w.w l z + c * v.w l z
  g j a l z := w.g j a l z + c * v.g j a l z
  w_memLp l := (w.w_memLp l).add ((v.w_memLp l).const_mul c)
  g_memLp j a l := (w.g_memLp j a l).add ((v.g_memLp j a l).const_mul c)
  weak j a l := by
    have h1 : ∀ f : Pos (n + 2) → ℂ, MemLp f 2 volume → LocallyIntegrable f :=
      fun f hf => hf.locallyIntegrable one_le_two
    exact D69N.HasWeakPartial.add (h1 _ (w.w_memLp l)) (h1 _ (w.g_memLp j a l))
      (h1 _ ((v.w_memLp l).const_mul c)) (h1 _ ((v.g_memLp j a l).const_mul c))
      (w.weak j a l) (D69N.HasWeakPartial.const_mul c (v.weak j a l))
  anti π a s := by
    filter_upwards [w.anti π a s, v.anti π a s] with z h1 h2
    rw [h1, h2]
    ring

/-- The parallelogram law with a weight. -/
theorem par_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : X → ℝ} {f g : X → ℂ} {c : ℂ}
    (hp : Integrable (fun z => V z * ‖f z + c * g z‖ ^ 2) μ)
    (hm : Integrable (fun z => V z * ‖f z + -c * g z‖ ^ 2) μ)
    (hf : Integrable (fun z => V z * ‖f z‖ ^ 2) μ)
    (hg : Integrable (fun z => V z * ‖g z‖ ^ 2) μ) :
    (∫ z, V z * ‖f z + c * g z‖ ^ 2 ∂μ) + ∫ z, V z * ‖f z + -c * g z‖ ^ 2 ∂μ
      = 2 * (∫ z, V z * ‖f z‖ ^ 2 ∂μ) + 2 * ‖c‖ ^ 2 * ∫ z, V z * ‖g z‖ ^ 2 ∂μ := by
  rw [← integral_add hp hm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.const_mul _) (hg.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := parallelogram_law_with_norm ℝ (f z) (c * g z)
  rw [norm_mul] at h
  have e : f z + -c * g z = f z - c * g z := by ring
  simp only [e]
  linear_combination (V z) * h

/-- The parallelogram law in `L²`. -/
theorem par_int' {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} {c : ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, ‖f z + c * g z‖ ^ 2 ∂μ) + ∫ z, ‖f z + -c * g z‖ ^ 2 ∂μ
      = 2 * (∫ z, ‖f z‖ ^ 2 ∂μ) + 2 * ‖c‖ ^ 2 * ∫ z, ‖g z‖ ^ 2 ∂μ := by
  have h : ∀ u : X → ℂ, MemLp u 2 μ → Integrable (fun z => (1 : ℝ) * ‖u z‖ ^ 2) μ := by
    intro u hu
    simp only [one_mul]
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have := par_int (μ := μ) (V := fun _ => (1 : ℝ)) (f := f) (g := g) (c := c)
    (h _ (hf.add (hg.const_mul c))) (h _ (hf.add (hg.const_mul (-c)))) (h _ hf) (h _ hg)
  simpa only [one_mul] using this

/-- `toZL` is linear. -/
theorem toZL_comb (w v : ZState r n) (c : ℂ) :
    (comb w v c).toZL = w.toZL + c • v.toZL := by
  unfold ZState.toZL
  refine PiLp.ext fun l => ?_
  have h : ((comb w v c).w_memLp l).toLp ((comb w v c).w l)
      = (w.w_memLp l).toLp (w.w l) + c • (v.w_memLp l).toLp (v.w l) := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    rfl
  simpa using h

/-- The parallelogram law of the form. -/
theorem q_par {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u)
    {T : E3 → E3} (hT : Measurable T) (w v : ZState r n) (c : ℂ) :
    A.q T (comb w v c) + A.q T (comb w v (-c)) = 2 * A.q T w + 2 * ‖c‖ ^ 2 * A.q T v := by
  have hkin : (comb w v c).kin + (comb w v (-c)).kin = 2 * w.kin + 2 * ‖c‖ ^ 2 * v.kin := by
    unfold ZState.kin
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∀ j, (∫ z, ‖(comb w v c).g j a l z‖ ^ 2) + ∫ z, ‖(comb w v (-c)).g j a l z‖ ^ 2
        = 2 * (∫ z, ‖w.g j a l z‖ ^ 2) + 2 * ‖c‖ ^ 2 * ∫ z, ‖v.g j a l z‖ ^ 2 :=
      fun j => par_int' (w.g_memLp j a l) (v.g_memLp j a l)
    have h0 := h 0
    have hs : (∑ j : Fin n, (1 / 2 : ℝ) * ∫ z, ‖(comb w v c).g j.succ a l z‖ ^ 2)
          + ∑ j : Fin n, (1 / 2 : ℝ) * ∫ z, ‖(comb w v (-c)).g j.succ a l z‖ ^ 2
        = 2 * (∑ j : Fin n, (1 / 2 : ℝ) * ∫ z, ‖w.g j.succ a l z‖ ^ 2)
          + 2 * ‖c‖ ^ 2 * ∑ j : Fin n, (1 / 2 : ℝ) * ∫ z, ‖v.g j.succ a l z‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (1 / 2 : ℝ) * h j.succ
    linear_combination (1 / 4 : ℝ) * h0 + hs
  have hpot : (∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖(comb w v c).w l z‖ ^ 2)
        + ∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖(comb w v (-c)).w l z‖ ^ 2
      = 2 * (∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2)
        + 2 * ‖c‖ ^ 2
          * ∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖v.w l z‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => par_int (int_pot A hT (comb w v c) l)
      (int_pot A hT (comb w v (-c)) l) (int_pot A hT w l) (int_pot A hT v l)
  have hD : (inner ℂ (comb w v c).toZL (A.𝔇 (comb w v c).toZL)).re
        + (inner ℂ (comb w v (-c)).toZL (A.𝔇 (comb w v (-c)).toZL)).re
      = 2 * (inner ℂ w.toZL (A.𝔇 w.toZL)).re
        + 2 * ‖c‖ ^ 2 * (inner ℂ v.toZL (A.𝔇 v.toZL)).re := by
    have h : ∀ (a b : ZL r n),
        inner ℂ (a + c • b) (A.𝔇 (a + c • b)) + inner ℂ (a + -c • b) (A.𝔇 (a + -c • b))
          = 2 * inner ℂ a (A.𝔇 a) + (2 * ‖c‖ ^ 2 : ℝ) * inner ℂ b (A.𝔇 b) := by
      intro a b
      have e : ((‖c‖ ^ 2 : ℝ) : ℂ) = conj c * c := by
        rw [RCLike.conj_mul]; norm_cast
      rw [Complex.ofReal_mul, e]
      simp only [neg_smul, map_add, map_neg, map_smul, inner_add_left, inner_add_right,
        inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, Complex.ofReal_ofNat]
      ring
    have h' := congrArg Complex.re (h w.toZL v.toZL)
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul] at h'
    have e2 : (2 * inner ℂ w.toZL (A.𝔇 w.toZL)).re = 2 * (inner ℂ w.toZL (A.𝔇 w.toZL)).re := by
      simp [Complex.mul_re]
    rw [e2] at h'
    rw [toZL_comb, toZL_comb]
    exact h'
  unfold PairSys.q ZState.q
  linear_combination hkin + hpot + hD

/-- A bound `b ≤ (a/s + s c)/2` for all `s > 0` gives `b ≤ √a √c`. -/
theorem le_sqrt_aux {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → b ≤ (a / s + s * c) / 2) : b ≤ √a * √c := by
  by_contra hlt
  push Not at hlt
  have hb : 0 < b := lt_of_le_of_lt (by positivity) hlt
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have h1 := h (b / (c + 1)) (by positivity)
    rw [← ha0, zero_div, zero_add] at h1
    have h2 : b / (c + 1) * c ≤ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases eq_or_lt_of_le hc with hc0 | hc0
  · have h1 := h (a / b) (by positivity)
    rw [← hc0, mul_zero, add_zero, div_div_cancel₀ ha0.ne'] at h1
    linarith
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  have hsc : 0 < √c := Real.sqrt_pos.2 hc0
  have h1 := h (√a / √c) (by positivity)
  have e : (a / (√a / √c) + √a / √c * c) / 2 = √a * √c := by
    have e1 : a / (√a / √c) = √a * √c := by
      rw [div_div_eq_mul_div, div_eq_iff hsa.ne']
      linear_combination (-√c) * Real.mul_self_sqrt ha
    have e2 : √a / √c * c = √a * √c := by
      rw [div_mul_eq_mul_div, div_eq_iff hsc.ne']
      linear_combination (-√a) * Real.mul_self_sqrt hc
    rw [e1, e2]; ring
  linarith

/-- Polarisation: a Hermitian form of a multiplier, bounded on the diagonal. -/
theorem polar_bound {D : Pos (n + 2) → ℝ} (hDm : Measurable D) (w v : ZState r n)
    (hw : ∀ l, Integrable fun z => D z * ‖w.w l z‖ ^ 2)
    (hv : ∀ l, Integrable fun z => D z * ‖v.w l z‖ ^ 2)
    (hc : ∀ (c : ℂ) l, Integrable fun z => D z * ‖(comb w v c).w l z‖ ^ 2)
    {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℂ, |∑ l, ∫ z, D z * ‖(comb w v c).w l z‖ ^ 2|
      + |∑ l, ∫ z, D z * ‖(comb w v (-c)).w l z‖ ^ 2| ≤ M * (2 * a + 2 * ‖c‖ ^ 2 * b)) :
    ‖∑ l, ∫ z, ((D z : ℝ) : ℂ) * (starRingEnd ℂ (w.w l z) * v.w l z)‖ ≤ M * √a * √b := by
  set B : ℂ := ∑ l, ∫ z, ((D z : ℝ) : ℂ) * (starRingEnd ℂ (w.w l z) * v.w l z) with hB
  have hBi : ∀ l, Integrable fun z => ((D z : ℝ) : ℂ) * (starRingEnd ℂ (w.w l z) * v.w l z) := by
    intro l
    refine ((hw l).abs.add (hv l).abs).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (Complex.measurable_ofReal.comp hDm).aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable (w.w_memLp l).aestronglyMeasurable).mul
          (v.w_memLp l).aestronglyMeasurable)
    rw [Pi.add_apply, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, abs_mul, abs_mul,
      Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ ‖w.w l z‖ ^ 2 by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ ‖v.w l z‖ ^ 2 by positivity), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [sq_nonneg (‖w.w l z‖ - ‖v.w l z‖), norm_nonneg (w.w l z), norm_nonneg (v.w l z)]
  have hid : ∀ c : ℂ, (∑ l, ∫ z, D z * ‖(comb w v c).w l z‖ ^ 2)
      - ∑ l, ∫ z, D z * ‖(comb w v (-c)).w l z‖ ^ 2 = 4 * (c * B).re := by
    intro c
    have h1 : (c * B).re = ∑ l, ∫ z, (c * (((D z : ℝ) : ℂ)
        * (starRingEnd ℂ (w.w l z) * v.w l z))).re := by
      rw [hB, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_const_mul]
      exact (integral_re ((hBi l).const_mul c)).symm
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_sub (hc c l) (hc (-c) l), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [comb, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs : ∀ s : ℝ, 0 < s → ‖B‖ ≤ (M * a / s + s * (M * b)) / 2 := by
    intro s hs
    rcases eq_or_ne B 0 with h0 | h0
    · rw [h0, norm_zero]; positivity
    have hn : 0 < ‖B‖ := norm_pos_iff.2 h0
    set c : ℂ := ((s / ‖B‖ : ℝ) : ℂ) * conj B with hcdef
    have hcn : ‖c‖ = s := by
      rw [hcdef, norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg
        (by positivity), div_mul_cancel₀ _ hn.ne']
    have hcB : (c * B).re = s * ‖B‖ := by
      have : c * B = ((s * ‖B‖ : ℝ) : ℂ) := by
        rw [hcdef, mul_assoc, RCLike.conj_mul]
        push_cast
        have : (‖B‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
        rfl
      rw [this, Complex.ofReal_re]
    have h1 := hid c
    rw [hcB] at h1
    have h2 := hbound c
    rw [hcn] at h2
    have h3 : 4 * (s * ‖B‖) ≤ M * (2 * a + 2 * s ^ 2 * b) := by
      rw [← h1]
      exact ((le_abs_self _).trans (abs_sub _ _)).trans h2
    have h4 : (M * a / s + s * (M * b)) / 2 = (M * a + s ^ 2 * (M * b)) / (2 * s) := by
      field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    nlinarith
  have h := le_sqrt_aux (mul_nonneg hM ha) (mul_nonneg hM hb) hs
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul hM, Real.sqrt_mul hM]
  have := Real.mul_self_sqrt hM
  linear_combination (√a * √b) * this

end Results.Wall.PD

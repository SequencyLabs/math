import Results.Wall.Defs
import Results.Wall.Harnack

/-! Sums of kernels `cou (A z + lam z • τ)`, integrated against a weight: harmonicity in `τ` and the
bound for the derivative at `0` given by the gradient estimate of nonnegative harmonic functions. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.PD

/-- `0 ≤ 1/|x|`. -/
theorem cou_nonneg (a : E3) : 0 ≤ cou a := by unfold cou; positivity

/-- `1/|x|` is measurable. -/
theorem measurable_cou : Measurable (cou : E3 → ℝ) := by unfold cou; fun_prop

/-- The derivative of `t ↦ 1/|a + t e|` at `0`. -/
def dcou (a e : E3) : ℝ := -⟪a, e⟫ / ‖a‖ ^ 3

/-- The derivative of the kernel along a line. -/
theorem hasDerivAt_cou {a : E3} (ha : a ≠ 0) (b : E3) :
    HasDerivAt (fun t : ℝ => cou (a + t • b)) (dcou a b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h2 := h1.norm_sq
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h3 := h2.sqrt (by simpa using ha)
  have e : (fun t : ℝ => √(‖a + t • b‖ ^ 2)) = fun t : ℝ => ‖a + t • b‖ := by
    funext t; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [e] at h3
  have h4 := h3.fun_inv (by simpa using ha)
  have e2 : (fun t : ℝ => cou (a + t • b)) = fun t : ℝ => ‖a + t • b‖⁻¹ := by
    funext t; simp [cou]
  rw [e2]
  refine h4.congr_deriv ?_
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), dcou]
  field_simp

section Facts

variable {a τ σ : E3} {l r : ℝ}

/-- A small shift keeps the distance to the pole. -/
theorem norm_shift (h : |l| * r ≤ 3 / 4 * ‖a‖) (hτ : τ ∈ Metric.ball (0 : E3) r) :
    ‖a‖ / 4 ≤ ‖a + l • τ‖ := by
  have h1 : ‖l • τ‖ ≤ 3 / 4 * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa using hτ)) (abs_nonneg _)
  have h2 := norm_sub_norm_le a (-(l • τ))
  rw [norm_neg, sub_neg_eq_add] at h2
  linarith

/-- If the shift is not trivial, the pole is away. -/
theorem ne_of_shift (h : |l| * r ≤ 3 / 4 * ‖a‖) (hr : 0 < r) (hl : l ≠ 0) : a ≠ 0 := by
  intro ha
  have h1 : 0 < |l| * r := mul_pos (abs_pos.2 hl) hr
  rw [ha, norm_zero, mul_zero] at h
  linarith

/-- The Lipschitz bound of the shifted kernel. -/
theorem cou_shift_lip (h : |l| * r ≤ 3 / 4 * ‖a‖) (hr : 0 < r)
    (hτ : τ ∈ Metric.ball (0 : E3) r) (hσ : σ ∈ Metric.ball (0 : E3) r) :
    |cou (a + l • τ) - cou (a + l • σ)|
      ≤ 12 / r * (if l = 0 then 0 else cou a) * ‖τ - σ‖ := by
  split_ifs with hl
  · simp [hl]
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (ne_of_shift h hr hl)
  have h1 := norm_shift h hτ
  have h2 := norm_shift h hσ
  have h1' : 0 < ‖a + l • τ‖ := lt_of_lt_of_le (by positivity) h1
  have h2' : 0 < ‖a + l • σ‖ := lt_of_lt_of_le (by positivity) h2
  have e : cou (a + l • τ) - cou (a + l • σ)
      = (‖a + l • σ‖ - ‖a + l • τ‖) / (‖a + l • τ‖ * ‖a + l • σ‖) := by
    unfold cou; field_simp
  have h3 : |‖a + l • σ‖ - ‖a + l • τ‖| ≤ |l| * ‖τ - σ‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [← Real.norm_eq_abs, ← norm_smul, norm_sub_rev, smul_sub]
    congr 1
    abel
  have h4 : ‖a‖ / 4 * (‖a‖ / 4) ≤ ‖a + l • τ‖ * ‖a + l • σ‖ :=
    mul_le_mul h1 h2 (by positivity) h1'.le
  rw [e, abs_div, abs_of_pos (mul_pos h1' h2')]
  calc |‖a + l • σ‖ - ‖a + l • τ‖| / (‖a + l • τ‖ * ‖a + l • σ‖)
      ≤ (|l| * ‖τ - σ‖) / (‖a‖ / 4 * (‖a‖ / 4)) :=
        div_le_div₀ (by positivity) h3 (by positivity) h4
    _ = 16 * |l| / ‖a‖ * cou a * ‖τ - σ‖ := by
        unfold cou; field_simp; ring
    _ ≤ 12 / r * cou a * ‖τ - σ‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (cou_nonneg a))
          (norm_nonneg _)
        rw [div_le_div_iff₀ ha hr]
        nlinarith

/-- The shifted kernel is harmonic. -/
theorem harmonic_shift (h : |l| * r ≤ 3 / 4 * ‖a‖) (hr : 0 < r) :
    InnerProductSpace.HarmonicOnNhd (fun τ : E3 => cou (a + l • τ) - cou a)
      (Metric.ball 0 r) := by
  by_cases hl : l = 0
  · have e : (fun τ : E3 => cou (a + l • τ) - cou a) = fun _ => (0 : ℝ) := by
      funext τ; simp [hl]
    rw [e]
    exact fun x _ => InnerProductSpace.harmonicAt_const 0
  intro x hx
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (ne_of_shift h hr hl)
  have h1 : a + l • x ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (norm_shift h hx))
  exact (harmonic_cou a l x h1).sub (InnerProductSpace.harmonicAt_const _)

end Facts

section Family

variable {α ι : Type} [Fintype ι]

/-- The sum of the changes of the kernels. -/
def Fc (k : ι → ℝ) (A : ι → α → E3) (lam : ι → α → ℝ) (z : α) (τ : E3) : ℝ :=
  ∑ i, k i * (cou (A i z + lam i z • τ) - cou (A i z))

/-- Its derivative at `0` in the direction `e`. -/
def Dc (k : ι → ℝ) (A : ι → α → E3) (lam : ι → α → ℝ) (e : E3) (z : α) : ℝ :=
  ∑ i, k i * (lam i z * dcou (A i z) e)

/-- The integrable majorant (per unit length). -/
def Gc (k : ι → ℝ) (A : ι → α → E3) (lam : ι → α → ℝ) (r : ℝ) (z : α) : ℝ :=
  ∑ i, |k i| * (12 / r * (if lam i z = 0 then 0 else cou (A i z)))

variable {k : ι → ℝ} {A : ι → α → E3} {lam : ι → α → ℝ} {r : ℝ} {z : α}

/-- The majorant is nonnegative. -/
theorem Gc_nonneg (hr : 0 < r) : 0 ≤ Gc k A lam r z := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) ?_)
  split_ifs
  exacts [le_rfl, cou_nonneg _]

/-- No shift, no change. -/
theorem Fc_zero : Fc k A lam z 0 = 0 := by simp [Fc]

/-- Lipschitz bound of the sum. -/
theorem Fc_lip (hr : 0 < r) (h : ∀ i, |lam i z| * r ≤ 3 / 4 * ‖A i z‖) {τ σ : E3}
    (hτ : τ ∈ Metric.ball (0 : E3) r) (hσ : σ ∈ Metric.ball (0 : E3) r) :
    |Fc k A lam z τ - Fc k A lam z σ| ≤ Gc k A lam r z * ‖τ - σ‖ := by
  unfold Fc Gc
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, sub_sub_sub_cancel_right, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cou_shift_lip (h i) hr hτ hσ) (abs_nonneg _)

/-- The sum is harmonic. -/
theorem Fc_harmonic (hr : 0 < r) (h : ∀ i, |lam i z| * r ≤ 3 / 4 * ‖A i z‖) :
    InnerProductSpace.HarmonicOnNhd (Fc k A lam z) (Metric.ball 0 r) := by
  have : ∀ s : Finset ι, InnerProductSpace.HarmonicOnNhd
      (fun τ => ∑ i ∈ s, k i * (cou (A i z + lam i z • τ) - cou (A i z))) (Metric.ball 0 r) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun x _ => InnerProductSpace.harmonicAt_const 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((harmonic_shift (h i) hr).const_smul (c := k i)).add ih
  exact this Finset.univ

/-- The derivative of the sum along a line. -/
theorem Fc_deriv (hr : 0 < r) (h : ∀ i, |lam i z| * r ≤ 3 / 4 * ‖A i z‖) (e : E3) :
    HasDerivAt (fun t : ℝ => Fc k A lam z (t • e)) (Dc k A lam e z) 0 := by
  unfold Fc Dc
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (k i) (HasDerivAt.sub_const _ ?_)
  by_cases hl : lam i z = 0
  · simp only [hl, zero_smul, add_zero, zero_mul]
    exact hasDerivAt_const _ _
  have h1 := hasDerivAt_cou (ne_of_shift (h i) hr hl) (lam i z • e)
  have e1 : (fun t : ℝ => cou (A i z + lam i z • t • e))
      = fun t : ℝ => cou (A i z + t • lam i z • e) := by
    funext t; rw [smul_comm]
  rw [e1]
  refine h1.congr_deriv ?_
  simp only [dcou, inner_smul_right]
  ring

variable [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}

/-- The data of a family: measurability, the shifts are small, the kernels are integrable. -/
structure Good (μ : Measure α) (A : ι → α → E3) (lam : ι → α → ℝ) (W : α → ℝ) (r : ℝ) : Prop where
  A_meas : ∀ i, Measurable (A i)
  lam_meas : ∀ i, Measurable (lam i)
  W_int : Integrable W μ
  W_nonneg : ∀ z, 0 ≤ W z
  small : ∀ z, W z ≠ 0 → ∀ i, |lam i z| * r ≤ 3 / 4 * ‖A i z‖
  int : ∀ i, Integrable (fun z => (if lam i z = 0 then 0 else cou (A i z)) * W z) μ

/-- The majorant times the weight is integrable. -/
theorem Good.int_G (g : Good μ A lam W r) (k : ι → ℝ) :
    Integrable (fun z => Gc k A lam r z * W z) μ := by
  have e : (fun z => Gc k A lam r z * W z)
      = fun z => ∑ i, (|k i| * (12 / r)) * ((if lam i z = 0 then 0 else cou (A i z)) * W z) := by
    funext z
    rw [Gc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (g.int i).const_mul _

/-- Measurability of the integrand. -/
theorem Good.meas_F (g : Good μ A lam W r) (k : ι → ℝ) (τ : E3) :
    AEStronglyMeasurable (fun z => Fc k A lam z τ * W z) μ := by
  refine AEStronglyMeasurable.mul ?_ g.W_int.aestronglyMeasurable
  have hm : Measurable fun z => Fc k A lam z τ := by
    unfold Fc
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul (Measurable.sub ?_ ?_) _
    · exact measurable_cou.comp ((g.A_meas i).add ((g.lam_meas i).smul_const τ))
    · exact measurable_cou.comp (g.A_meas i)
  exact hm.aestronglyMeasurable

/-- The bound of the integrand. -/
theorem Good.bound_F (g : Good μ A lam W r) (k : ι → ℝ) (hr : 0 < r) (z : α) {τ : E3}
    (hτ : τ ∈ Metric.ball (0 : E3) r) :
    |Fc k A lam z τ * W z| ≤ r * (Gc k A lam r z * W z) := by
  rcases eq_or_ne (W z) 0 with h0 | h0
  · simp [h0]
  have h1 := Fc_lip (k := k) hr (g.small z h0) hτ (Metric.mem_ball_self hr)
  rw [Fc_zero, sub_zero, sub_zero] at h1
  have h2 : |Fc k A lam z τ| ≤ Gc k A lam r z * r :=
    h1.trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa using hτ)) (Gc_nonneg hr))
  rw [abs_mul, abs_of_nonneg (g.W_nonneg z)]
  calc _ ≤ Gc k A lam r z * r * W z := mul_le_mul_of_nonneg_right h2 (g.W_nonneg z)
    _ = _ := by ring

/-- The integrand is integrable. -/
theorem Good.int_F (g : Good μ A lam W r) (k : ι → ℝ) (hr : 0 < r) {τ : E3}
    (hτ : τ ∈ Metric.ball (0 : E3) r) : Integrable (fun z => Fc k A lam z τ * W z) μ :=
  Integrable.mono' ((g.int_G k).const_mul r) (g.meas_F k τ)
    (ae_of_all _ fun z => g.bound_F k hr z hτ)

/-- The integral is harmonic in the shift. -/
theorem Good.harmonic (g : Good μ A lam W r) (k : ι → ℝ) (hr : 0 < r) (H : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun τ => H + ∫ z, Fc k A lam z τ * W z ∂μ)
      (Metric.ball 0 r) := by
  have h1 : InnerProductSpace.HarmonicOnNhd (fun τ => ∫ z, Fc k A lam z τ * W z ∂μ)
      (Metric.ball 0 r) := by
    refine harmonic_integral μ (ae_of_all _ fun z => ?_) (fun τ _ => g.meas_F k τ)
      ((g.int_G k).const_mul r) (ae_of_all _ fun z τ hτ => g.bound_F k hr z hτ)
    rcases eq_or_ne (W z) 0 with h0 | h0
    · simp only [h0, mul_zero]
      exact fun x _ => InnerProductSpace.harmonicAt_const 0
    have h2 := (Fc_harmonic (k := k) hr (g.small z h0)).const_smul (c := W z)
    have e : (fun τ => Fc k A lam z τ * W z) = W z • Fc k A lam z := by
      funext τ; simp [mul_comm]
    rw [e]; exact h2
  intro x hx
  exact (InnerProductSpace.harmonicAt_const H).add (h1 x hx)

/-- Differentiation under the integral. -/
theorem Good.deriv (g : Good μ A lam W r) (k : ι → ℝ) (hr : 0 < r) {e : E3} (he : ‖e‖ = 1) :
    Integrable (fun z => Dc k A lam e z * W z) μ ∧
      HasDerivAt (fun t : ℝ => ∫ z, Fc k A lam z (t • e) * W z ∂μ)
        (∫ z, Dc k A lam e z * W z ∂μ) 0 := by
  have hmem : ∀ t : ℝ, t ∈ Metric.ball (0 : ℝ) r → t • e ∈ Metric.ball (0 : E3) r := by
    intro t ht
    simpa [norm_smul, he] using ht
  have hD : Measurable fun z => Dc k A lam e z := by
    unfold Dc dcou
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul
      (Measurable.mul (g.lam_meas i) (Measurable.div ?_ ?_)) _
    · exact ((g.A_meas i).inner_const (c := e)).neg
    · exact ((g.A_meas i).norm).pow_const 3
  refine hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun z => Gc k A lam r z * W z)
    (F := fun t z => Fc k A lam z (t • e) * W z) (Metric.ball_mem_nhds 0 hr)
    (Eventually.of_forall fun t => g.meas_F k _) ?_
    (hD.aestronglyMeasurable.mul g.W_int.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    (g.int_G k) (ae_of_all _ fun z => ?_)
  · exact g.int_F k hr (hmem 0 (Metric.mem_ball_self hr))
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have hb : 0 ≤ Gc k A lam r z * W z := mul_nonneg (Gc_nonneg hr) (g.W_nonneg z)
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, ← sub_mul, abs_mul,
      abs_of_nonneg (g.W_nonneg z)]
    rcases eq_or_ne (W z) 0 with h0 | h0
    · simp [h0]
    have h1 := Fc_lip (k := k) hr (g.small z h0) (hmem s hs) (hmem t ht)
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    calc _ ≤ Gc k A lam r z * |s - t| * W z := mul_le_mul_of_nonneg_right h1 (g.W_nonneg z)
      _ = _ := by ring
  · rcases eq_or_ne (W z) 0 with h0 | h0
    · simp only [h0, mul_zero]; exact hasDerivAt_const _ _
    exact (Fc_deriv hr (g.small z h0) e).mul_const _

end Family

/-- The gradient estimate for the integral of a good family. -/
theorem deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α ι : Type) [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (k : ι → ℝ) (A : ι → α → E3) (lam : ι → α → ℝ) (W : α → ℝ) (r H : ℝ),
    0 < r → Good μ A lam W r →
    (∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ H + ∫ z, Fc k A lam z τ * W z ∂μ) →
    ∀ e : E3, ‖e‖ = 1 → |∫ z, Dc k A lam e z * W z ∂μ| ≤ C / r * H := by
  obtain ⟨C, hC, h⟩ := harnack_grad
  refine ⟨C, hC, fun α ι _ _ μ k A lam W r H hr g hpos e he => ?_⟩
  have hh := g.harmonic k hr H
  have h1 := h r _ hr hh hpos e
  have e0 : (fun z => Fc k A lam z 0 * W z) = fun _ => (0 : ℝ) := by
    funext z; rw [Fc_zero, zero_mul]
  rw [e0, integral_zero, add_zero, he, mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  have h2 := ((g.deriv k hr he).2).const_add H
  have h3 : HasFDerivAt (fun τ => H + ∫ z, Fc k A lam z τ * W z ∂μ)
      (fderiv ℝ (fun τ => H + ∫ z, Fc k A lam z τ * W z ∂μ) 0) ((0 : ℝ) • e) := by
    rw [zero_smul]
    have h4 := (hh 0 (Metric.mem_ball_self hr)).1
    exact (h4.differentiableAt (by norm_num)).hasFDerivAt
  have h5 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have h6 : HasDerivAt (fun t : ℝ => H + ∫ z, Fc k A lam z (t • e) * W z ∂μ)
      (fderiv ℝ (fun τ => H + ∫ z, Fc k A lam z τ * W z ∂μ) 0 e) 0 :=
    h3.comp_hasDerivAt (f := fun t : ℝ => t • e) (0 : ℝ) h5
  exact h2.unique h6

end Results.Wall.PD

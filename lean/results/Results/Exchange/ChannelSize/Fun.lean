import Results.Exchange.Channels.Integrals
import Results.Exchange.Imports

/-! Smoothness of the functions of one variable used by the channels (part of package B15). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Results.Exchange
namespace ChanSize

/-- A function with derivative `g`, where `g` has a continuous derivative, is `C²`. -/
theorem contDiff_two_of_hasDerivAt {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) : ContDiff ℝ 2 f := by
  have dg : deriv g = h := funext fun t => (hg t).deriv
  have df : deriv f = g := funext fun t => (hf t).deriv
  have g1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hg t).differentiableAt, by rw [dg]; exact hh⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
  rw [df]; exact g1

/-- The derivative of `t ↦ c + ∫₀ᵗ g` for continuous `g`. -/
theorem hasDerivAt_of_eq_integral {f g : ℝ → ℝ} {c : ℝ} (hg : Continuous g)
    (h : ∀ t, f t = c + ∫ s in (0 : ℝ)..t, g s) (t : ℝ) : HasDerivAt f (g t) t := by
  rw [show f = fun t => c + ∫ s in (0 : ℝ)..t, g s from funext h]
  exact (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c

/-! ### The step `σ` -/

/-- `σ'`. -/
def s1 (t : ℝ) : ℝ := 30 * (max 0 (min t 1)) ^ 2 * (1 - max 0 (min t 1)) ^ 2
/-- `σ''`. -/
def s2 (t : ℝ) : ℝ :=
  60 * max 0 (min t 1) * (1 - max 0 (min t 1)) * (1 - 2 * max 0 (min t 1))

/-- `σ'` is continuous. -/
theorem s1_continuous : Continuous s1 := by unfold s1; fun_prop
/-- `σ''` is continuous. -/
theorem s2_continuous : Continuous s2 := by unfold s2; fun_prop

/-- A function that is polynomial on `[0, 1]` and whose derivative is clamped. -/
theorem integral_clamp {g p P : ℝ → ℝ} (hg : Continuous g) (hp : Continuous p)
    (hgp : ∀ t, g t = p (max 0 (min t 1))) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (hP : ∀ t, HasDerivAt P (p t) t) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g s = P (max 0 (min t 1)) - P 0 := by
  have mid : ∀ u ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..u, g s = P u - P 0 := by
    intro u hu
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP s)
      (hp.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    rw [hgp, min_eq_left (hs.2.trans hu.2), max_eq_right hs.1]
  rcases le_or_gt t 0 with ht | ht
  · have e : max 0 (min t 1) = 0 := max_eq_left ((min_le_left _ _).trans ht)
    have z : ∫ s in (0 : ℝ)..t, g s = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_ge ht] at hs
      rw [hgp, max_eq_left ((min_le_left _ _).trans hs.2), h0]
    rw [z, e, intervalIntegral.integral_zero, sub_self]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [min_eq_left ht1, max_eq_right ht.le]
    exact mid t ⟨ht.le, ht1⟩
  · have z : ∫ s in (1 : ℝ)..t, g s = 0 := by
      have : ∫ s in (1 : ℝ)..t, g s = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht1.le] at hs
        rw [hgp, min_eq_right hs.1, max_eq_right zero_le_one, h1]
      rw [this, intervalIntegral.integral_zero]
    rw [min_eq_right ht1.le, max_eq_right zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 1)
        (hg.intervalIntegrable 1 t), z, add_zero]
    exact mid 1 ⟨zero_le_one, le_rfl⟩

/-- `σ` has the derivative `σ'`. -/
theorem hasDerivAt_sig (t : ℝ) : HasDerivAt sig (s1 t) t := by
  refine hasDerivAt_of_eq_integral (c := 0) s1_continuous (fun t => ?_) t
  have hP : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
      (30 * u ^ 2 * (1 - u) ^ 2) u := by
    intro u
    refine ((((hasDerivAt_pow 3 u).const_mul 10).sub ((hasDerivAt_pow 4 u).const_mul 15)).add
      ((hasDerivAt_pow 5 u).const_mul 6)).congr_deriv ?_
    norm_num; ring
  rw [zero_add, integral_clamp (g := s1) (p := fun u => 30 * u ^ 2 * (1 - u) ^ 2) s1_continuous
    (by fun_prop) (fun _ => rfl) (by norm_num) (by norm_num) hP]
  unfold sig
  split_ifs with h0 h1
  · rw [max_eq_left ((min_le_left _ _).trans h0)]; norm_num
  · rw [min_eq_right h1, max_eq_right zero_le_one]; norm_num
  · push Not at h0 h1
    rw [min_eq_left h1.le, max_eq_right h0.le]; ring

/-- `σ'` has the derivative `σ''`. -/
theorem hasDerivAt_s1 (t : ℝ) : HasDerivAt s1 (s2 t) t := by
  refine hasDerivAt_of_eq_integral (c := 0) s2_continuous (fun t => ?_) t
  have hP : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 30 * u ^ 2 * (1 - u) ^ 2)
      (60 * u * (1 - u) * (1 - 2 * u)) u := by
    intro u
    refine (((hasDerivAt_pow 2 u).const_mul 30).mul
      (((hasDerivAt_id u).const_sub 1).pow 2)).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; norm_num; ring
  rw [zero_add, integral_clamp (g := s2) (p := fun u => 60 * u * (1 - u) * (1 - 2 * u))
    s2_continuous (by fun_prop) (fun _ => rfl) (by norm_num) (by norm_num) hP]
  unfold s1
  norm_num

/-- `σ` is `C²`. -/
theorem contDiff_sig : ContDiff ℝ 2 sig :=
  contDiff_two_of_hasDerivAt hasDerivAt_sig hasDerivAt_s1 s2_continuous

/-- `|σ'| ≤ 30`. -/
theorem abs_s1_le (t : ℝ) : |s1 t| ≤ 30 := by
  unfold s1
  have h0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
  have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  set u := max 0 (min t 1)
  have a : u ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have b : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have c := mul_le_mul a b (sq_nonneg _) zero_le_one
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-! ### The cusp function -/

/-- `ϑ'`. -/
def c1 (t : ℝ) : ℝ := (1 - min t 1) ^ 2 * (1 + 2 * min t 1)
/-- `ϑ''`. -/
def c2 (t : ℝ) : ℝ := -6 * min t 1 * (1 - min t 1)

/-- A clamped derivative, clamped above only. -/
theorem integral_clamp_above {g p P : ℝ → ℝ} (hg : Continuous g) (hp : Continuous p)
    (hgp : ∀ t, g t = p (min t 1)) (h1 : p 1 = 0) (hP : ∀ t, HasDerivAt P (p t) t) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g s = P (min t 1) - P 0 := by
  have low : ∀ u ≤ (1 : ℝ), ∫ s in (0 : ℝ)..u, g s = P u - P 0 := by
    intro u hu
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP s)
      (hp.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have : s ≤ 1 := hs.2.trans (max_le zero_le_one hu)
    rw [hgp, min_eq_left this]
  rcases le_or_gt t 1 with ht | ht
  · rw [min_eq_left ht]; exact low t ht
  · have z : ∫ s in (1 : ℝ)..t, g s = 0 := by
      have : ∫ s in (1 : ℝ)..t, g s = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.le] at hs
        rw [hgp, min_eq_right hs.1, h1]
      rw [this, intervalIntegral.integral_zero]
    rw [min_eq_right ht.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 1)
        (hg.intervalIntegrable 1 t), z, add_zero]
    exact low 1 le_rfl

/-- `ϑ` has the derivative `ϑ'`. -/
theorem hasDerivAt_cusp (t : ℝ) : HasDerivAt cusp (c1 t) t := by
  have hc : Continuous c1 := by unfold c1; fun_prop
  refine hasDerivAt_of_eq_integral (c := 0) hc (fun t => ?_) t
  have hP : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u - u ^ 3 + u ^ 4 / 2)
      ((1 - u) ^ 2 * (1 + 2 * u)) u := by
    intro u
    refine (((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).add
      ((hasDerivAt_pow 4 u).div_const 2)).congr_deriv ?_
    norm_num; ring
  rw [zero_add, integral_clamp_above (g := c1) (p := fun u => (1 - u) ^ 2 * (1 + 2 * u)) hc
    (by fun_prop) (fun _ => rfl) (by norm_num) hP]
  unfold cusp
  split_ifs with h
  · rw [min_eq_left h]; ring
  · push Not at h
    rw [min_eq_right h.le]; norm_num

/-- `ϑ'` has the derivative `ϑ''`. -/
theorem hasDerivAt_c1 (t : ℝ) : HasDerivAt c1 (c2 t) t := by
  have hc : Continuous c2 := by unfold c2; fun_prop
  refine hasDerivAt_of_eq_integral (c := 1) hc (fun t => ?_) t
  have hP : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (1 - u) ^ 2 * (1 + 2 * u))
      (-6 * u * (1 - u)) u := by
    intro u
    refine ((((hasDerivAt_id u).const_sub 1).pow 2).mul
      (((hasDerivAt_id u).const_mul 2).const_add 1)).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; norm_num; ring
  rw [integral_clamp_above (g := c2) (p := fun u => -6 * u * (1 - u)) hc
    (by fun_prop) (fun _ => rfl) (by norm_num) hP]
  unfold c1
  norm_num

/-- `ϑ` is `C²`. -/
theorem contDiff_cusp : ContDiff ℝ 2 cusp :=
  contDiff_two_of_hasDerivAt hasDerivAt_cusp hasDerivAt_c1 (by unfold c2; fun_prop)

/-- `|ϑ'| ≤ 1` on the half line. -/
theorem abs_c1_le {t : ℝ} (ht : 0 ≤ t) : |c1 t| ≤ 1 := by
  unfold c1
  have h0 : 0 ≤ min t 1 := le_min ht zero_le_one
  have h1 : min t 1 ≤ 1 := min_le_right _ _
  set u := min t 1
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
  have : 0 ≤ u ^ 2 * (3 - 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-! ### The integrals `k_e` and `κ_l` -/

/-- `x ↦ (x₊)²` is `C¹`. -/
theorem contDiff_maxsq : ContDiff ℝ 1 (fun x : ℝ => max x 0 ^ 2) := by
  have hc : Continuous fun s : ℝ => 2 * max s 0 := by fun_prop
  have h : ∀ t : ℝ, HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max t 0) t := by
    intro t
    refine hasDerivAt_of_eq_integral (c := 0) hc (fun t => ?_) t
    rw [zero_add]
    rcases le_total t 0 with ht | ht
    · have z : ∫ s in (0 : ℝ)..t, 2 * max s 0 = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_ge ht] at hs
        simp only [max_eq_right hs.2, mul_zero]
      rw [z, intervalIntegral.integral_zero, max_eq_right ht]; ring
    · have z : ∫ s in (0 : ℝ)..t, 2 * max s 0 = ∫ s in (0 : ℝ)..t, 2 * s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        simp only [max_eq_left hs.1]
      rw [z, intervalIntegral.integral_const_mul, integral_id, max_eq_left ht]; ring
  refine contDiff_one_iff_deriv.2 ⟨fun t => (h t).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => max x 0 ^ 2) = fun s => 2 * max s 0 from
    funext fun t => (h t).deriv]
  exact hc

/-- `k_e'` is `C¹`. -/
theorem contDiff_ke1 (c : Ch) {a : ℝ} (ha : 0 < a) : ContDiff ℝ 1 (ke1 c a) := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  unfold ke1
  have d1 : ContDiff ℝ 1 fun t : ℝ => mm a ^ 2 + (a - (t + R0 a)) ^ 2 := by fun_prop
  have p1 : ∀ t : ℝ, mm a ^ 2 + (a - (t + R0 a)) ^ 2 ≠ 0 := fun t =>
    (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _)).ne'
  have d2 : ContDiff ℝ 1 fun t : ℝ => mm a ^ 2 + max (t + R0 a - a) 0 ^ 2 :=
    contDiff_const.add (contDiff_maxsq.comp (f := fun t : ℝ => t + R0 a - a) (by fun_prop))
  have p2 : ∀ t : ℝ, 0 < mm a ^ 2 + max (t + R0 a - a) 0 ^ 2 := fun t =>
    add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _)
  have s : ContDiff ℝ 1 fun t : ℝ => sig ((t + R0 a - a + 3 * mm a) / mm a) :=
    (contDiff_sig.of_le one_le_two).comp
      (f := fun t : ℝ => (t + R0 a - a + 3 * mm a) / mm a) (by fun_prop)
  exact (contDiff_const.add (contDiff_const.div d1 p1)).add
    ((contDiff_const.mul s).div (d2.sqrt fun t => (p2 t).ne')
      fun t => (Real.sqrt_pos.2 (p2 t)).ne')

/-- `k_e' = ke1`. -/
theorem hasDerivAt_ke (c : Ch) {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (ke c a) (ke1 c a t) t :=
  ((contDiff_ke1 c ha).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `k_e` is `C²`. -/
theorem contDiff_ke (c : Ch) {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (ke c a) := by
  have h := contDiff_ke1 c ha
  exact contDiff_two_of_hasDerivAt (hasDerivAt_ke c ha)
    (fun t => (h.differentiable one_ne_zero t).hasDerivAt) (h.continuous_deriv le_rfl)

/-- `0 ≤ k_e' ≤ C₁/a + C₃/m² + C₃/m`. -/
theorem ke1_bounds (c : Ch) {a : ℝ} (ha : 0 < a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (t : ℝ) :
    0 ≤ ke1 c a t ∧ ke1 c a t ≤ c.C1 / a + c.C3 / mm a ^ 2 + c.C3 / mm a := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  obtain ⟨s0, s1'⟩ := Chan.sig_mem ((t + R0 a - a + 3 * mm a) / mm a)
  unfold ke1
  refine ⟨by positivity, add_le_add (add_le_add le_rfl ?_) ?_⟩
  · exact div_le_div_of_nonneg_left h3 (pow_pos hm 2)
      (le_add_of_nonneg_right (sq_nonneg _))
  · refine div_le_div₀ h3 (mul_le_of_le_one_right h3 s1') hm ?_
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- `κ_l` in closed form. -/
def klc (a T : ℝ) : ℝ := 500 * c0 *
  (Real.log (T + R0 a) - Real.log (R0 a)
    + (Real.arsinh ((T + R0 a - a) / mm a) - Real.arsinh ((R0 a - a) / mm a)))

/-- The derivative of the closed form is `κ_l'`. -/
theorem hasDerivAt_klc {a : ℝ} (ha : 0 < a) {T : ℝ} (hT : 0 < T + R0 a) :
    HasDerivAt (klc a) (kl1 a T) T := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have h1 : HasDerivAt (fun T => Real.log (T + R0 a)) (1 / (T + R0 a)) T :=
    ((hasDerivAt_id T).add_const (R0 a)).log hT.ne'
  have h2 : HasDerivAt (fun T => Real.arsinh ((T + R0 a - a) / mm a))
      (1 / √(mm a ^ 2 + (T + R0 a - a) ^ 2)) T := by
    have h := (((hasDerivAt_id T).add_const (R0 a)).sub_const a).div_const (mm a)
    refine h.arsinh.congr_deriv ?_
    have e : mm a ^ 2 + (T + R0 a - a) ^ 2 = mm a ^ 2 * (1 + ((T + R0 a - a) / mm a) ^ 2) := by
      field_simp
    simp only [id_eq, smul_eq_mul]
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le, one_div, one_div, mul_inv,
      mul_comm]
  exact ((h1.sub_const (Real.log (R0 a))).add
    (h2.sub_const (Real.arsinh ((R0 a - a) / mm a)))).const_mul (500 * c0)

/-- `∫₀ᵀ κ_l'` is the closed form. -/
theorem kl_eq {a : ℝ} (ha : 0 < a) (hR : 0 < R0 a) {T : ℝ} (hT : 0 < T + R0 a) :
    ∫ t in (0 : ℝ)..T, kl1 a t = klc a T := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have pos : ∀ t ∈ uIcc 0 T, 0 < t + R0 a := by
    intro t ht
    have : min 0 T ≤ t := ht.1
    rcases min_cases 0 T with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this <;> linarith
  have hc : ContinuousOn (kl1 a) (uIcc 0 T) := by
    unfold kl1
    refine continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_id.add continuousOn_const) fun t ht => (pos t ht).ne').add
      (continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun t _ => ?_))
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hm 2) (sq_nonneg _))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_klc ha (pos t ht)) hc.intervalIntegrable]
  have z : klc a 0 = 0 := by unfold klc; rw [zero_add]; ring
  rw [z, sub_zero]

/-- The closed form is `C²` where `T + R₀ > 0`. -/
theorem contDiffAt_klc (a : ℝ) {T : ℝ} (hT : 0 < T + R0 a) : ContDiffAt ℝ 2 (klc a) T := by
  have h1 : ContDiffAt ℝ 2 (fun T => Real.log (T + R0 a)) T :=
    (contDiffAt_id.add contDiffAt_const).log hT.ne'
  have h2 : ContDiffAt ℝ 2 (fun T => Real.arsinh ((T + R0 a - a) / mm a)) T :=
    (((contDiffAt_id.add contDiffAt_const).sub contDiffAt_const).div_const _).arsinh
  exact contDiffAt_const.mul ((h1.sub contDiffAt_const).add (h2.sub contDiffAt_const))

/-- `0 ≤ κ_l' ≤ 500 c₀ (1/R₀ + 1/m)` on the half line. -/
theorem kl1_bounds {a : ℝ} (ha : 0 < a) (hR : 0 < R0 a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kl1 a t ∧ kl1 a t ≤ 500 * c0 * (1 / R0 a + 1 / mm a) := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have c0' : (0 : ℝ) ≤ 500 * c0 := by norm_num [c0]
  have t0 : 0 < t + R0 a := by linarith
  unfold kl1
  refine ⟨mul_nonneg c0' (by positivity), mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) c0'⟩
  · exact one_div_le_one_div_of_le hR (by linarith)
  · exact one_div_le_one_div_of_le hm (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (sq_nonneg _)))

end ChanSize
end Results.Exchange

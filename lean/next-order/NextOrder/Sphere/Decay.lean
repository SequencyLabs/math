module

public import NextOrder.Sphere.Defs

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! decay -/

theorem om_le_two (x : Pos d) : om x ≤ 2 := by
  unfold om; exact div_le_self (by norm_num) (by nlinarith [norm_nonneg x])

theorem zeta_sq_le (x : Pos d) (j : Fin d) : zeta x j.succ ^ 2 ≤ 2 * om x := by
  have h := sum_sq x
  have h1 : zeta x j.succ ^ 2 ≤ ∑ j : Fin d, zeta x j.succ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin d => zeta x j.succ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [h, zeta_zero] at h1
  nlinarith [om_pos x]

theorem abs_zeta_le (x : Pos d) (i : Fin (d + 1)) : |zeta x i| ≤ 1 := by
  have h := sum_sq x
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · have : 0 ≤ ∑ j : Fin d, zeta x j.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · have h1 : zeta x j.succ ^ 2 ≤ ∑ j : Fin d, zeta x j.succ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin d => zeta x j.succ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (zeta x 0)]

theorem ev_bounded (p : Poly d) : ∃ C, 0 ≤ C ∧ ∀ x : Pos d, |ev p x| ≤ C := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, abs_nonneg _, fun x => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨a, ha, hp⟩ := hp
    obtain ⟨b, hb, hq⟩ := hq
    refine ⟨a + b, by positivity, fun x => ?_⟩
    have : ev (p + q) x = ev p x + ev q x := by simp [ev]
    rw [this]; exact (abs_add_le _ _).trans (add_le_add (hp x) (hq x))
  | mul_X p i hp =>
    obtain ⟨a, ha, hp⟩ := hp
    refine ⟨a, ha, fun x => ?_⟩
    have : ev (p * X i) x = ev p x * zeta x i := by simp [ev]
    rw [this, abs_mul]
    calc _ ≤ a * 1 := mul_le_mul (hp x) (abs_zeta_le x i) (abs_nonneg _) ha
      _ = a := mul_one a

theorem abs_dz_le (x : Pos d) (j : Fin d) (i : Fin (d + 1)) : |dz x j i| ≤ 3 * om x := by
  have h0 := om_pos x
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [dz, Fin.cons_zero, abs_neg, abs_mul, abs_of_pos h0]
    nlinarith [abs_zeta_le x j.succ]
  · simp only [dz, Fin.cons_succ]
    refine (abs_sub _ _).trans ?_
    have h1 : |if i = j then om x else 0| ≤ om x := by split_ifs <;> simp [abs_of_pos h0, h0.le]
    have h2 : |zeta x i.succ * zeta x j.succ| ≤ 2 * om x := by
      rw [abs_le]
      constructor <;> nlinarith [zeta_sq_le x i, zeta_sq_le x j, sq_nonneg (zeta x i.succ + zeta x j.succ), sq_nonneg (zeta x i.succ - zeta x j.succ)]
    linarith

theorem pd_br' (p : Poly d) (x : Pos d) (j : Fin d) :
    pd (br p) j x = om x ^ nu d * ∑ i, ev (pderiv i p) x * dz x j i - nu d * zeta x j.succ * br p x := by
  have h1 : HasFDerivAt (fun x : Pos d => om x ^ nu d) _ x :=
    (hasFDerivAt_om x).rpow_const (.inl (om_pos x).ne')
  have h2 := h1.fun_mul ((contDiff_ev p).differentiable (by simp) x).hasFDerivAt
  have h3 : br p = fun x => om x ^ nu d * ev p x := rfl
  have h4 := pd_om x j
  have h5 := pd_ev p x j
  rw [pd] at h4 h5 ⊢
  rw [h3, h2.fderiv]
  simp only [add_apply, smul_apply, h4, h5, smul_eq_mul]
  have h8 : om x ^ (nu d - 1) * om x = om x ^ nu d := by
    rw [← Real.rpow_add_one (om_pos x).ne']; congr 1; ring
  linear_combination (-(ev p x * nu d * zeta x j.succ)) * h8

/-- the decay exponent of the gradient -/
noncomputable def sg (d : ℕ) : ℝ := if d = 2 then 1 else ((d : ℝ) - 1) / 2

theorem sg_spec (hd : 2 ≤ d) : (d : ℝ) < 4 * sg d ∧ (d : ℝ) < 2 * (nu d + sg d + 1 / 2) ∧ 0 < sg d := by
  rcases eq_or_lt_of_le hd with rfl | h
  · norm_num [sg, nu]
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    simp only [sg, ite_eq_right (show ¬ d = 2 by omega), nu]
    constructor
    · linarith
    · constructor <;> linarith

theorem pd_br_le (hd : 2 ≤ d) (p : Poly d) : ∃ C, 0 ≤ C ∧ ∀ (x : Pos d) (j : Fin d), |pd (br p) j x| ≤ C * om x ^ sg d := by
  obtain ⟨a, ha, hp⟩ := ev_bounded p
  choose b hb hq using fun i : Fin (d + 1) => ev_bounded (pderiv i p)
  have hn : 0 ≤ nu d := by unfold nu; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                           linarith
  have hs : 0 ≤ ∑ i, b i * 3 := Finset.sum_nonneg fun i _ => by have := hb i; positivity
  -- first bound: v * (C1 om + nu C2 sqrt om)
  have h1 (x : Pos d) (j : Fin d) : |pd (br p) j x| ≤ (∑ i, b i * 3) * (om x ^ nu d * om x) + nu d * a * 2 * (om x ^ nu d * om x ^ (1 / 2 : ℝ)) := by
    have h0 := om_pos x
    have hv : 0 < om x ^ nu d := Real.rpow_pos_of_pos h0 _
    rw [pd_br']
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hv]
      have : |∑ i, ev (pderiv i p) x * dz x j i| ≤ (∑ i, b i * 3) * om x := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hq i x) (abs_dz_le x j i) (abs_nonneg _) (hb i)
      calc _ ≤ om x ^ nu d * ((∑ i, b i * 3) * om x) := by gcongr
        _ = _ := by ring
    · have hz : |zeta x j.succ| ≤ 2 * om x ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt h0.le]
        linarith [zeta_sq_le x j]
      rw [br, abs_mul, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_pos hv]
      calc _ ≤ nu d * (2 * om x ^ (1 / 2 : ℝ)) * (om x ^ nu d * a) := by gcongr; exact hp x
        _ = _ := by ring
  rcases eq_or_lt_of_le hd with rfl | h
  · refine ⟨_, hs, fun x j => (h1 x j).trans (le_of_eq ?_)⟩
    norm_num [sg, nu]
  · have h3 : sg d = nu d + 1 / 2 := by
      simp only [sg, ite_eq_right (show ¬ d = 2 by omega), nu]; ring
    refine ⟨(∑ i, b i * 3) * 2 + nu d * a * 2, by positivity, fun x j => (h1 x j).trans ?_⟩
    have h0 := om_pos x
    have h4 : om x ≤ 2 * om x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt h0.le, Real.sqrt_nonneg (om x), Real.sqrt_le_sqrt (om_le_two x), Real.sqrt_lt' (x := 2) (y := 2) (by norm_num) |>.2 (by norm_num)]
    rw [h3, Real.rpow_add h0]
    have hv : 0 < om x ^ nu d := Real.rpow_pos_of_pos h0 _
    calc _ ≤ (∑ i, b i * 3) * (om x ^ nu d * (2 * om x ^ (1 / 2 : ℝ))) + nu d * a * 2 * (om x ^ nu d * om x ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring

theorem integrable_om {s : ℝ} (hs : (d : ℝ) < 2 * s) : Integrable fun x : Pos d => om x ^ s := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E := Pos d) (μ := volume) (r := 2 * s) (by simpa using hs)).const_mul ((2 : ℝ) ^ s)
  refine h.congr (.of_forall fun x => ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  simp only [om]
  rw [Real.div_rpow (by norm_num) h1.le, show -(2 * s) / 2 = -s by ring, Real.rpow_neg h1.le, div_eq_mul_inv]

theorem continuous_om : Continuous (om : Pos d → ℝ) := contDiff_om.continuous
theorem continuous_ev (p : Poly d) : Continuous (ev p) := (contDiff_ev p).continuous
theorem continuous_br (p : Poly d) : Continuous (br p) := (contDiff_br p).continuous
theorem contDiff_pd {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) : ContDiff ℝ ∞ (pd f j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem integrable_om_mul_ev {s : ℝ} (hs : (d : ℝ) < 2 * s) (p : Poly d) :
    Integrable fun x : Pos d => om x ^ s * ev p x := by
  obtain ⟨a, ha, hp⟩ := ev_bounded p
  exact (integrable_om hs).mul_bdd (c := a) (continuous_ev p).aestronglyMeasurable (.of_forall hp)

theorem integrable_mom (hd : 1 ≤ d) (p : Poly d) : Integrable fun x : Pos d => om x ^ d * ev p x := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  simpa using integrable_om_mul_ev (s := d) (by linarith) p

theorem memLp_pd_br (hd : 2 ≤ d) (p : Poly d) (j : Fin d) : MemLp (pd (br p) j) 2 volume := by
  obtain ⟨C, hC, h⟩ := pd_br_le hd p
  rw [memLp_two_iff_integrable_sq (contDiff_pd (contDiff_br p) j).continuous.aestronglyMeasurable]
  refine ((integrable_om (s := 2 * sg d) (by linarith [(sg_spec hd).1])).const_mul (C ^ 2)).mono'
    ((contDiff_pd (contDiff_br p) j).continuous.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc _ ≤ (C * om x ^ sg d) ^ 2 := by gcongr; exact h x j
    _ = _ := by rw [mul_pow, ← Real.rpow_natCast (om x ^ sg d) 2, ← Real.rpow_mul (om_pos x).le]; congr 2; push_cast; ring

end NextOrder.Sphere

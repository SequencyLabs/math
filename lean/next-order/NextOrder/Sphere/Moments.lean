module

public import NextOrder.Sphere.Parts

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! weak eigenvalue equation -/

theorem om_two_nu (x : Pos d) : om x ^ 2 * (om x ^ nu d) ^ 2 = om x ^ d := by
  have h0 := om_pos x
  rw [← Real.rpow_natCast (om x ^ nu d) 2, ← Real.rpow_mul h0.le, ← Real.rpow_natCast (om x) 2, ← Real.rpow_add h0, ← Real.rpow_natCast (om x) d]
  congr 1; unfold nu; push_cast; ring

theorem br_mul_br (p q : Poly d) (x : Pos d) : om x ^ 2 * (br p x * br q x) = om x ^ d * ev (p * q) x := by
  rw [← om_two_nu]; simp only [br, ev, map_mul]; ring

theorem ev_add (p q : Poly d) (x : Pos d) : ev (p + q) x = ev p x + ev q x := by simp [ev]
theorem ev_sub (p q : Poly d) (x : Pos d) : ev (p - q) x = ev p x - ev q x := by simp [ev]
theorem ev_mul (p q : Poly d) (x : Pos d) : ev (p * q) x = ev p x * ev q x := by simp [ev]
theorem ev_C (a : ℝ) (x : Pos d) : ev (C a) x = a := by simp [ev]
theorem ev_X (i : Fin (d + 1)) (x : Pos d) : ev (X i) x = zeta x i := by simp [ev]
theorem ev_smul (a : ℝ) (p : Poly d) (x : Pos d) : ev (a • p) x = a * ev p x := by simp [ev, smul_eval]
theorem ev_sum {ι : Type*} (s : Finset ι) (p : ι → Poly d) (x : Pos d) : ev (∑ i ∈ s, p i) x = ∑ i ∈ s, ev (p i) x := by simp [ev]

theorem memLp_om_br (hd : 1 ≤ d) (p : Poly d) : MemLp (fun x : Pos d => om x * br p x) 2 volume := by
  have hc : Continuous fun x : Pos d => om x * br p x := continuous_om.mul (continuous_br p)
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (integrable_mom hd (p * p)).congr (.of_forall fun x => ?_)
  simp only
  rw [← br_mul_br]; ring

theorem memLp_om2_br (hd : 1 ≤ d) (p : Poly d) : MemLp (fun x : Pos d => om x ^ 2 * br p x) 2 volume := by
  refine ((memLp_om_br hd p).const_mul 2).mono (continuous_om.pow 2 |>.mul (continuous_br p)).aestronglyMeasurable (.of_forall fun x => ?_)
  have h0 := om_pos x
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos h0, abs_two]
  nlinarith [mul_nonneg h0.le (abs_nonneg (br p x)), om_le_two x]

theorem weak_eq (hd : 2 ≤ d) {r : ℝ} {p : Poly d} (h : Euler r p) {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ}
    (hf : IsWeakGradient f g) :
    ∑ j, ∫ x, pd (br p) j x * g j x = ∫ x, om x ^ 2 * (lam d r * br p x - br (lap p) x) * f x := by
  have h1 (j : Fin d) : Integrable fun x => pd (br p) j x * f x := (memLp_pd_br hd p j).integrable_mul hf.memLp
  have hd1 : 1 ≤ d := by omega
  have e := ibp (.of_weak hf) (fun j => contDiff_pd (contDiff_br p) j) (fun j => ?_) (fun j => (memLp_pd_br hd p j).integrable_mul (hf.memLp_grad j)) ?_
  · rw [e, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [laplace_br h]; ring
  · refine (h1 j).bdd_mul (c := (2 : ℝ) ^ (1 / 2 : ℝ)) (continuous_om.rpow_const fun x => .inl (om_pos x).ne').aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (om_pos x).le _)]
    exact Real.rpow_le_rpow (om_pos x).le (om_le_two x) (by norm_num)
  · have h2 := ((memLp_om2_br hd1 (lap p)).sub ((memLp_om2_br hd1 p).const_mul (lam d r))).integrable_mul hf.memLp
    refine h2.congr (.of_forall fun x => ?_)
    simp only [laplace_br h, Pi.mul_apply, Pi.sub_apply]; ring

theorem form_br (hd : 2 ≤ d) {r : ℝ} {p : Poly d} (h : Euler r p) (q : Poly d) :
    ∑ j, ∫ x, pd (br p) j x * pd (br q) j x = mom ((C (lam d r) * p - lap p) * q) := by
  have hd1 : 1 ≤ d := by omega
  have key (x : Pos d) : om x ^ d * ev ((C (lam d r) * p - lap p) * q) x = -((∑ j, pd (pd (br p) j) j x) * br q x) := by
    rw [laplace_br h, ← br_mul_br]
    simp only [br, ev_sub, ev_mul, ev_C]; ring
  have e := ibp (.of_contDiff (contDiff_br q)) (fun j => contDiff_pd (contDiff_br p) j) (fun j => ?_) (fun j => (memLp_pd_br hd p j).integrable_mul (memLp_pd_br hd q j)) ?_
  · rw [e, mom, ← integral_neg]
    simp_rw [key]
  · obtain ⟨C, hC, h1⟩ := pd_br_le hd p
    obtain ⟨a, ha, h2⟩ := ev_bounded q
    refine ((integrable_om (s := nu d + sg d + 1 / 2) (sg_spec hd).2.1).const_mul (C * a)).mono'
      ((continuous_om.rpow_const fun x => .inl (om_pos x).ne').mul ((contDiff_pd (contDiff_br p) j).continuous.mul (continuous_br q))).aestronglyMeasurable (.of_forall fun x => ?_)
    have h0 := om_pos x
    have hv : 0 < om x ^ nu d := Real.rpow_pos_of_pos h0 _
    have hw : 0 < om x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw, br, abs_mul, abs_of_pos hv, Real.rpow_add h0, Real.rpow_add h0]
    calc _ ≤ om x ^ (1 / 2 : ℝ) * ((C * om x ^ sg d) * (om x ^ nu d * a)) := by
          gcongr
          · exact h1 x j
          · exact h2 x
      _ = _ := by ring
  · refine (integrable_mom hd1 ((Sphere.lap p - MvPolynomial.C (lam d r) * p) * q)).congr (.of_forall fun x => ?_)
    simp only [laplace_br h, ← br_mul_br]
    simp only [br, ev_sub, ev_mul, ev_C]; ring

/-! the moment functional -/

theorem mom_add (hd : 1 ≤ d) (p q : Poly d) : mom (p + q) = mom p + mom q := by
  simp only [mom, ev_add, mul_add]
  exact integral_add (integrable_mom hd p) (integrable_mom hd q)
theorem mom_smul (a : ℝ) (p : Poly d) : mom (a • p) = a * mom p := by
  simp only [mom, ev_smul]
  rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by simp only; ring)
theorem mom_C_mul (a : ℝ) (p : Poly d) : mom (C a * p) = a * mom p := by
  rw [← smul_eq_C_mul, mom_smul]
theorem mom_sub (hd : 1 ≤ d) (p q : Poly d) : mom (p - q) = mom p - mom q := by
  simp only [mom, ev_sub, mul_sub]
  exact integral_sub (integrable_mom hd p) (integrable_mom hd q)
theorem mom_sum (hd : 1 ≤ d) {ι : Type*} (s : Finset ι) (p : ι → Poly d) : mom (∑ i ∈ s, p i) = ∑ i ∈ s, mom (p i) := by
  simp only [mom, ev_sum, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_mom hd (p i)
theorem mom_congr {p q : Poly d} (h : ∀ x : Pos d, ev p x = ev q x) : mom p = mom q := by simp only [mom, h]
theorem mom_mul_self_nonneg (p : Poly d) : 0 ≤ mom (p * p) :=
  integral_nonneg fun x => by simp only [ev_mul]; exact mul_nonneg (pow_nonneg (om_pos x).le _) (mul_self_nonneg _)
theorem ev_eq_zero_of_mom (hd : 1 ≤ d) {p : Poly d} (h : mom (p * p) = 0) (x : Pos d) : ev p x = 0 := by
  have hc : Continuous fun x : Pos d => om x ^ d * ev (p * p) x := (continuous_om.pow d).mul (continuous_ev _)
  have h0 : ∀ x : Pos d, 0 ≤ om x ^ d * ev (p * p) x := fun x => by
    simp only [ev_mul]; exact mul_nonneg (pow_nonneg (om_pos x).le _) (mul_self_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg h0 (integrable_mom hd _)).1 h
  have h2 : (fun x : Pos d => om x ^ d * ev (p * p) x) = 0 := (hc.ae_eq_iff_eq volume continuous_zero).1 h1
  have h3 := congrFun h2 x
  simp only [ev_mul, Pi.zero_apply, mul_eq_zero, or_self] at h3
  exact h3.resolve_left (pow_pos (om_pos x) _).ne'

/-- symmetry of `T` -/
theorem mom_symm (hd : 2 ≤ d) {r s : ℝ} {p q : Poly d} (hp : Euler r p) (hq : Euler s q) :
    mom ((C (lam d r) * p - lap p) * q) = mom (p * (C (lam d s) * q - lap q)) := by
  rw [mul_comm p, ← form_br hd hp q, ← form_br hd hq p]
  simp_rw [mul_comm]

theorem sum_X_sq (x : Pos d) : ev (∑ i, X i ^ 2 : Poly d) x = 1 := by
  simp only [Fin.sum_univ_succ, pow_two, ev_add, ev_sum, ev_mul, ev_X]
  have := sum_sq x
  simp only [pow_two] at this
  linarith

end NextOrder.Sphere

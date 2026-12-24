module

public import NextOrder.Fourth.Gauss.Comparison
public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G5

/-!
# The phase of the regular solution along the path

Nodes Q2b, Q2d of Theorem G; `notes/plan4/REPAIRS.md`, Section 2, items 1 and 2.  The comparison is
used twice: from the distant zero `X` to `X/4` on the real axis, where only the growing solution
survives, and then along the path `C_{X/4}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Complex

namespace NextOrder.Fourth.Gauss.G1

/-! ### Real points -/

/-- `p` on the real axis. -/
noncomputable def pr (κ lam x : ℝ) : ℝ := lam + κ * x - x * Real.exp (-x)

theorem pp_ofReal (κ lam x : ℝ) : pp κ lam x = (pr κ lam x : ℂ) := by
  rw [pp, pr]; push_cast; rfl

theorem quot_ofReal (κ lam x : ℝ) :
    pp κ lam x / (x : ℂ) ^ 2 = ((pr κ lam x / x ^ 2 : ℝ) : ℂ) := by
  rw [pp_ofReal]; push_cast; rfl

theorem rp_ofReal {κ lam x : ℝ} (h : 0 ≤ pr κ lam x / x ^ 2) :
    rp κ lam x = ((x * √(pr κ lam x / x ^ 2) : ℝ) : ℂ) := by
  rw [rp, quot_ofReal, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h,
    ← Real.sqrt_eq_rpow, ← ofReal_mul]

theorem dpp_ofReal (κ x : ℝ) :
    dpp κ x = ((2 * x * (κ - Real.exp (-x) * (1 - x)) : ℝ) : ℂ) := by
  rw [dpp]; push_cast; rfl

theorem pr_pos_right {κ lam x : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hx : xc κ lam ≤ x) : 0 < pr κ lam x / x ^ 2 := by
  have := re_pp_div_pos (τ := x) hκ (by linarith) hl hl1 h (by simpa using hx)
    (by simpa using Real.pi_pos.le)
  rwa [quot_ofReal, ofReal_re] at this

theorem pr_pos_left {κ lam : ℝ} (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) :
    0 < pr κ lam (-2) / (-2) ^ 2 := by
  have h1 : 1 < Real.exp (-(-2)) := by rw [Real.one_lt_exp_iff]; norm_num
  rw [pr]
  apply div_pos <;> linarith

/-- The quotient of the two components of the solution is real at real points. -/
theorem im_ze_div_om {m ħ κ lam x : ℝ} {f : ℂ → ℂ} (hq : 0 < pr κ lam x / x ^ 2)
    (h0 : (f x).im = 0) (h1 : (deriv f x).im = 0) :
    (ze m ħ κ lam f x / om m κ lam f x).im = 0 := by
  have e0 : f x = ((f x).re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have e1 : deriv f x = ((deriv f x).re : ℂ) := Complex.ext (by simp) (by simp [h1])
  have e : ze m ħ κ lam f x / om m κ lam f x =
      -(2 * x * deriv f x + (m + dpp κ x / pp κ lam x / 4 + rp κ lam x / ħ) * f x) / rp κ lam x /
        f x := by
    rw [ze, om]
    have := Complex.exp_ne_zero (ex m κ lam x)
    by_cases h2 : f x = 0
    · simp [h2]
    by_cases h3 : rp κ lam x = 0
    · simp [h3]
    field_simp
  rw [e, e0, e1, rp_ofReal hq.le, dpp_ofReal, pp_ofReal]
  norm_cast

theorem im_ex_right {m κ lam x : ℝ} (hx : 0 < x) (hq : 0 < pr κ lam x / x ^ 2) :
    (ex m κ lam x).im = 0 := by
  have h1 : (log (-I * x)).im = -(Real.pi / 2) := by
    rw [log_im, mul_comm, arg_ofReal_mul hx, arg_neg_I]
  have h2 : (log (pp κ lam x / (x : ℂ) ^ 2)).im = 0 := by
    rw [quot_ofReal, log_im, arg_ofReal_of_nonneg hq.le]
  have e : ex m κ lam x = (((m + 1) / 2 : ℝ) : ℂ) * (log (-I * x) + ((Real.pi / 2 : ℝ) : ℂ) * I) +
      ((1 / 4 : ℝ) : ℂ) * log (pp κ lam x / (x : ℂ) ^ 2) := by
    rw [ex]; push_cast; ring
  rw [e, add_im, im_ofReal_mul, im_ofReal_mul, h2, add_im, h1, im_ofReal_mul, I_im]
  ring

theorem im_ex_left {m κ lam : ℝ} (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) :
    (ex m κ lam ((-2 : ℝ) : ℂ)).im = (m + 1) / 2 * Real.pi := by
  have h1 : (log (-I * ((-2 : ℝ) : ℂ))).im = Real.pi / 2 := by
    rw [log_im, show -I * ((-2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * I by push_cast; ring,
      arg_ofReal_mul two_pos, arg_I]
  have h2 : (log (pp κ lam ((-2 : ℝ) : ℂ) / ((-2 : ℝ) : ℂ) ^ 2)).im = 0 := by
    rw [quot_ofReal, log_im, arg_ofReal_of_nonneg (pr_pos_left hκ1 hl).le]
  have e : ex m κ lam ((-2 : ℝ) : ℂ) =
      (((m + 1) / 2 : ℝ) : ℂ) * (log (-I * ((-2 : ℝ) : ℂ)) + ((Real.pi / 2 : ℝ) : ℂ) * I) +
      ((1 / 4 : ℝ) : ℂ) * log (pp κ lam ((-2 : ℝ) : ℂ) / ((-2 : ℝ) : ℂ) ^ 2) := by
    rw [ex]; push_cast; ring
  rw [e, add_im, im_ofReal_mul, im_ofReal_mul, h2, add_im, h1, im_ofReal_mul, I_im]
  ring

/-! ### The growth of `Re Z` -/

theorem dz_eq {ħ κ lam : ℝ} {τ : ℂ} (hτ : τ ≠ 0) :
    dz ħ κ lam τ = -(((1 / (2 * ħ) : ℝ) : ℂ) * (pp κ lam τ / τ ^ 2) ^ (2⁻¹ : ℂ)) := by
  rw [dz, rp, show (1 / 2 : ℂ) = 2⁻¹ by norm_num]
  push_cast
  by_cases hħ : (ħ : ℂ) = 0
  · simp [hħ]
  field_simp

theorem quot_eq_zz {κ lam : ℝ} {τ : ℂ} (hτ : τ ≠ 0) : pp κ lam τ / τ ^ 2 = zz κ lam τ := by
  rw [pp, zz]; field_simp

theorem re_top {ħ κ lam : ℝ} {τ : ℂ} (hħ : 0 < ħ) (hτ : τ ≠ 0) :
    0 ≤ (-1 * dz ħ κ lam τ).re := by
  rw [dz_eq hτ, neg_one_mul, neg_neg, re_ofReal_mul, cpow_inv_two_re]
  positivity

theorem re_left {ħ κ lam : ℝ} {τ : ℂ} (hħ : 0 < ħ) (hτ : τ ≠ 0) (h : (zz κ lam τ).im < 0) :
    0 ≤ (-I * dz ħ κ lam τ).re := by
  rw [dz_eq hτ, neg_mul_neg, mul_left_comm, re_ofReal_mul, I_mul_re, quot_eq_zz hτ,
    cpow_inv_two_im_eq_neg_sqrt h, neg_neg]
  positivity

theorem norm_dz_le {s κ lam X t : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hX : 1 ≤ X) (hX2 : 200 * s ^ 2 ≤ X) :
    ‖dz (1 / s) κ lam (X + t * I)‖ ≤ 1 / 14 := by
  set τ : ℂ := X + t * I with hτd
  have h1 : X ≤ ‖τ‖ := by
    have := (le_abs_self _).trans (abs_re_le_norm τ)
    simpa [hτd] using this
  have h0 : 0 < ‖τ‖ := by linarith
  have hτ : τ ≠ 0 := norm_pos_iff.1 h0
  have h2 : ‖pp κ lam τ‖ ≤ 4 * ‖τ‖ := by
    have e1 : ‖cexp (-τ)‖ ≤ 1 := by
      rw [hτd, norm_exp_tau]; exact Real.exp_le_one_iff.2 (by linarith)
    rw [pp]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hκ, Real.norm_of_nonneg hl]
    nlinarith
  have h3 : 14 * s ≤ √‖τ‖ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have h4 : √‖pp κ lam τ‖ ≤ 2 * √‖τ‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h0.le]; linarith
  have h5 := Real.sq_sqrt h0.le
  rw [dz, norm_neg, norm_div, norm_rp hτ, norm_mul, norm_mul, norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h6 : 0 < √‖τ‖ := Real.sqrt_pos.2 h0
  have h7 : 14 * s * √‖τ‖ ≤ ‖τ‖ := by nlinarith
  calc √‖pp κ lam τ‖ ≤ 2 * √‖τ‖ := h4
    _ = 1 / 14 * (2 * (1 / s) * (14 * s * √‖τ‖)) := by field_simp
    _ ≤ _ := by gcongr

theorem isPath {κ lam X : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) (hX : xc κ lam ≤ X) :
    Path κ lam (len X) (pth X) (dpth X) {Real.pi, Real.pi + X + 2} := by
  have hx10 := (xc_ge h (by linarith)).trans hX
  refine ⟨by rw [len]; linarith [Real.pi_pos], (Set.toFinite _).countable,
    (continuous_pth X).continuousOn, intervalIntegrable_dpth X _ _, fun t ht => ?_, fun t ht => ?_,
    fun t ht => good_of_mem hκ hκ1 hl hl1 h hX (pth_mem (by linarith) ht)⟩
  · have := ht.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at this
    exact hasDerivAt_pth (by linarith) this.1 this.2
  · have := ht.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at this
    exact continuousAt_dpth this.1 this.2

theorem ZZ_sub {ħ κ lam T : ℝ} {γ γ' : ℝ → ℂ} {S : Set ℝ} (hħ : ħ ≠ 0) (h : Path κ lam T γ γ' S)
    {a t : ℝ} (ha : a ∈ Icc 0 T) (ht : t ∈ Icc a T) :
    IntervalIntegrable (fun u => (γ' u * dz ħ κ lam (γ u)).re) volume a t ∧
    (ZZ ħ κ lam γ γ' t - ZZ ħ κ lam γ γ' a).re = ∫ u in a..t, (γ' u * dz ħ κ lam (γ u)).re := by
  have h1 := h.integrable fun t ht => continuousAt_dz hħ (h.good t ht)
  have h2 (b c : ℝ) (hb : b ∈ Icc 0 T) (hc : c ∈ Icc 0 T) :
      IntervalIntegrable (fun u => γ' u * dz ħ κ lam (γ u)) volume b c := by
    refine h1.mono_set ?_
    rw [uIcc_of_le h.T_nonneg]
    exact uIcc_subset_Icc hb hc
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.T_nonneg⟩
  have ht' : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  refine ⟨?_, ?_⟩
  · have := h2 a t ha ht'
    exact ⟨this.1.re, this.2.re⟩
  · rw [ZZ, ZZ, intervalIntegral.integral_interval_sub_left (h2 0 t h0 ht') (h2 0 a h0 ha)]
    exact (reCLM.intervalIntegral_comp_comm (h2 a t ha ht')).symm

/-- `Re Z` increases along the path, up to a small number. -/
theorem ZZ_path {s κ lam X : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) (hX : xc κ lam ≤ X) (hX2 : 200 * s ^ 2 ≤ X) :
    ∀ a ∈ Icc 0 (len X), ∀ t ∈ Icc a (len X),
      -(1 / 4) ≤
        (ZZ (1 / s) κ lam (pth X) (dpth X) t - ZZ (1 / s) κ lam (pth X) (dpth X) a).re := by
  intro a ha t ht
  have hx10 := (xc_ge h (by linarith)).trans hX
  have hpi := Real.pi_pos
  have hP := isPath hκ hκ1 hl hl1 h hX
  have hħ : 0 < 1 / s := by positivity
  obtain ⟨i1, e1⟩ := ZZ_sub hħ.ne' hP ha ht
  rw [e1]
  set w : ℝ → ℝ := fun u => if u ≤ Real.pi then 1 / 14 else 0 with hw
  have hwi (b c : ℝ) : IntervalIntegrable w volume b c := by
    have hm : Measurable w := Measurable.ite measurableSet_Iic measurable_const measurable_const
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t => ?_
    simp only [hw]; split_ifs <;> norm_num
  have hw0 (u : ℝ) : 0 ≤ w u := by simp only [hw]; split_ifs <;> norm_num
  have h1 : ∫ u in a..t, -w u ≤ ∫ u in a..t, (dpth X u * dz (1 / s) κ lam (pth X u)).re := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hwi a t).neg i1 fun u hu => ?_
    have hu0 : 0 < u := ha.1.trans_lt hu.1
    have hu1 : u < len X := hu.2.trans_le ht.2
    rcases le_or_gt u Real.pi with c1 | c1
    · simp only [hw, ite_eq_left c1, dpth, pth_one (by linarith : -2 ≤ X) c1]
      have := norm_dz_le (t := u) hs hκ hκ1 hl hl1 (by linarith) hX2
      have h2 := (abs_re_le_norm (I * dz (1 / s) κ lam (X + u * I)))
      rw [norm_mul, norm_I, one_mul] at h2
      linarith [abs_le.1 (h2.trans this)]
    simp only [hw, ite_eq_right c1.not_ge, neg_zero]
    rcases le_or_gt u (Real.pi + X + 2) with c2 | c2
    · simp only [dpth, ite_eq_right c1.not_ge, ite_eq_left c2]
      exact re_top hħ (hP.good u ⟨hu0.le, hu1.le⟩).ne
    · simp only [dpth, ite_eq_right c1.not_ge, ite_eq_right c2.not_ge]
      refine re_left hħ (hP.good u ⟨hu0.le, hu1.le⟩).ne ?_
      rw [pth_three (by linarith) c2.le]
      refine im_zz_left hκ hl1 ⟨by linarith, ?_⟩
      rw [len]; linarith
  have h2 : ∫ u in a..t, w u ≤ ∫ u in (0 : ℝ)..len X, w u :=
    intervalIntegral.integral_mono_interval ha.1 ht.1 ht.2 (Eventually.of_forall hw0) (hwi _ _)
  have h3 : ∫ u in (0 : ℝ)..len X, w u = Real.pi / 14 := by
    rw [integral_split (h1 := fun _ => 1 / 14) (h2 := fun _ => 0) (h3 := fun _ => 0)
      (by linarith : -2 ≤ X) (hwi _ _) (fun u hu => by simp only [hw, ite_eq_left hu.2.le])
      (fun u hu => by simp only [hw, ite_eq_right hu.1.not_ge]) (fun u hu => by
        have : ¬ u ≤ Real.pi := by linarith [hu.1]
        simp only [hw, ite_eq_right this])]
    simp; ring
  rw [intervalIntegral.integral_neg] at h1
  linarith [Real.pi_lt_d2]

/-! ### The period of the residual -/

theorem continuousOn_mono {κ lam : ℝ} {U : Set ℂ} (hU : ∀ τ ∈ U, Good κ lam τ) (a b : ℕ) (n : ℤ) :
    ContinuousOn (mono a b n κ lam) U := by
  intro τ hτ
  have h := hU τ hτ
  have h1 : ContinuousAt (fun τ : ℂ => cexp (-(b : ℂ) * τ) * τ ^ a) τ := by fun_prop
  exact (h1.mul ((hasDerivAt_rp h).continuousAt.zpow₀ n (Or.inl h.rp_ne))).continuousWithinAt

theorem perAt_sum {ι : Type*} (J : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℂ) {X : ℝ} (hX : -2 ≤ X)
    (hf : ∀ i ∈ J, ContinuousOn (f i) (pathSet X)) (h0 : ∀ τ ∈ pathSet X, τ ≠ 0) :
    perAt (fun τ => ∑ i ∈ J, (c i : ℂ) * f i τ) X = ∑ i ∈ J, c i * perAt (f i) X := by
  have h1 (i : ι) (hi : i ∈ J) : ContinuousOn (fun τ => f i τ / (2 * τ)) (pathSet X) :=
    (hf i hi).div (continuousOn_const.mul continuousOn_id) fun τ hτ =>
      mul_ne_zero two_ne_zero (h0 τ hτ)
  have h2 : (fun τ => (∑ i ∈ J, (c i : ℂ) * f i τ) / (2 * τ)) =
      fun τ => ∑ i ∈ J, (c i : ℂ) * (f i τ / (2 * τ)) := by
    funext τ
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : side (fun τ => ∑ i ∈ J, (c i : ℂ) * (f i τ / (2 * τ))) X =
      ∑ i ∈ J, (c i : ℂ) * side (fun τ => f i τ / (2 * τ)) X := by
    rw [← integral_pth hX (F := fun τ => ∑ i ∈ J, (c i : ℂ) * (f i τ / (2 * τ)))
      (continuousOn_finsetSum _ fun i hi => continuousOn_const.mul (h1 i hi))]
    simp only [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i hi => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← integral_pth hX (h1 i hi), ← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    · exact intervalIntegrable_pth hX (continuousOn_const.mul (h1 i hi))
  simp only [perAt]
  rw [h2, h3, im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [im_ofReal_mul]; ring

/-- Sums of the standard integrands have the same period for all right ends. -/
theorem perAt_comb {ι : Type*} (J : Finset ι) (c : ι → ℝ) (a b : ι → ℕ) (n : ℤ) {κ lam X : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (h : 0 < κ + lam)
    (hX : xc κ lam ≤ X) {F : ℂ → ℂ}
    (hF : F = fun τ => ∑ i ∈ J, (c i : ℂ) * mono (a i) (b i) n κ lam τ) :
    perAt F X = per κ lam F := by
  have hx10 := xc_ge h (by linarith)
  have key (Y : ℝ) (hY : xc κ lam ≤ Y) :
      perAt F Y = ∑ i ∈ J, c i * per κ lam (mono (a i) (b i) n κ lam) := by
    have hg (τ : ℂ) (hτ : τ ∈ pathSet Y) := good_of_mem hκ hκ1 hl hl1 h hY hτ
    rw [hF, perAt_sum J c _ (by linarith) (fun i _ => continuousOn_mono hg _ _ _)
      fun τ hτ => (hg τ hτ).ne]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [perAt_eq_per _ _ _ hκ (by linarith) hl hl1 h hY]
  rw [per, key X hX, key _ le_rfl]

theorem perAt_act {κ lam X : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hX : xc κ lam ≤ X) :
    perAt (fun τ => -rp κ lam τ) X = act κ lam + √lam / 2 := by
  rw [perAt_comb (Finset.univ : Finset (Fin 1)) (fun _ => -1) (fun _ => 0) (fun _ => 0) 1 hκ hκ1 hl
    hl1 h hX (by funext τ; simp [mono]), act]
  ring

theorem perAt_act2 {κ lam X : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : 0 < κ + lam) (hX : xc κ lam ≤ X) :
    perAt (fun τ => -(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5)) X = act2 κ lam := by
  rw [perAt_comb (Finset.univ : Finset (Fin 6))
    ![-κ ^ 2 / 8, κ / 4, -κ / 4, -1 / 8, 1 / 4, -1 / 8] ![2, 2, 3, 2, 3, 4] ![0, 1, 1, 2, 2, 2]
    (-5) hκ hκ1 hl hl1 h hX ?_, act2]
  funext τ
  have e2 : cexp (-((2 : ℕ) : ℂ) * τ) = cexp (-τ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have e1 : cexp (-((1 : ℕ) : ℂ) * τ) = cexp (-τ) := by congr 1; push_cast; ring
  have e0 : cexp (-((0 : ℕ) : ℂ) * τ) = 1 := by simp
  have e5 : rp κ lam τ ^ (-5 : ℤ) = (rp κ lam τ ^ 5)⁻¹ := by
    rw [zpow_neg]; norm_cast
  simp only [Fin.sum_univ_succ, mono, dpp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty,
    e0, e1, e2, e5]
  push_cast
  ring

/-- The antiderivative that separates `Q/√p` from the integrand of `act2`. -/
theorem hasDerivAt_total {κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    HasDerivAt (fun τ => dpp κ τ / rp κ lam τ ^ 3)
      ((ddp κ τ / rp κ lam τ ^ 3 - 3 / 2 * (dpp κ τ) ^ 2 / rp κ lam τ ^ 5) / (2 * τ)) τ := by
  have hτ := h.ne
  have hr := h.rp_ne
  refine ((hasDerivAt_dpp' κ hτ).div ((hasDerivAt_rp h).pow 3) (pow_ne_zero 3 hr)).congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem gg_eq {ħ κ lam : ℝ} {τ : ℂ} (h : Good κ lam τ) :
    gg ħ κ lam τ = ((-(2 * ħ) : ℝ) : ℂ) * (-(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5) / (2 * τ)) +
      ((ħ / 4 : ℝ) : ℂ) *
        ((ddp κ τ / rp κ lam τ ^ 3 - 3 / 2 * (dpp κ τ) ^ 2 / rp κ lam τ ^ 5) / (2 * τ)) := by
  have hτ := h.ne
  have hr := h.rp_ne
  rw [gg, qq, ← rp_sq' κ lam hτ]
  push_cast
  field_simp
  ring

theorem Path.ftc {κ lam T : ℝ} {γ γ' : ℝ → ℂ} {S : Set ℝ} (h : Path κ lam T γ γ' S) {F F' : ℂ → ℂ}
    (hF : ∀ τ, Good κ lam τ → HasDerivAt F (F' τ) τ)
    (hF' : ∀ τ, Good κ lam τ → ContinuousAt F' τ) :
    ∫ t in (0 : ℝ)..T, γ' t * F' (γ t) = F (γ T) - F (γ 0) := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le (fun t => F (γ t)) _ h.T_nonneg h.countable
    (fun t ht => ?_) (fun t ht => ?_) (h.integrable fun t ht => hF' _ (h.good t ht))
  · exact (hF _ (h.good t ht)).continuousAt.comp_continuousWithinAt (h.cont t ht)
  · refine ((hF _ (h.good t (Ioo_subset_Icc_self ht.1))).comp_of_eq t (h.deriv t ht)
      rfl).congr_deriv ?_
    ring

theorem im_total {κ lam x : ℝ} (hq : 0 < pr κ lam x / x ^ 2) :
    (dpp κ x / rp κ lam x ^ 3).im = 0 := by
  rw [dpp_ofReal, rp_ofReal hq.le, ← ofReal_pow, ← ofReal_div, ofReal_im]

theorem pth_zero {X : ℝ} (hX : -2 ≤ X) : pth X 0 = X := by
  rw [pth_one hX Real.pi_pos.le]; simp

theorem pth_len {X : ℝ} (hX : -2 ≤ X) : pth X (len X) = ((-2 : ℝ) : ℂ) := by
  rw [pth_three hX (by rw [len]; linarith [Real.pi_pos])]; simp

/-- **The first-order term is `I₂`.** -/
theorem im_gg {ħ κ lam X : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) (hX : xc κ lam ≤ X) :
    (∫ t in (0 : ℝ)..len X, dpth X t * gg ħ κ lam (pth X t)).im =
      -(2 * ħ) * (Real.pi * act2 κ lam) := by
  have hx10 := (xc_ge h (by linarith)).trans hX
  have hP := isPath hκ hκ1 hl hl1 h hX
  have hr (τ : ℂ) (hτ : Good κ lam τ) : ContinuousAt (rp κ lam) τ := (hasDerivAt_rp hτ).continuousAt
  have hd (τ : ℂ) : ContinuousAt (dpp κ) τ := (hasDerivAt_dpp κ τ).continuousAt
  have hdd (τ : ℂ) : ContinuousAt (ddp κ) τ := by unfold ddp; fun_prop
  have h2 (τ : ℂ) : ContinuousAt (fun τ : ℂ => 2 * τ) τ := by fun_prop
  have c1 (τ : ℂ) (hτ : Good κ lam τ) :
      ContinuousAt (fun τ => -(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5) / (2 * τ)) τ :=
    ((((hd τ).pow 2).neg.div₀ (continuousAt_const.mul ((hr τ hτ).pow 5))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hτ.rp_ne))).div₀ (h2 τ)
      (mul_ne_zero two_ne_zero hτ.ne))
  have c2 (τ : ℂ) (hτ : Good κ lam τ) : ContinuousAt (fun τ =>
      (ddp κ τ / rp κ lam τ ^ 3 - 3 / 2 * (dpp κ τ) ^ 2 / rp κ lam τ ^ 5) / (2 * τ)) τ :=
    ((((hdd τ).div₀ ((hr τ hτ).pow 3) (pow_ne_zero _ hτ.rp_ne)).sub
      ((continuousAt_const.mul ((hd τ).pow 2)).div₀ ((hr τ hτ).pow 5)
        (pow_ne_zero _ hτ.rp_ne))).div₀ (h2 τ) (mul_ne_zero two_ne_zero hτ.ne))
  have e1 : ∫ t in (0 : ℝ)..len X, dpth X t * gg ħ κ lam (pth X t) =
      ((-(2 * ħ) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..len X, dpth X t *
        (-(dpp κ (pth X t)) ^ 2 / (32 * rp κ lam (pth X t) ^ 5) / (2 * pth X t))) +
      ((ħ / 4 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..len X, dpth X t *
        ((ddp κ (pth X t) / rp κ lam (pth X t) ^ 3 -
          3 / 2 * (dpp κ (pth X t)) ^ 2 / rp κ lam (pth X t) ^ 5) / (2 * pth X t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hP.T_nonneg] at ht
      simp only [gg_eq (hP.good t ht)]
      ring
    · exact (hP.integrable fun t ht => c1 _ (hP.good t ht)).const_mul _
    · exact (hP.integrable fun t ht => c2 _ (hP.good t ht)).const_mul _
  have e2 := integral_pth (X := X) (by linarith)
    (F := fun τ => -(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5) / (2 * τ)) fun τ hτ =>
      (c1 τ (good_of_mem hκ hκ1 hl hl1 h hX hτ)).continuousWithinAt
  have e3 := hP.ftc (F := fun τ => dpp κ τ / rp κ lam τ ^ 3) (fun τ hτ => hasDerivAt_total hτ) c2
  have e4 := perAt_act2 hκ hκ1 hl hl1 h hX
  rw [perAt, div_eq_iff Real.pi_ne_zero] at e4
  rw [e1, e2, e3, add_im, im_ofReal_mul, im_ofReal_mul, e4, sub_im, pth_zero (by linarith),
    pth_len (by linarith), im_total (pr_pos_left hκ1 hl),
    im_total (pr_pos_right hκ hκ1 hl hl1 h hX)]
  ring

/-- The imaginary part of `Z` at the end of the path is the action. -/
theorem im_ZZ {s κ lam X : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : 0 < κ + lam) (hX : xc κ lam ≤ X) :
    (ZZ (1 / s) κ lam (pth X) (dpth X) (len X)).im = s * Real.pi * (act κ lam + √lam / 2) := by
  have hx10 := (xc_ge h (by linarith)).trans hX
  have hħ : (1 / s : ℝ) ≠ 0 := by positivity
  have hg (τ : ℂ) (hτ : τ ∈ pathSet X) := good_of_mem hκ hκ1 hl hl1 h hX hτ
  have e4 := perAt_act hκ hκ1 hl hl1 h hX
  rw [perAt, div_eq_iff Real.pi_ne_zero] at e4
  rw [ZZ, integral_pth (by linarith) fun τ hτ => (continuousAt_dz hħ (hg τ hτ)).continuousWithinAt]
  have e1 : side (dz (1 / s) κ lam) X = (s : ℂ) * side (fun τ => -rp κ lam τ / (2 * τ)) X := by
    have e2 : dz (1 / s) κ lam = fun τ => (s : ℂ) * (-rp κ lam τ / (2 * τ)) := by
      funext τ
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      by_cases hτ : τ = 0
      · simp [dz, hτ]
      rw [dz]; push_cast; field_simp
    rw [e2]
    simp only [side, intervalIntegral.integral_const_mul]
    ring
  rw [e1, im_ofReal_mul, e4]
  ring

/-! ### The segment `[X/4, X]` -/

/-- On the axis, to the left of a distant zero, only the growing part survives. -/
theorem segment {s m κ lam X c E : ℝ} {f : ℂ → ℂ} (hs : 0 < s) (hlam : lam = (m * (1 / s)) ^ 2)
    (hf : Differentiable ℂ f)
    (hode : ∀ τ, 4 * ((1 / s : ℝ) : ℂ) ^ 2 * (τ * deriv (deriv f) τ + (m + 1) * deriv f τ) =
      (κ - cexp (-τ)) * f τ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hX : xc κ lam ≤ X / 4) (hc : 0 < c)
    (hp : ∀ x : ℝ, xc κ lam ≤ x → c * (x * κ) ≤ ‖pp κ lam x‖) (hX3 : 4 ≤ c * κ * X)
    (hlog : Real.log s ≤ s) (hE : ∀ x ∈ Icc (X / 4) X, ‖gg (1 / s) κ lam x‖ ≤ E / X)
    (hE1 : s⁻¹ ≤ E) (hE2 : E ≤ 1 / 1000) (h0 : f X = 0) :
    ‖((1 / s : ℝ) : ℂ) / 2 * ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ)‖ ≤
      26 * E * ‖om m κ lam f ((X / 4 : ℝ) : ℂ) +
        ((1 / s : ℝ) : ℂ) / 2 * ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ)‖ := by
  have h : 0 < κ + lam := by linarith
  have hx10 := (xc_ge h (by linarith)).trans hX
  have hX0 : 0 < X := by linarith
  have hħ : 0 < 1 / s := by positivity
  have hE0 : 0 < E := (inv_pos.2 hs).trans_le hE1
  set T := 3 * X / 4 with hT
  set γ : ℝ → ℂ := fun t => ((X - t : ℝ) : ℂ) with hγ
  set γ' : ℝ → ℂ := fun _ => -1 with hγ'
  have hin (t : ℝ) (ht : t ∈ Icc 0 T) : X - t ∈ Icc (X / 4) X :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hP : Path κ lam T γ γ' ∅ := by
    refine ⟨by positivity, countable_empty, by fun_prop, intervalIntegrable_const, fun t _ => ?_,
      fun t _ => continuousAt_const, fun t ht =>
        good_real hκ.le hκ1 hl hl1 h (hX.trans (hin t ht).1)⟩
    have : HasDerivAt γ ((-1 : ℝ) : ℂ) t := ((hasDerivAt_id t).const_sub X).ofReal_comp
    exact this.congr_deriv (by push_cast; rfl)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by positivity⟩
  have hTT : T ∈ Icc 0 T := ⟨by positivity, le_rfl⟩
  have hm : ∀ a ∈ Icc 0 T, ∀ t ∈ Icc a T,
      -(1 / 4) ≤ (ZZ (1 / s) κ lam γ γ' t - ZZ (1 / s) κ lam γ γ' a).re := by
    intro a ha t ht
    rw [(ZZ_sub hħ.ne' hP ha ht).2]
    have : 0 ≤ ∫ u in a..t, (γ' u * dz (1 / s) κ lam (γ u)).re :=
      intervalIntegral.integral_nonneg ht.1 fun u hu =>
        re_top hħ (hP.good u ⟨ha.1.trans hu.1, hu.2.trans ht.2⟩).ne
    linarith
  have hEi : ∫ t in (0 : ℝ)..T, ‖γ' t * gg (1 / s) κ lam (γ t)‖ ≤ E := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := E / X)
      (f := fun t => ‖γ' t * gg (1 / s) κ lam (γ t)‖) fun t ht => by
        rw [uIoc_of_le h0T.2] at ht
        rw [norm_norm, norm_mul, hγ', norm_neg, norm_one, one_mul]
        exact hE _ (hin t (Ioc_subset_Icc_self ht))
    refine ((le_abs_self _).trans this).trans ?_
    rw [sub_zero, abs_of_nonneg h0T.2, hT]
    calc E / X * (3 * X / 4) = 3 / 4 * E := by field_simp
      _ ≤ E := by linarith
  have cmp := compare hħ.ne' hlam hf hode hP hm hEi (hE2.trans (by norm_num)) T hTT
  -- the growth
  have hZ : ‖cexp (-2 * ZZ (1 / s) κ lam γ γ' T)‖ ≤ E := by
    have hZ0 : ZZ (1 / s) κ lam γ γ' 0 = 0 := intervalIntegral.integral_same
    obtain ⟨i1, e1⟩ := ZZ_sub hħ.ne' hP h0T hTT
    rw [hZ0, sub_zero] at e1
    have hq : 0 < c * κ / X := by positivity
    have low : ∫ _ in (0 : ℝ)..T, s / 2 * √(c * κ / X) ≤ (ZZ (1 / s) κ lam γ γ' T).re := by
      rw [e1]
      refine intervalIntegral.integral_mono_on h0T.2 intervalIntegrable_const i1 fun u hu => ?_
      have hu' := hin u hu
      have hx := hX.trans hu'.1
      have hx0 : 0 < X - u := by linarith [hu'.1]
      have hg := hP.good u hu
      have hr := pr_pos_right hκ.le hκ1 hl hl1 h hx
      have e2 : (γ' u * dz (1 / s) κ lam (γ u)).re =
          s / 2 * √(pr κ lam (X - u) / (X - u) ^ 2) := by
        have e3 : pp κ lam (γ u) / γ u ^ 2 =
            ((pr κ lam (X - u) / (X - u) ^ 2 : ℝ) : ℂ) := quot_ofReal _ _ _
        rw [dz_eq hg.ne, neg_one_mul, neg_neg, re_ofReal_mul, cpow_inv_two_re, e3, ofReal_re,
          norm_real, Real.norm_of_nonneg hr.le, add_self_div_two]
        congr 1; field_simp
      rw [e2]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      have h1 := hp _ hx
      have h2 : 0 < pr κ lam (X - u) := by
        rcases div_pos_iff.1 hr with h3 | h3
        · exact h3.1
        · exact absurd h3.2 (by positivity : 0 < (X - u) ^ 2).not_gt
      rw [pp_ofReal, norm_real, Real.norm_of_nonneg h2.le] at h1
      rw [div_le_div_iff₀ hX0 (by positivity)]
      calc c * κ * (X - u) ^ 2 = c * ((X - u) * κ) * (X - u) := by ring
        _ ≤ pr κ lam (X - u) * X := mul_le_mul h1 hu'.2 hx0.le h2.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at low
    have h3 : 2 ≤ X * √(c * κ / X) := by
      have h4 : X * √(c * κ / X) = √(c * κ * X) := by
        rw [show c * κ * X = X ^ 2 * (c * κ / X) by field_simp,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hX0.le]
      rw [h4]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h5 : 3 / 4 * s ≤ (ZZ (1 / s) κ lam γ γ' T).re := by
      refine le_trans ?_ low
      calc 3 / 4 * s = 3 / 8 * s * 2 := by ring
        _ ≤ 3 / 8 * s * (X * √(c * κ / X)) := by gcongr
        _ = _ := by rw [hT]; ring
    rw [Complex.norm_exp]
    refine le_trans ?_ hE1
    rw [← Real.exp_log (inv_pos.2 hs), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  -- the start
  have e0 : the m (1 / s) κ lam f γ γ' 0 = xii m (1 / s) κ lam f γ γ' 0 := by
    have : γ 0 = (X : ℂ) := by simp [hγ]
    rw [the, this, om, h0]; ring
  rw [e0] at cmp
  obtain ⟨c1, c2, -⟩ := cmp
  set a := xii m (1 / s) κ lam f γ γ' 0 with ha
  have b1 : ‖xii m (1 / s) κ lam f γ γ' T‖ ≤ 13 * E * ‖a‖ := by
    have := norm_le_norm_add_norm_sub' (xii m (1 / s) κ lam f γ γ' T)
      (cexp (-2 * ZZ (1 / s) κ lam γ γ' T) * a)
    rw [norm_mul] at this
    have h1 := mul_le_mul_of_nonneg_right hZ (norm_nonneg a)
    linarith
  have b2 : ‖a‖ / 2 ≤ ‖the m (1 / s) κ lam f γ γ' T‖ := by
    have := norm_le_norm_add_norm_sub (the m (1 / s) κ lam f γ γ' T) a
    have h1 := mul_le_mul_of_nonneg_right hE2 (norm_nonneg a)
    have h2 := norm_nonneg a
    linarith
  have b3 : ‖xii m (1 / s) κ lam f γ γ' T‖ ≤ 26 * E * ‖the m (1 / s) κ lam f γ γ' T‖ := by
    have := mul_le_mul_of_nonneg_left b2 hE0.le
    linarith
  have gT : γ T = ((X / 4 : ℝ) : ℂ) := by simp only [hγ, hT]; congr 1; ring
  have e1 : xii m (1 / s) κ lam f γ γ' T = ((1 / s : ℝ) : ℂ) / 2 *
      ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ) * cexp (-ZZ (1 / s) κ lam γ γ' T) := by
    rw [xii, gT]; ring
  have e2 : the m (1 / s) κ lam f γ γ' T = (om m κ lam f ((X / 4 : ℝ) : ℂ) +
      ((1 / s : ℝ) : ℂ) / 2 * ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ)) *
        cexp (-ZZ (1 / s) κ lam γ γ' T) := by
    rw [the, e1, gT]; ring
  rw [e1, e2, norm_mul, norm_mul (om m κ lam f _ + _), ← mul_assoc] at b3
  exact le_of_mul_le_mul_right b3 (norm_pos_iff.2 (Complex.exp_ne_zero _))

/-- Where `κ > e^{-τ}` the solution has at most one zero. -/
theorem ne_zero_right {m ħ κ a X : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (ha : 0 < a)
    (hκ : Real.exp (-a) < κ) (h0 : phi m ħ κ X = 0) :
    ∀ x ∈ Ico a X, phi m ħ κ (x : ℝ) ≠ 0 := by
  intro b hb hb0
  obtain ⟨hf, -, hode, hreal, -, -, -⟩ := phi_facts hm hħ
  have hf' := (hf κ).deriv
  set u : ℝ → ℝ := fun x => (phi m ħ κ x).re with hu
  set v : ℝ → ℝ := fun x => (deriv (phi m ħ κ) x).re with hv
  set w : ℝ → ℝ := fun x => (deriv (deriv (phi m ħ κ)) x).re with hw
  have du (x : ℝ) : HasDerivAt u (v x) x := (hf κ x).hasDerivAt.real_of_complex
  have dv (x : ℝ) : HasDerivAt v (w x) x := (hf' x).hasDerivAt.real_of_complex
  have eq (x : ℝ) : 4 * ħ ^ 2 * (x * w x + (m + 1) * v x) = (κ - Real.exp (-x)) * u x := by
    have h1 := congrArg re (hode κ x)
    have h2 : 4 * (ħ : ℂ) ^ 2 * (x * deriv (deriv (phi m ħ κ)) x + (m + 1) * deriv (phi m ħ κ) x) =
        ((4 * ħ ^ 2 : ℝ) : ℂ) * (((x : ℝ) : ℂ) * deriv (deriv (phi m ħ κ)) x +
          ((m + 1 : ℝ) : ℂ) * deriv (phi m ħ κ) x) := by push_cast; ring
    have h3 : ((κ : ℂ) - cexp (-(x : ℂ))) * phi m ħ κ x =
        ((κ - Real.exp (-x) : ℝ) : ℂ) * phi m ħ κ x := by push_cast; ring
    rw [h2, h3, re_ofReal_mul, re_ofReal_mul, add_re, re_ofReal_mul, re_ofReal_mul] at h1
    exact h1
  have b0 : 0 < b := ha.trans_le hb.1
  set G : ℝ → ℝ := fun x => x ^ (m + 1) * (u x * v x) with hG
  have dG (x : ℝ) (hx : 0 < x) : HasDerivAt G
      ((m + 1) * x ^ m * (u x * v x) + x ^ (m + 1) * (v x * v x + u x * w x)) x := by
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := m + 1) (Or.inl hx.ne')
    rw [add_sub_cancel_right] at h1
    exact h1.mul ((du x).mul (dv x))
  have mono : StrictMonoOn G (Icc b X) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (dG x (b0.trans_le hx.1)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := b0.trans hx.1
    rw [(dG x hx0).deriv, Real.rpow_add_one hx0.ne']
    have h1 : 0 < x ^ m := Real.rpow_pos_of_pos hx0 m
    have h2 : 0 < κ - Real.exp (-x) := by
      have : Real.exp (-x) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith [hb.1, hx.1])
      linarith
    have h3 : x * w x + (m + 1) * v x = (κ - Real.exp (-x)) / (4 * ħ ^ 2) * u x := by
      have := eq x
      field_simp
      linarith
    have h4 : (m + 1) * x ^ m * (u x * v x) + x ^ m * x * (v x * v x + u x * w x) =
        x ^ m * (x * v x ^ 2 + (κ - Real.exp (-x)) / (4 * ħ ^ 2) * u x ^ 2) := by
      linear_combination x ^ m * u x * h3
    rw [h4]
    refine mul_pos h1 ?_
    have h5 : 0 < (κ - Real.exp (-x)) / (4 * ħ ^ 2) := by positivity
    by_cases h6 : u x = 0
    · have h7 : phi m ħ κ x = 0 := Complex.ext h6 (hreal κ x)
      have h8 : v x ≠ 0 := fun h9 =>
        deriv_phi_ne_zero hm hħ hx0 h7 (Complex.ext h9 (deriv_phi_im hm hħ κ x))
      have : 0 < v x ^ 2 := by positivity
      rw [h6]
      have := mul_pos hx0 this
      linarith
    · have : 0 < u x ^ 2 := by positivity
      have := mul_pos h5 this
      have : 0 ≤ x * v x ^ 2 := by positivity
      linarith
  have h1 := mono ⟨le_rfl, hb.2.le⟩ ⟨hb.2.le, le_rfl⟩ hb.2
  have e1 : u b = 0 := by simp only [hu, hb0, zero_re]
  have e2 : u X = 0 := by simp only [hu, h0, zero_re]
  simp only [hG, e1, e2, zero_mul, mul_zero, lt_self_iff_false] at h1

end NextOrder.Fourth.Gauss.G1

namespace NextOrder.Fourth.Gauss

open G1

set_option maxHeartbeats 1000000 in
/-- **The phase of the regular solution along the path.**  If `φ` vanishes at a distant point `X`,
then along a path `C_{X'}` with `X₀ ≤ X' < X` it is close to the approximate solution
`τ^{-m/2} p^{-1/4} e^{Z}`, so the change of its argument is known up to `err`. -/
theorem wkb_phase : ∃ (K : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, ∀ m ≥ 0, (m / s) ^ 2 ≤ 1 → ∀ X₀ : ℝ,
    ∃ X₁ ≥ X₀, ∀ X ≥ X₁, ∀ κ ∈ Icc (del s) 1, phi m (1 / s) κ X = 0 →
    ∃ X' : ℝ, X₀ ≤ X' ∧ X' < X ∧ (∀ τ ∈ pathSet X', phi m (1 / s) κ τ ≠ 0) ∧
      (∀ x ∈ Ico X' X, phi m (1 / s) κ (x : ℝ) ≠ 0) ∧
      (side (fun τ => deriv (phi m (1 / s) κ) τ / phi m (1 / s) κ τ) X').im / Real.pi + 1 / 2 ≤
        s * act κ ((m / s) ^ 2) + act2 κ ((m / s) ^ 2) / s + err K s κ ((m / s) ^ 2) := by
  obtain ⟨c, hc, hp⟩ := pp_lower
  obtain ⟨C, hC, hEb⟩ := err_bound
  have hC0 : 0 < C := by linarith
  have ev1 : ∀ᶠ s : ℝ in atTop, 2 ≤ Real.log s :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have ev2 : ∀ᶠ s : ℝ in atTop, 10 * C ^ 2 ≤ Real.log s :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev3 : ∀ᶠ s : ℝ in atTop, Real.log s ^ 3 ≤ 1 / (1000 * C) * s ^ (1 / 5 : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 5) 3 (by norm_num)).bound
      (show 0 < 1 / (1000 * C) by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with s hs hs1
    have h2 : 0 ≤ Real.log s := Real.log_nonneg hs1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
    rw [← Real.rpow_natCast]
    exact_mod_cast hs
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (eventually_ge_atTop 1))))
  refine ⟨7, s₀, ?_⟩
  intro s hs m hm hlam1 X₀
  obtain ⟨hs2, hs3, hs4, hs1⟩ := hs₀ s hs
  have hs0 : 0 < s := by linarith
  have hd : 0 < del s := Real.rpow_pos_of_pos hs0 _
  have hħ : 0 < 1 / s := by positivity
  set lam := (m / s) ^ 2 with hlam
  have hl : 0 ≤ lam := sq_nonneg _
  have hlam' : lam = (m * (1 / s)) ^ 2 := by rw [hlam]; ring
  set ℓ := Real.log s with hℓ
  have hdl : Real.log (del s) = -(8 / 5) * ℓ := by rw [del, Real.log_rpow hs0]
  have hq : 0 < 4 / (c * del s) := by positivity
  have hX₁ : X₀ ≤ 4 * |X₀| + 4 * (16 / 5 * ℓ + 12) + 800 * s ^ 2 + 4 / (c * del s) := by
    have := le_abs_self X₀
    have := abs_nonneg X₀
    have := sq_nonneg s
    linarith
  refine ⟨_, hX₁, ?_⟩
  intro X hX κ hκ hX0
  have hX : 4 * |X₀| + 4 * (16 / 5 * ℓ + 12) + 800 * s ^ 2 + 4 / (c * del s) ≤ X := hX
  have hκ0 : 0 < κ := hd.trans_le hκ.1
  have hκ1 : κ ≤ 1 := hκ.2
  have h : 0 < κ + lam := by linarith
  have a0 := abs_nonneg X₀
  have a1 := sq_nonneg s
  have hX4 : 16 / 5 * ℓ + 12 ≤ X / 4 := by linarith
  have hXs : 200 * s ^ 2 ≤ X / 4 := by linarith
  have hXp : 0 < X := by linarith
  have hxc : xc κ lam ≤ X / 4 := by
    refine le_trans ?_ hX4
    have h1 : Real.log (del s) ≤ Real.log (κ + lam) := Real.log_le_log hd (by linarith [hκ.1])
    rw [xc, one_div, Real.log_inv]
    linarith
  have hx10 := (xc_ge h (by linarith)).trans hxc
  have hX3 : 4 ≤ c * κ * X := by
    have h1 : 4 / (c * del s) ≤ X := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : c * del s ≤ c * κ := by gcongr; exact hκ.1
    nlinarith
  have hexp : Real.exp (-(X / 4)) < κ := by
    refine lt_of_lt_of_le ?_ hκ.1
    rw [← Real.exp_log hd, hdl]
    exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨hf, hf0, hode, hreal, -, -, -⟩ := phi_facts hm hħ
  set f := phi m (1 / s) κ with hfd
  -- the error
  set σ := (√(κ + lam))⁻¹ with hσ
  have hsq : 0 < √(κ + lam) := Real.sqrt_pos.2 h
  have hσ0 : 0 < σ := inv_pos.2 hsq
  set E := C * s⁻¹ * ℓ ^ 3 * σ with hE
  obtain ⟨E1, E2⟩ := hEb s κ lam hs2 hs0 hκ hl hlam1
  have hEs : s⁻¹ ≤ E := by
    have h1 : 1 ≤ 2 * σ := by
      have : √(κ + lam) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      rw [hσ, ← div_eq_mul_inv, le_div_iff₀ hsq]; linarith
    have h2 : (2 : ℝ) ^ 3 ≤ ℓ ^ 3 := by gcongr
    have h3 : 0 < s⁻¹ := by positivity
    calc s⁻¹ = 1 * s⁻¹ * 2 * (1 / 2) := by ring
      _ ≤ C * s⁻¹ * ℓ ^ 3 * σ := by gcongr <;> linarith
  have hEsm : E ≤ 1 / 1000 := by
    have h1 : σ ≤ s ^ (4 / 5 : ℝ) := by
      have h2 : √(del s) = (s ^ (4 / 5 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, del, ← Real.rpow_mul hs0.le, ← Real.rpow_neg hs0.le]
        norm_num
      have h3 : √(del s) ≤ √(κ + lam) := Real.sqrt_le_sqrt (by linarith [hκ.1])
      rw [hσ]
      refine inv_le_of_inv_le₀ (by positivity) ?_
      rw [← h2]; exact h3
    have h4 : s⁻¹ * s ^ (1 / 5 : ℝ) * s ^ (4 / 5 : ℝ) = 1 := by
      rw [mul_assoc, ← Real.rpow_add hs0]
      norm_num
      exact inv_mul_cancel₀ hs0.ne'
    calc E ≤ C * s⁻¹ * (1 / (1000 * C) * s ^ (1 / 5 : ℝ)) * s ^ (4 / 5 : ℝ) := by
          rw [hE]; gcongr
      _ = 1 / 1000 * (s⁻¹ * s ^ (1 / 5 : ℝ) * s ^ (4 / 5 : ℝ)) := by field_simp
      _ = _ := by rw [h4, mul_one]
  have hE0 : 0 < E := (inv_pos.2 hs0).trans_le hEs
  -- the two parts of the path
  have hne := ne_zero_right hm hħ (by linarith : 0 < X / 4) hexp hX0
  have hpr (x : ℝ) (hx : xc κ lam ≤ x) : c * (x * κ) ≤ ‖pp κ lam x‖ := by
    have h1 := (hp κ lam hκ0.le (by linarith) hl hlam1 h).2.2 x hx 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [ofReal_zero, zero_mul, add_zero] at h1
    refine le_trans ?_ h1
    gcongr; linarith
  have seg := segment hs0 hlam' (hf κ) (hode κ) hκ0 hκ1 hl hlam1 hxc hc hpr hX3
    ((Real.log_le_sub_one_of_pos hs0).trans (by linarith)) (E2 X hxc) hEs hEsm hX0
  have hP := isPath hκ0.le hκ1 hl hlam1 h hxc
  have hX2 : -2 ≤ X / 4 := by linarith
  have hq4 := pr_pos_right hκ0.le hκ1 hl hlam1 h hxc
  have o1 : om m κ lam f ((X / 4 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (hne _ ⟨le_rfl, by linarith⟩) (Complex.exp_ne_zero _)
  have im1 := im_ze_div_om (m := m) (ħ := 1 / s) hq4 (hreal κ _) (deriv_phi_im hm hħ κ _)
  have im2 := im_ze_div_om (m := m) (ħ := 1 / s) (pr_pos_left (lam := lam) hκ1 hl) (hreal κ _)
    (deriv_phi_im hm hħ κ _)
  have Z0 : ZZ (1 / s) κ lam (pth (X / 4)) (dpth (X / 4)) 0 = 0 := intervalIntegral.integral_same
  have x0 : xii m (1 / s) κ lam f (pth (X / 4)) (dpth (X / 4)) 0 =
      ((1 / s : ℝ) : ℂ) / 2 * ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ) := by
    rw [xii, Z0, pth_zero hX2, neg_zero, Complex.exp_zero, mul_one]
  have t0 : the m (1 / s) κ lam f (pth (X / 4)) (dpth (X / 4)) 0 =
      om m κ lam f ((X / 4 : ℝ) : ℂ) +
        ((1 / s : ℝ) : ℂ) / 2 * ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ) := by
    rw [the, x0, Z0, pth_zero hX2, neg_zero, Complex.exp_zero, mul_one]
  set o := om m κ lam f ((X / 4 : ℝ) : ℂ) with ho
  set z := ze m (1 / s) κ lam f ((X / 4 : ℝ) : ℂ) with hz
  have tne : o + ((1 / s : ℝ) : ℂ) / 2 * z ≠ 0 := by
    intro h1
    rw [h1, norm_zero, mul_zero] at seg
    have h2 := norm_eq_zero.1 (le_antisymm seg (norm_nonneg _))
    rw [h2, add_zero] at h1
    exact o1 h1
  have imr : (((1 / s : ℝ) : ℂ) / 2 * z / (o + ((1 / s : ℝ) : ℂ) / 2 * z)).im = 0 := by
    have e1 : z / o = ((z / o).re : ℂ) := Complex.ext (by simp) (by simp [im1])
    set r := (z / o).re
    have e2 : z = r * o := by rw [← e1]; field_simp
    have e3 : ((1 / s : ℝ) : ℂ) / 2 * z / (o + ((1 / s : ℝ) : ℂ) / 2 * z) =
        ((1 / s / 2 * r / (1 + 1 / s / 2 * r) : ℝ) : ℂ) := by
      rw [e2, show ((1 / s : ℝ) : ℂ) / 2 * (r * o) = ((1 / s : ℝ) : ℂ) / 2 * r * o by ring,
        show o + ((1 / s : ℝ) : ℂ) / 2 * r * o = (1 + ((1 / s : ℝ) : ℂ) / 2 * r) * o by ring,
        mul_div_mul_right _ _ o1]
      push_cast; rfl
    rw [e3, ofReal_im]
  obtain ⟨r1, r2⟩ := G1.phase hħ.ne' hlam' (hf κ) (hode κ) hP
    (ZZ_path hs0 hκ0.le hκ1 hl hlam1 h hxc hXs) (E1 (X / 4) hxc) hEsm (by rw [t0]; exact tne)
    (by rw [x0, t0]; exact seg) (by rw [x0, t0]; exact imr) (by rw [pth_len hX2]; exact im2)
  have nz : ∀ τ ∈ pathSet (X / 4), f τ ≠ 0 := by
    intro τ hτ
    obtain ⟨t, ht, rfl⟩ := exists_pth hX2 hτ
    exact r1 t ht
  refine ⟨X / 4, ?_, by linarith, nz, hne, ?_⟩
  · linarith [le_abs_self X₀]
  -- the numbers
  have hsl : √lam = m / s := Real.sqrt_sq (by positivity)
  set J := ∫ t in (0 : ℝ)..len (X / 4), dpth (X / 4) t * gg (1 / s) κ lam (pth (X / 4) t) with hJ
  have j1 : J.im = -(2 * (1 / s)) * (Real.pi * act2 κ lam) := im_gg hκ0.le hκ1 hl hlam1 h hxc
  have j2 : (-J / 2).im = 1 / s * (Real.pi * act2 κ lam) := by
    rw [show -J / 2 = ((-(1 / 2) : ℝ) : ℂ) * J by push_cast; ring, im_ofReal_mul, j1]; ring
  rw [integral_pth hX2 (F := fun τ => deriv f τ / f τ) ((hf κ).deriv.continuous.continuousOn.div
    (hf κ).continuous.continuousOn nz), pth_len hX2, pth_zero hX2, im_ex_left hκ1 hl,
    im_ex_right (by linarith) hq4, im_ZZ hs0 hκ0.le hκ1 hl hlam1 h hxc, j2, hsl] at r2
  have r3 := (abs_le.1 r2).2
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have e1 : 10 * E ^ 2 ≤ err 7 s κ lam := by
    have h1 : σ ^ 2 = (κ + lam)⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt h.le]
    have h2 : s ^ (-2 : ℝ) = s⁻¹ ^ 2 := by
      rw [Real.rpow_neg hs0.le, inv_pow]; norm_cast
    calc 10 * E ^ 2 = s⁻¹ ^ 2 * (10 * C ^ 2 * ℓ ^ 6) * σ ^ 2 := by rw [hE]; ring
      _ ≤ s⁻¹ ^ 2 * (ℓ * ℓ ^ 6) * σ ^ 2 := by gcongr
      _ = err 7 s κ lam := by rw [err, h1, h2]; ring
  have e2 : (side (fun τ => deriv f τ / f τ) (X / 4)).im ≤
      Real.pi * (s * act κ lam + act2 κ lam / s - 1 / 2 + 10 * E ^ 2) := by
    have h1 : 30 * E ^ 2 ≤ Real.pi * (10 * E ^ 2) := by nlinarith [sq_nonneg E]
    have h2 : s * Real.pi * (act κ lam + m / s / 2) = Real.pi * (s * act κ lam) +
        Real.pi * m / 2 := by field_simp
    rw [h2] at r3
    have h3 : 1 / s * (Real.pi * act2 κ lam) = Real.pi * (act2 κ lam / s) := by ring
    rw [h3] at r3
    linarith
  have e3 : (side (fun τ => deriv f τ / f τ) (X / 4)).im / Real.pi ≤
      s * act κ lam + act2 κ lam / s - 1 / 2 + 10 * E ^ 2 := by
    rw [div_le_iff₀ hpi0]; linarith
  linarith

end NextOrder.Fourth.Gauss

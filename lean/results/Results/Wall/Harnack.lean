import Results.Wall.Harnack.Estimates

/-! Package A31: nonnegative harmonic functions in a ball of `ℝ³`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate Nat
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open Results.Wall.Harnack

/-- Gradient bound for a nonnegative harmonic function at the centre of a ball. -/
theorem harnack_grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (h : E3 → ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 r) → (∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) →
      ∀ e : E3, |fderiv ℝ h 0 e| ≤ C / r * h 0 * ‖e‖ := by
  refine ⟨8 * Mw * Pc, mul_nonneg (mul_nonneg (by norm_num) Mw_nonneg) Pc_pos.le,
    fun r h hr hh hpos e => ?_⟩
  have hm := mv_of_harmonic hh
  have hρ : 0 < r / 8 := by linarith
  have hxr : ‖(0 : E3)‖ + r / 8 < r := by rw [norm_zero]; linarith
  have h1 := grad_le hm e 0 hρ hxr
  have h2 : ∫ z in B1, |h (0 + (r / 8) • z)| = ∫ z in B1, h (0 + (r / 8) • z) := by
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z hz => ?_
    refine abs_of_nonneg (hpos _ ?_)
    rw [mem_ball_zero_iff]
    exact (norm_add_smul_le hρ.le (mem_B1.1 hz)).trans_lt hxr
  rw [h2] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    (comparison hr hm hpos (x := 0) (by rw [norm_zero]; linarith))
    (mul_nonneg Mw_nonneg (norm_nonneg e)))
  have h4 : |Dd e h 0| * (r / 8) ≤ Mw * ‖e‖ * (Pc * h 0) := by
    refine le_of_mul_le_mul_right ?_ Iw_pos
    calc |Dd e h 0| * (r / 8) * Iw = |Dd e h 0| * Iw * (r / 8) := by ring
      _ ≤ Mw * ‖e‖ * (Pc * Iw * h 0) := h3
      _ = Mw * ‖e‖ * (Pc * h 0) * Iw := by ring
  have e1 : 8 * Mw * Pc / r * h 0 * ‖e‖ = Mw * ‖e‖ * (Pc * h 0) / (r / 8) := by
    field_simp
  rw [e1, le_div_iff₀ hρ]
  exact h4

/-- The `m`-th derivative along a line is the iterated directional derivative. -/
theorem Harnack.iteratedDeriv_line {r : ℝ} {h : E3 → ℝ} (hh : MV r h) {e : E3} (he : ‖e‖ = 1)
    (m : ℕ) {t : ℝ} (ht : |t| < r) :
    iteratedDeriv m (fun s : ℝ => h (s • e)) t = ((Dd e)^[m] h) (t • e) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun s : ℝ => h (s • e))
        =ᶠ[𝓝 t] fun s => ((Dd e)^[m] h) (s • e) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show t ∈ {s : ℝ | |s| < r} from ht)] with s hs
      exact ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    have hmem : t • e ∈ Metric.ball (0 : E3) r := by
      rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact ht
    have hd : DifferentiableAt ℝ ((Dd e)^[m] h) (t • e) :=
      ((mv_iter hh e m).1.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
        (by simp)
    have h1 : HasDerivAt (fun s : ℝ => s • e) e t := by
      simpa using (hasDerivAt_id t).smul_const e
    exact (hd.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- A function with the mean value property is smooth along a line. -/
theorem Harnack.contDiffAt_line {r : ℝ} {h : E3 → ℝ} (hh : MV r h) {e : E3} (he : ‖e‖ = 1)
    {n : ℕ} {t : ℝ} (ht : |t| < r) : ContDiffAt ℝ n (fun s : ℝ => h (s • e)) t := by
  have hmem : t • e ∈ Metric.ball (0 : E3) r := by
    rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact ht
  have h1 : ContDiffAt ℝ n h (t • e) :=
    (hh.1.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.2 le_top)
  exact h1.comp t (contDiffAt_id.smul contDiffAt_const)

/-- Taylor's formula with Lagrange remainder at `0` for a function smooth near `[0, t]`. -/
theorem Harnack.taylor_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≠ t) (n : ℕ)
    (hf : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ (n + 1 : ℕ) f s) :
    ∃ ξ ∈ Set.uIoo 0 t,
      f t - ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f 0 / j ! * t ^ j
        = iteratedDeriv (n + 1) f ξ * t ^ (n + 1) / (n + 1)! := by
  have hc : ContDiffOn ℝ (n + 1) f (Set.uIcc 0 t) := fun s hs =>
    (by exact_mod_cast hf s hs : ContDiffAt ℝ (n + 1) f s).contDiffWithinAt
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht hc
  refine ⟨ξ, hξ, ?_⟩
  rw [sub_zero] at h
  rw [← h, taylor_within_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n + 1 := (Finset.mem_range.1 hj).le
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
    ((hf 0 Set.left_mem_uIcc).of_le (by exact_mod_cast hjn)) Set.left_mem_uIcc,
    sub_zero, smul_eq_mul]
  ring

/-- Points between `0` and `t` are not farther from `0` than `t`. -/
theorem Harnack.abs_le_of_mem_uIcc {t s : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  have := Set.abs_sub_left_of_mem_uIcc hs
  simpa using this

/-- An even nonnegative harmonic function is flat to second order at the centre. -/
theorem harnack_even : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (h : E3 → ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 r) → (∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) →
      (∀ τ, h (-τ) = h τ) → ∀ τ : E3, ‖τ‖ ≤ r / 2 → |h τ - h 0| ≤ C * (‖τ‖ / r) ^ 2 * h 0 := by
  set C1 : ℝ := (8 * Lc) ^ 2 * Pc with hC1
  set C2 : ℝ := 16 * (Pc + 1) with hC2
  have hC10 : 0 ≤ C1 := mul_nonneg (sq_nonneg _) Pc_pos.le
  have hC20 : 0 ≤ C2 := mul_nonneg (by norm_num) (by linarith [Pc_pos])
  refine ⟨max C1 C2, hC10.trans (le_max_left _ _), fun r h hr hh hpos heven τ hτ => ?_⟩
  have hm := mv_of_harmonic hh
  have h00 : 0 ≤ h 0 := hpos 0 (Metric.mem_ball_self hr)
  have hsq : 0 ≤ (‖τ‖ / r) ^ 2 := sq_nonneg _
  have mono : ∀ C : ℝ, C ≤ max C1 C2 → |h τ - h 0| ≤ C * (‖τ‖ / r) ^ 2 * h 0 →
      |h τ - h 0| ≤ max C1 C2 * (‖τ‖ / r) ^ 2 * h 0 := fun C hC hb =>
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hsq) h00)
  by_cases hsmall : ‖τ‖ ≤ r / 4
  swap
  · refine mono C2 (le_max_right _ _) ?_
    have h1 : h τ ≤ Pc * h 0 := harnack_pt hr hm hpos hτ
    have h2 : 0 ≤ h τ := hpos τ (by rw [mem_ball_zero_iff]; linarith)
    have h3 : |h τ - h 0| ≤ (Pc + 1) * h 0 := by
      have h4 : 0 ≤ Pc * h 0 := mul_nonneg Pc_pos.le h00
      rw [abs_le]
      constructor <;> linarith
    have h5 : 1 / 4 ≤ ‖τ‖ / r := by
      rw [le_div_iff₀ hr]
      linarith [not_le.1 hsmall]
    have h6 : 1 ≤ 16 * (‖τ‖ / r) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) h5 2
      linarith
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ h00)
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ Pc + 1 by linarith [Pc_pos])
    rw [hC2]
    linarith
  refine mono C1 (le_max_left _ _) ?_
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  set s : ℝ := ‖τ‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hτ0
  set e : E3 := s⁻¹ • τ with he'
  have he : ‖e‖ = 1 := by
    rw [he', norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, ← hs, inv_mul_cancel₀ hs0.ne']
  have hse : s • e = τ := by rw [he', smul_inv_smul₀ hs0.ne']
  set f : ℝ → ℝ := fun t => h (t • e) with hf
  have hsr : |s| < r := by rw [abs_of_pos hs0]; linarith
  have hcd : ∀ t ∈ Set.uIcc 0 s, ContDiffAt ℝ (1 + 1 : ℕ) f t := fun t ht =>
    contDiffAt_line hm he ((abs_le_of_mem_uIcc ht).trans_lt hsr)
  obtain ⟨ξ, hξ, ht⟩ := taylor_zero hs0.ne (n := 1) hcd
  have hd0 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    have h1 := deriv_comp_neg f 0
    have h2 : (fun t : ℝ => f (-t)) = f := by
      funext t
      simp only [hf, neg_smul, heven]
    rw [h2, neg_zero] at h1
    linarith
  have hsum : ∑ j ∈ Finset.range (1 + 1), iteratedDeriv j f 0 / j ! * s ^ j = h 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hd0]
    simp [hf]
  have hfs : f s = h τ := by simp only [hf, hse]
  rw [hsum, hfs] at ht
  have hξs : |ξ| ≤ s := by
    have := abs_le_of_mem_uIcc (Set.uIoo_subset_uIcc_self hξ)
    rwa [abs_of_pos hs0] at this
  have hξr : |ξ| < r := by linarith
  rw [iteratedDeriv_line hm he _ hξr] at ht
  have hξe : ‖ξ • e‖ ≤ r / 4 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    linarith
  have hb := iter_bound hr hm hpos he (1 + 1) hξe
  have hfac : (((1 + 1)! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [ht, hfac, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_pow, abs_of_pos hs0]
  refine (half_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg hs0.le _))).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hs0.le _)).trans (le_of_eq ?_)
  rw [hC1]
  push_cast
  ring

/-- Holomorphic extension along a line, with a bound by the value at `0`. -/
theorem harnack_line : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (r : ℝ) (h : E3 → ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 r) → (∀ τ ∈ Metric.ball (0 : E3) r, 0 ≤ h τ) →
      ∀ e : E3, ‖e‖ = 1 → ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 (c * r)) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) (c * r), ‖Φ t - Φ 0‖ ≤ C * ‖t‖ / r * h 0) ∧
        ∀ t : ℝ, |t| < c * r → Φ t = (h (t • e) : ℂ) := by
  have hA : 4 ≤ Ac := four_le_Ac
  have hA0 : 0 < Ac := by linarith
  refine ⟨2 * Ac * Pc, 1 / (2 * Ac),
    mul_nonneg (mul_nonneg zero_le_two hA0.le) Pc_pos.le, by positivity, ?_,
    fun r h hr hh hpos e he => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have hm := mv_of_harmonic hh
  have h00 : 0 ≤ h 0 := hpos 0 (Metric.mem_ball_self hr)
  have hP : 0 ≤ Pc * h 0 := mul_nonneg Pc_pos.le h00
  set f : ℝ → ℝ := fun t => h (t • e) with hf
  set a : ℕ → ℝ := fun n => iteratedDeriv n f 0 / n ! with ha
  set c : ℝ := 1 / (2 * Ac) with hc
  have hcr : c * r ≤ r / 4 := by
    have : c ≤ 1 / 4 := by
      rw [hc]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have := mul_le_mul_of_nonneg_right this hr.le
    linarith
  have hfac : ∀ (n : ℕ) (t : ℝ), |t| ≤ r / 4 →
      |iteratedDeriv n f t| / n ! ≤ (Ac / r) ^ n * (Pc * h 0) := by
    intro n t ht
    rw [iteratedDeriv_line hm he n (by linarith)]
    refine iter_bound_factorial hr hm hpos he n ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact ht
  have han : ∀ n, |a n| ≤ (Ac / r) ^ n * (Pc * h 0) := by
    intro n
    rw [ha]
    simp only [abs_div, Nat.abs_cast]
    exact hfac n 0 (by rw [abs_zero]; linarith)
  have hAc : ∀ x : ℝ, x ≤ c * r → Ac / r * x ≤ 1 / 2 := by
    intro x hx
    refine (mul_le_mul_of_nonneg_left hx (div_nonneg hA0.le hr.le)).trans (le_of_eq ?_)
    rw [hc]
    field_simp
  have hterm : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → |a n| * x ^ n ≤ Pc * h 0 * (Ac / r * x) ^ n := by
    intro n x hx
    refine (mul_le_mul_of_nonneg_right (han n) (pow_nonneg hx n)).trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) (c * r) →
      ‖(a n : ℂ) * w ^ n‖ ≤ Pc * h 0 * (1 / 2) ^ n := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (hterm n _ (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ hP)
    exact pow_le_pow_left₀ (mul_nonneg (div_nonneg hA0.le hr.le) (norm_nonneg _))
      (hAc _ hw.le) n
  have hsum : Summable fun n : ℕ => Pc * h 0 * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  set Φ : ℂ → ℂ := fun w => ∑' n, (a n : ℂ) * w ^ n with hΦ
  have hs : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) (c * r) → Summable fun n => (a n : ℂ) * w ^ n :=
    fun w hw => Summable.of_norm_bounded hsum fun n => hbound n w hw
  have hcr0 : 0 < c * r := mul_pos (by rw [hc]; positivity) hr
  have ha0 : a 0 = h 0 := by simp [ha, hf]
  have hΦ0 : Φ 0 = h 0 := by
    rw [hΦ]
    simp only
    rw [tsum_eq_single 0]
    · simp [ha0]
    · intro n hn
      rw [zero_pow hn, mul_zero]
  refine ⟨Φ, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun n => ((differentiable_id.pow n).const_mul _).differentiableOn) Metric.isOpen_ball
      hbound
  · have h1 : Φ t - Φ 0 = ∑' n, (a (n + 1) : ℂ) * t ^ (n + 1) := by
      rw [hΦ0, hΦ]
      simp only
      rw [(hs t ht).tsum_eq_zero_add, pow_zero, mul_one, ha0, add_sub_cancel_left]
    rw [h1]
    rw [mem_ball_zero_iff] at ht
    set q : ℝ := Ac / r * ‖t‖ with hq
    have hq0 : 0 ≤ q := mul_nonneg (div_nonneg hA0.le hr.le) (norm_nonneg _)
    have hq2 : q ≤ 1 / 2 := hAc _ ht.le
    have h2 : ∀ n : ℕ, ‖(a (n + 1) : ℂ) * t ^ (n + 1)‖ ≤ Pc * h 0 * q * (1 / 2) ^ n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine (hterm (n + 1) _ (norm_nonneg _)).trans ?_
      rw [← hq, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq2 n) (mul_nonneg hP hq0)
    refine (tsum_of_norm_bounded (hasSum_geometric_two.mul_left (Pc * h 0 * q)) h2).trans
      (le_of_eq ?_)
    rw [hq]
    ring
  · have htr : |t| < r / 4 := ht.trans_le hcr
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) (c * r) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hreal : HasSum (fun n => a n * t ^ n) (f t) := by
      have hsr : Summable fun n => a n * t ^ n := by
        have := Complex.summable_ofReal.1
          (show Summable fun n => ((a n * t ^ n : ℝ) : ℂ) by
            simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hs _ hmem)
        exact this
      rw [hsr.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
      rcases eq_or_ne 0 t with h0 | h0
      · subst h0
        refine tendsto_const_nhds.congr fun n => ?_
        rw [Finset.sum_range_succ', Finset.sum_eq_zero]
        · simp [ha]
        · intro j _
          rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun n : ℕ => Pc * h 0 * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (Pc * h 0)
        rwa [mul_zero] at this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      have hcd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ (n + 1 : ℕ) f s := fun s hs' =>
        contDiffAt_line hm he ((abs_le_of_mem_uIcc hs').trans_lt (by linarith))
      obtain ⟨ξ, hξ, hT⟩ := taylor_zero h0 n hcd
      have hξt : |ξ| ≤ r / 4 :=
        (abs_le_of_mem_uIcc (Set.uIoo_subset_uIcc_self hξ)).trans htr.le
      rw [norm_sub_rev, Real.norm_eq_abs]
      simp only [ha]
      rw [hT, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_right_comm]
      refine (mul_le_mul_of_nonneg_right (hfac (n + 1) ξ hξt)
        (pow_nonneg (abs_nonneg t) _)).trans ?_
      have e1 : (Ac / r) ^ (n + 1) * (Pc * h 0) * |t| ^ (n + 1)
          = Pc * h 0 * (Ac / r * |t|) ^ (n + 1) := by
        rw [mul_pow (Ac / r)]
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (div_nonneg hA0.le hr.le) (abs_nonneg _)) (hAc _ ht.le) _) hP
    have h1 := Complex.hasSum_ofReal.2 hreal
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at h1
    exact h1.tsum_eq

/-- The Laplacian is the sum of the second derivatives along the standard lines. -/
theorem Harnack.laplacian_eq_line {H : E3 → ℝ} {x : E3} (hH : ContDiffAt ℝ 2 H x) :
    Laplacian.laplacian H x = ∑ i, iteratedDeriv 2 (fun t : ℝ => H (x + t • bs i)) 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H bs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H y := by
    filter_upwards [hH.eventually (by simp)] with y hy
    exact hy.differentiableAt two_ne_zero
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • bs i) (bs i) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (bs i)).const_add x
  have hlim : Tendsto (fun t : ℝ => x + t • bs i) (𝓝 0) (𝓝 x) := by
    have := (hline 0).continuousAt.tendsto
    simpa using this
  have h1 : deriv (fun t : ℝ => H (x + t • bs i))
      =ᶠ[𝓝 0] fun t => fderiv ℝ H (x + t • bs i) (bs i) := by
    filter_upwards [hlim.eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ H (x + t • bs i) (bs i))
      (fderiv ℝ (fderiv ℝ H) x (bs i) (bs i)) 0 := by
    have h3 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x) (x + (0 : ℝ) • bs i) := by
      simpa using hd.hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ H (x + t • bs i))
        (fderiv ℝ (fderiv ℝ H) x (bs i)) 0 :=
      h3.comp_hasDerivAt (f := fun t : ℝ => x + t • bs i) (0 : ℝ) (hline 0)
    have h5 := h4.clm_apply (hasDerivAt_const (0 : ℝ) (bs i))
    rw [map_zero, add_zero] at h5
    exact h5
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, h2.deriv, iteratedFDeriv_two_apply]
  rfl

/-- `1/|a + bτ|` is harmonic in `τ` off its pole. -/
theorem harmonic_cou (a : E3) (b : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun τ : E3 => cou (a + b • τ)) {τ | a + b • τ ≠ 0} := by
  intro τ hτ
  have hopen : IsOpen {τ : E3 | a + b • τ ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hcd : ∀ y : E3, a + b • y ≠ 0 →
      ContDiffAt ℝ 2 (fun τ : E3 => cou (a + b • τ)) y := by
    intro y hy
    have h1 : ContDiffAt ℝ 2 (fun τ : E3 => ‖a + b • τ‖) y :=
      (contDiffAt_norm ℝ hy).comp y (contDiffAt_const.add (contDiffAt_id.const_smul b))
    exact contDiffAt_const.div h1 (norm_ne_zero_iff.2 hy)
  refine ⟨hcd τ hτ, ?_⟩
  filter_upwards [hopen.mem_nhds hτ] with y hy
  rw [Harnack.laplacian_eq_line (hcd y hy)]
  set v : E3 := a + b • y with hv
  have hv0 : v ≠ 0 := hy
  set N : ℝ := ‖v‖ ^ 2 with hN
  have hN0 : 0 < N := by rw [hN]; exact pow_pos (norm_pos_iff.2 hv0) 2
  have key : ∀ i : Fin 3, iteratedDeriv 2 (fun t : ℝ => cou (a + b • (y + t • bs i))) 0
      = -b ^ 2 * N ^ (-(3 / 2) : ℝ) + 3 * b ^ 2 * (v i) ^ 2 * N ^ (-(5 / 2) : ℝ) := by
    intro i
    set c : ℝ := b * v i with hc
    set q : ℝ → ℝ := fun t => N + 2 * t * c + t ^ 2 * b ^ 2 with hq
    have hnorm : ∀ t : ℝ, ‖a + b • (y + t • bs i)‖ ^ 2 = q t := by
      intro t
      have e : a + b • (y + t • bs i) = v + (t * b) • bs i := by
        rw [hv, smul_add, smul_smul, mul_comm b t, add_assoc]
      have hin : inner ℝ v (bs i) = v i := by
        rw [real_inner_comm, ← bs.repr_apply_apply, EuclideanSpace.basisFun_repr]
      rw [e, norm_add_sq_real, real_inner_smul_right, hin, norm_smul, bs.orthonormal.1 i,
        mul_one, Real.norm_eq_abs, sq_abs, hq]
      simp only [← hN]
      rw [hc]
      ring
    have hf : (fun t : ℝ => cou (a + b • (y + t • bs i))) = fun t => q t ^ (-(1 / 2) : ℝ) := by
      funext t
      rw [← hnorm t, cou, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _), one_div]
    have hq0 : q 0 = N := by simp [hq]
    have hdq : ∀ t : ℝ, HasDerivAt q (2 * c + 2 * t * b ^ 2) t := by
      intro t
      have h1 := ((((hasDerivAt_id t).const_mul 2).mul_const c).const_add N).add
        (((hasDerivAt_id t).pow 2).mul_const (b ^ 2))
      refine h1.congr_deriv ?_
      simp
    have hqev : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 :=
      (hdq 0).continuousAt.eventually_ne (by rw [hq0]; exact hN0.ne')
    have h1 : deriv (fun t => q t ^ (-(1 / 2) : ℝ))
        =ᶠ[𝓝 0] fun t => -((c + t * b ^ 2) * q t ^ (-(3 / 2) : ℝ)) := by
      filter_upwards [hqev] with t ht
      rw [((hdq t).rpow_const (p := -(1 / 2)) (Or.inl ht)).deriv,
        show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]
      ring
    have h2 : HasDerivAt (fun t => -((c + t * b ^ 2) * q t ^ (-(3 / 2) : ℝ)))
        (-(b ^ 2 * N ^ (-(3 / 2) : ℝ)
          + c * (2 * c * (-(3 / 2)) * N ^ (-(5 / 2) : ℝ)))) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (b ^ 2)).const_add c
      have h4 := (hdq 0).rpow_const (p := -(3 / 2)) (Or.inl (by rw [hq0]; exact hN0.ne'))
      refine (h3.mul h4).neg.congr_deriv ?_
      rw [hq0, show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num]
      simp
    rw [hf, iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, h2.deriv, hc]
    ring
  simp only [key, Pi.zero_apply]
  have hsumv : ∑ i, (v i) ^ 2 = N := by
    rw [hN, EuclideanSpace.real_norm_sq_eq]
  have hN52 : N ^ (-(5 / 2) : ℝ) * N = N ^ (-(3 / 2) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    norm_num
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_mul, ← Finset.mul_sum, hsumv, ← hN52]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- An integral of harmonic functions with an integrable majorant is harmonic. -/
theorem harmonic_integral {X : Type} [MeasurableSpace X] (μ : Measure X) {F : X → E3 → ℝ}
    {G : X → ℝ} {r : ℝ} (hF : ∀ᵐ x ∂μ, InnerProductSpace.HarmonicOnNhd (F x) (Metric.ball 0 r))
    (hm : ∀ τ ∈ Metric.ball (0 : E3) r, AEStronglyMeasurable (fun x => F x τ) μ)
    (hG : Integrable G μ) (hb : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball (0 : E3) r, |F x τ| ≤ G x) :
    InnerProductSpace.HarmonicOnNhd (fun τ => ∫ x, F x τ ∂μ) (Metric.ball 0 r) := by
  -- pass to a sigma-finite set carrying the majorant
  have hGf := hG.aefinStronglyMeasurable
  set S : Set X := hGf.sigmaFiniteSet with hS
  have hSm : MeasurableSet S := hGf.measurableSet
  have : SigmaFinite (μ.restrict S) := hGf.sigmaFinite_restrict
  set ν : Measure X := μ.restrict S with hν
  have heq : ∀ τ ∈ Metric.ball (0 : E3) r, ∫ x, F x τ ∂μ = ∫ x, F x τ ∂ν := by
    intro τ hτ
    have h0 : ∀ᵐ x ∂μ, x ∈ Sᶜ → F x τ = 0 := by
      rw [← ae_restrict_iff' hSm.compl]
      filter_upwards [hGf.ae_eq_zero_compl, ae_restrict_of_ae hb] with x hx hbx
      have := hbx τ hτ
      rw [hx, Pi.zero_apply] at this
      exact abs_nonpos_iff.1 this
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero h0).symm
  have hFν : ∀ᵐ x ∂ν, InnerProductSpace.HarmonicOnNhd (F x) (Metric.ball 0 r) :=
    ae_restrict_of_ae hF
  have hbν : ∀ᵐ x ∂ν, ∀ τ ∈ Metric.ball (0 : E3) r, |F x τ| ≤ G x := ae_restrict_of_ae hb
  have hmν : ∀ τ ∈ Metric.ball (0 : E3) r, AEStronglyMeasurable (fun x => F x τ) ν :=
    fun τ hτ => (hm τ hτ).restrict
  have hGν : Integrable G ν := hG.restrict
  set u : E3 → ℝ := fun τ => ∫ x, F x τ ∂ν with hu
  have hcont : ContinuousOn u (Metric.ball 0 r) := by
    refine continuousOn_of_dominated (bound := G) hmν (fun τ hτ => ?_) hGν ?_
    · filter_upwards [hbν] with x hx using hx τ hτ
    · filter_upwards [hFν] with x hx
      exact fun y hy => (hx y hy).1.continuousAt.continuousWithinAt
  have hmvi : MVI r u := by
    intro y ρ hρ hyr
    have hr : 0 < r := by linarith [norm_nonneg y]
    set ζ : Measure E3 := volume.restrict B1 with hζ
    have : IsFiniteMeasure ζ :=
      ⟨by
        rw [hζ, Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : E3) 1).measure_lt_top⟩
    have hpt : ∀ z ∈ B1, y + ρ • z ∈ Metric.ball (0 : E3) r := fun z hz => by
      rw [mem_ball_zero_iff]
      exact (norm_add_smul_le hρ.le (mem_B1.1 hz)).trans_lt hyr
    -- joint measurability
    have hjoint : AEStronglyMeasurable (fun p : X × E3 => F p.1 (y + ρ • p.2)) (ν.prod ζ) := by
      have h0 : (0 : E3) ∈ Metric.ball (0 : E3) r := Metric.mem_ball_self hr
      have hmeas : Measurable fun z : E3 => y + ρ • z := by fun_prop
      set s : ℕ → SimpleFunc E3 E3 := fun n =>
        SimpleFunc.approxOn (fun z : E3 => y + ρ • z) hmeas (Metric.ball 0 r) 0 h0 n with hs
      have hsmem : ∀ n z, s n z ∈ Metric.ball (0 : E3) r := fun n z =>
        SimpleFunc.approxOn_mem hmeas h0 n z
      have hsm : ∀ n, AEStronglyMeasurable (fun p : X × E3 => F p.1 (s n p.2)) (ν.prod ζ) := by
        intro n
        have e : (fun p : X × E3 => F p.1 (s n p.2))
            = fun p => ∑ v ∈ (s n).range, ((s n) ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) p.2
              * F p.1 v := by
          funext p
          rw [Finset.sum_eq_single (s n p.2)]
          · rw [Set.indicator_of_mem (by simp), one_mul]
          · intro v _ hv
            rw [Set.indicator_of_notMem (by simpa using Ne.symm hv), zero_mul]
          · intro h
            exact absurd ((s n).mem_range_self p.2) h
        rw [e]
        refine Finset.aestronglyMeasurable_fun_sum _ fun v hv => ?_
        have hv' : v ∈ Metric.ball (0 : E3) r := by
          obtain ⟨z, hz⟩ := SimpleFunc.mem_range.1 hv
          rw [← hz]
          exact hsmem n z
        refine AEStronglyMeasurable.mul ?_ (hmν v hv').comp_fst
        exact (measurable_const.indicator
          ((s n).measurableSet_fiber v)).aestronglyMeasurable.comp_snd
      refine aestronglyMeasurable_of_tendsto_ae atTop hsm ?_
      have h1 : ∀ᵐ p ∂(ν.prod ζ), InnerProductSpace.HarmonicOnNhd (F p.1) (Metric.ball 0 r) :=
        Measure.quasiMeasurePreserving_fst.ae hFν
      have h2 : ∀ᵐ p ∂(ν.prod ζ), p.2 ∈ B1 :=
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet)
      filter_upwards [h1, h2] with p hp hp2
      have hlim : Tendsto (fun n => s n p.2) atTop (𝓝 (y + ρ • p.2)) :=
        SimpleFunc.tendsto_approxOn hmeas h0 (subset_closure (hpt _ hp2))
      exact (hp _ (hpt _ hp2)).1.continuousAt.tendsto.comp hlim
    have hint : Integrable (Function.uncurry fun x z => F x (y + ρ • z) * w z) (ν.prod ζ) := by
      refine (hGν.comp_fst ζ).mono' (hjoint.mul
        (continuous_w.measurable.comp measurable_snd).aestronglyMeasurable) ?_
      have h1 : ∀ᵐ p ∂(ν.prod ζ), ∀ τ ∈ Metric.ball (0 : E3) r, |F p.1 τ| ≤ G p.1 :=
        Measure.quasiMeasurePreserving_fst.ae hbν
      have h2 : ∀ᵐ p ∂(ν.prod ζ), p.2 ∈ B1 :=
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet)
      filter_upwards [h1, h2] with p hp hp2
      simp only [Function.uncurry]
      rw [norm_mul, Real.norm_of_nonneg (w_nonneg _), Real.norm_eq_abs]
      have h3 := hp _ (hpt _ hp2)
      calc |F p.1 (y + ρ • p.2)| * w p.2 ≤ G p.1 * 1 :=
            mul_le_mul h3 (w_le_one _) (w_nonneg _) ((abs_nonneg _).trans h3)
        _ = G p.1 := mul_one _
    have hB : ∀ f : E3 → ℝ, ∫ z, f z * w z = ∫ z, f z * w z ∂ζ := fun f => by
      rw [hζ, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      rw [w_zero (one_lt_of_notMem hz).le, mul_zero]
    have hyb : y ∈ Metric.ball (0 : E3) r := by
      rw [mem_ball_zero_iff]; linarith
    rw [hB (fun z => u (y + ρ • z))]
    calc ∫ z, u (y + ρ • z) * w z ∂ζ
        = ∫ z, ∫ x, F x (y + ρ • z) * w z ∂ν ∂ζ := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [hu]
          rw [integral_mul_const]
      _ = ∫ x, ∫ z, F x (y + ρ • z) * w z ∂ζ ∂ν := (integral_integral_swap hint).symm
      _ = ∫ x, F x y * Iw ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hFν] with x hx
          rw [← hB (fun z => F x (y + ρ • z))]
          exact mvi_of_harmonic hx y ρ hρ hyr
      _ = u y * Iw := by rw [integral_mul_const]
  have hharm := harmonic_of_mvi hcont hmvi
  intro τ hτ
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (hharm τ hτ)
  filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with z hz using (heq z hz).symm

end Results.Wall

import Results.Exchange.SupBound.Coulomb
import Results.Exchange.SupBound.Profile

/-! Package B6: the differential inequality for the weighted integrals of `|u|²`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff

namespace Results.Exchange.SupB

variable {n : ℕ}

/-- `∫ (r² - |z - x|²)₊^k |u|²`. -/
def Tk (u : H1Fun n) (x : Pos n) (k : ℕ) (r : ℝ) : ℝ :=
  ∫ z, max (tz x r z) 0 ^ k * ‖u.ψ z‖ ^ 2

/-- The weighted function is integrable. -/
theorem integrable_Tk (u : H1Fun n) (x : Pos n) {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Integrable fun z => max (tz x r z) 0 ^ k * ‖u.ψ z‖ ^ 2 := by
  have hc : Continuous fun z => max (tz x r z) 0 ^ k :=
    ((contDiff_tz x r).continuous.max continuous_const).pow k
  have hs : HasCompactSupport fun z => max (tz x r z) 0 ^ k := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun z hz => ?_
    refine mem_ball_of_tz hr ?_
    by_contra h
    exact hz (by simp [max_eq_right (not_lt.1 h), hk])
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  exact ((memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp).bdd_mul
    hc.aestronglyMeasurable (.of_forall hB)

/-- The integrals are nonnegative. -/
theorem Tk_nonneg (u : H1Fun n) (x : Pos n) (k : ℕ) (r : ℝ) : 0 ≤ Tk u x k r :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (le_max_right _ _) _) (sq_nonneg _)

/-- `t ≤ r²`. -/
theorem max_tz_le (x z : Pos n) (r : ℝ) : max (tz x r z) 0 ≤ r ^ 2 := by
  refine max_le ?_ (sq_nonneg r)
  unfold tz
  have : 0 ≤ ∑ j, ‖z j - x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The integral with the power `k + 1` is at most `r²` times the one with `k`. -/
theorem Tk_succ_le (u : H1Fun n) (x : Pos n) {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Tk u x (k + 1) r ≤ r ^ 2 * Tk u x k r := by
  unfold Tk
  rw [← integral_const_mul]
  refine integral_mono (integrable_Tk u x (Nat.succ_ne_zero k) hr)
    ((integrable_Tk u x hk hr).const_mul _) fun z => ?_
  dsimp only
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_right (max_tz_le x z r)
    (mul_nonneg (pow_nonneg (le_max_right _ _) _) (sq_nonneg _))

/-- The volume of the unit ball of configuration space. -/
def vol1 (n : ℕ) : ℝ := volume.real (Metric.closedBall (0 : Pos n) 1)

/-- The volume of the unit ball is nonnegative. -/
theorem vol1_nonneg (n : ℕ) : 0 ≤ vol1 n := measureReal_nonneg

/-- The dimension of configuration space. -/
theorem finrank_Pos (n : ℕ) : Module.finrank ℝ (Pos n) = 3 * n := by
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

/-- The volume of a ball of radius `r`. -/
theorem vol_ball (x : Pos n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ (3 * n) * vol1 n := by
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_Pos, vol1]

/-- The differential inequality for one smooth weight. -/
theorem step_smooth (C : Fin n → E3) (u : H1Fun n) (V F : Pos n → ℝ) (hV : Measurable V)
    (hF : Measurable F) {K M P : ℝ} (hK : 0 ≤ K) (hP : ∀ y, |pf y| ≤ P) {x₀ x : Pos n}
    (hx : x ∈ Metric.closedBall x₀ 1) {r e : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 < e)
    (hVb : ∀ z ∈ Metric.closedBall x₀ 2, |V z| ≤ K * wt C z)
    (hFb : ∀ z ∈ Metric.closedBall x₀ 2, |F z| ≤ M)
    (heq : ∀ χ : Pos n → ℂ, IsTestFunction χ → tsupport χ ⊆ Metric.closedBall x₀ 2 →
      1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv χ j b x * u.grad j b x)
        + ∫ x, (V x : ℂ) * (χ x * u.ψ x) = ∫ x, χ x * (F x : ℂ)) :
    -(8 * P ^ 2 * r ^ 3 * Tk u x 2 r)
        - (4 * K + 2 + K * nterm n * (4 * K * nterm n + 1)) / r * Tk u x 4 r
        - 2 * M ^ 2 * (r ^ (3 * n + 8) * vol1 n)
      ≤ ∫ z, (∑ j, ∑ b, rd (rd (fun z => alf x r e z ^ 2) j b) j b z) * ‖u.ψ z‖ ^ 2 := by
  have hN := nterm_nonneg n
  set α := alf x r e with hα
  have hαs : ContDiff ℝ ∞ α := contDiff_alf x r e
  have hαc : HasCompactSupport α := hasCompactSupport_alf x hr.le he.le
  set β : Pos n → ℝ := fun z => α z ^ 2 with hβ
  have hβs : ContDiff ℝ ∞ β := hαs.pow 2
  have hβc : HasCompactSupport β := hαc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hsub : Metric.closedBall x r ⊆ Metric.closedBall x₀ 2 := by
    refine Metric.closedBall_subset_closedBall' ?_
    have := Metric.mem_closedBall.1 hx
    linarith
  have hsupβ : Function.support β ⊆ Metric.closedBall x r := by
    intro z hz
    refine support_alf_subset x hr.le he.le fun h => hz ?_
    simp [hβ, hα, h]
  have htβ : tsupport β ⊆ Metric.closedBall x r :=
    closure_minimal hsupβ Metric.isClosed_closedBall
  have hmemβ : ∀ z, β z ≠ 0 → z ∈ Metric.closedBall x₀ 2 := fun z hz => hsub (hsupβ hz)
  have hmemα : ∀ z, α z ≠ 0 → z ∈ Metric.closedBall x₀ 2 := fun z hz =>
    hsub (support_alf_subset x hr.le he.le hz)
  have hid := identity C u V F hV hF hK hβs hβc (fun z hz => hVb z (hmemβ z hz))
    (fun z hz => hFb z (hmemβ z hz)) (fun χ hχ hs => heq χ hχ ((hs.trans htβ).trans hsub))
  set d : ℝ := r / (4 * K * nterm n + 1) with hd
  have hKN : 0 ≤ 4 * K * nterm n := by positivity
  have hden : 0 < 4 * K * nterm n + 1 := by linarith
  have hd0 : 0 < d := div_pos hr hden
  have hpot := pot_ge C u V hK hαs hαc (fun z hz => hVb z (hmemα z hz)) hd0
  set G : ℝ := ∑ j, ∑ b, ∫ z, α z ^ 2 * ‖u.grad j b z‖ ^ 2 with hG
  set H : ℝ := ∫ z, (∑ j, ∑ b, rd α j b z ^ 2) * ‖u.ψ z‖ ^ 2 with hH
  set W : ℝ := ∫ z, α z ^ 2 * ‖u.ψ z‖ ^ 2 with hW
  set Pt : ℝ := ∫ z, V z * α z ^ 2 * ‖u.ψ z‖ ^ 2 with hPt
  set Q : ℝ := ∫ z, β z * F z * (u.ψ z).re with hQ
  change ∫ z, (∑ j, ∑ b, rd (rd β j b) j b z) * ‖u.ψ z‖ ^ 2
    = 2 * G + 4 * Pt - 4 * Q at hid
  change _ ≤ ∫ z, (∑ j, ∑ b, rd (rd β j b) j b z) * ‖u.ψ z‖ ^ 2
  rw [hid]
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hH0 : 0 ≤ H := integral_nonneg fun _ => mul_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hW0 : 0 ≤ W := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- pointwise bounds of the weight
  have hmax : ∀ z, α z ^ 2 ≤ max (tz x r z) 0 ^ 4 := by
    intro z
    rcases le_or_gt (tz x r z) 0 with h | h
    · rw [hα, alf_eq_zero he.le h, max_eq_right h]
      simp
    · have s0 := Real.smoothTransition.nonneg (tz x r z / e)
      have s1 := Real.smoothTransition.le_one (tz x r z / e)
      have h1 : α z ≤ tz x r z ^ 2 := mul_le_of_le_one_right (sq_nonneg _) s1
      have h0 : 0 ≤ α z := mul_nonneg (sq_nonneg _) s0
      rw [max_eq_left h.le]
      exact (pow_le_pow_left₀ h0 h1 2).trans_eq (by ring)
  have hgradα : ∀ z, ∑ j, ∑ b, rd α j b z ^ 2 ≤ 4 * P ^ 2 * r ^ 2 * max (tz x r z) 0 ^ 2 := by
    intro z
    have e1 : ∑ j, ∑ b, rd α j b z ^ 2
        = af1 e (tz x r z) ^ 2 * (4 * ∑ j, ‖z j - x j‖ ^ 2) := by
      rw [← sum_dt_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hα, rd_alf x r he.ne', mul_pow]
    rw [e1]
    rcases le_or_gt (tz x r z) 0 with h | h
    · have h0 := (pf_nonpos (div_nonpos_of_nonpos_of_nonneg h he.le)).2.1
      rw [af1, h0, max_eq_right h]
      simp
    · have hs : ∑ j, ‖z j - x j‖ ^ 2 ≤ r ^ 2 := by
        unfold tz at h
        linarith
      have hs0 : 0 ≤ ∑ j, ‖z j - x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hp : pf (tz x r z / e) ^ 2 ≤ P ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hP _) 2
      rw [af1, mul_pow, max_eq_left h.le]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hp (sq_nonneg (tz x r z)))
        (mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 4 by norm_num))
        (by positivity) (by positivity)
      exact h2.trans_eq (by ring)
  have hWle : W ≤ Tk u x 4 r := by
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrable_Tk u x four_ne_zero hr.le) (.of_forall fun z => ?_)
    exact mul_le_mul_of_nonneg_right (hmax z) (sq_nonneg _)
  have hHle : H ≤ 4 * P ^ 2 * r ^ 2 * Tk u x 2 r := by
    rw [Tk, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      ((integrable_Tk u x two_ne_zero hr.le).const_mul _) (.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hgradα z) (sq_nonneg _)
  -- the source term
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hFb x (Metric.closedBall_subset_closedBall one_le_two hx))
  have hQle : Q ≤ (M ^ 2 * (r ^ (3 * n + 8) * vol1 n) + W) / 2 := by
    have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
    have iW : Integrable fun z => β z * ‖u.ψ z‖ ^ 2 := by
      obtain ⟨B, hB⟩ := hβc.exists_bound_of_continuous hβs.continuous
      exact hu2.bdd_mul hβs.continuous.aestronglyMeasurable (.of_forall hB)
    have iB : Integrable β := hβs.continuous.integrable_of_hasCompactSupport hβc
    have hBint : ∫ z, β z ≤ r ^ (3 * n + 8) * vol1 n := by
      have h1 : ∫ z, β z ≤ ∫ z, (Metric.closedBall x r).indicator (fun _ => r ^ 8) z := by
        refine integral_mono iB ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne)) fun z => ?_
        by_cases hz : z ∈ Metric.closedBall x r
        · rw [Set.indicator_of_mem hz]
          refine (hmax z).trans ?_
          exact (pow_le_pow_left₀ (le_max_right _ _) (max_tz_le x z r) 4).trans_eq (by ring)
        · rw [Set.indicator_of_notMem hz]
          exact le_of_eq (by_contra fun h => hz (hsupβ h))
      rw [integral_indicator_const _ measurableSet_closedBall, vol_ball x hr.le,
        smul_eq_mul] at h1
      exact h1.trans_eq (by ring)
    have h2 : Q ≤ ∫ z, (M ^ 2 * β z + β z * ‖u.ψ z‖ ^ 2) / 2 := by
      refine (le_abs_self Q).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (((iB.const_mul _).add iW).div_const 2)
        (.of_forall fun z => ?_)
      have hβ0 : 0 ≤ β z := sq_nonneg _
      rcases eq_or_ne (β z) 0 with h0 | h0
      · simp [h0]
      · have hF' := hFb z (hmemβ z h0)
        have hre : |(u.ψ z).re| ≤ ‖u.ψ z‖ := Complex.abs_re_le_norm _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hβ0]
        have h3 : |F z| * |(u.ψ z).re| ≤ M * ‖u.ψ z‖ :=
          mul_le_mul hF' hre (abs_nonneg _) hM0
        have h4 := two_mul_le_add_sq M ‖u.ψ z‖
        have h5 := mul_le_mul_of_nonneg_left (show |F z| * |(u.ψ z).re|
          ≤ (M ^ 2 + ‖u.ψ z‖ ^ 2) / 2 by linarith) hβ0
        rw [mul_assoc]
        exact h5.trans_eq (by ring)
    rw [integral_div, integral_add (iB.const_mul _) iW, integral_const_mul] at h2
    have h6 := mul_le_mul_of_nonneg_left hBint (sq_nonneg M)
    change Q ≤ ((M ^ 2 * ∫ z, β z) + W) / 2 at h2
    linarith
  -- assembling
  have hT4 := Tk_nonneg u x 4 r
  have hT2 := Tk_nonneg u x 2 r
  set c : ℝ := 4 * K + 2 + K * nterm n * (4 * K * nterm n + 1) with hc
  have hdr : 4 * K * nterm n * d ≤ r := by
    rw [hd, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have h1 : 8 * K * nterm n * d * G ≤ 2 * G := by
    refine mul_le_mul_of_nonneg_right ?_ hG0
    linarith
  have h2 : 8 * K * nterm n * d * H ≤ 8 * P ^ 2 * r ^ 3 * Tk u x 2 r := by
    have h := mul_le_mul (show 8 * K * nterm n * d ≤ 2 * r by linarith) hHle hH0
      (by linarith)
    exact h.trans_eq (by ring)
  have h3 : K * nterm n * (W / d) = K * nterm n * (4 * K * nterm n + 1) * W / r := by
    rw [hd]
    field_simp
  have h4 : (4 * K + 2) * W + K * nterm n * (W / d) ≤ c / r * Tk u x 4 r := by
    have h5 : (4 * K + 2) * W ≤ (4 * K + 2) * W / r := by
      rw [le_div_iff₀ hr]
      exact mul_le_of_le_one_right (by positivity) hr1
    have h6 : c * W / r ≤ c / r * Tk u x 4 r := by
      rw [div_mul_eq_mul_div]
      have : 0 ≤ c := by positivity
      gcongr
    have e2 : c * W / r = (4 * K + 2) * W / r
        + K * nterm n * (4 * K * nterm n + 1) * W / r := by
      rw [hc]
      ring
    linarith
  have h7 : 4 * (K * (W + nterm n * (d * (2 * G + 2 * H) + W / (4 * d))))
      = 4 * K * W + 8 * K * nterm n * d * G + 8 * K * nterm n * d * H
        + K * nterm n * (W / d) := by
    field_simp
    ring
  linarith

/-- The limit of the Laplacian of the weights as the smoothing disappears. -/
theorem tendsto_lap (u : H1Fun n) (x : Pos n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Tendsto (fun m : ℕ => ∫ z, (∑ j, ∑ b,
        rd (rd (fun z => alf x r (1 / (m + 1)) z ^ 2) j b) j b z) * ‖u.ψ z‖ ^ 2) atTop
      (𝓝 (48 * r ^ 2 * Tk u x 2 r - 8 * (3 * n + 6) * Tk u x 3 r)) := by
  obtain ⟨P, hP0, hP⟩ := exists_pf_bound
  have he : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  simp only [lap_alf x r (he _).ne']
  set lim : Pos n → ℝ := fun z => 48 * r ^ 2 * (max (tz x r z) 0 ^ 2 * ‖u.ψ z‖ ^ 2)
    - 8 * (3 * n + 6) * (max (tz x r z) 0 ^ 3 * ‖u.ψ z‖ ^ 2) with hlim
  have i2 := (integrable_Tk u x two_ne_zero hr.le).const_mul (48 * r ^ 2)
  have i3 := (integrable_Tk u x three_ne_zero hr.le).const_mul (8 * (3 * n + 6))
  have e : ∫ z, lim z = 48 * r ^ 2 * Tk u x 2 r - 8 * (3 * n + 6) * Tk u x 3 r := by
    rw [hlim, integral_sub i2 i3, integral_const_mul, integral_const_mul]
    rfl
  rw [← e]
  set B : ℝ := (2 * P * P + 2 * P) * 4 + 6 * n * (2 * P) with hB
  have hu2 := (memLp_two_iff_integrable_sq_norm u.ψ_memLp.aestronglyMeasurable).1 u.ψ_memLp
  have hsum : Continuous fun z : Pos n => ∑ j, ‖z j - x j‖ ^ 2 :=
    continuous_finsetSum _ fun j _ => (((continuous_apply j).sub continuous_const).norm).pow 2
  refine tendsto_integral_of_dominated_convergence
    (fun z => (Metric.closedBall x r).indicator (fun z => B * ‖u.ψ z‖ ^ 2) z) ?_ ?_ ?_ ?_
  · intro m
    have ht := (contDiff_tz x r).continuous
    have h1 : Continuous (af (1 / (m + 1))) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_af (he m).ne' t).continuousAt
    have h2 : Continuous (af1 (1 / (m + 1))) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_af1 (he m).ne' t).continuousAt
    have h3 : Continuous qf := by
      unfold qf
      exact ((continuous_const.mul contDiff_st.continuous).add (continuous_const.mul
        (continuous_id.mul contDiff_st'.continuous))).add ((continuous_id.pow 2).mul
        (contDiff_infty_iff_deriv.1 contDiff_st').2.continuous)
    have h4 : Continuous (hf1 (1 / (m + 1))) := (continuous_const.mul h1).mul h2
    have h5 : Continuous (hf2 (1 / (m + 1))) :=
      ((continuous_const.mul h2).mul h2).add ((continuous_const.mul h1).mul
        (h3.comp (continuous_id.div_const _)))
    exact (((h5.comp ht).mul (continuous_const.mul hsum)).sub
      (continuous_const.mul (h4.comp ht))).aestronglyMeasurable.mul
      (u.ψ_memLp.aestronglyMeasurable.norm.pow 2)
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (hu2.const_mul B).integrableOn
  · intro m
    refine .of_forall fun z => ?_
    rcases le_or_gt (tz x r z) 0 with h | h
    · have hy := div_nonpos_of_nonpos_of_nonneg h (he m).le
      have h0 := pf_nonpos hy
      have h1 : hf1 (1 / (m + 1)) (tz x r z) = 0 := by rw [hf1, af1, h0.2.1]; ring
      have h2 : hf2 (1 / (m + 1)) (tz x r z) = 0 := by rw [hf2, af1, af, h0.2.1, h0.1]; ring
      rw [h1, h2]
      simp only [zero_mul, mul_zero, sub_zero, norm_zero]
      refine Set.indicator_nonneg (fun _ _ => ?_) z
      positivity
    · rw [Set.indicator_of_mem (mem_ball_of_tz hr.le h), norm_mul,
        Real.norm_of_nonneg (sq_nonneg ‖u.ψ z‖)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hs0 : 0 ≤ ∑ j, ‖z j - x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      have hs : ∑ j, ‖z j - x j‖ ^ 2 ≤ 1 := by
        unfold tz at h
        linarith
      have ht1 : tz x r z ≤ 1 := by
        unfold tz
        linarith
      set t := tz x r z
      set y := t / (1 / (m + 1))
      have s0 := Real.smoothTransition.nonneg y
      have s1 := Real.smoothTransition.le_one y
      have ha : |af (1 / (m + 1)) t| ≤ 1 := by
        rw [af, abs_of_nonneg (mul_nonneg (sq_nonneg _) s0)]
        exact (mul_le_mul (pow_le_one₀ h.le ht1) s1 s0 zero_le_one).trans_eq (one_mul 1)
      have ha1 : |af1 (1 / (m + 1)) t| ≤ P := by
        rw [af1, abs_mul, abs_of_pos h]
        exact (mul_le_mul ht1 (hP _).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul P)
      have h1 : |hf1 (1 / (m + 1)) t| ≤ 2 * P := by
        rw [hf1, abs_mul, abs_mul, abs_two]
        have := mul_le_mul ha ha1 (abs_nonneg _) zero_le_one
        linarith
      have h2 : |hf2 (1 / (m + 1)) t| ≤ 2 * P * P + 2 * P := by
        rw [hf2]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha1 zero_le_two) ha1 (abs_nonneg _)
            (by positivity)
        · rw [abs_mul, abs_mul, abs_two]
          have := mul_le_mul ha (hP y).2 (abs_nonneg _) zero_le_one
          change 2 * |af (1 / (m + 1)) t| * |qf y| ≤ 2 * P
          linarith
      rw [Real.norm_eq_abs, hB]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine mul_le_mul h2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_of_nonneg (by positivity)]
        linarith
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * n)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine .of_forall fun z => ?_
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt (tz x r z) 0 with h | h
    · refine .of_forall fun m => ?_
      have hy := div_nonpos_of_nonpos_of_nonneg h (he m).le
      have h0 := pf_nonpos hy
      have h1 : hf1 (1 / (m + 1)) (tz x r z) = 0 := by rw [hf1, af1, h0.2.1]; ring
      have h2 : hf2 (1 / (m + 1)) (tz x r z) = 0 := by rw [hf2, af1, af, h0.2.1, h0.1]; ring
      dsimp only
      rw [h1, h2, hlim]
      simp [max_eq_right h]
    · have hev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / (m + 1) < tz x r z :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const h
      filter_upwards [hev] with m hm
      have hy : 1 < tz x r z / (1 / (m + 1)) := (one_lt_div (he m)).2 hm
      have h0 := pf_one hy
      have h1 : hf1 (1 / (m + 1)) (tz x r z) = 4 * tz x r z ^ 3 := by
        rw [hf1, af1, af, h0.1, h0.2.1]
        ring
      have h2 : hf2 (1 / (m + 1)) (tz x r z) = 12 * tz x r z ^ 2 := by
        rw [hf2, af1, af, h0.1, h0.2.1, h0.2.2]
        ring
      have hs : ∑ j, ‖z j - x j‖ ^ 2 = r ^ 2 - tz x r z := by
        unfold tz
        ring
      rw [h1, h2, hlim, hs]
      simp only [max_eq_left h.le]
      ring

/-- The differential inequality for `T₂` and `T₃`. -/
theorem step (C : Fin n → E3) (u : H1Fun n) (V F : Pos n → ℝ) (hV : Measurable V)
    (hF : Measurable F) {K M P : ℝ} (hK : 0 ≤ K) (hP : ∀ y, |pf y| ≤ P) {x₀ x : Pos n}
    (hx : x ∈ Metric.closedBall x₀ 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hVb : ∀ z ∈ Metric.closedBall x₀ 2, |V z| ≤ K * wt C z)
    (hFb : ∀ z ∈ Metric.closedBall x₀ 2, |F z| ≤ M)
    (heq : ∀ χ : Pos n → ℂ, IsTestFunction χ → tsupport χ ⊆ Metric.closedBall x₀ 2 →
      1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv χ j b x * u.grad j b x)
        + ∫ x, (V x : ℂ) * (χ x * u.ψ x) = ∫ x, χ x * (F x : ℂ)) :
    -(8 * P ^ 2 * r ^ 3 * Tk u x 2 r)
        - (4 * K + 2 + K * nterm n * (4 * K * nterm n + 1)) / r * Tk u x 4 r
        - 2 * M ^ 2 * (r ^ (3 * n + 8) * vol1 n)
      ≤ 48 * r ^ 2 * Tk u x 2 r - 8 * (3 * n + 6) * Tk u x 3 r :=
  ge_of_tendsto' (tendsto_lap u x hr hr1) fun m =>
    step_smooth C u V F hV hF hK hP hx hr hr1 (by positivity : (0 : ℝ) < 1 / (m + 1))
      hVb hFb heq

end Results.Exchange.SupB

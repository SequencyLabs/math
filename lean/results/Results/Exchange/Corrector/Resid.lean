import Results.Exchange.Corrector.Base
import Results.Exchange.Corrector.Params

/-! The functions `k'` and `k` of the residence coordinate. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Cor

/-- First term of `k'/C₅`, as a function of `r = τ + R₀`. -/
def t1 (a r : ℝ) : ℝ := Lam a / ((Lam a + r) * Dm a r)
/-- Second term. -/
def t2 (a r : ℝ) : ℝ := Lam a / Dm a r ^ 2
/-- Third term. -/
def t3 (a r : ℝ) : ℝ := 1 / mm a / (1 + (r / (8 * Lam a)) ^ 4)
/-- Fourth term. -/
def t4 (a r : ℝ) : ℝ := Lam a ^ (-(1 / 2) : ℝ) * (1 + r) ^ (-(5 / 4) : ℝ)
/-- `k'/C₅`. -/
def kr (a r : ℝ) : ℝ := t1 a r + t2 a r + t3 a r + t4 a r

/-- `k'` in terms of `kr`. -/
theorem kc1_eq (C5 a τ : ℝ) : kc1 C5 a τ = C5 * kr a (τ + R0 a) := rfl

/-- The derivative of `kr`. -/
def kr1 (a r : ℝ) : ℝ := -(t1 a r * (1 / (Lam a + r) + (r - a) / Dm a r ^ 2)
  + t2 a r * (2 * (r - a) / Dm a r ^ 2)
  + t3 a r * (4 * (r / (8 * Lam a)) ^ 3 / (8 * Lam a) / (1 + (r / (8 * Lam a)) ^ 4))
  + t4 a r * (5 / 4 / (1 + r)))

variable {a r : ℝ}

/-- The parameters are positive. -/
theorem pos_par (ha : 0 < a) : 0 < Lam a ∧ 0 < mm a :=
  ⟨Real.rpow_pos_of_pos ha _, Real.rpow_pos_of_pos ha _⟩

/-- `D ≥ m`, `D ≥ |a-r|`, `D > 0`. -/
theorem Dm_bounds (ha : 0 < a) (r : ℝ) :
    0 < Dm a r ∧ mm a ≤ Dm a r ∧ |a - r| ≤ Dm a r ∧ Dm a r ≤ mm a + |a - r| ∧
      Dm a r ^ 2 = mm a ^ 2 + (a - r) ^ 2 := by
  have hm := (pos_par ha).2
  have h0 : 0 < mm a ^ 2 + (a - r) ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.2 h0, ?_, ?_, ?_, Real.sq_sqrt h0.le⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - r)])
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
  · unfold Dm
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (a - r), sq_abs (a - r)]

/-- All four terms are nonnegative for `r ≥ 0`. -/
theorem t_nonneg (ha : 0 < a) (hr : 0 ≤ r) :
    0 ≤ t1 a r ∧ 0 ≤ t2 a r ∧ 0 ≤ t3 a r ∧ 0 ≤ t4 a r := by
  obtain ⟨hL, hm⟩ := pos_par ha
  have hD := (Dm_bounds ha r).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold t1; positivity
  · unfold t2; positivity
  · unfold t3; positivity
  · exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (by linarith) _)

/-- `kr ≥ 0`. -/
theorem kr_nonneg (ha : 0 < a) (hr : 0 ≤ r) : 0 ≤ kr a r := by
  obtain ⟨h1, h2, h3, h4⟩ := t_nonneg ha hr
  unfold kr; linarith

/-- The derivative of `D`. -/
theorem hasDerivAt_Dm (ha : 0 < a) (r : ℝ) : HasDerivAt (Dm a) ((r - a) / Dm a r) r := by
  obtain ⟨hD, _, _, _, _⟩ := Dm_bounds ha r
  have hm := (pos_par ha).2
  have h : HasDerivAt (fun r : ℝ => mm a ^ 2 + (a - r) ^ 2) (2 * (r - a)) r := by
    refine ((((hasDerivAt_id r).const_sub a).pow 2).const_add (mm a ^ 2)).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  refine (h.sqrt (by positivity)).congr_deriv ?_
  show 2 * (r - a) / (2 * Dm a r) = (r - a) / Dm a r
  field_simp

/-- The derivative of `kr`. -/
theorem hasDerivAt_kr (ha : 0 < a) (hr : 0 < r) : HasDerivAt (kr a) (kr1 a r) r := by
  obtain ⟨hL, hm⟩ := pos_par ha
  obtain ⟨hD, _⟩ := Dm_bounds ha r
  have dD := hasDerivAt_Dm ha r
  have h1 := (hasDerivAt_const r (Lam a)).div (((hasDerivAt_id r).const_add (Lam a)).mul dD)
    (mul_pos (by simp only [id_eq]; linarith : 0 < Lam a + id r) hD).ne'
  have h2 := (hasDerivAt_const r (Lam a)).div (dD.pow 2) (pow_pos hD 2).ne'
  have h3 := (hasDerivAt_const r (1 / mm a)).div
    ((((hasDerivAt_id r).div_const (8 * Lam a)).pow 4).const_add 1)
    (show (1 : ℝ) + (id r / (8 * Lam a)) ^ 4 ≠ 0 by positivity)
  have h4 := (((hasDerivAt_id r).const_add 1).rpow_const (p := (-(5 / 4) : ℝ))
    (Or.inl (show (1 : ℝ) + id r ≠ 0 by simp only [id_eq]; positivity))).const_mul
    (Lam a ^ (-(1 / 2) : ℝ))
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  unfold kr1 t1 t2 t3 t4
  have h0 : (1 : ℝ) + r ≠ 0 := by positivity
  have e : (1 + r) ^ ((-(5 / 4) : ℝ) - 1) = (1 + r) ^ (-(5 / 4) : ℝ) / (1 + r) := by
    rw [Real.rpow_sub_one h0]
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply]
  rw [e]
  have hLr : Lam a + r ≠ 0 := by positivity
  have hD' := hD.ne'
  have h5 : (1 : ℝ) + (r / (8 * Lam a)) ^ 4 ≠ 0 := by positivity
  have hm' := hm.ne'
  have hL' := hL.ne'
  generalize (1 + r) ^ (-(5 / 4) : ℝ) = P
  generalize Lam a ^ (-(1 / 2) : ℝ) = L2
  generalize Dm a r = D at hD' ⊢
  generalize hv : r / (8 * Lam a) = v at h5 ⊢
  generalize hq : (1 : ℝ) + v ^ 4 = Q at h5 ⊢
  field_simp
  ring

/-- `kr1` is continuous for `r > 0`. -/
theorem continuousOn_kr1 (ha : 0 < a) : ContinuousOn (kr1 a) (Set.Ioi 0) := by
  obtain ⟨hL, hm⟩ := pos_par ha
  have cD : Continuous (Dm a) := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_Dm ha s).continuousAt
  intro r hr
  have hr : 0 < r := hr
  obtain ⟨hD, _⟩ := Dm_bounds ha r
  have cd : ContinuousAt (Dm a) r := cD.continuousAt
  have hD' := hD.ne'
  have hD2 : Dm a r ^ 2 ≠ 0 := pow_ne_zero _ hD'
  have hLr : Lam a + r ≠ 0 := by positivity
  have h5 : (1 : ℝ) + (r / (8 * Lam a)) ^ 4 ≠ 0 := by positivity
  have h6 : (1 : ℝ) + r ≠ 0 := by positivity
  have c1 : ContinuousAt (t1 a) r :=
    continuousAt_const.div ((continuousAt_const.add continuousAt_id).mul cd)
      (mul_ne_zero hLr hD')
  have c2 : ContinuousAt (t2 a) r := continuousAt_const.div (cd.pow 2) hD2
  have c3 : ContinuousAt (t3 a) r :=
    continuousAt_const.div (continuousAt_const.add ((continuousAt_id.div_const _).pow 4)) h5
  have c4 : ContinuousAt (t4 a) r :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h6))
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.neg ?_
  refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_
  · exact c1.mul ((continuousAt_const.div (continuousAt_const.add continuousAt_id) hLr).add
      ((continuousAt_id.sub continuousAt_const).div (cd.pow 2) hD2))
  · exact c2.mul ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (cd.pow 2) hD2)
  · refine c3.mul ?_
    refine ((continuousAt_const.mul ((continuousAt_id.div_const _).pow 3)).div_const _).div
      (continuousAt_const.add ((continuousAt_id.div_const _).pow 4)) h5
  · exact c4.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id) h6)

/-- `|k''| ≤ k'/6400`. -/
theorem kr1_bound (ha : 0 < a) (hL : 6400 ≤ Lam a) (hm : 6400 ≤ mm a) (hr : 8000 ≤ r) :
    |kr1 a r| ≤ kr a r / 6400 := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < Lam a := by linarith
  have hm0 : 0 < mm a := by linarith
  obtain ⟨n1, n2, n3, n4⟩ := t_nonneg ha hr0.le
  obtain ⟨hD, hDm, hDa, _, hD2⟩ := Dm_bounds ha r
  have hD2m : mm a ^ 2 ≤ Dm a r ^ 2 := pow_le_pow_left₀ hm0.le hDm 2
  have e1 : |(r - a) / Dm a r ^ 2| ≤ 1 / (2 * mm a) := by
    rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_div_iff₀ (pow_pos hD 2) (by positivity), hD2,
      abs_sub_comm]
    nlinarith [sq_nonneg (|a - r| - mm a), sq_abs (a - r)]
  have f1 : |1 / (Lam a + r) + (r - a) / Dm a r ^ 2| ≤ 1 / 6400 := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |1 / (Lam a + r)| ≤ 1 / 12800 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h2 : 1 / (2 * mm a) ≤ 1 / 12800 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have f2 : |2 * (r - a) / Dm a r ^ 2| ≤ 1 / 6400 := by
    rw [mul_div_assoc, abs_mul, abs_two]
    have h1 : 2 * (1 / (2 * mm a)) = 1 / mm a := by field_simp
    have h2 : 1 / mm a ≤ 1 / 6400 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hm
    linarith
  have f3 : |4 * (r / (8 * Lam a)) ^ 3 / (8 * Lam a) / (1 + (r / (8 * Lam a)) ^ 4)|
      ≤ 1 / 6400 := by
    set v := r / (8 * Lam a) with hv
    have v0 : 0 ≤ v := by positivity
    have hv3 : v ^ 3 ≤ 1 + v ^ 4 := by
      rcases le_total v 1 with h | h
      · have := pow_le_one₀ v0 h (n := 3)
        have := pow_nonneg v0 4
        linarith
      · have := pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)
        linarith
    have h4 : 0 < 1 + v ^ 4 := by positivity
    rw [abs_of_nonneg (by positivity), div_le_iff₀ h4, div_le_iff₀ (by positivity)]
    have h5 : 4 ≤ 1 / 6400 * (8 * Lam a) := by linarith
    calc 4 * v ^ 3 ≤ 4 * (1 + v ^ 4) := by linarith
      _ ≤ (1 / 6400 * (8 * Lam a)) * (1 + v ^ 4) := mul_le_mul_of_nonneg_right h5 h4.le
      _ = 1 / 6400 * (1 + v ^ 4) * (8 * Lam a) := by ring
  have f4 : |5 / 4 / (1 + r)| ≤ 1 / 6400 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  unfold kr1 kr
  rw [abs_neg]
  have g : ∀ t f : ℝ, 0 ≤ t → |f| ≤ 1 / 6400 → |t * f| ≤ t / 6400 := by
    intro t f ht hf
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hf ht).trans (le_of_eq (by ring))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  have := g _ _ n1 f1
  have := g _ _ n2 f2
  have := g _ _ n3 f3
  have := g _ _ n4 f4
  linarith

/-! ### `k` -/

/-- `k'` is differentiable for `τ > -R₀`. -/
theorem hasDerivAt_kc1 (ha : 0 < a) {C5 t : ℝ} (ht : -R0 a < t) :
    HasDerivAt (kc1 C5 a) (C5 * kr1 a (t + R0 a)) t := by
  have h : 0 < t + R0 a := by linarith
  have := ((hasDerivAt_kr ha h).comp t ((hasDerivAt_id t).add_const (R0 a))).const_mul C5
  simp only [mul_one] at this
  exact this

/-- `k' = kc1`. -/
theorem hasDerivAt_kc (ha : 0 < a) (hR : 0 < R0 a) {C5 t : ℝ} (ht : -R0 a < t) :
    HasDerivAt (kc C5 a) (kc1 C5 a t) t := by
  have hc : ContinuousOn (kc1 C5 a) (Set.Ioi (-R0 a)) := fun s hs =>
    (hasDerivAt_kc1 ha hs).continuousAt.continuousWithinAt
  have hsub : Set.uIcc 0 t ⊆ Set.Ioi (-R0 a) := by
    intro s hs
    have h1 : -R0 a < min 0 t := lt_min (by linarith) ht
    exact h1.trans_le hs.1
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (isOpen_Ioi.mem_nhds ht))

/-- `k` is `C²` near the half line. -/
theorem contDiffAt_kc (ha : 0 < a) (hR : 0 < R0 a) {C5 t : ℝ} (ht : -R0 a < t) :
    ContDiffAt ℝ 2 (kc C5 a) t := by
  refine contDiffAt_two (s := Set.Ioi (-R0 a)) isOpen_Ioi (f1 := kc1 C5 a)
    (f2 := fun t => C5 * kr1 a (t + R0 a)) (fun s hs => hasDerivAt_kc ha hR hs)
    (fun s hs => hasDerivAt_kc1 ha hs) ?_ ht
  refine continuousOn_const.mul ((continuousOn_kr1 ha).comp
    (continuousOn_id.add continuousOn_const) fun s hs => ?_)
  have : -R0 a < s := hs
  show (0 : ℝ) < s + R0 a
  linarith

/-- The first two derivatives of `k`. -/
theorem deriv_kc (ha : 0 < a) (hR : 0 < R0 a) {C5 t : ℝ} (ht : -R0 a < t) :
    deriv (kc C5 a) t = kc1 C5 a t ∧ deriv (deriv (kc C5 a)) t = C5 * kr1 a (t + R0 a) := by
  refine ⟨(hasDerivAt_kc ha hR ht).deriv, ?_⟩
  have e : deriv (kc C5 a) =ᶠ[𝓝 t] kc1 C5 a := by
    filter_upwards [eventually_gt_nhds ht] with s hs using (hasDerivAt_kc ha hR hs).deriv
  rw [e.deriv_eq]
  exact (hasDerivAt_kc1 ha ht).deriv

/-- `k ≥ 0` on the half line. -/
theorem kc_nonneg (ha : 0 < a) (hR : 0 < R0 a) {C5 τ : ℝ} (hC : 0 ≤ C5) (hτ : 0 ≤ τ) :
    0 ≤ kc C5 a τ := by
  refine intervalIntegral.integral_nonneg hτ fun t ht => ?_
  rw [kc1_eq]
  exact mul_nonneg hC (kr_nonneg ha (by linarith [ht.1]))

end Results.Exchange.Cor

import Results.Exchange.Corrector.Base
import Results.Exchange.Corrector.Params

/-! The function `k_s'` of the slab coordinate. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Cor

/-- The smooth form of `p(s)`. -/
def qs (s : ℝ) : ℝ := √10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s))

/-- `√(1+s²)` is at least `1`, `s` and `-s`. -/
theorem root_bounds (s : ℝ) : 1 ≤ √(1 + s ^ 2) ∧ |s| ≤ √(1 + s ^ 2) ∧ √(1 + s ^ 2) ≤ 1 + |s| := by
  refine ⟨?_, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg s, sq_abs s]

/-- `s₊ ≤ spl s ≤ s₊ + 1/2`, and `spl s > 0`. -/
theorem spl_bounds (s : ℝ) : 0 < spl s ∧ s ≤ spl s ∧ spl s ≤ max s 0 + 1 / 2 := by
  obtain ⟨_, h2, h3⟩ := root_bounds s
  have h4 : |s| < √(1 + s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have h5 := neg_abs_le s
  have h6 := le_abs_self s
  unfold spl
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total 0 s with h | h
  · rw [max_eq_left h]; rw [abs_of_nonneg h] at h3; linarith
  · rw [max_eq_right h]; rw [abs_of_nonpos h] at h3; linarith

/-- `0 < q ≤ 1`. -/
theorem qs_bounds (s : ℝ) : 0 < qs s ∧ qs s ≤ 1 := by
  obtain ⟨h1, _, _⟩ := root_bounds s
  have h2 := (spl_bounds s).1
  have a : 0 < √(10 + √(1 + s ^ 2)) := Real.sqrt_pos.2 (by linarith)
  have b : 0 < √(10 + spl s) := Real.sqrt_pos.2 (by linarith)
  refine ⟨div_pos (Real.sqrt_pos.2 (by norm_num)) (mul_pos a b), ?_⟩
  unfold qs
  rw [div_le_one (mul_pos a b), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `q ≤ √10/(10+s)` for `s ≥ 0`. -/
theorem qs_le_inv {s : ℝ} (hs : 0 ≤ s) : qs s ≤ 4 / (10 + s) := by
  obtain ⟨_, h2, _⟩ := root_bounds s
  have h3 := (spl_bounds s).2.1
  rw [abs_of_nonneg hs] at h2
  have hp : 0 < 10 + s := by linarith
  have a : √(10 + s) ≤ √(10 + √(1 + s ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have b : √(10 + s) ≤ √(10 + spl s) := Real.sqrt_le_sqrt (by linarith)
  have c : 10 + s ≤ √(10 + √(1 + s ^ 2)) * √(10 + spl s) := by
    conv_lhs => rw [← Real.mul_self_sqrt hp.le]
    exact mul_le_mul a b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h10 : √10 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact div_le_div₀ (by norm_num) h10 hp c

/-- `M ≤ 4q`: the repulsion factor is dominated by `q`. -/
theorem M_le_qs {M s D ξ : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1) (h2 : M ≤ (√(D * (1 + ξ)))⁻¹)
    (hD : |s| ≤ D) (hξ : 0 ≤ ξ) (hξs : 2 * s ≤ ξ) : M ≤ 4 * qs s := by
  obtain ⟨u1, _, u3⟩ := root_bounds s
  obtain ⟨p0, _, p2⟩ := spl_bounds s
  set u := √(1 + s ^ 2) with hu
  set v := spl s with hv
  have a : 0 < √(10 + u) := Real.sqrt_pos.2 (by linarith)
  have b : 0 < √(10 + v) := Real.sqrt_pos.2 (by linarith)
  have key : M ^ 2 * ((10 + u) * (10 + v)) ≤ 160 := by
    have hM2 : M ^ 2 ≤ 1 := by nlinarith
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
    have hMD : M ^ 2 * (D * (1 + ξ)) ≤ 1 := by
      rcases eq_or_lt_of_le (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ 1 + ξ)) with h | h
      · rw [← h, mul_zero]; exact zero_le_one
      have hs : 0 < √(D * (1 + ξ)) := Real.sqrt_pos.2 h
      have h3 : M * √(D * (1 + ξ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h2 hs.le
        rwa [inv_mul_cancel₀ hs.ne'] at this
      have h4 := pow_le_pow_left₀ (mul_nonneg h0 hs.le) h3 2
      rwa [mul_pow, Real.sq_sqrt h.le, one_pow] at h4
    rcases le_total s 1 with hs | hs
    · have hv' : v ≤ 3 / 2 := by
        refine p2.trans ?_
        have : max s 0 ≤ 1 := max_le hs zero_le_one
        linarith
      have h5 : M ^ 2 * |s| ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hMD
        exact hD.trans (le_mul_of_one_le_right hD0 (by linarith))
      have h6 : M ^ 2 * (10 + u) ≤ 12 := by
        have : M ^ 2 * (10 + u) ≤ M ^ 2 * (11 + |s|) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        nlinarith
      rw [← mul_assoc]
      nlinarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ 10 + u)]
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)] at u3 hD
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ s)] at p2
      have h5 : M ^ 2 * (s * (1 + 2 * s)) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hMD
        exact mul_le_mul hD (by linarith) (by linarith) hD0
      have h6 : M ^ 2 * ((10 + u) * (10 + v)) ≤ M ^ 2 * ((11 + s) * (11 + s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith)
          (by linarith)) (sq_nonneg _)
      refine h6.trans ?_
      have h7 : (11 + s) * (11 + s) ≤ 24 + 160 * (s * (1 + 2 * s)) - 24 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg M)
      nlinarith
  have h9 : (M * (√(10 + u) * √(10 + v))) ^ 2 ≤ (4 * √10) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by norm_num)]
    linarith
  have h10 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h9
  unfold qs
  rw [← hu, ← hv, mul_div_assoc', le_div_iff₀ (mul_pos a b)]
  exact h10

/-- The derivative of `spl`. -/
def spl1 (s : ℝ) : ℝ := (1 + s / √(1 + s ^ 2)) / 2

/-- The logarithmic derivative data of `√(1+s²)`. -/
theorem hasDerivAt_root (s : ℝ) :
    HasDerivAt (fun s => √(1 + s ^ 2)) (s / √(1 + s ^ 2)) s := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  refine (h.sqrt (by positivity)).congr_deriv ?_
  have : √(1 + s ^ 2) ≠ 0 := by positivity
  field_simp

/-- `|s/√(1+s²)| ≤ 1`. -/
theorem abs_ratio (s : ℝ) : |s / √(1 + s ^ 2)| ≤ 1 := by
  obtain ⟨h1, h2, _⟩ := root_bounds s
  rw [abs_div, abs_of_pos (by linarith : 0 < √(1 + s ^ 2)), div_le_one (by linarith)]
  exact h2

/-- `spl' ∈ [0,1]` and it is the derivative. -/
theorem hasDerivAt_spl (s : ℝ) : HasDerivAt spl (spl1 s) s ∧ 0 ≤ spl1 s ∧ spl1 s ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_ratio s)
  refine ⟨?_, by unfold spl1; linarith, by unfold spl1; linarith⟩
  exact ((hasDerivAt_id s).add (hasDerivAt_root s)).div_const 2

/-- `q'/q`. -/
def qlog (s : ℝ) : ℝ := -((s / √(1 + s ^ 2)) / (2 * (10 + √(1 + s ^ 2))))
  - spl1 s / (2 * (10 + spl s))

/-- The derivative of `q`. -/
theorem hasDerivAt_qs (s : ℝ) : HasDerivAt qs (qs s * qlog s) s ∧ |qlog s| ≤ 1 / 8 := by
  obtain ⟨u1, _, _⟩ := root_bounds s
  have p0 := (spl_bounds s).1
  obtain ⟨d, s0, s1⟩ := hasDerivAt_spl s
  have a : 0 < √(10 + √(1 + s ^ 2)) := Real.sqrt_pos.2 (by linarith)
  have b : 0 < √(10 + spl s) := Real.sqrt_pos.2 (by linarith)
  refine ⟨?_, ?_⟩
  · have h1 := ((hasDerivAt_root s).const_add 10).sqrt (by linarith)
    have h2 := (d.const_add 10).sqrt (by linarith)
    have h := (hasDerivAt_const s (√10)).div (h1.mul h2) (mul_pos a b).ne'
    refine h.congr_deriv ?_
    have e1 : 10 + √(1 + s ^ 2) = √(10 + √(1 + s ^ 2)) ^ 2 :=
      (Real.sq_sqrt (by linarith)).symm
    have e2 : 10 + spl s = √(10 + spl s) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    unfold qs qlog
    rw [show (10 + √(1 + s ^ 2)) = √(10 + √(1 + s ^ 2)) ^ 2 from e1]
    rw [show (10 + spl s) = √(10 + spl s) ^ 2 from e2]
    have r : √(√(10 + √(1 + s ^ 2)) ^ 2) = √(10 + √(1 + s ^ 2)) := Real.sqrt_sq a.le
    have r' : √(√(10 + spl s) ^ 2) = √(10 + spl s) := Real.sqrt_sq b.le
    simp only [r, r', Pi.mul_apply]
    have : √(1 + s ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  · have h1 : |(s / √(1 + s ^ 2)) / (2 * (10 + √(1 + s ^ 2)))| ≤ 1 / 22 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (10 + √(1 + s ^ 2)))]
      exact div_le_div₀ zero_le_one (abs_ratio s) (by norm_num) (by linarith)
    have h2 : |spl1 s / (2 * (10 + spl s))| ≤ 1 / 20 := by
      rw [abs_of_nonneg (div_nonneg s0 (by linarith))]
      exact div_le_div₀ zero_le_one s1 (by norm_num) (by linarith)
    unfold qlog
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith

/-- The first part of `k_s'/C₅`. -/
def ksq (a s : ℝ) : ℝ := (Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a) * qs s
/-- The second part of `k_s'/C₅`. -/
def ksp (a s : ℝ) : ℝ := Lam a ^ (-(1 / 2) : ℝ) * (mm a + spl s) ^ (-(5 / 4) : ℝ)

/-- `k_s'` in the two parts. -/
theorem ks1_eq (C5 a s : ℝ) : ks1 C5 a s = C5 * (ksq a s + ksp a s) := rfl

/-- `k_s''`. -/
def ks2 (C5 a s : ℝ) : ℝ :=
  C5 * (ksq a s * qlog s - ksp a s * (5 / 4 * spl1 s / (mm a + spl s)))

variable {a C5 : ℝ}

/-- The two parts are nonnegative. -/
theorem ks_parts_nonneg (ha : 0 < a) (s : ℝ) : 0 ≤ ksq a s ∧ 0 ≤ ksp a s := by
  have hL : 0 < Lam a := Real.rpow_pos_of_pos ha _
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have p0 := (spl_bounds s).1
  refine ⟨mul_nonneg ?_ (qs_bounds s).1.le, mul_nonneg (Real.rpow_nonneg hL.le _)
    (Real.rpow_nonneg (by linarith) _)⟩
  have := Real.rpow_nonneg hL.le (-(3 / 2) : ℝ)
  have : 0 ≤ 1 / mm a := by positivity
  linarith

/-- `k_s' ≥ 0`. -/
theorem ks1_nonneg (ha : 0 < a) (hC : 0 ≤ C5) (s : ℝ) : 0 ≤ ks1 C5 a s := by
  rw [ks1_eq]
  exact mul_nonneg hC (add_nonneg (ks_parts_nonneg ha s).1 (ks_parts_nonneg ha s).2)

/-- The derivative of `k_s'`. -/
theorem hasDerivAt_ks1 (ha : 0 < a) (C5 s : ℝ) : HasDerivAt (ks1 C5 a) (ks2 C5 a s) s := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have p0 := (spl_bounds s).1
  have h0 : mm a + spl s ≠ 0 := by positivity
  have h1 := (hasDerivAt_qs s).1.const_mul (Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a)
  have h2 := (((hasDerivAt_spl s).1.const_add (mm a)).rpow_const
    (p := (-(5 / 4) : ℝ)) (Or.inl h0)).const_mul (Lam a ^ (-(1 / 2) : ℝ))
  refine ((h1.add h2).const_mul C5).congr_deriv ?_
  unfold ks2 ksq ksp
  have e : (mm a + spl s) ^ ((-(5 / 4) : ℝ) - 1)
      = (mm a + spl s) ^ (-(5 / 4) : ℝ) / (mm a + spl s) := by
    rw [Real.rpow_sub_one h0]
  rw [e]
  ring

/-- `|k_s''| ≤ k_s'/8`. -/
theorem ks2_bound (ha : 0 < a) (hC : 0 ≤ C5) (hm : 10 ≤ mm a) (s : ℝ) :
    |ks2 C5 a s| ≤ ks1 C5 a s / 8 := by
  obtain ⟨n1, n2⟩ := ks_parts_nonneg ha s
  have p0 := (spl_bounds s).1
  obtain ⟨_, s0, s1⟩ := hasDerivAt_spl s
  have h1 := (hasDerivAt_qs s).2
  have h2 : |5 / 4 * spl1 s / (mm a + spl s)| ≤ 1 / 8 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  unfold ks2
  rw [ks1_eq, abs_mul, abs_of_nonneg hC, mul_div_assoc C5]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hC
  rw [abs_mul, abs_mul, abs_of_nonneg n1, abs_of_nonneg n2]
  have e1 := mul_le_mul_of_nonneg_left h1 n1
  have e2 := mul_le_mul_of_nonneg_left h2 n2
  linarith

/-- `k_s'` is continuous. -/
theorem continuous_ks1 (ha : 0 < a) (C5 : ℝ) : Continuous (ks1 C5 a) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_ks1 ha C5 s).continuousAt

/-- `k_s''` is continuous. -/
theorem continuous_ks2 (ha : 0 < a) (C5 : ℝ) : Continuous (ks2 C5 a) := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have c0 : Continuous spl := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_spl s).1.continuousAt
  have c1 : Continuous fun s : ℝ => √(1 + s ^ 2) := by fun_prop
  have c2 : Continuous fun s : ℝ => s / √(1 + s ^ 2) :=
    continuous_id.div c1 fun s => by positivity
  have c3 : Continuous spl1 := (continuous_const.add c2).div_const 2
  have c4 : Continuous qs := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_qs s).1.continuousAt
  have c5 : Continuous qlog := by
    refine ((c2.div (continuous_const.mul (continuous_const.add c1)) fun s => ?_).neg).sub
      (c3.div (continuous_const.mul (continuous_const.add c0)) fun s => ?_)
    · show (2 : ℝ) * (10 + √(1 + s ^ 2)) ≠ 0
      positivity
    · have := (spl_bounds s).1
      show (2 : ℝ) * (10 + spl s) ≠ 0
      positivity
  have c6 : Continuous fun s => mm a + spl s := continuous_const.add c0
  have h0 : ∀ s, mm a + spl s ≠ 0 := fun s => by
    have := (spl_bounds s).1
    positivity
  have c7 : Continuous (ksq a) := continuous_const.mul c4
  have c8 : Continuous (ksp a) :=
    continuous_const.mul (c6.rpow_const fun s => Or.inl (h0 s))
  exact continuous_const.mul ((c7.mul c5).sub (c8.mul ((continuous_const.mul c3).div c6 h0)))

end Results.Exchange.Cor

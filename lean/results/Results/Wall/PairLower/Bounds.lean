import Results.Wall.PairLower.Deriv

/-! Bounds of the derivatives of the cut-off of package A45. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {n : ℕ} {ρ s Q B Bl : ℝ} {φ₁ φ₂ : ℝ → ℝ} {z : Pos (n + 2)}

/-- The constant of the bounds. -/
def kc (B : ℝ) : ℝ := 40 * (B + B ^ 2)

/-- The four coefficients are bounded on the support set. -/
theorem cut_bounds (H : CutHyp φ₁ φ₂ B ρ s Q)
    (h4 : ∀ t, 4 < t → deriv φ₁ t = 0 ∧ deriv (deriv φ₁) t = 0) (hz : z ∈ Tset ρ s Q n) :
    |h1 φ₁ φ₂ ρ s z| ≤ kc B / rad z ∧ |h2 φ₁ φ₂ ρ s z| ≤ kc B / rad z ∧
      |dh1 φ₁ φ₂ ρ s z| ≤ kc B / rad z ^ 2 ∧ |a2 φ₁ φ₂ ρ s z| ≤ kc B / rad z ^ 2 := by
  have A := At.of_U H (T_sub_U H hz)
  have hr := A.r0
  have hs := H.s0
  have hB := H.B0
  have hq0 : 0 ≤ qr ρ z := mul_nonneg hr.le (inv_nonneg.2 A.l0.le)
  have hq2 : qr ρ z ≤ 2 := by
    refine le_trans ?_ H.Q2
    rw [qr, ← div_eq_mul_inv, div_le_iff₀ A.l0]
    exact hz.2
  have il : (ell ρ z)⁻¹ = qr ρ z / rad z := by
    rw [qr]; field_simp
  have p1 : ∀ t : ℝ, |φ₁ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (H.st1.nn t)]; exact H.st1.le t
  have p2 : ∀ t : ℝ, |φ₂ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (H.st2.nn t)]; exact H.st2.le t
  have e1 : |deriv φ₁ (rad z / s) / s| ≤ 4 * B / rad z := by
    by_cases h : deriv φ₁ (rad z / s) = 0
    · rw [h, zero_div, abs_zero]; positivity
    · have ht : rad z / s ≤ 4 := le_of_not_gt fun h' => h (h4 _ h').1
      rw [div_le_iff₀ hs] at ht
      rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs hr]
      have := mul_le_mul (H.st1.d1 (rad z / s)) ht hr.le hB
      linarith
  have e11 : |deriv (deriv φ₁) (rad z / s) / s ^ 2| ≤ 16 * B / rad z ^ 2 := by
    by_cases h : deriv (deriv φ₁) (rad z / s) = 0
    · rw [h, zero_div, abs_zero]; positivity
    · have ht : rad z / s ≤ 4 := le_of_not_gt fun h' => h (h4 _ h').2
      rw [div_le_iff₀ hs] at ht
      have ht2 : rad z ^ 2 ≤ 16 * s ^ 2 := by
        have := pow_le_pow_left₀ hr.le ht 2
        linarith [this, show (4 * s) ^ 2 = 16 * s ^ 2 by ring]
      rw [abs_div, abs_of_pos (pow_pos hs 2), div_le_div_iff₀ (pow_pos hs 2) (pow_pos hr 2)]
      have := mul_le_mul (H.st1.d2 (rad z / s)) ht2 (sq_nonneg _) hB
      linarith
  have e2 : |deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹| ≤ 2 * B / rad z := by
    rw [il, abs_mul, abs_div, abs_of_nonneg hq0, abs_of_pos hr]
    have := mul_le_mul (H.st2.d1 (qr ρ z)) (div_le_div_of_nonneg_right hq2 hr.le)
      (div_nonneg hq0 hr.le) hB
    refine this.trans (le_of_eq (by ring))
  have hBr : 0 ≤ B / rad z := div_nonneg hB hr.le
  have hkc : 6 * B ≤ kc B ∧ 20 * B + 16 * B ^ 2 ≤ kc B ∧ 32 * B ≤ kc B ∧ 4 * B ≤ kc B := by
    have := sq_nonneg B
    unfold kc
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a : |deriv φ₁ (rad z / s) / s * φ₂ (qr ρ z)| ≤ 4 * B / rad z := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (p2 _)).trans e1
    have b : |φ₁ (rad z / s) * deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹| ≤ 2 * B / rad z := by
      rw [mul_assoc, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (p1 _)).trans e2
    refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [hkc.1]) hr.le
  · have e : h2 φ₁ φ₂ ρ s z
        = -(φ₁ (rad z / s) * (deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹) * qr ρ z) := by
      unfold h2; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (p1 (rad z / s))).trans e2) hq2
      hq0 (by positivity)
    refine this.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [hkc.2.2.1]) hr.le
  · have a : |deriv (deriv φ₁) (rad z / s) / s ^ 2 * φ₂ (qr ρ z)| ≤ 16 * B / rad z ^ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (p2 _)).trans e11
    have b : |2 * (deriv φ₁ (rad z / s) / s) * (deriv φ₂ (qr ρ z) * (ell ρ z)⁻¹)|
        ≤ 16 * B ^ 2 / rad z ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul (mul_le_mul_of_nonneg_left e1 (zero_le_two (α := ℝ))) e2
        (abs_nonneg _) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    have c : |φ₁ (rad z / s) * deriv (deriv φ₂) (qr ρ z) * (ell ρ z)⁻¹ ^ 2|
        ≤ 4 * B / rad z ^ 2 := by
      have c1 : |(ell ρ z)⁻¹ ^ 2| ≤ 4 / rad z ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), il, div_pow]
        have := pow_le_pow_left₀ hq0 hq2 2
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [mul_assoc, abs_mul, abs_mul]
      refine (mul_le_of_le_one_left (by positivity) (p1 _)).trans ?_
      refine (mul_le_mul (H.st2.d2 _) c1 (abs_nonneg _) hB).trans (le_of_eq (by ring))
    refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c).trans ?_)
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [hkc.2.1]) (sq_nonneg _)
  · have e : a2 φ₁ φ₂ ρ s z = φ₁ (rad z / s)
        * (deriv (deriv φ₂) (qr ρ z) * qr ρ z ^ 2 + 2 * deriv φ₂ (qr ρ z) * qr ρ z)
        * (qr ρ z ^ 2 / rad z ^ 2) := by
      unfold a2; rw [il, div_pow]
    have q2 : qr ρ z ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ hq0 hq2 2; linarith
    have m : |deriv (deriv φ₂) (qr ρ z) * qr ρ z ^ 2 + 2 * deriv φ₂ (qr ρ z) * qr ρ z|
        ≤ 8 * B := by
      have a : |deriv (deriv φ₂) (qr ρ z) * qr ρ z ^ 2| ≤ B * 4 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (qr ρ z))]
        exact mul_le_mul (H.st2.d2 _) q2 (sq_nonneg _) hB
      have b : |2 * deriv φ₂ (qr ρ z) * qr ρ z| ≤ 2 * B * 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hq0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (H.st2.d1 _) zero_le_two) hq2 hq0
          (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))
    have n' : |qr ρ z ^ 2 / rad z ^ 2| ≤ 4 / rad z ^ 2 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_le_div_of_nonneg_right q2 (sq_nonneg _)
    rw [e, abs_mul, abs_mul]
    have := mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (p1 (rad z / s))).trans m) n'
      (abs_nonneg _) (by positivity)
    refine this.trans ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [hkc.2.2.1]) (sq_nonneg _)

/-- A nonnegative function has no derivative where it vanishes. -/
theorem pd_eq_zero_of_min {m : ℕ} {F : Pos m → ℝ} {z : Pos m} (h0 : ∀ y, 0 ≤ F y)
    (h : F z = 0) (j : Fin m) (a : Fin 3) : pd F j a z = 0 := by
  have hm : IsLocalMin F z := Eventually.of_forall fun y => h ▸ h0 y
  unfold pd
  rw [hm.fderiv_eq_zero]
  rfl

/-- A function with values at most one has no derivative where it is one. -/
theorem pd_eq_zero_of_max {m : ℕ} {F : Pos m → ℝ} {z : Pos m} (h1 : ∀ y, F y ≤ 1)
    (h : F z = 1) (j : Fin m) (a : Fin 3) : pd F j a z = 0 := by
  have hm : IsLocalMax F z := Eventually.of_forall fun y => h ▸ h1 y
  unfold pd
  rw [hm.fderiv_eq_zero]
  rfl

/-- `gradSq` split into the `x` part and the `(c, y)` part. -/
theorem gradSq_split (F : Pos (n + 2) → ℝ) (z : Pos (n + 2)) :
    gradSq F z = (∑ a, pd F 0 a z ^ 2)
      + ∑ k : Fin (n + 1), Wts.om k * ∑ a, pd F k.succ a z ^ 2 := by
  unfold gradSq
  rw [Fin.sum_univ_succ]
  have : wt (0 : Fin (n + 2)) = 1 := rfl
  rw [this, one_mul]
  rfl

/-- The components of `x / |x|` have square sum one. -/
theorem sum_unit (h : 0 < rad z) : ∑ a, (z 0 a / rad z) ^ 2 = 1 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  exact div_self (pow_ne_zero 2 h.ne')

/-- The gradient of the cut-off. -/
theorem cut_gradSq (H : CutHyp φ₁ φ₂ B ρ s Q)
    (h4 : ∀ t, 4 < t → deriv φ₁ t = 0 ∧ deriv (deriv φ₁) t = 0) (hBl : 0 ≤ Bl)
    (hl : ∀ z : Pos (n + 2), 0 < ell ρ z →
      ∑ k : Fin (n + 1), ∑ a, pd (ell ρ) k.succ a z ^ 2 ≤ Bl)
    (z : Pos (n + 2)) :
    gradSq (cutC φ₁ φ₂ ρ s Q) z ≤ kc B ^ 2 * (1 + Bl) / rad z ^ 2 := by
  have hr0 : 0 ≤ kc B ^ 2 * (1 + Bl) / rad z ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  by_cases h0 : cutC φ₁ φ₂ ρ s Q z = 0
  · have : gradSq (cutC φ₁ φ₂ ρ s Q) z = 0 := by
      unfold gradSq
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero fun a _ => ?_, mul_zero]
      rw [pd_eq_zero_of_min (F := cutC φ₁ φ₂ ρ s Q) (z := z) (fun _ => cut_nn H) h0,
        zero_pow two_ne_zero]
    rw [this]; exact hr0
  · obtain ⟨c1, c2⟩ := cut_ne H h0
    have hz : z ∈ Tset ρ s Q n := ⟨c1.le, c2.le⟩
    have hU := T_sub_U H hz
    have A := At.of_U H hU
    obtain ⟨b1, b2, -, -⟩ := cut_bounds H h4 hz
    have s1 : h1 φ₁ φ₂ ρ s z ^ 2 ≤ (kc B / rad z) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    have s2 : h2 φ₁ φ₂ ρ s z ^ 2 ≤ (kc B / rad z) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
    have e0 : (∑ a, pd (cutC φ₁ φ₂ ρ s Q) 0 a z ^ 2) = h1 φ₁ φ₂ ρ s z ^ 2 := by
      simp_rw [pd_cut_zero H hU, mul_pow]
      rw [← Finset.sum_mul, sum_unit A.r0, one_mul]
    have e1 : (∑ k : Fin (n + 1), Wts.om k * ∑ a, pd (cutC φ₁ φ₂ ρ s Q) k.succ a z ^ 2)
        ≤ h2 φ₁ φ₂ ρ s z ^ 2 * Bl := by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_)
        (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm)
          (mul_le_mul_of_nonneg_left (hl z A.l0) (sq_nonneg _)))
      simp_rw [pd_cut_succ H hU, mul_pow]
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_left
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Wts.om_le k)
    rw [gradSq_split, e0]
    refine (add_le_add s1 (e1.trans (mul_le_mul_of_nonneg_right s2 hBl))).trans (le_of_eq ?_)
    rw [div_pow]; ring

end Results.Wall.PL

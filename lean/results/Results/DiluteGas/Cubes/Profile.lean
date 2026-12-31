import Mathlib

/-! The one-variable partition of unity for localisation into cubes (package C5). -/

set_option autoImplicit false

open scoped ContDiff Topology

noncomputable section

namespace Results.DiluteGas

/-- `ζ(t) = cos(π/2 (λ(t) + λ(-t)))` with `λ` the smooth step. -/
def cubeZeta (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * (Real.smoothTransition t + Real.smoothTransition (-t)))

/-- `ζ` is smooth. -/
theorem contDiff_cubeZeta : ContDiff ℝ ∞ cubeZeta :=
  Real.contDiff_cos.comp (contDiff_const.mul
    (Real.smoothTransition.contDiff.add (Real.smoothTransition.contDiff.comp contDiff_neg)))

/-- `ζ` vanishes outside `(-1, 1)`. -/
theorem cubeZeta_eq_zero {t : ℝ} (h : 1 ≤ |t|) : cubeZeta t = 0 := by
  have e : Real.smoothTransition t + Real.smoothTransition (-t) = 1 := by
    rcases le_abs.1 h with h1 | h1
    · rw [Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    · rw [Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos (by linarith), zero_add]
  rw [cubeZeta, e, mul_one, Real.cos_pi_div_two]

/-- `|ζ| ≤ 1`. -/
theorem cubeZeta_sq_le (t : ℝ) : cubeZeta t ^ 2 ≤ 1 := Real.cos_sq_le_one _

/-- Two neighbouring translates have squares adding up to one. -/
theorem cubeZeta_sq_add {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cubeZeta t ^ 2 + cubeZeta (t - 1) ^ 2 = 1 := by
  have hl : Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
    have hp := Real.smoothTransition.pos_denom t
    have e : 1 - (1 - t) = t := by ring
    unfold Real.smoothTransition
    rw [e, add_comm (expNegInvGlue (1 - t))]
    field_simp
    ring
  have a : cubeZeta t = Real.cos (Real.pi / 2 * Real.smoothTransition t) := by
    rw [cubeZeta, Real.smoothTransition.zero_of_nonpos (x := -t) (by linarith), add_zero]
  have c : cubeZeta (t - 1) = Real.sin (Real.pi / 2 * Real.smoothTransition t) := by
    rw [cubeZeta, Real.smoothTransition.zero_of_nonpos (x := t - 1) (by linarith), zero_add,
      neg_sub, hl, mul_sub, mul_one, Real.cos_pi_div_two_sub]
  rw [a, c, Real.cos_sq_add_sin_sq]

/-- The squares of the integer translates add up to one. -/
theorem sum_cubeZeta_sq {S : Finset ℤ} {t : ℝ} (h0 : ⌊t⌋ ∈ S) (h1 : ⌊t⌋ + 1 ∈ S) :
    ∑ m ∈ S, cubeZeta (t - m) ^ 2 = 1 := by
  have hf := Int.floor_le t
  have hg := Int.lt_floor_add_one t
  rw [← Finset.sum_subset (s₁ := {⌊t⌋, ⌊t⌋ + 1})]
  · rw [Finset.sum_pair (by omega)]
    have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = (t - ⌊t⌋) - 1 := by push_cast; ring
    rw [e]
    exact cubeZeta_sq_add (by linarith) (by linarith)
  · intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact h0
    · rw [Finset.mem_singleton.1 hm]; exact h1
  · intro m _ hm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [cubeZeta_eq_zero, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hm.1 with h | h
    · have : (m : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
      exact le_abs.2 (.inl (by linarith))
    · have : (⌊t⌋ : ℝ) + 2 ≤ m := by
        have : ⌊t⌋ + 2 ≤ m := by omega
        exact_mod_cast this
      exact le_abs.2 (.inr (by linarith))

/-- `ζ'` vanishes outside `[-1, 1]`. -/
theorem deriv_cubeZeta_eq_zero {t : ℝ} (h : 1 < |t|) : deriv cubeZeta t = 0 := by
  have : cubeZeta =ᶠ[𝓝 t] fun _ => 0 :=
    ((continuous_abs.tendsto t).eventually_const_lt h).mono fun _ hs => cubeZeta_eq_zero hs.le
  rw [this.deriv_eq, deriv_const]

/-- `ζ'` is bounded. -/
theorem exists_deriv_cubeZeta_bound : ∃ K, ∀ t, |deriv cubeZeta t| ≤ K := by
  have h : HasCompactSupport cubeZeta :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht =>
      cubeZeta_eq_zero (le_of_not_gt fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
  exact (contDiff_cubeZeta.continuous_deriv (by simp)).bounded_above_of_compact_support h.deriv

/-- The squares of the derivatives of the translates have a bounded sum. -/
theorem sum_deriv_cubeZeta_sq_le {K : ℝ} (hK : ∀ t, |deriv cubeZeta t| ≤ K) (S : Finset ℤ)
    (t : ℝ) : ∑ m ∈ S, deriv cubeZeta (t - m) ^ 2 ≤ 4 * K ^ 2 := by
  have hf := Int.floor_le t
  have hg := Int.lt_floor_add_one t
  set T : Finset ℤ := Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 2) with hT
  have hz : ∀ m ∈ S, m ∉ T → deriv cubeZeta (t - m) ^ 2 = 0 := by
    intro m _ hm
    rw [deriv_cubeZeta_eq_zero, zero_pow two_ne_zero]
    rw [hT, Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with h | h
    · have : (m : ℝ) + 2 ≤ ⌊t⌋ := by
        have : m + 2 ≤ ⌊t⌋ := by omega
        exact_mod_cast this
      exact lt_abs.2 (.inl (by linarith))
    · have : (⌊t⌋ : ℝ) + 3 ≤ m := by
        have : ⌊t⌋ + 3 ≤ m := by omega
        exact_mod_cast this
      exact lt_abs.2 (.inr (by linarith))
  have hc : T.card = 4 := by
    rw [hT, Int.card_Icc]
    omega
  calc ∑ m ∈ S, deriv cubeZeta (t - m) ^ 2
      = ∑ m ∈ S ∩ T, deriv cubeZeta (t - m) ^ 2 :=
        (Finset.sum_subset Finset.inter_subset_left fun m hm h =>
          hz m hm fun hT' => h (Finset.mem_inter.2 ⟨hm, hT'⟩)).symm
    _ ≤ ∑ m ∈ T, deriv cubeZeta (t - m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
    _ ≤ ∑ _m ∈ T, K ^ 2 := Finset.sum_le_sum fun m _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
    _ = 4 * K ^ 2 := by rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num

/-- The integers of absolute value at most `⌈T⌉ + 3`. -/
def cubeRange (T : ℝ) : Finset ℤ := Finset.Icc (-(⌈T⌉ + 3)) (⌈T⌉ + 3)

/-- On `|s| < T + 1` the finite sum over `cubeRange T` is already one. -/
theorem sum_cubeRange {T s : ℝ} (h : |s| < T + 1) :
    ∑ m ∈ cubeRange T, cubeZeta (s - m) ^ 2 = 1 := by
  have h1 := Int.le_ceil T
  have h2 := Int.floor_le s
  have h3 := Int.lt_floor_add_one s
  obtain ⟨h4, h5⟩ := abs_lt.1 h
  have a : ⌊s⌋ < ⌈T⌉ + 2 := by
    have : (⌊s⌋ : ℝ) < ((⌈T⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c : -(⌈T⌉ + 3) < ⌊s⌋ := by
    have : ((-(⌈T⌉ + 3) : ℤ) : ℝ) < (⌊s⌋ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact sum_cubeZeta_sq (by rw [cubeRange, Finset.mem_Icc]; omega)
    (by rw [cubeRange, Finset.mem_Icc]; omega)

/-- `∑ ζ ζ' = 0` over the translates. -/
theorem sum_cubeRange_mul_deriv {T t : ℝ} (h : |t| ≤ T) :
    ∑ m ∈ cubeRange T, cubeZeta (t - m) * deriv cubeZeta (t - m) = 0 := by
  have hd : ∀ m : ℤ, HasDerivAt (fun s => cubeZeta (s - m) ^ 2)
      (2 * (cubeZeta (t - m) * deriv cubeZeta (t - m))) t := fun m => by
    have h1 := ((contDiff_cubeZeta.differentiable (by simp) (t - m)).hasDerivAt).comp_sub_const
      t (m : ℝ)
    refine (h1.fun_pow 2).congr_deriv ?_
    simp
    ring
  have h1 : HasDerivAt (fun s => ∑ m ∈ cubeRange T, cubeZeta (s - m) ^ 2)
      (∑ m ∈ cubeRange T, 2 * (cubeZeta (t - m) * deriv cubeZeta (t - m))) t :=
    HasDerivAt.fun_sum fun m _ => hd m
  have h2 : HasDerivAt (fun s => ∑ m ∈ cubeRange T, cubeZeta (s - m) ^ 2) 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    exact ((continuous_abs.tendsto t).eventually_lt_const (show |t| < T + 1 by linarith)).mono
      fun s hs => sum_cubeRange hs
  have h3 := h1.unique h2
  rw [← Finset.mul_sum] at h3
  linarith

end Results.DiluteGas

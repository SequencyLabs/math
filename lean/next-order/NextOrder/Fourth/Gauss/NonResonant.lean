module

public import NextOrder.Fourth.Gauss.ToolsOscillation
public import NextOrder.Examples.BernoulliSeries

/-!
# Integrals over `s` without a stationary point (package G10)

Paper: `notes/plan4/GAUSS-A.md`, Section 2.7, "Non-resonant terms".

For fixed `ν > 0` the phase is `P(s) = 2π (k s F(ν/s) - a s)` with `P'(s) = 2π (k A(ν/s) - a)`, and
the amplitude is `w(s/s₀) s^{-n} G(ν/s)`.  The structure `Amp` collects what is used of
`F = I(0,L²)`, of the density of the action `A = F - L F'` and of `G = 1/J(0,L²)`; the structure
`Wt` collects what is used of the weight.

* `osc_bound`: the first derivative test, if `|k A - a| ≥ m`;
* `series_bound`: the sum over `k` of all terms with `|k A - a| ≥ c₀ |k|`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Complex (I)
open scoped Interval

namespace NextOrder.Fourth.G10

/-- The action `F`, the density of the action `A = F - L F'` and the amplitude `G` on `(0,Λ]`. -/
structure Amp (F A A' G G' : ℝ → ℝ) (Λ C : ℝ) : Prop where
  pos : 0 < Λ
  lt : Λ < 1
  hF : ∀ L ∈ Ioc 0 Λ, HasDerivAt F ((F L - A L) / L) L
  hA : ∀ L ∈ Ioc 0 Λ, HasDerivAt A (A' L) L
  hG : ∀ L ∈ Ioc 0 Λ, HasDerivAt G (G' L) L
  cA : ContinuousOn A' (Ioc 0 Λ)
  cG : ContinuousOn G' (Ioc 0 Λ)
  bA : ∀ L ∈ Ioc 0 Λ, |L * A' L| ≤ C
  bG : ∀ L ∈ Ioc 0 Λ, |G L| ≤ C
  bG' : ∀ L ∈ Ioc 0 Λ, |L * G' L| ≤ C

/-- A continuously differentiable weight with support in `[1,2]`. -/
structure Wt (w w' : ℝ → ℝ) (W : ℝ) : Prop where
  hw : ∀ x, HasDerivAt w (w' x) x
  cw : Continuous w'
  b0 : ∀ x, |w x| ≤ W
  b1 : ∀ x, |w' x| ≤ W
  supp : ∀ x, x ∉ Ioo (1 : ℝ) 2 → w x = 0

/-- The phase `2π (k s F(ν/s) - a s)`. -/
noncomputable def ph (F : ℝ → ℝ) (k a ν s : ℝ) : ℝ := 2 * Real.pi * (k * (s * F (ν / s)) - a * s)

/-- The amplitude `w(s/s₀) s^{-n} G(ν/s)`. -/
noncomputable def am (w G : ℝ → ℝ) (n : ℕ) (ν s₀ s : ℝ) : ℝ :=
  w (s / s₀) * (s ^ n)⁻¹ * G (ν / s)

variable {F A A' G G' w w' : ℝ → ℝ} {Λ C W : ℝ}

theorem Amp.C_nonneg (H : Amp F A A' G G' Λ C) : 0 ≤ C :=
  (abs_nonneg _).trans (H.bG Λ ⟨H.pos, le_rfl⟩)

theorem Wt.W_nonneg (hw : Wt w w' W) : 0 ≤ W := (abs_nonneg _).trans (hw.b0 0)

theorem Wt.cont (hw : Wt w w' W) : Continuous w :=
  continuous_iff_continuousAt.2 fun x => (hw.hw x).continuousAt

theorem ratio_mem (hΛ : 0 < Λ) {ν s : ℝ} (hν : 0 < ν) (hs : ν / Λ ≤ s) : ν / s ∈ Ioc 0 Λ := by
  have s0 : 0 < s := (div_pos hν hΛ).trans_le hs
  refine ⟨div_pos hν s0, ?_⟩
  rw [div_le_iff₀ s0]; rwa [div_le_iff₀ hΛ, mul_comm] at hs

theorem hasDerivAt_ratio {ν s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => ν / s) (-(ν / s) / s) s := by
  have := (hasDerivAt_inv hs).const_mul ν
  simp only [← div_eq_mul_inv] at this
  convert this using 1
  field_simp

theorem hasDerivAt_ph (H : Amp F A A' G G' Λ C) (k a : ℝ) {ν s : ℝ} (hν : 0 < ν)
    (hs : ν / Λ ≤ s) :
    HasDerivAt (ph F k a ν) (2 * Real.pi * (k * A (ν / s) - a)) s := by
  have s0 : 0 < s := (div_pos hν H.pos).trans_le hs
  have h1 := (H.hF _ (ratio_mem H.pos hν hs)).comp s (hasDerivAt_ratio (ν := ν) s0.ne')
  have h2 := ((((hasDerivAt_id s).mul h1).const_mul k).sub
    ((hasDerivAt_id s).const_mul a)).const_mul (2 * Real.pi)
  refine HasDerivAt.congr_deriv (f := ph F k a ν) h2 ?_
  simp only [Function.comp_apply, id]
  field_simp
  ring

theorem hasDerivAt_ph' (H : Amp F A A' G G' Λ C) (k a : ℝ) {ν s : ℝ} (hν : 0 < ν)
    (hs : ν / Λ ≤ s) :
    HasDerivAt (fun s => 2 * Real.pi * (k * A (ν / s) - a))
      (-(2 * Real.pi * k * (ν / s * A' (ν / s)) / s)) s := by
  have s0 : 0 < s := (div_pos hν H.pos).trans_le hs
  have h1 := (H.hA _ (ratio_mem H.pos hν hs)).comp s (hasDerivAt_ratio (ν := ν) s0.ne')
  have h2 := ((h1.const_mul k).sub_const a).const_mul (2 * Real.pi)
  exact h2.congr_deriv (by ring)

/-- The derivative of the amplitude. -/
noncomputable def am' (w w' G G' : ℝ → ℝ) (n : ℕ) (ν s₀ s : ℝ) : ℝ :=
  (s ^ n)⁻¹ * (w' (s / s₀) / s₀ * G (ν / s) - w (s / s₀) * (n / s) * G (ν / s) -
    w (s / s₀) * (ν / s * G' (ν / s) / s))

theorem hasDerivAt_am (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {ν s₀ s : ℝ}
    (hν : 0 < ν) (hs : ν / Λ ≤ s) :
    HasDerivAt (am w G n ν s₀) (am' w w' G G' n ν s₀ s) s := by
  have s0 : 0 < s := (div_pos hν H.pos).trans_le hs
  have h1 := (H.hG _ (ratio_mem H.pos hν hs)).comp s (hasDerivAt_ratio (ν := ν) s0.ne')
  have h2 := (hw.hw (s / s₀)).comp s ((hasDerivAt_id s).div_const s₀)
  have h3 : HasDerivAt (fun s : ℝ => (s ^ n)⁻¹) (-((s ^ n)⁻¹ * (n / s))) s := by
    have := (hasDerivAt_pow n s).inv (pow_ne_zero n s0.ne')
    convert this using 1
    rcases n with _ | n
    · simp
    · rw [pow_succ]; push_cast; field_simp
  have h4 := (h2.mul h3).mul h1
  refine HasDerivAt.congr_deriv (f := am w G n ν s₀) h4 ?_
  simp only [am', Pi.mul_apply, Function.comp_apply, id]
  ring

theorem continuousOn_ratio {ν : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν) :
    ContinuousOn (fun s => ν / s) (Ici (ν / Λ)) :=
  continuousOn_const.div continuousOn_id fun _ hs => ((div_pos hν hΛ).trans_le hs).ne'

theorem continuousOn_am (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {ν s₀ : ℝ}
    (hν : 0 < ν) : ContinuousOn (am w G n ν s₀) (Ici (ν / Λ)) := fun _ hs =>
  (hasDerivAt_am H hw n (s₀ := s₀) hν hs).continuousAt.continuousWithinAt

theorem continuousOn_ph (H : Amp F A A' G G' Λ C) (k a : ℝ) {ν : ℝ}
    (hν : 0 < ν) : ContinuousOn (ph F k a ν) (Ici (ν / Λ)) := fun _ hs =>
  (hasDerivAt_ph H k a hν hs).continuousAt.continuousWithinAt

theorem continuousOn_am' (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {ν s₀ : ℝ}
    (hν : 0 < ν) : ContinuousOn (am' w w' G G' n ν s₀) (Ici (ν / Λ)) := by
  have h0 (s : ℝ) (hs : s ∈ Ici (ν / Λ)) : s ≠ 0 := ((div_pos hν H.pos).trans_le hs).ne'
  have c1 := continuousOn_ratio (Λ := Λ) H.pos hν
  have m1 : MapsTo (fun s => ν / s) (Ici (ν / Λ)) (Ioc 0 Λ) := fun s hs => ratio_mem H.pos hν hs
  have c2 : ContinuousOn (fun s => G (ν / s)) (Ici (ν / Λ)) :=
    ContinuousOn.comp (fun L hL => (H.hG L hL).continuousAt.continuousWithinAt) c1 m1
  have c3 : ContinuousOn (fun s => G' (ν / s)) (Ici (ν / Λ)) := H.cG.comp c1 m1
  have c4 : Continuous fun s => w (s / s₀) := hw.cont.comp (continuous_id.div_const _)
  have c5 : Continuous fun s => w' (s / s₀) := hw.cw.comp (continuous_id.div_const _)
  unfold am'
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs => pow_ne_zero n (h0 s hs)) ?_
  refine ((ContinuousOn.mul (c5.continuousOn.div_const _) c2).sub ((c4.continuousOn.mul ?_).mul
    c2)).sub (c4.continuousOn.mul ((c1.mul c3).div continuousOn_id h0))
  exact continuousOn_const.div continuousOn_id h0

theorem am_eq_zero (hw : Wt w w' W) (n : ℕ) {ν s₀ s : ℝ} (h0 : 0 < s₀)
    (hs : s ∉ Ioo s₀ (2 * s₀)) : am w G n ν s₀ s = 0 := by
  have : w (s / s₀) = 0 := by
    refine hw.supp _ fun h => hs ⟨?_, ?_⟩
    · have := h.1; rwa [lt_div_iff₀ h0, one_mul] at this
    · have := h.2; rwa [div_lt_iff₀ h0] at this
  rw [am, this, zero_mul, zero_mul]

theorem inv_pow_le (n : ℕ) {s₀ s : ℝ} (h0 : 0 < s₀) (hs : s₀ ≤ s) : (s ^ n)⁻¹ ≤ (s₀ ^ n)⁻¹ :=
  inv_anti₀ (pow_pos h0 n) (pow_le_pow_left₀ h0.le hs n)

theorem abs_am_le (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {ν s₀ s : ℝ} (hν : 0 < ν)
    (h0 : 0 < s₀) (hs : ν / Λ ≤ s) (hs' : s₀ ≤ s) :
    |am w G n ν s₀ s| ≤ W * C * (s₀ ^ n)⁻¹ := by
  have s0 : 0 < s := h0.trans_le hs'
  rw [am, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos s0 n))]
  calc |w (s / s₀)| * (s ^ n)⁻¹ * |G (ν / s)| ≤ W * (s₀ ^ n)⁻¹ * C := by
        have := hw.W_nonneg; have := H.C_nonneg
        gcongr
        · exact hw.b0 _
        · exact H.bG _ (ratio_mem H.pos hν hs)
    _ = _ := by ring

theorem abs_am'_le (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {ν s₀ s : ℝ} (hν : 0 < ν)
    (h0 : 0 < s₀) (hs : ν / Λ ≤ s) (hs' : s₀ ≤ s) :
    |am' w w' G G' n ν s₀ s| ≤ (n + 2) * (W * C) * (s₀ ^ n)⁻¹ / s₀ := by
  have s0 : 0 < s := h0.trans_le hs'
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  have hL := ratio_mem H.pos hν hs
  have e1 : |w' (s / s₀) / s₀ * G (ν / s)| ≤ W / s₀ * C := by
    rw [abs_mul, abs_div, abs_of_pos h0]
    gcongr
    · exact hw.b1 _
    · exact H.bG _ hL
  have e2 : |w (s / s₀) * (n / s) * G (ν / s)| ≤ W * (n / s₀) * C := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / s)]
    gcongr
    · exact hw.b0 _
    · exact H.bG _ hL
  have e3 : |w (s / s₀) * (ν / s * G' (ν / s) / s)| ≤ W * (C / s₀) := by
    rw [abs_mul, abs_div, abs_of_pos s0]
    gcongr
    · exact hw.b0 _
    · exact H.bG' _ hL
  rw [am', abs_mul, abs_of_pos (inv_pos.2 (pow_pos s0 n))]
  calc _ ≤ (s₀ ^ n)⁻¹ * (W / s₀ * C + W * (n / s₀) * C + W * (C / s₀)) := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) e3)
    _ = _ := by ring

/-- An integrand that vanishes outside `(a,b)`. -/
theorem clip {g : ℝ → ℂ} {a b α β : ℝ} (h : ∀ x, x ∉ Ioo a b → g x = 0) (hαβ : α ≤ β) :
    ∫ x in α..β, g x = ∫ x in max α a..max (max α a) (min β b), g x := by
  rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le (le_max_left _ _)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc ?_ ?_
  · intro x hx
    have h1 : α < x := (le_max_left α a).trans_lt hx.1
    rcases le_max_iff.1 hx.2 with h2 | h2
    · exact absurd hx.1 (not_lt.2 h2)
    · exact ⟨h1, h2.trans (min_le_left _ _)⟩
  · intro x hx
    exact h x fun h1 => hx.2 ⟨max_lt hx.1.1 h1.1, le_max_of_le_right (le_min hx.1.2 h1.2.le)⟩

/-- **The first derivative test** for the terms without a stationary point. -/
theorem osc_bound (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {k a m ν s₀ α β : ℝ}
    (hν : 0 < ν) (h0 : 0 < s₀) (hα : ν / Λ ≤ α) (hαβ : α ≤ β) (hm : 0 < m)
    (hP : ∀ s ∈ Icc α β, m ≤ |k * A (ν / s) - a|) :
    ‖∫ s in α..β, (am w G n ν s₀ s : ℂ) * Complex.exp (I * ph F k a ν s)‖ ≤
      ((n + 4) * (W * C) + W * C * C) * (s₀ ^ n)⁻¹ * (1 / m + |k| / m ^ 2) := by
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  have pp := Real.pi_pos
  have p2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  set p := (s₀ ^ n)⁻¹ with hp
  have p0 : 0 < p := inv_pos.2 (pow_pos h0 n)
  rw [clip (a := s₀) (b := 2 * s₀) (fun x hx => by simp [am_eq_zero hw n h0 hx]) hαβ]
  set α' := max α s₀ with hα'
  set β' := max α' (min β (2 * s₀)) with hβ'
  have hab : α' ≤ β' := le_max_left _ _
  rcases eq_or_lt_of_le hab with he | hlt
  · rw [← he, intervalIntegral.integral_same, norm_zero]; positivity
  have hβ1 : β' = min β (2 * s₀) := by
    rcases le_total α' (min β (2 * s₀)) with h | h
    · exact max_eq_right h
    · rw [hβ', max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
  have i1 (s : ℝ) (hs : s ∈ Icc α' β') : s ∈ Icc α β ∧ s₀ ≤ s ∧ s ≤ 2 * s₀ := by
    rw [hβ1] at hs
    exact ⟨⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩,
      (le_max_right _ _).trans hs.1, hs.2.trans (min_le_right _ _)⟩
  have i2 (s : ℝ) (hs : s ∈ Icc α' β') : ν / Λ ≤ s := hα.trans (i1 s hs).1.1
  have sub : Icc α' β' ⊆ Ici (ν / Λ) := fun s hs => i2 s hs
  have hlen : β' - α' ≤ s₀ := by
    have h1 := (i1 β' ⟨hab, le_rfl⟩).2.2
    have h2 := (i1 α' ⟨le_rfl, hab⟩).2.1
    linarith
  have cP : ContinuousOn (fun s => -(2 * Real.pi * k * (ν / s * A' (ν / s)) / s)) (Icc α' β') := by
    have c1 := continuousOn_ratio (Λ := Λ) H.pos hν
    have c3 : ContinuousOn (fun s => A' (ν / s)) (Ici (ν / Λ)) :=
      H.cA.comp c1 fun s hs => ratio_mem H.pos hν hs
    exact (((continuousOn_const.mul (c1.mul c3)).div continuousOn_id fun s hs =>
      ((div_pos hν H.pos).trans_le hs).ne').neg).mono sub
  have key := Gauss.first_derivative (α := α') (β := β') (m := 2 * Real.pi * m)
    (S := W * C * p) (V := (n + 2) * (W * C) * p / s₀) (Q := 2 * Real.pi * |k| * C / s₀) hab
    (P := ph F k a ν) (f := am w G n ν s₀)
    (fun s hs => hasDerivAt_ph H k a hν (i2 s hs)) (fun s hs => hasDerivAt_ph' H k a hν (i2 s hs))
    (fun s hs => hasDerivAt_am H hw n hν (i2 s hs)) cP
    ((continuousOn_am' H hw n hν).mono sub) (by positivity)
    (fun s hs => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (hP s (i1 s hs).1) (by positivity))
    (fun s hs => abs_am_le H hw n hν h0 (i2 s hs) (i1 s hs).2.1)
    (fun s hs => abs_am'_le H hw n hν h0 (i2 s hs) (i1 s hs).2.1)
    (fun s hs => by
      have s1 := (i1 s hs).2.1
      have s0 : 0 < s := h0.trans_le s1
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_pos s0]
      gcongr
      exact H.bA _ (ratio_mem H.pos hν (i2 s hs)))
  refine key.trans ?_
  have t1 : 2 * (W * C * p) / (2 * Real.pi * m) ≤ 2 * (W * C * p) / m := by
    apply div_le_div_of_nonneg_left (by positivity) hm
    nlinarith
  have t2 : (β' - α') * ((n + 2) * (W * C) * p / s₀ / (2 * Real.pi * m) +
      W * C * p * (2 * Real.pi * |k| * C / s₀) / (2 * Real.pi * m) ^ 2) ≤
      (n + 2) * (W * C) * p / m + W * C * p * (|k| * C) / m ^ 2 := by
    calc _ ≤ s₀ * ((n + 2) * (W * C) * p / s₀ / (2 * Real.pi * m) +
          W * C * p * (2 * Real.pi * |k| * C / s₀) / (2 * Real.pi * m) ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (n + 2) * (W * C) * p / (2 * Real.pi * m) +
          W * C * p * (|k| * C) / (2 * Real.pi * m ^ 2) := by field_simp
      _ ≤ _ := by
          gcongr
          · nlinarith
          · nlinarith [pow_pos hm 2]
  have t3 : 0 ≤ W * C * C * p * (1 / m) := by positivity
  have t4 : 0 ≤ (n + 4) * (W * C) * p * (|k| / m ^ 2) := by positivity
  calc _ ≤ 2 * (W * C * p) / m + ((n + 2) * (W * C) * p / m + W * C * p * (|k| * C) / m ^ 2) :=
        add_le_add t1 t2
    _ = (n + 4) * (W * C) * p * (1 / m) + W * C * C * p * (|k| / m ^ 2) := by ring
    _ ≤ _ := by nlinarith

/-- **The sum over `k`** of all terms without a stationary point.  `B(x) = ∑ b_k e^{2πikx}`; for all
`k` with `b_k ≠ 0` the derivative of the phase is at least `2π c₀ |k|`. -/
theorem series_bound (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (n : ℕ) {b : ℤ → ℂ} {B : ℝ → ℂ}
    (hb : Summable fun k => ‖b k‖)
    (hB : ∀ x : ℝ, HasSum (fun k : ℤ => b k * Complex.exp (2 * Real.pi * I * k * x)) (B x))
    {a c₀ : ℝ} (hc : 0 < c₀)
    (gap : ∀ k : ℤ, b k ≠ 0 → k ≠ 0 ∧ ∀ L ∈ Ioc 0 Λ, c₀ * |(k : ℝ)| ≤ |k * A L - a|)
    {ν s₀ α β : ℝ} (hν : 0 < ν) (h0 : 0 < s₀) (hα : ν / Λ ≤ α) (hαβ : α ≤ β) :
    ‖∫ s in α..β, (am w G n ν s₀ s : ℂ) * B (1 / 2 + s * F (ν / s)) *
        Complex.exp (-(2 * Real.pi * I * a * s))‖ ≤
      (∑' k, ‖b k‖) * (((n + 4) * (W * C) + W * C * C) * (1 / c₀ + 1 / c₀ ^ 2)) *
        (s₀ ^ n)⁻¹ := by
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  have p0 : 0 < (s₀ ^ n)⁻¹ := inv_pos.2 (pow_pos h0 n)
  have sub : Icc α β ⊆ Ici (ν / Λ) := fun s hs => hα.trans hs.1
  have sub' : Ι α β ⊆ Icc α β := by rw [uIoc_of_le hαβ]; exact Ioc_subset_Icc_self
  let T : ℤ → ℝ → ℂ := fun k s => b k * Complex.exp (Real.pi * I * k) *
    ((am w G n ν s₀ s : ℂ) * Complex.exp (I * ph F k a ν s))
  have eT (k : ℤ) (s : ℝ) : T k s = (am w G n ν s₀ s : ℂ) *
      (b k * Complex.exp (2 * Real.pi * I * k * (1 / 2 + s * F (ν / s) : ℝ))) *
      Complex.exp (-(2 * Real.pi * I * a * s)) := by
    have : Complex.exp (Real.pi * I * k) * Complex.exp (I * ph F k a ν s) =
        Complex.exp (2 * Real.pi * I * k * (1 / 2 + s * F (ν / s) : ℝ)) *
        Complex.exp (-(2 * Real.pi * I * a * s)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [ph]; push_cast; ring
    simp only [T]
    linear_combination (b k * am w G n ν s₀ s) * this
  have nE (k : ℤ) : ‖Complex.exp (Real.pi * I * k)‖ = 1 := by
    rw [show Real.pi * I * k = ((Real.pi * k : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have nT (k : ℤ) (s : ℝ) : ‖T k s‖ = ‖b k‖ * |am w G n ν s₀ s| := by
    simp only [T]
    rw [norm_mul, norm_mul, norm_mul, nE, mul_one, mul_comm I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have cT (k : ℤ) : ContinuousOn (T k) (Icc α β) := by
    have c1 := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_am H hw n
      (s₀ := s₀) hν)).mono sub
    have c2 := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ph H k a hν)).mono sub
    exact continuousOn_const.mul (c1.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul c2)))
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := α)
    (b := β) (F := T) (f := fun s => (am w G n ν s₀ s : ℂ) * B (1 / 2 + s * F (ν / s)) *
        Complex.exp (-(2 * Real.pi * I * a * s)))
    (fun k s => ‖b k‖ * |am w G n ν s₀ s|)
    (fun k => ((cT k).mono sub').aestronglyMeasurable measurableSet_uIoc)
    (fun k => Eventually.of_forall fun s _ => (nT k s).le)
    (Eventually.of_forall fun s _ => hb.mul_right _)
    (by
      simp_rw [tsum_mul_right]
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hαβ]
      exact continuousOn_const.mul ((continuousOn_am H hw n hν).mono sub).abs)
    (Eventually.of_forall fun s _ => by
      simp_rw [eT]
      exact ((hB _).mul_left _).mul_right _)
  rw [← hs.tsum_eq]
  refine tsum_of_norm_bounded (g := fun k => ‖b k‖ *
    (((n + 4) * (W * C) + W * C * C) * (1 / c₀ + 1 / c₀ ^ 2)) * (s₀ ^ n)⁻¹)
    ((hb.hasSum.mul_right _).mul_right _) fun k => ?_
  by_cases hk : b k = 0
  · simp [T, hk]
  obtain ⟨k0, g⟩ := gap k hk
  have k1 : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs k0
  have k2 : 0 < |(k : ℝ)| := one_pos.trans_le k1
  have b1 := osc_bound H hw n (k := k) (a := a) (m := c₀ * |(k : ℝ)|) hν h0 hα hαβ (by positivity)
    fun s hs => g _ (ratio_mem H.pos hν (sub hs))
  simp only [T]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, nE, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left (b1.trans ?_) (norm_nonneg _)
  have b2 : 1 / (c₀ * |(k : ℝ)|) + |(k : ℝ)| / (c₀ * |(k : ℝ)|) ^ 2 ≤ 1 / c₀ + 1 / c₀ ^ 2 := by
    have e : |(k : ℝ)| / (c₀ * |(k : ℝ)|) ^ 2 = 1 / (c₀ ^ 2 * |(k : ℝ)|) := by field_simp
    rw [e]
    gcongr
    · exact le_mul_of_one_le_right hc.le k1
    · exact le_mul_of_one_le_right (by positivity) k1
  calc _ ≤ ((n + 4) * (W * C) + W * C * C) * (s₀ ^ n)⁻¹ * (1 / c₀ + 1 / c₀ ^ 2) := by gcongr
    _ = _ := by ring

end NextOrder.Fourth.G10

module

public import NextOrder.Fourth.Gauss.Resonant
public import NextOrder.Fourth.Gauss.ToolsReal
public import NextOrder.Fourth.Stub.G3
public import NextOrder.Fourth.Stub.G6
public import NextOrder.Fourth.Stub.G9

/-!
# The two averages (package G10)

Paper: `notes/plan4/GAUSS-A.md`, Section 2.7.

`osc d s` is a finite sum of terms `tm`, one for each angular momentum `l`; for given `s₀` the range
of `l` is the same for all `s ∈ [s₀,2s₀]`.

* `term_integral`: the average of one term as an integral over `[ν/Λ, q]`;
* `term_zero`, `term_mean`, `term_coef`: the bounds without resonance;
* `vr_eq`, `sum_vm`: the resonant part `k = 3`, after the substitution `s = ν/L`, is for fixed `L` a
  Riemann sum over the angular momenta;
* `averages`: the mean tends to `0`, the coefficient to a number `≠ 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Complex (I)
open scoped Interval

namespace NextOrder.Fourth.G10

open Gauss (nuu)

variable {F A A' G G' w w' : ℝ → ℝ} {Λ C W : ℝ} {m : ℕ → ℝ} {d : ℕ}

/-! ### One term -/

/-- The term of the angular momentum `l` in `osc d s`. -/
noncomputable def tm (F G : ℝ → ℝ) (Λ : ℝ) (m : ℕ → ℝ) (d l : ℕ) (s : ℝ) : ℝ :=
  if nuu d l / s < Λ then
    m l / 2 * ((s ^ (d + 1))⁻¹ * G (nuu d l / s) * bern2 (1 / 2 + s * F (nuu d l / s)))
  else 0

/-- The oscillating factor `e^{-2πias}`. -/
noncomputable def ee (a s : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * I * a * s))

theorem norm_ee (a s : ℝ) : ‖ee a s‖ = 1 := by
  rw [ee, show -(2 * Real.pi * I * a * s) = ((-(2 * Real.pi * a * s) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_ee (a : ℝ) : Continuous (ee a) := by unfold ee; fun_prop

theorem le_nuu (hd : 2 ≤ d) (l : ℕ) : (l : ℝ) ≤ nuu d l := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [nuu]; linarith

theorem nuu_nonneg (hd : 2 ≤ d) (l : ℕ) : 0 ≤ nuu d l := (Nat.cast_nonneg l).trans (le_nuu hd l)

theorem eq_zero_of_nuu (hd : 2 ≤ d) {l : ℕ} (h : nuu d l = 0) : l = 0 := by
  have := le_nuu hd l; rw [h] at this
  exact_mod_cast le_antisymm this (Nat.cast_nonneg l)

theorem half_le_nuu (hd : 2 ≤ d) {l : ℕ} (h : 0 < nuu d l) : 1 / 2 ≤ nuu d l := by
  have e : nuu d l = ((2 * l + (d - 2) : ℕ) : ℝ) / 2 := by
    rw [nuu]; push_cast [Nat.cast_sub hd]; ring
  rw [e] at h ⊢
  have : 0 < 2 * l + (d - 2) := by
    have h' := (div_pos_iff_of_pos_right (two_pos : (0 : ℝ) < 2)).1 h
    exact_mod_cast h'
  have : (1 : ℝ) ≤ ((2 * l + (d - 2) : ℕ) : ℝ) := by exact_mod_cast this
  linarith

theorem continuousOn_core (H : Amp F A A' G G' Λ C) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun s => (s ^ (d + 1))⁻¹ * G (ν / s) * bern2 (1 / 2 + s * F (ν / s)))
      (Ici (ν / Λ)) := by
  have c1 := continuousOn_ratio (Λ := Λ) H.pos hν
  have m1 : MapsTo (fun s => ν / s) (Ici (ν / Λ)) (Ioc 0 Λ) := fun s hs => ratio_mem H.pos hν hs
  have c2 : ContinuousOn (fun s => G (ν / s)) (Ici (ν / Λ)) :=
    ContinuousOn.comp (fun L hL => (H.hG L hL).continuousAt.continuousWithinAt) c1 m1
  have c3 : ContinuousOn (fun s => F (ν / s)) (Ici (ν / Λ)) :=
    ContinuousOn.comp (fun L hL => (H.hF L hL).continuousAt.continuousWithinAt) c1 m1
  refine ((ContinuousOn.inv₀ (by fun_prop) fun s hs => pow_ne_zero _
    ((div_pos hν H.pos).trans_le hs).ne').mul c2).mul (Gauss.continuous_bern2.comp_continuousOn ?_)
  exact continuousOn_const.add (continuousOn_id.mul c3)

theorem tm_integrable (H : Amp F A A' G G' Λ C) (hd : 2 ≤ d) (l : ℕ) {s₀ : ℝ} (h0 : 0 < s₀) :
    IntervalIntegrable (tm F G Λ m d l) volume s₀ (2 * s₀) := by
  have hle : s₀ ≤ 2 * s₀ := by linarith
  rcases (nuu_nonneg hd l).eq_or_lt with hν | hν
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    have e (s : ℝ) : tm F G Λ m d l s =
        m l / 2 * ((s ^ (d + 1))⁻¹ * G 0 * bern2 (1 / 2 + s * F 0)) := by
      rw [tm, ← hν, zero_div, ite_eq_left H.pos]
    rw [show tm F G Λ m d l = _ from funext e]
    have cb := Gauss.continuous_bern2
    have ci : ContinuousOn (fun s : ℝ => (s ^ (d + 1))⁻¹) (Icc s₀ (2 * s₀)) :=
      ContinuousOn.inv₀ (by fun_prop) fun s hs => pow_ne_zero _ (h0.trans_le hs.1).ne'
    refine continuousOn_const.mul ((ci.mul continuousOn_const).mul (Continuous.continuousOn ?_))
    exact cb.comp (by fun_prop)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    have e : EqOn (indicator (Ioi (nuu d l / Λ)) (fun s => m l / 2 * ((s ^ (d + 1))⁻¹ *
        G (nuu d l / s) * bern2 (1 / 2 + s * F (nuu d l / s))))) (tm F G Λ m d l)
        (Icc s₀ (2 * s₀)) := by
      intro s hs
      have s0 : 0 < s := h0.trans_le hs.1
      have : nuu d l / s < Λ ↔ s ∈ Ioi (nuu d l / Λ) := by
        rw [mem_Ioi, div_lt_iff₀ s0, div_lt_iff₀ H.pos, mul_comm]
      simp only [tm, indicator, this]
    refine IntegrableOn.congr_fun ?_ e measurableSet_Icc
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi]
    have c := (continuousOn_const (c := m l / 2)).mul (continuousOn_core (d := d) H hν)
    refine ((c.mono inter_subset_left).integrableOn_compact (μ := volume)
      (isCompact_Icc.inter_left isClosed_Ici : IsCompact (Ici (nuu d l / Λ) ∩
        Icc s₀ (2 * s₀)))).mono_set ?_
    exact inter_subset_inter_left _ Ioi_subset_Ici_self

/-- The average of one term as an integral over `[ν/Λ, q]`. -/
theorem term_integral (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) {l : ℕ} (hν : 0 < nuu d l)
    {s₀ q a : ℝ} (h0 : 0 < s₀) (h1 : nuu d l / Λ ≤ q) (h2 : 2 * s₀ ≤ q) :
    ∫ s in s₀..2 * s₀, ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee a s =
      (m l / 2 : ℂ) * ∫ s in nuu d l / Λ..q, (am w G (d + 1) (nuu d l) s₀ s : ℂ) *
        (bern2 (1 / 2 + s * F (nuu d l / s)) : ℂ) * ee a s := by
  set ν := nuu d l with hν'
  let Y : ℝ → ℂ := fun s => ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee a s
  have w0 (s : ℝ) (hs : s ∉ Ioo s₀ (2 * s₀)) : w (s / s₀) = 0 := by
    refine hw.supp _ fun h => hs ⟨?_, ?_⟩
    · have := h.1; rwa [lt_div_iff₀ h0, one_mul] at this
    · have := h.2; rwa [div_lt_iff₀ h0] at this
  have Y0 (s : ℝ) (hs : s ∉ Ioo s₀ (2 * s₀)) : Y s = 0 := by simp [Y, w0 s hs]
  have mem (s : ℝ) (hs : 0 < s) : ν / s < Λ ↔ ν / Λ < s := by
    rw [div_lt_iff₀ hs, div_lt_iff₀ H.pos, mul_comm]
  have e1 : ∫ s in s₀..2 * s₀, Y s = ∫ s, Y s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
      Y0 s fun h => hs ⟨h.1, h.2.le⟩
  have e2 : ∫ s in ν / Λ..q, Y s = ∫ s, Y s := by
    rw [intervalIntegral.integral_of_le h1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    by_cases h : s ∈ Ioo s₀ (2 * s₀)
    · have : ¬ ν / s < Λ := by
        rw [mem s (h0.trans h.1)]
        exact fun h3 => hs ⟨h3, h.2.le.trans h2⟩
      simp only [Y, tm, ← hν', this, ite_false, mul_zero, Complex.ofReal_zero, zero_mul]
    · exact Y0 s h
  rw [e1.trans e2.symm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le h1] at hs
  have : ν / s < Λ := (mem s ((div_pos hν H.pos).trans hs.1)).2 hs.1
  simp only [Y, tm, ← hν', this, ite_true, am]
  push_cast; ring

/-- The channel `ν = 0` (`d = 2`, `l = 0`). -/
theorem term_zero (hΛ : 0 < Λ) (hw : Wt w w' W) {l : ℕ} (hν : nuu d l = 0) (hl : l = 0)
    {s₀ a : ℝ} (h0 : 0 < s₀) :
    ‖∫ s in s₀..2 * s₀, ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee a s‖ ≤
      W * |m 0| * |G 0| * (s₀ ^ d)⁻¹ := by
  have hW := hw.W_nonneg
  have hle : s₀ ≤ 2 * s₀ := by linarith
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := 2 * s₀)
    (f := fun s => ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee a s)
    (C := W * |m 0| * |G 0| * (s₀ ^ (d + 1))⁻¹) fun s hs => by
      rw [uIoc_of_le hle] at hs
      have s0 : 0 < s := h0.trans hs.1
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, tm, hν,
        zero_div, ite_eq_left hΛ, hl, abs_mul, abs_mul, abs_mul, abs_div, abs_two,
        abs_of_pos (inv_pos.2 (pow_pos s0 (d + 1)))]
      have b1 := Dyn.abs_bern2_le (1 / 2 + s * F 0)
      have b2 := inv_pow_le (d + 1) h0 hs.1.le
      have b3 : 0 ≤ (s ^ (d + 1))⁻¹ := (inv_pos.2 (pow_pos s0 _)).le
      calc _ ≤ W * (|m 0| / 2 * ((s₀ ^ (d + 1))⁻¹ * |G 0| * (1 / 6))) := by
            gcongr
            exact hw.b0 _
        _ ≤ _ := by
            have : 0 ≤ W * |m 0| * |G 0| * (s₀ ^ (d + 1))⁻¹ := by positivity
            linarith
  refine b.trans (le_of_eq ?_)
  rw [show 2 * s₀ - s₀ = s₀ by ring, abs_of_pos h0, pow_succ]
  field_simp

/-- The Fourier coefficients of `bern2`. -/
noncomputable def cb (k : ℤ) : ℂ := 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)

theorem cb_eq (k : ℤ) : cb k = ((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [cb]; push_cast; rfl

theorem summable_cb : Summable fun k => ‖cb k‖ := by
  refine Ex.summable_bern2_coeff.congr fun k => ?_
  rw [cb_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem summable_cb' : Summable fun k => ‖Function.update cb 3 0 k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) summable_cb
  rcases eq_or_ne k 3 with rfl | h
  · simp
  · rw [Function.update_of_ne h]

theorem hasSum_cb (x : ℝ) :
    HasSum (fun k : ℤ => cb k * Complex.exp (2 * Real.pi * I * k * x)) (bern2 x) :=
  Ex.hasSum_bern2 x

theorem hasSum_cb' (x : ℝ) :
    HasSum (fun k : ℤ => Function.update cb 3 0 k * Complex.exp (2 * Real.pi * I * k * x))
      ((bern2 x : ℂ) - cb 3 * Complex.exp (2 * Real.pi * I * 3 * x)) := by
  have h := (hasSum_cb x).update 3 0
  convert h using 1
  · funext k
    rcases eq_or_ne k 3 with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  · push_cast; ring

/-- The mean of one term. -/
theorem term_mean (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) {c₀ : ℝ} (hc : 0 < c₀)
    (gap : ∀ L ∈ Ioc 0 Λ, c₀ ≤ A L) : ∃ D, 0 ≤ D ∧ ∀ (l : ℕ) (s₀ : ℝ), 0 < nuu d l → 0 < s₀ →
      ‖∫ s in s₀..2 * s₀, ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee 0 s‖ ≤
        D * |m l| * (s₀ ^ (d + 1))⁻¹ := by
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  refine ⟨(∑' k, ‖cb k‖) * ((((d + 1 : ℕ) + 4) * (W * C) + W * C * C) *
    (1 / c₀ + 1 / c₀ ^ 2)), mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by positivity),
    fun l s₀ hν h0 => ?_⟩
  set q := max (nuu d l / Λ) (2 * s₀)
  rw [term_integral H hw hν h0 (le_max_left _ _ : _ ≤ q) (le_max_right _ _), norm_mul]
  have b := series_bound H hw (d + 1) summable_cb (B := fun x => (bern2 x : ℂ)) hasSum_cb
    (a := 0) hc (fun k hk => ⟨by rintro rfl; simp [cb] at hk, fun L hL => by
      rw [sub_zero, abs_mul, abs_of_pos (hc.trans_le (gap L hL)), mul_comm]
      exact mul_le_mul_of_nonneg_left (gap L hL) (abs_nonneg _)⟩) hν h0 le_rfl
    (le_max_left _ _ : _ ≤ q)
  have e : ‖(m l / 2 : ℂ)‖ ≤ |m l| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    linarith [abs_nonneg (m l)]
  calc _ ≤ |m l| * _ := mul_le_mul e b (norm_nonneg _) (abs_nonneg _)
    _ = _ := by ring

/-- The resonant part of the term `l`. -/
noncomputable def vr (w F G : ℝ → ℝ) (m : ℕ → ℝ) (d : ℕ) (a p q : ℝ) (l : ℕ) (s₀ : ℝ) : ℂ :=
  (m l / 2 : ℂ) * (-cb 3 * ∫ s in nuu d l / q..nuu d l / p,
    (am w G (d + 1) (nuu d l) s₀ s : ℂ) * Complex.exp (I * ph F 3 a (nuu d l) s))

/-- The coefficient of one term, without its resonant part. -/
theorem term_coef (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) {a c₀ δ p q : ℝ} (hc : 0 < c₀)
    (hδ : 0 < δ) (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ Λ)
    (gap : ∀ k : ℤ, k ≠ 0 → k ≠ 3 → ∀ L ∈ Ioc 0 Λ, c₀ * |(k : ℝ)| ≤ |k * A L - a|)
    (gap3 : ∀ L ∈ Ioc 0 Λ, L ∉ Ioo p q → δ ≤ |3 * A L - a|) :
    ∃ D, 0 ≤ D ∧ ∀ (l : ℕ) (s₀ : ℝ), 0 < nuu d l → 0 < s₀ →
      ‖(∫ s in s₀..2 * s₀, ((w (s / s₀) * tm F G Λ m d l s : ℝ) : ℂ) * ee a s) -
        vr w F G m d a p q l s₀‖ ≤ D * |m l| * (s₀ ^ (d + 1))⁻¹ := by
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  set D₁ := (∑' k, ‖Function.update cb 3 0 k‖) * ((((d + 1 : ℕ) + 4) * (W * C) + W * C * C) *
    (1 / c₀ + 1 / c₀ ^ 2)) with hD₁
  have D₁0 : 0 ≤ D₁ := mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
  set D₂ := (((d + 1 : ℕ) + 4) * (W * C) + W * C * C) * (1 / δ + 3 / δ ^ 2) with hD₂
  have D₂0 : 0 ≤ D₂ := by positivity
  refine ⟨D₁ + ‖cb 3‖ * (D₂ + D₂), by positivity, fun l s₀ hν h0 => ?_⟩
  set ν := nuu d l with hν'
  set r := max (ν / p) (2 * s₀)
  have o1 : ν / Λ ≤ ν / q := div_le_div_of_nonneg_left hν.le (hp.trans_le hpq) hq
  have o2 : ν / q ≤ ν / p := div_le_div_of_nonneg_left hν.le hp hpq
  have o3 : ν / p ≤ r := le_max_left _ _
  have o4 : ν / Λ ≤ r := o1.trans (o2.trans o3)
  have pos1 : 0 < ν / Λ := div_pos hν H.pos
  let g : ℝ → ℂ := fun s => (am w G (d + 1) ν s₀ s : ℂ) * Complex.exp (I * ph F 3 a ν s)
  have cg : ContinuousOn g (Ici (ν / Λ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_am H hw (d + 1) hν)).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ph H 3 a hν))))
  have ig (x y : ℝ) (hx : ν / Λ ≤ x) (hy : ν / Λ ≤ y) : IntervalIntegrable g volume x y :=
    (cg.mono fun s (hs : s ∈ uIcc x y) => (le_min hx hy).trans hs.1).intervalIntegrable
  let B : ℝ → ℂ := fun x => (bern2 x : ℂ) - cb 3 * Complex.exp (2 * Real.pi * I * 3 * x)
  have e3 (s : ℝ) : Complex.exp (2 * Real.pi * I * 3 * (1 / 2 + s * F (ν / s) : ℝ)) * ee a s =
      -Complex.exp (I * ph F 3 a ν s) := by
    have : Complex.exp (3 * Real.pi * I) = -1 := by
      rw [show 3 * Real.pi * I = Real.pi * I + 2 * Real.pi * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, mul_one]
    rw [ee, ← Complex.exp_add, neg_eq_neg_one_mul (Complex.exp (I * _)), ← this, ← Complex.exp_add]
    congr 1; simp only [ph]; push_cast; ring
  have split : ∫ s in ν / Λ..r, (am w G (d + 1) ν s₀ s : ℂ) *
      (bern2 (1 / 2 + s * F (ν / s)) : ℂ) * ee a s =
      (∫ s in ν / Λ..r, (am w G (d + 1) ν s₀ s : ℂ) * B (1 / 2 + s * F (ν / s)) * ee a s) +
        -cb 3 * ∫ s in ν / Λ..r, g s := by
    have i1 : IntervalIntegrable (fun s => (am w G (d + 1) ν s₀ s : ℂ) *
        (bern2 (1 / 2 + s * F (ν / s)) : ℂ) * ee a s) volume (ν / Λ) r := by
      have c1 := continuousOn_ratio (Λ := Λ) H.pos hν
      have c3 : ContinuousOn (fun s => F (ν / s)) (Ici (ν / Λ)) :=
        ContinuousOn.comp (fun L hL => (H.hF L hL).continuousAt.continuousWithinAt) c1
          fun s hs => ratio_mem H.pos hν hs
      have c4 : ContinuousOn (fun s => bern2 (1 / 2 + s * F (ν / s))) (Ici (ν / Λ)) :=
        Gauss.continuous_bern2.comp_continuousOn
          (continuousOn_const.add (continuousOn_id.mul c3))
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mono (s := Ici (ν / Λ)) ?_ fun s hs =>
        (le_min le_rfl o4).trans hs.1)
      exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_am H hw (d + 1) hν)).mul
        (Complex.continuous_ofReal.comp_continuousOn c4)).mul (continuous_ee a).continuousOn
    have e4 (s : ℝ) : (am w G (d + 1) ν s₀ s : ℂ) * B (1 / 2 + s * F (ν / s)) * ee a s =
        (am w G (d + 1) ν s₀ s : ℂ) * (bern2 (1 / 2 + s * F (ν / s)) : ℂ) * ee a s -
          -cb 3 * g s := by
      simp only [B, g]
      linear_combination (-(am w G (d + 1) ν s₀ s : ℂ) * cb 3) * e3 s
    simp_rw [e4]
    rw [intervalIntegral.integral_sub i1 ((ig _ _ le_rfl o4).const_mul _),
      intervalIntegral.integral_const_mul]
    ring
  have b1 := series_bound H hw (d + 1) summable_cb' (B := B) hasSum_cb' (a := a) hc
    (fun k hk => by
      have k3 : k ≠ 3 := by rintro rfl; simp at hk
      have k0 : k ≠ 0 := by rintro rfl; simp [cb] at hk
      exact ⟨k0, gap k k0 k3⟩) hν h0 le_rfl o4
  have b2 := osc_bound H hw (d + 1) (k := 3) (a := a) hν h0 le_rfl o1 hδ fun s hs => by
    refine gap3 _ (ratio_mem H.pos hν hs.1) fun h => ?_
    have s0 : 0 < s := pos1.trans_le hs.1
    have := h.2
    rw [div_lt_iff₀ s0] at this
    have h2 := hs.2
    rw [le_div_iff₀ (hp.trans_le hpq)] at h2
    linarith
  have b3 := osc_bound H hw (d + 1) (k := 3) (a := a) hν h0 (o1.trans o2) o3 hδ fun s hs => by
    have s1 : ν / Λ ≤ s := (o1.trans o2).trans hs.1
    refine gap3 _ (ratio_mem H.pos hν s1) fun h => ?_
    have s0 : 0 < s := pos1.trans_le s1
    have := h.1
    rw [lt_div_iff₀ s0] at this
    have h2 := hs.1
    rw [div_le_iff₀ hp] at h2
    linarith
  rw [show |(3 : ℝ)| = 3 by norm_num] at b2 b3
  have pp : 0 < (s₀ ^ (d + 1))⁻¹ := inv_pos.2 (pow_pos h0 _)
  have e5 : ‖(m l / 2 : ℂ)‖ ≤ |m l| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    linarith [abs_nonneg (m l)]
  have e6 : ∫ s in ν / Λ..r, g s = (∫ s in ν / Λ..ν / q, g s) + (∫ s in ν / q..ν / p, g s) +
      ∫ s in ν / p..r, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ig _ _ le_rfl o1)
      (ig _ _ o1 (o1.trans o2)), intervalIntegral.integral_add_adjacent_intervals
      (ig _ _ le_rfl (o1.trans o2)) (ig _ _ (o1.trans o2) o4)]
  rw [term_integral H hw hν h0 o4 (le_max_right _ _), split, vr, ← hν', ← mul_sub, norm_mul, e6]
  have e7 (X Y₁ Y₂ Y₃ : ℂ) : X + -cb 3 * (Y₁ + Y₂ + Y₃) - -cb 3 * Y₂ =
      X + -cb 3 * (Y₁ + Y₃) := by ring
  rw [e7]
  calc _ ≤ |m l| * (D₁ * (s₀ ^ (d + 1))⁻¹ + ‖cb 3‖ * (D₂ * (s₀ ^ (d + 1))⁻¹ +
        D₂ * (s₀ ^ (d + 1))⁻¹)) := by
        refine mul_le_mul e5 ((norm_add_le _ _).trans (add_le_add b1 ?_)) (norm_nonneg _)
          (abs_nonneg _)
        rw [norm_mul, norm_neg]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · exact b2.trans (le_of_eq (by rw [hD₂]; ring))
        · exact b3.trans (le_of_eq (by rw [hD₂]; ring))
    _ = _ := by ring

/-! ### The resonant part: `s = ν/L` -/

/-- The integrand after the substitution. -/
noncomputable def rI (w F G : ℝ → ℝ) (d : ℕ) (a : ℝ) (l : ℕ) (s₀ L : ℝ) : ℂ :=
  ((w (nuu d l / (s₀ * L)) * (L ^ (d - 2) * L * G L) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * I * nuu d l * th F a L)

theorem exp_two_nuu (hd : 2 ≤ d) (l : ℕ) : Complex.exp (2 * Real.pi * I * nuu d l * 2) = 1 := by
  have e : nuu d l = ((2 * l + (d - 2) : ℕ) : ℝ) / 2 := by
    rw [nuu]; push_cast [Nat.cast_sub hd]; ring
  rw [e, show 2 * Real.pi * I * ((((2 * l + (d - 2) : ℕ) : ℝ) / 2 : ℝ) : ℂ) * 2 =
    ((2 * l + (d - 2) : ℕ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I _

/-- **The substitution `s = ν/L`** in the resonant part. -/
theorem vr_eq (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (hd : 2 ≤ d) {a p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hq : q ≤ Λ) {l : ℕ} (hν : 0 < nuu d l) {s₀ : ℝ} :
    vr w F G m d a p q l s₀ = -(cb 3 / 2) * ((m l * (nuu d l ^ d)⁻¹ : ℝ) : ℂ) *
      ∫ L in p..q, rI w F G d a l s₀ L := by
  set ν := nuu d l with hν'
  let g : ℝ → ℂ := fun s => (am w G (d + 1) ν s₀ s : ℂ) * Complex.exp (I * ph F 3 a ν s)
  have cg : ContinuousOn g (Ici (ν / Λ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_am H hw (d + 1) hν)).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ph H 3 a hν))))
  have pos (L : ℝ) (hL : L ∈ uIcc q p) : 0 < L ∧ L ≤ Λ := by
    rw [uIcc_of_ge hpq] at hL
    exact ⟨hp.trans_le hL.1, hL.2.trans hq⟩
  have sub := intervalIntegral.integral_deriv_smul_comp' (a := q) (b := p) (f := fun L => ν / L)
    (f' := fun L => -(ν / L) / L) (g := g) (fun L hL => hasDerivAt_ratio (pos L hL).1.ne')
    (ContinuousOn.div (ContinuousOn.neg (continuousOn_const.div continuousOn_id fun L hL =>
      (pos L hL).1.ne')) continuousOn_id fun L hL => (pos L hL).1.ne')
    (cg.mono (by
      rintro _ ⟨L, hL, rfl⟩
      exact div_le_div_of_nonneg_left hν.le (pos L hL).1 (pos L hL).2))
  have e : ∫ s in ν / q..ν / p, g s = (((ν ^ d)⁻¹ : ℝ) : ℂ) *
      ∫ L in p..q, rI w F G d a l s₀ L := by
    rw [← sub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun L hL => ?_
    rw [uIcc_comm] at hL
    have L0 := (pos L hL).1
    have r : ν / (ν / L) = L := by field_simp
    have e1 : Complex.exp (I * ph F 3 a ν (ν / L)) =
        Complex.exp (2 * Real.pi * I * ν * th F a L) := by
      have : (2 * Real.pi * I * ν * th F a L : ℂ) =
          I * ph F 3 a ν (ν / L) + 2 * Real.pi * I * ν * 2 := by
        rw [ph, th, r]
        have : (L : ℂ) ≠ 0 := by exact_mod_cast L0.ne'
        push_cast; field_simp
      rw [this, Complex.exp_add, exp_two_nuu hd, mul_one]
    have e2 : (ν / L) / L * am w G (d + 1) ν s₀ (ν / L) =
        (ν ^ d)⁻¹ * (w (ν / (s₀ * L)) * (L ^ (d - 2) * L * G L)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [am, r, div_div ν L s₀, mul_comm L s₀, Nat.add_sub_cancel_left, div_pow, inv_div]
      field_simp
      ring
    simp only [Function.comp_apply, g, rI, ← hν']
    rw [e1, Complex.real_smul, ← mul_assoc, ← neg_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← e2]
    congr 2; ring
  rw [vr, ← hν', e]
  push_cast; ring

/-- The resonant part with the leading term of the multiplicity. -/
noncomputable def vm (w F G : ℝ → ℝ) (d : ℕ) (κ a p q : ℝ) (l : ℕ) (s₀ : ℝ) : ℂ :=
  -(cb 3 / 2) * ((κ * (nuu d l ^ 2)⁻¹ : ℝ) : ℂ) * ∫ L in p..q, rI w F G d a l s₀ L

theorem vr_sub_vm (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) (hd : 2 ≤ d) {a p q κ C₂ : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ Λ) (hC₂ : 0 ≤ C₂)
    (hm : ∀ l, 0 < nuu d l →
      |m l * (nuu d l ^ d)⁻¹ - κ * (nuu d l ^ 2)⁻¹| ≤ C₂ * (nuu d l ^ 3)⁻¹)
    {l : ℕ} (hν : 0 < nuu d l) {s₀ : ℝ} (h0 : 0 < s₀) :
    ‖vr w F G m d a p q l s₀ - vm w F G d κ a p q l s₀‖ ≤
      ‖cb 3 / 2‖ * (C₂ * (p ^ 3)⁻¹ * (W * C)) * (s₀ ^ 3)⁻¹ := by
  have hW := hw.W_nonneg
  have hC := H.C_nonneg
  have q1 : q ≤ 1 := hq.trans H.lt.le
  rw [vr_eq H hw hd hp hpq hq hν, vm, ← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt (nuu d l) (s₀ * p) with h | h
  · have : ∫ L in p..q, rI w F G d a l s₀ L = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ => 0)
        (Eventually.of_forall fun L hL => ?_)).trans (by simp)
      rw [uIoc_of_le hpq] at hL
      have L0 : 0 < L := hp.trans hL.1
      have : w (nuu d l / (s₀ * L)) = 0 := hw.supp _ fun h1 => by
        have h2 := h1.1
        rw [lt_div_iff₀ (by positivity)] at h2
        nlinarith [hL.1]
      rw [rI, this]; simp
    rw [this, norm_zero, mul_zero]; positivity
  · have b1 : ‖∫ L in p..q, rI w F G d a l s₀ L‖ ≤ W * C := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
        (f := fun L => rI w F G d a l s₀ L) (C := W * C) fun L hL => by
          rw [uIoc_of_le hpq] at hL
          have L0 : 0 < L := hp.trans hL.1
          have L1 : L ≤ 1 := hL.2.trans q1
          rw [rI, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_mul, abs_of_pos (by positivity : 0 < L ^ (d - 2) * L)]
          have b2 : L ^ (d - 2) * L ≤ 1 := 
            (mul_le_of_le_one_left L0.le (pow_le_one₀ L0.le L1)).trans L1
          calc _ ≤ W * (1 * C) := by
                gcongr
                · exact hw.b0 _
                · exact H.bG L ⟨L0, hL.2.trans hq⟩
            _ = _ := by ring
      refine this.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [abs_of_nonneg (by linarith)]; linarith
    have b2 : (nuu d l ^ 3)⁻¹ ≤ (p ^ 3)⁻¹ * (s₀ ^ 3)⁻¹ := by
      rw [← mul_inv, ← mul_pow, mul_comm p]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.le 3)
    calc _ ≤ ‖cb 3 / 2‖ * (C₂ * ((p ^ 3)⁻¹ * (s₀ ^ 3)⁻¹)) * (W * C) := by
          gcongr
          exact (hm l hν).trans (by gcongr)
      _ = _ := by ring

/-- For fixed `L` the sum over the angular momenta is a Riemann sum. -/
theorem sum_vm (H : Amp F A A' G G' Λ C) (hw : Wt w w' W) {a p q κ : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ Λ) {s₀ : ℝ} (h0 : 0 < s₀) :
    ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, vm w F G d κ a p q l s₀ =
      -(cb 3 / 2) * κ * (s₀⁻¹ : ℝ) * ∫ L in p..q, ((L ^ (d - 2) * G L : ℝ) : ℂ) *
        Kr F (fun u => (u ^ 2)⁻¹ * w u) a (((d : ℝ) - 2) / 2) s₀ L := by
  have mem (L : ℝ) (hL : L ∈ uIcc p q) : L ∈ Ioc 0 Λ := by
    rw [uIcc_of_le hpq] at hL
    exact ⟨hp.trans_le hL.1, hL.2.trans hq⟩
  have cG : ContinuousOn G (uIcc p q) := fun L hL =>
    (H.hG L (mem L hL)).continuousAt.continuousWithinAt
  have cth : ContinuousOn (th F a) (uIcc p q) := fun L hL =>
    (hasDerivAt_th H a (mem L hL)).continuousAt.continuousWithinAt
  have cI (l : ℕ) : ContinuousOn (rI w F G d a l s₀) (uIcc p q) := by
    have cw := hw.cont
    have c1 : ContinuousOn (fun L => nuu d l / (s₀ * L)) (uIcc p q) :=
      continuousOn_const.div (by fun_prop) fun L hL => (mul_pos h0 (mem L hL).1).ne'
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      ((cw.comp_continuousOn c1).mul (ContinuousOn.mul (by fun_prop) cG))) ?_
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn cth))
  simp_rw [vm, mul_assoc]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun l _ =>
    ((cI l).intervalIntegrable.const_mul _)]
  refine intervalIntegral.integral_congr fun L hL => ?_
  have L0 := (mem L hL).1
  simp only [Kr, Rs]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : (s₀ * L)⁻¹ * (l + ((d : ℝ) - 2) / 2) = nuu d l / (s₀ * L) := by
    rw [nuu, div_eq_inv_mul _ (s₀ * L)]
  have e2 : (2 * Real.pi * I * (((s₀ * L)⁻¹ : ℝ) * ((l : ℂ) + ((((d : ℝ) - 2) / 2 : ℝ) : ℂ))) *
      ((s₀ * L * th F a L : ℝ) : ℂ)) = 2 * Real.pi * I * nuu d l * th F a L := by
    have h1 : (L : ℂ) ≠ 0 := by exact_mod_cast L0.ne'
    have h2 : (s₀ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [nuu]; push_cast; field_simp
  rw [e2, e1, rI]
  have e3 : κ * (nuu d l ^ 2)⁻¹ * (w (nuu d l / (s₀ * L)) * (L ^ (d - 2) * L * G L)) =
      κ * (s₀⁻¹ * (L ^ (d - 2) * G L * ((s₀ * L)⁻¹ *
        (((nuu d l / (s₀ * L)) ^ 2)⁻¹ * w (nuu d l / (s₀ * L)))))) := by
    rw [div_pow, inv_div]
    field_simp
  have e4 := congrArg (fun x : ℝ => (x : ℂ) * Complex.exp (2 * Real.pi * I * nuu d l * th F a L))
    e3
  push_cast at e4 ⊢
  linear_combination e4

/-! ### Sums over the angular momenta -/

theorem ceil_le {s₀ : ℝ} (hs : 1 ≤ s₀) : (⌈2 * s₀⌉₊ : ℝ) ≤ 3 * s₀ := by
  have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * s₀)
  linarith

theorem sum_small (hd : 2 ≤ d) {t : ℕ → ℂ} {D D₀ Cm s₀ : ℝ} (hs : 1 ≤ s₀) (hD : 0 ≤ D)
    (hD₀ : 0 ≤ D₀) (hCm : 0 ≤ Cm) (hm : ∀ l, |m l| ≤ Cm * (1 + (l : ℝ)) ^ (d - 2))
    (h1 : ∀ l, 0 < nuu d l → ‖t l‖ ≤ D * |m l| * (s₀ ^ (d + 1))⁻¹)
    (h2 : ∀ l, nuu d l = 0 → ‖t l‖ ≤ D₀ * (s₀ ^ d)⁻¹) :
    ‖∑ l ∈ Finset.range ⌈2 * s₀⌉₊, t l‖ ≤ (D * Cm * 3 ^ (d - 1) + D₀) * (s₀ ^ 2)⁻¹ := by
  have s0 : 0 < s₀ := by linarith
  set N := ⌈2 * s₀⌉₊ with hN
  have hN3 : (N : ℝ) ≤ 3 * s₀ := ceil_le hs
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  have b (l : ℕ) (hl : l ∈ Finset.range N) : ‖t l‖ ≤
      D * (Cm * (N : ℝ) ^ (d - 2)) * (s₀ ^ (d + 1))⁻¹ + if l = 0 then D₀ * (s₀ ^ d)⁻¹ else 0 := by
    have p1 : 0 ≤ D * (Cm * (N : ℝ) ^ (d - 2)) * (s₀ ^ (d + 1))⁻¹ := by positivity
    rcases (nuu_nonneg hd l).eq_or_lt with hν | hν
    · obtain rfl := eq_zero_of_nuu hd hν.symm
      rw [ite_eq_left rfl]
      linarith [h2 0 hν.symm]
    · have p2 : (0 : ℝ) ≤ if l = 0 then D₀ * (s₀ ^ d)⁻¹ else 0 := by split_ifs <;> positivity
      have p3 : |m l| ≤ Cm * (N : ℝ) ^ (d - 2) := by
        refine (hm l).trans ?_
        have : 1 + (l : ℝ) ≤ N := by
          have := Finset.mem_range.1 hl
          rw [add_comm]; exact_mod_cast this
        gcongr
      have p4 : D * |m l| * (s₀ ^ (d + 1))⁻¹ ≤
        D * (Cm * (N : ℝ) ^ (d - 2)) * (s₀ ^ (d + 1))⁻¹ := by gcongr
      linarith [h1 l hν]
  refine (norm_sum_le_of_le _ b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq' (Finset.range N) 0, ite_eq_left (Finset.mem_range.2 hN0), add_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine add_le_add ?_ ?_
  · rw [Nat.add_sub_cancel_left, show 2 + k - 1 = k + 1 by omega]
    calc (N : ℝ) * (D * (Cm * (N : ℝ) ^ k) * (s₀ ^ (2 + k + 1))⁻¹)
        = D * Cm * (N : ℝ) ^ (k + 1) * (s₀ ^ (2 + k + 1))⁻¹ := by ring
      _ ≤ D * Cm * (3 * s₀) ^ (k + 1) * (s₀ ^ (2 + k + 1))⁻¹ := by gcongr
      _ = _ := by rw [mul_pow]; field_simp; ring
  · gcongr

theorem tendsto_small {f : ℝ → ℂ} {D : ℝ} (hf : ∀ s₀ : ℝ, 1 ≤ s₀ → ‖f s₀‖ ≤ D * (s₀ ^ 2)⁻¹) :
    Tendsto (fun s₀ : ℝ => ((s₀ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f s₀) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul D
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with s₀ hs
  have s0 : 0 < s₀ := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e : s₀ ^ (3 / 2 : ℝ) * (s₀ ^ 2)⁻¹ = s₀ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg s0.le, ← Real.rpow_add s0]; norm_num
  calc _ ≤ s₀ ^ (3 / 2 : ℝ) * (D * (s₀ ^ 2)⁻¹) := by gcongr; exact hf s₀ hs
    _ = _ := by rw [← e]; ring

/-! ### The data of the Gaussian density -/

open Gauss (jac adens osc)

/-- `1/J(0,L²)`. -/
noncomputable def gj (L : ℝ) : ℝ := (jac 0 (L ^ 2))⁻¹

theorem closed_bound {f : ℝ → ℝ} (hΛ : 0 < Λ) (hf : ContinuousOn f (Ioc 0 Λ))
    (h : ∀ L ∈ Ioo 0 Λ, |f L| ≤ C) : ∀ L ∈ Ioc 0 Λ, |f L| ≤ C := by
  intro L hL
  rcases eq_or_lt_of_le hL.2 with rfl | h1
  · have t := ((hf L hL).mono Ioo_subset_Ioc_self).abs
    have : (𝓝[Ioo 0 L] L).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hΛ.ne]
      exact ⟨hΛ.le, le_rfl⟩
    exact le_of_tendsto t (by filter_upwards [self_mem_nhdsWithin] with x hx using h x hx)
  · exact h L ⟨hL.1, h1⟩

theorem amp_gauss : ∃ C, Amp (fun L => Gauss.act 0 (L ^ 2)) adens (deriv adens) gj (deriv gj)
    (Real.exp (-(1 / 2))) C := by
  obtain ⟨C, hC⟩ := Gauss.amplitude_bounds
  obtain ⟨ε, ε0, hε⟩ := Gauss.contDiffOn_inv_jac
  have p : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
  have l1 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have s1 : Ioc 0 (Real.exp (-(1 / 2))) ⊆ Ioo (0 : ℝ) 1 := fun L hL => ⟨hL.1, hL.2.trans_lt l1⟩
  have s2 : Ioc 0 (Real.exp (-(1 / 2))) ⊆ Ioo (0 : ℝ) (Real.exp (-(1 / 2)) + ε) :=
    fun L hL => ⟨hL.1, by linarith [hL.2]⟩
  have hA : ContDiffOn ℝ 1 adens (Ioo 0 1) := Gauss.contDiffOn_adens
  have hG : ContDiffOn ℝ 1 gj (Ioo 0 (Real.exp (-(1 / 2)) + ε)) := hε
  have dA (L : ℝ) (hL : L ∈ Ioc 0 (Real.exp (-(1 / 2)))) :
      HasDerivAt adens (deriv adens L) L :=
    ((hA.differentiableOn_one L (s1 hL)).differentiableAt
      (isOpen_Ioo.mem_nhds (s1 hL))).hasDerivAt
  have dG (L : ℝ) (hL : L ∈ Ioc 0 (Real.exp (-(1 / 2)))) : HasDerivAt gj (deriv gj L) L :=
    ((hG.differentiableOn_one L (s2 hL)).differentiableAt
      (isOpen_Ioo.mem_nhds (s2 hL))).hasDerivAt
  have cA := (hA.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono s1
  have cG := (hG.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono s2
  exact ⟨C, p, l1, fun L hL => Gauss.hasDerivAt_act_zero (s1 hL), dA, dG, cA, cG,
    closed_bound p (continuousOn_id.mul cA) fun L hL => (hC L hL).1,
    closed_bound p (fun L hL => (dG L hL).continuousAt.continuousWithinAt)
      fun L hL => (hC L hL).2.1,
    closed_bound p (continuousOn_id.mul cG) fun L hL => (hC L hL).2.2⟩

/-- The leading term of the multiplicities. -/
theorem mult_lead (hd : 2 ≤ d) : ∃ C₂, 0 ≤ C₂ ∧ ∀ l, 0 < nuu d l →
    |Gauss.mult d l * (nuu d l ^ d)⁻¹ - 2 / (d - 2).factorial * (nuu d l ^ 2)⁻¹| ≤
      C₂ * (nuu d l ^ 3)⁻¹ := by
  obtain ⟨C, hC⟩ := Gauss.mult_expand d hd
  set κ : ℝ := 2 / (d - 2).factorial with hκ
  have κ0 : 0 ≤ κ := by positivity
  refine ⟨κ * |Gauss.mc d| * 2 + |C| * (3 ^ d * 8), by positivity, fun l hν => ?_⟩
  have h := hC l (by
    rintro rfl
    by_contra h0
    have : l = 0 := by omega
    subst this
    simp [nuu] at hν)
  have h2 := half_le_nuu hd hν
  set ν := nuu d l with hν'
  have z1 : ν ^ ((d : ℤ) - 4) = ν ^ d * (ν ^ 4)⁻¹ := by
    rw [zpow_sub₀ hν.ne', zpow_natCast, div_eq_mul_inv]; norm_cast
  have z2 : (1 + ν) ^ ((d : ℤ) - 6) = (1 + ν) ^ d * ((1 + ν) ^ 6)⁻¹ := by
    rw [zpow_sub₀ (by positivity), zpow_natCast, div_eq_mul_inv]; norm_cast
  have z3 : ν ^ (d - 2) = ν ^ d * (ν ^ 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel hd]
  rw [z1, z2, z3] at h
  have pd : 0 < (ν ^ d)⁻¹ := by positivity
  have i1 : (ν ^ 4)⁻¹ ≤ 2 * (ν ^ 3)⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm]
    gcongr
    rw [inv_le_comm₀ hν two_pos]; linarith
  have i2 : (1 + ν) ^ d * ((1 + ν) ^ 6)⁻¹ ≤ 3 ^ d * ν ^ d * (8 * (ν ^ 3)⁻¹) := by
    rw [← mul_pow]
    have : ((1 + ν) ^ 6)⁻¹ ≤ 8 * (ν ^ 3)⁻¹ := by
      have j1 : ((1 + ν) ^ 6)⁻¹ ≤ (ν ^ 6)⁻¹ := by gcongr; linarith
      have j2 : (ν ^ 6)⁻¹ = (ν ^ 3)⁻¹ * (ν ^ 3)⁻¹ := by rw [← mul_inv, ← pow_add]
      have j3 : (ν ^ 3)⁻¹ ≤ 8 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have := pow_le_pow_left₀ (by norm_num) h2 3
        norm_num at this ⊢; linarith
      rw [j2] at j1
      exact j1.trans (mul_le_mul_of_nonneg_right j3 (by positivity))
    gcongr
    linarith
  have e : Gauss.mult d l * (ν ^ d)⁻¹ - κ * (ν ^ 2)⁻¹ =
      (Gauss.mult d l - κ * (ν ^ d * (ν ^ 2)⁻¹ - Gauss.mc d * (ν ^ d * (ν ^ 4)⁻¹))) * (ν ^ d)⁻¹ -
        κ * Gauss.mc d * (ν ^ 4)⁻¹ := by field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg κ0, abs_of_pos pd,
    abs_of_pos (by positivity : 0 < (ν ^ 4)⁻¹)]
  have t1 : C * ((1 + ν) ^ d * ((1 + ν) ^ 6)⁻¹) * (ν ^ d)⁻¹ ≤ |C| * (3 ^ d * 8) * (ν ^ 3)⁻¹ := by
    calc _ ≤ |C| * (3 ^ d * ν ^ d * (8 * (ν ^ 3)⁻¹)) * (ν ^ d)⁻¹ := by
          gcongr
          exact le_abs_self C
      _ = _ := by field_simp
  have t2 : κ * |Gauss.mc d| * (ν ^ 4)⁻¹ ≤ κ * |Gauss.mc d| * (2 * (ν ^ 3)⁻¹) := by gcongr
  have t3 := mul_le_mul_of_nonneg_right h pd.le
  linarith

/-- `osc d` is a finite sum of the terms `tm`. -/
theorem osc_eq (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : ⌈s⌉₊ ≤ N) :
    osc d s = ∑ l ∈ Finset.range N, tm (fun L => Gauss.act 0 (L ^ 2)) gj (Real.exp (-(1 / 2)))
      (Gauss.mult d) d l s := by
  have e0 : s ^ (-(d : ℝ) - 1) = (s ^ (d + 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le]; congr 1; push_cast; ring
  rw [osc, Finset.sum_filter, Finset.mul_sum, e0]
  refine (Finset.sum_congr rfl fun l _ => ?_).trans (Finset.sum_subset (Finset.range_mono hN)
    fun l _ hl => ?_)
  · rw [tm]
    split_ifs
    · rw [gj]; ring
    · rw [mul_zero]
  · rw [Finset.mem_range, not_lt] at hl
    have h1 : s ≤ nuu d l := (Nat.ceil_le.1 hl).trans (le_nuu hd l)
    have h2 : 1 ≤ nuu d l / s := by rwa [le_div_iff₀ hs, one_mul]
    have h3 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [tm, ite_eq_right (by linarith)]

/-! ### The weight -/

theorem wt_of_contDiff (hw : ContDiff ℝ 2 w) (hs : ∀ x, x ∉ Ioo (1 : ℝ) 2 → w x = 0) :
    ∃ W, Wt w (deriv w) W := by
  have hc : HasCompactSupport w := HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    fun u hu => hs u fun h => hu ⟨h.1.le, h.2.le⟩
  have c1 : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
  obtain ⟨W₀, h0⟩ := hc.exists_bound_of_continuous hw.continuous
  obtain ⟨W₁, h1⟩ := hc.deriv.exists_bound_of_continuous c1
  exact ⟨max W₀ W₁, fun x => (hw.differentiable (by norm_num) x).hasDerivAt, c1,
    fun x => (h0 x).trans (le_max_left _ _), fun x => (h1 x).trans (le_max_right _ _), hs⟩

/-- The weight of the Riemann sums. -/
theorem bump_om (hw : Wt w w' W) : Bump (fun u => (u ^ 2)⁻¹ * w u) W (20 * W) := by
  have hW := hw.W_nonneg
  have supp (u : ℝ) (hu : u ∉ Ioo (1 : ℝ) 2) : (u ^ 2)⁻¹ * w u = 0 := by rw [hw.supp u hu, mul_zero]
  refine ⟨fun u => ?_, fun u v => ?_, supp⟩
  · by_cases hu : u ∈ Ioo (1 : ℝ) 2
    · have : (u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu.1.le)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u ^ 2)⁻¹)]
      calc _ ≤ 1 * W := by gcongr; exact hw.b0 u
        _ = W := one_mul W
    · simp only [supp u hu, abs_zero, hW]
  · have key (x : ℝ) : ∃ D, HasDerivAt (fun u => (u ^ 2)⁻¹ * w u) D x ∧ ‖D‖ ≤ 20 * W := by
      rcases lt_or_ge x 1 with hx | hx
      · refine ⟨0, (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_, by simp [hW]⟩
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact supp y fun h => absurd h.1 (not_lt.2 (mem_Iio.1 hy).le)
      · have x0 : 0 < x := by linarith
        refine ⟨_, ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 x0.ne')).mul (hw.hw x), ?_⟩
        have e1 : ‖-(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (x ^ 2) ^ 2‖ ≤ 2 := by
          rw [show -(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (x ^ 2) ^ 2 = -(2 * (x ^ 3)⁻¹) by
            push_cast; field_simp, norm_neg, Real.norm_of_nonneg (by positivity)]
          have : (x ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx)
          linarith
        have e2 : ‖(x ^ 2)⁻¹‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have b0 := hw.b0 x
        have b1 := hw.b1 x
        rw [← Real.norm_eq_abs] at b0 b1
        calc _ ≤ 2 * W + 1 * W := by gcongr; exact e2
          _ ≤ 20 * W := by linarith
    choose D hD using key
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (fun x _ => (hD x).1.hasDerivWithinAt) (fun x _ => (hD x).2) (mem_univ v) (mem_univ u)
    exact this

/-! ### The gaps -/

/-- At a frequency `a` in this interval only `k = 3` can have a stationary point. -/
theorem gap_facts {a x : ℝ} (hx : 7 / 18 ≤ x) (hx' : x ≤ 43 / 100) (ha : 7 / 6 ≤ a)
    (ha' : a ≤ 129 / 100) (k : ℤ) (k0 : k ≠ 0) (k3 : k ≠ 3) :
    1 / 20 * |(k : ℝ)| ≤ |k * x - a| := by
  have h : k ≤ -1 ∨ k = 1 ∨ k = 2 ∨ 4 ≤ k := by omega
  rcases h with h | rfl | rfl | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast h
    rw [abs_of_neg (by linarith), abs_of_neg (by nlinarith)]
    nlinarith
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    push_cast; rw [abs_one]; linarith
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    push_cast; rw [abs_two]; linarith
  · have h' : (4 : ℝ) ≤ k := by exact_mod_cast h
    have : 7 / 18 * (k : ℝ) ≤ k * x := by nlinarith
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

end NextOrder.Fourth.G10

namespace NextOrder.Fourth.Gauss

open G10 (tm ee gj Amp Wt vr vm)

/-- R2.  **The two averages**: the mean is small, one Fourier coefficient is not. -/
theorem averages (d : ℕ) (hd : 2 ≤ d) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (h0 : ∀ x, 0 ≤ w x)
    (hs : ∀ x, x ∉ Ioo (1 : ℝ) 2 → w x = 0) (hne : ∃ x, w x ≠ 0) : ∃ (S : ℝ) (c : ℂ), c ≠ 0 ∧
    (∀ s₀ > 0, IntervalIntegrable (osc d) volume s₀ (2 * s₀)) ∧
    Tendsto (fun s₀ : ℝ => s₀ ^ (3 / 2 : ℝ) * ∫ s in s₀..2 * s₀, w (s / s₀) * osc d s)
      atTop (𝓝 0) ∧
    Tendsto (fun s₀ : ℝ => (s₀ ^ (3 / 2 : ℝ) : ℝ) * ∫ s in s₀..2 * s₀,
      (w (s / s₀) * osc d s : ℝ) * Complex.exp (-(Complex.I * S * s))) atTop (𝓝 c) := by
  obtain ⟨C, H⟩ := G10.amp_gauss
  obtain ⟨W, hwt⟩ := G10.wt_of_contDiff hw hs
  have hW := hwt.W_nonneg
  have hC := H.C_nonneg
  obtain ⟨mono, bds, L₀, hL₀, hres, hA'⟩ := resonance
  have hΛ : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hL₀' : L₀ ∈ Ioc 0 (Real.exp (-(1 / 2))) := ⟨hL₀.1, hL₀.2.le⟩
  obtain ⟨Cm, hCm⟩ := mult_le d hd
  have Cm0 : 0 ≤ Cm := by
    have := (hCm 0).1.trans (hCm 0).2
    simpa using this
  have hm (l : ℕ) : |mult d l| ≤ Cm * (1 + (l : ℝ)) ^ (d - 2) := by
    rw [abs_of_nonneg (hCm l).1]; exact (hCm l).2
  obtain ⟨C₂, C₂0, hC₂⟩ := G10.mult_lead hd
  -- the sum over the angular momenta
  have cw := hwt.cont
  let T : ℝ → ℝ → ℕ → ℂ := fun a s₀ l => ∫ s in s₀..2 * s₀, ((w (s / s₀) *
    tm (fun L => act 0 (L ^ 2)) gj (Real.exp (-(1 / 2))) (mult d) d l s : ℝ) : ℂ) * ee a s
  have oe (s₀ : ℝ) (hs₀ : 0 < s₀) (s : ℝ) (hs' : s ∈ uIcc s₀ (2 * s₀)) :
      osc d s = ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, tm (fun L => act 0 (L ^ 2)) gj
        (Real.exp (-(1 / 2))) (mult d) d l s := by
    rw [uIcc_of_le (by linarith)] at hs'
    exact G10.osc_eq hd (hs₀.trans_le hs'.1) (Nat.ceil_mono hs'.2)
  have it (s₀ : ℝ) (hs₀ : 0 < s₀) (l : ℕ) :
      IntervalIntegrable (tm (fun L => act 0 (L ^ 2)) gj (Real.exp (-(1 / 2))) (mult d) d l)
        volume s₀ (2 * s₀) := G10.tm_integrable H hd l hs₀
  have sumT (a s₀ : ℝ) (hs₀ : 0 < s₀) : ∫ s in s₀..2 * s₀, ((w (s / s₀) * osc d s : ℝ) : ℂ) *
      ee a s = ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, T a s₀ l := by
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [oe s₀ hs₀ s hs', Finset.mul_sum, ← Finset.sum_mul]
      push_cast; rfl
    · intro l _
      have i1 := (it s₀ hs₀ l).continuousOn_mul (g := fun s => w (s / s₀))
        (cw.comp (continuous_id.div_const _)).continuousOn
      refine IntervalIntegrable.mul_continuousOn (f := fun s => ((w (s / s₀) *
        tm (fun L => act 0 (L ^ 2)) gj (Real.exp (-(1 / 2))) (mult d) d l s : ℝ) : ℂ))
        ⟨i1.1.ofReal, i1.2.ofReal⟩ (G10.continuous_ee a).continuousOn
  set D₀ := W * |mult d 0| * |gj 0| with hD₀
  have D₀0 : 0 ≤ D₀ := by positivity
  have zero (a s₀ : ℝ) (hs₀ : 0 < s₀) (l : ℕ) (hν : nuu d l = 0) :
      ‖T a s₀ l‖ ≤ D₀ * (s₀ ^ d)⁻¹ :=
    G10.term_zero hΛ hwt hν (G10.eq_zero_of_nuu hd hν) hs₀
  -- the resonance
  set a := 3 * adens L₀ with ha
  obtain ⟨η, η0, hη, hη', c, c0, hth⟩ := G10.th_le H hL₀ ha hres hA'
  have p0 : 0 < L₀ - η := by linarith [hL₀.1]
  have pq : L₀ - η ≤ L₀ + η := by linarith
  have ab := bds L₀ hL₀'
  have gap (k : ℤ) (k0 : k ≠ 0) (k3 : k ≠ 3) (L : ℝ) (hL : L ∈ Ioc 0 (Real.exp (-(1 / 2)))) :
      1 / 20 * |(k : ℝ)| ≤ |k * adens L - a| :=
    G10.gap_facts (bds L hL).1 (bds L hL).2 (by linarith [ab.1]) (by linarith [ab.2]) k k0 k3
  obtain ⟨δ, δ0, gap3⟩ : ∃ δ > 0, ∀ L ∈ Ioc 0 (Real.exp (-(1 / 2))), L ∉ Ioo (L₀ - η) (L₀ + η) →
      δ ≤ |3 * adens L - a| := by
    have m1 : L₀ - η ∈ Ioc 0 (Real.exp (-(1 / 2))) := ⟨p0, by linarith⟩
    have m2 : L₀ + η ∈ Ioc 0 (Real.exp (-(1 / 2))) := ⟨by linarith, hη'⟩
    have u1 := mono m1 hL₀' (by linarith)
    have u2 := mono hL₀' m2 (by linarith)
    refine ⟨min (3 * (adens L₀ - adens (L₀ - η))) (3 * (adens (L₀ + η) - adens L₀)),
      lt_min (by linarith) (by linarith), fun L hL hL' => ?_⟩
    rcases le_or_gt L (L₀ - η) with h | h
    · refine (min_le_left _ _).trans ?_
      have := mono.monotoneOn hL m1 h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · refine (min_le_right _ _).trans ?_
      have h' : L₀ + η ≤ L := by
        by_contra h2; exact hL' ⟨h, not_le.1 h2⟩
      have := mono.monotoneOn m2 hL h'
      exact le_trans (by linarith) (le_abs_self _)
  set ω : ℝ → ℝ := fun u => (u ^ 2)⁻¹ * w u with hω
  have bω := G10.bump_om hwt
  let g : ℝ → ℝ := fun L => L ^ (d - 2) * gj L
  have cg : ContinuousOn g (Icc (L₀ - η) (L₀ + η)) := fun L hL => by
    have := (H.hG L ⟨p0.trans_le hL.1, hL.2.trans hη'⟩).continuousAt
    exact (ContinuousAt.mul (by fun_prop) this).continuousWithinAt
  have b0 : (0 : ℝ) ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨iF, lim⟩ := G10.resonant_limit H bω hL₀ ha hres η0 hη hη' c0 hth b0 cg
  set c₁ := 2 * Real.pi * (L₀ * (3 * deriv adens L₀ / (2 * L₀ ^ 2))) with hc₁
  have c₁0 : 0 < c₁ := by have := hL₀.1; have := Real.pi_pos; positivity
  set κ : ℝ := 2 / (d - 2).factorial with hκ
  have κ0 : 0 < κ := by positivity
  refine ⟨2 * Real.pi * a, -(G10.cb 3 / 2) * κ * (g L₀ * ∫ v, F0 ω c₁ v), ?_, ?_, ?_, ?_⟩
  · -- the constant is not zero
    have n1 : (∫ v, F0 ω c₁ v) ≠ 0 := by
      refine fresnel_ne_zero bω.cont (fun x => mul_nonneg (by positivity) (h0 x)) one_pos
        (α := 1) (β := 2) (fun x hx => bω.supp x fun h => hx ⟨h.1.le, h.2.le⟩) ?_ c₁0 iF
      obtain ⟨x, hx⟩ := hne
      have hx1 : x ∈ Ioo (1 : ℝ) 2 := by by_contra h; exact hx (hs x h)
      exact ⟨x, mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (by linarith [hx1.1]))) hx⟩
    have n2 : g L₀ ≠ 0 := by
      obtain ⟨cj, -, hj⟩ := jac_lower
      have e1 : L₀ ^ 2 ≤ Real.exp (-1) := by
        rw [show (-1 : ℝ) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add, ← sq]
        exact pow_le_pow_left₀ hL₀.1.le hL₀.2.le 2
      have := (hj 0 (L₀ ^ 2) le_rfl (by positivity) e1 (by have := hL₀.1; positivity)
        (kmax_nonneg (by positivity))).1
      have hL := hL₀.1
      exact mul_ne_zero (by positivity) (inv_ne_zero (by linarith))
    have n3 : G10.cb 3 ≠ 0 := by
      rw [G10.cb_eq]
      have := Real.pi_pos
      exact_mod_cast (by positivity : (1 / (2 * Real.pi ^ 2 * ((3 : ℤ) : ℝ) ^ 2)) ≠ 0)
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero n3 two_ne_zero)) ?_)
      (mul_ne_zero ?_ n1)
    · exact_mod_cast κ0.ne'
    · exact_mod_cast n2
  · -- integrability
    intro s₀ hs₀
    refine (IntervalIntegrable.sum (Finset.range ⌈2 * s₀⌉₊) fun l _ => it s₀ hs₀ l).congr ?_
    intro s hs'
    simp only [Finset.sum_apply]
    exact (oe s₀ hs₀ s (uIoc_subset_uIcc hs')).symm
  · -- the mean
    obtain ⟨D, D0, hD⟩ := G10.term_mean (m := mult d) (d := d) H hwt
      (by norm_num : (0 : ℝ) < 7 / 18) fun L hL => (bds L hL).1
    have t := G10.tendsto_small (f := fun s₀ => ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, T 0 s₀ l)
      fun s₀ hs₀ => G10.sum_small hd hs₀ D0 D₀0 Cm0 hm
        (fun l hν => hD l s₀ hν (by linarith)) (fun l hν => zero 0 s₀ (by linarith) l hν)
    have t' := (Complex.continuous_re.tendsto _).comp t
    rw [Complex.zero_re] at t'
    refine t'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s₀ hs₀
    simp only [Function.comp_apply]
    rw [← sumT 0 s₀ hs₀, Complex.re_ofReal_mul]
    congr 1
    have : ∫ s in s₀..2 * s₀, ((w (s / s₀) * osc d s : ℝ) : ℂ) * ee 0 s =
        ((∫ s in s₀..2 * s₀, w (s / s₀) * osc d s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [ee]
    rw [this, Complex.ofReal_re]
  · -- the coefficient
    obtain ⟨D, D0, hD⟩ := G10.term_coef (m := mult d) (d := d) H hwt
      (by norm_num : (0 : ℝ) < 1 / 20) δ0 p0 pq hη' gap gap3
    let V : ℝ → ℕ → ℂ := fun s₀ l =>
      vr w (fun L => act 0 (L ^ 2)) gj (mult d) d a (L₀ - η) (L₀ + η) l s₀
    let U : ℝ → ℕ → ℂ := fun s₀ l =>
      vm w (fun L => act 0 (L ^ 2)) gj d κ a (L₀ - η) (L₀ + η) l s₀
    have V0 (s₀ : ℝ) (l : ℕ) (hν : nuu d l = 0) : V s₀ l = 0 := by simp [V, vr, hν]
    have U0 (s₀ : ℝ) (l : ℕ) (hν : nuu d l = 0) : U s₀ l = 0 := by simp [U, vm, hν]
    have t1 := G10.tendsto_small (f := fun s₀ => ∑ l ∈ Finset.range ⌈2 * s₀⌉₊,
      (T a s₀ l - V s₀ l)) fun s₀ hs₀ => G10.sum_small hd hs₀ D0 D₀0 Cm0 hm
        (fun l hν => hD l s₀ hν (by linarith))
        (fun l hν => by rw [V0 s₀ l hν, sub_zero]; exact zero a s₀ (by linarith) l hν)
    set E := ‖G10.cb 3 / 2‖ * (C₂ * ((L₀ - η) ^ 3)⁻¹ * (W * C)) with hE
    have E0 : 0 ≤ E := by positivity
    have t2 := G10.tendsto_small (f := fun s₀ => ∑ l ∈ Finset.range ⌈2 * s₀⌉₊,
      (V s₀ l - U s₀ l)) (D := 3 * E) fun s₀ hs₀ => by
        have s0 : 0 < s₀ := by linarith
        refine (norm_sum_le_of_le (n := fun _ => E * (s₀ ^ 3)⁻¹) _ fun l _ => ?_).trans ?_
        · rcases (G10.nuu_nonneg hd l).eq_or_lt with hν | hν
          · rw [V0 s₀ l hν.symm, U0 s₀ l hν.symm, sub_zero, norm_zero]; positivity
          · exact G10.vr_sub_vm H hwt hd p0 pq hη' C₂0 hC₂ hν s0
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc _ ≤ 3 * s₀ * (E * (s₀ ^ 3)⁻¹) := by
                gcongr
                exact G10.ceil_le hs₀
            _ = _ := by field_simp
    have t3 := lim.const_mul (-(G10.cb 3 / 2) * κ)
    have t4 := (t1.add t2).add t3
    rw [add_zero, zero_add] at t4
    refine t4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s₀ hs₀
    have e1 : ∫ s in s₀..2 * s₀, ((w (s / s₀) * osc d s : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (2 * Real.pi * a : ℝ) * s)) =
        ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, T a s₀ l := by
      rw [← sumT a s₀ hs₀]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [ee]
      congr 2; push_cast; ring
    have e2 := G10.sum_vm (d := d) (κ := κ) (a := a) H hwt p0 pq hη' hs₀
    have e3 : s₀ ^ (3 / 2 : ℝ) * s₀⁻¹ = √s₀ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hs₀]; norm_num
    have e4 : (((s₀ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((s₀⁻¹ : ℝ) : ℂ)) = ((√s₀ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, e3]
    rw [e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, show
      ∑ l ∈ Finset.range ⌈2 * s₀⌉₊, U s₀ l = _ from e2, ← e4]
    ring

end NextOrder.Fourth.Gauss

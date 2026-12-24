module

public import NextOrder.Fourth.Gauss.MomentArea
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The moments of the second term (node S4 of Theorem G, second part)

`Ξ` is a combination of periods with the power `-1/2` of `p`.  Such a period is a derivative in `λ`
of a period with the power `1/2`, which is a real integral (`per_half`).  That integral is itself an
integral in `L` of the expected singular expression, so by Lebesgue's differentiation theorem the
formula for `Ξ` holds for almost every `L` (`per_singular`).  Then the moments are Beta integrals
times Gamma integrals, up to the shift.  The main theorem is `moment_second`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G7

/-! ### The singular integral -/

/-- The weight `τ^k e^{-τ}`. -/
noncomputable def wt (k : ℕ) (τ : ℝ) : ℝ := τ ^ k * Real.exp (-τ)

theorem measurable_wt (k : ℕ) : Measurable (wt k) := by unfold wt; fun_prop

theorem wt_nonneg (k : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 ≤ wt k τ := by unfold wt; positivity

/-- `∫ τ^k e^{-τ} (τ(e^{-τ}-δ) - L²)₊^{-1/2} dτ`. -/
noncomputable def zz (k : ℕ) (δ L : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), wt k τ * max 0 (ga δ τ - L ^ 2) ^ (-(1 / 2) : ℝ)

/-- `∫ τ^k e^{-τ} (τ(e^{-τ}-δ))₊^q dτ`. -/
noncomputable def sec (k : ℕ) (q δ : ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), wt k τ * pw (ga δ τ) q

theorem sec_dom (k : ℕ) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    IntegrableOn (fun τ => wt k τ * pw (ga δ τ) q) (Ioi 0) := by
  have hm : Measurable fun τ => pw (ga δ τ) q := by
    unfold pw
    have := measurable_ga δ
    exact Measurable.ite (measurableSet_lt measurable_const this) (by fun_prop) measurable_const
  refine Integrable.mono' (gam (a := q + k + 1) (r := q + 1) (by positivity) (by positivity)).1
    ((measurable_wt k).mul hm).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ : 0 < τ := hτ
  have h1 : pw (ga δ τ) q ≤ (τ * Real.exp (-τ)) ^ q := by
    unfold pw
    split_ifs with h
    · exact Real.rpow_le_rpow h.le (by unfold ga; nlinarith) hq
    · positivity
  rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg k hτ) (pw_nonneg _ _))]
  calc wt k τ * pw (ga δ τ) q ≤ wt k τ * (τ * Real.exp (-τ)) ^ q :=
        mul_le_mul_of_nonneg_left h1 (wt_nonneg k hτ)
    _ = _ := by
      rw [Real.mul_rpow hτ.le (Real.exp_pos _).le, ← Real.exp_mul, wt, add_sub_cancel_right,
        Real.rpow_add hτ, Real.rpow_natCast, show -((q + 1) * τ) = -τ + -τ * q by ring,
        Real.exp_add]
      ring

theorem swap_second (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun L => L ^ n * zz k δ L) (Ioi 0) ∧
      ∫ L in Ioi (0 : ℝ), L ^ n * zz k δ L = bet n (-(1 / 2)) * sec k ((n : ℝ) / 2) δ := by
  have e : ((n : ℝ) + 1) / 2 + -(1 / 2) = (n : ℝ) / 2 := by ring
  have H := swap n (r := -(1 / 2)) (by norm_num) (by norm_num) (measurable_wt k) (measurable_ga δ)
    (fun τ hτ => wt_nonneg k hτ) (by rw [e]; exact sec_dom k (by positivity) hδ)
  rw [e] at H
  refine ⟨H.1.integral_prod_left.congr (ae_of_all _ fun L => ?_), H.2⟩
  simp only [Function.uncurry, zz]
  exact integral_const_mul _ _

/-- The inner integral: `∫_L^∞ M (g - M²)₊^{-1/2} dM = √(g - L²)`. -/
theorem int_root {g L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun M => M * max 0 (g - M ^ 2) ^ (-(1 / 2) : ℝ)) (Ioi L) ∧
      ∫ M in Ioi L, M * max 0 (g - M ^ 2) ^ (-(1 / 2) : ℝ) = √(g - L ^ 2) := by
  have h0 : ∀ M > √g, M * max 0 (g - M ^ 2) ^ (-(1 / 2) : ℝ) = 0 := fun M hM => by
    have h1 : 0 < M := (Real.sqrt_nonneg g).trans_lt hM
    have h2 : g < M ^ 2 := (Real.sqrt_lt' h1).1 hM
    rw [max_eq_left (by linarith), Real.zero_rpow (by norm_num), mul_zero]
  rcases le_total L √g with h | h
  · have hd : ∀ M ∈ Ioo L √g, HasDerivAt (fun M => -√(g - M ^ 2))
        (M * max 0 (g - M ^ 2) ^ (-(1 / 2) : ℝ)) M := fun M hM => by
      have h1 : 0 < g - M ^ 2 := by
        have := (Real.lt_sqrt (hL.trans hM.1.le)).1 hM.2
        linarith
      refine ((((hasDerivAt_id M).pow 2).const_sub g).sqrt h1.ne').neg.congr_deriv ?_
      rw [max_eq_right h1.le, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
      simp only [Pi.pow_apply, id]
      field_simp
      ring
    obtain ⟨h1, h2⟩ := ftc h (Continuous.continuousOn (by fun_prop)) hd
      (fun M hM => mul_nonneg (hL.trans hM.1.le) (Real.rpow_nonneg (le_max_left _ _) _)) h0
    refine ⟨h1, h2.trans ?_⟩
    have h3 : √(g - √g ^ 2) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos ?_
      rcases le_total 0 g with h4 | h4
      · rw [Real.sq_sqrt h4, sub_self]
      · nlinarith [sq_nonneg √g]
    rw [h3]; ring
  · have e : EqOn (fun M => M * max 0 (g - M ^ 2) ^ (-(1 / 2) : ℝ)) (fun _ => 0) (Ioi L) :=
      fun M hM => h0 M (h.trans_lt hM)
    refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).2 integrableOn_zero, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero]
    exact (Real.sqrt_eq_zero_of_nonpos (by have := (Real.sqrt_le_left hL).1 h; linarith)).symm

/-- `∫ τ^k e^{-τ} √(τ(e^{-τ}-δ) - L²) dτ`. -/
noncomputable def uu (k : ℕ) (δ L : ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), wt k τ * √(ga δ τ - L ^ 2)

theorem uu_eq (k : ℕ) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    ∫ M in Ioi L, M * zz k δ M = uu k δ L := by
  have hg := measurable_ga δ
  have hw := measurable_wt k
  have hF : IntegrableOn (fun τ => wt k τ * √(ga δ τ - L ^ 2)) (Ioi 0) := by
    refine Integrable.mono' (sec_dom k (q := 1 / 2) (by norm_num) hδ)
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg k hτ) (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg k hτ)
    unfold pw
    split_ifs with h
    · rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · exact (Real.sqrt_eq_zero_of_nonpos (by nlinarith)).le
  have H := swap_pos (μ := volume.restrict (Ioi L)) (ν := volume.restrict (Ioi 0))
    (f := fun M τ => M * (wt k τ * max 0 (ga δ τ - M ^ 2) ^ (-(1 / 2) : ℝ)))
    (F := fun τ => wt k τ * √(ga δ τ - L ^ 2))
    (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun τ hτ =>
      (ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun M hM =>
        mul_nonneg (hL.trans (le_of_lt hM))
          (mul_nonneg (wt_nonneg k hτ) (Real.rpow_nonneg (le_max_left _ _) _)))
    (ae_of_all _ fun τ => by
      obtain ⟨h1, h2⟩ := int_root (g := ga δ τ) hL
      refine ⟨(h1.const_mul (wt k τ)).congr (ae_of_all _ fun M => by ring), ?_⟩
      rw [← h2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun M => by ring))
    hF
  rw [uu, ← H.2]
  exact integral_congr_ae (ae_of_all _ fun M => (integral_const_mul _ _).symm)

/-! ### The periods -/

/-- The periods with the power `1/2` as real integrals. -/
theorem per_half (k : ℕ) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (h : δ < kmax (L ^ 2)) :
    per δ (L ^ 2) (mono (k + 1) 1 1 δ (L ^ 2)) = -(1 / (2 * Real.pi)) * uu k δ L := by
  set F : ℂ → ℂ := fun τ => Complex.exp (-((1 : ℕ) : ℂ) * τ) * τ ^ (k + 1) with hF
  have hr : ∀ x : ℝ, F x = ((Real.exp (-x) * x ^ (k + 1) : ℝ) : ℂ) := fun x => by
    simp only [hF]; push_cast; ring_nf
  have h1 := per_real (κ := δ) (lam := L ^ 2) hδ (by positivity) h (F := F) (by fun_prop)
    (fun x => by rw [hr, Complex.ofReal_im])
  have e1 : (fun τ => F τ * rp δ (L ^ 2) τ) = mono (k + 1) 1 1 δ (L ^ 2) := by
    funext τ; simp only [hF, mono, zpow_one]
  have e2 : F 0 = 0 := by simp [hF]
  rw [e1, e2, half_int fun τ => (F τ).re * √(τ * (Real.exp (-τ) - δ) - L ^ 2)] at h1
  rw [h1, uu]
  have e3 : ∫ τ in Ioi (0 : ℝ), (F τ).re * √(τ * (Real.exp (-τ) - δ) - L ^ 2) / τ =
      ∫ τ in Ioi (0 : ℝ), wt k τ * √(ga δ τ - L ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ : 0 < τ := hτ
    simp only [hr, Complex.ofReal_re, wt, ga]
    field_simp
    ring
  rw [e3]
  simp
  ring

/-- The domain of the angular momenta. -/
def dom (δ : ℝ) : Set ℝ := {L : ℝ | 0 < L ∧ δ < kmax (L ^ 2)}

theorem isOpen_dom (δ : ℝ) : IsOpen (dom δ) := by
  have h : ContinuousOn (fun L : ℝ => kmax (L ^ 2)) (Ioi 0) :=
    kmax_continuousOn.comp (by fun_prop) fun L _ => sq_nonneg L
  exact h.isOpen_inter_preimage isOpen_Ioi (isOpen_Ioi (a := δ))

theorem sq_lt_one {δ L : ℝ} (hδ : 0 ≤ δ) (hL : L ∈ dom δ) : L ^ 2 < 1 := by
  have h1 := (kmax_facts.2.1 _ (sq_nonneg L)).1 (hδ.trans_lt hL.2)
  exact h1.trans (Real.exp_lt_one_iff.2 (by norm_num))

/-- The periods with the power `-1/2` as real integrals, for almost every `L`. -/
theorem per_singular (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 2) : ∀ᵐ L : ℝ, L ∈ dom δ →
    per δ (L ^ 2) (mono (k + 1) 1 (-1) δ (L ^ 2)) = 1 / (2 * Real.pi) * zz k δ L := by
  have i1 : IntegrableOn (fun M => M * zz k δ M) (Ioi 0) := by
    simpa using (swap_second 1 k hδ).1
  have i2 := (integrable_indicator_iff measurableSet_Ioi).2 i1
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral i2.locallyIntegrable] with L h1 hL
  have hL0 : 0 < L := hL.1
  have h2 := h1 0
  rw [indicator_of_mem hL0] at h2
  have h3 : ∀ᶠ M in 𝓝 L, per δ (M ^ 2) (mono (k + 1) 1 1 δ (M ^ 2)) = -(1 / (2 * Real.pi)) *
      ((∫ M in Ioi (0 : ℝ), M * zz k δ M) -
        ∫ t in (0 : ℝ)..M, (Ioi (0 : ℝ)).indicator (fun M => M * zz k δ M) t) := by
    filter_upwards [(isOpen_dom δ).mem_nhds hL] with M hM
    have hM0 : 0 < M := hM.1
    rw [per_half k hδ hM.1 hM.2, ← uu_eq k hδ hM.1.le, intervalIntegral.integral_of_le hM.1.le,
      setIntegral_congr_fun (g := fun M => M * zz k δ M) measurableSet_Ioc
        fun t ht => indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1) _,
      ← Ioc_union_Ioi_eq_Ioi hM.1.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (i1.mono_set Ioc_subset_Ioi_self) (i1.mono_set (Ioi_subset_Ioi hM.1.le))]
    ring
  have h4 := ((h2.const_sub (∫ M in Ioi (0 : ℝ), M * zz k δ M)).const_mul
    (-(1 / (2 * Real.pi)))).congr_of_eventuallyEq h3
  have h5 := HasDerivAt.comp (h := fun M : ℝ => M ^ 2) (h' := 2 * L)
    (h₂ := fun lam => per δ lam (mono (k + 1) 1 1 δ lam)) L
    ((per_deriv (k + 1) 1 1 (κ := δ) (lam := L ^ 2) hδ hδ1 (sq_nonneg L)
      (sq_lt_one hδ hL)).2 (by positivity)) (by simpa using hasDerivAt_pow 2 L)
  have h6 := h5.unique h4
  simp only [Int.cast_one, show (1 : ℤ) - 2 = -1 by norm_num] at h6
  have h7 : L * (per δ (L ^ 2) (mono (k + 1) 1 (-1) δ (L ^ 2)) - 1 / (2 * Real.pi) * zz k δ L) =
      0 := by
    linear_combination h6
  linarith [(mul_eq_zero.1 h7).resolve_left hL0.ne']

theorem zz_eq_zero (k : ℕ) {δ L : ℝ} (hL : L ∈ Ioi 0 \ dom δ) : zz k δ L = 0 := by
  have h1 : kmax (L ^ 2) ≤ δ := not_lt.1 fun h => hL.2 ⟨hL.1, h⟩
  rw [zz, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun τ hτ => by
    simp only
    rw [max_eq_left (ga_le_zero (sq_nonneg L) hτ h1), Real.zero_rpow (by norm_num), mul_zero],
    integral_zero]

/-- The moments of the periods. -/
theorem moment_per (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 2) :
    IntegrableOn (fun L => L ^ n * per δ (L ^ 2) (mono (k + 1) 1 (-1) δ (L ^ 2))) (dom δ) ∧
      ∫ L in dom δ, L ^ n * per δ (L ^ 2) (mono (k + 1) 1 (-1) δ (L ^ 2)) =
        1 / (2 * Real.pi) * (bet n (-(1 / 2)) * sec k ((n : ℝ) / 2) δ) := by
  obtain ⟨h1, h2⟩ := swap_second n k hδ
  have hs : dom δ ⊆ Ioi 0 := fun L hL => hL.1
  have e : (fun L => 1 / (2 * Real.pi) * (L ^ n * zz k δ L)) =ᵐ[volume.restrict (dom δ)]
      fun L => L ^ n * per δ (L ^ 2) (mono (k + 1) 1 (-1) δ (L ^ 2)) := by
    refine (ae_restrict_iff' (isOpen_dom δ).measurableSet).2 ?_
    filter_upwards [per_singular k hδ hδ1] with L hL hL'
    rw [hL hL']; ring
  refine ⟨((h1.mono_set hs).const_mul _).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_const_mul, ← h2]
  congr 1
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs
    fun L hL => by rw [zz_eq_zero k hL, mul_zero]).symm

/-- **The moments of `Ξ`.** -/
theorem moment_xi (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 2) :
    ∫ L in dom δ, L ^ n * xi δ (L ^ 2) = 1 / (2 * Real.pi) * (bet n (-(1 / 2)) *
      (sec 0 ((n : ℝ) / 2) δ / 3 - sec 1 ((n : ℝ) / 2) δ / 6)) := by
  obtain ⟨h1, h2⟩ := moment_per n 0 hδ hδ1
  obtain ⟨h3, h4⟩ := moment_per n 1 hδ hδ1
  rw [setIntegral_congr_fun (g := fun L =>
    L ^ n * per δ (L ^ 2) (mono (0 + 1) 1 (-1) δ (L ^ 2)) / 3 -
      L ^ n * per δ (L ^ 2) (mono (1 + 1) 1 (-1) δ (L ^ 2)) / 6) (isOpen_dom δ).measurableSet
    fun L hL => by
      have := hL.1
      simp only
      rw [xi_eq hδ hδ1.le (sq_nonneg L) (sq_lt_one hδ hL).le (by positivity)]
      ring, integral_sub (h1.div_const 3) (h3.div_const 6), integral_div, integral_div, h2, h4]
  ring

/-! ### The dependence on the shift -/

theorem pw_sub_one_le {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    |pw (1 - x) q - 1| ≤ (q + 1) * x ^ (2 / 5 : ℝ) := by
  have h0 : 0 ≤ x ^ (2 / 5 : ℝ) := Real.rpow_nonneg hx _
  unfold pw
  split_ifs with h
  · have h1 : (1 - x) ^ q ≤ 1 := Real.rpow_le_one h.le (by linarith) hq
    have h2 := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith)
      (by linarith : 1 ≤ q + 1)
    have h3 : (1 - x) ^ (q + 1) ≤ (1 - x) ^ q :=
      Real.rpow_le_rpow_of_exponent_ge h (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at h2
    have h4 : x ≤ x ^ (2 / 5 : ℝ) := by
      rcases hx.eq_or_lt with rfl | hx
      · exact Real.rpow_nonneg le_rfl _
      · simpa using Real.rpow_le_rpow_of_exponent_ge hx (by linarith : x ≤ 1)
          (by norm_num : (2 / 5 : ℝ) ≤ 1)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · have h4 : 1 ≤ x ^ (2 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    rw [zero_sub, abs_neg, abs_one]
    nlinarith

theorem pw_mul {a : ℝ} (ha : 0 < a) (y q : ℝ) : pw (a * y) q = a ^ q * pw y q := by
  unfold pw
  by_cases h : 0 < y
  · rw [ite_eq_left (mul_pos ha h), ite_eq_left h, Real.mul_rpow ha.le h.le]
  · rw [ite_eq_right (by nlinarith), ite_eq_right h, mul_zero]

/-- The expansion of the Gamma integrals in the shift. -/
theorem sec_expand (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : ∃ C : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
    |sec k q δ - (1 / (q + 1)) ^ (q + k + 1) * Real.Gamma (q + k + 1)| ≤
      C * δ ^ (2 / 5 : ℝ) := by
  obtain ⟨i1, v1⟩ := gam (a := q + k + 1) (r := q + 1) (by positivity) (by positivity)
  obtain ⟨i3, v3⟩ := gam (a := q + k + 1) (r := q + 3 / 5) (by positivity) (by positivity)
  refine ⟨(q + 1) *
    ∫ τ in Ioi (0 : ℝ), τ ^ (q + k + 1 - 1) * Real.exp (-((q + 3 / 5) * τ)), fun δ hδ => ?_⟩
  rw [sec, ← v1, ← integral_sub (sec_dom k hq hδ.1.le) i1, ← Real.norm_eq_abs, mul_assoc,
    mul_comm (∫ τ in Ioi (0 : ℝ), _), ← mul_assoc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ : 0 < τ := hτ
  have hE := Real.exp_pos (-τ)
  have e1 : ga δ τ = τ * Real.exp (-τ) * (1 - δ / Real.exp (-τ)) := by unfold ga; field_simp
  have e2 : τ ^ (q + k + 1 - 1) * Real.exp (-((q + 1) * τ)) =
      wt k τ * (τ * Real.exp (-τ)) ^ q := by
    rw [Real.mul_rpow hτ.le hE.le, ← Real.exp_mul, wt, add_sub_cancel_right,
      Real.rpow_add hτ, Real.rpow_natCast, show -((q + 1) * τ) = -τ + -τ * q by ring,
      Real.exp_add]
    ring
  have e3 : Real.exp (-((q + 3 / 5) * τ)) =
      Real.exp (-((q + 1) * τ)) / Real.exp (-τ) ^ (2 / 5 : ℝ) := by
    rw [← Real.exp_mul, ← Real.exp_sub]; ring_nf
  have h1 : 0 ≤ wt k τ * (τ * Real.exp (-τ)) ^ q := mul_nonneg (wt_nonneg k hτ) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pw_sub_one_le hq (div_nonneg hδ.1.le hE.le)) h1
  rw [← abs_of_nonneg h1, ← abs_mul, abs_of_nonneg h1, Real.div_rpow hδ.1.le hE.le] at h2
  rw [Real.norm_eq_abs, e1, pw_mul (by positivity), e2, e3]
  refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
  · congr 1; ring
  · rw [← e2]; ring

/-! ### The constants -/

theorem bet_neg (n : ℕ) : bet n (-(1 / 2)) =
    n.factorial * Real.pi / (2 ^ (n + 1) * Real.Gamma ((n : ℝ) / 2 + 1) ^ 2) := by
  have h1 := dupl n
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [bet, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num,
    show ((n : ℝ) + 1) / 2 + 1 / 2 = (n : ℝ) / 2 + 1 by ring, Real.Gamma_one_half_eq,
    eq_div_of_mul_eq h2.ne' h1]
  rw [show ∀ a b s g : ℝ, a * b * s / g * s / g / 2 = a * b * (s * s) / (2 * g ^ 2) by
    intros; ring, h3]
  field_simp
  ring

theorem se_eq (n : ℕ) : se (n + 2) = n / (6 * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
    (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) := by
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have h4 : (2 : ℝ) / ((n + 2 : ℕ) : ℝ) = 1 / ((n : ℝ) / 2 + 1) := by
    push_cast; field_simp
  have h5 : (0 : ℝ) < 1 / ((n : ℝ) / 2 + 1) := by positivity
  rw [se, h3, h4, Real.rpow_add_one h5.ne' ((n : ℝ) / 2 + 1),
    Real.Gamma_add_one (s := (n : ℝ) / 2 + 1) (by positivity)]
  push_cast
  field_simp
  ring

/-- The limit of the moments of `Ξ`. -/
theorem const_second (n : ℕ) : 2 / (n.factorial : ℝ) * (1 / (2 * Real.pi) * (bet n (-(1 / 2)) *
    ((1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) / 3 -
      (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1 + 1) * Real.Gamma ((n : ℝ) / 2 + 1 + 1) / 6))) =
    1 / (3 * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
      (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) := by
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h5 : (0 : ℝ) < 1 / ((n : ℝ) / 2 + 1) := by positivity
  have h6 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h7 := Real.pi_pos
  rw [bet_neg, Real.rpow_add_one h5.ne' ((n : ℝ) / 2 + 1),
    Real.Gamma_add_one (s := (n : ℝ) / 2 + 1) (by positivity)]
  field_simp
  ring

theorem ar_zero (n : ℕ) : ar n 0 =
    (1 / ((n : ℝ) / 2 + 2)) ^ ((n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) := by
  rw [ar, ← (gam (a := (n : ℝ) / 2 + 1) (r := (n : ℝ) / 2 + 2) (by positivity)
    (by positivity)).2]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  rw [sub_zero, max_eq_right (Real.exp_pos _).le, ← Real.exp_mul, add_sub_cancel_right]
  ring_nf

/-- The moments of the area without shift. -/
theorem moment_zero (m : ℕ) : ∫ L in (0 : ℝ)..1, L ^ m * aa 0 (L ^ 2) =
    m.factorial / (2 ^ (m + 3) * Real.Gamma ((m : ℝ) / 2 + 2)) *
      (1 / ((m : ℝ) / 2 + 2)) ^ ((m : ℝ) / 2 + 2) := by
  have h1 := const_area m
  have h2 : 0 < Real.Gamma ((m : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have h5 : (0 : ℝ) < 1 / ((m : ℝ) / 2 + 2) := by positivity
  have h6 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h8 : 1 / (3 * Real.pi) * (bet m (3 / 2) * Real.Gamma ((m : ℝ) / 2 + 1)) =
      m.factorial / 2 * (1 / (((m : ℝ) / 2 + 2) * 2 ^ (m + 2) *
        Real.Gamma ((m : ℝ) / 2 + 2))) := by
    rw [← h1]; field_simp
  rw [moment m le_rfl, ar_zero, show ∀ a b x g : ℝ, a * (b * (x * g)) = a * (b * g) * x by
    intros; ring, h8, show (1 / ((m : ℝ) / 2 + 2)) ^ ((m : ℝ) / 2 + 2) =
      (1 / ((m : ℝ) / 2 + 2)) ^ ((m : ℝ) / 2 + 1) * (1 / ((m : ℝ) / 2 + 2)) by
    rw [← Real.rpow_add_one h5.ne']; ring_nf]
  field_simp
  ring

/-- The area in the channel `λ = 0`. -/
theorem aa_zero_zero : aa 0 0 = 1 / (3 * Real.pi) * ((2 / 3) ^ (1 / 2 : ℝ) * √Real.pi) := by
  rw [aa_half le_rfl le_rfl, ← Real.Gamma_one_half_eq, show (2 / 3 : ℝ) = 1 / (3 / 2) by norm_num,
    ← (gam (a := 1 / 2) (r := 3 / 2) (by norm_num) (by norm_num)).2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hτ : 0 < τ := hτ
  simp only [ga]
  rw [sub_zero, sub_zero, max_eq_right (by positivity), Real.mul_rpow hτ.le (Real.exp_pos _).le,
    ← Real.exp_mul, show (1 / 2 - 1 : ℝ) = 3 / 2 - (2 : ℕ) by norm_num,
    Real.rpow_sub_natCast hτ.ne']
  ring_nf

/-- **The coefficient of `s^{-2}`**: the limit of the moments of `Ξ` is the expected coefficient
plus the end point term of the Euler-Maclaurin formula. -/
theorem const_total (n : ℕ) : 1 / (3 * 2 ^ (n + 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
      (1 / ((n : ℝ) / 2 + 1)) ^ ((n : ℝ) / 2 + 1) =
    se (n + 2) + if n + 2 = 2 then 1 / 12 else if n + 2 = 3 then aa 0 0 / 12 else
      -(2 * mc (n + 2) / n.factorial * ∫ L in (0 : ℝ)..1, L ^ (n + 2 - 4) * aa 0 (L ^ 2)) := by
  rw [se_eq]
  match n with
  | 0 => norm_num
  | 1 =>
    have h1 : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = 1 / 2 * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Nat.cast_one, Real.Gamma_one_half_eq]
    have h2 : (1 / (((1 : ℕ) : ℝ) / 2 + 1)) ^ (((1 : ℕ) : ℝ) / 2 + 1) =
        2 / 3 * (2 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add_one (by norm_num), Nat.cast_one]
      norm_num
      ring
    have h3 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have h4 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, h1, h2, aa_zero_zero]
    nth_rw 3 [← h3]
    push_cast
    field_simp
    ring
  | m + 2 =>
    have h0 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) / 2 + 2 := by push_cast; ring
    have h2 : 0 < Real.Gamma ((m : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
    have h6 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + 2 + 2 - 4 = m by omega,
      moment_zero, h0, mc, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end NextOrder.Fourth.G7

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G7

/-- S4.  The coefficient of `s^{-2}`. -/
theorem moment_second (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
    |2 / (d - 2).factorial *
        (∫ L in {L : ℝ | 0 < L ∧ δ < kmax (L ^ 2)}, L ^ (d - 2) * xi δ (L ^ 2)) -
      (se d + if d = 2 then 1 / 12 else if d = 3 then aa 0 0 / 12 else
        -(2 * mc d / (d - 2).factorial * ∫ L in (0 : ℝ)..1, L ^ (d - 4) * aa 0 (L ^ 2)))|
      ≤ C * δ ^ (2 / 5 : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hq : 0 ≤ (n : ℝ) / 2 := by positivity
  obtain ⟨C₀, h0⟩ := sec_expand 0 hq
  obtain ⟨C₁, h1⟩ := sec_expand 1 hq
  set k : ℝ := 2 / (n.factorial : ℝ) * (1 / (2 * Real.pi) * bet n (-(1 / 2))) with hk
  refine ⟨|k| * (C₀ / 3 + C₁ / 6), fun δ hδ => ?_⟩
  have a0 := abs_le.1 (h0 δ hδ)
  have a1 := abs_le.1 (h1 δ hδ)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at a0 a1
  have h2 := moment_xi n hδ.1.le (by linarith [hδ.2] : δ < 2)
  unfold dom at h2
  rw [Nat.add_sub_cancel, ← const_total, ← const_second, h2]
  rw [show ∀ a b c x y : ℝ, a * (b * (c * x)) - a * (b * (c * y)) = a * (b * c) * (x - y) by
    intros; ring, ← hk, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg k) <;> linarith

end NextOrder.Fourth.Gauss

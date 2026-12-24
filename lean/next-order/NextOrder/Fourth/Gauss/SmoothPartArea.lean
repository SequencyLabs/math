module

public import NextOrder.Fourth.Gauss.SmoothPartTools
public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3
public import NextOrder.Fourth.Stub.G6

/-!
# The main term of the Riesz mean: the sum of the areas (node B of Theorem G)

`s^{1-d} ∑_l m_l A_δ(L_l²)` is `2/(d-2)! ∫ L^{d-2} A_δ(L²)` plus the end point term `endc d / s²`,
up to `O(s^{-51/20})`.  Euler-Maclaurin; integers for even `d`, half-integers for odd `d`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G8

/-- The end point term of the Euler-Maclaurin formula for `∑ m_l A(L_l²)`. -/
noncomputable def endc (d : ℕ) : ℝ :=
  if d = 2 then 1 / 12 else if d = 3 then aa 0 0 / 12 else
    -(2 * mc d / (d - 2).factorial * ∫ L in (0 : ℝ)..1, L ^ (d - 4) * aa 0 (L ^ 2))

/-! ### The shift tends to zero in the area -/

theorem act_bound : ∃ C ≥ 0, ∀ κ ∈ Ioc (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
    |act κ lam| ≤ C * κ ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, K, H⟩ := per_bound 0 0 1 le_rfl
  obtain ⟨C', hC', H'⟩ := log_pow_le K (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨|C| * (C' * (3 * Real.exp 1) ^ (1 / 2 : ℝ)) + 1, by positivity, fun κ hκ lam hl => ?_⟩
  have hs : 0 < κ + lam := by linarith [hκ.1, hl.1]
  have h1 := H κ lam hκ.1.le (by linarith [hκ.2]) hl.1 hl.2 hs
  have e1 : min (((0 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) / 2) 0 = 0 := by norm_num
  rw [e1, Real.rpow_zero, mul_one] at h1
  have h2 : 1 + Real.log (3 / (κ + lam)) ≤ Real.log (3 * Real.exp 1 / κ) := by
    have : Real.log (3 * Real.exp 1 / κ) = 1 + Real.log (3 / κ) := by
      rw [show 3 * Real.exp 1 / κ = Real.exp 1 * (3 / κ) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (by have := hκ.1; positivity), Real.log_exp]
    rw [this]
    have := hκ.1
    gcongr
    linarith [hl.1]
  have h3 : 0 ≤ 1 + Real.log (3 / (κ + lam)) := by
    have : 0 ≤ Real.log (3 / (κ + lam)) := Real.log_nonneg (by
      rw [le_div_iff₀ hs]; linarith [hκ.2, hl.2])
    linarith
  have h4 : 1 ≤ 3 * Real.exp 1 / κ := by
    rw [le_div_iff₀ hκ.1]; linarith [hκ.2, Real.add_one_le_exp (1 : ℝ)]
  have h5 : (1 + Real.log (3 / (κ + lam))) ^ K ≤
      C' * (3 * Real.exp 1) ^ (1 / 2 : ℝ) * κ ^ (-(1 / 2) : ℝ) := by
    calc _ ≤ Real.log (3 * Real.exp 1 / κ) ^ K := by gcongr
      _ ≤ _ := H' _ h4
      _ = _ := by
        rw [Real.div_rpow (by positivity) hκ.1.le, Real.rpow_neg hκ.1.le]; ring
  have h6 : 1 ≤ κ ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ.1 hκ.2 (by norm_num)
  have h7 : √lam / 2 ≤ 1 := by
    have : √lam ≤ 1 := Real.sqrt_le_one.2 hl.2
    linarith
  rw [act_eq]
  have h8 : |per κ lam (mono 0 0 1 κ lam)| ≤
      |C| * (C' * (3 * Real.exp 1) ^ (1 / 2 : ℝ) * κ ^ (-(1 / 2) : ℝ)) :=
    h1.trans (mul_le_mul (le_abs_self C) h5 (by positivity) (abs_nonneg _))
  calc |-per κ lam (mono 0 0 1 κ lam) - √lam / 2|
      ≤ |-per κ lam (mono 0 0 1 κ lam)| + |√lam / 2| := abs_sub _ _
    _ ≤ |C| * (C' * (3 * Real.exp 1) ^ (1 / 2 : ℝ) * κ ^ (-(1 / 2) : ℝ)) + 1 := by
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ √lam / 2)]; gcongr
    _ ≤ _ := by rw [add_mul, one_mul]; linarith

theorem continuousOn_act {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun κ => act κ lam) (Ioc 0 1) := by
  have h := (per_cont 0 0 1).comp (f := fun κ : ℝ => (κ, lam)) (s := Ioc 0 1)
    (by fun_prop) fun κ hκ =>
      ⟨hκ.1.le, by linarith [hκ.2], hl.1, hl.2, by linarith [hκ.1, hl.1]⟩
  have h2 : ContinuousOn (fun κ => -per κ lam (mono 0 0 1 κ lam) - √lam / 2) (Ioc 0 1) :=
    h.neg.sub continuousOn_const
  exact h2.congr fun κ _ => act_eq κ lam

theorem act_integral {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) :
    ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun κ => act κ lam) volume 0 b := by
  obtain ⟨C, hC, H⟩ := act_bound
  intro b hb
  have i1 : IntervalIntegrable (fun κ : ℝ => C * κ ^ (-(1 / 2) : ℝ)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C
  refine i1.mono_fun' ?_ ?_
  · rw [uIoc_of_le hb.1]
    exact ((continuousOn_act hl).mono (Ioc_subset_Ioc_right hb.2)).aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hb.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
    exact H κ ⟨hκ.1, hκ.2.trans hb.2⟩ lam hl

/-- `A_δ → A_0`, uniformly in the angular momentum. -/
theorem aa_diff : ∃ C ≥ 0, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ lam ∈ Icc (0 : ℝ) 1,
    |aa 0 lam - aa δ lam| ≤ C * δ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, H⟩ := act_bound
  refine ⟨2 * C, by positivity, fun δ hδ lam hl => ?_⟩
  have key (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      |∫ κ in (0 : ℝ)..b, act κ lam| ≤ 2 * C * b ^ (1 / 2 : ℝ) := by
    have i1 : IntervalIntegrable (fun κ : ℝ => C * κ ^ (-(1 / 2) : ℝ)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C
    have := intervalIntegral.norm_integral_le_of_norm_le hb.1 (f := fun κ => act κ lam)
      (Eventually.of_forall fun κ hκ => H κ ⟨hκ.1, hκ.2.trans hb.2⟩ lam hl) i1
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hk0 := kmax_nonneg hl.1
  have hk1 := kmax_le_one hl.1
  unfold aa
  rw [max_eq_right hk0]
  rcases le_total δ (kmax lam) with h | h
  · have i1 := act_integral hl _ ⟨hδ.1.le, h.trans hk1⟩
    have i2 := act_integral hl _ ⟨hk0, hk1⟩
    rw [max_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals i1 (i1.symm.trans i2),
      add_sub_cancel_right]
    exact key δ ⟨hδ.1.le, h.trans hk1⟩
  · rw [max_eq_left h, intervalIntegral.integral_same, sub_zero]
    refine (key _ ⟨hk0, hk1⟩).trans ?_
    gcongr

/-! ### Data of the area function -/

/-- The data of `aa_smooth` for `δ = s^{-8/5}`, with bounds also for the function and its first
derivative. -/
theorem area_data : ∃ C ≥ 0, ∃ K : ℕ, ∀ s : ℝ, 3 ≤ s → ∃ x₀ ∈ Ioo (0 : ℝ) 1,
    ∃ A₁ A₂ A₃ : ℝ → ℝ, (∀ L ≥ x₀, aa (del s) (L ^ 2) = 0) ∧
    ContinuousOn (fun L => aa (del s) (L ^ 2)) (Icc 0 x₀) ∧ ContinuousOn A₁ (Icc 0 x₀) ∧
    A₁ 0 = -(1 - del s) / 2 ∧ A₁ x₀ = 0 ∧
    (∀ L ∈ Icc 0 x₀, |aa (del s) (L ^ 2)| ≤ C * Real.log s ^ K ∧ |A₁ L| ≤ C * Real.log s ^ K) ∧
    ∀ L ∈ Ioo 0 x₀, HasDerivAt (fun L => aa (del s) (L ^ 2)) (A₁ L) L ∧ HasDerivAt A₁ (A₂ L) L ∧
      HasDerivAt A₂ (A₃ L) L ∧ |A₂ L| ≤ C * Real.log s ^ K ∧ |A₃ L| ≤ C * Real.log s ^ K := by
  obtain ⟨C, K, H⟩ := aa_smooth
  refine ⟨|C| * (8 / 5) ^ K, by positivity, K, fun s hs => ?_⟩
  obtain ⟨x₀, hx, A₁, A₂, A₃, h0, -, c0, c1, a0, a1, h⟩ := H _ (del_mem hs)
  have hx0 : 0 < x₀ := by linarith [hx.1]
  have hl := one_le_log hs
  set V := |C| * (8 / 5) ^ K * Real.log s ^ K with hV
  have hV0 : 0 ≤ V := by positivity
  have hC : C * Real.log (1 / del s) ^ K ≤ V := by
    rw [log_del hs, mul_pow, hV, mul_assoc]
    gcongr
    exact le_abs_self C
  have hI : x₀ ∈ Icc 0 x₀ := ⟨hx0.le, le_rfl⟩
  have b1 : ∀ L ∈ Icc 0 x₀, |A₁ L| ≤ V := fun L hL => by
    have := lip_of_deriv c1 (fun x hx => (h x hx).2.1) (fun x hx => (h x hx).2.2.2.1.trans hC)
      L hL x₀ hI
    rw [a1, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith [hL.2] : 0 ≤ x₀ - L)] at this
    refine this.trans ?_
    calc _ ≤ V * 1 := by gcongr; linarith [hL.1, hx.2]
      _ = V := mul_one V
  have b0 : ∀ L ∈ Icc 0 x₀, |aa (del s) (L ^ 2)| ≤ V := fun L hL => by
    have := lip_of_deriv c0 (fun x hx => (h x hx).1) (fun x hx => b1 x ⟨hx.1.le, hx.2.le⟩)
      L hL x₀ hI
    rw [h0 x₀ le_rfl, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith [hL.2] : 0 ≤ x₀ - L)]
      at this
    refine this.trans ?_
    calc _ ≤ V * 1 := by gcongr; linarith [hL.1, hx.2]
      _ = V := mul_one V
  exact ⟨x₀, ⟨hx0, hx.2⟩, A₁, A₂, A₃, h0, c0, c1, a0, a1, fun L hL => ⟨b0 L hL, b1 L hL⟩,
    fun L hL => ⟨(h L hL).1, (h L hL).2.1, (h L hL).2.2.1, (h L hL).2.2.2.1.trans hC,
      (h L hL).2.2.2.2.trans hC⟩⟩

theorem continuousOn_aa {s : ℝ} (hs : 3 ≤ s) :
    ContinuousOn (fun L => aa (del s) (L ^ 2)) (Icc 0 1) := by
  obtain ⟨C, _, K, H⟩ := area_data
  obtain ⟨x₀, hx, -, -, -, h0, c0, -⟩ := H s hs
  have h1 : ContinuousOn (fun L => aa (del s) (L ^ 2)) (Icc x₀ 1) :=
    continuousOn_const.congr fun L hL => h0 L hL.1
  have := c0.union_of_isClosed h1 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc hx.1.le hx.2.le] at this

theorem continuousOn_aa_zero : ContinuousOn (fun L => aa 0 (L ^ 2)) (Icc 0 1) := by
  obtain ⟨C, hC, H⟩ := aa_diff
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  have ht : Tendsto (fun s : ℝ => C * s ^ (-(4 / 5) : ℝ)) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨s, h1, h2⟩ := ((ht.eventually_lt_const hε).and (eventually_ge_atTop 3)).exists
  refine ⟨_, continuousOn_aa h2, fun L hL => hu ?_⟩
  have h3 := H _ (del_mem h2) (L ^ 2) ⟨sq_nonneg L, pow_le_one₀ hL.1 hL.2⟩
  rw [del_rpow h2] at h3
  refine lt_of_le_of_lt h3 (lt_of_le_of_lt (le_of_eq ?_) h1)
  norm_num

/-! ### The sum of the areas -/

/-- The error of the Euler-Maclaurin formula is small enough. -/
theorem absorb (K : ℕ) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    Real.log s ^ K * s⁻¹ ^ 3 ≤ C * s ^ (-(51 / 20) : ℝ) := by
  obtain ⟨C, hC, H⟩ := log_mul_rpow_le K (by norm_num : (-3 : ℝ) < -(51 / 20))
  refine ⟨C, hC, fun s hs => ?_⟩
  have := H s (by linarith)
  rwa [Real.rpow_neg (by linarith), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    ← inv_pow] at this

theorem absorb_del {s : ℝ} (hs : 3 ≤ s) :
    s⁻¹ ^ 2 * del s ^ (1 / 2 : ℝ) ≤ s ^ (-(51 / 20) : ℝ) := by
  have h : s⁻¹ ^ 2 = s ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by linarith), inv_pow]; norm_cast
  rw [h, del_rpow hs, ← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- The sum of the areas, `d = 2` (integers; `l = 0` has the weight `1`). -/
theorem area_sum_two : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    |s⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult 2 l * aa (del s) ((nuu 2 l / s) ^ 2)) -
      (2 * (∫ L in (0 : ℝ)..1, aa (del s) (L ^ 2)) + 1 / 12 * s⁻¹ ^ 2)| ≤
        C * s ^ (-(51 / 20) : ℝ) := by
  obtain ⟨C, hC, K, H⟩ := area_data
  obtain ⟨C', hC', H'⟩ := absorb K
  refine ⟨4 * C * C' + 1, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hh : 0 < s⁻¹ := by positivity
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨x₀, hx, A₁, A₂, A₃, h0, c0, c1, a0, a1, hb, h⟩ := H s hs
  have E := (euler_mac hx.1 c0 c1 (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1)
    (fun x hx => (h x hx).2.2.1) (fun x hx => (h x hx).2.2.2) (h0 x₀ le_rfl) a1 h0 hh hh1).2
  set V := C * Real.log s ^ K with hV
  have hl := one_le_log hs
  have hV0 : 0 ≤ V := by positivity
  rw [integral_cut hx.1.le hx.2.le c0 h0]
  obtain ⟨N, hN⟩ : ∃ N, ⌈s⌉₊ = N + 1 :=
    ⟨⌈s⌉₊ - 1, by have := Nat.ceil_pos.2 hs0; omega⟩
  have hNs : s ≤ N + 1 := by
    have := Nat.le_ceil s
    rw [hN] at this
    exact_mod_cast this
  have e1 : ∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult 2 l * aa (del s) ((nuu 2 l / s) ^ 2) =
      2 * (∑ n ∈ Finset.range ⌈x₀ / s⁻¹⌉₊, aa (del s) ((s⁻¹ * (n + 1)) ^ 2)) +
        aa (del s) 0 := by
    rw [hN, Finset.sum_range_succ', sum_range_eq (N := N) (fun n hn => h0 _ ?_)
      (fun n hn => h0 _ ?_), Finset.mul_sum]
    · congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [mult_two _ (by omega)]
        congr 3
        unfold nuu; push_cast; field_simp; ring
      · simp [Gauss.mult, nuu]
    · have : x₀ / s⁻¹ ≤ n := Nat.ceil_le.1 hn
      rw [div_le_iff₀ hh] at this
      linarith
    · have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : s⁻¹ * s ≤ s⁻¹ * (n + 1) := by gcongr; linarith
      rw [inv_mul_cancel₀ hs0.ne'] at h3
      linarith [hx.2]
  rw [e1]
  set S := ∑ n ∈ Finset.range ⌈x₀ / s⁻¹⌉₊, aa (del s) ((s⁻¹ * (n + 1)) ^ 2) with hS
  set I := ∫ x in (0 : ℝ)..x₀, aa (del s) (x ^ 2) with hI
  rw [a0, show ((0 : ℝ) ^ 2) = 0 by norm_num] at E
  have e2 : s⁻¹ * (2 * S + aa (del s) 0) - (2 * I + 1 / 12 * s⁻¹ ^ 2) =
      2 * (s⁻¹ * S - (I - s⁻¹ / 2 * aa (del s) 0 - s⁻¹ ^ 2 / 12 * (-(1 - del s) / 2))) -
        s⁻¹ ^ 2 * del s / 12 := by ring
  have hd := del_le_inv hs
  have hd0 := del_pos hs
  have hV3 : V * s⁻¹ ^ 3 ≤ C * (C' * s ^ (-(51 / 20) : ℝ)) := by
    rw [hV, mul_assoc]; exact mul_le_mul_of_nonneg_left (H' s hs) hC
  have h3 : s⁻¹ ^ 3 ≤ s ^ (-(51 / 20) : ℝ) := by
    have : s⁻¹ ^ 3 = s ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hs0.le, inv_pow]; norm_cast
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h4 : (1 + x₀) * V * s⁻¹ ^ 3 ≤ 2 * (V * s⁻¹ ^ 3) := by
    rw [mul_assoc]; gcongr; linarith [hx.2]
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2 * del s / 12)]
  have h5 : s⁻¹ ^ 2 * del s / 12 ≤ s⁻¹ ^ 3 := by
    have : s⁻¹ ^ 2 * del s ≤ s⁻¹ ^ 2 * s⁻¹ := by gcongr
    have h6 : 0 ≤ s⁻¹ ^ 2 * del s := by positivity
    nlinarith
  calc _ ≤ 2 * (2 * (V * s⁻¹ ^ 3)) + s⁻¹ ^ 3 := by
        have := E.trans h4
        gcongr
    _ ≤ 2 * (2 * (C * (C' * s ^ (-(51 / 20) : ℝ)))) + s ^ (-(51 / 20) : ℝ) := by gcongr
    _ = _ := by ring

/-- The sum of the areas, `d = 3` (half-integers). -/
theorem area_sum_three : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    |(s ^ 2)⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult 3 l * aa (del s) ((nuu 3 l / s) ^ 2)) -
      (2 * (∫ L in (0 : ℝ)..1, L * aa (del s) (L ^ 2)) + aa 0 0 / 12 * s⁻¹ ^ 2)| ≤
        C * s ^ (-(51 / 20) : ℝ) := by
  obtain ⟨C, hC, K, H⟩ := area_data
  obtain ⟨C', hC', H'⟩ := absorb K
  obtain ⟨C₂, hC₂, H₂⟩ := aa_diff
  refine ⟨256 * C * C' + C₂, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨x₀, hx, A₁, A₂, A₃, h0, c0, c1, a0, a1, hb, h⟩ := H s hs
  set V := C * Real.log s ^ K with hV
  have hl := one_le_log hs
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨g₁, g₂, g₃, hg, d0, d1, -, hd⟩ := prod_data hx.2.le 1 c0 c1 hb h
  have E := em_grid (d := 3) le_rfl hx.1 hx.2.le d0 d1 (fun x hx => (hd x hx).1)
    (fun x hx => (hd x hx).2.1) (fun x hx => (hd x hx).2.2.1)
    (V := 8 * ((1 : ℕ) + 1) ^ 3 * V) (W := 0) (by positivity)
    (fun x hx => (hd x hx).2.2.2.2) (by simp [h0 x₀ le_rfl]) (by simp [hg, h0 x₀ le_rfl, a1])
    (fun x hx => by simp [h0 x hx]) (by norm_num) le_rfl (by norm_num) (by linarith : 1 ≤ s)
  rw [ite_eq_left rfl, hg] at E
  have ec : ∫ L in (0 : ℝ)..1, L * aa (del s) (L ^ 2) =
      ∫ L in (0 : ℝ)..x₀, L ^ 1 * aa (del s) (L ^ 2) := by
    rw [← integral_cut hx.1.le hx.2.le d0 fun x hx => by simp [h0 x hx]]
    simp only [pow_one]
  have e1 : (s ^ 2)⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
      Gauss.mult 3 l * aa (del s) ((nuu 3 l / s) ^ 2)) =
      2 * (s⁻¹ * ∑ l ∈ Finset.range ⌈s⌉₊, (nuu 3 l / s) ^ 1 * aa (del s) ((nuu 3 l / s) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mult_three]; field_simp
  rw [ec, e1]
  set S := ∑ l ∈ Finset.range ⌈s⌉₊, (nuu 3 l / s) ^ 1 * aa (del s) ((nuu 3 l / s) ^ 2) with hS
  set I := ∫ L in (0 : ℝ)..x₀, L ^ 1 * aa (del s) (L ^ 2) with hI
  have h2 := H₂ _ (del_mem hs) 0 ⟨le_rfl, zero_le_one⟩
  norm_num at E
  have e2 : 2 * (s⁻¹ * S) - (2 * I + aa 0 0 / 12 * s⁻¹ ^ 2) =
      2 * (s⁻¹ * S - (I + (s ^ 2)⁻¹ / 24 * aa (del s) 0)) -
        s⁻¹ ^ 2 * (aa 0 0 - aa (del s) 0) / 12 := by rw [inv_pow]; ring
  have hV3 : V * (s ^ 3)⁻¹ ≤ C * (C' * s ^ (-(51 / 20) : ℝ)) := by
    rw [hV, mul_assoc, ← inv_pow]; exact mul_le_mul_of_nonneg_left (H' s hs) hC
  have h5 : |s⁻¹ ^ 2 * (aa 0 0 - aa (del s) 0) / 12| ≤ C₂ * s ^ (-(51 / 20) : ℝ) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2)]
    have h6 : s⁻¹ ^ 2 * |aa 0 0 - aa (del s) 0| ≤ C₂ * (s⁻¹ ^ 2 * del s ^ (1 / 2 : ℝ)) := by
      calc _ ≤ s⁻¹ ^ 2 * (C₂ * del s ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    have h7 : C₂ * (s⁻¹ ^ 2 * del s ^ (1 / 2 : ℝ)) ≤ C₂ * s ^ (-(51 / 20) : ℝ) := by
      gcongr; exact absorb_del hs
    have h8 : 0 ≤ s⁻¹ ^ 2 * |aa 0 0 - aa (del s) 0| := by positivity
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc _ ≤ 2 * (2 * (64 * V) * (s ^ 3)⁻¹) + C₂ * s ^ (-(51 / 20) : ℝ) := by gcongr
    _ = 256 * (V * (s ^ 3)⁻¹) + C₂ * s ^ (-(51 / 20) : ℝ) := by ring
    _ ≤ 256 * (C * (C' * s ^ (-(51 / 20) : ℝ))) + C₂ * s ^ (-(51 / 20) : ℝ) := by gcongr
    _ = _ := by ring

/-- The sum of the areas, `d = n + 4`. -/
theorem area_sum_ge (n : ℕ) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    |(s ^ (n + 3))⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
        Gauss.mult (n + 4) l * aa (del s) ((nuu (n + 4) l / s) ^ 2)) -
      (2 / (n + 2).factorial * (∫ L in (0 : ℝ)..1, L ^ (n + 2) * aa (del s) (L ^ 2)) +
        -(2 * mc (n + 4) / (n + 2).factorial * ∫ L in (0 : ℝ)..1, L ^ n * aa 0 (L ^ 2)) *
          s⁻¹ ^ 2)| ≤ C * s ^ (-(51 / 20) : ℝ) := by
  obtain ⟨C, hC, K, H⟩ := area_data
  obtain ⟨C', hC', H'⟩ := absorb K
  obtain ⟨C₂, hC₂, H₂⟩ := aa_diff
  obtain ⟨C₃, H₃⟩ := mult_expand (n + 4) (by omega)
  obtain ⟨C₄, hC₄, H₄⟩ := sum_zpow (d := n + 4) (by omega) (e := ((n + 4 : ℕ) : ℤ) - 6) (n := n)
    (by push_cast; ring)
  set c : ℝ := 2 / (n + 2).factorial with hc
  set m : ℝ := mc (n + 4) with hm
  set k₁ : ℝ := 2 * (8 * ((n + 2 : ℕ) + 1) ^ 3) + (n + 4 : ℕ) ^ 3 with hk₁
  set k₂ : ℝ := (((n : ℝ) + 2) / 2 + 3) * (8 * (n + 1) ^ 3) with hk₂
  have hc0 : 0 ≤ c := by positivity
  have hk1 : 0 ≤ k₁ := by positivity
  have hk2 : 0 ≤ k₂ := by positivity
  refine ⟨(c * k₁ + c * |m| * k₂ + |C₃| * C₄) * (C * C') + c * |m| * C₂, by positivity,
    fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hh : 0 < s⁻¹ := by positivity
  obtain ⟨x₀, hx, A₁, A₂, A₃, h0, c0, c1, a0, a1, hb, h⟩ := H s hs
  set V := C * Real.log s ^ K with hV
  have hl := one_le_log hs
  have hV0 : 0 ≤ V := by positivity
  have hA (x : ℝ) (hx' : 0 ≤ x) : |aa (del s) (x ^ 2)| ≤ V := by
    rcases le_total x x₀ with h1 | h1
    · exact (hb x ⟨hx', h1⟩).1
    · rw [h0 x h1, abs_zero]; exact hV0
  have hν (l : ℕ) : 0 ≤ nuu (n + 4) l := nuu_nonneg (by omega) l
  have hν' (l : ℕ) : nuu (n + 4) l = l + ((n : ℝ) + 2) / 2 := by unfold nuu; push_cast; ring
  -- the main sum
  have T₁ : |s⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
      (nuu (n + 4) l / s) ^ (n + 2) * aa (del s) ((nuu (n + 4) l / s) ^ 2)) -
      ∫ L in (0 : ℝ)..1, L ^ (n + 2) * aa (del s) (L ^ 2)| ≤ k₁ * V * s⁻¹ ^ 3 := by
    obtain ⟨g₁, g₂, g₃, hg, d0, d1, -, hd⟩ := prod_data hx.2.le (n + 2) c0 c1 hb h
    have E := em_grid (d := n + 4) (by omega) hx.1 hx.2.le d0 d1 (fun x hx => (hd x hx).1)
      (fun x hx => (hd x hx).2.1) (fun x hx => (hd x hx).2.2.1)
      (V := 8 * ((n + 2 : ℕ) + 1) ^ 3 * V) (W := V) (by positivity)
      (fun x hx => (hd x hx).2.2.2.2) (by simp [h0 x₀ le_rfl]) (by simp [hg, h0 x₀ le_rfl, a1])
      (fun x hx => by simp [h0 x hx]) (fun _ => by simp [hg]) hV0 (fun _ x hx' => ?_) hs1
    · rw [ite_eq_right (by omega), add_zero] at E
      rw [integral_cut hx.1.le hx.2.le d0 fun x hx => by simp [h0 x hx]]
      refine E.trans (le_of_eq ?_)
      rw [hk₁]; ring
    · rcases le_total x x₀ with h1 | h1
      · rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul (hA x hx') (pow_le_pow_of_le_one hx' (h1.trans hx.2.le) (by omega))
          (by positivity) hV0
      · rw [h0 x h1, mul_zero, abs_zero]; positivity
  -- the second term of the multiplicity
  have T₂ : |s⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
      (nuu (n + 4) l / s) ^ n * aa (del s) ((nuu (n + 4) l / s) ^ 2)) -
      ∫ L in (0 : ℝ)..1, L ^ n * aa (del s) (L ^ 2)| ≤ k₂ * V * s⁻¹ := by
    obtain ⟨g₁, g₂, g₃, hg, d0, d1, d2, hd⟩ := prod_data hx.2.le n c0 c1 hb h
    have hN1 : 1 ≤ s⁻¹ * (⌈s⌉₊ : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hs0, one_mul]; exact Nat.le_ceil s
    have hN2 : s⁻¹ * (⌈s⌉₊ : ℝ) ≤ 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hs0]; exact ceil_le_two_mul hs1
    have E := riemann (M := 8 * ((n : ℝ) + 1) ^ 3 * V) (h := s⁻¹) (a := ((n : ℝ) + 2) / 2)
      (by positivity) hh (by positivity) hx.1.le d2
      (lip_of_deriv d0 (fun x hx => (hd x hx).1) fun x hx => (hd x hx).2.2.2.1) ⌈s⌉₊
      (by
        have : 0 ≤ s⁻¹ * (((n : ℝ) + 2) / 2) := by positivity
        rw [mul_add]; linarith [hx.2])
    rw [Finset.sum_filter] at E
    rw [integral_cut hx.1.le hx.2.le d0 fun x hx => by simp [h0 x hx]]
    have e1 : ∑ l ∈ Finset.range ⌈s⌉₊,
        (nuu (n + 4) l / s) ^ n * aa (del s) ((nuu (n + 4) l / s) ^ 2) =
        ∑ l ∈ Finset.range ⌈s⌉₊, if s⁻¹ * ((l : ℝ) + ((n : ℝ) + 2) / 2) < x₀ then
          (s⁻¹ * (l + ((n : ℝ) + 2) / 2)) ^ n *
            aa (del s) ((s⁻¹ * (l + ((n : ℝ) + 2) / 2)) ^ 2) else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hν', div_eq_inv_mul]
      split_ifs with h1
      · rfl
      · rw [h0 _ (not_lt.1 h1), mul_zero]
    rw [e1]
    refine E.trans ?_
    rw [hk₂]
    calc _ ≤ (((n : ℝ) + 2) / 2 + 1 + 2) * (8 * ((n : ℝ) + 1) ^ 3 * V) * s⁻¹ := by gcongr
      _ = _ := by ring
  have T₂' : |(∫ L in (0 : ℝ)..1, L ^ n * aa 0 (L ^ 2)) -
      ∫ L in (0 : ℝ)..1, L ^ n * aa (del s) (L ^ 2)| ≤ C₂ * del s ^ (1 / 2 : ℝ) := by
    have cp : ContinuousOn (fun L : ℝ => L ^ n) (Icc 0 1) := by fun_prop
    rw [← intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact cp.mul continuousOn_aa_zero))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact cp.mul (continuousOn_aa hs)))]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun L => L ^ n * aa 0 (L ^ 2) - L ^ n * aa (del s) (L ^ 2))
      (C := C₂ * del s ^ (1 / 2 : ℝ)) fun L hL => by
        rw [uIoc_of_le zero_le_one] at hL
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg hL.1.le _)]
        calc _ ≤ 1 * |aa 0 (L ^ 2) - aa (del s) (L ^ 2)| := by
              gcongr
              · exact pow_le_one₀ hL.1.le hL.2
              · exact le_rfl
          _ ≤ _ := by
              rw [one_mul]
              exact H₂ _ (del_mem hs) _ ⟨sq_nonneg L, pow_le_one₀ hL.1.le hL.2⟩
    simpa using this
  -- the rest of the multiplicity
  set r : ℕ → ℝ := fun l => Gauss.mult (n + 4) l - c * (nuu (n + 4) l ^ (n + 2) -
    m * nuu (n + 4) l ^ n) with hr
  have hr' (l : ℕ) : |r l| ≤ |C₃| * (1 + nuu (n + 4) l) ^ (((n + 4 : ℕ) : ℤ) - 6) := by
    have h1 := H₃ l (by omega)
    have e : ((n + 4 : ℕ) : ℤ) - 4 = (n : ℕ) := by push_cast; ring
    rw [e, zpow_natCast] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) ?_)
    have := hν l
    positivity
  have T₃ : |∑ l ∈ Finset.range ⌈s⌉₊, r l * aa (del s) ((nuu (n + 4) l / s) ^ 2)| ≤
      |C₃| * C₄ * V * s ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊,
          |C₃| * V * (1 + nuu (n + 4) l) ^ (((n + 4 : ℕ) : ℤ) - 6) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          have h1 := hA (nuu (n + 4) l / s) (div_nonneg (hν l) hs0.le)
          calc _ ≤ |C₃| * (1 + nuu (n + 4) l) ^ (((n + 4 : ℕ) : ℤ) - 6) * V :=
                mul_le_mul (hr' l) h1 (abs_nonneg _) ((abs_nonneg _).trans (hr' l))
            _ = _ := by ring
      _ = |C₃| * V * ∑ l ∈ Finset.range ⌈s⌉₊,
          (1 + nuu (n + 4) l) ^ (((n + 4 : ℕ) : ℤ) - 6) := by rw [Finset.mul_sum]
      _ ≤ |C₃| * V * (C₄ * s ^ n) := by gcongr; exact H₄ s hs1
      _ = _ := by ring
  set S₁ := ∑ l ∈ Finset.range ⌈s⌉₊,
    (nuu (n + 4) l / s) ^ (n + 2) * aa (del s) ((nuu (n + 4) l / s) ^ 2) with hS₁
  set S₂ := ∑ l ∈ Finset.range ⌈s⌉₊,
    (nuu (n + 4) l / s) ^ n * aa (del s) ((nuu (n + 4) l / s) ^ 2) with hS₂
  set R := ∑ l ∈ Finset.range ⌈s⌉₊, r l * aa (del s) ((nuu (n + 4) l / s) ^ 2) with hR
  set I₁ := ∫ L in (0 : ℝ)..1, L ^ (n + 2) * aa (del s) (L ^ 2)
  set I₂ := ∫ L in (0 : ℝ)..1, L ^ n * aa (del s) (L ^ 2)
  set I₀ := ∫ L in (0 : ℝ)..1, L ^ n * aa 0 (L ^ 2)
  have e1 : (s ^ (n + 3))⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
      Gauss.mult (n + 4) l * aa (del s) ((nuu (n + 4) l / s) ^ 2)) =
      c * (s⁻¹ * S₁) - c * m * s⁻¹ ^ 2 * (s⁻¹ * S₂) + (s ^ (n + 3))⁻¹ * R := by
    rw [hS₁, hS₂, hR]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hr, div_pow]
    field_simp
    ring
  have e2 : 2 * m / (n + 2).factorial = c * m := by rw [hc]; ring
  have e3 : c * (s⁻¹ * S₁) - c * m * s⁻¹ ^ 2 * (s⁻¹ * S₂) + (s ^ (n + 3))⁻¹ * R -
      (c * I₁ + -(c * m * I₀) * s⁻¹ ^ 2) =
      (c * (s⁻¹ * S₁ - I₁) - c * m * s⁻¹ ^ 2 * (s⁻¹ * S₂ - I₂)) +
        (c * m * s⁻¹ ^ 2 * (I₀ - I₂) + (s ^ (n + 3))⁻¹ * R) := by ring
  rw [e1, e2, e3]
  have hV3 : V * s⁻¹ ^ 3 ≤ C * (C' * s ^ (-(51 / 20) : ℝ)) := by
    rw [hV, mul_assoc]; exact mul_le_mul_of_nonneg_left (H' s hs) hC
  have q1 : |c * (s⁻¹ * S₁ - I₁)| ≤ c * k₁ * (V * s⁻¹ ^ 3) := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc _ ≤ c * (k₁ * V * s⁻¹ ^ 3) := by gcongr
      _ = _ := by ring
  have q2 : |c * m * s⁻¹ ^ 2 * (s⁻¹ * S₂ - I₂)| ≤ c * |m| * k₂ * (V * s⁻¹ ^ 3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2)]
    calc _ ≤ c * |m| * s⁻¹ ^ 2 * (k₂ * V * s⁻¹) := by gcongr
      _ = _ := by ring
  have q3 : |c * m * s⁻¹ ^ 2 * (I₀ - I₂)| ≤ c * |m| * C₂ * s ^ (-(51 / 20) : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2)]
    calc _ ≤ c * |m| * s⁻¹ ^ 2 * (C₂ * del s ^ (1 / 2 : ℝ)) := by gcongr
      _ = c * |m| * C₂ * (s⁻¹ ^ 2 * del s ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := by gcongr; exact absorb_del hs
  have q4 : |(s ^ (n + 3))⁻¹ * R| ≤ |C₃| * C₄ * (V * s⁻¹ ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (s ^ (n + 3))⁻¹ * (|C₃| * C₄ * V * s ^ n) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  calc _ ≤ (c * k₁ * (V * s⁻¹ ^ 3) + c * |m| * k₂ * (V * s⁻¹ ^ 3)) +
        (c * |m| * C₂ * s ^ (-(51 / 20) : ℝ) + |C₃| * C₄ * (V * s⁻¹ ^ 3)) :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add q1 q2))
          ((abs_add_le _ _).trans (add_le_add q3 q4)))
    _ = (c * k₁ + c * |m| * k₂ + |C₃| * C₄) * (V * s⁻¹ ^ 3) +
        c * |m| * C₂ * s ^ (-(51 / 20) : ℝ) := by ring
    _ ≤ (c * k₁ + c * |m| * k₂ + |C₃| * C₄) * (C * (C' * s ^ (-(51 / 20) : ℝ))) +
        c * |m| * C₂ * s ^ (-(51 / 20) : ℝ) := by gcongr
    _ = _ := by ring

/-- **The sum of the areas**, all `d ≥ 2`. -/
theorem area_sum (d : ℕ) (hd : 2 ≤ d) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    |(s ^ (d - 1))⁻¹ * (∑ l ∈ Finset.range ⌈s⌉₊,
        Gauss.mult d l * aa (del s) ((nuu d l / s) ^ 2)) -
      (2 / (d - 2).factorial * (∫ L in (0 : ℝ)..1, L ^ (d - 2) * aa (del s) (L ^ 2)) +
        endc d * s⁻¹ ^ 2)| ≤ C * s ^ (-(51 / 20) : ℝ) := by
  obtain rfl | rfl | ⟨n, rfl⟩ : d = 2 ∨ d = 3 ∨ ∃ n, d = n + 4 := by
    rcases Nat.lt_or_ge d 4 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨d - 4, by omega⟩)
  · simpa [endc] using area_sum_two
  · simpa [endc] using area_sum_three
  · have h2 : n + 4 ≠ 2 := by omega
    have h3 : n + 4 ≠ 3 := by omega
    simp only [endc, ite_eq_right h2, ite_eq_right h3]
    exact area_sum_ge n

end NextOrder.Fourth.G8

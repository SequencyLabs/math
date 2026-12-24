module

public import NextOrder.Fourth.Gauss.SmoothPartTools
public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3

/-!
# The second term of the Riesz mean: the sum of `Ξ` (node B of Theorem G)

`s^{1-d} ∑_l m_l Ξ(δ, L_l²)` over the channels with `δ < κ_max` is a Riemann sum of
`2/(d-2)! ∫ L^{d-2} Ξ(δ,L²) dL`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G8

/-! ### The threshold -/

theorem mul_exp_le {t : ℝ} (ht1 : t ≤ 1) :
    t * Real.exp (-(t / 2)) ≤ Real.exp (-(1 / 2)) := by
  have h1 := Real.add_one_le_exp ((t - 1) / 2)
  have h2 : Real.exp (-(1 / 2)) = Real.exp ((t - 1) / 2) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  gcongr
  linarith

theorem exp_half_sq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
  rw [← Real.exp_natCast_mul]; norm_num

/-- The channels with `δ < κ_max` are those with `L < x₁`, and `x₁` is close to `e^{-1/2}`. -/
theorem threshold {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ x₁ ∈ Ioo (0 : ℝ) 1,
    (∀ L, 0 ≤ L → (δ < kmax (L ^ 2) ↔ L < x₁)) ∧ x₁ ≤ Real.exp (-(1 / 2)) ∧
      Real.exp (-(1 / 2)) - 3 * δ ≤ x₁ := by
  obtain ⟨-, -, -, -, hanti, hpar⟩ := kmax_facts
  have cψ : ContinuousOn (fun t : ℝ => Real.exp (-t) * (1 - t)) (Icc 0 1) := by fun_prop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one cψ
    (show δ ∈ Icc _ _ by norm_num; exact ⟨hδ.1.le, by linarith [hδ.2]⟩)
  simp only at e
  have h0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at e; norm_num at e; linarith [hδ.2]
  have h1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
    rw [h] at e; norm_num at e; linarith [hδ.1]
  have hk := (hpar t ⟨h0, h1⟩).1
  rw [e] at hk
  have hp : 0 < t * Real.exp (-(t / 2)) := by positivity
  have hle := mul_exp_le h1.le
  have hΛ : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ⟨t * Real.exp (-(t / 2)), ⟨hp, hle.trans_lt hΛ⟩, fun L hL => ⟨fun h => ?_, fun h => ?_⟩,
    hle, ?_⟩
  · by_contra hc
    have := kmax_antitoneOn (mem_Ici.2 (sq_nonneg (t * Real.exp (-(t / 2)))))
      (mem_Ici.2 (sq_nonneg L)) (pow_le_pow_left₀ hp.le (not_lt.1 hc) 2)
    rw [hk] at this
    linarith
  · have := hanti ⟨hL, h.le.trans hle⟩ ⟨hp.le, hle⟩ h
    simp only at this
    rwa [hk] at this
  · have h2 : 1 - t ≤ 3 * δ := by
      have h3 : 1 - t = δ * Real.exp t := by
        rw [← e, mul_right_comm, ← Real.exp_add]; simp
      have h4 : Real.exp t ≤ 3 := (Real.exp_le_exp.2 h1.le).trans (by linarith [Real.exp_one_lt_d9])
      rw [h3, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 hδ.1.le
    have h5 : t * Real.exp (-(1 / 2)) ≤ t * Real.exp (-(t / 2)) := by
      gcongr
    have h6 : (1 - t) * Real.exp (-(1 / 2)) ≤ (1 - t) * 1 := by
      gcongr
    linarith

/-! ### Logarithms -/

theorem log_le {s x : ℝ} (hs : 3 ≤ s) (hx : 1 / (4 * s ^ 2) ≤ x) (hx3 : x ≤ 3) :
    0 ≤ Real.log (3 / x) ∧ 1 + Real.log (3 / x) ≤ 6 * Real.log s := by
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine ⟨Real.log_nonneg (by rwa [le_div_iff₀ hx0, one_mul]), ?_⟩
  have h1 : 3 / x ≤ s ^ 5 := by
    rw [div_le_iff₀ hx0]
    rw [div_le_iff₀ (by positivity)] at hx
    have h2 : (3 : ℝ) ^ 3 ≤ s ^ 3 := by gcongr
    have h3 : s ^ 5 * x = s ^ 3 * (x * s ^ 2) := by ring
    rw [h3]
    have h4 : 1 / 4 ≤ x * s ^ 2 := by linarith
    nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith [one_le_log hs]

/-- F1 with the logarithm of `s`. -/
theorem per_le (a b : ℕ) (m : ℤ) (hab : b ≤ a) : ∃ C ≥ 0, ∃ K : ℕ, ∀ s κ lam : ℝ, 3 ≤ s →
    κ ∈ Icc (0 : ℝ) 2 → lam ∈ Icc (0 : ℝ) 1 → 1 / (4 * s ^ 2) ≤ κ + lam →
    |per κ lam (mono a b m κ lam)| ≤
      C * Real.log s ^ K * (κ + lam) ^ (min ((b : ℝ) + m / 2) 0) := by
  obtain ⟨C, K, H⟩ := per_bound a b m hab
  refine ⟨|C| * 6 ^ K, by positivity, K, fun s κ lam hs hκ hl h => ?_⟩
  have hs0 : 0 < s := by linarith
  have h0 : 0 < κ + lam := lt_of_lt_of_le (by positivity) h
  obtain ⟨l1, l2⟩ := log_le hs h (by linarith [hκ.2, hl.2])
  refine (H κ lam hκ.1 hκ.2 hl.1 hl.2 h0).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
  calc _ ≤ |C| * (6 * Real.log s) ^ K :=
        mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) l2 K) (by positivity)
          (abs_nonneg _)
    _ = _ := by rw [mul_pow]; ring

theorem rpow_neg_half_le {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) :
    (κ + L ^ 2) ^ (-(1 / 2) : ℝ) ≤ L⁻¹ := by
  calc _ ≤ (L ^ 2) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _ = L⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_neg_one]; norm_num

/-! ### The function `Ξ` -/

/-- `L ↦ Ξ(δ,L²)` and its derivative are bounded by a power of the logarithm. -/
theorem xi_data : ∃ C ≥ 0, ∃ K : ℕ, ∀ s : ℝ, 3 ≤ s →
    ContinuousOn (fun L => xi (del s) (L ^ 2)) (Icc 0 1) ∧
    (∀ L ∈ Icc (0 : ℝ) 1, |xi (del s) (L ^ 2)| ≤ C * Real.log s ^ K) ∧
    ∃ X : ℝ → ℝ, ∀ L ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun L => xi (del s) (L ^ 2)) (X L) L ∧
      |X L| ≤ C * Real.log s ^ K := by
  obtain ⟨C₁, h₁, K₁, H₁⟩ := per_le 1 1 (-1) le_rfl
  obtain ⟨C₂, h₂, K₂, H₂⟩ := per_le 2 1 (-1) (by norm_num)
  obtain ⟨C₃, h₃, K₃, H₃⟩ := per_le 1 1 (-3) le_rfl
  obtain ⟨C₄, h₄, K₄, H₄⟩ := per_le 2 1 (-3) (by norm_num)
  set K := K₁ + K₂ + K₃ + K₄ with hK
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, K, fun s hs => ?_⟩
  have hδ := del_mem hs
  have hδ2 : del s ∈ Icc (0 : ℝ) 2 := ⟨hδ.1.le, by linarith [hδ.2]⟩
  have hl := one_le_log hs
  have pw {j : ℕ} (hj : j ≤ K) : Real.log s ^ j ≤ Real.log s ^ K := pow_le_pow_right₀ hl hj
  have w₁ := pw (j := K₁) (by omega)
  have w₂ := pw (j := K₂) (by omega)
  have w₃ := pw (j := K₃) (by omega)
  have w₄ := pw (j := K₄) (by omega)
  have hP : 0 ≤ Real.log s ^ K := by positivity
  have hsq {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) : L ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg L, pow_le_one₀ hL.1 hL.2⟩
  have hlow (L : ℝ) : 1 / (4 * s ^ 2) ≤ del s + L ^ 2 :=
    (inv_sq_le_del hs).trans (by linarith [sq_nonneg L])
  have e {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) : xi (del s) (L ^ 2) =
      per (del s) (L ^ 2) (mono 1 1 (-1) (del s) (L ^ 2)) / 3 -
        per (del s) (L ^ 2) (mono 2 1 (-1) (del s) (L ^ 2)) / 6 :=
    xi_eq hδ2.1 hδ2.2 (hsq hL).1 (hsq hL).2 (by linarith [hδ.1, sq_nonneg L])
  have m1 : min (((1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) / 2) 0 = 0 := by norm_num
  have m3 : min (((1 : ℕ) : ℝ) + ((-3 : ℤ) : ℝ) / 2) 0 = -(1 / 2) := by norm_num
  refine ⟨?_, fun L hL => ?_, ?_⟩
  · have hc (a b : ℕ) (m : ℤ) : ContinuousOn
        (fun L => per (del s) (L ^ 2) (mono a b m (del s) (L ^ 2))) (Icc 0 1) :=
      (per_cont a b m).comp (f := fun L : ℝ => (del s, L ^ 2)) (by fun_prop) fun L hL =>
        ⟨hδ2.1, hδ2.2, (hsq hL).1, (hsq hL).2, by
          simp only; linarith [hδ.1, sq_nonneg L]⟩
    exact (((hc 1 1 (-1)).div_const 3).sub ((hc 2 1 (-1)).div_const 6)).congr fun L hL => e hL
  · have b1 := H₁ s (del s) (L ^ 2) hs hδ2 (hsq hL) (hlow L)
    have b2 := H₂ s (del s) (L ^ 2) hs hδ2 (hsq hL) (hlow L)
    rw [m1, Real.rpow_zero, mul_one] at b1 b2
    rw [e hL]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have c1 := mul_le_mul_of_nonneg_left w₁ h₁
    have c2 := mul_le_mul_of_nonneg_left w₂ h₂
    have c3 := mul_nonneg h₃ hP
    have c4 := mul_nonneg h₄ hP
    have d1 := abs_nonneg (per (del s) (L ^ 2) (mono 1 1 (-1) (del s) (L ^ 2)))
    have d2 := abs_nonneg (per (del s) (L ^ 2) (mono 2 1 (-1) (del s) (L ^ 2)))
    linarith
  · refine ⟨fun L => (((-1 : ℤ) : ℝ) / 2 * per (del s) (L ^ 2) (mono 1 1 (-1 - 2) (del s) (L ^ 2)) /
      3 - ((-1 : ℤ) : ℝ) / 2 * per (del s) (L ^ 2) (mono 2 1 (-1 - 2) (del s) (L ^ 2)) / 6) *
        (2 * L), fun L hL => ⟨?_, ?_⟩⟩
    · have hL2 : L ^ 2 < 1 := pow_lt_one₀ hL.1.le hL.2 (by norm_num)
      have hL0 : 0 < L ^ 2 := by have := hL.1; positivity
      have d1 := (per_deriv 1 1 (-1) hδ2.1 (by linarith [hδ.2]) hL0.le hL2).2 hL0
      have d2 := (per_deriv 2 1 (-1) hδ2.1 (by linarith [hδ.2]) hL0.le hL2).2 hL0
      have d3 : HasDerivAt (fun L : ℝ => L ^ 2) (2 * L) L := by simpa using hasDerivAt_pow 2 L
      have := HasDerivAt.comp (h := fun L : ℝ => L ^ 2) L ((d1.div_const 3).sub (d2.div_const 6)) d3
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hL.1 hL.2] with x hx
      exact e ⟨hx.1.le, hx.2.le⟩
    · have hI : L ∈ Icc (0 : ℝ) 1 := ⟨hL.1.le, hL.2.le⟩
      have b1 := H₃ s (del s) (L ^ 2) hs hδ2 (hsq hI) (hlow L)
      have b2 := H₄ s (del s) (L ^ 2) hs hδ2 (hsq hI) (hlow L)
      rw [m3] at b1 b2
      have r := rpow_neg_half_le hδ2.1 hL.1
      have c1 := b1.trans (mul_le_mul_of_nonneg_left r (by positivity))
      have c2 := b2.trans (mul_le_mul_of_nonneg_left r (by positivity))
      have hLi : 0 < L⁻¹ := inv_pos.2 hL.1
      have w3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w₃ h₃) hLi.le
      have w4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w₄ h₄) hLi.le
      rw [show (-1 : ℤ) - 2 = -3 by norm_num, abs_mul, abs_of_pos (by linarith [hL.1] : 0 < 2 * L)]
      set p := per (del s) (L ^ 2) (mono 1 1 (-3) (del s) (L ^ 2))
      set q := per (del s) (L ^ 2) (mono 2 1 (-3) (del s) (L ^ 2))
      have h5 : |((-1 : ℤ) : ℝ) / 2 * p / 3 - ((-1 : ℤ) : ℝ) / 2 * q / 6| ≤
          (C₁ + C₂ + C₃ + C₄) * Real.log s ^ K * L⁻¹ / 2 := by
        have h6 := abs_le.1 (c1.trans w3)
        have h7 := abs_le.1 (c2.trans w4)
        have p1 := mul_nonneg (mul_nonneg h₁ hP) hLi.le
        have p2 := mul_nonneg (mul_nonneg h₂ hP) hLi.le
        have p3 := mul_nonneg (mul_nonneg h₃ hP) hLi.le
        have p4 := mul_nonneg (mul_nonneg h₄ hP) hLi.le
        push_cast
        rw [abs_le]
        constructor <;> nlinarith
      calc _ ≤ (C₁ + C₂ + C₃ + C₄) * Real.log s ^ K * L⁻¹ / 2 * (2 * L) :=
            mul_le_mul_of_nonneg_right h5 (by linarith [hL.1])
        _ = _ := by have := hL.1.ne'; field_simp

/-- Powers of the logarithm against `s^{-11/20}`. -/
theorem absorb_xi (K : ℕ) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    Real.log s ^ K * s⁻¹ ≤ C * s ^ (-(11 / 20) : ℝ) := by
  obtain ⟨C, hC, H⟩ := log_mul_rpow_le K (by norm_num : (-1 : ℝ) < -(11 / 20))
  refine ⟨C, hC, fun s hs => ?_⟩
  have := H s (by linarith)
  rwa [Real.rpow_neg_one] at this

/-- **The sum of `Ξ`** is a Riemann sum. -/
theorem xi_sum (d : ℕ) (hd : 2 ≤ d) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    |(s ^ (d - 1))⁻¹ * (∑ l ∈ (Finset.range ⌈s⌉₊).filter
        (fun l => del s < kmax ((nuu d l / s) ^ 2)),
        Gauss.mult d l * xi (del s) ((nuu d l / s) ^ 2)) -
      2 / (d - 2).factorial * ∫ L in {L : ℝ | 0 < L ∧ del s < kmax (L ^ 2)},
        L ^ (d - 2) * xi (del s) (L ^ 2)| ≤ C * s ^ (-(11 / 20) : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨C, hC, K, H⟩ := xi_data
  obtain ⟨C', hC', H'⟩ := absorb_xi K
  obtain ⟨C₃, hC₃, H₃⟩ := mult_approx hd
  obtain ⟨C₄, hC₄, H₄⟩ := sum_zpow hd (e := ((2 + n : ℕ) : ℤ) - 4) (n := n)
    (by push_cast; ring)
  rw [show 2 + n - 2 = n by omega] at H₃
  set c : ℝ := 2 / n.factorial with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(c * (((n : ℝ) / 2 + 3) * (n + 1)) + C₃ * C₄) * (C * C'), by positivity, fun s hs => ?_⟩
  rw [show 2 + n - 2 = n by omega, show 2 + n - 1 = n + 1 by omega]
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hh : 0 < s⁻¹ := by positivity
  have hl := one_le_log hs
  obtain ⟨cX, bX, X, dX⟩ := H s hs
  set V := C * Real.log s ^ K with hV
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨x₁, hx, hiff, -, -⟩ := threshold (del_mem hs)
  have hν (l : ℕ) : 0 ≤ nuu (2 + n) l := nuu_nonneg hd l
  have hν' (l : ℕ) : nuu (2 + n) l / s = s⁻¹ * (l + (n : ℝ) / 2) := by
    unfold nuu; push_cast; rw [div_eq_inv_mul]; ring
  have hN1 : 1 ≤ s⁻¹ * (⌈s⌉₊ : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hs0, one_mul]; exact Nat.le_ceil s
  have hN2 : s⁻¹ * (⌈s⌉₊ : ℝ) ≤ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hs0]; exact ceil_le_two_mul hs1
  have sub : Icc 0 x₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the Riemann sum
  have T₁ : |s⁻¹ * (∑ l ∈ (Finset.range ⌈s⌉₊).filter
      (fun l => del s < kmax ((nuu (2 + n) l / s) ^ 2)),
      (nuu (2 + n) l / s) ^ n * xi (del s) ((nuu (2 + n) l / s) ^ 2)) -
      ∫ L in (0 : ℝ)..x₁, L ^ n * xi (del s) (L ^ 2)| ≤
        ((n : ℝ) / 2 + 3) * (n + 1) * V * s⁻¹ := by
    have cF : ContinuousOn (fun L => L ^ n * xi (del s) (L ^ 2)) (Icc 0 x₁) :=
      (by fun_prop : ContinuousOn (fun L : ℝ => L ^ n) (Icc 0 x₁)).mul (cX.mono sub)
    have E := riemann (F := fun L => L ^ n * xi (del s) (L ^ 2)) (M := (n + 1) * V) (h := s⁻¹)
      (a := (n : ℝ) / 2) (by positivity) hh (by positivity) hx.1.le
      (fun x hx' => by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx'.1 _)]
        have h1 : x ^ n ≤ 1 := pow_le_one₀ hx'.1 (sub hx').2
        calc _ ≤ 1 * V := mul_le_mul h1 (bX x (sub hx')) (abs_nonneg _) zero_le_one
          _ ≤ _ := by gcongr; linarith)
      (lip_of_deriv (f' := fun L => n * L ^ (n - 1) * xi (del s) (L ^ 2) + L ^ n * X L) cF
        (fun x hx' => (hasDerivAt_pow n x).mul (dX x ⟨hx'.1, hx'.2.trans hx.2⟩).1)
        fun x hx' => by
          have hI : x ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.le, hx'.2.le.trans hx.2.le⟩
          refine (abs_add_le _ _).trans ?_
          have t1 := abs_term_le (c := n) (C := n) (by rw [abs_of_nonneg hn0]) hI (bX x hI) (n - 1)
          have t2 := abs_term_le (c := 1) (C := 1) (by rw [abs_one]) hI
            (dX x ⟨hx'.1, hx'.2.trans hx.2⟩).2 n
          rw [one_mul] at t2
          linarith) ⌈s⌉₊ (by
            have : 0 ≤ s⁻¹ * ((n : ℝ) / 2) := by positivity
            rw [mul_add]; linarith [hx.2])
    have e1 : ∑ l ∈ (Finset.range ⌈s⌉₊).filter
        (fun l => del s < kmax ((nuu (2 + n) l / s) ^ 2)),
        (nuu (2 + n) l / s) ^ n * xi (del s) ((nuu (2 + n) l / s) ^ 2) =
        ∑ l ∈ (Finset.range ⌈s⌉₊).filter (fun l : ℕ => s⁻¹ * (l + (n : ℝ) / 2) < x₁),
          (s⁻¹ * (l + (n : ℝ) / 2)) ^ n * xi (del s) ((s⁻¹ * (l + (n : ℝ) / 2)) ^ 2) := by
      refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun l _ => by rw [hν']
      rw [hiff _ (div_nonneg (hν l) hs0.le), hν']
    rw [e1]
    refine E.trans ?_
    calc _ ≤ ((n : ℝ) / 2 + 1 + 2) * ((n + 1) * V) * s⁻¹ := by gcongr
      _ = _ := by ring
  have eI : ∫ L in {L : ℝ | 0 < L ∧ del s < kmax (L ^ 2)}, L ^ n * xi (del s) (L ^ 2) =
      ∫ L in (0 : ℝ)..x₁, L ^ n * xi (del s) (L ^ 2) := by
    have : {L : ℝ | 0 < L ∧ del s < kmax (L ^ 2)} = Ioo 0 x₁ := by
      ext L
      exact and_congr_right fun h => hiff L (le_of_lt h)
    rw [this, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  rw [eI]
  -- the lower terms of the multiplicity
  set G := (Finset.range ⌈s⌉₊).filter (fun l => del s < kmax ((nuu (2 + n) l / s) ^ 2)) with hG
  set r : ℕ → ℝ := fun l => Gauss.mult (2 + n) l - c * nuu (2 + n) l ^ n with hr
  have T₂ : |∑ l ∈ G, r l * xi (del s) ((nuu (2 + n) l / s) ^ 2)| ≤ C₃ * C₄ * V * s ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ G, C₃ * V * (1 + nuu (2 + n) l) ^ (((2 + n : ℕ) : ℤ) - 4) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [abs_mul]
          have h1 : nuu (2 + n) l / s < x₁ :=
            (hiff _ (div_nonneg (hν l) hs0.le)).1 (Finset.mem_filter.1 hl).2
          have h2 := bX _ ⟨div_nonneg (hν l) hs0.le, h1.le.trans hx.2.le⟩
          calc _ ≤ C₃ * (1 + nuu (2 + n) l) ^ (((2 + n : ℕ) : ℤ) - 4) * V :=
                mul_le_mul (H₃ l) h2 (abs_nonneg _) ((abs_nonneg _).trans (H₃ l))
            _ = _ := by ring
      _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊, C₃ * V * (1 + nuu (2 + n) l) ^ (((2 + n : ℕ) : ℤ) - 4) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => ?_
          have := hν l
          positivity
      _ = C₃ * V * ∑ l ∈ Finset.range ⌈s⌉₊, (1 + nuu (2 + n) l) ^ (((2 + n : ℕ) : ℤ) - 4) := by
          rw [Finset.mul_sum]
      _ ≤ C₃ * V * (C₄ * s ^ n) := by gcongr; exact H₄ s hs1
      _ = _ := by ring
  set S := ∑ l ∈ G, (nuu (2 + n) l / s) ^ n * xi (del s) ((nuu (2 + n) l / s) ^ 2) with hS
  set R := ∑ l ∈ G, r l * xi (del s) ((nuu (2 + n) l / s) ^ 2) with hR
  set I := ∫ L in (0 : ℝ)..x₁, L ^ n * xi (del s) (L ^ 2)
  have e1 : (s ^ (n + 1))⁻¹ * (∑ l ∈ G,
      Gauss.mult (2 + n) l * xi (del s) ((nuu (2 + n) l / s) ^ 2)) =
      c * (s⁻¹ * S) + (s ^ (n + 1))⁻¹ * R := by
    rw [hS, hR]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hr, div_pow]
    field_simp
    ring
  have hV3 : V * s⁻¹ ≤ C * (C' * s ^ (-(11 / 20) : ℝ)) := by
    rw [hV, mul_assoc]; exact mul_le_mul_of_nonneg_left (H' s hs) hC
  rw [e1, show c * (s⁻¹ * S) + (s ^ (n + 1))⁻¹ * R - c * I =
    c * (s⁻¹ * S - I) + (s ^ (n + 1))⁻¹ * R by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (by positivity : 0 < (s ^ (n + 1))⁻¹)]
  calc _ ≤ c * (((n : ℝ) / 2 + 3) * (n + 1) * V * s⁻¹) +
        (s ^ (n + 1))⁻¹ * (C₃ * C₄ * V * s ^ n) := by gcongr
    _ = (c * (((n : ℝ) / 2 + 3) * (n + 1)) + C₃ * C₄) * (V * s⁻¹) := by
        rw [pow_succ]; field_simp
    _ ≤ (c * (((n : ℝ) / 2 + 3) * (n + 1)) + C₃ * C₄) * (C * (C' * s ^ (-(11 / 20) : ℝ))) := by
        gcongr
    _ = _ := by ring

end NextOrder.Fourth.G8

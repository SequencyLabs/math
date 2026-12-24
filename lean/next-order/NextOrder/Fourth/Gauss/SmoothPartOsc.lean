module

public import NextOrder.Dynamics.Bernoulli
public import NextOrder.Fourth.Gauss.SmoothPartXi

/-!
# The oscillating term for `δ → 0` (node B of Theorem G)

The oscillating term with the shift `δ = s^{-8/5}` differs from `osc` by `O(s^{-51/20})`: one
channel costs `s |I(δ,λ) - I(0,λ)| ≤ s δ ℓ^K / L`, and at most one `l` with `0 < κ_max ≤ δ` is in
`osc` only.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G8

/-! ### One channel -/

theorem lam_le_of_lt {L : ℝ} (h0 : 0 ≤ L) (h : L ≤ Real.exp (-(1 / 2))) :
    L ^ 2 ≤ Real.exp (-1) := by
  rw [← exp_half_sq]; gcongr

/-- `J ≥ 1/4` in every channel below the largest energy. -/
theorem quarter_le_jac {κ L : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ L) (h1 : 0 < κ + L ^ 2)
    (h : L ≤ Real.exp (-(1 / 2))) (hk : κ ≤ kmax (L ^ 2)) : 1 / 4 ≤ jac κ (L ^ 2) := by
  obtain ⟨c, -, H⟩ := jac_lower
  exact (H κ _ hκ (sq_nonneg L) (lam_le_of_lt h0 h) h1 hk).1

/-- The action and `1/J` at the energies `δ` and `0`. -/
theorem channel_shift : ∃ C ≥ 0, ∃ K : ℕ, ∀ s L : ℝ, 3 ≤ s → 1 / (2 * s) ≤ L →
    L ≤ Real.exp (-(1 / 2)) → del s < kmax (L ^ 2) →
    |Gauss.act (del s) (L ^ 2) - Gauss.act 0 (L ^ 2)| ≤ C * Real.log s ^ K * (del s * L⁻¹) ∧
    |(jac (del s) (L ^ 2))⁻¹ - (jac 0 (L ^ 2))⁻¹| ≤ C * Real.log s ^ K * (del s * L⁻¹) := by
  obtain ⟨C₁, h₁, K₁, H₁⟩ := per_le 1 0 (-1) (by norm_num)
  obtain ⟨C₂, h₂, K₂, H₂⟩ := per_le 2 0 (-3) (by norm_num)
  obtain ⟨c, hc, Hc⟩ := jac_lower
  set K := K₁ + (K₂ + 2) with hK
  refine ⟨C₁ + C₂ * (36 / c ^ 2), by positivity, K, fun s L hs hL hL2 hk => ?_⟩
  have hs0 : 0 < s := by linarith
  have hδ := del_mem hs
  have hl := one_le_log hs
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hΛ : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hL1 : L < 1 := hL2.trans_lt hΛ
  have hlam : L ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg L, pow_le_one₀ hL0.le hL1.le⟩
  have hlam1 : L ^ 2 < 1 := pow_lt_one₀ hL0.le hL1 (by norm_num)
  have hlam0 : 0 < L ^ 2 := by positivity
  have hlow : 1 / (4 * s ^ 2) ≤ L ^ 2 := by
    calc 1 / (4 * s ^ 2) = (1 / (2 * s)) ^ 2 := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  have m1 : min (((0 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) / 2) 0 = -(1 / 2) := by norm_num
  have m3 : min (((0 : ℕ) : ℝ) + ((-3 : ℤ) : ℝ) / 2) 0 = -(3 / 2) := by norm_num
  have hP : 0 ≤ Real.log s ^ K := by positivity
  have hLi : 0 < L⁻¹ := inv_pos.2 hL0
  have hmem {κ : ℝ} (h : κ ∈ Icc 0 (del s)) : κ ∈ Icc (0 : ℝ) 2 := ⟨h.1, by linarith [h.2, hδ.2]⟩
  have hcont (a b : ℕ) (m : ℤ) : ContinuousOn
      (fun κ => per κ (L ^ 2) (mono a b m κ (L ^ 2))) (Icc 0 (del s)) :=
    (per_cont a b m).comp (f := fun κ : ℝ => (κ, L ^ 2)) (by fun_prop) fun κ hκ =>
      ⟨(hmem hκ).1, (hmem hκ).2, hlam.1, hlam.2, by simp only; linarith [hκ.1]⟩
  have i0 : (0 : ℝ) ∈ Icc 0 (del s) := ⟨le_rfl, hδ.1.le⟩
  have iδ : del s ∈ Icc 0 (del s) := ⟨hδ.1.le, le_rfl⟩
  have hJ {κ : ℝ} (hκ : κ ∈ Icc 0 (del s)) := Hc κ (L ^ 2) hκ.1 hlam.1 (lam_le_of_lt hL0.le hL2)
    (by linarith [hκ.1]) (hκ.2.trans hk.le)
  constructor
  · have cA : ContinuousOn (fun κ => Gauss.act κ (L ^ 2)) (Icc 0 (del s)) :=
      (((hcont 0 0 1).neg.sub continuousOn_const).congr fun κ _ => act_eq κ (L ^ 2))
    have := lip_of_deriv (f' := fun κ => -(((1 : ℤ) : ℝ) / 2 *
        per κ (L ^ 2) (mono (0 + 1) 0 (1 - 2) κ (L ^ 2)))) (V := C₁ * Real.log s ^ K * L⁻¹) cA
      (fun κ hκ => by
        have d := (per_deriv 0 0 1 (κ := κ) hκ.1.le (by linarith [hκ.2, hδ.2]) hlam.1 hlam1).1 hκ.1
        exact (d.neg.sub_const (√(L ^ 2) / 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun κ => act_eq κ (L ^ 2)))
      (fun κ hκ => by
        have hI : κ ∈ Icc 0 (del s) := ⟨hκ.1.le, hκ.2.le⟩
        have b1 := H₁ s κ (L ^ 2) hs (hmem hI) hlam (by linarith [hκ.1])
        rw [m1] at b1
        have b2 := b1.trans (mul_le_mul_of_nonneg_left (rpow_neg_half_le hκ.1.le hL0)
          (by positivity))
        have b3 : C₁ * Real.log s ^ K₁ * L⁻¹ ≤ C₁ * Real.log s ^ K * L⁻¹ := by
          gcongr; omega
        rw [show (1 : ℤ) - 2 = -1 by norm_num, show 0 + 1 = 1 by norm_num, abs_neg, abs_mul]
        have := abs_nonneg (per κ (L ^ 2) (mono 1 0 (-1) κ (L ^ 2)))
        norm_num
        linarith) _ iδ _ i0
    rw [sub_zero, abs_of_pos hδ.1] at this
    refine this.trans ?_
    calc _ = C₁ * Real.log s ^ K * (del s * L⁻¹) := by ring
      _ ≤ _ := by
        have := hδ.1
        gcongr
        have : 0 ≤ C₂ * (36 / c ^ 2) := by positivity
        linarith
  · have cJ : ContinuousOn (fun κ => jac κ (L ^ 2)) (Icc 0 (del s)) :=
      ((hcont 1 0 (-1)).div_const 2).congr fun κ _ => jac_eq κ (L ^ 2)
    have ne {κ : ℝ} (hκ : κ ∈ Icc 0 (del s)) : jac κ (L ^ 2) ≠ 0 := by
      have := (hJ hκ).1; linarith
    have := lip_of_deriv (f' := fun κ => -(((-1 : ℤ) : ℝ) / 2 *
        per κ (L ^ 2) (mono (1 + 1) 0 (-1 - 2) κ (L ^ 2)) / 2) / jac κ (L ^ 2) ^ 2)
      (V := C₂ * (36 / c ^ 2) * Real.log s ^ K * L⁻¹) (cJ.inv₀ fun κ hκ => ne hκ)
      (fun κ hκ => by
        have hI : κ ∈ Icc 0 (del s) := ⟨hκ.1.le, hκ.2.le⟩
        have d := (per_deriv 1 0 (-1) (κ := κ) hκ.1.le (by linarith [hκ.2, hδ.2])
          hlam.1 hlam1).1 hκ.1
        exact ((d.div_const 2).congr_of_eventuallyEq
          (Eventually.of_forall fun κ => jac_eq κ (L ^ 2))).inv (ne hI))
      (fun κ hκ => by
        have hI : κ ∈ Icc 0 (del s) := ⟨hκ.1.le, hκ.2.le⟩
        have hx : 0 < κ + L ^ 2 := by linarith [hκ.1]
        have b1 := H₂ s κ (L ^ 2) hs (hmem hI) hlam (by linarith [hκ.1])
        rw [m3] at b1
        obtain ⟨l1, l2⟩ := log_le hs (x := κ + L ^ 2) (by linarith [hκ.1])
          (by linarith [hκ.2, hδ.2])
        -- lower bound of `J`
        have b2 : c / (6 * Real.log s) * (κ + L ^ 2) ^ (-(1 / 2) : ℝ) ≤ jac κ (L ^ 2) := by
          refine le_trans ?_ (hJ hI).2
          rw [Real.rpow_neg_one, div_eq_mul_inv]
          gcongr
        have b3 : (c / (6 * Real.log s) * (κ + L ^ 2) ^ (-(1 / 2) : ℝ)) ^ 2 ≤
            jac κ (L ^ 2) ^ 2 := by gcongr
        have b4 : (c / (6 * Real.log s) * (κ + L ^ 2) ^ (-(1 / 2) : ℝ)) ^ 2 =
            c ^ 2 / (36 * Real.log s ^ 2) * (κ + L ^ 2) ^ (-1 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hx.le]
          congr 1
          · rw [div_pow]; ring
          · norm_num
        rw [b4] at b3
        have hl0 : 0 < Real.log s := by linarith
        have e3 : (κ + L ^ 2) ^ (-(3 / 2) : ℝ) =
            (κ + L ^ 2) ^ (-(1 / 2) : ℝ) * (κ + L ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hx]; norm_num
        rw [show (-1 : ℤ) - 2 = -3 by norm_num, show 1 + 1 = 2 by norm_num, abs_div, abs_neg,
          abs_of_nonneg (sq_nonneg (jac κ (L ^ 2)))]
        have b5 : |((-1 : ℤ) : ℝ) / 2 * per κ (L ^ 2) (mono 2 0 (-3) κ (L ^ 2)) / 2| ≤
            C₂ * Real.log s ^ K₂ * (L⁻¹ * (κ + L ^ 2) ^ (-1 : ℝ)) := by
          rw [abs_div, abs_mul]
          have b6 : C₂ * Real.log s ^ K₂ * (κ + L ^ 2) ^ (-(3 / 2) : ℝ) ≤
              C₂ * Real.log s ^ K₂ * (L⁻¹ * (κ + L ^ 2) ^ (-1 : ℝ)) := by
            rw [e3]; gcongr; exact rpow_neg_half_le hκ.1.le hL0
          have := abs_nonneg (per κ (L ^ 2) (mono 2 0 (-3) κ (L ^ 2)))
          norm_num
          norm_num at b1 b6
          linarith
        have hy : 0 < (κ + L ^ 2) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx _
        calc _ ≤ C₂ * Real.log s ^ K₂ * (L⁻¹ * (κ + L ^ 2) ^ (-1 : ℝ)) /
              (c ^ 2 / (36 * Real.log s ^ 2) * (κ + L ^ 2) ^ (-1 : ℝ)) := by gcongr
          _ = C₂ * (36 / c ^ 2) * Real.log s ^ (K₂ + 2) * L⁻¹ := by
              rw [pow_add]; field_simp
          _ ≤ _ := by gcongr; omega) _ iδ _ i0
    rw [sub_zero, abs_of_pos hδ.1] at this
    refine this.trans ?_
    calc _ = C₂ * (36 / c ^ 2) * Real.log s ^ K * (del s * L⁻¹) := by ring
      _ ≤ _ := by
        have := hδ.1
        gcongr
        linarith

/-! ### The sum -/

/-- Powers of the logarithm against `s δ`. -/
theorem absorb_osc (K : ℕ) : ∃ C ≥ 0, ∀ s : ℝ, 3 ≤ s →
    Real.log s ^ K * (s * del s) ≤ C * s ^ (-(11 / 20) : ℝ) := by
  obtain ⟨C, hC, H⟩ := log_mul_rpow_le K (by norm_num : (-(3 / 5) : ℝ) < -(11 / 20))
  refine ⟨C, hC, fun s hs => ?_⟩
  have := H s (by linarith)
  have e : s * del s = s ^ (-(3 / 5) : ℝ) := by
    rw [del, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
  rwa [e]

/-- For large `s` the interval between the two thresholds contains at most one angular momentum. -/
theorem exists_large : ∃ s₀ ≥ 3, ∀ s ≥ s₀, 3 * (s * del s) < 1 := by
  obtain ⟨C, hC, H⟩ := absorb_osc 0
  have ht : Tendsto (fun s : ℝ => 3 * (C * s ^ (-(11 / 20) : ℝ))) atTop (𝓝 (3 * (C * 0))) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).const_mul C).const_mul 3
  rw [mul_zero, mul_zero] at ht
  obtain ⟨s₀, h⟩ := eventually_atTop.1 (ht.eventually_lt_const one_pos)
  refine ⟨max s₀ 3, le_max_right _ _, fun s hs => ?_⟩
  have h1 := H s ((le_max_right _ _).trans hs)
  have h2 := h s ((le_max_left _ _).trans hs)
  rw [pow_zero, one_mul] at h1
  linarith

/-- **The oscillating term for `δ → 0`.** -/
theorem osc_sum (d : ℕ) (hd : 2 ≤ d) : ∃ C ≥ 0, ∃ s₀ ≥ 3, ∀ s : ℝ, s₀ ≤ s →
    |(s ^ (d - 1))⁻¹ * (∑ l ∈ (Finset.range ⌈s⌉₊).filter
        (fun l => del s < kmax ((nuu d l / s) ^ 2)),
        Gauss.mult d l / jac (del s) ((nuu d l / s) ^ 2) *
          bern2 (1 / 2 + s * Gauss.act (del s) ((nuu d l / s) ^ 2))) -
      (s ^ (d - 1))⁻¹ * (∑ l ∈ (Finset.range ⌈s⌉₊).filter
        (fun l => nuu d l / s < Real.exp (-(1 / 2))), Gauss.mult d l / jac 0 ((nuu d l / s) ^ 2) *
          bern2 (1 / 2 + s * Gauss.act 0 ((nuu d l / s) ^ 2)))| ≤ C * s ^ (-(11 / 20) : ℝ) := by
  obtain ⟨s₀, hs₀, Hs⟩ := exists_large
  obtain ⟨C, hC, K, H⟩ := channel_shift
  obtain ⟨C₁, hC₁, H₁⟩ := absorb_osc (K + 1)
  obtain ⟨C₂, hC₂, H₂⟩ := sum_mult_div hd
  obtain ⟨C₃, H₃⟩ := mult_le d hd
  obtain ⟨C₄, hC₄, H₄⟩ := absorb_xi 0
  have hC₃ : 0 ≤ C₃ := by simpa using (H₃ 0).1.trans (H₃ 0).2
  set D : ℝ := 1 + |(jac 0 0)⁻¹| with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨18 * C * C₂ * C₁ + (C₃ * 2 ^ (d - 2) + C₃ * D) * C₄, by positivity, s₀, hs₀,
    fun s hs => ?_⟩
  have hs3 : 3 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hδ := del_mem hs3
  have hl := one_le_log hs3
  have hΛ : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨x₁, hx, hiff, hx1, hx2⟩ := threshold hδ
  have hν (l : ℕ) : 0 ≤ nuu d l / s := div_nonneg (nuu_nonneg hd l) hs0.le
  set V := C * Real.log s ^ K with hV
  have hV0 : 0 ≤ V := by positivity
  set u : ℕ → ℝ := fun l => (jac (del s) ((nuu d l / s) ^ 2))⁻¹ *
    bern2 (1 / 2 + s * Gauss.act (del s) ((nuu d l / s) ^ 2)) with hu
  set w : ℕ → ℝ := fun l => (jac 0 ((nuu d l / s) ^ 2))⁻¹ *
    bern2 (1 / 2 + s * Gauss.act 0 ((nuu d l / s) ^ 2)) with hw
  have invJ {j : ℝ} (h : 1 / 4 ≤ j) : 0 ≤ j⁻¹ ∧ j⁻¹ ≤ 4 :=
    ⟨by positivity, by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith⟩
  -- the channels that are in both sums
  have both (l : ℕ) (hl1 : d = 2 → 1 ≤ l) (h : nuu d l / s < x₁) :
      |u l - w l| ≤ 18 * V * (s ^ 2 * del s) * (1 / (l + 1)) := by
    have hν1 := half_le_nuu hd hl1
    have hL0 : 0 < nuu d l / s := div_pos (lt_of_lt_of_le (by positivity) hν1) hs0
    have hLl : 1 / (2 * s) ≤ nuu d l / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    have hLinv : (nuu d l / s)⁻¹ ≤ 2 * s * (1 / (l + 1)) := by
      rw [inv_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hν1)]
      have h1 : 2 * s * (1 / ((l : ℝ) + 1)) * (((l : ℝ) + 1) / 2) ≤
          2 * s * (1 / ((l : ℝ) + 1)) * nuu d l := by gcongr
      refine le_trans (le_of_eq ?_) h1
      field_simp
    have hk := (hiff _ hL0.le).2 h
    obtain ⟨a1, a2⟩ := H s _ hs3 hLl (h.le.trans hx1) hk
    have j1 := invJ (quarter_le_jac hδ.1.le hL0.le (by have := hδ.1; positivity)
      (h.le.trans hx1) hk.le)
    set q := bern2 (1 / 2 + s * Gauss.act (del s) ((nuu d l / s) ^ 2)) with hq
    set q' := bern2 (1 / 2 + s * Gauss.act 0 ((nuu d l / s) ^ 2)) with hq'
    have b1 : |q - q'| ≤ s * (V * (del s * (nuu d l / s)⁻¹)) := by
      refine (Dyn.abs_bern2_sub_le _ _).trans ?_
      rw [show 1 / 2 + s * Gauss.act (del s) ((nuu d l / s) ^ 2) - (1 / 2 +
        s * Gauss.act 0 ((nuu d l / s) ^ 2)) = s * (Gauss.act (del s) ((nuu d l / s) ^ 2) -
          Gauss.act 0 ((nuu d l / s) ^ 2)) by ring, abs_mul, abs_of_pos hs0]
      gcongr
    have b2 : |q'| ≤ 1 := (Dyn.abs_bern2_le _).trans (by norm_num)
    have e1 : u l - w l = (jac (del s) ((nuu d l / s) ^ 2))⁻¹ * (q - q') +
        ((jac (del s) ((nuu d l / s) ^ 2))⁻¹ - (jac 0 ((nuu d l / s) ^ 2))⁻¹) * q' := by
      simp only [hu, hw]; ring
    set X := V * (del s * (nuu d l / s)⁻¹) with hX
    have hX0 : 0 ≤ X := by have := hδ.1; positivity
    have hXle : X ≤ V * (del s * (2 * s * (1 / (l + 1)))) := by
      have := hδ.1
      rw [hX]; gcongr
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg j1.1]
    have hsX : 1 * X ≤ s * X := mul_le_mul_of_nonneg_right hs1 hX0
    calc _ ≤ 4 * (s * X) + X * 1 := by gcongr; exact j1.2
      _ ≤ 9 * s * X := by linarith
      _ ≤ 9 * s * (V * (del s * (2 * s * (1 / (l + 1))))) := by gcongr
      _ = _ := by ring
  -- the channels that are in `osc` only
  have only (l : ℕ) (h1 : ¬ nuu d l / s < x₁) (h2 : nuu d l / s < Real.exp (-(1 / 2))) :
      |w l| ≤ 1 := by
    have hL0 : 0 < nuu d l / s := hx.1.trans_le (not_lt.1 h1)
    have j1 := invJ (quarter_le_jac le_rfl hL0.le (by positivity) h2.le
      (kmax_nonneg (sq_nonneg _)))
    simp only [hw]
    rw [abs_mul, abs_of_nonneg j1.1]
    calc _ ≤ 4 * (1 / 6 : ℝ) := mul_le_mul j1.2 (Dyn.abs_bern2_le _) (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  -- `d = 2`, `l = 0`
  have low (l : ℕ) (h1 : ¬ (d = 2 → 1 ≤ l)) (h : nuu d l / s < x₁) : l = 0 ∧ |u l - w l| ≤ D := by
    rw [Classical.not_imp, not_le, Nat.lt_one_iff] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have e0 : nuu 2 0 / s = 0 := by simp [nuu]
    have hk := (hiff _ (hν 0)).2 h
    have j1 := invJ (quarter_le_jac hδ.1.le (hν 0) (by rw [e0]; linarith [hδ.1])
      (h.le.trans hx1) hk.le)
    refine ⟨rfl, (abs_sub _ _).trans ?_⟩
    simp only [hu, hw]
    rw [abs_mul, abs_mul, abs_of_nonneg j1.1, e0, hD]
    rw [e0] at j1
    norm_num at j1 ⊢
    have h3 := Dyn.abs_bern2_le (1 / 2 + s * Gauss.act (del s) 0)
    have h4 := Dyn.abs_bern2_le (1 / 2 + s * Gauss.act 0 0)
    norm_num at h3 h4
    have h5 := mul_le_mul j1.2 h3 (abs_nonneg _) (by norm_num)
    have h6 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (jac 0 0)⁻¹)
    have h7 := abs_nonneg (jac 0 0)⁻¹
    rw [abs_inv] at h6 h7
    linarith
  set G := (Finset.range ⌈s⌉₊).filter (fun l => del s < kmax ((nuu d l / s) ^ 2)) with hG
  set G' := (Finset.range ⌈s⌉₊).filter (fun l => nuu d l / s < Real.exp (-(1 / 2))) with hG'
  set E := (Finset.range ⌈s⌉₊).filter (fun l => ¬ nuu d l / s < x₁ ∧
    nuu d l / s < Real.exp (-(1 / 2))) with hE
  have cardE : E.card ≤ 1 := by
    rw [Finset.card_le_one]
    have key (a b : ℕ) (ha : a ∈ E) (hb : b ∈ E) : a ≤ b := by
      have h1 := (Finset.mem_filter.1 ha).2.2
      have h2 := (Finset.mem_filter.1 hb).2.1
      rw [not_lt, le_div_iff₀ hs0] at h2
      rw [div_lt_iff₀ hs0] at h1
      have h3 := Hs s hs
      have h4 : nuu d a - nuu d b = (a : ℝ) - b := by unfold nuu; ring
      have h5 : (Real.exp (-(1 / 2)) - 3 * del s) * s ≤ x₁ * s := by gcongr
      have h6 : (a : ℝ) < b + 1 := by nlinarith
      exact Nat.lt_add_one_iff.1 (by exact_mod_cast h6)
    exact fun a ha b hb => le_antisymm (key a b ha hb) (key b a hb ha)
  have hm (l : ℕ) : 0 ≤ Gauss.mult d l := (H₃ l).1
  have hm' (l : ℕ) (hl' : l ∈ Finset.range ⌈s⌉₊) : Gauss.mult d l ≤ C₃ * (2 * s) ^ (d - 2) := by
    have h4 := lt_of_mem_range hl'
    refine (H₃ l).2.trans ?_
    gcongr
    linarith
  have hm0 : Gauss.mult d 0 ≤ C₃ := by simpa using (H₃ 0).2
  have eG : ∑ l ∈ G, Gauss.mult d l / jac (del s) ((nuu d l / s) ^ 2) *
      bern2 (1 / 2 + s * Gauss.act (del s) ((nuu d l / s) ^ 2)) = ∑ l ∈ G, Gauss.mult d l * u l :=
    Finset.sum_congr rfl fun l _ => by simp only [hu]; ring
  have eG' : ∑ l ∈ G', Gauss.mult d l / jac 0 ((nuu d l / s) ^ 2) *
      bern2 (1 / 2 + s * Gauss.act 0 ((nuu d l / s) ^ 2)) = ∑ l ∈ G', Gauss.mult d l * w l :=
    Finset.sum_congr rfl fun l _ => by simp only [hw]; ring
  have main : |∑ l ∈ G, Gauss.mult d l * u l - ∑ l ∈ G', Gauss.mult d l * w l| ≤
      18 * V * (s ^ 2 * del s) * (C₂ * s ^ (d - 2) * Real.log s) + C₃ * (2 * s) ^ (d - 2) +
        C₃ * D := by
    rw [hG, hG', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range ⌈s⌉₊, (18 * V * (s ^ 2 * del s) * (Gauss.mult d l / (l + 1)) +
          (if ¬ nuu d l / s < x₁ ∧ nuu d l / s < Real.exp (-(1 / 2)) then
            C₃ * (2 * s) ^ (d - 2) else 0) + (if l = 0 then C₃ * D else 0)) := by
          refine Finset.sum_le_sum fun l hl' => ?_
          have p1 : 0 ≤ 18 * V * (s ^ 2 * del s) * (Gauss.mult d l / (l + 1)) := by
            have := hδ.1
            have := hm l
            positivity
          have p2 : 0 ≤ if ¬ nuu d l / s < x₁ ∧ nuu d l / s < Real.exp (-(1 / 2)) then
              C₃ * (2 * s) ^ (d - 2) else 0 := by split_ifs <;> positivity
          have p3 : 0 ≤ if l = 0 then C₃ * D else 0 := by split_ifs <;> positivity
          by_cases h1 : nuu d l / s < x₁
          · rw [ite_eq_left ((hiff _ (hν l)).2 h1), ite_eq_left (h1.trans_le hx1), ← mul_sub,
              abs_mul, abs_of_nonneg (hm l)]
            by_cases h2 : d = 2 → 1 ≤ l
            · have := mul_le_mul_of_nonneg_left (both l h2 h1) (hm l)
              refine this.trans ?_
              have e : Gauss.mult d l * (18 * V * (s ^ 2 * del s) * (1 / ((l : ℝ) + 1))) =
                18 * V * (s ^ 2 * del s) * (Gauss.mult d l / (l + 1)) := by ring
              rw [e]
              linarith
            · obtain ⟨h3, h4⟩ := low l h2 h1
              have p4 : (if l = 0 then C₃ * D else 0) = C₃ * D := ite_eq_left h3
              have h5 : Gauss.mult d l * |u l - w l| ≤ C₃ * D := by
                refine mul_le_mul ?_ h4 (abs_nonneg _) hC₃
                rw [h3]; exact hm0
              rw [p4]
              linarith
          · rw [ite_eq_right (fun h => h1 ((hiff _ (hν l)).1 h)), zero_sub, abs_neg]
            by_cases h2 : nuu d l / s < Real.exp (-(1 / 2))
            · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, abs_mul, abs_of_nonneg (hm l)]
              have h5 : Gauss.mult d l * |w l| ≤ C₃ * (2 * s) ^ (d - 2) * 1 :=
                mul_le_mul (hm' l hl') (only l h1 h2) (abs_nonneg _) (by positivity)
              linarith
            · rw [ite_eq_right h2, abs_zero]
              linarith
      _ = 18 * V * (s ^ 2 * del s) * (∑ l ∈ Finset.range ⌈s⌉₊, Gauss.mult d l / (l + 1)) +
          E.card * (C₃ * (2 * s) ^ (d - 2)) + C₃ * D := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_filter, ← hE, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.2 (Nat.ceil_pos.2 hs0))]
      _ ≤ 18 * V * (s ^ 2 * del s) * (C₂ * s ^ (d - 2) * Real.log s) +
          1 * (C₃ * (2 * s) ^ (d - 2)) + C₃ * D := by
          have := hδ.1
          gcongr
          · exact H₂ s hs3
          · exact_mod_cast cardE
      _ = _ := by rw [one_mul]
  rw [eG, eG', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (s ^ (d - 1))⁻¹)]
  have h1 := H₁ s hs3
  have h4 := H₄ s hs3
  rw [pow_zero, one_mul] at h4
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2 + n - 2 = n by omega] at main ⊢
  rw [show 2 + n - 1 = n + 1 by omega]
  have hn1 : (s ^ (n + 1))⁻¹ ≤ s⁻¹ := by
    gcongr
    exact le_self_pow₀ hs1 (by omega)
  calc _ ≤ (s ^ (n + 1))⁻¹ * (18 * V * (s ^ 2 * del s) * (C₂ * s ^ n * Real.log s) +
        C₃ * (2 * s) ^ n + C₃ * D) := by gcongr
    _ = 18 * C * C₂ * (Real.log s ^ (K + 1) * (s * del s)) + C₃ * 2 ^ n * s⁻¹ +
        C₃ * D * (s ^ (n + 1))⁻¹ := by
        rw [hV, mul_pow, pow_succ s n, pow_succ (Real.log s)]; field_simp
    _ ≤ 18 * C * C₂ * (C₁ * s ^ (-(11 / 20) : ℝ)) + C₃ * 2 ^ n * (C₄ * s ^ (-(11 / 20) : ℝ)) +
        C₃ * D * (C₄ * s ^ (-(11 / 20) : ℝ)) := by
        gcongr
        exact hn1.trans h4
    _ = _ := by ring

end NextOrder.Fourth.G8

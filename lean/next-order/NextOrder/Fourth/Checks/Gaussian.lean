module

public import NextOrder.Fourth.Checks.Integer

/-!
# Theorem G: what follows from one inequality

`GaussianHalfOrder` for the density `e^{-|x|²}` implies the three statements on Gaussian densities:

* `gaussianHalfOrder_of_one`: one `a` is enough, by dilation;
* `gaussianHalfOrder_of_inN`: the same, from a lower bound for the error in terms of `N` and `ρ_N`;
* `gaussianEveryCoefficient_of_halfOrder`: every coefficient of `h⁴` is wrong; the second term is
  right by `gaussianAndPower`;
* `Atomic.gaussianAtomic_of_halfOrder`: Theorem G in atomic units, with two spin states, for real
  and for integer `N`.

The hypothesis of the last two is proved (`Gauss.gaussianHalfOrder` in `Results/Gauss.lean`).  The
theorems without hypothesis are `gaussianEveryCoefficient` and `gaussianAtomic` in
`Results/Main.lean`.

`Atomic.TInf_eq`, `Atomic.T_eq` and the lemmas after them say that the definitions in atomic units
of `NextOrder/Fourth/Statement.lean` agree with those of `NextOrder/AtomicUnits.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-! ### Dilations: one Gaussian is enough -/

/-- `T_h(ρ_N) - B - ... = N · rest ρ (N^{-1/d} h)`. -/
theorem rest_slow (hd : 2 ≤ d) (hρ : InClass .whole ρ) {N h : ℝ} (hN : 0 < N) (hh : 0 < h) :
    rest .whole (slow ρ N) h = N * rest .whole ρ (N ^ (-(1 / d) : ℝ) * h) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 := scalingRelations d hd .whole ρ (.inr hρ) N hN
  have h2 := scalingRelations d hd .whole _ (.inr (hρ.mult (N := (h ^ d)⁻¹) (by positivity))) N hN
  have e1 : slow (mult (h ^ d)⁻¹ ρ) N = mult (h ^ d)⁻¹ (slow ρ N) := rfl
  have e0 : slowGeom d .whole N = .whole := rfl
  rw [e0] at h1 h2
  set k : ℝ := N ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hN _
  have e3 : N ^ (1 - 2 / d : ℝ) = N * k ^ 2 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1; push_cast; ring
  have e4 : mult (k ^ d)⁻¹ (mult (h ^ d)⁻¹ ρ) = mult ((k * h) ^ d)⁻¹ ρ := by
    funext x; simp only [mult, mul_pow, mul_inv]; ring
  rw [rest, rest, semiT, ← e1, h2.1, semiT, e4, h1.2.1, h1.2.2.1, e3, semiT]
  ring

/-- `e^{-a|x|²}` is a dilation of `e^{-|x|²}`. -/
theorem slow_gauss (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    slow (gaussDensity d 1) (a ^ (-(d / 2) : ℝ)) = gaussDensity d a := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  funext x
  rw [slow, ← Real.rpow_mul ha.le, show (-(d / 2 : ℝ) * -(1 / d)) = 1 / 2 by field_simp,
    ← Real.sqrt_eq_rpow, gaussDensity, gaussDensity, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha.le]
  congr 1; ring

/-- It is enough to prove Theorem G for `e^{-|x|²}`. -/
theorem gaussianHalfOrder_of_one
    (h : ∀ d : ℕ, 2 ≤ d → 0 < limsupOrder .whole (gaussDensity d 1) (5 / 2)) :
    GaussianHalfOrder := fun d hd a ha => by
  have hN : 0 < a ^ (-(d / 2) : ℝ) := Real.rpow_pos_of_pos ha _
  obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 (h d hd)
  rw [← slow_gauss (by omega) ha]
  set N := a ^ (-(d / 2) : ℝ)
  set k : ℝ := N ^ (-(1 / d) : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hN _
  have ht : Tendsto (fun h : ℝ => k⁻¹ * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_const_mul k⁻¹).tendsto (0 : ℝ)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact mul_pos (inv_pos.2 hk0) hh
  have h3 := Real.rpow_pos_of_pos hk0 (5 / 2)
  refine pos_limsup_iff.2 ⟨N * k ^ (5 / 2 : ℝ) * ε, by positivity, ?_⟩
  refine ht.frequently (p := fun h : ℝ => N * k ^ (5 / 2 : ℝ) * ε ≤
    rest .whole (slow (gaussDensity d 1) N) h / h ^ (5 / 2 : ℝ))
    ((h1.and_eventually self_mem_nhdsWithin).mono ?_)
  rintro h ⟨h2, hh : 0 < h⟩
  rw [rest_slow hd (inClass_gauss hd one_pos) hN (by positivity), ← hk,
    mul_inv_cancel_left₀ hk0.ne', Real.mul_rpow (by positivity) hh.le, Real.inv_rpow hk0.le]
  have h4 := Real.rpow_pos_of_pos hh (5 / 2)
  calc _ ≤ N * k ^ (5 / 2 : ℝ) * (rest .whole (gaussDensity d 1) h / h ^ (5 / 2 : ℝ)) := by gcongr
    _ = _ := by field_simp

/-- It is enough to prove Theorem G for `e^{-|x|²}` and in terms of `N` and `ρ_N`:
`T(ρ_N) - B(ρ_N) - β_d P(ρ_N) ≥ c N^{1-5/(2d)}` for some `c > 0` and arbitrarily large `N`. -/
theorem gaussianHalfOrder_of_inN
    (h : ∀ d : ℕ, 2 ≤ d → ∃ c > 0, ∀ N₀ : ℝ, ∃ N ≥ N₀, 0 < N ∧ c * N ^ (1 - 5 / (2 * d) : ℝ) ≤
      excess .whole (slow (gaussDensity d 1) N) -
        expectedCoeff d * energyP .whole (slow (gaussDensity d 1) N)) :
    GaussianHalfOrder := gaussianHalfOrder_of_one fun d hd => by
  obtain ⟨c, hc, h1⟩ := h d hd
  refine (pos_limsupOrder_iff_inN hd (inClass_gauss hd one_pos)).2 ⟨c, hc, ?_⟩
  refine frequently_atTop.2 fun N₀ => ?_
  obtain ⟨N, h2, -, h3⟩ := h1 N₀
  refine ⟨N, h2, ?_⟩
  rw [show (1 - 5 / 2 / d : ℝ) = 1 - 5 / (2 * d) by rw [div_div], ← sub_sub]
  exact h3

/-! ### Theorem G -/

/-- **Every coefficient of `h⁴` is wrong for Gaussian densities**, if `GaussianHalfOrder` holds. -/
theorem gaussianEveryCoefficient_of_halfOrder (G : GaussianHalfOrder) : GaussianEveryCoefficient :=
  fun d hd a ha => ⟨(gaussianAndPower d hd).1 a ha,
    orderBelowFour d _ _ _ (by norm_num) (G d hd a ha)⟩

namespace Atomic

/-! ### Atomic units: the definitions agree with `NextOrder/AtomicUnits.lean` -/

open NextOrder.Fourth.Atomic

theorem TInf_eq (ρ : Pos 3 → ℝ) : TInf ρ = AtomicUnits.TInf ρ :=
  (AtomicUnits.TInf_eq_iInf ρ).symm

theorem T_eq (ρ : Pos 3 → ℝ) : T ρ = AtomicUnits.T ρ := by rw [T, TInf_eq]; rfl

theorem scaled_eq : scaled = AtomicUnits.scaled := rfl

theorem cTF_eq : cTF = AtomicUnits.cTF := rfl

theorem bulkInt_eq : bulkInt = AtomicUnits.bulkInt := rfl

theorem gradInt_eq : gradInt = AtomicUnits.gradInt := rfl

theorem gaussian_eq : gaussian = AtomicUnits.gaussian := rfl

/-- `T[ρ_N] - ... = N · rest (ρ/2) (N^{-1/3})`. -/
theorem restN_eq {ρ : Pos 3 → ℝ} (h : AtomicUnits.Regular ρ) {N : ℝ} (hN : 0 < N) :
    restN ρ N = N * rest .whole (mult (1 / 2) ρ) (N ^ (-(1 / (3 : ℕ)) : ℝ)) := by
  rw [← rest_inN (by norm_num) h.half hN, restN, T_eq, scaled_eq, AtomicUnits.T_scaled h hN]
  obtain ⟨-, h2, h3, -⟩ := scalingRelations 3 (by norm_num) .whole _ (.inr h.half) N hN
  rw [h2, h3, AtomicUnits.energyB_half h, AtomicUnits.energyP_half h,
    AtomicUnits.expectedCoeff_three, cTF_eq, bulkInt_eq, gradInt_eq]
  rw [show slowGeom 3 .whole N = .whole from rfl]
  norm_num
  ring

/-- Real `N` and integers. -/
theorem fourthOrderNat_of_real {ρ : Pos 3 → ℝ} {c : ℝ} (h : FourthOrderN ρ c) :
    FourthOrderNat ρ c :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

/-- If the expansion holds for integers with some coefficient, the error is `o(N^{1/6})`. -/
theorem fourthOrderNat_tendsto {ρ : Pos 3 → ℝ} {c : ℝ} (h : FourthOrderNat ρ c) :
    Tendsto (fun N : ℕ => restN ρ N / (N : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
  have h0 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N :=
    (eventually_gt_atTop 0).mono fun N hN => by exact_mod_cast hN
  have h1 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 3) : ℝ) ≠ 0 :=
    h0.mono fun N hN => (Real.rpow_pos_of_pos hN _).ne'
  have h2 := (isLittleO_iff_tendsto' (h1.mono fun N h h' => absurd h' h)).1 h
  have h3 := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h4 := (h2.add_const c).mul h3
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [h0, h1] with N hN h5
  simp only [Function.comp]
  rw [sub_div, mul_div_cancel_right₀ _ h5, sub_add_cancel, div_mul_eq_mul_div, div_eq_div_iff h5
    (Real.rpow_pos_of_pos hN _).ne', mul_assoc, ← Real.rpow_add hN]
  norm_num

/-- **Theorem G for one spin state gives Theorem G in atomic units**, with integers. -/
theorem gaussianAtomic_of_halfOrder (G : GaussianHalfOrder) : GaussianAtomic := fun a ha => by
  obtain ⟨hB, h1, ⟨h2, h3, h4, h5⟩, h6, -⟩ := AtomicUnits.gaussian_expected ha
  have hR : AtomicUnits.Regular (gaussian a) := hB.regular
  have hσ := inClass_gauss (d := 3) (by norm_num) ha
  have hα : 0 < 1 / 2 * (a / Real.pi) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_pos_of_pos (div_pos ha Real.pi_pos) (3 / 2 : ℝ)
    positivity
  have e : mult (1 / 2) (gaussian a) =
      mult (1 / 2 * (a / Real.pi) ^ (3 / 2 : ℝ)) (gaussDensity 3 a) := by
    funext x; simp only [mult, gaussian, gaussDensity]; ring
  have p1 : 0 < limsupOrder .whole (mult (1 / 2) (gaussian a)) (5 / 2) := by
    rw [e]; exact pos_limsupOrder_mult (by norm_num) hσ hα (G 3 (by norm_num) a ha)
  have q1 {N : ℝ} (hN : 0 < N) : rest .whole (mult (1 / 2) (gaussian a))
      (N ^ (-(1 / (3 : ℕ)) : ℝ)) / (N ^ (-(1 / (3 : ℕ)) : ℝ)) ^ (5 / 2 : ℝ) =
        restN (gaussian a) N / N ^ (1 / 6 : ℝ) := by
    have h7 : N ^ (1 / 6 : ℝ) = N * (N ^ (-(1 / (3 : ℕ)) : ℝ)) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_mul hN.le]
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      norm_num
    rw [restN_eq hR hN, h7, mul_div_mul_left _ _ hN.ne']
  have p2 : 0 < limsup (fun N : ℕ => ((restN (gaussian a) N / (N : ℝ) ^ (1 / 6 : ℝ) : ℝ) :
      EReal)) atTop := by
    refine (pos_limsup_nat (by norm_num) hR.half (by norm_num) p1).trans_eq ?_
    refine limsup_congr ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [q1 (N := N) (by exact_mod_cast hN)]
  have p3 : 0 < limsup (fun N : ℝ => ((restN (gaussian a) N / N ^ (1 / 6 : ℝ) : ℝ) :
      EReal)) atTop := by
    obtain ⟨ε, hε, h7⟩ := pos_limsup_iff.1 p2
    exact pos_limsup_iff.2 ⟨ε, hε, (tendsto_natCast_atTop_atTop (R := ℝ)).frequently h7⟩
  have p4 (c : ℝ) : ¬ FourthOrderNat (gaussian a) c := fun h => by
    have h7 := ((continuous_coe_real_ereal.tendsto 0).comp (fourthOrderNat_tendsto h)).limsup_eq
    exact p2.ne' h7
  refine ⟨⟨h1, fun N hN => ?_, h3, h4, h5⟩, ?_,
    fun c => ⟨fun h => p4 c (fourthOrderNat_of_real h), p4 c⟩, p3, p2⟩
  · rw [TInf_eq]; exact h2 N hN
  · refine h6.congr (fun N => ?_) fun _ => rfl
    rw [restN, T_eq]; rfl

end Atomic

end NextOrder.Fourth.Checks

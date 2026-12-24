module

public import NextOrder.Fourth.Results.Main

/-!
# Two supplements to the lists of the fourth-order part

The statement file `NextOrder/Fourth/Statement.lean` was not extended after its review.  These facts
were asked for in the reviews (`reviews/FOURTH-MEANING.md`, `reviews/STATEMENT4-paper.md`).

* `Gauss.gaussian_integer_halfOrder`, `Gauss.gaussian_integer_everyCoefficient`: **Theorem G along
  integer particle numbers**, for every `d ≥ 2` (in `FourthTargets` this is contained only for
  `d = 3`, in atomic units).  The sequence is `h = (n/M)^{-1/d}`, `n ∈ ℕ`, `n → ∞`; with `M = ∫ρ`
  these are the `h` for which the number `h^{-d} ∫ρ` of particles is an integer.  That the second
  term is right along this sequence is contained in `gaussianEveryCoefficient`, for all real `h`.
* `hodgesCoeff_pos`: **`T₄ > 0`** for `d = 3` and every smooth positive periodic density that is not
  constant.  So for these densities the expansion of Theorem E has a third term.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Asymptotics Topology
open Kinetic (Pos)

namespace NextOrder.Fourth

namespace Gauss

variable {d : ℕ}

/-- `limsup h^{-5/2} (T_h(ρ) - B(ρ) - h² β_d P(ρ)) > 0` for `ρ = e^{-a|x|²}` and `h → 0` along
`h = (n/M)^{-1/d}`, `n ∈ ℕ`. -/
theorem gaussian_integer_halfOrder (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : 0 < M) :
    0 < limsup (fun n : ℕ => ((rest .whole (gaussDensity d a) ((n / M : ℝ) ^ (-(1 / d) : ℝ)) /
        ((n / M : ℝ) ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ) : ℝ) : EReal)) atTop :=
  Checks.integersSuffice d hd _ (inClass_gauss hd ha) (5 / 2) M (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith) hM (gaussianHalfOrder d hd a ha)

/-- For no real number `c` is `T_h(ρ) = B(ρ) + h² β_d P(ρ) + c h⁴ + o(h⁴)` true for `ρ = e^{-a|x|²}`
and `h → 0` along `h = (n/M)^{-1/d}`, `n ∈ ℕ`. -/
theorem gaussian_integer_everyCoefficient (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : 0 < M)
    (c : ℝ) :
    ¬ (fun n : ℕ => rest .whole (gaussDensity d a) ((n / M : ℝ) ^ (-(1 / d) : ℝ))
        - c * ((n / M : ℝ) ^ (-(1 / d) : ℝ)) ^ 4) =o[atTop]
        fun n : ℕ => ((n / M : ℝ) ^ (-(1 / d) : ℝ)) ^ 4 := by
  intro H
  have key := gaussian_integer_halfOrder hd ha hM
  have t0 : Tendsto (fun n : ℕ => ((n / M : ℝ) ^ (-(1 / d) : ℝ))) atTop (𝓝[>] 0) :=
    (Checks.tendsto_rpow_neg_inv (by omega)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hM)
  set k : ℕ → ℝ := fun n => ((n / M : ℝ) ^ (-(1 / d) : ℝ)) with hk
  have hpos : ∀ᶠ n in atTop, 0 < k n := t0.eventually self_mem_nhdsWithin
  have t1 : Tendsto k atTop (𝓝 0) := t0.mono_right nhdsWithin_le_nhds
  -- the quotient by `h⁴` would converge, so the one by `h^{5/2}` would tend to `0`
  have h4 : Tendsto (fun n => rest .whole (gaussDensity d a) (k n) / k n ^ 4) atTop (𝓝 c) := by
    have := (isLittleO_iff_tendsto' (hpos.mono fun n hn h => absurd h (by positivity))).1 H
    have h5 := this.add_const c
    rw [zero_add] at h5
    refine h5.congr' (hpos.mono fun n hn => ?_)
    have : k n ^ 4 ≠ 0 := by positivity
    show (rest .whole (gaussDensity d a) (k n) - c * k n ^ 4) / k n ^ 4 + c = _
    field_simp; ring
  have h6 : Tendsto (fun n => k n ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (3 / 2) (.inr (by norm_num))).tendsto.comp t1
    rw [Real.zero_rpow (by norm_num)] at this
    exact this
  have h7 : Tendsto (fun n => rest .whole (gaussDensity d a) (k n) / k n ^ (5 / 2 : ℝ)) atTop
      (𝓝 0) := by
    have := h4.mul h6
    rw [mul_zero] at this
    refine this.congr' (hpos.mono fun n hn => ?_)
    have e : k n ^ 4 = k n ^ (5 / 2 : ℝ) * k n ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hn, ← Real.rpow_natCast]; norm_num
    have := Real.rpow_pos_of_pos hn (3 / 2)
    have := Real.rpow_pos_of_pos hn (5 / 2)
    rw [e]; field_simp
  exact key.ne' ((continuous_coe_real_ereal.tendsto 0).comp h7).limsup_eq

end Gauss

/-- **`T₄(ρ) > 0`** for `d = 3` and every periodic density of the class that is not constant.

Proof.  With `u = Δρ/ρ` and `v = |∇ρ|²/ρ²` the integrand is `ρ^{1/3} (u² - (9/8) u v + v²/3)`, and
`u² - (9/8) u v + v²/3 = (u - (9/16) v)² + (1/3 - 81/256) v² ≥ v²/100`.  If the integral were `0`,
then `∇ρ = 0` almost everywhere, so `P(ρ) = 0`, and `ρ` would be constant. -/
theorem hodgesCoeff_pos {Λ : ℝ} {ρ : Pos 3 → ℝ} (hρ : InClass (.periodic Λ) ρ)
    (hne : ∃ x y, ρ x ≠ ρ y) : 0 < hodgesCoeff (.periodic Λ) ρ := by
  refine lt_of_le_of_ne (Checks.hodgesVanishes.2.2 _ ρ hρ.pos) fun h0 => ?_
  refine (energyP_pos hρ hne).ne' ?_
  have hc : ((3 : ℕ) - 2 : ℝ) * ((3 : ℕ) + 1) / (360 * (3 : ℕ)) * L0 3 ^ (2 / (3 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < L0 3 := by rw [AtomicUnits.L0_three]; positivity
    have := Real.rpow_pos_of_pos this (2 / (3 : ℕ) : ℝ)
    norm_num
    exact this.ne'
  have h1 : ∫ x in Geom.cell 3 (.periodic Λ), hodgesDensity ρ x = 0 :=
    (mul_eq_zero.1 h0.symm).resolve_left hc
  have hq (x : Pos 3) : 1 / 100 * (ρ x ^ (1 - 2 / (3 : ℕ) : ℝ) * (‖gradient ρ x‖ / ρ x) ^ 4) ≤
      hodgesDensity ρ x := by
    have h2 := Real.rpow_pos_of_pos (hρ.pos x) (1 - 2 / (3 : ℕ) : ℝ)
    rw [hodgesDensity, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h2.le
    push_cast
    nlinarith [sq_nonneg (lap ρ x / ρ x - 9 / 16 * (‖gradient ρ x‖ / ρ x) ^ 2),
      sq_nonneg ((‖gradient ρ x‖ / ρ x) ^ 2)]
  have hn : 0 ≤ hodgesDensity ρ := fun x => le_trans (by have := hρ.pos x; positivity) (hq x)
  have h3 := (integral_eq_zero_iff_of_nonneg hn (Checks.hodgesFinite.1 3 Λ ρ hρ)).1 h1
  rw [energyP_eq_gradR hρ, gradR]
  refine integral_eq_zero_of_ae (h3.mono fun x hx => ?_)
  have h4 := hq x
  rw [hx] at h4
  have h5 := Real.rpow_pos_of_pos (hρ.pos x) (1 - 2 / (3 : ℕ) : ℝ)
  have h6 : (‖gradient ρ x‖ / ρ x) ^ 4 = 0 := by
    have h7 : 0 ≤ (‖gradient ρ x‖ / ρ x) ^ 4 := by positivity
    have h8 : (0 : Pos 3 → ℝ) x = 0 := rfl
    rw [h8] at h4
    nlinarith
  have h7 : ‖gradient ρ x‖ = 0 := by
    have := pow_eq_zero_iff (by norm_num : 4 ≠ 0) |>.1 h6
    exact (div_eq_zero_iff.1 this).resolve_right (hρ.pos x).ne'
  change ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) = 0
  rw [← Dyn.norm_gradient, h7]; simp

end NextOrder.Fourth

module

public import NextOrder.Fourth.Checks.Coefficient
public import NextOrder.IntegerParticles

/-!
# The expansion: orders of the error, particle numbers, the second term

Proofs of the facts about `rest`, `FourthOrder` and `limsupOrder` that `FourthAuxiliary` lists:

* `orderBelowFour`: a positive limsup of the order `κ < 4` excludes every coefficient of `h⁴`;
* `orderFour`: if the expansion holds with the coefficient `c`, then `limsupOrder g ρ 4 = c`;
* `inParticleNumbers`: the expansion in terms of `N` and `ρ_N`;
* `secondOrderMeans`: `ExpectedTerm g ρ` if and only if `rest g ρ h = o(h²)`;
* `secondOrderFirst`: an expansion through `h⁴` needs the right second term.

`pos_limsup_iff` and `pos_limsupOrder_iff_inN` are the forms in which a lower bound is used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-- The expansion holds with `c` if and only if `rest / h⁴ → c`. -/
theorem fourthOrder_iff {c : ℝ} :
    FourthOrder g ρ c ↔ Tendsto (fun h : ℝ => rest g ρ h / h ^ 4) (𝓝[>] 0) (𝓝 c) := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ 4 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    positivity
  rw [FourthOrder, isLittleO_iff_tendsto' (h0.mono fun h h1 h2 => absurd h2 h1),
    ← tendsto_sub_nhds_zero_iff (x := c)]
  refine tendsto_congr' (h0.mono fun h h1 => ?_)
  simp only [sub_div, mul_div_cancel_right₀ _ h1]

/-- If the limit exists, it is the limsup. -/
theorem limsupOrder_eq {κ c : ℝ}
    (h : Tendsto (fun h : ℝ => rest g ρ h / h ^ κ) (𝓝[>] 0) (𝓝 c)) : limsupOrder g ρ κ = c :=
  ((continuous_coe_real_ereal.tendsto c).comp h).limsup_eq

/-- The limsup of the order `4` is the coefficient, if there is one. -/
theorem orderFour : OrderFour := fun d g ρ c h => by
  refine limsupOrder_eq ((fourthOrder_iff.1 h).congr fun h => ?_)
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

/-- If the expansion holds with some coefficient, then `rest` is `o(h^κ)` for `κ < 4`. -/
theorem limsupOrder_of_fourthOrder {κ c : ℝ} (hκ : κ < 4) (h : FourthOrder g ρ c) :
    limsupOrder g ρ κ = 0 := by
  have h1 : Tendsto (fun h : ℝ => h ^ (4 - κ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (4 - κ) (.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (fourthOrder_iff.1 h).mul h1
  rw [mul_zero] at h2
  refine (limsupOrder_eq (c := 0) (h2.congr' ?_)).trans (by simp)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Real.rpow_sub hh, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have := Real.rpow_pos_of_pos hh κ
  field_simp

/-- **An error of an order `κ < 4` excludes every coefficient.** -/
theorem orderBelowFour : OrderBelowFour := fun _ _ _ _ hκ h _ hc =>
  h.ne' (limsupOrder_of_fourthOrder hκ hc)

/-! ### Positive limits superior -/

/-- `limsup f > 0` in `[-∞,∞]` means that `f ≥ ε` infinitely often, for some `ε > 0`. -/
theorem pos_limsup_iff {ι : Type*} {l : Filter ι} {f : ι → ℝ} :
    0 < limsup (fun i => ((f i : ℝ) : EReal)) l ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in l, ε ≤ f i := by
  constructor
  · intro h
    obtain ⟨ε, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨ε, by exact_mod_cast h1, (frequently_lt_of_lt_limsup (by isBoundedDefault) h2).mono
      fun i hi => ?_⟩
    exact_mod_cast hi.le
  · rintro ⟨ε, h1, h2⟩
    refine lt_of_lt_of_le (by exact_mod_cast h1 : (0 : EReal) < ε)
      (le_limsup_of_frequently_le (h2.mono fun i hi => ?_) (by isBoundedDefault))
    exact_mod_cast hi

/-! ### Particle numbers -/

theorem tendsto_rpow_neg_inv (hd : 1 ≤ d) :
    Tendsto (fun N : ℝ => N ^ (-(1 / d) : ℝ)) atTop (𝓝[>] 0) := by
  have h : (0 : ℝ) < 1 / d := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_rpow_neg_atTop h, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact Real.rpow_pos_of_pos hN _

theorem tendsto_inv_pow (hd : 1 ≤ d) : Tendsto (fun h : ℝ => (h ^ d)⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun h : ℝ => h ^ d) (𝓝 0) (𝓝 0) := by
      simpa [show d ≠ 0 by omega] using (continuous_pow d).tendsto (0 : ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact pow_pos hh d

/-- `N^{-1/d} = h` for `N = h^{-d}`. -/
theorem inv_pow_rpow (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) : ((h ^ d)⁻¹ : ℝ) ^ (-(1 / d) : ℝ) = h := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le,
    show (-(d : ℝ) * -(1 / d)) = 1 by field_simp, Real.rpow_one]

/-- A limit `h ↓ 0` is a limit `N → ∞` with `h = N^{-1/d}`. -/
theorem tendsto_iff_inN (hd : 1 ≤ d) {F : ℝ → ℝ} {l : Filter ℝ} :
    Tendsto F (𝓝[>] 0) l ↔ Tendsto (fun N : ℝ => F (N ^ (-(1 / d) : ℝ))) atTop l := by
  refine ⟨fun h => h.comp (tendsto_rpow_neg_inv hd), fun h => ?_⟩
  refine (h.comp (tendsto_inv_pow hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp, inv_pow_rpow hd hh]

/-- `T(ρ_N) - B(ρ_N) - β_d P(ρ_N) = N · rest`, at `h = N^{-1/d}`. -/
theorem rest_inN (hd : 2 ≤ d) (hρ : InClass g ρ) {N : ℝ} (hN : 0 < N) :
    energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
      expectedCoeff d * energyP (slowGeom d g N) (slow ρ N)) =
      N * rest g ρ (N ^ (-(1 / d) : ℝ)) := by
  obtain ⟨h1, h2, h3, -⟩ := scalingRelations d hd g ρ (.inr hρ) N hN
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have e : N ^ (1 - 2 / d : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1; push_cast; ring
  rw [h1, h2, h3, e, rest]
  ring

/-- **A positive limsup in terms of `N`**: `limsupOrder g ρ κ > 0` if and only if for some `c > 0`
and arbitrarily large `N` the error of the first two terms for `ρ_N` is at least `c N^{1-κ/d}`. -/
theorem pos_limsupOrder_iff_inN (hd : 2 ≤ d) (hρ : InClass g ρ) {κ : ℝ} :
    0 < limsupOrder g ρ κ ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℝ in atTop, c * N ^ (1 - κ / d : ℝ) ≤
      energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
        expectedCoeff d * energyP (slowGeom d g N) (slow ρ N)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have key : ∀ N : ℝ, 0 < N → ∀ c : ℝ, (c * N ^ (1 - κ / d : ℝ) ≤
      energyT (slowGeom d g N) (slow ρ N) - (energyB (slowGeom d g N) (slow ρ N) +
        expectedCoeff d * energyP (slowGeom d g N) (slow ρ N)) ↔
      c ≤ rest g ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ κ) := fun N hN c => by
    have e : N ^ (1 - κ / d : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ κ := by
      rw [← Real.rpow_mul hN.le]
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1; ring
    have h2 : 0 < (N ^ (-(1 / d) : ℝ)) ^ κ := by positivity
    rw [rest_inN hd hρ hN, le_div_iff₀ h2, e]
    constructor <;> intro h
    · refine le_of_mul_le_mul_left ?_ hN
      linarith
    · calc _ = N * (c * (N ^ (-(1 / d) : ℝ)) ^ κ) := by ring
        _ ≤ _ := by gcongr
  rw [limsupOrder, pos_limsup_iff]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ((tendsto_inv_pow (by omega : 1 ≤ d)).frequently
      (p := fun N : ℝ => c ≤ rest g ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ κ)
      ((h.and_eventually self_mem_nhdsWithin).mono ?_)).and_eventually (eventually_gt_atTop 0)
      |>.mono fun N h => (key N h.2 c).2 h.1
    rintro h ⟨h1, hh : 0 < h⟩
    rwa [inv_pow_rpow (by omega) hh]
  · intro h
    exact (tendsto_rpow_neg_inv (by omega : 1 ≤ d)).frequently
      ((h.and_eventually (eventually_gt_atTop 0)).mono fun N h => (key N h.2 c).1 h.1)

/-- **`FourthOrder` in terms of `N` and `ρ_N`.** -/
theorem inParticleNumbers : InParticleNumbers := fun d hd g ρ hρ c => by
  have h0 : ∀ᶠ N : ℝ in atTop, N ^ (1 - 4 / d : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (Real.rpow_pos_of_pos hN _).ne'
  rw [fourthOrder_iff, tendsto_iff_inN (by omega : 1 ≤ d),
    isLittleO_iff_tendsto' (h0.mono fun h h1 h2 => absurd h2 h1), ← tendsto_sub_nhds_zero_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hs := Real.rpow_pos_of_pos hN (-(1 / d) : ℝ)
  have e : N ^ (1 - 4 / d : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1; push_cast; ring
  rw [← sub_sub, rest_inN hd hρ hN, e]
  field_simp

/-! ### The second order -/

/-- For a constant density all is exact. -/
theorem expectedTerm_const (hd : 2 ≤ d) {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    ExpectedTerm (.periodic Λ) (fun _ : Pos d => c) := by
  refine (isLittleO_zero _ _).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨-, h1, h2⟩ := constantDensity d hd (N ^ (1 / d : ℝ) * Λ) c
    (mul_pos (Real.rpow_pos_of_pos hN _) hΛ) hc
  change 0 = energyT (.periodic (N ^ (1 / d : ℝ) * Λ)) (fun _ : Pos d => c) -
    energyB (.periodic (N ^ (1 / d : ℝ) * Λ)) (fun _ : Pos d => c) -
    expectedCoeff d * energyP (.periodic (N ^ (1 / d : ℝ) * Λ)) (fun _ : Pos d => c)
  rw [h1, h2]; ring

theorem InClass.const_or_ne (hd : 1 ≤ d) (hρ : InClass g ρ) :
    (∃ Λ c : ℝ, 0 < Λ ∧ 0 < c ∧ g = .periodic Λ ∧ ρ = fun _ => c) ∨ ∃ x y, ρ x ≠ ρ y := by
  by_cases h : ∃ x y, ρ x ≠ ρ y
  · exact .inr h
  push Not at h
  cases g with
  | whole => obtain ⟨x, y, hxy⟩ := hρ.exists_ne hd; exact absurd (h x y) hxy
  | periodic Λ => exact .inl ⟨Λ, ρ 0, hρ.geom.1, hρ.pos 0, rfl, funext fun x => h x 0⟩

/-- For a constant density nothing is left after `B`. -/
theorem rest_const (hd : 2 ≤ d) {Λ c h : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (hh : 0 < h) :
    rest (.periodic Λ) (fun _ : Pos d => c) h = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hN : 0 < (h ^ d)⁻¹ := by positivity
  obtain ⟨-, h1, -⟩ := constantDensity d hd Λ c hΛ hc
  obtain ⟨-, -, h2⟩ := constantDensity d hd Λ ((h ^ d)⁻¹ * c) hΛ (mul_pos hN hc)
  have h3 := (Loc.energies_mult (.periodic Λ) (fun _ : Pos d => c) hN).1
  have e1 : mult (h ^ d)⁻¹ (fun _ : Pos d => c) = fun _ => (h ^ d)⁻¹ * c := rfl
  have e2 : h ^ (d + 2) * ((h ^ d)⁻¹ : ℝ) ^ (1 + 2 / d : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh]
    rw [show (((d + 2 : ℕ) : ℝ) + -(d : ℝ) * (1 + 2 / d)) = 0 by push_cast; field_simp; ring,
      Real.rpow_zero]
  rw [rest, semiT, e1, h2, ← e1, h3, h1, ← mul_assoc, e2]
  ring

/-- **The second term is right if and only if `rest = o(h²)`.** -/
theorem secondOrderMeans : SecondOrderMeans := fun d hd g ρ hρ => by
  rcases InClass.const_or_ne (by omega) hρ with ⟨Λ, c, hΛ, hc, rfl, rfl⟩ | hne
  · refine iff_of_true (expectedTerm_const hd hΛ hc) ((isLittleO_zero _ _).congr' ?_ .rfl)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using (rest_const hd hΛ hc hh).symm
  have hP := energyP_pos hρ hne
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    positivity
  rw [expectedTerm_iff_ratio hd (.inr hρ) hP,
    isLittleO_iff_tendsto' (h0.mono fun h h1 h2 => absurd h2 h1),
    tendsto_iff_inN (by omega : 1 ≤ d)]
  have e : ∀ᶠ N : ℝ in atTop, rest g ρ (N ^ (-(1 / d) : ℝ)) / (N ^ (-(1 / d) : ℝ)) ^ 2 =
      energyP g ρ * (ratio g ρ N - expectedCoeff d) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hs := Real.rpow_pos_of_pos hN (-(1 / d) : ℝ)
    rw [(scalingRelations d hd g ρ (.inr hρ) N hN).2.2.2.2, rest]
    field_simp
    ring
  rw [tendsto_congr' e, ← tendsto_sub_nhds_zero_iff (x := expectedCoeff d)]
  constructor <;> intro h
  · simpa using h.const_mul (energyP g ρ)
  · simpa [hP.ne'] using h.const_mul (energyP g ρ)⁻¹

/-- **An expansion through `h⁴` needs the right second term.** -/
theorem secondOrderFirst : SecondOrderFirst := fun d hd g ρ hρ c h => by
  have h1 : (fun h : ℝ => h ^ 4) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 4)).mono nhdsWithin_le_nhds
  refine (secondOrderMeans d hd g ρ hρ).2 (((h.trans h1).add (h1.const_mul_left c)).congr
    (fun h => ?_) fun _ => rfl)
  ring

end NextOrder.Fourth.Checks

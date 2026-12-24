module

public import NextOrder.OneTheorem.Checks.Class
public import NextOrder.Det.Whole

/-!
# The limits for determinants, and what the main proposition says

* `limitsMean`: `detNhdsZero .whole ρ` and `detAtTop .whole ρ` in elementary terms;
* `finiteWhole`: all energies are finite;
* `upperBoundDet_iff_inN`, `upperBoundMeans`: the forms of `T_{S,h}(ρ) ≤ T_h(ρ) + o(h²)`;
* `upperBoundDet_iff_all`, `upperBoundDet_one`: outside of the class of the paper this proposition
  can be true for an empty reason, because an infinite `T_S` has the real value `0`.

The first three items are proved for all densities of the class `InClass .whole` of the paper.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d : ℕ} {ρ : Pos d → ℝ}

/-! ## Integer particle numbers -/

/-- `∫ cρ` is an integer in the sense of `IntegerMass` if and only if `c ∫ρ` is one. -/
theorem integerMass_mult_iff_integral (hρ : InClass .whole ρ) {c : ℝ} (hc : 0 < c) :
    Geom.whole.IntegerMass (mult c ρ) ↔ ∃ n : ℕ, c * ∫ x, ρ x = n := by
  have h1 : ∫⁻ x, ENNReal.ofReal (mult c ρ x) = ENNReal.ofReal (c * ∫ x, ρ x) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (hρ.isH1Density.integrable.const_mul c) (.of_forall fun x => mul_nonneg hc.le (hρ.pos x).le)]
    rfl
  have h2 := mul_pos hc hρ.mass_pos
  refine exists_congr fun n => ?_
  rw [h1]
  constructor
  · intro h
    have h3 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal h2.le, ENNReal.toReal_natCast] at h3
  · intro h
    rw [h, ENNReal.ofReal_natCast]

theorem integerMass_slow_iff (hd : 1 ≤ d) (hρ : InClass .whole ρ) {N : ℝ} (hN : 0 < N) :
    Geom.whole.IntegerMass (slow ρ N) ↔ ∃ n : ℕ, N * ∫ x, ρ x = n := by
  rw [← integerMass_mult_iff_integral hρ hN]
  exact (integerMass_mult_iff hd .whole ρ hN).symm

/-- `h ↓ 0` for determinants. -/
theorem eventually_detNhdsZero (hρ : InClass .whole ρ) (p : ℝ → Prop) :
    (∀ᶠ h in detNhdsZero .whole ρ, p h) ↔
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ n : ℕ, (h ^ d)⁻¹ * ∫ x, ρ x = n → p h := by
  rw [detNhdsZero, eventually_inf_principal, (nhdsGT_basis (0 : ℝ)).eventually_iff]
  refine exists_congr fun h₀ => and_congr_right fun _ => ⟨fun h1 h h2 h3 n hn => ?_,
    fun h1 h h2 h3 => ?_⟩
  · exact h1 ⟨h2, h3⟩ ((integerMass_mult_iff_integral hρ (by positivity)).2 ⟨n, hn⟩)
  · have h4 : 0 < h := h2.1
    obtain ⟨n, hn⟩ := (integerMass_mult_iff_integral hρ (by positivity)).1 h3
    exact h1 h h4 h2.2 n hn

/-- `N → ∞` for determinants, both settings. -/
theorem eventually_detAtTop (g : Geom) (ρ : Pos d → ℝ) (p : ℝ → Prop) :
    (∀ᶠ N in detAtTop g ρ, p N) ↔
      ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → (slowGeom d g N).IntegerMass (slow ρ N) → p N := by
  rw [detAtTop, eventually_inf_principal, eventually_atTop]
  constructor
  · rintro ⟨N₀, h⟩
    exact ⟨max N₀ 1, by positivity, fun N hN => h N ((le_max_left _ _).trans hN)⟩
  · rintro ⟨N₀, -, h⟩
    exact ⟨N₀, h⟩

/-- **The limits for determinants in elementary terms.** -/
theorem limitsMean_of_inClass (hd : 1 ≤ d) (hρ : InClass .whole ρ) :
    (Integrable ρ ∧ 0 < ∫ x, ρ x ∧ (detAtTop .whole ρ).NeBot ∧ (detNhdsZero .whole ρ).NeBot) ∧
    (∀ p : ℝ → Prop, (∀ᶠ h in detNhdsZero .whole ρ, p h) ↔
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ n : ℕ, (h ^ d)⁻¹ * ∫ x, ρ x = n → p h) ∧
    ∀ p : ℝ → Prop, (∀ᶠ N in detAtTop .whole ρ, p N) ↔
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ n : ℕ, N * ∫ x, ρ x = n → p N := by
  obtain ⟨-, -, h1, h2⟩ := (finiteDet d hd ρ).2 hρ
  refine ⟨⟨hρ.isH1Density.integrable, hρ.mass_pos, h1, h2⟩, eventually_detNhdsZero hρ, fun p => ?_⟩
  rw [eventually_detAtTop]
  constructor
  · rintro ⟨N₀, h0, h⟩
    exact ⟨N₀, fun N hN n hn => h N hN ((integerMass_slow_iff hd hρ (h0.trans_le hN)).2 ⟨n, hn⟩)⟩
  · rintro ⟨N₀, h⟩
    refine ⟨max N₀ 1, by positivity, fun N hN h3 => ?_⟩
    have h4 : 0 < N := one_pos.trans_le ((le_max_right _ _).trans hN)
    obtain ⟨n, hn⟩ := (integerMass_slow_iff hd hρ h4).1 h3
    exact h N ((le_max_left _ _).trans hN) n hn

theorem limitsMean : LimitsMean := fun _ hd _ hρ => limitsMean_of_inClass hd hρ.inClass

/-! ## The energies are finite -/

theorem finiteWhole : FiniteWhole := fun d hd ρ h => by
  have hρ := h.inClass
  obtain ⟨h1, h2, -⟩ := (finiteDet d (by omega) ρ).2 hρ
  obtain ⟨h3, h4, -⟩ := expansion d hd .whole ρ hρ
  exact ⟨h3, fun N hN => ⟨(expansionInN d hd .whole ρ hρ).2.1 N hN, h1 N hN⟩,
    fun t ht => ⟨h4 t ht, h2 t ht⟩⟩

/-! ## The forms of the main proposition -/

/-- The main proposition in terms of `N`: `T_S(ρ_N) ≤ T(ρ_N) + o(N^{1-2/d})`. -/
theorem upperBoundDet_iff_inN (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    UpperBoundDet ρ ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in detAtTop .whole ρ,
      energyTDet .whole (slow ρ N) ≤ energyT .whole (slow ρ N) + ε * N ^ (1 - 2 / d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  refine forall₂_congr fun ε _ => ?_
  rw [detNhdsZero_eq_map hd1, eventually_map]
  refine eventually_congr (((eventually_gt_atTop 0).filter_mono (detAtTop_le .whole ρ)).mono
    fun N hN => ?_)
  have h1 : energyTDet .whole (slow ρ N) = _ := (scaling_whole hd1 ρ hN).1
  have h2 : energyT .whole (slow ρ N) = _ := (scalingRelations d hd .whole ρ (.inr hρ) N hN).1
  rw [h1, h2, (scaling_powers hd1 hN).2.2, ← mul_le_mul_iff_right₀ hN]
  ring_nf

/-- The energies as elements of `[0,∞]` and as real numbers. -/
theorem kineticDetE_le_iff (hd : 2 ≤ d) (hρ : InClass .whole ρ) {N a : ℝ} (hN : 0 < N)
    (ha : 0 ≤ a) (h : Geom.whole.IntegerMass (slow ρ N)) :
    kineticDetE .whole (slow ρ N) ≤ kineticE .whole (slow ρ N) + ENNReal.ofReal a ↔
      energyTDet .whole (slow ρ N) ≤ energyT .whole (slow ρ N) + a := by
  have h1 := ((finiteDet d (by omega) ρ).2 hρ).1 N hN h
  have h2 : kineticE .whole (slow ρ N) ≠ ⊤ := ((expansionInN d hd .whole ρ hρ).2.1 N hN).1
  rw [energyTDet, energyT, ← ENNReal.toReal_ofReal ha,
    ← ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_le_toReal h1 (ENNReal.add_ne_top.2 ⟨h2, ENNReal.ofReal_ne_top⟩)]

/-- **The main proposition in terms of orbitals.** -/
theorem upperBoundDet_iff_orbitals (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    UpperBoundDet ρ ↔ OrbitalsBelow ρ := by
  have hd1 : 1 ≤ d := by omega
  have hM := hρ.mass_pos
  rw [upperBoundDet_iff_inN hd hρ]
  simp only [(particleNumbers d hd1 ρ hρ).1, eventually_map, eventually_atTop]
  -- facts for the numbers `N = n/∫ρ`
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) / ∫ x, ρ x := fun n hn =>
    div_pos (by exact_mod_cast hn) hM
  have hint : ∀ n : ℕ, 1 ≤ n → ∫⁻ x, ENNReal.ofReal (slow ρ (n / ∫ x, ρ x) x) = n := fun n hn => by
    rw [lintegral_slow hd1 hρ.isH1Density.integrable (fun x => (hρ.pos x).le) (hpos n hn),
      div_mul_cancel₀ _ hM.ne', ENNReal.ofReal_natCast]
  constructor
  · intro h ε hε
    obtain ⟨n₀, h1⟩ := h (ε / 2) (half_pos hε)
    refine ⟨max n₀ 1, fun n hn N hN' => ?_⟩
    have hn1 := (le_max_right _ _).trans hn
    have hN := hpos n hn1
    have h2 := h1 n ((le_max_left _ _).trans hn)
    have h3 := hint n hn1
    rw [← hN'] at hN h2 h3
    have hp : 0 < N ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN _
    rw [← kineticDetE_le_iff hd hρ hN (by positivity) ⟨n, h3⟩] at h2
    have h4 : kineticE .whole (slow ρ N) ≠ ⊤ := ((expansionInN d hd .whole ρ hρ).2.1 N hN).1
    have h5 : kineticDetE .whole (slow ρ N) <
        kineticE .whole (slow ρ N) + ENNReal.ofReal (ε * N ^ (1 - 2 / d : ℝ)) := by
      refine h2.trans_lt (ENNReal.add_lt_add_left h4 ?_)
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      exact mul_lt_mul_of_pos_right (half_lt_self hε) hp
    rw [kineticDetE] at h5
    simp only [iInf_lt_iff] at h5
    obtain ⟨m, u, hu, h6⟩ := h5
    obtain rfl : m = n := by exact_mod_cast hu.mass.2.2.symm.trans h3
    exact ⟨u, hu, h6.le⟩
  · intro h ε hε
    obtain ⟨n₀, h1⟩ := h ε hε
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    have hn1 := (le_max_right _ _).trans hn
    have hN := hpos n hn1
    obtain ⟨u, hu, h2⟩ := h1 n ((le_max_left _ _).trans hn) _ rfl
    have hp : 0 < ((n : ℝ) / ∫ x, ρ x) ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN _
    rw [← kineticDetE_le_iff hd hρ hN (by positivity) ⟨n, hint n hn1⟩]
    exact (iInf_le_of_le n (iInf₂_le u hu)).trans h2

/-- `T_{S,h}(ρ) - T_h(ρ) = o(h²)`. -/
theorem upperBoundDet_iff_isLittleO (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    UpperBoundDet ρ ↔ (fun h : ℝ => semiTDet .whole h ρ - semiT .whole h ρ)
      =o[detNhdsZero .whole ρ] fun h : ℝ => h ^ 2 := by
  have h2 := semiT_le_semiTDet (by omega) hρ
  rw [isLittleO_iff]
  refine forall₂_congr fun ε _ => eventually_congr (h2.mono fun h h3 => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 h3.2), Real.norm_of_nonneg (by positivity),
    sub_le_iff_le_add']

/-- **What the main proposition says.** -/
theorem upperBoundMeans : UpperBoundMeans := fun _ hd _ hρ =>
  ⟨upperBoundDet_iff_isLittleO hd hρ, (expansionDet_whole_iff hd hρ).symm,
    upperBoundDet_iff_orbitals hd hρ⟩

/-! ## Infinite energies

The value `0` of an infinite `T_S` satisfies the inequality in `UpperBoundDet`.  So it is essential
for its meaning that `T_S` is finite for the `h` of the limit (`finiteDet`, `finiteWhole`). -/

/-- `T_{S,h}(ρ)` has the value `0` if `T_S(h^{-d}ρ) = ∞`. -/
theorem semiTDet_eq_zero {h : ℝ} (hh : kineticDetE .whole (mult (h ^ d)⁻¹ ρ) = ⊤) :
    semiTDet .whole h ρ = 0 := by
  rw [semiTDet, energyTDet, hh, ENNReal.toReal_top, mul_zero]

/-- The restriction to integer masses is not visible in the inequality: for every function `ρ` the
proposition `UpperBoundDet ρ` is the same as the one for all `h ↓ 0`. -/
theorem upperBoundDet_iff_all (hd : 1 ≤ d) (ρ : Pos d → ℝ) : UpperBoundDet ρ ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, semiTDet .whole h ρ ≤ semiT .whole h ρ + ε * h ^ 2 := by
  refine forall₂_congr fun ε hε => ?_
  rw [detNhdsZero, eventually_inf_principal]
  refine eventually_congr (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  have hh : 0 < h := hh
  refine ⟨fun H => ?_, fun H _ => H⟩
  by_cases hi : Geom.whole.IntegerMass (mult (h ^ d)⁻¹ ρ)
  · exact H hi
  · have h0 : kineticDetE .whole (mult (h ^ d)⁻¹ ρ) = ⊤ := by
      by_contra hc; exact hi ((finiteDet d hd _).1.1 hc).2
    have h1 : 0 ≤ energyT .whole (mult (h ^ d)⁻¹ ρ) := ENNReal.toReal_nonneg
    rw [semiTDet_eq_zero h0, semiT]
    positivity

/-- If `T_S(cρ) = ∞` for all `c > 0`, then `UpperBoundDet ρ` is true for an empty reason. -/
theorem upperBoundDet_of_top (H : ∀ c : ℝ, 0 < c → kineticDetE .whole (mult c ρ) = ⊤) :
    UpperBoundDet ρ := fun ε hε => by
  rw [detNhdsZero, eventually_inf_principal]
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) _
  have h1 : 0 ≤ energyT .whole (mult (h ^ d)⁻¹ ρ) := ENNReal.toReal_nonneg
  rw [semiTDet_eq_zero (H _ (by positivity)), semiT]
  positivity

/-- **The constant density `ρ = 1`**: `UpperBoundDet` is true for an empty reason, and there are no
orbitals as in `OrbitalsBelow`. -/
theorem upperBoundDet_one (hd : 1 ≤ d) :
    UpperBoundDet (fun _ : Pos d => (1 : ℝ)) ∧ ¬ OrbitalsBelow (fun _ : Pos d => (1 : ℝ)) := by
  have hinf : (volume : Measure (Pos d)) univ = ⊤ := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact measure_univ_of_isAddLeftInvariant _
  refine ⟨upperBoundDet_of_top fun c hc => ?_, fun H => ?_⟩
  · by_contra h
    obtain ⟨n, hn⟩ := ((finiteDet d hd _).1.1 h).2
    have h1 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    simp [mult, hinf, ENNReal.mul_top h1] at hn
  · obtain ⟨n₀, h⟩ := H 1 one_pos
    obtain ⟨u, hu, -⟩ := h n₀ le_rfl _ rfl
    have h1 := hu.mass.2.2
    simp [slow, hinf] at h1

end NextOrder.OneTheorem

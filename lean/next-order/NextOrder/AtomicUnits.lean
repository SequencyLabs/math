module

public import NextOrder.Results.Main
public import Kinetic.Textbook.Main

/-!
# The results in atomic units, with two spin states

`NextOrder/Statement.lean` has the kinetic operator `-Δ` and one spin state.  Density functional
theory asks the same question for electrons in `ℝ³` with the kinetic operator `-½Δ` and two spin
states:

`T[ρ] = inf { Tr (-½Δ) γ : 0 ≤ γ ≤ 1 on L²(ℝ³; ℂ²), ρ_γ = ρ }`,

where `ρ_γ` is the density summed over spin.  For a density `ρ` and `ρ_N(x) = ρ(x/N^{1/3})` the
expected expansion for `N → ∞` is

`T[ρ_N] = N c_TF ∫ ρ^{5/3} + N^{1/3} (1/72) ∫ |∇ρ|²/ρ + o(N^{1/3})`,  `c_TF = (3/10)(3π²)^{2/3}`.

This file derives the answer from the results for `-Δ` and one spin state, by `T[ρ] = T_1(ρ/2)`.

## Contents

* `kineticInf_spin`, `kineticInf_two`: averaging over spin, `T_q(ρ) = q T_1(ρ/q)`, so
  `T_2(ρ) = 2 T_1(ρ/2)`, as equalities in `[0,∞]`; `kineticInf_two_toReal` in real numbers.
* `TInf`, `T`: the definition of `T[ρ]` as one half of `Kinetic.kineticInf 2 ρ`, in `[0,∞]` and as a
  real number.  `TInf_eq_iInf`: it is the infimum of `Tr (-½Δ) γ` over the admissible operators.
  `TInf_eq_textbook`: it is the infimum of `∑ λ_i ½ ∫ |∇ψ_i|²` over orthonormal `ψ_i ∈ L²(ℝ³; ℂ²)`
  and `0 ≤ λ_i ≤ 1` with `∑ λ_i |ψ_i|² = ρ`.  `TInf_eq_one`: it is `T_1(ρ/2)`.
* `Benchmark`: smooth, strictly positive densities with Gaussian decay; `Regular`: bounded, smooth,
  strictly positive densities with `√ρ ∈ H¹`.  `Benchmark.regular`: the first class is contained in
  the second one.
* **(1)** `expansion_atomic`, `expansion_benchmark`: the correct expansion, with the term `m` of the
  closed orbits.
* **(2)** `expected_fails`, `cutDensity_fails`: the expected expansion is false for a density of the
  benchmark class with integral `1` (explicit: for every `R > 1` the density `cutDensity R`).
* **(3)** `gaussian_expected`: it is true for the Gaussian densities.
* **(4)** `power_limitPoints`: for `(4/π²)(1+|x|²)^{-3}` the coefficient of
  `N^{1/3} ∫ |∇ρ|²/ρ` has the limit points `[7/15 · 1/72, 31/15 · 1/72]`.
* `atomicUnits`: the four results together.

## Conventions

* `N → ∞` means through all real numbers.  (2), (3) and (4) are proved also for integers `N → ∞`,
  the number of electrons if `∫ ρ = 1` (`integral_scaled`); for (1) and (3) this is the weaker
  statement, for (2) the stronger one.  `mapClusterPt_nat`: the limit points are the same.
* **Finite numbers.**  `T` is the real value of `TInf`, and `∫` is the Bochner integral.
  `AllFinite` says that `TInf` is finite and that all integrals converge; it is a part of each
  result.  The quotients in (2) and (4) are bounded (`exists_abs_quotient_le`), so that `limsup` in
  `ℝ` has its usual meaning and no limit point at infinity is lost.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open Kinetic (Pos OneBody IsH1Density MemH1 formTrace dirichlet kineticInf Admissible kinetic
  tfConst)
open scoped ENNReal ContDiff

namespace NextOrder.AtomicUnits

/-! ## 1. Averaging over spin -/

/-- Without `√ρ ∈ H¹` the infimum is `∞`. -/
theorem kineticInf_eq_top {d q : ℕ} {ρ : Pos d → ℝ} (hm : AEMeasurable ρ)
    (h0 : ∀ᵐ x, 0 ≤ ρ x) (h : ¬ IsH1Density ρ) : kineticInf q ρ = ⊤ := by
  refine top_unique (le_iInf₂ fun γ hγ => ?_)
  by_contra hk
  exact h (hγ.isH1Density hm h0 fun e => hk e.ge).1

/-- **Averaging over spin.**  `T_q(ρ) = q T_1(ρ/q)`, in `[0,∞]`, for every measurable `ρ ≥ 0`. -/
theorem kineticInf_spin {d q : ℕ} (hq : 1 ≤ q) {ρ : Pos d → ℝ} (hm : AEMeasurable ρ)
    (h0 : ∀ᵐ x, 0 ≤ ρ x) :
    kineticInf q ρ = q * kineticInf 1 fun x => (q : ℝ)⁻¹ * ρ x := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (q : ℝ≥0∞) ≠ 0 := by simpa using (by omega : q ≠ 0)
  have hq2 : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  by_cases hρ : IsH1Density ρ
  · have hσ : IsH1Density fun x => (q : ℝ)⁻¹ * ρ x := hρ.const_mul (by positivity)
    refine le_antisymm ?_ (le_iInf₂ fun γ hγ => ?_)
    · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hq1) (.inl hq2)]
      refine le_iInf₂ fun γ hγ => ?_
      rw [ENNReal.div_le_iff_le_mul (.inl hq1) (.inl hq2), mul_comm]
      obtain ⟨g, h1, h2, h3⟩ := hγ.exists_scalar_bessel le_rfl hσ
      obtain ⟨γ', h4, h5⟩ := Kinetic.exists_admissible_of_scalar_bessel hq h1 hρ (by simpa using h2)
      refine (Kinetic.kineticInf_le h4).trans (le_of_eq ?_)
      rw [h5, h3, Nat.cast_one, inv_one, one_mul]
    · obtain ⟨g, h1, h2, h3⟩ := hγ.exists_scalar_bessel hq hρ
      obtain ⟨γ', h4, h5⟩ := Kinetic.exists_admissible_of_scalar_bessel (q := 1) le_rfl h1 hσ
        (by simpa using h2)
      refine (mul_le_mul_right (Kinetic.kineticInf_le h4) _).trans (le_of_eq ?_)
      rw [h5, h3, Nat.cast_one, one_mul, ← mul_assoc, ENNReal.mul_inv_cancel hq1 hq2, one_mul]
  · have hσ : ¬ IsH1Density fun x => (q : ℝ)⁻¹ * ρ x := fun h => hρ <| by
      have := h.const_mul hq0.le
      simpa only [mul_inv_cancel_left₀ hq0.ne'] using this
    rw [kineticInf_eq_top hm h0 hρ, kineticInf_eq_top (hm.const_mul _)
      (h0.mono fun x hx => mul_nonneg (by positivity) hx) hσ, ENNReal.mul_top hq1]

/-- **Two spin states and one**: `T_2(ρ) = 2 T_1(ρ/2)`. -/
theorem kineticInf_two {d : ℕ} {ρ : Pos d → ℝ} (hm : AEMeasurable ρ) (h0 : ∀ᵐ x, 0 ≤ ρ x) :
    kineticInf 2 ρ = 2 * kineticInf 1 (mult (1 / 2) ρ) := by
  have h := kineticInf_spin (q := 2) one_le_two hm h0
  rw [show (fun x => ((2 : ℕ) : ℝ)⁻¹ * ρ x) = mult (1 / 2) ρ from
    funext fun x => by simp [mult]] at h
  exact_mod_cast h

/-- `T_2(ρ) = 2 T_1(ρ/2)` for the real values, which are finite if `√ρ ∈ H¹`. -/
theorem kineticInf_two_toReal {d : ℕ} (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) :
    kineticInf 2 ρ ≠ ⊤ ∧ kineticInf 1 (mult (1 / 2) ρ) ≠ ⊤ ∧
      (kineticInf 2 ρ).toReal = 2 * (kineticInf 1 (mult (1 / 2) ρ)).toReal := by
  refine ⟨Kinetic.kineticInf_ne_top hd one_le_two hρ,
    Kinetic.kineticInf_ne_top hd le_rfl (hρ.const_mul (by norm_num)), ?_⟩
  rw [kineticInf_two hρ.aemeasurable hρ.nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-! ## 2. The problem in atomic units -/

/-- `Tr (-½Δ) γ` in `[0,∞]` for `γ ≥ 0` on `L²(ℝ³; ℂ²)`, in the sense of quadratic forms: the form
of `-½Δ` is `½ ∫ |∇f|²`. -/
def kineticHalf (γ : OneBody 3 2 →L[ℂ] OneBody 3 2) : ℝ≥0∞ :=
  formTrace γ fun f => 2⁻¹ * dirichlet f

/-- `Tr (-½Δ) γ = ½ Tr (-Δ) γ`. -/
theorem kineticHalf_eq (γ : OneBody 3 2 →L[ℂ] OneBody 3 2) : kineticHalf γ = 2⁻¹ * kinetic γ :=
  Kinetic.formTrace_const_mul γ _ _

/-- `T[ρ]` in `[0,∞]`: one half of the infimum for `-Δ` with two spin states. -/
def TInf (ρ : Pos 3 → ℝ) : ℝ≥0∞ := 2⁻¹ * kineticInf 2 ρ

/-- **The definition, literally**: `T[ρ] = inf { Tr (-½Δ) γ : 0 ≤ γ ≤ 1, ρ_γ = ρ }`, where `γ` is a
trace-class operator on `L²(ℝ³; ℂ²)` and `ρ_γ` its density, summed over spin (`Kinetic.Admissible`).
-/
theorem TInf_eq_iInf (ρ : Pos 3 → ℝ) :
    TInf ρ = ⨅ (γ : OneBody 3 2 →L[ℂ] OneBody 3 2) (_ : Admissible γ ρ), kineticHalf γ := by
  simp_rw [kineticHalf_eq, TInf, kineticInf]
  rw [ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  exact iInf_congr fun γ => ENNReal.mul_iInf_of_ne (by simp) (by simp)

/-- **The definition in terms of orbitals**: `T[ρ]` is the infimum of `∑_i λ_i ½ ∫ |∇ψ_i|²` over
orthonormal sequences `ψ_i ∈ L²(ℝ³; ℂ²)` and numbers `0 ≤ λ_i ≤ 1` with `∑ λ_i < ∞` such that
`∑_i λ_i |ψ_i(x)|² = ρ(x)` for almost every `x`; here `|ψ_i(x)|` is the norm in `ℂ²`. -/
theorem TInf_eq_textbook {ρ : Pos 3 → ℝ} (hρ : IsH1Density ρ) :
    TInf ρ = ⨅ (γ : Kinetic.Textbook.DensityMatrix 3 2) (_ : γ.HasDensity ρ),
      ∑' i, ENNReal.ofReal (γ.occ i) * (2⁻¹ * Kinetic.Textbook.dirichlet (γ.ψ i)) := by
  rw [TInf, ← Kinetic.Textbook.T_eq_kineticInf (by norm_num) one_le_two hρ, Kinetic.Textbook.T,
    ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  refine iInf_congr fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  refine iInf_congr fun _ => ?_
  rw [Kinetic.Textbook.DensityMatrix.kinetic, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => mul_left_comm _ _ _

/-- `T[ρ] < ∞` if `√ρ ∈ H¹`. -/
theorem TInf_ne_top {ρ : Pos 3 → ℝ} (hρ : IsH1Density ρ) : TInf ρ ≠ ⊤ :=
  ENNReal.mul_ne_top (by simp) (Kinetic.kineticInf_ne_top (by norm_num) one_le_two hρ)

/-- `T[ρ] = T_1(ρ/2)`, where `T_1` is the infimum for `-Δ` and one spin state. -/
theorem TInf_eq_one {ρ : Pos 3 → ℝ} (hm : AEMeasurable ρ) (h0 : ∀ᵐ x, 0 ≤ ρ x) :
    TInf ρ = kineticInf 1 (mult (1 / 2) ρ) := by
  rw [TInf, kineticInf_two hm h0, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- `T[ρ]` as a real number.  For the densities of this file it is finite (`AllFinite`). -/
def T (ρ : Pos 3 → ℝ) : ℝ := (TInf ρ).toReal

/-- `ρ_N(x) = ρ(x/N^{1/3})`. -/
def scaled (ρ : Pos 3 → ℝ) (N : ℝ) : Pos 3 → ℝ := fun x => ρ ((N ^ (1 / 3 : ℝ))⁻¹ • x)

/-- `c_TF = (3/10)(3π²)^{2/3}`, the Thomas-Fermi constant for `-½Δ` and two spin states
(`cTF_eq_spin`). -/
def cTF : ℝ := 3 / 10 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- `∫ ρ^{5/3} dx`. -/
def bulkInt (ρ : Pos 3 → ℝ) : ℝ := ∫ x, ρ x ^ (5 / 3 : ℝ)

/-- `∫ |∇ρ|²/ρ dx`. -/
def gradInt (ρ : Pos 3 → ℝ) : ℝ := ∫ x, ‖gradient ρ x‖ ^ 2 / ρ x

/-- The densities of (1): bounded, smooth, strictly positive, with `√ρ ∈ H¹(ℝ³)`. -/
structure Regular (ρ : Pos 3 → ℝ) : Prop where
  /-- `ρ ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- `ρ > 0` everywhere. -/
  pos : ∀ x, 0 < ρ x
  /-- `ρ` is bounded. -/
  bdd : ∃ M : ℝ, ∀ x, ρ x ≤ M
  /-- `√ρ ∈ H¹(ℝ³)`. -/
  sqrt_memH1 : MemH1 fun x => √(ρ x)

variable {ρ : Pos 3 → ℝ}

theorem regular_iff : Regular ρ ↔ InClass .whole ρ :=
  ⟨fun h => ⟨h.smooth, h.pos, h.bdd, h.sqrt_memH1⟩,
    fun h => ⟨h.smooth, h.pos, h.geom.1, h.geom.2⟩⟩

theorem Regular.half (h : Regular ρ) : InClass .whole (mult (1 / 2) ρ) :=
  (regular_iff.1 h).mult (by norm_num)

theorem Regular.isH1Density (h : Regular ρ) : IsH1Density ρ := (regular_iff.1 h).isH1Density

/-! ### The constants -/

/-- `c_TF` in terms of the constant for `-Δ` and one spin state, at `ρ/2`. -/
theorem cTF_eq : cTF = tfConst 3 * (1 / 2) ^ (5 / 3 : ℝ) := by
  have h1 : (1 / 2 : ℝ) ^ (5 / 3 : ℝ) = 1 / 2 * (1 / 2) ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [Kinetic.tfConst_three, h1, cTF, show 3 * Real.pi ^ 2 = 6 * Real.pi ^ 2 * (1 / 2) by ring,
    Real.mul_rpow (by positivity) (by norm_num)]
  ring

/-- The constant of `Kinetic.bulk 2`, multiplied by `½`: `c_TF` is the Thomas-Fermi constant for
`-½Δ` and two spin states. -/
theorem cTF_eq_spin : cTF = 1 / 2 * (tfConst 3 * 2 ^ (-(2 / 3) : ℝ)) := by
  rw [cTF_eq, show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_one, Real.rpow_neg zero_le_two, one_div, Real.inv_rpow zero_le_two]
  ring

theorem L0_three : L0 3 = 1 / (6 * Real.pi ^ 2) := by
  have h : volume.real (Metric.ball (0 : Pos 3) 1) = 4 / 3 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [L0, h]
  field_simp
  norm_num

/-- The potential that belongs to `ρ/2` is `W = (3π²ρ)^{2/3}`, the square of the local Fermi
momentum. -/
theorem potential_half (ρ : Pos 3 → ℝ) :
    potential (mult (1 / 2) ρ) = fun x => (3 * Real.pi ^ 2 * ρ x) ^ (2 / 3 : ℝ) := by
  funext x
  have h : (1 / 2 * ρ x) / (1 / (6 * Real.pi ^ 2)) = 3 * Real.pi ^ 2 * ρ x := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [potential, mult, L0_three, h]
  norm_num

/-! ### The energies of `ρ/2` -/

theorem scaled_eq_slow (ρ : Pos 3 → ℝ) {N : ℝ} (hN : 0 < N) : scaled ρ N = slow ρ N := by
  funext x
  simp only [slow, scaled, Real.rpow_neg hN.le]
  norm_num

theorem slow_half (ρ : Pos 3 → ℝ) {N : ℝ} (hN : 0 < N) :
    slow (mult (1 / 2) ρ) N = mult (1 / 2) (scaled ρ N) := by
  rw [scaled_eq_slow ρ hN]; rfl

theorem Regular.scaled (h : Regular ρ) {N : ℝ} (hN : 0 < N) : Regular (scaled ρ N) := by
  have h1 : InClass .whole (slow ρ N) := (regular_iff.1 h).slow (by norm_num) hN
  rwa [← scaled_eq_slow ρ hN, ← regular_iff] at h1

theorem T_eq_energyT (h : Regular ρ) : T ρ = energyT .whole (mult (1 / 2) ρ) := by
  rw [T, TInf_eq_one h.smooth.continuous.aemeasurable (.of_forall fun x => (h.pos x).le)]
  rfl

theorem T_scaled (h : Regular ρ) {N : ℝ} (hN : 0 < N) :
    T (scaled ρ N) = energyT .whole (slow (mult (1 / 2) ρ) N) := by
  rw [T_eq_energyT (h.scaled hN), slow_half ρ hN]

/-- `B(ρ/2) = c_TF ∫ ρ^{5/3}`. -/
theorem energyB_half (h : Regular ρ) :
    energyB .whole (mult (1 / 2) ρ) = cTF * bulkInt ρ := by
  have e : (fun x => mult (1 / 2) ρ x ^ (1 + 2 / (3 : ℕ) : ℝ)) = fun x =>
      (1 / 2 : ℝ) ^ (5 / 3 : ℝ) * ρ x ^ (5 / 3 : ℝ) := funext fun x => by
    rw [show (1 + 2 / (3 : ℕ) : ℝ) = 5 / 3 by norm_num, mult,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (h.pos x).le]
  rw [energyB_eq_bulkR h.half, bulkR, cTF_eq, Geom.cell, Measure.restrict_univ, e,
    integral_const_mul, mul_assoc, bulkInt]

/-- `∫ |∇√ρ|² = ¼ ∫ |∇ρ|²/ρ`. -/
theorem energyP_eq (h : Regular ρ) : energyP .whole ρ = 1 / 4 * gradInt ρ := by
  rw [energyP_eq_gradR (regular_iff.1 h), gradR, gradInt, Geom.cell, Measure.restrict_univ,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := h.pos x
  simp only [Dyn.norm_gradient]
  field_simp

/-- `P(ρ/2) = ⅛ ∫ |∇ρ|²/ρ`; with `β_3 = 1/9` this gives the coefficient `1/72`. -/
theorem energyP_half (h : Regular ρ) : energyP .whole (mult (1 / 2) ρ) = 1 / 8 * gradInt ρ := by
  have h1 : energyP .whole (mult (1 / 2) ρ) = 1 / 2 * energyP .whole ρ := by
    have := Kinetic.gradCost_const_mul (c := 1 / 2) (by norm_num) ρ
    change (Kinetic.gradCost fun x => 1 / 2 * ρ x).toReal = 1 / 2 * (Kinetic.gradCost ρ).toReal
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  rw [h1, energyP_eq h]; ring

/-! ### All integrals converge -/

theorem Regular.integrable_bulk (h : Regular ρ) : Integrable fun x => ρ x ^ (5 / 3 : ℝ) := by
  obtain ⟨M, hM⟩ := h.bdd
  refine (h.isH1Density.integrable.const_mul (M ^ (2 / 3 : ℝ))).mono'
    (h.smooth.continuous.rpow_const fun x => .inl (h.pos x).ne').aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h0 := h.pos x
  rw [Real.norm_of_nonneg (by positivity), show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
    Real.rpow_add_one h0.ne']
  gcongr
  exact hM x

theorem Regular.integrable_grad (h : Regular ρ) :
    Integrable fun x => ‖gradient ρ x‖ ^ 2 / ρ x := by
  have h1 := (regular_iff.1 h).gradE_ne_top
  have e (x : Pos 3) : ‖gradient (fun y => √(ρ y)) x‖ ^ 2 = 1 / 4 * (‖gradient ρ x‖ ^ 2 / ρ x) := by
    rw [← gradSq_eq_norm_gradient, gradSq_sqrt (h.smooth.of_le (by simp)) h.pos,
      Dyn.norm_gradient]
    ring
  rw [gradE_eq (regular_iff.1 h), Geom.cell, Measure.restrict_univ] at h1
  simp_rw [e] at h1
  have hc : Continuous fun x => ‖gradient ρ x‖ ^ 2 / ρ x := by
    simp only [Dyn.norm_gradient]
    exact ((h.smooth.continuous_fderiv (by simp)).norm.pow 2).div h.smooth.continuous
      fun x => (h.pos x).ne'
  have h2 : Integrable fun x => 1 / 4 * (‖gradient ρ x‖ ^ 2 / ρ x) := by
    refine ⟨(hc.const_mul _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => ?_)]
    · exact h1.lt_top
    · have := h.pos x
      positivity
  simpa using h2.const_mul 4

theorem Regular.gradInt_pos (h : Regular ρ) : 0 < gradInt ρ := by
  have h1 := energyP_pos (regular_iff.1 h) ((regular_iff.1 h).exists_ne (by norm_num))
  rw [energyP_eq h] at h1
  linarith

theorem Regular.T_ne_top (h : Regular ρ) : TInf ρ ≠ ⊤ := TInf_ne_top h.isH1Density

/-! ## 3. The expansion -/

/-- `m_h(ρ/2)` with `h = N^{-1/3}`: the contribution of the closed orbits of the classical motion
with the Hamilton function `|p|² - W(x)`, `W = (3π²ρ)^{2/3}` (`potential_half`), on the energy
surface `|p|² = W(x)`.  It is the maximum of the functional `J_h` of `NextOrder/Statement.lean`. -/
def osc (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  mh .whole (potential (mult (1 / 2) ρ)) (N ^ (-(1 / 3) : ℝ))

/-- `𝒜(ρ/2) = (2π)^{-3} ∫_𝒵 ω² dσ`, the weight of the closed orbits. -/
def weight (ρ : Pos 3 → ℝ) : ℝ := orbitWeight .whole (potential (mult (1 / 2) ρ))

/-- `(T[ρ_N] - N c_TF ∫ ρ^{5/3}) / N^{1/3}`.  The expected expansion says that this tends to
`(1/72) ∫ |∇ρ|²/ρ`. -/
def quotient (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  (T (scaled ρ N) - N * cTF * bulkInt ρ) / N ^ (1 / 3 : ℝ)

theorem expansion_aux (h : Regular ρ) :
    (fun N : ℝ => T (scaled ρ N) - (N * cTF * bulkInt ρ +
      N ^ (1 / 3 : ℝ) * (1 / 72 * gradInt ρ + osc ρ N)))
      =o[atTop] fun N : ℝ => N ^ (1 / 3 : ℝ) := by
  have h1 := (expansionInN 3 (by norm_num) .whole _ h.half).2.2.1
  have e1 : (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  have e2 : (-(1 / (3 : ℕ)) : ℝ) = -(1 / 3) := by norm_num
  simp only [e1, e2] at h1
  refine h1.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h2 := (scalingRelations 3 (by norm_num) .whole _ (.inr h.half) N hN).2.1
  rw [T_scaled h hN, osc, energyP_half h, h2, energyB_half h, expectedCoeff]
  change energyT .whole _ - _ = energyT .whole _ - _
  push_cast
  ring

theorem weight_lt (h : Regular ρ) : weight ρ < 1 / 3 * gradInt ρ := by
  have h1 := (closedOrbitWeight 3 (by norm_num) .whole _ h.half).2.2.2
    (h.half.exists_ne (by norm_num))
  rw [energyP_half h] at h1
  refine h1.trans_eq ?_
  push_cast
  ring

theorem osc_bounds (h : Regular ρ) (N : ℝ) :
    -(weight ρ / 24) ≤ osc ρ N ∧ osc ρ N ≤ weight ρ / 12 := by
  have h1 := Dyn.mh_bounds (by norm_num) (h.half.adm (by norm_num)) (N ^ (-(1 / 3) : ℝ))
  rwa [neg_div] at h1

theorem quotient_eq (h : Regular ρ) {N : ℝ} (hN : 0 < N) :
    quotient ρ N = 1 / 8 * gradInt ρ * ratio .whole (mult (1 / 2) ρ) N := by
  obtain ⟨-, h2, h3, -⟩ := scalingRelations 3 (by norm_num) .whole _ (.inr h.half) N hN
  have h4 := h.gradInt_pos
  have h5 : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have e1 : (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [quotient, ratio, excess, h2, h3, energyP_half h, energyB_half h, T_scaled h hN, e1]
  change _ = _ * ((energyT .whole _ - _) / _)
  field_simp

/-- `quotient - (1/72) ∫ |∇ρ|²/ρ - m → 0`. -/
theorem tendsto_quotient_sub (h : Regular ρ) :
    Tendsto (fun N => quotient ρ N - (1 / 72 * gradInt ρ + osc ρ N)) atTop (𝓝 0) := by
  have h0 : ∀ᶠ N : ℝ in atTop, 0 < N ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun N hN => Real.rpow_pos_of_pos hN _
  refine ((Asymptotics.isLittleO_iff_tendsto' (h0.mono fun N h h' => absurd h' h.ne')).1
    (expansion_aux h)).congr' (h0.mono fun N h => ?_)
  simp only [quotient]
  field_simp
  ring

/-- The two-sided bound, with a constant that does not depend on `ρ`. -/
theorem exists_abs_quotient_le : ∃ C : ℝ, ∀ ρ : Pos 3 → ℝ, Regular ρ → ∀ N : ℝ, 0 < N →
    |quotient ρ N| ≤ C * gradInt ρ := by
  obtain ⟨C, hC⟩ := Kinetic.twoSidedHeadline 3 (by norm_num)
  refine ⟨C / 8, fun ρ h N hN => ?_⟩
  have h1 : InClass .whole (slow (mult (1 / 2) ρ) N) := h.half.slow (by norm_num) hN
  obtain ⟨-, -, -, h2⟩ := hC 1 le_rfl _ h1.isH1Density
  have h3 : 0 < energyP .whole (slow (mult (1 / 2) ρ) N) :=
    energyP_pos h1 (h1.exists_ne (by norm_num))
  have h4 : |ratio .whole (mult (1 / 2) ρ) N| ≤ C := by
    change |(energyT .whole _ - _) / energyP .whole _| ≤ _
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact h2
  have h5 := h.gradInt_pos
  rw [quotient_eq h hN, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 1 / 8 * gradInt ρ * (C : ℝ) := by gcongr
    _ = _ := by ring

/-- **The expected expansion**:
`T[ρ_N] = N c_TF ∫ ρ^{5/3} + N^{1/3} (1/72) ∫ |∇ρ|²/ρ + o(N^{1/3})` as `N → ∞` through all real
numbers. -/
def Expected (ρ : Pos 3 → ℝ) : Prop :=
  (fun N : ℝ => T (scaled ρ N) - (N * cTF * bulkInt ρ + N ^ (1 / 3 : ℝ) * (1 / 72 * gradInt ρ)))
    =o[atTop] fun N : ℝ => N ^ (1 / 3 : ℝ)

/-- The expected expansion as `N → ∞` through the integers.  It is weaker than `Expected`. -/
def ExpectedNat (ρ : Pos 3 → ℝ) : Prop :=
  (fun N : ℕ => T (scaled ρ N) - (N * cTF * bulkInt ρ + (N : ℝ) ^ (1 / 3 : ℝ) *
    (1 / 72 * gradInt ρ))) =o[atTop] fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)

theorem expected_iff : Expected ρ ↔ Tendsto (quotient ρ) atTop (𝓝 (1 / 72 * gradInt ρ)) := by
  have h0 : ∀ᶠ N : ℝ in atTop, 0 < N ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun N hN => Real.rpow_pos_of_pos hN _
  rw [Expected, Asymptotics.isLittleO_iff_tendsto' (h0.mono fun N h h' => absurd h' h.ne')]
  refine Iff.trans (tendsto_congr' (h0.mono fun N h => ?_)) tendsto_sub_nhds_zero_iff
  simp only [quotient]
  field_simp
  ring

theorem expectedNat_iff : ExpectedNat ρ ↔
    Tendsto (fun N : ℕ => quotient ρ N) atTop (𝓝 (1 / 72 * gradInt ρ)) := by
  have h0 : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ (1 / 3 : ℝ) :=
    (eventually_gt_atTop 0).mono fun N hN => Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  rw [ExpectedNat, Asymptotics.isLittleO_iff_tendsto' (h0.mono fun N h h' => absurd h' h.ne')]
  refine Iff.trans (tendsto_congr' (h0.mono fun N h => ?_)) tendsto_sub_nhds_zero_iff
  simp only [quotient]
  field_simp
  ring

theorem Expected.nat (h : Expected ρ) : ExpectedNat ρ :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

/-! ## 4. Integer `N` -/

section Integer

variable {d : ℕ} {g : Geom} {W V : Pos d → ℝ}

open Dyn in
/-- Two values of `m_h`. -/
theorem mh_le_add (hd : 2 ≤ d) (hW : Adm g W) (h h' : ℝ) :
    mh g W h ≤ mh g W h' + 1 / 2 * (cPi d * ∫ z, frequency W z ^ 2 *
      min 1 (|action W z| * |h⁻¹ - h'⁻¹|) ∂orbMeas g W) := by
  have hd0 : 0 < d := by omega
  have hS := setting_of_adm hd hW
  have hm : AEMeasurable (fun z => frequency W z ^ 2 *
      min 1 (|action W z| * |h⁻¹ - h'⁻¹|)) (orbMeas g W) :=
    ((aemeasurable_frequency hS.pot).pow_const 2).mul
      (aemeasurable_const.min ((aemeasurable_action hS.pot).norm.mul_const _))
  have i0 : Integrable (fun z => frequency W z ^ 2 *
      min 1 (|action W z| * |h⁻¹ - h'⁻¹|)) (orbMeas g W) := by
    refine (integrable_sq (memLp_frequency hS)).mono' hm.aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
  refine csSup_le ⟨_, 0, isTrial_zero g W, rfl⟩ ?_
  rintro _ ⟨V, hV, rfl⟩
  have i1 := integrable_phaseTerm hd0 hS hV h
  have i2 := integrable_phaseTerm hd0 hS hV h'
  have h1 : ∫ z, phaseTerm W h V z ∂orbMeas g W ≤ ∫ z, phaseTerm W h' V z ∂orbMeas g W +
      ∫ z, frequency W z ^ 2 * min 1 (|action W z| * |h⁻¹ - h'⁻¹|) ∂orbMeas g W := by
    rw [← integral_add i2 i0]
    refine integral_mono i1 (i2.add i0) fun z => ?_
    simp only [phaseTerm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sub_le_iff_le_add']
    refine le_min ?_ ?_
    · have := bern2_le (phase W h z - orbitMean W V z / frequency W z)
      have := le_bern2 (phase W h' z - orbitMean W V z / frequency W z)
      linarith
    · refine ((le_abs_self _).trans (abs_bern2_sub_le _ _)).trans ?_
      have e : phase W h z - orbitMean W V z / frequency W z -
          (phase W h' z - orbitMean W V z / frequency W z) =
          (2 * Real.pi)⁻¹ * -(action W z * (h⁻¹ - h'⁻¹)) := by
        simp only [phase, div_eq_mul_inv, mul_inv]; ring
      rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ?_)
      linarith [Real.pi_gt_three]
  have h2 : functionalJ g W h' V ≤ mh g W h' := (isGreatest_mh hd hW h').2 ⟨V, hV, rfl⟩
  have h3 := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
  rw [functionalJ_eq] at h2 ⊢
  linarith

open Dyn in
/-- `m_h - m_{h'} → 0` if `1/h - 1/h' → 0`. -/
theorem tendsto_mh_sub (hd : 2 ≤ d) (hW : Adm g W) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h h' : ι → ℝ} (H : Tendsto (fun i => (h i)⁻¹ - (h' i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => mh g W (h i) - mh g W (h' i)) l (𝓝 0) := by
  have hS := setting_of_adm hd hW
  have h1 : Tendsto (fun i => ∫ z, frequency W z ^ 2 *
      min 1 (|action W z| * |(h i)⁻¹ - (h' i)⁻¹|) ∂orbMeas g W) l (𝓝 (∫ _, 0 ∂orbMeas g W)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => frequency W z ^ 2)
      (.of_forall fun i => ?_) (.of_forall fun i => .of_forall fun z => ?_)
      (integrable_sq (memLp_frequency hS)) (.of_forall fun z => ?_)
    · exact (((aemeasurable_frequency hS.pot).pow_const 2).mul (aemeasurable_const.min
        ((aemeasurable_action hS.pot).norm.mul_const _))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
    · have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).min (H.abs.const_mul |action W z|)).const_mul
        (frequency W z ^ 2)
      simpa using h2
  rw [integral_zero] at h1
  have h2 := (h1.const_mul (cPi d)).const_mul (1 / 2)
  rw [mul_zero, mul_zero] at h2
  refine squeeze_zero_norm (fun i => ?_) h2
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h3 := mh_le_add hd hW (h i) (h' i)
  have h4 := mh_le_add hd hW (h' i) (h i)
  simp only [abs_sub_comm (h' i)⁻¹] at h4
  constructor <;> linarith

end Integer

/-- `N^{1/3} - ⌊N⌋^{1/3} → 0`. -/
theorem tendsto_rpow_sub_floor :
    Tendsto (fun N : ℝ => N ^ (1 / 3 : ℝ) - (⌊N⌋₊ : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => ((N ^ (1 / 3 : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_rpow_atTop (by norm_num))).inv_tendsto_atTop
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with N hN
    have := Nat.floor_le hN
    exact sub_nonneg.2 (Real.rpow_le_rpow (Nat.cast_nonneg _) this (by norm_num))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h2 := Nat.floor_le hN.le
    have h3 := (Nat.lt_floor_add_one N).le
    have cube (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have ha := Real.rpow_pos_of_pos hN (1 / 3)
    have hb := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) ⌊N⌋₊) (1 / 3)
    have hab : ((⌊N⌋₊ : ℝ) ^ (1 / 3 : ℝ)) ≤ N ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)
    have ea := cube N hN.le
    have eb := cube (⌊N⌋₊ : ℝ) (Nat.cast_nonneg _)
    set a := N ^ (1 / 3 : ℝ)
    set b := (⌊N⌋₊ : ℝ) ^ (1 / 3 : ℝ)
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h4 : 0 ≤ (a - b) * (a * b + b ^ 2) :=
      mul_nonneg (sub_nonneg.2 hab) (by positivity)
    nlinarith

/-- The quotient along the integers and along all real numbers. -/
theorem tendsto_quotient_floor (h : Regular ρ) :
    Tendsto (fun N : ℝ => quotient ρ N - quotient ρ ⌊N⌋₊) atTop (𝓝 0) := by
  have h1 := tendsto_quotient_sub h
  have h2 := h1.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_nat_floor_atTop (α := ℝ)))
  have h3 : Tendsto (fun N : ℝ => osc ρ N - osc ρ ⌊N⌋₊) atTop (𝓝 0) := by
    refine tendsto_mh_sub (by norm_num) (h.half.adm (by norm_num)) ?_
    refine tendsto_rpow_sub_floor.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with N hN
    rw [Real.rpow_neg hN, Real.rpow_neg (Nat.cast_nonneg _), inv_inv, inv_inv]
  have h4 := (h1.sub h2).add h3
  simp only [sub_zero, add_zero] at h4
  refine h4.congr fun N => ?_
  simp only [Function.comp]
  ring

/-! ## 5. The benchmark class -/

/-- **The benchmark class**: smooth, strictly positive densities with Gaussian decay,
`c₁ e^{-a|x|²} ≤ ρ ≤ c₂ e^{-b|x|²}` with positive constants, and `|D^k ρ| ≤ C_k (1+|x|)^k ρ` for all
`k`.  The norm of the `k`-linear form `D^k ρ(x)` is comparable to the maximum of the partial
derivatives of order `k`. -/
structure Benchmark (ρ : Pos 3 → ℝ) : Prop where
  /-- `ρ ∈ C^∞`. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- `ρ > 0` everywhere (this follows from the lower bound). -/
  pos : ∀ x, 0 < ρ x
  /-- `ρ` lies between two Gaussians. -/
  gauss : ∃ c₁ c₂ a b : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < a ∧ 0 < b ∧
    ∀ x, c₁ * Real.exp (-a * ‖x‖ ^ 2) ≤ ρ x ∧ ρ x ≤ c₂ * Real.exp (-b * ‖x‖ ^ 2)
  /-- All derivatives are bounded by `ρ` times powers of `1+|x|`. -/
  deriv : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k ρ x‖ ≤ C * (1 + ‖x‖) ^ k * ρ x

theorem benchmark_iff :
    Benchmark ρ ↔ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ GaussianDecay ρ :=
  ⟨fun h => ⟨h.smooth, h.pos, h.gauss, h.deriv⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem Benchmark.const_mul (h : Benchmark ρ) {c : ℝ} (hc : 0 < c) : Benchmark (mult c ρ) := by
  obtain ⟨c₁, c₂, a, b, h1, h2, ha, hb, h3⟩ := h.gauss
  refine ⟨contDiff_const.mul h.smooth, fun x => mul_pos hc (h.pos x),
    ⟨c * c₁, c * c₂, a, b, by positivity, by positivity, ha, hb, fun x => ?_⟩, fun k => ?_⟩
  · rw [mult, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (h3 x).1 hc.le, mul_le_mul_of_nonneg_left (h3 x).2 hc.le⟩
  · obtain ⟨C, hC⟩ := h.deriv k
    refine ⟨C, fun x => ?_⟩
    have e : mult c ρ = c • ρ := rfl
    rw [e, iteratedFDeriv_const_smul_apply (h.smooth.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg hc.le, Pi.smul_apply, smul_eq_mul]
    calc _ ≤ c * (C * (1 + ‖x‖) ^ k * ρ x) := mul_le_mul_of_nonneg_left (hC x) hc.le
      _ = _ := by ring

/-- The benchmark class is contained in the class of (1). -/
theorem Benchmark.regular (h : Benchmark ρ) : Regular ρ := by
  obtain ⟨c₁, c₂, a, b, -, h2, -, hb, h3⟩ := h.gauss
  obtain ⟨C, hC⟩ := h.deriv 1
  have i1 := Kinetic.Consequences.integrable_gaussian 3 hb
  have i2 := Kinetic.Consequences.integrable_gaussian 3 (b := b / 2) (by positivity)
  have hi : Integrable ρ :=
    (i1.const_mul c₂).mono' h.smooth.continuous.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (h.pos x).le]; exact (h3 x).2)
  refine regular_iff.2 (inClass_whole_of_integrable h.smooth h.pos (M := c₂) (fun x => ?_) hi
    (i2.const_mul (C ^ 2 * c₂ * (2 + 4 / b))) fun x => ?_)
  · refine (h3 x).2.trans (mul_le_of_le_one_right h2.le (Real.exp_le_one_iff.2 ?_))
    nlinarith [sq_nonneg ‖x‖]
  · have h4 := hC x
    rw [norm_iteratedFDeriv_one, pow_one] at h4
    have h5 := h.pos x
    set r := ‖x‖
    have h6 : (1 + r) ^ 2 ≤ (2 + 4 / b) * Real.exp (b / 2 * r ^ 2) := by
      have h7 := Real.add_one_le_exp (b / 2 * r ^ 2)
      have h8 : 2 * r ^ 2 ≤ 4 / b * Real.exp (b / 2 * r ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
      have h9 : 1 ≤ Real.exp (b / 2 * r ^ 2) := Real.one_le_exp (by positivity)
      nlinarith [sq_nonneg (r - 1)]
    have h7 : Real.exp (b / 2 * r ^ 2) * Real.exp (-b * r ^ 2) = Real.exp (-(b / 2) * r ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖fderiv ℝ ρ x‖ ^ 2 ≤ (C * (1 + r) * ρ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = C ^ 2 * (1 + r) ^ 2 * ρ x * ρ x := by ring
      _ ≤ C ^ 2 * ((2 + 4 / b) * Real.exp (b / 2 * r ^ 2)) * (c₂ * Real.exp (-b * r ^ 2)) *
          ρ x := by gcongr; exact (h3 x).2
      _ = _ := by rw [← h7]; ring

/-- `(1/2)(cρ) = (c/2)ρ`, and the quotient of `(c/2)ρ` at `N` is the one of `ρ` at `cN/2`. -/
theorem quotient_mult {σ : Pos 3 → ℝ} (hσ : InClass .whole σ) {c : ℝ} (hc : 0 < c) {N : ℝ}
    (hN : 0 < N) : quotient (mult c σ) N =
      1 / 8 * gradInt (mult c σ) * ratio .whole σ (c / 2 * N) := by
  have h1 : Regular (mult c σ) := regular_iff.2 (hσ.mult hc)
  have e : mult (1 / 2) (mult c σ) = mult (c / 2) σ := funext fun x => by simp only [mult]; ring
  have e' : mult N (mult (c / 2) σ) = mult (c / 2 * N) σ :=
    funext fun x => by simp only [mult]; ring
  have h2 := (scalingRelations 3 (by norm_num) .whole _ (.inr h1.half) N hN).2.2.2.1
  have h3 := (scalingRelations 3 (by norm_num) .whole σ (.inr hσ) (c / 2 * N)
    (by positivity)).2.2.2.1
  rw [quotient_eq h1 hN, h2, h3, ratioMult, ratioMult, e, e']

theorem expectedCoeff_three : expectedCoeff 3 = 1 / 9 := by unfold expectedCoeff; norm_num

/-- The expected expansion does not depend on the normalisation. -/
theorem expected_mult {σ : Pos 3 → ℝ} (hσ : InClass .whole σ) (h : ExpectedTerm .whole σ) {c : ℝ}
    (hc : 0 < c) : Expected (mult c σ) := by
  have h1 := (expectedTerm_iff_ratio (by norm_num) (.inr hσ)
    (energyP_pos hσ (hσ.exists_ne (by norm_num)))).1 h
  rw [expectedCoeff_three] at h1
  have h2 : Tendsto (fun N : ℝ => c / 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h3 := (h1.comp h2).const_mul (1 / 8 * gradInt (mult c σ))
  rw [expected_iff]
  rw [show 1 / 8 * gradInt (mult c σ) * (1 / 9) = 1 / 72 * gradInt (mult c σ) by ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (quotient_mult hσ hc hN).symm

/-- If the quotient for `σ` is too large for arbitrarily large `N`, it is so for `cσ`, along the
integers. -/
theorem frequently_mult {σ : Pos 3 → ℝ} (hσ : InClass .whole σ) {b : ℝ} (hb1 : 1 / 9 < b)
    (h2 : ∃ᶠ N : ℝ in atTop, b < ratio .whole σ N) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
      1 / 72 * gradInt (mult c σ) + δ ≤ quotient (mult c σ) N := by
  have h1 : Regular (mult c σ) := regular_iff.2 (hσ.mult hc)
  have hI := h1.gradInt_pos
  have ht : Tendsto (fun N : ℝ => 2 / c * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h3 : ∃ᶠ N : ℝ in atTop, 1 / 8 * gradInt (mult c σ) * b < quotient (mult c σ) N := by
    refine ht.frequently ((h2.and_eventually (eventually_gt_atTop 0)).mono fun N h => ?_)
    rw [quotient_mult hσ hc (by have := h.2; positivity),
      show c / 2 * (2 / c * N) = N by field_simp]
    exact mul_lt_mul_of_pos_left h.1 (by positivity)
  set ε := 1 / 8 * gradInt (mult c σ) * (b - 1 / 9) with hε
  have hε0 : 0 < ε := mul_pos (by positivity) (sub_pos.2 hb1)
  refine ⟨ε / 2, by positivity, tendsto_nat_floor_atTop.frequently
    ((h3.and_eventually ((Metric.tendsto_nhds.1 (tendsto_quotient_floor h1)) (ε / 2)
      (by positivity))).mono fun N h => ?_)⟩
  obtain ⟨h4, h5⟩ := h
  rw [Real.dist_eq, sub_zero, abs_lt] at h5
  have e : 1 / 8 * gradInt (mult c σ) * b = 1 / 72 * gradInt (mult c σ) + ε := by rw [hε]; ring
  linarith [h5.2]

/-! ## 6. The results -/

/-- **Nothing is infinite**: `T[ρ_N] < ∞` for all `N > 0`, and the integrals `∫ ρ`, `∫ ρ^{5/3}` and
`∫ |∇ρ|²/ρ` converge. -/
def AllFinite (ρ : Pos 3 → ℝ) : Prop :=
  (∀ N : ℝ, 0 < N → TInf (scaled ρ N) ≠ ⊤) ∧ Integrable ρ ∧
    Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) ∧ Integrable fun x => ‖gradient ρ x‖ ^ 2 / ρ x

theorem Regular.allFinite (h : Regular ρ) : AllFinite ρ :=
  ⟨fun _ hN => (h.scaled hN).T_ne_top, h.isH1Density.integrable, h.integrable_bulk,
    h.integrable_grad⟩

/-- `∫ ρ_N = N ∫ ρ`. -/
theorem integral_scaled (ρ : Pos 3 → ℝ) {N : ℝ} (hN : 0 < N) :
    ∫ x, scaled ρ N x = N * ∫ x, ρ x := by
  have h := Measure.integral_comp_inv_smul (volume : Measure (Pos 3)) ρ (N ^ (1 / 3 : ℝ))
  rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul hN.le] at h
  norm_num at h
  rw [abs_of_pos hN] at h
  exact_mod_cast h

/-- **The correct expansion** for the density `ρ`.

1. `T[ρ_N]` and all integrals are finite.
2. `T[ρ_N] = N c_TF ∫ ρ^{5/3} + N^{1/3} { (1/72) ∫ |∇ρ|²/ρ + m(N) } + o(N^{1/3})` as `N → ∞`, where
   `m(N) = m_{N^{-1/3}}(ρ/2)`.
3. For every `N > 0`: `m(N)` is the maximum of the functional `J_h`, `h = N^{-1/3}`, that belongs to
   the potential `W` of `ρ/2`; and `-𝒜/24 ≤ m(N) ≤ 𝒜/12`, `𝒜 = 𝒜(ρ/2)`.  This potential is
   `W = (3π²ρ)^{2/3}`.
4. `𝒜` is finite, and `0 ≤ 𝒜 < ⅓ ∫ |∇ρ|²/ρ`.
5. So `-(1/72) ∫ |∇ρ|²/ρ < m(N) < (2/72) ∫ |∇ρ|²/ρ`: the correct coefficient of
   `N^{1/3} ∫ |∇ρ|²/ρ` is between `0` and `3/72`. -/
def CorrectExpansion (ρ : Pos 3 → ℝ) : Prop :=
  AllFinite ρ ∧
    ((fun N : ℝ => T (scaled ρ N) - (N * cTF * bulkInt ρ +
      N ^ (1 / 3 : ℝ) * (1 / 72 * gradInt ρ + osc ρ N))) =o[atTop] fun N : ℝ => N ^ (1 / 3 : ℝ)) ∧
    (∀ N : ℝ, 0 < N →
      IsGreatest (functionalJ .whole (potential (mult (1 / 2) ρ)) (N ^ (-(1 / 3) : ℝ)) ''
        {V | IsTrial .whole (potential (mult (1 / 2) ρ)) V}) (osc ρ N) ∧
      -(weight ρ / 24) ≤ osc ρ N ∧ osc ρ N ≤ weight ρ / 12) ∧
    (potential (mult (1 / 2) ρ) = fun x => (3 * Real.pi ^ 2 * ρ x) ^ (2 / 3 : ℝ)) ∧
    (orbitWeightE .whole (potential (mult (1 / 2) ρ)) ≠ ⊤ ∧ 0 ≤ weight ρ ∧
      weight ρ < 1 / 3 * gradInt ρ) ∧
    ∀ N : ℝ, 0 < N → -(1 / 72 * gradInt ρ) < osc ρ N ∧ osc ρ N < 2 / 72 * gradInt ρ

/-- **(1)**  Every bounded, smooth, strictly positive density with `√ρ ∈ H¹(ℝ³)` has the correct
expansion. -/
theorem expansion_atomic (h : Regular ρ) : CorrectExpansion ρ := by
  have hw := weight_lt h
  refine ⟨h.allFinite, expansion_aux h, fun N _ =>
    ⟨Dyn.isGreatest_mh (by norm_num) (h.half.adm (by norm_num)) _, osc_bounds h N⟩,
    potential_half ρ, ⟨(closedOrbitWeight 3 (by norm_num) .whole _ h.half).2.2.1,
      ENNReal.toReal_nonneg, hw⟩, fun N _ => ?_⟩
  have := osc_bounds h N
  constructor <;> linarith

/-- **(1)** for the benchmark class. -/
theorem expansion_benchmark (h : Benchmark ρ) : CorrectExpansion ρ := expansion_atomic h.regular

theorem lt_limsup {ι : Type*} {l : Filter ι} {f : ι → ℝ} {b δ C : ℝ} (hδ : 0 < δ)
    (hf : ∃ᶠ i in l, b + δ ≤ f i) (hC : ∀ᶠ i in l, |f i| ≤ C) : b < limsup f l :=
  (lt_add_of_pos_right b hδ).trans_le (le_limsup_of_frequently_le hf
    (isBoundedUnder_of_eventually_le (hC.mono fun _ h => (abs_le.1 h).2)))

/-- From one sequence with too large values to the failure of the expansion. -/
theorem fails_of_frequently (h : Regular ρ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∃ᶠ N : ℕ in atTop, 1 / 72 * gradInt ρ + δ ≤ quotient ρ N) :
    ¬ Expected ρ ∧ ¬ ExpectedNat ρ ∧ (∃ C : ℝ, ∀ N : ℝ, 0 < N → |quotient ρ N| ≤ C) ∧
      1 / 72 * gradInt ρ < limsup (quotient ρ) atTop ∧
      1 / 72 * gradInt ρ < limsup (fun N : ℕ => quotient ρ N) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_quotient_le
  have hN : ¬ ExpectedNat ρ := fun hE => by
    have h1 := (expectedNat_iff.1 hE).eventually_lt_const (lt_add_of_pos_right _ hδ)
    obtain ⟨N, h2, h3⟩ := (hf.and_eventually h1).exists
    exact absurd h3 (not_lt.2 h2)
  refine ⟨fun hE => hN hE.nat, hN, ⟨_, hC ρ h⟩,
    lt_limsup hδ (tendsto_natCast_atTop_atTop.frequently hf)
      ((eventually_gt_atTop 0).mono fun N hN => hC ρ h N hN),
    lt_limsup hδ hf ((eventually_gt_atTop 0).mono fun N hN => hC ρ h N (Nat.cast_pos.2 hN))⟩

/-- The density of (2): `c (1+|x|²)^{-3} exp(-g(|x|²/R²))` with integral `1`, where `g(s) = 0` for
`s ≤ 1` and `g(s) = s e^{-1/(s-1)}` for `s > 1` (`NextOrder.cutFishEye`).  It is proportional to
`(1+|x|²)^{-3}` for `|x| ≤ R` and has Gaussian decay. -/
def cutDensity (R : ℝ) : Pos 3 → ℝ := mult (∫ x, cutFishEye 3 R x)⁻¹ (cutFishEye 3 R)

theorem benchmark_cutFishEye {R : ℝ} (hR : 1 ≤ R) : Benchmark (cutFishEye 3 R) := by
  obtain ⟨h1, h2, -, h3⟩ := cutDensityDecay 3 (by norm_num) R hR
  exact benchmark_iff.2 ⟨h1, h2, h3⟩

theorem integral_pos_of_regular (h : Regular ρ) : 0 < ∫ x, ρ x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (h.pos x).le) h.isH1Density.integrable,
    show Function.support ρ = univ from eq_univ_of_forall fun x => (h.pos x).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- **The expected expansion fails** for the density `ρ` of the benchmark class with integral `1`.

1. `ρ` is in the benchmark class, `∫ ρ = 1`, and nothing is infinite.
2. The expected expansion is false, also for `N → ∞` through the integers only.
3. `(T[ρ_N] - N c_TF ∫ ρ^{5/3}) / N^{1/3}` is bounded for `N > 0`, and its limit superior is
   strictly larger than `(1/72) ∫ |∇ρ|²/ρ`, for real `N → ∞` and for integers `N → ∞`. -/
def ExpectedFails (ρ : Pos 3 → ℝ) : Prop :=
  Benchmark ρ ∧ ∫ x, ρ x = 1 ∧ AllFinite ρ ∧ ¬ Expected ρ ∧ ¬ ExpectedNat ρ ∧
    (∃ C : ℝ, ∀ N : ℝ, 0 < N → |quotient ρ N| ≤ C) ∧
    1 / 72 * gradInt ρ <
      limsup (fun N : ℝ => (T (scaled ρ N) - N * cTF * bulkInt ρ) / N ^ (1 / 3 : ℝ)) atTop ∧
    1 / 72 * gradInt ρ <
      limsup (fun N : ℕ => (T (scaled ρ N) - N * cTF * bulkInt ρ) / (N : ℝ) ^ (1 / 3 : ℝ)) atTop

/-- **(2)**, with an explicit density: `cutDensity R` for every `R > 1`. -/
theorem cutDensity_fails {R : ℝ} (hR : 1 < R) : ExpectedFails (cutDensity R) := by
  have hB := benchmark_cutFishEye hR.le
  have hσ := regular_iff.1 hB.regular
  have hm := integral_pos_of_regular hB.regular
  have hB' : Benchmark (cutDensity R) := hB.const_mul (inv_pos.2 hm)
  refine ⟨hB', ?_, hB'.regular.allFinite, ?_⟩
  · simp only [cutDensity, mult]
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  have hθ : 0 < thetaCoeff 3 R := by
    have h1 : 0 ≤ 2 * R / (1 + R ^ 2) := by positivity
    have h2 : 2 * R / (1 + R ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.2 hR)]
    have h3 : (2 * R / (1 + R ^ 2)) ^ (3 + 2) < 1 := pow_lt_one₀ h1 h2 (by norm_num)
    have h4 := energyP_pos hσ (hσ.exists_ne (by norm_num))
    have h5 := energyP_pos (inClass_fishEye (d := 3) (by norm_num))
      ((inClass_fishEye (d := 3) (by norm_num)).exists_ne (by norm_num))
    exact mul_pos (sub_pos.2 h3) (div_pos h5 h4)
  have hq : qCoeff 3 = 16 / 135 := by unfold qCoeff; norm_num
  have h1 : MapClusterPt (expectedCoeff 3 + qCoeff 3 * thetaCoeff 3 R) atTop
      (ratio .whole (cutFishEye 3 R)) := by
    change _ ∈ LimitPoints .whole (cutFishEye 3 R)
    rw [← setOf_mapClusterPt_ratioMult (by norm_num) hσ,
      (fishEyeFamilies 3 (by norm_num)).2.1 R hR, hq]
    constructor <;> linarith
  obtain ⟨b, hb1, hb2⟩ := exists_between (show (1 / 9 : ℝ) <
    expectedCoeff 3 + qCoeff 3 * thetaCoeff 3 R by
      rw [expectedCoeff_three, hq]; linarith)
  obtain ⟨δ, hδ, hf⟩ := frequently_mult hσ hb1 (h1.frequently (lt_mem_nhds hb2)) (inv_pos.2 hm)
  exact fails_of_frequently hB'.regular hδ hf

/-- **(2)**  There is a density of the benchmark class with integral `1` for which the expected
expansion is false. -/
theorem expected_fails : ∃ ρ : Pos 3 → ℝ, ExpectedFails ρ :=
  ⟨_, cutDensity_fails one_lt_two⟩

/-- The Gaussian density `(a/π)^{3/2} e^{-a|x|²}`, with integral `1`. -/
def gaussian (a : ℝ) : Pos 3 → ℝ := fun x => (a / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-a * ‖x‖ ^ 2)

theorem benchmark_gauss {a : ℝ} (ha : 0 < a) : Benchmark (gaussDensity 3 a) := by
  have hσ := inClass_gauss (d := 3) (by norm_num) ha
  refine ⟨hσ.smooth, hσ.pos, ⟨1, 1, a, a, one_pos, one_pos, ha, ha, fun x => ?_⟩, fun k => ?_⟩
  · rw [one_mul]; exact ⟨le_rfl, le_rfl⟩
  · have hF : Loc.BoundedDerivs fun (k : ℕ) (_ : ℝ) => if k = 0 then -a else 0 := by
      refine ⟨fun k s _ => ?_, fun k => ⟨_, fun s _ => le_rfl⟩⟩
      simpa using hasDerivAt_const s (if k = 0 then -a else 0)
    have hd (x : Pos 3) : fderiv ℝ (gaussDensity 3 a) x =
        gaussDensity 3 a x • ((if (0 : ℕ) = 0 then -a else 0) • Loc.dSq 3 x) :=
      ((Loc.hasFDerivAt_sq x).const_mul (-a)).exp.fderiv
    obtain ⟨C, -, hC⟩ := Loc.symAt_of_logDeriv hσ.smooth (fun x => (hσ.pos x).le)
      ((hF.contDiff 0).smul (Loc.dSq 3).contDiff) (fun n => by
        have h := Loc.symAt_smul (n := n) (hF.contDiff (d := 3) 0) (Loc.dSq 3).contDiff
          (fun i _ => Loc.symAt_radial hF i 0) fun i _ => Loc.symAt_dSq i
        simp only [one_mul] at h
        exact h) hd k
    exact ⟨C, hC⟩

/-- **The expected expansion holds** for the density `ρ` of the benchmark class with integral `1`;
nothing is infinite. -/
def ExpectedHolds (ρ : Pos 3 → ℝ) : Prop :=
  Benchmark ρ ∧ ∫ x, ρ x = 1 ∧ AllFinite ρ ∧ Expected ρ ∧ ExpectedNat ρ

/-- **(3)**  For the Gaussian densities `(a/π)^{3/2} e^{-a|x|²}`, `a > 0`, which are in the
benchmark class and have integral `1`, the expected expansion is true. -/
theorem gaussian_expected {a : ℝ} (ha : 0 < a) : ExpectedHolds (gaussian a) := by
  have hc : 0 < (a / Real.pi) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos ha Real.pi_pos) _
  have hB : Benchmark (gaussian a) := (benchmark_gauss ha).const_mul hc
  have hE : Expected (gaussian a) := expected_mult (inClass_gauss (by norm_num) ha)
    ((gaussianAndPower 3 (by norm_num)).1 a ha) hc
  refine ⟨hB, ?_, hB.regular.allFinite, hE, hE.nat⟩
  simp only [gaussian]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ha,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ Real.pi_ne_zero, div_self ha.ne', Real.one_rpow]

/-- The density `(4/π²) (1+|x|²)^{-3}`, with integral `1` (`integral_power`). -/
def power : Pos 3 → ℝ := fun x => 4 / Real.pi ^ 2 * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)

theorem power_eq : power = mult (4 / Real.pi ^ 2) (powerDensity 3 (3 : ℕ)) := by
  funext x; simp [power, mult, powerDensity]

theorem integral_power : ∫ x, power x = 1 := by
  have h := Sphere.integral_om_pow (d := 3) (by norm_num)
  have e (x : Pos 3) : Sphere.om x ^ 3 = 2 * Real.pi ^ 2 * power x := by
    have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    have h2 := Real.pi_ne_zero
    rw [Sphere.om, power, Real.rpow_neg h1.le, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    field_simp
    norm_num
  have h1 : Real.pi ^ ((3 : ℕ) / 2 : ℝ) * Real.Gamma ((3 : ℕ) / 2) = Real.pi ^ 2 / 2 := by
    have h2 : Real.Gamma ((3 : ℕ) / 2) = Real.sqrt Real.pi / 2 := by
      rw [show (((3 : ℕ) : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [h2, Real.sqrt_eq_rpow, mul_div_assoc', ← Real.rpow_add Real.pi_pos]
    norm_num
  have h3 : Real.Gamma (3 : ℕ) = 2 := by
    rw [show (((3 : ℕ) : ℝ)) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  simp_rw [e] at h
  rw [integral_const_mul, h1, h3] at h
  have h4 : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ h4 (h.trans ?_)
  ring

/-- `(T[ρ_N] - N c_TF ∫ ρ^{5/3}) / (N^{1/3} ∫ |∇ρ|²/ρ)`.  The expected value is `1/72`. -/
def coefficient (ρ : Pos 3 → ℝ) (N : ℝ) : ℝ :=
  (T (scaled ρ N) - N * cTF * bulkInt ρ) / (N ^ (1 / 3 : ℝ) * gradInt ρ)

theorem coefficient_eq (ρ : Pos 3 → ℝ) (N : ℝ) :
    coefficient ρ N = (gradInt ρ)⁻¹ * quotient ρ N := by
  rw [coefficient, quotient, ← div_div, div_eq_inv_mul _ (gradInt ρ)]

theorem mapClusterPt_const_mul {ι : Type*} {l : Filter ι} {f : ι → ℝ} {a : ℝ} (ha : a ≠ 0)
    {L : ℝ} : MapClusterPt L l (fun i => a * f i) ↔ MapClusterPt (a⁻¹ * L) l f := by
  constructor <;> intro h
  · have h1 := h.continuousAt_comp (f := fun x => a⁻¹ * x) (by fun_prop)
    simpa [Function.comp_def, inv_mul_cancel_left₀ ha] using h1
  · have h1 := h.continuousAt_comp (f := fun x => a * x) (by fun_prop)
    simpa [Function.comp_def, mul_inv_cancel_left₀ ha] using h1

/-- Functions with difference `→ 0` have the same limit points. -/
theorem mapClusterPt_of_sub {ι : Type*} {l : Filter ι} {f f' : ι → ℝ}
    (h : Tendsto (fun i => f i - f' i) l (𝓝 0)) {L : ℝ} (hL : MapClusterPt L l f) :
    MapClusterPt L l f' := by
  refine Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 fun ε hε => ?_
  refine ((hL.frequently (Metric.ball_mem_nhds L (half_pos hε))).and_eventually
    (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε))).mono fun i hi => ?_
  obtain ⟨h1, h2⟩ := hi
  rw [Real.dist_eq, abs_lt] at h1
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Integer `N`.**  The limit points along the integers are those along all real numbers. -/
theorem mapClusterPt_nat (h : Regular ρ) (L : ℝ) :
    MapClusterPt L atTop (fun N : ℕ => coefficient ρ N) ↔ MapClusterPt L atTop (coefficient ρ) := by
  refine ⟨fun hL => .of_comp (φ := fun N : ℕ => (N : ℝ)) tendsto_natCast_atTop_atTop hL,
    fun hL => .of_comp (φ := fun N : ℝ => ⌊N⌋₊) tendsto_nat_floor_atTop
      (mapClusterPt_of_sub ?_ hL)⟩
  have h1 := (tendsto_quotient_floor h).const_mul (gradInt ρ)⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun N => ?_
  simp only [coefficient_eq, Function.comp]
  ring

theorem regular_power : Regular power := by
  rw [power_eq]
  exact regular_iff.2 ((inClass_power (by norm_num) (by norm_num)).mult (by positivity))

theorem mapClusterPt_coefficient {σ : Pos 3 → ℝ} (hσ : InClass .whole σ) {c : ℝ} (hc : 0 < c)
    (L : ℝ) : MapClusterPt L atTop (coefficient (mult c σ)) ↔ 8 * L ∈ LimitPoints .whole σ := by
  have h1 : Regular (mult c σ) := regular_iff.2 (hσ.mult hc)
  have h2 : coefficient (mult c σ) =ᶠ[atTop] fun N => 1 / 8 * ratio .whole σ (c / 2 * N) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have := h1.gradInt_pos.ne'
    rw [coefficient_eq, quotient_mult hσ hc hN]
    field_simp
  rw [h2.mapClusterPt_iff, mapClusterPt_const_mul (f := fun N => ratio .whole σ (c / 2 * N))
    (by norm_num), mapClusterPt_comp_mul (by positivity : 0 < c / 2)]
  norm_num [LimitPoints]

/-- **The limit points** of `(T[ρ_N] - N c_TF ∫ ρ^{5/3}) / (N^{1/3} ∫ |∇ρ|²/ρ)` as `N → ∞` form the
set `A`.

1. `ρ` is bounded, smooth, strictly positive, `√ρ ∈ H¹`, `∫ ρ = 1`, and nothing is infinite; the
   number `∫ |∇ρ|²/ρ` in the denominator is positive.
2. The quotient is bounded for `N > 0`, so that there is no limit point at infinity.
3. The set of all limit points in `ℝ` is `A`, for `N → ∞` through all real numbers and for `N → ∞`
   through the integers. -/
def LimitPointsAre (ρ : Pos 3 → ℝ) (A : Set ℝ) : Prop :=
  Regular ρ ∧ ∫ x, ρ x = 1 ∧ AllFinite ρ ∧ 0 < gradInt ρ ∧
    (∃ C : ℝ, ∀ N : ℝ, 0 < N →
      |(T (scaled ρ N) - N * cTF * bulkInt ρ) / (N ^ (1 / 3 : ℝ) * gradInt ρ)| ≤ C) ∧
    {L : ℝ | MapClusterPt L atTop fun N : ℝ =>
      (T (scaled ρ N) - N * cTF * bulkInt ρ) / (N ^ (1 / 3 : ℝ) * gradInt ρ)} = A ∧
    {L : ℝ | MapClusterPt L atTop fun N : ℕ =>
      (T (scaled ρ N) - N * cTF * bulkInt ρ) / ((N : ℝ) ^ (1 / 3 : ℝ) * gradInt ρ)} = A

/-- **(4)**  For `ρ = (4/π²)(1+|x|²)^{-3}` the set of limit points is the interval
`[7/15 · 1/72, 31/15 · 1/72]`. -/
theorem power_limitPoints :
    LimitPointsAre power (Icc (7 / 15 * (1 / 72)) (31 / 15 * (1 / 72))) := by
  have h := regular_power
  have hq : qCoeff 3 = 16 / 135 := by unfold qCoeff; norm_num
  have h1 : {L : ℝ | MapClusterPt L atTop (coefficient power)} =
      Icc (7 / 15 * (1 / 72)) (31 / 15 * (1 / 72)) := by
    ext L
    rw [mem_ofPred_eq, power_eq, mapClusterPt_coefficient
      (inClass_power (by norm_num) (by norm_num)) (by positivity),
      fishEyeLimitPoints 3 (by norm_num), hq, expectedCoeff_three, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  refine ⟨h, integral_power, h.allFinite, h.gradInt_pos, ?_, h1, ?_⟩
  · obtain ⟨C, hC⟩ := exists_abs_quotient_le
    refine ⟨C, fun N hN => ?_⟩
    have h2 := h.gradInt_pos
    change |coefficient power N| ≤ C
    rw [coefficient_eq, abs_mul, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, mul_comm]
    exact hC _ h N hN
  rw [← h1]
  ext L
  exact mapClusterPt_nat h L

/-- `∫ |∇ρ|²/ρ = 27/4` for the density of (4).  So `(T[ρ_N] - N c_TF ∫ ρ^{5/3}) / N^{1/3}` has the
limit points `[7/160, 31/160]`, instead of the expected limit `15/160`. -/
theorem gradInt_power : gradInt power = 27 / 4 := by
  have e : power = fun x => 3 * Sphere.rhoInf 3 x := by
    funext x
    have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    have h2 := Real.pi_ne_zero
    rw [Sphere.rhoInf, show Sphere.L0 3 = 1 / (6 * Real.pi ^ 2) from L0_three, Sphere.om, power,
      Real.rpow_neg h1.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
    norm_num
  have h1 := energyP_eq regular_power
  have h2 : energyP .whole power = 27 / 16 := by
    change (Kinetic.gradCost power).toReal = _
    rw [e, Kinetic.gradCost_const_mul (by norm_num), Sphere.gradCost_rho (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  linarith

/-- **All results in atomic units.** -/
theorem atomicUnits :
    (∀ ρ : Pos 3 → ℝ, Regular ρ → CorrectExpansion ρ) ∧
    (∀ ρ : Pos 3 → ℝ, Benchmark ρ → Regular ρ) ∧
    (∃ ρ : Pos 3 → ℝ, ExpectedFails ρ) ∧
    (∀ a : ℝ, 0 < a → ExpectedHolds (gaussian a)) ∧
    LimitPointsAre power (Icc (7 / 15 * (1 / 72)) (31 / 15 * (1 / 72))) :=
  ⟨fun _ => expansion_atomic, fun _ => Benchmark.regular, expected_fails,
    fun _ => gaussian_expected, power_limitPoints⟩

end NextOrder.AtomicUnits

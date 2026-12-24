/-
The integrals of a round in terms of the allowed error.
-/
module

public import Determinant.NextState.Potential

/-!
# Bounds by the allowed error

With `J = errJ N ρ G`: `∫ ρ^(2/d) ρ = B 1 ρ / tfConst`, `∫ ρ^(2/d) ρ r ≤ C J`,
`∫ ρ r^12 ≤ C (X + N^(-7))`, `B 1 ρ ≤ N^(2/3) J`, and the coupling of points with different
densities is at most `C N^(1/3) J` for a state with `energy ≤ B 1 ρ + C J`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ} {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ}

/-- The semiclassical part of the error. -/
theorem IsData.rpow_mul_B_nonneg (hD : IsData N ρ G) :
    0 ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ :=
  mul_nonneg (by positivity) (B_nonneg 1 hD.admissible.nonneg)

/-- The gradient part of the error. -/
theorem IsData.grad_le_errJ (hD : IsData N ρ G) : ∑ j, ∫ x, G j x ^ 2 ≤ errJ N ρ G :=
  le_add_of_nonneg_right hD.rpow_mul_B_nonneg

/-- The semiclassical part of the error. -/
theorem IsData.rpow_mul_B_le_errJ (_hD : IsData N ρ G) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ ≤ errJ N ρ G :=
  le_add_of_nonneg_left (gradTerm_nonneg G)

/-- The error is not negative. -/
theorem IsData.errJ_nonneg (hD : IsData N ρ G) : 0 ≤ errJ N ρ G :=
  hD.rpow_mul_B_nonneg.trans hD.rpow_mul_B_le_errJ

/-- `N^(-2/3) ∫ ρ^(1+2/d) ≤ C J`. -/
theorem IsData.rpow_mul_integral_le (hd : 2 ≤ d) (hD : IsData N ρ G) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) * ∫ x, ρ x ^ (1 + (2 : ℝ) / d) ≤
      (tfConst d 1)⁻¹ * errJ N ρ G := by
  rw [le_inv_mul_iff₀ (tfConst_one_pos hd)]
  refine le_trans (le_of_eq ?_) hD.rpow_mul_B_le_errJ
  rw [B]
  ring

/-- `B 1 ρ ≤ N^(2/3) J`. -/
theorem IsData.B_le (hD : IsData N ρ G) (hN : 1 ≤ N) :
    B 1 ρ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * errJ N ρ G := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hN0]
    norm_num
  calc B 1 ρ = (N : ℝ) ^ ((2 : ℝ) / 3) * ((N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD.rpow_mul_B_le_errJ (by positivity)

/-- `∫ ρ^(2/d) ρ` is a multiple of the semiclassical term. -/
theorem IsData.potMass_eq (hd : 2 ≤ d) (hD : IsData N ρ G) :
    potMass ρ = ENNReal.ofReal ((tfConst d 1)⁻¹ * B 1 ρ) := by
  have h1 := (mainTheorem d hd).1 ρ G hD.admissible
  rw [potMass, B, inv_mul_cancel_left₀ (tfConst_one_pos hd).ne',
    ofReal_integral_eq_lintegral_ofReal h1
      (.of_forall fun x => Real.rpow_nonneg (hD.admissible.nonneg x) _)]
  exact lintegral_congr fun x => by rw [rpow_mul_self hd hD.admissible]

/-- **The potential energy of the error is at most `C J`.** -/
theorem IsRound.radPot_le (hd : 2 ≤ d) (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    radPot N ρ e k ≤ ENNReal.ofReal ((A + (tfConst d 1)⁻¹) * errJ N ρ G) := by
  have hρ := hD.admissible.nonneg
  have h1 := h.pot_int
  have h2 := ((mainTheorem d hd).1 ρ G hD.admissible).const_mul ((N : ℝ) ^ (-(2 : ℝ) / 3))
  have h3 (x : Rd d) : ρ x ^ ((2 : ℝ) / d) * (ρ x * rad N e k x) =
      ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x)) +
        (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x ^ (1 + (2 : ℝ) / d) := by
    rw [← rpow_mul_self hd hD.admissible, rad]
    ring
  have h4 (x : Rd d) : 0 ≤ ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x)) +
      (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x ^ (1 + (2 : ℝ) / d) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (hρ x) _) (mul_nonneg (hρ x)
      (add_nonneg (abs_nonneg _) (h.k_nonneg x))))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hρ x) _))
  calc radPot N ρ e k = ∫⁻ x, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x)) +
        (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x ^ (1 + (2 : ℝ) / d)) :=
        lintegral_congr fun x => by rw [h3]
    _ = ENNReal.ofReal (∫ x, (ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x)) +
        (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x ^ (1 + (2 : ℝ) / d))) :=
        (ofReal_integral_eq_lintegral_ofReal (h1.add h2) (.of_forall h4)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add h1 h2, integral_const_mul]
        linarith [h.pot_le, hD.rpow_mul_integral_le hd]

/-- **The high moment of the error is at most `C (X + N^(-7))`.** -/
theorem IsRound.radMoment_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (hN : 1 ≤ N) :
    radMoment N ρ e k ≤ ENNReal.ofReal (2 ^ 11 * (A * X + (N : ℝ) ^ (-7 : ℝ))) := by
  have hρ := hD.admissible.nonneg
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set τ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have h1 := h.moment_int
  have h2 : Integrable fun x => ρ x * τ ^ 12 := hD.integrable.mul_const _
  have hom (x : Rd d) : 0 ≤ |e x| + k x := add_nonneg (abs_nonneg _) (h.k_nonneg x)
  have h3 (x : Rd d) : ρ x * rad N e k x ^ 12 ≤
      2 ^ 11 * (ρ x * (|e x| + k x) ^ 12 + ρ x * τ ^ 12) := by
    have h4 := add_pow_le (hom x) hτ0 12
    have h5 : rad N e k x = |e x| + k x + τ := by rw [rad, add_assoc]
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h4 (hρ x)).trans (le_of_eq ?_)
    norm_num
    ring
  have h6 : (N : ℝ) * τ ^ 12 = (N : ℝ) ^ (-7 : ℝ) := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by norm_num)]
    norm_num
  calc radMoment N ρ e k
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ 11 * (ρ x * (|e x| + k x) ^ 12 + ρ x * τ ^ 12)) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h3 x)
    _ = ENNReal.ofReal (∫ x, 2 ^ 11 * (ρ x * (|e x| + k x) ^ 12 + ρ x * τ ^ 12)) :=
        (ofReal_integral_eq_lintegral_ofReal ((h1.add h2).const_mul _) (.of_forall fun x =>
          mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hρ x) (pow_nonneg (hom x) 12))
            (mul_nonneg (hρ x) (by positivity))))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add h1 h2, integral_mul_const, hD.mass, h6]
        linarith [h.moment_le]

/-- **The coupling of points with different densities** for a state with a good energy. -/
theorem exists_farInt_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam → ∀ c : ℝ, 0 ≤ c →
        energy W ≤ ENNReal.ofReal (B 1 ρ + c * errJ N ρ G) →
          farInt ρ W ≤ ENNReal.ofReal (C * (c + 1) * ((N : ℝ) ^ ((1 : ℝ) / 3) * errJ N ρ G)) := by
  obtain ⟨C, hC, h⟩ := far_coupling hd
  refine ⟨2 * C, by positivity, fun N hN ρ G hD n W lam hW c hc hE => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ := hD.errJ_nonneg
  have hB : 0 ≤ B 1 ρ := B_nonneg 1 hD.admissible.nonneg
  set J : ℝ := errJ N ρ G with hJdef
  set a : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have ha2 : (N : ℝ) ^ ((2 : ℝ) / 3) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hEt : (energy W).toReal ≤ B 1 ρ + c * J :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  have h1 : excess ρ G W ≤ (c + 1) * J := by
    have h2 : max ((energy W).toReal - B 1 ρ) 0 ≤ c * J := max_le (by linarith) (by positivity)
    rw [excess]
    linarith [hD.grad_le_errJ]
  have h3 : √(excess ρ G W * B 1 ρ) ≤ (c + 1) * (a * J) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h4 := hD.B_le hN
    rw [ha2] at h4
    calc excess ρ G W * B 1 ρ ≤ (c + 1) * J * (a ^ 2 * J) := by gcongr
      _ = (c + 1) * (a * J) ^ 2 := by ring
      _ ≤ (c + 1) ^ 2 * (a * J) ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  have h5 : J ≤ a * J := le_mul_of_one_le_left hJ ha1
  refine (h ρ G hD.measurable hD.admissible n W lam hW
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc C * (√(excess ρ G W * B 1 ρ) + excess ρ G W)
      ≤ C * ((c + 1) * (a * J) + (c + 1) * (a * J)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end Determinant

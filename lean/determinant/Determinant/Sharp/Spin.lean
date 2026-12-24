/-
The sharp bound for any number of spin states.
-/
module

public import Determinant.Sharp.Gagliardo
public import Determinant.Sharp.One
public import Determinant.Spin

/-!
# Any number of spin states

* `exists_slater_spin_le`: `q ≤ N`; the bound for one spin state is used for every part.
* `exists_slater_spin_gt`: `N < q`; there is at most one particle in every spin state.
* `sharpBound`: the sharp bound for `d ≥ 2`.
* `sharpBoundThree`: for `d ≥ 3` the second error term is at most `C ∫ |∇√ρ|²` if `q ≤ N`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-- If `q ≤ N`, then `n_j^(-2/3) ≤ 2 (q/N)^(2/3)`. -/
theorem spinCount_rpow_le {q N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) (j : Fin q) :
    (spinCount q N j : ℝ) ^ (-(2 : ℝ) / 3) ≤ 2 * ((q : ℝ) / N) ^ ((2 : ℝ) / 3) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hq.trans hqN
  have h1 : (0 : ℝ) < N / (2 * q) := by positivity
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc (spinCount q N j : ℝ) ^ (-(2 : ℝ) / 3) ≤ ((N : ℝ) / (2 * q)) ^ (-(2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos h1 (half_le_spinCount hq hqN j) (by norm_num)
    _ = (2 * ((q : ℝ) / N)) ^ ((2 : ℝ) / 3) := by
        rw [neg_div, Real.rpow_neg h1.le, ← Real.inv_rpow h1.le, inv_div, mul_div_assoc]
    _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * ((q : ℝ) / N) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by gcongr

/-- **At least one particle for every spin state.** -/
theorem exists_slater_spin_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, q ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal
          (B q ρ + C * ((∑ j, ∫ x, G j x ^ 2) + ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ)) := by
  obtain ⟨C, hC, h1⟩ := exists_slater_one hd
  refine ⟨4 * C + 1, by positivity, fun q hq N hqN ρ G hρ hm => ?_⟩
  have hN : 1 ≤ N := hq.trans hqN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 := sum_integral_sq_nonneg G
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hB0 : 0 ≤ B q ρ := B_nonneg q hρ.nonneg
  set y : ℝ := (q : ℝ) / N with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hqN)
  set x : ℝ := y ^ ((2 : ℝ) / 3) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one hy0.le hy1 (by norm_num)
  have hyx : y ^ 2 ≤ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
  have hc (j : Fin q) : 0 ≤ (spinCount q N j : ℝ) / N := by positivity
  set b : Fin q → ℝ := fun j => B 1 (fun x => (spinCount q N j : ℝ) / N * ρ x) with hb
  have hb0 (j : Fin q) : 0 ≤ b j := B_nonneg 1 fun x => mul_nonneg (hc j) (hρ.nonneg x)
  obtain ⟨Ψ, h2, h3⟩ := exists_slater_of_parts hq hN (ρ := ρ) (fun j => ENNReal.ofReal
      (b j + C * ((spinCount q N j : ℝ) / N * P + 2 * x * b j))) fun j hj => by
    obtain ⟨ψ, h4, h5⟩ := h1 _ hj _ _ (admissible_const_mul hρ (hc j)) (integral_part hN hm _)
    refine ⟨ψ, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [errJ, sum_integral_sq_const_mul G (hc j)]
    have h6 := spinCount_rpow_le hq hqN j
    have h7 := hb0 j
    gcongr
  refine ⟨Ψ, h2, h3.trans ?_⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by
    have := hb0 j
    have := hc j
    positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_spinCount_div hq hN, one_mul]
  have h4 : (2 : ℝ) / d ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hd)
  have h5 : 2 / (d : ℝ) * y ^ 2 ≤ x := (mul_le_of_le_one_left (sq_nonneg _) h4).trans hyx
  have h6 : ∑ j, b j ≤ (1 + x) * B q ρ := (sum_B_part_le hd hq hN hρ.nonneg).trans (by gcongr)
  have h7 : ∑ j, b j ≤ 2 * B q ρ := h6.trans (by gcongr; linarith)
  calc ∑ j, b j + C * (P + 2 * x * ∑ j, b j)
      ≤ (1 + x) * B q ρ + C * (P + 2 * x * (2 * B q ρ)) := by gcongr
    _ ≤ B q ρ + (4 * C + 1) * (P + x * B q ρ) := by
        have h8 : 0 ≤ C * P := by positivity
        linarith

/-- **More spin states than particles.** -/
theorem exists_slater_spin_gt (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q N : ℕ, 1 ≤ N → N < q →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal (C * ∑ j, ∫ x, G j x ^ 2) := by
  obtain ⟨C, hC, h1⟩ := few_particles hd
  refine ⟨C, hC, fun q N hN hqN ρ G hρ hm => ?_⟩
  have hq : 1 ≤ q := by lia
  have hP0 := sum_integral_sq_nonneg G
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hc (j : Fin q) : 0 ≤ (spinCount q N j : ℝ) / N := by positivity
  obtain ⟨Ψ, h2, h3⟩ := exists_slater_of_parts hq hN (ρ := ρ) (fun j => ENNReal.ofReal
      (C * ((spinCount q N j : ℝ) / N * P))) fun j hj => by
    obtain ⟨ψ, h4, h5⟩ := h1 _ hj _ _ (admissible_const_mul hρ (hc j)) (integral_part hN hm _)
    have h6 : spinCount q N j = 1 := le_antisymm (spinCount_le_one hqN j) hj
    refine ⟨ψ, h4, h5.trans (le_of_eq ?_)⟩
    rw [sum_integral_sq_const_mul G (hc j), ← hP, h6]
    norm_num
  refine ⟨Ψ, h2, h3.trans (le_of_eq ?_)⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hC (mul_nonneg (hc j) hP0),
    ← Finset.mul_sum, ← Finset.sum_mul, sum_spinCount_div hq hN, one_mul]

/-- **The sharp bound** for every dimension `d ≥ 2`. -/
theorem sharpBound (hd : 2 ≤ d) : SharpBound d := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_slater_spin_le hd
  obtain ⟨C₂, hC₂, h2⟩ := exists_slater_spin_gt (d := d) (by lia)
  refine ⟨C₁ + C₂, fun q hq N hN ρ G hρ hm => ?_⟩
  have hP0 := sum_integral_sq_nonneg G
  have hB0 : 0 ≤ B q ρ := B_nonneg q hρ.nonneg
  have hE0 : 0 ≤ (∑ j, ∫ x, G j x ^ 2) + ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ := by positivity
  have hR0 : 0 ≤ B q ρ + (C₁ + C₂) *
      ((∑ j, ∫ x, G j x ^ 2) + ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ) := by positivity
  suffices H : ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal (B q ρ + (C₁ + C₂) *
        ((∑ j, ∫ x, G j x ^ 2) + ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ)) by
    obtain ⟨ψ, h3, h4⟩ := H
    exact ⟨ψ, h3, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4,
      ENNReal.toReal_le_of_le_ofReal hR0 h4⟩
  rcases le_or_gt q N with hqN | hqN
  · obtain ⟨ψ, h3, h4⟩ := h1 q hq N hqN ρ G hρ hm
    refine ⟨ψ, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    linarith
  · obtain ⟨ψ, h3, h4⟩ := h2 q N hN hqN ρ G hρ hm
    refine ⟨ψ, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine le_add_of_nonneg_of_le hB0 (mul_le_mul (by linarith) ?_ hP0 (by positivity))
    exact le_add_of_nonneg_right (by positivity)

/-- For `d ≥ 3` and `q ≤ N` the second error term is at most a multiple of the first one. -/
theorem second_error_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, q ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ ≤ C * ∑ j, ∫ x, G j x ^ 2 := by
  obtain ⟨C, hC, h1⟩ := B_le_rpow_mul_grad (d := d) (by lia)
  refine ⟨C, hC, fun q hq N hqN ρ G hρ hm => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hq.trans hqN
  have hP0 := sum_integral_sq_nonneg G
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hy0 : (0 : ℝ) < q / N := by positivity
  have hy1 : (q : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hqN)
  have hd3 : (2 : ℝ) / d ≤ 2 / 3 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    gcongr
  have h2 : (q : ℝ) ^ (-(2 : ℝ) / d) * (N : ℝ) ^ ((2 : ℝ) / d) =
      ((q : ℝ) / N) ^ (-(2 : ℝ) / d) := by
    rw [Real.div_rpow hq0.le hN0.le, neg_div, Real.rpow_neg hN0.le, div_inv_eq_mul]
  calc ((q : ℝ) / N) ^ ((2 : ℝ) / 3) * B q ρ
      ≤ ((q : ℝ) / N) ^ ((2 : ℝ) / 3) *
        ((q : ℝ) ^ (-(2 : ℝ) / d) * (C * (N : ℝ) ^ ((2 : ℝ) / d) * P)) := by
        rw [B_eq_rpow_mul]
        gcongr
        exact h1 N (hq.trans hqN) ρ G hρ hm
    _ = ((q : ℝ) / N) ^ ((2 : ℝ) / 3) *
        ((q : ℝ) ^ (-(2 : ℝ) / d) * (N : ℝ) ^ ((2 : ℝ) / d)) * (C * P) := by ring
    _ = ((q : ℝ) / N) ^ ((2 : ℝ) / 3 + -(2 : ℝ) / d) * (C * P) := by
        rw [h2, ← Real.rpow_add hy0]
    _ ≤ C * P := by
        refine mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hy0.le hy1 ?_)
        rw [neg_div]
        linarith

/-- **The sharp bound without the second error term**, for `d ≥ 3`. -/
theorem sharpBoundThree (hd : 3 ≤ d) : SharpBoundThree d := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_slater_spin_le (d := d) (by lia)
  obtain ⟨C₂, hC₂, h2⟩ := exists_slater_spin_gt (d := d) (by lia)
  obtain ⟨C₃, hC₃, h3⟩ := second_error_le hd
  refine ⟨C₁ * (1 + C₃) + C₂, fun q hq N hN ρ G hρ hm => ?_⟩
  have hP0 := sum_integral_sq_nonneg G
  have hB0 : 0 ≤ B q ρ := B_nonneg q hρ.nonneg
  suffices H : ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal
        (B q ρ + (C₁ * (1 + C₃) + C₂) * ∑ j, ∫ x, G j x ^ 2) by
    obtain ⟨ψ, h4, h5⟩ := H
    exact ⟨ψ, h4, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h5,
      ENNReal.toReal_le_of_le_ofReal (by positivity) h5⟩
  rcases le_or_gt q N with hqN | hqN
  · obtain ⟨ψ, h4, h5⟩ := h1 q hq N hqN ρ G hρ hm
    refine ⟨ψ, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h6 := mul_le_mul_of_nonneg_left (h3 q hq N hqN ρ G hρ hm) hC₁
    have h7 := mul_nonneg hC₂ hP0
    linarith
  · obtain ⟨ψ, h4, h5⟩ := h2 q N hN hqN ρ G hρ hm
    refine ⟨ψ, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine le_add_of_nonneg_of_le hB0 (mul_le_mul_of_nonneg_right ?_ hP0)
    exact le_add_of_nonneg_left (by positivity)

end Determinant

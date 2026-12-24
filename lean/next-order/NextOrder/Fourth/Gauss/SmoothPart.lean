module

public import NextOrder.Fourth.Gauss.SmoothPartArea
public import NextOrder.Fourth.Gauss.SmoothPartOsc
public import NextOrder.Fourth.Stub.G4
public import NextOrder.Fourth.Stub.G7

/-!
# The smooth part of the Riesz mean (node B of Theorem G)

`ries_le`: the Riesz mean `ries d K s` is at most its classical value, minus the coefficient of
`s^{-2}`, minus the oscillating term, up to `O(s^{-51/20})`.

The sum over the energies is `kappa_sum`; the three sums over the angular momenta are `area_sum`
(Euler-Maclaurin), `xi_sum` (a Riemann sum) and `osc_sum` (`δ → 0`); the constants are `moment_area`
and `moment_second`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G8

/-- The sum over the energies in one channel, also for the channels with `κ_max ≤ δ`. -/
theorem channel_le (K : ℕ) : ∃ C ≥ 0, ∃ K' : ℕ, ∃ s₀ ≥ 3, ∀ s ≥ s₀, ∀ ν ≥ 0,
    (∫ κ in del s..1, cnt K s κ ν) ≤ s * aa (del s) ((ν / s) ^ 2) -
      (if del s < kmax ((ν / s) ^ 2) then xi (del s) ((ν / s) ^ 2) / s +
        bern2 (1 / 2 + s * Gauss.act (del s) ((ν / s) ^ 2)) /
          (2 * s * jac (del s) ((ν / s) ^ 2)) else 0) + C * Real.log s ^ K' * s⁻¹ ^ 2 := by
  obtain ⟨C, K', s₀, H⟩ := kappa_sum K
  refine ⟨|C|, abs_nonneg C, K', max s₀ 3, le_max_right _ _, fun s hs ν hν => ?_⟩
  have hs3 : 3 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hδ := del_mem hs3
  have hl := one_le_log hs3
  have e2 : s ^ (-2 : ℝ) = s⁻¹ ^ 2 := by
    rw [Real.rpow_neg hs0.le, inv_pow]; norm_cast
  split_ifs with h
  · have h1 := (abs_le.1 (H s ((le_max_left _ _).trans hs) ν hν h)).2
    rw [e2] at h1
    have h2 : C * s⁻¹ ^ 2 * Real.log s ^ K' ≤ |C| * Real.log s ^ K' * s⁻¹ ^ 2 := by
      have : C * (Real.log s ^ K' * s⁻¹ ^ 2) ≤ |C| * (Real.log s ^ K' * s⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      linarith
    linarith
  · have h1 : ∫ κ in del s..1, cnt K s κ ν = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro κ hκ
        rw [uIcc_of_le (by linarith [hδ.2])] at hκ
        exact ite_eq_right fun h2 => h (hκ.1.trans_lt h2)
    have h2 : aa (del s) ((ν / s) ^ 2) = 0 := by
      unfold aa
      rw [max_eq_left (not_lt.1 h), intervalIntegral.integral_same]
    rw [h1, h2, mul_zero, sub_zero, zero_add]
    positivity

theorem osc_eq {s : ℝ} (hs : 0 < s) {d : ℕ} (hd : 2 ≤ d) : osc d s = s⁻¹ ^ 2 / 2 *
    ((s ^ (d - 1))⁻¹ * ∑ l ∈ (Finset.range ⌈s⌉₊).filter
      (fun l => nuu d l / s < Real.exp (-(1 / 2))), Gauss.mult d l / jac 0 ((nuu d l / s) ^ 2) *
        bern2 (1 / 2 + s * Gauss.act 0 ((nuu d l / s) ^ 2))) := by
  have e : s ^ (-(d : ℝ) - 1) = s⁻¹ ^ 2 * (s ^ (d - 1))⁻¹ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show -((2 + n : ℕ) : ℝ) - 1 = -((n + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hs.le,
      Real.rpow_natCast, show 2 + n - 1 = n + 1 by omega, inv_pow, ← mul_inv, ← pow_add]
    congr 2; omega
  unfold osc
  rw [e]; ring

end NextOrder.Fourth.G8

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G8

/-- **B.**  The Riesz mean: classical value, second coefficient, oscillating term. -/
theorem ries_le (d : ℕ) (hd : 2 ≤ d) (K : ℕ) : ∃ C s₀ : ℝ, ∀ s ≥ s₀,
    ries d K s ≤ cl d - mas d * del s - se d * s ^ (-2 : ℝ) - osc d s +
      C * s ^ (-(51 / 20) : ℝ) := by
  obtain ⟨C, hC, K', s₀, hs₀, H⟩ := channel_le K
  obtain ⟨C₁, hC₁, H₁⟩ := area_sum d hd
  obtain ⟨C₂, H₂⟩ := moment_area d hd
  obtain ⟨C₃, hC₃, H₃⟩ := xi_sum d hd
  obtain ⟨C₄, H₄⟩ := moment_second d hd
  obtain ⟨C₅, hC₅, s₁, hs₁, H₅⟩ := osc_sum d hd
  obtain ⟨C₆, hC₆, H₆⟩ := sum_mult hd
  obtain ⟨C₇, hC₇, H₇⟩ := absorb K'
  refine ⟨C₁ + |C₂| + (C₃ + |C₄|) + C₅ / 2 + C * C₆ * C₇, max s₀ s₁, fun s hs => ?_⟩
  have hs' : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs3 : 3 ≤ s := hs₀.trans hs'
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hδ := del_mem hs3
  have hl := one_le_log hs3
  have e2 : s ^ (-2 : ℝ) = s⁻¹ ^ 2 := by
    rw [Real.rpow_neg hs0.le, inv_pow]; norm_cast
  have h2 : 0 ≤ s⁻¹ ^ 2 := by positivity
  set P := (s ^ (d - 1))⁻¹ with hP
  have hP0 : 0 < P := by positivity
  set G := (Finset.range ⌈s⌉₊).filter (fun l => del s < kmax ((nuu d l / s) ^ 2)) with hG
  set SA := ∑ l ∈ Finset.range ⌈s⌉₊, mult d l * aa (del s) ((nuu d l / s) ^ 2) with hSA
  set SX := ∑ l ∈ G, mult d l * xi (del s) ((nuu d l / s) ^ 2) with hSX
  set SO := ∑ l ∈ G, mult d l / jac (del s) ((nuu d l / s) ^ 2) *
    bern2 (1 / 2 + s * act (del s) ((nuu d l / s) ^ 2)) with hSO
  set SM := ∑ l ∈ Finset.range ⌈s⌉₊, mult d l with hSM
  obtain ⟨C₈, hm⟩ := mult_le d hd
  -- the sum over the energies
  have step : ries d K s ≤ P * SA - s⁻¹ ^ 2 * (P * SX) - s⁻¹ ^ 2 / 2 * (P * SO) +
      C * Real.log s ^ K' * s⁻¹ ^ 3 * (P * SM) := by
    have e0 : s ^ (-(d : ℝ)) = P * s⁻¹ := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, hP, show 2 + n - 1 = n + 1 by omega, ← mul_inv,
        ← pow_succ]
      congr 2; omega
    have e1 : P * SA - s⁻¹ ^ 2 * (P * SX) - s⁻¹ ^ 2 / 2 * (P * SO) +
        C * Real.log s ^ K' * s⁻¹ ^ 3 * (P * SM) = P * s⁻¹ * ∑ l ∈ Finset.range ⌈s⌉₊,
          mult d l * (s * aa (del s) ((nuu d l / s) ^ 2) -
            (if del s < kmax ((nuu d l / s) ^ 2) then xi (del s) ((nuu d l / s) ^ 2) / s +
              bern2 (1 / 2 + s * act (del s) ((nuu d l / s) ^ 2)) /
                (2 * s * jac (del s) ((nuu d l / s) ^ 2)) else 0) +
                  C * Real.log s ^ K' * s⁻¹ ^ 2) := by
      rw [hSA, hSX, hSO, hSM, hG, Finset.sum_filter, Finset.sum_filter]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · field_simp
        ring
      · field_simp
        ring
    unfold ries
    rw [e0, e1]
    gcongr with l hl'
    · exact (hm l).1
    · exact H s hs' _ (nuu_nonneg hd l)
  -- the sums over the angular momenta
  have t1 := (abs_le.1 (H₁ s hs3)).2
  have t2 := (abs_le.1 (H₂ _ hδ)).2
  have t3 := (abs_le.1 (H₃ s hs3)).1
  have t4 := (abs_le.1 (H₄ _ hδ)).1
  have t5 := (abs_le.1 (H₅ s ((le_max_right _ _).trans hs))).1
  have t6 : P * SM ≤ C₆ := by
    calc _ ≤ P * (C₆ * s ^ (d - 1)) := by gcongr; exact H₆ s hs1
      _ = C₆ := by rw [hP]; field_simp
  have t7 := H₇ s hs3
  rw [osc_eq hs0 hd, e2]
  set y := s ^ (-(51 / 20) : ℝ) with hy
  set z := s ^ (-(11 / 20) : ℝ) with hz
  have hy0 : 0 < y := Real.rpow_pos_of_pos hs0 _
  have hz0 : 0 < z := Real.rpow_pos_of_pos hs0 _
  have eyz : s⁻¹ ^ 2 * z = y := by
    rw [← e2, hz, hy, ← Real.rpow_add hs0]; norm_num
  have t2' : C₂ * del s ^ (9 / 5 : ℝ) ≤ |C₂| * y := by
    refine mul_le_mul (le_abs_self C₂) ?_ (Real.rpow_nonneg hδ.1.le _) (abs_nonneg _)
    rw [del_rpow hs3]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have t4' : C₄ * del s ^ (2 / 5 : ℝ) ≤ |C₄| * z := by
    refine mul_le_mul (le_abs_self C₄) ?_ (Real.rpow_nonneg hδ.1.le _) (abs_nonneg _)
    rw [del_rpow hs3]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  set O := P * ∑ l ∈ (Finset.range ⌈s⌉₊).filter
      (fun l => nuu d l / s < Real.exp (-(1 / 2))), mult d l / jac 0 ((nuu d l / s) ^ 2) *
        bern2 (1 / 2 + s * act 0 ((nuu d l / s) ^ 2)) with hO
  change -(C₄ * del s ^ (2 / 5 : ℝ)) ≤ _ - (se d + endc d) at t4
  have u3 : -(s⁻¹ ^ 2 * (P * SX)) ≤ -(s⁻¹ ^ 2 * (se d + endc d)) + (C₃ + |C₄|) * y := by
    have : se d + endc d - (C₃ + |C₄|) * z ≤ P * SX := by linarith
    have := mul_le_mul_of_nonneg_left this h2
    have e : s⁻¹ ^ 2 * (se d + endc d - (C₃ + |C₄|) * z) =
      s⁻¹ ^ 2 * (se d + endc d) - (C₃ + |C₄|) * (s⁻¹ ^ 2 * z) := by ring
    rw [e, eyz] at this
    linarith
  have u5 : -(s⁻¹ ^ 2 / 2 * (P * SO)) ≤ -(s⁻¹ ^ 2 / 2 * O) + C₅ / 2 * y := by
    have : O - C₅ * z ≤ P * SO := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ s⁻¹ ^ 2 / 2)
    have e : s⁻¹ ^ 2 / 2 * (O - C₅ * z) = s⁻¹ ^ 2 / 2 * O - C₅ / 2 * (s⁻¹ ^ 2 * z) := by ring
    rw [e, eyz] at this
    linarith
  have u6 : C * Real.log s ^ K' * s⁻¹ ^ 3 * (P * SM) ≤ C * C₆ * C₇ * y := by
    calc _ ≤ C * Real.log s ^ K' * s⁻¹ ^ 3 * C₆ := by gcongr
      _ = C * C₆ * (Real.log s ^ K' * s⁻¹ ^ 3) := by ring
      _ ≤ C * C₆ * (C₇ * y) := by gcongr
      _ = _ := by ring
  linarith

end NextOrder.Fourth.Gauss

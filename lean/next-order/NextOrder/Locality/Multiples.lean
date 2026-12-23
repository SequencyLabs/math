module

public import NextOrder.Locality.Families
public import NextOrder.Locality.Gaussian
public import NextOrder.Locality.Scaling

/-!
# Restriction to the multiples of a number (Remark 3.6, mixed states only)

If `d ≥ 3` and `ℰ(Nρ)/P(Nρ) > b` for arbitrarily large real `N`, then for every `b' < b` and `κ > 0`
also `ℰ(κnρ)/P(κnρ) > b'` for arbitrarily large integers `n`.  With `κ = 1/∫ρ` or `κ = 2/∫ρ` the
number of particles `κn ∫ρ` is an integer or an even integer.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

/-- `(N+κ)^p - N^p → 0` for `p < 1`. -/
theorem tendsto_rpow_add_sub {p κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hκ : 0 < κ) :
    Tendsto (fun N : ℝ => (N + κ) ^ p - N ^ p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => p * κ * N ^ (-(1 - p))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hp1)).const_mul (p * κ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact sub_nonneg.2 (Real.rpow_le_rpow hN.le (by linarith) hp0)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h2 : (N + κ) ^ p = N ^ p * (1 + κ / N) ^ p := by
      rw [← Real.mul_rpow hN.le (by positivity)]; congr 1; field_simp
    have h3 := rpow_one_add_le_one_add_mul_self (s := κ / N)
      (by have : 0 < κ / N := by positivity
          linarith) hp0 hp1.le
    have h4 : N ^ (-(1 - p)) = N ^ p * N⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN]; congr 1; ring
    rw [h2, h4]
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hN.le p)
    have h6 : N ^ p * (1 + p * (κ / N)) - N ^ p = p * κ * (N ^ p * N⁻¹) := by
      rw [div_eq_mul_inv]; ring
    linarith

/-- The particle numbers may be restricted to the multiples of `κ`. -/
theorem frequently_multiples (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) {ρ : Pos d → ℝ}
    (hρ : IsH1Density ρ) (hP : 0 < energyP .whole ρ) {b b' : ℝ} (hb : b' < b)
    (h : ∃ᶠ N : ℝ in atTop, b < ratioMult .whole ρ N) :
    ∃ᶠ n : ℕ in atTop, b' < ratioMult .whole ρ (κ * n) := by
  obtain ⟨C, hC⟩ := exists_twoSidedWith (d := d) (by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set p : ℝ := 2 / d with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  set B := energyB .whole ρ with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  set P := energyP .whole ρ with hPd
  have h1 : Tendsto (fun N : ℝ => ((N + κ) ^ p - N ^ p) * B) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_add_sub hp0 hp1 hκ).mul_const B
  have h2 := h1.eventually (gt_mem_nhds (show 0 < (b - b') * P from mul_pos (by linarith) hP))
  have h3 : Tendsto (fun N : ℝ => ⌈N / κ⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const hκ)
  refine h3.frequently ((h.and_eventually (h2.and (eventually_gt_atTop 0))).mono ?_)
  rintro N ⟨a1, a2, hN⟩
  set N' : ℝ := κ * ⌈N / κ⌉₊ with hN'
  have b1 : N ≤ N' := by
    have := Nat.le_ceil (N / κ)
    rw [div_le_iff₀ hκ] at this
    rw [hN']; linarith
  have b2 : N' ≤ N + κ := by
    have := (Nat.ceil_lt_add_one (div_nonneg hN.le hκ.le)).le
    calc N' ≤ κ * (N / κ + 1) := by rw [hN']; gcongr
      _ = N + κ := by field_simp
  have hN0 : 0 < N' := hN.trans_le b1
  -- the kinetic energies
  have t1 : energyT .whole (mult N ρ) ≤ N / N' * energyT .whole (mult N' ρ) := by
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hC _ (hρ.const_mul hN0.le)).1) (kineticInf_smul_le hN b1 hρ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
  obtain ⟨c1, c2⟩ := energies_mult .whole ρ hN
  obtain ⟨c3, c4⟩ := energies_mult .whole ρ hN0
  rw [ratioMult, c2, excess, c1, lt_div_iff₀ (mul_pos hN hP)] at a1
  rw [ratioMult, c4, excess, c3, lt_div_iff₀ (mul_pos hN0 hP)]
  have t2 : N' * energyT .whole (mult N ρ) ≤ N * energyT .whole (mult N' ρ) := by
    calc N' * energyT .whole (mult N ρ) ≤ N' * (N / N' * energyT .whole (mult N' ρ)) := by gcongr
      _ = _ := by field_simp
  have e1 : N ^ (1 + 2 / d : ℝ) = N * N ^ p := by rw [Real.rpow_add hN, Real.rpow_one]
  have e2 : N' ^ (1 + 2 / d : ℝ) = N' * N' ^ p := by rw [Real.rpow_add hN0, Real.rpow_one]
  rw [e1] at a1
  rw [e2]
  have e3 : N' ^ p ≤ (N + κ) ^ p := Real.rpow_le_rpow hN0.le b2 hp0
  have e4 : (N' ^ p - N ^ p) * B < (b - b') * P :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right e3 _) hB0).trans_lt a2
  -- multiply by `N`
  refine lt_of_mul_lt_mul_left ?_ hN.le
  have f1 := mul_lt_mul_of_pos_left a1 hN0
  have f2 := mul_lt_mul_of_pos_left e4 (mul_pos hN hN0)
  nlinarith

end NextOrder.Loc

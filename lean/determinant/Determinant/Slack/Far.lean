/-
Weak coupling of points with different densities.
-/
module

public import Determinant.Slack.Phase
public import Determinant.Slack.Potential

/-!
# Weak coupling of points with different densities

The slack bound is applied to the fields `(cos t W, sin t W)` with `t = b log ρ` for all
`b ∈ [b₀, 2 b₀]`, `b₀ = 4 / (d log 2)`.  Their slack contains the kernel `⟪W x, W y⟫²` with the
weight `sin² (b log (ρ x / ρ y))`, and the average of this weight over `b` is at least `1/4` if
`ρ x ≥ 2^(d/2) ρ y`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n : ℕ}

/-- The smallest phase parameter, `4 / (d log 2)`. -/
def phaseMin (d : ℕ) : ℝ := 4 / (d * Real.log 2)

theorem phaseMin_pos (hd : 2 ≤ d) : 0 < phaseMin d := by
  have h : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  exact div_pos (by norm_num) (mul_pos h (Real.log_pos one_lt_two))

/-- Two points with densities of ratio at least `2^(d/2)` have a large difference of `log ρ`. -/
theorem two_le_phaseMin_mul (hd : 2 ≤ d) {r r' : ℝ} (hr' : 0 < r')
    (h : (2 : ℝ) ^ ((d : ℝ) / 2) * r' ≤ r) :
    2 ≤ phaseMin d * (Real.log r - Real.log r') := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hr'.ne', Real.log_rpow two_pos] at h3
  have h4 : phaseMin d * ((d : ℝ) / 2 * Real.log 2) = 2 := by
    rw [phaseMin]; field_simp; norm_num
  calc 2 = phaseMin d * ((d : ℝ) / 2 * Real.log 2) := h4.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (phaseMin_pos hd).le

/-- The integral of `sin² (b r)` over `b ∈ (b₀, 2 b₀]` in `[0, ∞]`. -/
theorem lintegral_sin_mul_sq_ge {b₀ r : ℝ} (hb : 0 < b₀) (hr : 2 ≤ b₀ * r) :
    ENNReal.ofReal (b₀ / 4) ≤
      ∫⁻ b in Set.Ioc b₀ (2 * b₀), ENNReal.ofReal (Real.sin (b * r) ^ 2) := by
  have h1 := integral_sin_mul_sq_ge hb hr
  rw [intervalIntegral.integral_of_le (by linarith)] at h1
  have hc : Continuous fun b : ℝ => Real.sin (b * r) ^ 2 := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := b₀) (b := 2 * b₀)).mono_set Set.Ioc_subset_Icc_self)
    (.of_forall fun b => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- The bound for one phase parameter `b ≤ β`. -/
theorem exists_phase_bound (hd : 2 ≤ d) (β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n), Measurable W → (∀ x, ‖W x‖ = √(ρ x)) →
        (∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → energy W ≠ ⊤ →
        ∀ j : ℝ, max ((energy W).toReal - B 1 ρ) 0 + (∑ j, ∫ x, G j x ^ 2) ≤ j →
        ∀ b : ℝ, |b| ≤ β →
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2) *
            ENNReal.ofReal (Real.sin (b * (Real.log (ρ x) - Real.log (ρ y))) ^ 2) ≤
          ENNReal.ofReal (C * (√(j * B 1 ρ) + j)) := by
  obtain ⟨C, hC, h⟩ := exists_slackDens_le hd
  set c : ℝ := 1 + 4 * β ^ 2 with hc
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg β]
  refine ⟨C * c, by positivity, fun ρ G hρm hρ n W hWm hWn hWG hWE j hj b hb => ?_⟩
  have hWL : MemLp W 2 volume := memLp_of_norm_sq_le hρ hWm zero_le_one fun x => by
    rw [hWn, Real.sq_sqrt (hρ.nonneg x), one_mul]
  set t : Rd d → ℝ := fun x => b * Real.log (ρ x) with ht
  have htm : Measurable t := (Real.measurable_log.comp hρm).const_mul b
  have hp0 := gradTerm_nonneg G
  have he0 : 0 ≤ max ((energy W).toReal - B 1 ρ) 0 := le_max_right _ _
  have hj0 : 0 ≤ j := (add_nonneg he0 hp0).trans hj
  have hb0 : 0 ≤ B 1 ρ := B_nonneg 1 hρ.nonneg
  have hb2 : b ^ 2 ≤ β ^ 2 := sq_le_sq.2 (hb.trans (le_abs_self β))
  obtain ⟨hPE, hPT⟩ := toReal_energy_phaseField_le hρm hρ hWm hWL hWn hWE b
  have hPm := measurable_phaseField htm hWm
  have hPn (x : Rd d) : ‖phaseField t W x‖ = √(ρ x) := (norm_phaseField t W x).trans (hWn x)
  have hPG := gram_phaseField htm hWm hWL hWG
  have h1 := h ρ G hρm hρ _ (phaseField t W) hPm hPn hPG hPE (c * j) (by
    have h2 : max ((energy (phaseField t W)).toReal - B 1 ρ) 0 ≤
        max ((energy W).toReal - B 1 ρ) 0 + 4 * β ^ 2 * ∑ j, ∫ x, G j x ^ 2 := by
      have h3 : 4 * b ^ 2 * ∑ j, ∫ x, G j x ^ 2 ≤ 4 * β ^ 2 * ∑ j, ∫ x, G j x ^ 2 := by gcongr
      refine max_le ?_ (by positivity)
      linarith [le_max_left ((energy W).toReal - B 1 ρ) 0]
    have h4 : 0 ≤ 4 * β ^ 2 * max ((energy W).toReal - B 1 ρ) 0 := by positivity
    calc _ ≤ c * (max ((energy W).toReal - B 1 ρ) 0 + ∑ j, ∫ x, G j x ^ 2) := by
          rw [hc]; linarith
      _ ≤ c * j := by gcongr)
  have hθ (x : Rd d) : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg (hρ.nonneg x) _
  have hz0 := slackDens_nonneg hPG
  have hz1 (x : Rd d) : |slackDens (phaseField t W) x| ≤ 1 * ρ x := by
    rw [abs_of_nonneg (hz0 x), one_mul]
    refine (slackDens_le _ x).trans (le_of_eq ?_)
    rw [hPn, Real.sq_sqrt (hρ.nonneg x)]
  have h5 (x : Rd d) : ∫⁻ y, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2) *
      ENNReal.ofReal (Real.sin (b * (Real.log (ρ x) - Real.log (ρ y))) ^ 2) ≤
        ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * slackDens (phaseField t W) x) := by
    obtain ⟨h6, h7⟩ := integral_sin_sq_le_slackDens htm hWL hWG x
    calc _ = ∫⁻ y, ENNReal.ofReal
          (ρ x ^ ((2 : ℝ) / d) * (Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2)) := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (hθ x) (sq_nonneg _)), ht, mul_sub]
          congr 1
          ring
      _ = ENNReal.ofReal (∫ y,
          ρ x ^ ((2 : ℝ) / d) * (Real.sin (t x - t y) ^ 2 * ⟪W x, W y⟫_ℝ ^ 2)) :=
          (ofReal_integral_eq_lintegral_ofReal (h6.const_mul _) (.of_forall fun y =>
            mul_nonneg (hθ x) (by positivity))).symm
      _ ≤ _ := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h7 (hθ x))
  refine (lintegral_mono h5).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_rpow_mul hd hρm hρ (measurable_slackDens hPm) hz1)
    (.of_forall fun x => mul_nonneg (hθ x) (hz0 x))]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  have h8 : √(c * j * B 1 ρ) ≤ c * √(j * B 1 ρ) := by
    have h9 : 0 ≤ j * B 1 ρ := by positivity
    rw [mul_assoc, Real.sqrt_mul (by positivity)]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc C * (√(c * j * B 1 ρ) + c * j) ≤ C * (c * √(j * B 1 ρ) + c * j) := by gcongr
    _ = _ := by ring

/-- **Weak coupling of points with different densities**, for every field with `|W| = √ρ` and Gram
matrix at most one. -/
theorem exists_far_coupling (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n), Measurable W → (∀ x, ‖W x‖ = √(ρ x)) →
        (∀ u : Vec n, ∫ x, ⟪W x, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2) → energy W ≠ ⊤ →
        ∀ j : ℝ, max ((energy W).toReal - B 1 ρ) 0 + (∑ j, ∫ x, G j x ^ 2) ≤ j →
        ∫⁻ x, ∫⁻ y, {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator
            (fun y => ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2)) y ≤
          ENNReal.ofReal (C * (√(j * B 1 ρ) + j)) := by
  set b₀ : ℝ := phaseMin d with hb₀
  have hb₀0 : 0 < b₀ := phaseMin_pos hd
  obtain ⟨C, hC, h⟩ := exists_phase_bound hd (2 * b₀)
  refine ⟨4 * C, by positivity, fun ρ G hρm hρ n W hWm hWn hWG hWE j hj => ?_⟩
  set A : ℝ := C * (√(j * B 1 ρ) + j) with hA
  set K : Rd d → Rd d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2) with hK
  set S : ℝ → Rd d → Rd d → ℝ≥0∞ := fun b x y =>
    ENNReal.ofReal (Real.sin (b * (Real.log (ρ x) - Real.log (ρ y))) ^ 2) with hS
  have hKm : Measurable fun q : Rd d × Rd d => K q.1 q.2 :=
    (((hρm.comp measurable_fst).pow_const _).mul ((Measurable.inner (hWm.comp measurable_fst)
      (hWm.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have hSm : Measurable fun q : (ℝ × Rd d) × Rd d => S q.1.1 q.1.2 q.2 := by
    have h1 : Measurable fun q : (ℝ × Rd d) × Rd d =>
        Real.log (ρ q.1.2) - Real.log (ρ q.2) :=
      (Real.measurable_log.comp (hρm.comp (measurable_snd.comp measurable_fst))).sub
        (Real.measurable_log.comp (hρm.comp measurable_snd))
    exact ((Real.measurable_sin.comp ((measurable_fst.comp measurable_fst).mul h1)).pow_const
      2).ennreal_ofReal
  have hF : Measurable fun q : (ℝ × Rd d) × Rd d => K q.1.2 q.2 * S q.1.1 q.1.2 q.2 :=
    (hKm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul hSm
  set μ : Measure ℝ := volume.restrict (Set.Ioc b₀ (2 * b₀)) with hμ
  -- the integral over `b` of the bound for one `b`
  have h1 : ∫⁻ b, (∫⁻ x, ∫⁻ y, K x y * S b x y) ∂μ ≤
      ENNReal.ofReal A * ENNReal.ofReal b₀ := by
    calc _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal A ∂μ := by
          refine setLIntegral_mono measurable_const fun b hb => ?_
          exact h ρ G hρm hρ n W hWm hWn hWG hWE j hj b
            (abs_le.2 ⟨by linarith [hb.1], hb.2⟩)
      _ = _ := by
          rw [lintegral_const, hμ, Measure.restrict_apply_univ, Real.volume_Ioc]
          congr 2
          ring
  have h2 : ∫⁻ b, (∫⁻ x, ∫⁻ y, K x y * S b x y) ∂μ =
      ∫⁻ x, ∫⁻ y, K x y * ∫⁻ b, S b x y ∂μ := by
    rw [lintegral_lintegral_swap (hF.lintegral_prod_right' (ν := volume)).aemeasurable]
    refine lintegral_congr fun x => ?_
    have h3 : Measurable fun q : ℝ × Rd d => K x q.2 * S q.1 x q.2 :=
      hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [lintegral_lintegral_swap h3.aemeasurable]
    refine lintegral_congr fun y => ?_
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- the average of the weight
  have h4 (x y : Rd d) : {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator (K x) y *
      ENNReal.ofReal (b₀ / 4) ≤ K x y * ∫⁻ b, S b x y ∂μ := by
    by_cases hy : y ∈ {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}
    · rw [Set.indicator_of_mem hy]
      rcases (hρ.nonneg y).eq_or_lt with h0 | h0
      · have h5 : W y = 0 := by rw [← norm_eq_zero, hWn, ← h0, Real.sqrt_zero]
        simp [hK, h5]
      · gcongr
        exact lintegral_sin_mul_sq_ge hb₀0 (two_le_phaseMin_mul hd h0 hy)
    · rw [Set.indicator_of_notMem hy, zero_mul]
      exact zero_le
  have h5 : (∫⁻ x, ∫⁻ y, {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator (K x) y) *
      ENNReal.ofReal (b₀ / 4) ≤ ENNReal.ofReal (4 * C * (√(j * B 1 ρ) + j)) *
        ENNReal.ofReal (b₀ / 4) := by
    calc _ = ∫⁻ x, ∫⁻ y, {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator (K x) y *
          ENNReal.ofReal (b₀ / 4) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal b₀ :=
          (lintegral_mono fun x => lintegral_mono fun y => h4 x y).trans (h2 ▸ h1)
      _ = _ := by
          rw [← ENNReal.ofReal_mul' hb₀0.le, ← ENNReal.ofReal_mul' (by positivity), hA]
          congr 1
          ring
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hb₀0) ENNReal.ofReal_ne_top).1 h5

end Determinant

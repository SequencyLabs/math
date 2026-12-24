/-
The 12th moment of the relative slack density of the new field.
-/
module

public import Determinant.NextState.Mass
public import Determinant.NextState.Pointwise

/-!
# The 12th moment

Hölder's inequality for the measures `ρ(y) ⟪v x, v y⟫² dy` of mass at most `3` and Tonelli's theorem
give `∫ ρ (slackDens / ρ)^12 ≤ C ∫ ρ (|e| + k + N^(-2/3))^12`, and the right side is at most
`C (X + N^(-7))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- `(a + b)^12 ≤ 2^12 (a^12 + b^12)` in `[0, ∞]`. -/
theorem add_pow_twelve_le (a b : ℝ≥0∞) : (a + b) ^ 12 ≤ 2 ^ 12 * (a ^ 12 + b ^ 12) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ 12 ≤ (2 * max a b) ^ 12 := by gcongr
    _ = 2 ^ 12 * max a b ^ 12 := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]
          exact le_add_self
        · rw [max_eq_left h]
          exact le_self_add

/-- **Hölder's inequality** for one measure: `(∫ f dν)^12 ≤ ν(1)^11 ∫ f^12 dν`. -/
theorem lintegral_pow_twelve_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) : (∫⁻ x, f x ∂ν) ^ 12 ≤ ν Set.univ ^ 11 * ∫⁻ x, f x ^ 12 ∂ν := by
  have hpq : Real.HolderConjugate 12 (12 / 11) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h1
  have h2 (y : ℝ≥0∞) : y ^ (12 : ℝ) = y ^ 12 := by
    rw [← ENNReal.rpow_natCast]
    norm_num
  simp only [h2] at h1
  calc (∫⁻ x, f x ∂ν) ^ 12
      ≤ ((∫⁻ x, f x ^ 12 ∂ν) ^ (1 / (12 : ℝ)) * ν Set.univ ^ (1 / (12 / 11 : ℝ))) ^ 12 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm, ← ENNReal.rpow_natCast (ν Set.univ) 11]
        norm_num

/-- The same with a density `g`. -/
theorem lintegral_mul_pow_twelve_le {g f : Rd d → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ x, g x * f x) ^ 12 ≤ (∫⁻ x, g x) ^ 11 * ∫⁻ x, g x * f x ^ 12 := by
  have h1 := lintegral_pow_twelve_le (volume.withDensity g) hf.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hf,
    lintegral_withDensity_eq_lintegral_mul _ hg (hf.pow_const 12),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  exact h1

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- The Gram form of the directions in `[0, ∞]`. -/
theorem IsRound.lintegral_dir_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hX : A * X ≤ (1 / 2) ^ 12) {c : Vec N} (hc : ‖c‖ ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (ρ y * ⟪c, dir S y⟫_ℝ ^ 2) ≤ 3 := by
  have h0 (y : Rd d) : 0 ≤ ρ y * ⟪c, dir S y⟫_ℝ ^ 2 :=
    mul_nonneg (hD.admissible.nonneg y) (sq_nonneg _)
  have h1 (y : Rd d) : ⟪c, dir S y⟫_ℝ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dir_le S y)).trans hc
  have hi : Integrable fun y => ρ y * ⟪c, dir S y⟫_ℝ ^ 2 := by
    refine hD.integrable.mono'
      (hD.measurable.mul ((h.measurable_inner_dir c).pow_const 2)).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
    exact mul_le_of_le_one_right (hD.admissible.nonneg y) (h1 y)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]
  have h2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  have h3 : ∫ y, ρ y * ⟪c, dir S y⟫_ℝ ^ 2 ≤ 3 := (h.gram_dir_le hD hX c).trans (by linarith)
  exact (ENNReal.ofReal_le_ofReal h3).trans_eq (by simp)

/-- `∫ ρ (weightForm (S / |S|))^12 ≤ 3^12 17^12 ∫ ρ rad^12`. -/
theorem IsRound.lintegral_weightForm_pow_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hX : A * X ≤ (1 / 2) ^ 12) :
    ∫⁻ x, ENNReal.ofReal (ρ x) * weightForm ρ S e k (dir S x) ^ 12 ≤
      3 ^ 12 * (17 ^ 12 * ∫⁻ y, ENNReal.ofReal (ρ y * rad N e k y ^ 12)) := by
  have hρ := hD.admissible.nonneg
  -- the kernel
  set K : Rd d → Rd d → ℝ≥0∞ := fun x y => ENNReal.ofReal (ρ y * ⟪dir S x, dir S y⟫_ℝ ^ 2)
    with hK
  set w : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (weight N e k y) with hw
  have hwm : Measurable w := h.measurable_weight.ennreal_ofReal
  have hKm : Measurable fun q : Rd d × Rd d => K q.1 q.2 :=
    ((hD.measurable.comp measurable_snd).mul ((Measurable.inner (h.measurable_dir.comp
      measurable_fst) (h.measurable_dir.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have hF (x : Rd d) : weightForm ρ S e k (dir S x) = ∫⁻ y, K x y * w y := by
    refine lintegral_congr fun y => ?_
    rw [hK, hw, ← ENNReal.ofReal_mul (mul_nonneg (hρ y) (sq_nonneg _))]
    congr 1
    ring
  have h1 (x : Rd d) : weightForm ρ S e k (dir S x) ^ 12 ≤ 3 ^ 11 * ∫⁻ y, K x y * w y ^ 12 := by
    rw [hF]
    have h5 : ∫⁻ y, K x y ≤ 3 := h.lintegral_dir_le hD hX (norm_dir_le S x)
    have h6 : Measurable (K x) := hKm.comp measurable_prodMk_left
    exact (lintegral_mul_pow_twelve_le h6 hwm).trans
      (mul_le_mul_left (pow_le_pow_left h5 11) _)
  have hm : Measurable fun q : Rd d × Rd d =>
      ENNReal.ofReal (ρ q.1) * (K q.1 q.2 * w q.2 ^ 12) :=
    (hD.measurable.comp measurable_fst).ennreal_ofReal.mul
      (hKm.mul ((hwm.comp measurable_snd).pow_const 12))
  have h2 (y : Rd d) : ∫⁻ x, ENNReal.ofReal (ρ x) * (K x y * w y ^ 12) ≤
      3 * (17 ^ 12 * ENNReal.ofReal (ρ y * rad N e k y ^ 12)) := by
    have h3 (x : Rd d) : ENNReal.ofReal (ρ x) * (K x y * w y ^ 12) =
        ENNReal.ofReal (ρ y) * w y ^ 12 *
          ENNReal.ofReal (ρ x * ⟪dir S y, dir S x⟫_ℝ ^ 2) := by
      simp only [hK, real_inner_comm (dir S x) (dir S y), ENNReal.ofReal_mul (hρ y),
        ENNReal.ofReal_mul (hρ x)]
      ring
    have h4 : w y ^ 12 ≤ 17 ^ 12 * ENNReal.ofReal (rad N e k y ^ 12) := by
      rw [ENNReal.ofReal_pow (h.rad_nonneg y), ← mul_pow]
      gcongr
      refine (ENNReal.ofReal_le_ofReal (h.weight_le_rad y)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    simp_rw [h3]
    rw [lintegral_const_mul' _ _ (by rw [hw]; finiteness)]
    calc _ ≤ ENNReal.ofReal (ρ y) * (17 ^ 12 * ENNReal.ofReal (rad N e k y ^ 12)) * 3 := by
          gcongr
          exact h.lintegral_dir_le hD hX (norm_dir_le S y)
      _ = _ := by
          rw [ENNReal.ofReal_mul (hρ y)]
          ring
  calc ∫⁻ x, ENNReal.ofReal (ρ x) * weightForm ρ S e k (dir S x) ^ 12
      ≤ ∫⁻ x, 3 ^ 11 * ∫⁻ y, ENNReal.ofReal (ρ x) * (K x y * w y ^ 12) := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
        gcongr
        exact h1 x
    _ = 3 ^ 11 * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ρ x) * (K x y * w y ^ 12) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ 3 ^ 11 * ∫⁻ y, 3 * (17 ^ 12 * ENNReal.ofReal (ρ y * rad N e k y ^ 12)) := by
        gcongr with y
        exact h2 y
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
        ring

/-- The constant of the 12th moment. -/
def momentConst : ℝ≥0∞ := 2 ^ 12 * (2 ^ 12 * (3 ^ 12 * 17 ^ 12) + 2 ^ 12 * 16 ^ 12)

/-- **The 12th moment of the relative slack density.** -/
theorem IsRound.lintegral_slackDens_pow_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (hX : A * X ≤ (1 / 2) ^ 12) :
    ∫⁻ x, ENNReal.ofReal (ρ x * (slackDens (nextF ρ S e k Y) x / ρ x) ^ 12) ≤
      momentConst * ∫⁻ y, ENNReal.ofReal (ρ y * rad N e k y ^ 12) := by
  have hρ := hD.admissible.nonneg
  set R : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (ρ y * rad N e k y ^ 12) with hR
  have hRm : Measurable R :=
    (hD.measurable.mul (h.measurable_rad.pow_const 12)).ennreal_ofReal
  have h0 (x : Rd d) : 0 ≤ slackDens (nextF ρ S e k Y) x / ρ x := by
    refine div_nonneg (slackForm_nonneg (h.gram_nextF_le hD hY) _) (hρ x)
  have h1 (x : Rd d) : ENNReal.ofReal (ρ x * (slackDens (nextF ρ S e k Y) x / ρ x) ^ 12) ≤
      2 ^ 12 * 2 ^ 12 * (ENNReal.ofReal (ρ x) * weightForm ρ S e k (dir S x) ^ 12) +
        2 ^ 12 * 2 ^ 12 * 16 ^ 12 * R x := by
    have h2 : ENNReal.ofReal (sinSq N e k x) ^ 12 ≤
        16 ^ 12 * ENNReal.ofReal (rad N e k x ^ 12) := by
      rw [ENNReal.ofReal_pow (h.rad_nonneg x), ← mul_pow]
      gcongr
      refine (ENNReal.ofReal_le_ofReal (h.sinSq_le x)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [ENNReal.ofReal_mul (hρ x), ENNReal.ofReal_pow (h0 x)]
    calc _ ≤ ENNReal.ofReal (ρ x) * (2 ^ 12 * ((2 * weightForm ρ S e k (dir S x)) ^ 12 +
          (2 * ENNReal.ofReal (sinSq N e k x)) ^ 12)) := by
          gcongr
          exact (pow_le_pow_left (h.ofReal_slackDens_div_le hD hY x) 12).trans
            (add_pow_twelve_le _ _)
      _ ≤ ENNReal.ofReal (ρ x) * (2 ^ 12 * (2 ^ 12 * weightForm ρ S e k (dir S x) ^ 12 +
          2 ^ 12 * (16 ^ 12 * ENNReal.ofReal (rad N e k x ^ 12)))) := by
          rw [mul_pow, mul_pow]
          gcongr
      _ = _ := by
          simp only [hR, ENNReal.ofReal_mul (hρ x)]
          ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ (hRm.const_mul _), lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (by finiteness)]
  refine (add_le_add_left (mul_le_mul_right (h.lintegral_weightForm_pow_le hD hX) _) _).trans
    (le_of_eq ?_)
  rw [momentConst]
  ring

end Determinant

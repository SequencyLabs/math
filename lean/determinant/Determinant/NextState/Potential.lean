/-
The potential energy of the slack of the new field.
-/
module

public import Determinant.NextState.Kernel
public import Determinant.NextState.Mass

/-!
# The potential energy of the slack

Integration of the four parts of the kernel.  With `θ = ρ^(2/d)`, `r = rad N e k`,
`V = ∫ θ ρ`, `R = ∫ ρ r^12`, `T = ∫ θ ρ r` and the coupling `F` of points with different densities,
`∫ θ slackDens ≤ 2 (17 b^(-11) V R + 34 T + 68 b (T + F)) + 32 T`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- `∫ ρ^(2/d) ρ (|e| + k + N^(-2/3))` in `[0, ∞]`. -/
def radPot (N : ℕ) (ρ : Rd d → ℝ) (e k : Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * (ρ x * rad N e k x))

/-- `∫ ρ (|e| + k + N^(-2/3))^12` in `[0, ∞]`. -/
def radMoment (N : ℕ) (ρ : Rd d → ℝ) (e k : Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ x * rad N e k x ^ 12)

/-- `∫ ρ^(2/d) ρ` in `[0, ∞]`. -/
def potMass (ρ : Rd d → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ρ x)

/-- The integral of the coupling of points with different densities. -/
def farInt (ρ : Rd d → ℝ) (W : Rd d → Vec n) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, kerFar ρ W x y

/-- Double integrals of sums. -/
theorem lintegral_lintegral_add {P Q : Rd d → Rd d → ℝ≥0∞}
    (hP : Measurable fun q : Rd d × Rd d => P q.1 q.2) :
    ∫⁻ x, ∫⁻ y, (P x y + Q x y) = (∫⁻ x, ∫⁻ y, P x y) + ∫⁻ x, ∫⁻ y, Q x y := by
  have h1 (x : Rd d) : ∫⁻ y, (P x y + Q x y) = (∫⁻ y, P x y) + ∫⁻ y, Q x y :=
    lintegral_add_left (hP.comp measurable_prodMk_left) _
  simp_rw [h1]
  exact lintegral_add_left (hP.lintegral_prod_right' (ν := volume)) _

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- The weight `ρ^(2/d)` is measurable. -/
theorem IsData.measurable_rpow (hD : IsData N ρ G) :
    Measurable fun x => ρ x ^ ((2 : ℝ) / d) := hD.measurable.pow_const _

/-- The part with a large error. -/
theorem lintegral_kerBad (N : ℕ) (ρ : Rd d → ℝ) (e k : Rd d → ℝ) (b : ℝ)
    (hm : Measurable fun x => ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ρ x)) :
    ∫⁻ x, ∫⁻ y, kerBad N ρ e k b x y =
      ENNReal.ofReal (17 / b ^ 11) * (potMass ρ * radMoment N ρ e k) := by
  unfold kerBad
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_mul_const _ hm

/-- The part of points with similar densities. -/
theorem IsRound.lintegral_kerNear_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) : ∫⁻ x, ∫⁻ y, kerNear ρ S e k x y ≤ 34 * radPot N ρ e k := by
  have hm1 : Measurable fun y => ENNReal.ofReal (ρ y ^ ((2 : ℝ) / d) * (ρ y * rad N e k y)) :=
    (hD.measurable_rpow.mul (hD.measurable.mul h.measurable_rad)).ennreal_ofReal
  have hm : Measurable fun q : Rd d × Rd d => kerNear ρ S e k q.1 q.2 :=
    ((hm1.comp measurable_snd).mul ((Measurable.inner (h.measurable_dir.comp measurable_snd)
      ((h.measurable_cut hD).comp measurable_fst)).pow_const 2).ennreal_ofReal).const_mul _
  rw [lintegral_lintegral_swap hm.aemeasurable, radPot,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y => ?_
  unfold kerNear
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ x, ENNReal.ofReal (⟪dir S y, cut ρ S e k x⟫_ℝ ^ 2) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inner_sq (h.memLp_cut hD) _)
      (.of_forall fun x => sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal ((h.gram_cut_le hD hY _).trans
      (pow_le_one₀ (norm_nonneg _) (norm_dir_le S y)))).trans_eq ENNReal.ofReal_one
  exact mul_le_mul_right (mul_le_of_le_one_right zero_le h1) _

/-- The remainder from the auxiliary field. -/
theorem IsRound.lintegral_kerAux_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (b : ℝ) :
    ∫⁻ x, ∫⁻ y, kerAux N ρ e k Y b x y ≤ ENNReal.ofReal (68 * b) * radPot N ρ e k := by
  unfold kerAux
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  have hx := hD.admissible.nonneg x
  have hθ : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg hx _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_inner_sq (hY.memLp hD) _).const_mul _)
    (.of_forall fun y => mul_nonneg hθ (sq_nonneg _)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hθ)
  refine (hY.gram _).trans ?_
  rw [norm_sinF_sq, hY.norm_sq hD]
  have h1 := mul_le_mul_of_nonneg_left (h.sinSq_le x) hx
  linarith

/-- **The potential energy of the slack**, for every threshold `b ≤ 1/32`. -/
theorem IsRound.lintegral_slackDens_le (hd : 2 ≤ d) (h : IsRound A N ρ G X S e k)
    (hD : IsData N ρ G) (hY : IsAux ρ Y) {b : ℝ} (hb : 0 < b) (hb1 : 16 * b ≤ 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * slackDens (nextF ρ S e k Y) x) ≤
      2 * (ENNReal.ofReal (17 / b ^ 11) * (potMass ρ * radMoment N ρ e k) +
        (34 * radPot N ρ e k + (ENNReal.ofReal (68 * b) * radPot N ρ e k +
          ENNReal.ofReal (68 * b) * farInt ρ (nextF ρ S e k Y)))) + 32 * radPot N ρ e k := by
  have hρ := hD.admissible.nonneg
  have hθ (x : Rd d) : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg (hρ x) _
  have hm0 : Measurable fun x => ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ρ x) :=
    (hD.measurable_rpow.mul hD.measurable).ennreal_ofReal
  have hm1 : Measurable fun y => ENNReal.ofReal (ρ y ^ ((2 : ℝ) / d) * (ρ y * rad N e k y)) :=
    (hD.measurable_rpow.mul (hD.measurable.mul h.measurable_rad)).ennreal_ofReal
  have hm2 : Measurable fun y => ENNReal.ofReal (ρ y * rad N e k y ^ 12) :=
    (hD.measurable.mul (h.measurable_rad.pow_const 12)).ennreal_ofReal
  have hUm := h.measurable_cut hD
  have hBad : Measurable fun q : Rd d × Rd d => kerBad N ρ e k b q.1 q.2 :=
    ((hm0.comp measurable_fst).mul (hm2.comp measurable_snd)).const_mul _
  have hNear : Measurable fun q : Rd d × Rd d => kerNear ρ S e k q.1 q.2 :=
    ((hm1.comp measurable_snd).mul ((Measurable.inner (h.measurable_dir.comp measurable_snd)
      (hUm.comp measurable_fst)).pow_const 2).ennreal_ofReal).const_mul _
  have hAux : Measurable fun q : Rd d × Rd d => kerAux N ρ e k Y b q.1 q.2 :=
    (((hD.measurable_rpow.comp measurable_fst).mul
      ((Measurable.inner ((h.measurable_sinF hY).comp measurable_fst)
        (hY.measurable.comp measurable_snd)).pow_const 2)).ennreal_ofReal).const_mul _
  -- the pointwise bound of the slack density
  have h1 (x : Rd d) : ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * slackDens (nextF ρ S e k Y) x) ≤
      2 * (∫⁻ y, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) *
        (ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2)))) +
        32 * ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * (ρ x * rad N e k x)) := by
    have h2 : ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d)) * ENNReal.ofReal (ρ x * sinSq N e k x) ≤
        16 * ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * (ρ x * rad N e k x)) := by
      have h3 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by simp
      rw [h3, ← ENNReal.ofReal_mul (hθ x), ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ ρ x ^ ((2 : ℝ) / d) * (ρ x * (16 * rad N e k x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.sinSq_le x) (hρ x)) (hθ x)
        _ = _ := by ring
    rw [ENNReal.ofReal_mul (hθ x)]
    simp_rw [ENNReal.ofReal_mul (hθ x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d)) *
          (2 * weightForm ρ S e k (cut ρ S e k x) + 2 * ENNReal.ofReal (ρ x * sinSq N e k x)) := by
          gcongr
          exact h.ofReal_slackDens_le hD hY x
      _ = 2 * (ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d)) * weightForm ρ S e k (cut ρ S e k x)) +
          2 * (ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d)) * ENNReal.ofReal (ρ x * sinSq N e k x)) := by
          ring
      _ ≤ 2 * (ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d)) * weightForm ρ S e k (cut ρ S e k x)) +
          2 * (16 * ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * (ρ x * rad N e k x))) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (hθ x), weightForm]
          ring
  -- the double integral
  have h4 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) *
        (ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2))) ≤
      ENNReal.ofReal (17 / b ^ 11) * (potMass ρ * radMoment N ρ e k) +
        (34 * radPot N ρ e k + (ENNReal.ofReal (68 * b) * radPot N ρ e k +
          ENNReal.ofReal (68 * b) * farInt ρ (nextF ρ S e k Y))) := by
    refine (lintegral_mono fun x => lintegral_mono fun y =>
      h.kernel_le (Y := Y) hd hD hb hb1 x y).trans ?_
    rw [lintegral_lintegral_add hBad, lintegral_lintegral_add hNear,
      lintegral_lintegral_add hAux, lintegral_kerBad N ρ e k b hm0]
    gcongr
    · exact h.lintegral_kerNear_le hD hY
    · exact h.lintegral_kerAux_le hD hY b
    · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [farInt]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ (hm1.const_mul _), lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (by finiteness)]
  exact add_le_add (mul_le_mul_right h4 _) le_rfl

end Determinant

/-
The effective potential.
-/
module

public import Determinant.Lower.AvgPot
public import Determinant.Lower.Layers

/-!
# The effective potential

`layVal r ℓ x = K_ℓ² (Λ² + Λ (a_ℓ u_ℓ)(x))` is the local Fermi energy of the layer `ℓ` with the
averaged potential, and `effPot r = ∑_ℓ χ_ℓ² layVal r ℓ`.

* `le_effPot`, `effPot_le`: `m ≤ 3 effPot r` and `effPot r ≤ 3 m`, `m = (r²/|B₁|)^(2/d)`.
* `exists_lintegral_fermiMu_le`: `∫ m r² ≤ ∫ effPot r · r² + C ∫ |∇r|²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal
open Kinetic (Pos IsGradConst potB fermiLam layerR layerChi layerPot layerDens fermiMu constQ1)

namespace Determinant

variable {d : ℕ}

/-- `K_ℓ² (Λ² + Λ a_ℓ u_ℓ)`: the energy of the layer `ℓ` with the averaged potential. -/
def layVal (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : ℝ :=
  layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * avgPot (layK d ℓ) (layPot r ℓ) x)

/-- The effective potential in `[0, ∞]`. -/
def effPotE (r : Pos d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∑' ℓ : ℤ, ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x)

/-- **The effective potential** `∑_ℓ χ_ℓ² K_ℓ² (Λ² + Λ a_ℓ u_ℓ)`. -/
def effPot (r : Pos d → ℝ) (x : Pos d) : ℝ := (effPotE r x).toReal

/-- The averaged potential of a layer is at most `b/2`. -/
theorem abs_avgPot_layPot_le (hd : 1 ≤ d) (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) :
    |avgPot (layK d ℓ) (layPot r ℓ) x| ≤ potB d / 2 :=
  abs_avgPot_le (abs_layPot_le hd r ℓ) _ x

/-- `Λ² + Λ s ≤ 3 (Λ² + Λ t)` for `|s|, |t| ≤ b/2`. -/
theorem fermi_ratio_le {s t : ℝ} (hs : |s| ≤ potB d / 2) (ht : |t| ≤ potB d / 2) :
    fermiLam d ^ 2 + fermiLam d * s ≤ 3 * (fermiLam d ^ 2 + fermiLam d * t) := by
  have h1 := Kinetic.one_le_fermiLam d
  have h2 := Kinetic.potB_le_half d
  have h3 : s ≤ 1 / 4 := by linarith [(abs_le.1 hs).2]
  have h4 : -(1 / 4) ≤ t := by linarith [(abs_le.1 ht).1]
  have h5 : fermiLam d * s ≤ fermiLam d * (1 / 4) := by gcongr
  have h6 : fermiLam d * -(1 / 4) ≤ fermiLam d * t := by gcongr
  nlinarith

/-- `Λ² + Λ t ≥ 0` for `|t| ≤ b/2`. -/
theorem fermi_pos {t : ℝ} (ht : |t| ≤ potB d / 2) : 0 ≤ fermiLam d ^ 2 + fermiLam d * t := by
  have h := fermi_ratio_le ht ht
  linarith

/-- The averaged energy of a layer is not negative. -/
theorem layVal_nonneg (hd : 1 ≤ d) (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : 0 ≤ layVal r ℓ x :=
  mul_nonneg (sq_nonneg _) (fermi_pos (abs_avgPot_layPot_le hd r ℓ x))

/-- On the layer `ℓ` the averaged energy is at most three times the local Fermi energy. -/
theorem layVal_le (hd : 1 ≤ d) {r : Pos d → ℝ} {ℓ : ℤ} {x : Pos d} (h : layChi r ℓ x ≠ 0) :
    layVal r ℓ x ≤ 3 * fermiMu d (r x ^ 2) := by
  rw [← layK_identity hd h, layVal, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (fermi_ratio_le (abs_avgPot_layPot_le hd r ℓ x) (abs_layPot_le hd r ℓ x)) (sq_nonneg _)

/-- On the layer `ℓ` the local Fermi energy is at most three times the averaged energy. -/
theorem le_layVal (hd : 1 ≤ d) {r : Pos d → ℝ} {ℓ : ℤ} {x : Pos d} (h : layChi r ℓ x ≠ 0) :
    fermiMu d (r x ^ 2) ≤ 3 * layVal r ℓ x := by
  rw [← layK_identity hd h, layVal, mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left
    (fermi_ratio_le (abs_layPot_le hd r ℓ x) (abs_avgPot_layPot_le hd r ℓ x)) (sq_nonneg _)

/-- The local Fermi energy is not negative. -/
theorem fermiMu_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fermiMu d t :=
  Real.rpow_nonneg (div_nonneg ht (Kinetic.ball_pos d).le) _

/-- The local Fermi energy vanishes where the density vanishes. -/
theorem fermiMu_zero (hd : 1 ≤ d) : fermiMu d 0 = 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [fermiMu, zero_div, Real.zero_rpow (by positivity)]

section

variable {r : Pos d → ℝ}

/-- The averaged energy of a layer is measurable. -/
theorem measurable_layVal (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (ℓ : ℤ) :
    Measurable (layVal r ℓ) :=
  (((measurable_avgPot (measurable_layPot hd hr hr0 ℓ) _).const_mul _).const_add _).const_mul _

/-- The effective potential in `[0, ∞]` is measurable. -/
theorem measurable_effPotE (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) :
    Measurable (effPotE r) :=
  Measurable.tsum fun ℓ => (((measurable_layChi hd hr hr0 ℓ).pow_const 2).mul
    (measurable_layVal hd hr hr0 ℓ)).ennreal_ofReal

/-- The effective potential is measurable. -/
theorem measurable_effPot (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) :
    Measurable (effPot r) := (measurable_effPotE hd hr hr0).ennreal_toReal

/-- `effPot_le` in `[0, ∞]`. -/
theorem effPotE_le (hd : 1 ≤ d) (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    effPotE r x ≤ ENNReal.ofReal (3 * fermiMu d (r x ^ 2)) := by
  have h0 := fermiMu_nonneg (d := d) (sq_nonneg (r x))
  have h1 (ℓ : ℤ) : ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x) ≤
      ENNReal.ofReal (layChi r ℓ x ^ 2) * ENNReal.ofReal (3 * fermiMu d (r x ^ 2)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : layChi r ℓ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (layVal_le hd hx) (sq_nonneg _)
  refine (_root_.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (tsum_ofReal_layChi_sq_le hd hr0 x)

/-- `le_effPot` in `[0, ∞]`. -/
theorem le_effPotE (hd : 1 ≤ d) (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    ENNReal.ofReal (fermiMu d (r x ^ 2)) ≤ 3 * effPotE r x := by
  rcases (hr0 x).eq_or_lt with hx | hx
  · rw [← hx, zero_pow two_ne_zero, fermiMu_zero hd, ENNReal.ofReal_zero]
    exact zero_le
  · rw [← one_mul (ENNReal.ofReal _), ← tsum_ofReal_layChi_sq hd hx, ← ENNReal.tsum_mul_right,
      effPotE, ← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun ℓ => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : layChi r ℓ x = 0
    · simp [hy]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_layVal hd hy) (sq_nonneg _)

/-- The effective potential is finite, so its real value is the true value. -/
theorem ofReal_effPot (hd : 1 ≤ d) (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    ENNReal.ofReal (effPot r x) = effPotE r x :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (effPotE_le hd hr0 x))

/-- The effective potential is not negative. -/
theorem effPot_nonneg (r : Pos d → ℝ) (x : Pos d) : 0 ≤ effPot r x := ENNReal.toReal_nonneg

/-- The effective potential is at most three times the local Fermi energy. -/
theorem effPot_le (hd : 1 ≤ d) (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    effPot r x ≤ 3 * fermiMu d (r x ^ 2) :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num) (fermiMu_nonneg (sq_nonneg _))) (effPotE_le hd hr0 x)

/-- The local Fermi energy is at most three times the effective potential. -/
theorem le_effPot (hd : 1 ≤ d) (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    fermiMu d (r x ^ 2) ≤ 3 * effPot r x := by
  have h1 := le_effPotE hd hr0 x
  rw [← ofReal_effPot hd hr0, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (effPot_nonneg r x))).1 h1

/-- Integrals against the effective potential, layer by layer. -/
theorem lintegral_effPotE_mul (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    {F : Pos d → ℝ} (hF : Measurable F) :
    ∫⁻ x, effPotE r x * ENNReal.ofReal (F x) =
      ∑' ℓ : ℤ, ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * F x) := by
  have hm (ℓ : ℤ) : Measurable fun x =>
      ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * F x) :=
    ((((measurable_layChi hd hr hr0 ℓ).pow_const 2).mul
      (measurable_layVal hd hr hr0 ℓ)).mul hF).ennreal_ofReal
  rw [← lintegral_tsum fun ℓ => (hm ℓ).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [effPotE, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (layVal_nonneg hd r ℓ x))]

/-- The error of the average on one layer, for the density `r²` itself. -/
theorem lintegral_layer_fermiMu_le (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr2 : MemLp r 2 volume) (ℓ : ℤ) :
    ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2) * ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) ≤
      (∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * r x ^ 2)) +
        ENNReal.ofReal (fermiLam d * (1 / 4 * constQ1 d ^ 2)) * layErr r ℓ := by
  have hΛ := Kinetic.fermiLam_pos d
  have hK := layK_pos hd ℓ
  have hKd : 0 < layK d ℓ ^ d := by positivity
  have hum := measurable_layPot hd hr hr0 ℓ
  have hub := abs_layPot_le hd r ℓ
  have ham := measurable_avgPot hum (layK d ℓ)
  have hab := abs_avgPot_layPot_le hd r ℓ
  set w : Pos d → ℝ := fun x => layChi r ℓ x ^ 2 * r x ^ 2 with hw
  have hw0 (x : Pos d) : 0 ≤ w x := by positivity
  have hwm : Measurable w := ((measurable_layChi hd hr hr0 ℓ).pow_const 2).mul (hr.pow_const 2)
  have hwi : Integrable w := hr2.integrable_sq.mono' hwm.aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (layChi_sq_le_one r ℓ x))
  have hdi : Integrable fun x => w x *
      (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x) :=
    hwi.mul_bdd (c := potB d / 2 + potB d / 2) (ham.sub hum).aestronglyMeasurable
      (.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (hab x) (hub x)))
  have hvi : Integrable fun x => layVal r ℓ x * w x := by
    have h1 : Integrable fun x => w x * avgPot (layK d ℓ) (layPot r ℓ) x :=
      hwi.mul_bdd (c := potB d / 2) ham.aestronglyMeasurable (.of_forall hab)
    refine ((hwi.const_mul (layK d ℓ ^ 2 * fermiLam d ^ 2)).add
      (h1.const_mul (layK d ℓ ^ 2 * fermiLam d))).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, layVal]
    ring
  have e1 (x : Pos d) : ENNReal.ofReal (layChi r ℓ x ^ 2) *
      ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) = ENNReal.ofReal (layVal r ℓ x * w x -
        layK d ℓ ^ 2 * fermiLam d * (w x *
          (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x))) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    by_cases hx : layChi r ℓ x = 0
    · simp [hw, hx]
    · rw [← layK_identity hd hx]
      simp only [layVal, hw]
      ring
  have e2 (x : Pos d) : 0 ≤ layVal r ℓ x * w x - layK d ℓ ^ 2 * fermiLam d * (w x *
      (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x)) := by
    have h1 : layVal r ℓ x * w x - layK d ℓ ^ 2 * fermiLam d * (w x *
        (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x)) =
          layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * layPot r ℓ x) * w x := by
      simp only [layVal]
      ring
    rw [h1]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (fermi_pos (hub x))) (hw0 x)
  have e3 : ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * r x ^ 2) =
      ENNReal.ofReal (∫ x, layVal r ℓ x * w x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvi
      (.of_forall fun x => mul_nonneg (layVal_nonneg hd r ℓ x) (hw0 x))]
    refine lintegral_congr fun x => ?_
    congr 1
    simp only [hw]
    ring
  have h1 := avgPot_symm_le hwi hwm hum hub (isGradConst_layDens hd r ℓ) (isGradConst_layPot r ℓ)
    hK
  have hsi : Integrable fun x => layVal r ℓ x * w x - layK d ℓ ^ 2 * fermiLam d * (w x *
      (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x)) := hvi.sub (hdi.const_mul _)
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal hsi (.of_forall e2),
    integral_sub hvi (hdi.const_mul _), integral_const_mul, e3]
  set J := ∫ x, w x * (avgPot (layK d ℓ) (layPot r ℓ) x - layPot r ℓ x) with hJ
  have h2 : (∫ x, layVal r ℓ x * w x) - layK d ℓ ^ 2 * fermiLam d * J ≤
      (∫ x, layVal r ℓ x * w x) + fermiLam d * (layK d ℓ ^ 2 * ‖J‖) := by
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le J)
      (mul_nonneg (sq_nonneg (layK d ℓ)) hΛ.le)
    rw [Real.norm_eq_abs]
    linarith
  refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [ENNReal.ofReal_mul hΛ.le, ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul hΛ.le, mul_assoc]
  refine mul_le_mul_right (h1.trans (mul_le_mul_right ?_ _)) _
  have e4 : ENNReal.ofReal ((layK d ℓ ^ d)⁻¹) *
      (ENNReal.ofReal (((layerR d * etaS d ^ ℓ) ^ 2) ^ 2) * layGrad (layerDens (etaS d)) r ℓ) =
        ENNReal.ofReal (layerR d ^ 4) *
          (ENNReal.ofReal (layK d ℓ ^ d) * layGrad (layerDens (etaS d)) r ℓ) := by
    have hq : 0 < etaS d ^ ℓ := zpow_pos (etaS_pos hd) ℓ
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [layK_pow hd, two_mul, zpow_add₀ (etaS_pos hd).ne']
    field_simp
  rw [e4, layErr, add_comm, add_assoc]
  exact le_add_self

end

/-- **The effective potential costs at most `∫ |∇r|²` on the density `r²`.** -/
theorem exists_lintegral_fermiMu_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Pos d → ℝ,
    Measurable r → (∀ x, 0 ≤ r x) → MemLp r 2 volume →
      ∫⁻ x, ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) ≤
        (∫⁻ x, effPotE r x * ENNReal.ofReal (r x ^ 2)) +
          ENNReal.ofReal C * Kinetic.dirichlet r := by
  obtain ⟨C, hC, h⟩ := exists_tsum_layErr_le hd
  have hc : 0 ≤ fermiLam d * (1 / 4 * constQ1 d ^ 2) :=
    mul_nonneg (Kinetic.fermiLam_pos d).le (by positivity)
  refine ⟨fermiLam d * (1 / 4 * constQ1 d ^ 2) * C, mul_nonneg hc hC, fun r hr hr0 hr2 => ?_⟩
  have hmm : Measurable fun x => ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) :=
    ((((hr.pow_const 2).div_const _).pow_const _).mul (hr.pow_const 2)).ennreal_ofReal
  have e1 : ∫⁻ x, ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) =
      ∑' ℓ : ℤ, ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2) *
        ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) := by
    have hm (ℓ : ℤ) : Measurable fun x => ENNReal.ofReal (layChi r ℓ x ^ 2) *
        ENNReal.ofReal (fermiMu d (r x ^ 2) * r x ^ 2) :=
      ((measurable_layChi hd hr hr0 ℓ).pow_const 2).ennreal_ofReal.mul hmm
    rw [← lintegral_tsum fun ℓ => (hm ℓ).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_right]
    rcases (hr0 x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [tsum_ofReal_layChi_sq hd hx, one_mul]
  rw [e1, lintegral_effPotE_mul hd hr hr0 (hr.pow_const 2)]
  refine (_root_.tsum_le_tsum fun ℓ => lintegral_layer_fermiMu_le hd hr hr0 hr2 ℓ).trans ?_
  rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_mul hc, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right (h r hr hr0 hr2) _)

end Determinant

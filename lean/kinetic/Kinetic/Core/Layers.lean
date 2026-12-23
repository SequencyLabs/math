/-
Kinetic energy at prescribed density: density layers.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Difference
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Density layers (`notes/proof/LOWER.md`, Lemmas 19, 20, 21)

Lemma 18 is in `Kinetic/Core/Difference.lean`.  Let `η > 1`.

* The profiles of Lemma 19: `layerChi η` is `Φ₁`, `layerPot Λ d η` is `Φ₂`, `layerDens η` is `Φ₃`.
* `IsLayerProfile η m L Φ`: `Φ` is `L`-Lipschitz on `[0,∞)` and constant on `[0, η^{-m}]` and on
  `[η^m, ∞)`.  The lower bound needs `m = 1` only; the upper bound also `m = 2`.
* Lemma 20 for a layer variable `s/(c η^ℓ)`, `c > 0`, `ℓ ∈ ℤ`: `IsLayerProfile.tsum_le` is (i) and
  `IsLayerProfile.tsum_mul_le` is (ii), with the constants `2 m L²/c²` and `2 m L² η^{2m}`.
* Lemma 21: `layerGrad c η Φ r ℓ` is a gradient constant of `x ↦ Φ(r(x)/(c η^ℓ))`
  (`isGradConst_layer`), and `∑_ℓ η^{2ℓ} layerGrad c η Φ r ℓ ≤ (2 m L²/c²) ∫ |∇r|²`
  (`tsum_layerGrad_le`).

How the parts depend on each other: `IsLayerProfile.enorm_sub_le` and `tsum_setLIntegral_layer`
give Lemma 20; Lemma 20 (i) and `tsum_dirichlet_le_real` give Lemma 21.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Kinetic

/-! ## The three profiles -/

section Profiles

/-- `T₀(y) = min(1, max(0, (y-1)/(η-1)))`. -/
def ramp (η y : ℝ) : ℝ := min 1 (max 0 ((y - 1) / (η - 1)))

/-- `[y]_η = min(η, max(η⁻¹, y))`. -/
def etaClip (η y : ℝ) : ℝ := min η (max η⁻¹ y)

/-- `Φ₁(y) = sin(π/2 T₀(η y)) cos(π/2 T₀(y))`. -/
def layerChi (η y : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * ramp η (η * y)) * Real.cos (Real.pi / 2 * ramp η y)

/-- `Φ₂(y) = Λ ([y]_η^{4/d} - 1)`. -/
def layerPot (Λ : ℝ) (d : ℕ) (η y : ℝ) : ℝ := Λ * (etaClip η y ^ (4 / d : ℝ) - 1)

/-- `Φ₃(y) = y² Φ₁(y)²`. -/
def layerDens (η y : ℝ) : ℝ := y ^ 2 * layerChi η y ^ 2

/-- `Φ` is `L`-Lipschitz on `[0,∞)` and constant on `[0, η^{-m}]` and on `[η^m, ∞)`. -/
structure IsLayerProfile (η : ℝ) (m : ℕ) (L : ℝ) (Φ : ℝ → ℝ) : Prop where
  /-- The Lipschitz bound. -/
  abs_sub_le : ∀ y y', 0 ≤ y → 0 ≤ y' → |Φ y - Φ y'| ≤ L * |y - y'|
  /-- `Φ` is constant near `0`. -/
  eq_left : ∀ y, 0 ≤ y → y ≤ (η ^ m)⁻¹ → Φ y = Φ 0
  /-- `Φ` is constant near `∞`. -/
  eq_right : ∀ y, η ^ m ≤ y → Φ y = Φ (η ^ m)

variable {η : ℝ}

theorem ramp_nonneg (η y : ℝ) : 0 ≤ ramp η y := le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (η y : ℝ) : ramp η y ≤ 1 := min_le_left _ _

theorem ramp_eq_zero (hη : 1 < η) {y : ℝ} (hy : y ≤ 1) : ramp η y = 0 := by
  rw [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

theorem ramp_eq_one (hη : 1 < η) {y : ℝ} (hy : η ≤ y) : ramp η y = 1 := by
  have h : 1 ≤ (y - 1) / (η - 1) := (one_le_div (by linarith)).2 (by linarith)
  rw [ramp, min_eq_left (h.trans (le_max_right _ _))]

theorem abs_ramp_sub_le (hη : 1 < η) (y y' : ℝ) :
    |ramp η y - ramp η y'| ≤ (η - 1)⁻¹ * |y - y'| := by
  have h0 : 0 < η - 1 := by linarith
  have h1 : (y - 1) / (η - 1) - (y' - 1) / (η - 1) = (η - 1)⁻¹ * (y - y') := by
    field_simp
    ring
  have h2 : |max 0 ((y - 1) / (η - 1)) - max 0 ((y' - 1) / (η - 1))| ≤ (η - 1)⁻¹ * |y - y'| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, h1, abs_mul, abs_of_pos (inv_pos.2 h0)]
    exact max_le (by positivity) le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (by positivity) h2

/-- Lemma 19 (a): `0 ≤ Φ₁`. -/
theorem layerChi_nonneg (η y : ℝ) : 0 ≤ layerChi η y := by
  have hp := Real.pi_pos
  have h (z : ℝ) : 0 ≤ Real.pi / 2 * ramp η z ∧ Real.pi / 2 * ramp η z ≤ Real.pi / 2 :=
    ⟨mul_nonneg (by linarith) (ramp_nonneg η z),
      mul_le_of_le_one_right (by linarith) (ramp_le_one η z)⟩
  refine mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (h _).1 ?_)
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ (h _).2)
  · linarith [(h (η * y)).2]
  · linarith [(h y).1]

/-- Lemma 19 (a): `Φ₁ ≤ 1`. -/
theorem layerChi_le_one (η y : ℝ) : layerChi η y ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [layerChi, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (Real.abs_sin_le_one _)

theorem layerChi_eq_zero_left (hη : 1 < η) {y : ℝ} (hy : y ≤ η⁻¹) : layerChi η y = 0 := by
  have h0 : 0 < η := by linarith
  have h : η * y ≤ 1 := by
    calc η * y ≤ η * η⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h0.ne'
  rw [layerChi, ramp_eq_zero hη h, mul_zero, Real.sin_zero, zero_mul]

theorem layerChi_eq_zero_right (hη : 1 < η) {y : ℝ} (hy : η ≤ y) : layerChi η y = 0 := by
  rw [layerChi, ramp_eq_one hη hy, mul_one, Real.cos_pi_div_two, mul_zero]

/-- Lemma 19 (a): `Φ₁(y) ≠ 0` implies `η⁻¹ < y < η`. -/
theorem layerChi_ne_zero (hη : 1 < η) {y : ℝ} (h : layerChi η y ≠ 0) : η⁻¹ < y ∧ y < η :=
  ⟨not_le.1 fun h' => h (layerChi_eq_zero_left hη h'),
    not_le.1 fun h' => h (layerChi_eq_zero_right hη h')⟩

theorem layerChi_zero (hη : 1 < η) : layerChi η 0 = 0 :=
  layerChi_eq_zero_left hη (inv_nonneg.2 (by linarith))

/-- `Φ₁(y)² = β(η y) - β(y)` with `β = sin²(π/2 T₀)`. -/
theorem layerChi_sq (hη : 1 < η) (y : ℝ) : layerChi η y ^ 2 =
    Real.sin (Real.pi / 2 * ramp η (η * y)) ^ 2 - Real.sin (Real.pi / 2 * ramp η y) ^ 2 := by
  rcases le_total y 1 with h | h
  · rw [layerChi, ramp_eq_zero hη h]
    simp
  · have h1 : η ≤ η * y := le_mul_of_one_le_right (by linarith) h
    rw [layerChi, ramp_eq_one hη h1, mul_one, Real.sin_pi_div_two, one_mul, one_pow,
      ← Real.cos_sq_add_sin_sq (Real.pi / 2 * ramp η y)]
    ring

/-- At most two neighbouring layers contain a given `y > 0`. -/
theorem exists_layerChi_eq_zero (hη : 1 < η) {y : ℝ} (hy : 0 < y) :
    ∃ n : ℤ, 1 ≤ y / η ^ n ∧ y / η ^ n < η ∧
      ∀ ℓ, ℓ ∉ ({n, n + 1} : Finset ℤ) → layerChi η (y / η ^ ℓ) = 0 := by
  have h0 : 0 < η := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hy hη
  have hp : ∀ ℓ : ℤ, 0 < η ^ ℓ := zpow_pos h0
  refine ⟨n, (one_le_div (hp n)).2 hn1, ?_, fun ℓ hℓ => ?_⟩
  · rw [div_lt_iff₀ (hp n), mul_comm, ← zpow_add_one₀ h0.ne']
    exact hn2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    rcases lt_or_gt_of_ne hℓ.1 with h | h
    · refine layerChi_eq_zero_right hη ?_
      rw [le_div_iff₀ (hp ℓ), mul_comm, ← zpow_add_one₀ h0.ne']
      exact (zpow_le_zpow_right₀ hη.le (by omega)).trans hn1
    · refine layerChi_eq_zero_left hη ?_
      rw [div_le_iff₀ (hp ℓ), ← zpow_neg_one, ← zpow_add₀ h0.ne']
      exact hn2.le.trans (zpow_le_zpow_right₀ hη.le (by omega))

/-- Lemma 19 (a): **the layers form a partition of unity**: `∑_ℓ Φ₁(y/η^ℓ)² = 1` for `y > 0`.  Only
finitely many terms are not `0`. -/
theorem hasSum_layerChi_sq (hη : 1 < η) {y : ℝ} (hy : 0 < y) :
    HasSum (fun ℓ : ℤ => layerChi η (y / η ^ ℓ) ^ 2) 1 := by
  have h0 : 0 < η := by linarith
  obtain ⟨n, h1, h2, h3⟩ := exists_layerChi_eq_zero hη hy
  have h4 : ∑ ℓ ∈ ({n, n + 1} : Finset ℤ), layerChi η (y / η ^ ℓ) ^ 2 = 1 := by
    rw [Finset.sum_pair (by omega)]
    set t := y / η ^ n with ht
    have e1 : y / η ^ (n + 1) = t / η := by rw [zpow_add_one₀ h0.ne', ht, div_div]
    have e2 : η * (t / η) = t := mul_div_cancel₀ _ h0.ne'
    have e3 : η ≤ η * t := le_mul_of_one_le_right h0.le h1
    have e4 : t / η ≤ 1 := (div_le_one h0).2 h2.le
    rw [e1, layerChi_sq hη, layerChi_sq hη, e2, ramp_eq_one hη e3, ramp_eq_zero hη e4]
    simp
  rw [← h4]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by rw [h3 ℓ hℓ, zero_pow two_ne_zero]

/-- Lemma 19 (c) for `Φ₁`, `L₁ = π/2 (η+1)/(η-1)`. -/
theorem isLayerProfile_layerChi (hη : 1 < η) :
    IsLayerProfile η 1 (Real.pi / 2 * ((η + 1) / (η - 1))) (layerChi η) := by
  have h0 : 0 < η := by linarith
  have h1 : 0 < η - 1 := by linarith
  have hp := Real.pi_pos
  refine ⟨fun y y' _ _ => ?_, fun y _ hy => ?_, fun y hy => ?_⟩
  · set A := Real.pi / 2 * ramp η (η * y)
    set A' := Real.pi / 2 * ramp η (η * y')
    set B := Real.pi / 2 * ramp η y
    set B' := Real.pi / 2 * ramp η y'
    have e : layerChi η y - layerChi η y' = (Real.sin A - Real.sin A') * Real.cos B +
        Real.sin A' * (Real.cos B - Real.cos B') := by
      simp only [layerChi, A, A', B, B']
      ring
    have hA : |A - A'| ≤ Real.pi / 2 * ((η - 1)⁻¹ * (η * |y - y'|)) := by
      have h2 := abs_ramp_sub_le hη (η * y) (η * y')
      rw [← mul_sub, abs_mul, abs_of_pos h0] at h2
      simp only [A, A']
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      gcongr
    have hB : |B - B'| ≤ Real.pi / 2 * ((η - 1)⁻¹ * |y - y'|) := by
      have h2 := abs_ramp_sub_le hη y y'
      simp only [B, B']
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      gcongr
    rw [e]
    calc _ ≤ |Real.sin A - Real.sin A'| * |Real.cos B| +
          |Real.sin A'| * |Real.cos B - Real.cos B'| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |A - A'| * 1 + 1 * |B - B'| := by
          exact add_le_add (mul_le_mul (Real.abs_sin_sub_sin_le _ _) (Real.abs_cos_le_one _)
            (abs_nonneg _) (abs_nonneg _)) (mul_le_mul (Real.abs_sin_le_one _)
              (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _) zero_le_one)
      _ ≤ Real.pi / 2 * ((η - 1)⁻¹ * (η * |y - y'|)) + Real.pi / 2 * ((η - 1)⁻¹ * |y - y'|) := by
          rw [mul_one, one_mul]
          exact add_le_add hA hB
      _ = _ := by
          field_simp
  · rw [pow_one] at hy
    rw [layerChi_eq_zero_left hη hy, layerChi_zero hη]
  · rw [pow_one] at hy ⊢
    rw [layerChi_eq_zero_right hη hy, layerChi_eq_zero_right hη le_rfl]

theorem etaClip_mem (hη : 1 < η) (y : ℝ) : η⁻¹ ≤ etaClip η y ∧ etaClip η y ≤ η :=
  ⟨le_min ((inv_le_one_of_one_le₀ hη.le).trans hη.le) (le_max_left _ _), min_le_left _ _⟩

theorem abs_etaClip_sub_le (η y y' : ℝ) : |etaClip η y - etaClip η y'| ≤ |y - y'| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-- Lemma 19 (b): `|Φ₂| ≤ b` if `Λ (η^{4/d} - 1) ≤ b`. -/
theorem abs_layerPot_le {Λ b : ℝ} (hΛ : 0 < Λ) (hη : 1 < η) (d : ℕ)
    (h : Λ * (η ^ (4 / d : ℝ) - 1) ≤ b) (y : ℝ) : |layerPot Λ d η y| ≤ b := by
  have h0 : 0 < η := by linarith
  have hp : (0 : ℝ) ≤ 4 / d := by positivity
  obtain ⟨h1, h2⟩ := etaClip_mem hη y
  have h3 : 0 < etaClip η y := (inv_pos.2 h0).trans_le h1
  have h4 : etaClip η y ^ (4 / d : ℝ) ≤ η ^ (4 / d : ℝ) := Real.rpow_le_rpow h3.le h2 hp
  have h5 : (η ^ (4 / d : ℝ))⁻¹ ≤ etaClip η y ^ (4 / d : ℝ) := by
    rw [← Real.inv_rpow h0.le]
    exact Real.rpow_le_rpow (inv_pos.2 h0).le h1 hp
  have h6 : 1 ≤ η ^ (4 / d : ℝ) := Real.one_le_rpow hη.le hp
  set P := η ^ (4 / d : ℝ) with hP
  have h7 : 2 - P ≤ P⁻¹ := by
    have h8 : 0 < P := by linarith
    rw [← one_div, le_div_iff₀ h8]
    nlinarith [sq_nonneg (P - 1)]
  rw [layerPot, abs_mul, abs_of_pos hΛ]
  refine le_trans ?_ h
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Lemma 19 (c) for `Φ₂`, `L₂ = (4Λ/d) η³`. -/
theorem isLayerProfile_layerPot {Λ : ℝ} (hΛ : 0 < Λ) (hη : 1 < η) {d : ℕ} (hd : 1 ≤ d) :
    IsLayerProfile η 1 (4 * Λ / d * η ^ 3) (layerPot Λ d η) := by
  have h0 : 0 < η := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hinv : 0 < η⁻¹ := inv_pos.2 h0
  have hp : (0 : ℝ) < 4 / d := by positivity
  have hp4 : (4 / d : ℝ) ≤ 4 := div_le_self (by norm_num) hd'
  -- the power is Lipschitz on `[η⁻¹, η]`
  have hL : ∀ t ∈ Icc η⁻¹ η, ∀ t' ∈ Icc η⁻¹ η,
      |t ^ (4 / d : ℝ) - t' ^ (4 / d : ℝ)| ≤ 4 / d * η ^ 3 * |t - t'| := by
    intro t ht t' ht'
    have h1 := (convex_Icc η⁻¹ η).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => t ^ (4 / d : ℝ)) (f' := fun t => (4 / d : ℝ) * t ^ ((4 / d : ℝ) - 1))
      (C := 4 / d * η ^ 3) (fun x (hx : x ∈ Icc η⁻¹ η) => (Real.hasDerivAt_rpow_const
        (.inl (hinv.trans_le hx.1).ne')).hasDerivWithinAt) (fun x hx => ?_) ht' ht
    · simpa only [Real.norm_eq_abs] using h1
    · have hx0 : 0 < x := hinv.trans_le hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      rcases le_total 1 (4 / d : ℝ) with h2 | h2
      · calc x ^ ((4 / d : ℝ) - 1) ≤ η ^ ((4 / d : ℝ) - 1) :=
              Real.rpow_le_rpow hx0.le hx.2 (by linarith)
          _ ≤ η ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hη.le (by
              push_cast
              linarith)
          _ = η ^ 3 := Real.rpow_natCast _ _
      · calc x ^ ((4 / d : ℝ) - 1) = x⁻¹ ^ (1 - (4 / d : ℝ)) := by
              rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_sub]
          _ ≤ η ^ (1 - (4 / d : ℝ)) :=
              Real.rpow_le_rpow (inv_pos.2 hx0).le (inv_le_of_inv_le₀ h0 hx.1) (by linarith)
          _ ≤ η ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hη.le (by
              push_cast
              linarith)
          _ = η ^ 3 := Real.rpow_natCast _ _
  refine ⟨fun y y' _ _ => ?_, fun y _ hy => ?_, fun y hy => ?_⟩
  · have h1 := hL _ (etaClip_mem hη y) _ (etaClip_mem hη y')
    have h2 : layerPot Λ d η y - layerPot Λ d η y' =
        Λ * (etaClip η y ^ (4 / d : ℝ) - etaClip η y' ^ (4 / d : ℝ)) := by
      simp only [layerPot]
      ring
    rw [h2, abs_mul, abs_of_pos hΛ]
    calc _ ≤ Λ * (4 / d * η ^ 3 * |y - y'|) := by
          exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (abs_etaClip_sub_le η y y') (by positivity))) hΛ.le
      _ = _ := by ring
  · rw [pow_one] at hy
    rw [layerPot, layerPot, etaClip, etaClip, max_eq_left hy, max_eq_left hinv.le]
  · rw [pow_one] at hy ⊢
    have h1 : η⁻¹ ≤ η := (inv_le_one_of_one_le₀ hη.le).trans hη.le
    rw [layerPot, layerPot, etaClip, etaClip, max_eq_right (h1.trans hy), min_eq_left hy,
      max_eq_right h1, min_self]

/-- Lemma 19 (c) for `Φ₃`, `L₃ = 2 L₁ η² + 2η`. -/
theorem isLayerProfile_layerDens (hη : 1 < η) :
    IsLayerProfile η 1 (2 * (Real.pi / 2 * ((η + 1) / (η - 1))) * η ^ 2 + 2 * η)
      (layerDens η) := by
  have h0 : 0 < η := by linarith
  have hC := isLayerProfile_layerChi hη
  have hL := (abs_nonneg _).trans (hC.abs_sub_le 0 1 le_rfl zero_le_one)
  rw [zero_sub, abs_neg, abs_one, mul_one] at hL
  set L₁ := Real.pi / 2 * ((η + 1) / (η - 1)) with hL₁
  have hr : ∀ y, η ≤ y → layerDens η y = 0 := fun y hy => by
    rw [layerDens, layerChi_eq_zero_right hη hy, zero_pow two_ne_zero, mul_zero]
  have hmin : ∀ y, layerDens η y = layerDens η (min y η) := fun y => by
    rcases le_total y η with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hr y h, hr η le_rfl]
  -- on `[0, η]`
  have key : ∀ z z', 0 ≤ z → 0 ≤ z' → z ≤ η → z' ≤ η →
      |layerDens η z - layerDens η z'| ≤ (2 * L₁ * η ^ 2 + 2 * η) * |z - z'| := by
    intro z z' hz hz' hzη hzη'
    have h1 := hC.abs_sub_le z z' hz hz'
    have a0 := layerChi_nonneg η z
    have a1 := layerChi_le_one η z
    have b0 := layerChi_nonneg η z'
    have b1 := layerChi_le_one η z'
    have e : layerDens η z - layerDens η z' =
        z ^ 2 * ((layerChi η z + layerChi η z') * (layerChi η z - layerChi η z')) +
          layerChi η z' ^ 2 * ((z + z') * (z - z')) := by
      simp only [layerDens]
      ring
    rw [e]
    calc _ ≤ z ^ 2 * ((layerChi η z + layerChi η z') * |layerChi η z - layerChi η z'|) +
          layerChi η z' ^ 2 * ((z + z') * |z - z'|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z),
            abs_of_nonneg (add_nonneg a0 b0), abs_of_nonneg (sq_nonneg (layerChi η z')),
            abs_of_nonneg (add_nonneg hz hz')]
      _ ≤ η ^ 2 * ((1 + 1) * (L₁ * |z - z'|)) + 1 * ((η + η) * |z - z'|) := by
          gcongr
          exact pow_le_one₀ b0 b1
      _ = _ := by ring
  refine ⟨fun y y' hy hy' => ?_, fun y _ hy => ?_, fun y hy => ?_⟩
  · rw [hmin y, hmin y']
    refine (key _ _ (le_min hy h0.le) (le_min hy' h0.le) (min_le_right _ _)
      (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le le_rfl (abs_nonneg _)
  · rw [pow_one] at hy
    rw [layerDens, layerDens, layerChi_eq_zero_left hη hy, layerChi_zero hη]
    simp
  · rw [pow_one] at hy ⊢
    rw [hr y hy, hr η le_rfl]

/-- On a layer the clip does nothing. -/
theorem etaClip_eq_self {y : ℝ} (h1 : η⁻¹ ≤ y) (h2 : y ≤ η) : etaClip η y = y := by
  rw [etaClip, max_eq_right h1, min_eq_right h2]

end Profiles

/-! ## Many layers at once -/

section Sums

variable {η : ℝ} {m : ℕ} {L : ℝ} {Φ : ℝ → ℝ}

theorem IsLayerProfile.nonneg (h : IsLayerProfile η m L Φ) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.abs_sub_le 0 1 le_rfl zero_le_one)

/-- Every `s > 0` lies in exactly `2m` of the intervals `(η^{ℓ-m}, η^{ℓ+m}]`: here as an identity
for integrals over a part `(a, b]` of the half line. -/
theorem tsum_setLIntegral_layer (hη : 1 < η) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∑' ℓ : ℤ, ∫⁻ s in Ioc a b ∩ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m)), f s =
      2 * m * ∫⁻ s in Ioc a b, f s := by
  have h0 : 0 < η := by linarith
  have hS : ∀ ℓ : ℤ, MeasurableSet (Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m))) := fun ℓ => measurableSet_Ioc
  have h1 : ∀ ℓ : ℤ, ∫⁻ s in Ioc a b ∩ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m)), f s =
      ∫⁻ s in Ioc a b, (Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m))).indicator f s := fun ℓ => by
    rw [lintegral_indicator (hS ℓ), Measure.restrict_restrict (hS ℓ), inter_comm]
  simp_rw [h1]
  rw [← lintegral_tsum fun ℓ => (hf.indicator (hS ℓ)).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (ha.trans_lt hs.1) hη
  have h2 : ∀ ℓ : ℤ, s ∈ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m)) ↔ ℓ ∈ Finset.Icc (n + 1 - m) (n + m) := by
    intro ℓ
    rw [Finset.mem_Icc]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := (zpow_lt_zpow_iff_right₀ hη).1 (h3.trans_le hn2)
      have h6 := (zpow_lt_zpow_iff_right₀ hη).1 (hn1.trans_le h4)
      omega
    · rintro ⟨h3, h4⟩
      exact ⟨(zpow_le_zpow_right₀ hη.le (by omega)).trans_lt hn1,
        hn2.trans (zpow_le_zpow_right₀ hη.le (by omega))⟩
  rw [tsum_eq_sum (s := Finset.Icc (n + 1 - m) (n + m)) fun ℓ hℓ =>
    indicator_of_notMem (fun h => hℓ ((h2 ℓ).1 h)) f,
    Finset.sum_congr rfl fun ℓ hℓ => indicator_of_mem ((h2 ℓ).2 hℓ) f, Finset.sum_const,
    Int.card_Icc, nsmul_eq_mul, show n + m + 1 - (n + 1 - m) = ((2 * m : ℕ) : ℤ) by
      push_cast
      ring, Int.toNat_natCast]
  push_cast
  ring

/-- The difference on one layer is bounded by the length of the part of `(a, b]` in the layer. -/
theorem IsLayerProfile.enorm_sub_le (hη : 1 < η) (h : IsLayerProfile η m L Φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : ℤ) : ‖Φ (b / η ^ ℓ) - Φ (a / η ^ ℓ)‖ₑ ≤
      ENNReal.ofReal (L * (η ^ ℓ)⁻¹) *
        volume (Ioc a b ∩ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m))) := by
  have h0 : 0 < η := by linarith
  have hq : 0 < η ^ ℓ := zpow_pos h0 ℓ
  have hm : 0 < η ^ m := pow_pos h0 m
  set lo := η ^ (ℓ - m) with hlo
  set hi := η ^ (ℓ + m) with hhi
  have elo : lo / η ^ ℓ = (η ^ m)⁻¹ := by
    rw [hlo, zpow_sub₀ h0.ne', zpow_natCast]
    field_simp
  have ehi : hi / η ^ ℓ = η ^ m := by
    rw [hhi, zpow_add₀ h0.ne', zpow_natCast]
    field_simp
  have hlo0 : 0 < lo := zpow_pos h0 _
  have hlh : lo ≤ hi := zpow_le_zpow_right₀ hη.le (by omega)
  -- the clip to `[lo, hi]`
  have hc : ∀ s, 0 ≤ s → Φ (s / η ^ ℓ) = Φ (min hi (max lo s) / η ^ ℓ) := fun s hs => by
    rcases le_total s lo with h1 | h1
    · rw [max_eq_left h1, min_eq_right hlh, elo, h.eq_left _ (by positivity) le_rfl]
      refine h.eq_left _ (by positivity) ?_
      rw [← elo]
      gcongr
    · rw [max_eq_right h1]
      rcases le_total s hi with h2 | h2
      · rw [min_eq_right h2]
      · rw [min_eq_left h2, ehi]
        refine h.eq_right _ ?_
        rw [← ehi]
        gcongr
  have hc0 : ∀ s, 0 ≤ min hi (max lo s) := fun s =>
    le_min (hlo0.le.trans hlh) (le_max_of_le_left hlo0.le)
  have h3 : |min hi (max lo b) - min hi (max lo a)| ≤ max 0 (min b hi - max a lo) := by
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_min_left _ (max_le_max_left _ hab)))]
    rcases le_total b lo with h1 | h1
    · rw [max_eq_left h1, max_eq_left (hab.trans h1), sub_self]
      exact le_max_left _ _
    · rcases le_total hi a with h2 | h2
      · rw [max_eq_right h1, max_eq_right (hlh.trans h2), min_eq_left h2,
          min_eq_left (h2.trans hab), sub_self]
        exact le_max_left _ _
      · rw [max_eq_right h1, min_eq_right (max_le hlh h2), min_comm hi, max_comm lo]
        exact le_max_right _ _
  rw [Ioc_inter_Ioc, Real.volume_Ioc, hc b (ha.trans hab), hc a ha,
    ← ENNReal.ofReal_mul (mul_nonneg h.nonneg (inv_pos.2 hq).le), ← ofReal_norm, Real.norm_eq_abs]
  rcases le_total 0 (min b hi - max a lo) with h4 | h4
  · refine ENNReal.ofReal_le_ofReal ((h.abs_sub_le _ _ (div_nonneg (hc0 _) hq.le)
      (div_nonneg (hc0 _) hq.le)).trans ?_)
    rw [max_eq_right h4] at h3
    rw [← sub_div, abs_div, abs_of_pos hq, div_eq_inv_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg h.nonneg (inv_pos.2 hq).le)
  · rw [max_eq_left h4] at h3
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 h3), sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Lemma 20 (i) for ordered points without the scale. -/
theorem IsLayerProfile.tsum_le_aux (hη : 1 < η) (h : IsLayerProfile η m L Φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑' ℓ : ℤ, ENNReal.ofReal ((η ^ ℓ) ^ 2) * ‖Φ (b / η ^ ℓ) - Φ (a / η ^ ℓ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * m * L ^ 2 * (b - a) ^ 2) := by
  have h0 : 0 < η := by linarith
  have hL := h.nonneg
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  set I : ℤ → Set ℝ := fun ℓ => Ioc a b ∩ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m)) with hI
  have h1 : ∀ ℓ : ℤ, ENNReal.ofReal ((η ^ ℓ) ^ 2) * ‖Φ (b / η ^ ℓ) - Φ (a / η ^ ℓ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (L ^ 2 * (b - a)) * volume (I ℓ) := fun ℓ => by
    have hq : 0 < η ^ ℓ := zpow_pos h0 ℓ
    have h2 : volume (I ℓ) ≤ ENNReal.ofReal (b - a) := by
      rw [← Real.volume_Ioc]
      exact measure_mono inter_subset_left
    calc _ ≤ ENNReal.ofReal ((η ^ ℓ) ^ 2) *
          (ENNReal.ofReal (L * (η ^ ℓ)⁻¹) * volume (I ℓ)) ^ 2 := by
          gcongr
          exact h.enorm_sub_le hη ha hab ℓ
      _ = ENNReal.ofReal (L ^ 2) * (volume (I ℓ) * volume (I ℓ)) := by
          rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), sq (volume (I ℓ))]
          congr 2
          field_simp
      _ ≤ ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (b - a) * volume (I ℓ)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine (_root_.tsum_le_tsum h1).trans (le_of_eq ?_)
  have h3 := tsum_setLIntegral_layer hη m (b := b) ha (f := fun _ => 1) measurable_const
  simp only [setLIntegral_one] at h3
  rw [ENNReal.tsum_mul_left, h3, Real.volume_Ioc]
  have h4 : (2 : ℝ≥0∞) * m = ENNReal.ofReal (2 * m) := by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Lemma 20 (i)**, with a scale `c > 0`:
`∑_ℓ |η^ℓ Φ(s/(c η^ℓ)) - η^ℓ Φ(s'/(c η^ℓ))|² ≤ (2 m L²/c²) |s - s'|²`. -/
theorem IsLayerProfile.tsum_le (hη : 1 < η) (h : IsLayerProfile η m L Φ) {c : ℝ} (hc : 0 < c)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    ∑' ℓ : ℤ, ‖η ^ ℓ * Φ (s / (c * η ^ ℓ)) - η ^ ℓ * Φ (s' / (c * η ^ ℓ))‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * m * L ^ 2 / c ^ 2) * ‖s - s'‖ₑ ^ 2 := by
  have h0 : 0 < η := by linarith
  wlog hss : s' ≤ s generalizing s s'
  · have h1 := this hs' hs (le_of_not_ge hss)
    rw [eNorm_sub_rev s s']
    refine le_of_eq_of_le (tsum_congr fun ℓ => ?_) h1
    rw [eNorm_sub_rev]
  have h2 := h.tsum_le_aux hη (a := s' / c) (b := s / c) (by positivity) (by gcongr)
  refine le_trans (le_of_eq (tsum_congr fun ℓ => ?_)) (h2.trans (le_of_eq ?_))
  · rw [← mul_sub, eNorm_mul, mul_pow, div_div, div_div, ← ofReal_norm (η ^ ℓ),
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · rw [← ofReal_norm (s - s'), ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

/-- `∫_a^b ds/s² = 1/a - 1/b`. -/
theorem lintegral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ s in Ioc a b, ENNReal.ofReal ((s ^ 2)⁻¹) = ENNReal.ofReal (a⁻¹ - b⁻¹) := by
  have hpos : ∀ s ∈ uIcc a b, 0 < s := fun s hs => by
    rw [uIcc_of_le hab] at hs
    exact ha.trans_le hs.1
  have hc : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (uIcc a b) :=
    (continuousOn_pow 2).inv₀ fun s hs => (pow_pos (hpos s hs) 2).ne'
  have h1 : ∫ s in a..b, (s ^ 2)⁻¹ = -b⁻¹ - -a⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -s⁻¹) (fun s hs => by
      have h := (hasDerivAt_inv (hpos s hs).ne').fun_neg
      rwa [neg_neg] at h) hc.intervalIntegrable
  rw [intervalIntegral.integral_of_le hab] at h1
  have h2 : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hc.intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun s => by positivity), h1]
  congr 1
  ring

/-- Lemma 20 (ii) for ordered points without the scale. -/
theorem IsLayerProfile.tsum_mul_le_aux (hη : 1 < η) (h : IsLayerProfile η m L Φ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (a * b) * ∑' ℓ : ℤ, ‖Φ (b / η ^ ℓ) - Φ (a / η ^ ℓ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * m * L ^ 2 * η ^ (2 * m) * (b - a) ^ 2) := by
  have h0 : 0 < η := by linarith
  have hb : 0 < b := ha.trans_le hab
  have hL := h.nonneg
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  set I : ℤ → Set ℝ := fun ℓ => Ioc a b ∩ Ioc (η ^ (ℓ - m)) (η ^ (ℓ + m)) with hI
  have hf : Measurable fun s : ℝ => ENNReal.ofReal ((s ^ 2)⁻¹) := by fun_prop
  -- on the layer `ℓ`: `η^{-2ℓ} ≤ η^{2m}/s²`
  have h1 : ∀ ℓ : ℤ, ENNReal.ofReal (((η ^ ℓ)⁻¹) ^ 2) * volume (I ℓ) ≤
      ENNReal.ofReal (η ^ (2 * m)) * ∫⁻ s in I ℓ, ENNReal.ofReal ((s ^ 2)⁻¹) := fun ℓ => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Ioc) fun s hs => ?_
    have hs0 : 0 < s := ha.trans hs.1.1
    have hq : 0 < η ^ ℓ := zpow_pos h0 ℓ
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (η ^ ℓ)⁻¹ ≤ η ^ m * s⁻¹ := by
      have h3 := hs.2.2
      rw [zpow_add₀ h0.ne', zpow_natCast] at h3
      rw [← div_eq_mul_inv, le_div_iff₀ hs0, inv_mul_le_iff₀ hq]
      exact h3
    calc ((η ^ ℓ)⁻¹) ^ 2 ≤ (η ^ m * s⁻¹) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm m 2]
  have h4 : ∀ ℓ : ℤ, ‖Φ (b / η ^ ℓ) - Φ (a / η ^ ℓ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (L ^ 2 * (b - a) * η ^ (2 * m)) *
        ∫⁻ s in I ℓ, ENNReal.ofReal ((s ^ 2)⁻¹) := fun ℓ => by
    have hq : 0 < η ^ ℓ := zpow_pos h0 ℓ
    have h2 : volume (I ℓ) ≤ ENNReal.ofReal (b - a) := by
      rw [← Real.volume_Ioc]
      exact measure_mono inter_subset_left
    calc _ ≤ (ENNReal.ofReal (L * (η ^ ℓ)⁻¹) * volume (I ℓ)) ^ 2 := by
          gcongr
          exact h.enorm_sub_le hη ha.le hab ℓ
      _ = ENNReal.ofReal (L ^ 2) * (volume (I ℓ) *
            (ENNReal.ofReal (((η ^ ℓ)⁻¹) ^ 2) * volume (I ℓ))) := by
          rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_pow hL, ENNReal.ofReal_pow (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (b - a) * (ENNReal.ofReal (η ^ (2 * m)) *
            ∫⁻ s in I ℓ, ENNReal.ofReal ((s ^ 2)⁻¹))) := by
          exact mul_le_mul' le_rfl (mul_le_mul' h2 (h1 ℓ))
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
          ring
  refine (mul_le_mul_right (_root_.tsum_le_tsum h4) _).trans (le_of_eq ?_)
  have h5 : (2 : ℝ≥0∞) * m = ENNReal.ofReal (2 * m) := by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have h6 : 0 ≤ a⁻¹ - b⁻¹ := sub_nonneg.2 (inv_anti₀ ha hab)
  rw [ENNReal.tsum_mul_left, tsum_setLIntegral_layer hη m ha.le hf, lintegral_inv_sq_Ioc ha hab, h5,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Lemma 20 (ii)**, with a scale `c > 0`:
`s s' ∑_ℓ |Φ(s/(c η^ℓ)) - Φ(s'/(c η^ℓ))|² ≤ 2 m L² η^{2m} |s - s'|²`, in `[0,∞]` with
`0 · ∞ = 0`. -/
theorem IsLayerProfile.tsum_mul_le (hη : 1 < η) (h : IsLayerProfile η m L Φ) {c : ℝ} (hc : 0 < c)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    ENNReal.ofReal (s * s') * ∑' ℓ : ℤ, ‖Φ (s / (c * η ^ ℓ)) - Φ (s' / (c * η ^ ℓ))‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * m * L ^ 2 * η ^ (2 * m)) * ‖s - s'‖ₑ ^ 2 := by
  have h0 : 0 < η := by linarith
  wlog hss : s' ≤ s generalizing s s'
  · have h1 := this hs' hs (le_of_not_ge hss)
    rw [eNorm_sub_rev s s', mul_comm s s']
    refine le_of_eq_of_le ?_ h1
    congr 1
    exact tsum_congr fun ℓ => by rw [eNorm_sub_rev]
  rcases hs'.eq_or_lt with rfl | hs'
  · rw [mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  have h2 := h.tsum_mul_le_aux hη (a := s' / c) (b := s / c) (by positivity) (by gcongr)
  have h3 := mul_le_mul_right h2 (ENNReal.ofReal (c ^ 2))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)] at h3
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · congr 1
    · congr 1
      field_simp
    · exact tsum_congr fun ℓ => by rw [div_div, div_div]
  · rw [← ofReal_norm (s - s'), ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end Sums

/-! ## Gradient constants of the layers -/

section Gradient

variable {d : ℕ} {η : ℝ} {m : ℕ} {L : ℝ} {Φ : ℝ → ℝ} {c : ℝ} {r : Pos d → ℝ}

/-- The number `A_ℓ = ∫ |∇ Φ(r/(c η^ℓ))|²` of Lemma 21, for the function `Φ(r/(c η^ℓ)) - Φ(0)`. -/
def layerGrad (c η : ℝ) (Φ : ℝ → ℝ) (r : Pos d → ℝ) (ℓ : ℤ) : ℝ≥0∞ :=
  dirichlet fun x => Φ (r x / (c * η ^ ℓ)) - Φ 0

/-- `layerGrad` is a gradient constant of the layer function, for every `Φ` and `r`. -/
theorem isGradConst_layer (c η : ℝ) (Φ : ℝ → ℝ) (r : Pos d → ℝ) (ℓ : ℤ) :
    IsGradConst (fun x => Φ (r x / (c * η ^ ℓ))) (layerGrad c η Φ r ℓ) := by
  have h := (isGradConst_dirichlet_real fun x => Φ (r x / (c * η ^ ℓ)) - Φ 0).add_const (Φ 0)
  simp only [sub_add_cancel] at h
  exact h

/-- A layer function of a measurable `r ≥ 0` is measurable. -/
theorem IsLayerProfile.measurable_comp (h : IsLayerProfile η m L Φ) {r' : Pos d → ℝ}
    (hr : Measurable r') (hr0 : ∀ x, 0 ≤ r' x) : Measurable fun x => Φ (r' x) := by
  have h1 : Continuous fun y : ℝ => Φ (max 0 y) := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y y' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.nonneg]
    refine (h.abs_sub_le _ _ (le_max_left _ _) (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) h.nonneg)
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  have h2 := h1.measurable.comp hr
  simpa only [Function.comp_def, max_eq_right (hr0 _)] using h2

/-- The layer functions differ from the constant `Φ(0)` by an element of `L²`. -/
theorem IsLayerProfile.memLp_layer (hη : 1 < η) (h : IsLayerProfile η m L Φ) (hc : 0 < c)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr2 : MemLp r 2 volume) (ℓ : ℤ) :
    MemLp (fun x => Φ (r x / (c * η ^ ℓ)) - Φ 0) 2 volume := by
  have h0 : 0 < c * η ^ ℓ := mul_pos hc (zpow_pos (by linarith) ℓ)
  have h1 := h.measurable_comp (r' := fun x => r x / (c * η ^ ℓ)) (hr.div_const _)
    fun x => div_nonneg (hr0 x) h0.le
  refine (hr2.const_mul (L * (c * η ^ ℓ)⁻¹)).mono (h1.sub_const _).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h2 := h.abs_sub_le (r x / (c * η ^ ℓ)) 0 (div_nonneg (hr0 x) h0.le) le_rfl
  rw [sub_zero, div_eq_mul_inv, mul_comm (r x), ← abs_of_nonneg h.nonneg, ← abs_mul,
    ← mul_assoc] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv, mul_comm (r x)]
  exact h2

/-- **Lemma 21**: `∑_ℓ η^{2ℓ} A_ℓ ≤ (2 m L²/c²) ∫ |∇r|²`. -/
theorem tsum_layerGrad_le (hη : 1 < η) (h : IsLayerProfile η m L Φ) (hc : 0 < c)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr2 : MemLp r 2 volume) :
    ∑' ℓ : ℤ, ENNReal.ofReal (η ^ (2 * ℓ)) * layerGrad c η Φ r ℓ ≤
      ENNReal.ofReal (2 * m * L ^ 2 / c ^ 2) * dirichlet r := by
  have h0 : 0 < η := by linarith
  have h1 : ∀ ℓ : ℤ, ENNReal.ofReal (η ^ (2 * ℓ)) * layerGrad c η Φ r ℓ =
      dirichlet fun x => η ^ ℓ * (Φ (r x / (c * η ^ ℓ)) - Φ 0) := fun ℓ => by
    have h2 := dirichlet_const_smul (𝕜 := ℝ) (fun x : Pos d => Φ (r x / (c * η ^ ℓ)) - Φ 0)
      (η ^ ℓ)
    simp only [smul_eq_mul] at h2
    rw [h2, layerGrad]
    congr 1
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, two_mul,
      zpow_add₀ h0.ne', sq]
  simp_rw [h1]
  refine tsum_dirichlet_le_real (p := fun _ => True) (.of_forall fun _ => trivial)
    (fun ℓ => (h.memLp_layer hη hc hr hr0 hr2 ℓ).const_mul _) hr.aestronglyMeasurable
      fun x y _ _ => ?_
  refine le_of_eq_of_le (tsum_congr fun ℓ => ?_) (h.tsum_le hη hc (hr0 x) (hr0 y))
  congr 2
  ring

end Gradient

end Kinetic

/-
Kinetic energy at prescribed density: the upper bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Local
public import Kinetic.Core.Layers

/-!
# The upper bound (`notes/proof/UPPER.md`, Lemma U20, Theorem U21, Theorem U22)

Let `r ≥ 0` be a Borel function in `L²` with `∫ |∇r|² < ∞`.  With `η = etaU d`, `c = √R₀` and
`y_ℓ = r/(c η^ℓ)`, `ℓ ∈ ℤ`, put `χ_ℓ = Φ₁(y_ℓ)`, `d_ℓ = Φ₄(y_ℓ)`, `K_ℓ = η^{2ℓ/d}`.

* `layerDatum R η` is the new profile `Φ₄`; Lemma U20 (b) is `abs_layerDatum_le`,
  `layerDatum_eq`, `isLayerProfile_layerDatum` (with `m = 2`).  Lemma U20 (a), (c) are in
  `Kinetic/Core/Layers.lean`.
* `exists_layer_family` is Step 2 of U21: Corollary U19 for the layer `ℓ`.
* `scalar_upper_bound` is Theorem U21.
* `upperHeadline : UpperHeadline` is Theorem U22.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-! ## Lemma U20: the new profile -/

section Profile

variable {R η : ℝ}

/-- `Φ₄(y) = R ([y]_η² - 1) T₀(η² y) (1 - T₀(y/η))`. -/
def layerDatum (R η y : ℝ) : ℝ :=
  R * (etaClip η y ^ 2 - 1) * (ramp η (η ^ 2 * y) * (1 - ramp η (y / η)))

/-- `L₄ = R (2η + (η+1)(η² + η⁻¹))`. -/
def constL4 (R η : ℝ) : ℝ := R * (2 * η + (η + 1) * (η ^ 2 + η⁻¹))

/-- `|[y]_η² - 1| ≤ η² - 1`. -/
theorem abs_etaClip_sq_sub_one_le (hη : 1 < η) (y : ℝ) : |etaClip η y ^ 2 - 1| ≤ η ^ 2 - 1 := by
  have hη0 : 0 < η := by linarith
  obtain ⟨h1, h2⟩ := etaClip_mem hη y
  have h0 : 0 < η⁻¹ := inv_pos.2 hη0
  have h3 : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
  have h4 : etaClip η y ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (h0.le.trans h1) h2 2
  have h5 : η⁻¹ ^ 2 ≤ etaClip η y ^ 2 := pow_le_pow_left₀ h0.le h1 2
  have h6 : 2 ≤ η ^ 2 + η⁻¹ ^ 2 := by nlinarith [sq_nonneg (η - η⁻¹)]
  rw [_root_.abs_le]
  constructor <;> linarith

theorem layerDatum_cut_mem (η y : ℝ) : 0 ≤ ramp η (η ^ 2 * y) * (1 - ramp η (y / η)) ∧
    ramp η (η ^ 2 * y) * (1 - ramp η (y / η)) ≤ 1 := by
  have h1 := ramp_nonneg η (η ^ 2 * y)
  have h2 := ramp_le_one η (η ^ 2 * y)
  have h3 := ramp_nonneg η (y / η)
  have h4 := ramp_le_one η (y / η)
  constructor <;> nlinarith

/-- U20 (b): `|Φ₄| ≤ R (η² - 1)`. -/
theorem abs_layerDatum_le (hR : 0 ≤ R) (hη : 1 < η) (y : ℝ) :
    |layerDatum R η y| ≤ R * (η ^ 2 - 1) := by
  obtain ⟨h1, h2⟩ := layerDatum_cut_mem η y
  have h3 := abs_etaClip_sq_sub_one_le hη y
  rw [layerDatum, abs_mul, abs_mul, abs_of_nonneg hR, abs_of_nonneg h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h3

theorem layerDatum_eq_zero_left (hη : 1 < η) {y : ℝ} (hy : y ≤ (η ^ 2)⁻¹) :
    layerDatum R η y = 0 := by
  have h : 0 < η ^ 2 := by positivity
  have h1 : η ^ 2 * y ≤ 1 := by
    calc η ^ 2 * y ≤ η ^ 2 * (η ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h.ne'
  rw [layerDatum, ramp_eq_zero hη h1, zero_mul, mul_zero]

theorem layerDatum_eq_zero_right (hη : 1 < η) {y : ℝ} (hy : η ^ 2 ≤ y) :
    layerDatum R η y = 0 := by
  have h1 : η ≤ y / η := by
    rw [le_div_iff₀ (by linarith)]
    linarith [sq η]
  rw [layerDatum, ramp_eq_one hη h1, sub_self, mul_zero, mul_zero]

theorem layerDatum_zero (hη : 1 < η) : layerDatum R η 0 = 0 :=
  layerDatum_eq_zero_left hη (by positivity)

/-- U20 (b): `Φ₄(y) = R (y² - 1)` for `η⁻¹ ≤ y ≤ η`. -/
theorem layerDatum_eq (hη : 1 < η) {y : ℝ} (h1 : η⁻¹ ≤ y) (h2 : y ≤ η) :
    layerDatum R η y = R * (y ^ 2 - 1) := by
  have hη0 : 0 < η := by linarith
  have h3 : η ≤ η ^ 2 * y := by
    calc η = η ^ 2 * η⁻¹ := by field_simp
      _ ≤ η ^ 2 * y := by gcongr
  have h4 : y / η ≤ 1 := (div_le_one hη0).2 h2
  rw [layerDatum, etaClip_eq_self h1 h2, ramp_eq_one hη h3, ramp_eq_zero hη h4]
  ring

/-- U20 (b): `Φ₄` is a layer profile with `m = 2` and the Lipschitz constant `L₄`. -/
theorem isLayerProfile_layerDatum (hR : 0 ≤ R) (hη : 1 < η) :
    IsLayerProfile η 2 (constL4 R η) (layerDatum R η) where
  abs_sub_le y y' _ _ := by
    have hη0 : 0 < η := by linarith
    have hη1 : 0 < η - 1 := by linarith
    obtain ⟨a1, a2⟩ := layerDatum_cut_mem η y
    have b1 := abs_etaClip_sq_sub_one_le hη y'
    obtain ⟨c1, c2⟩ := etaClip_mem hη y
    obtain ⟨c3, c4⟩ := etaClip_mem hη y'
    have c5 : 0 < η⁻¹ := inv_pos.2 hη0
    have d1 : |etaClip η y ^ 2 - etaClip η y' ^ 2| ≤ 2 * η * |y - y'| := by
      rw [sq_sub_sq, abs_mul]
      have : |etaClip η y + etaClip η y'| ≤ 2 * η := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact mul_le_mul this (abs_etaClip_sub_le _ _ _) (abs_nonneg _) (by linarith)
    have d2 : |ramp η (η ^ 2 * y) - ramp η (η ^ 2 * y')| ≤ (η - 1)⁻¹ * (η ^ 2 * |y - y'|) := by
      have h := abs_ramp_sub_le hη (η ^ 2 * y) (η ^ 2 * y')
      rwa [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg η)] at h
    have d3 : |ramp η (y / η) - ramp η (y' / η)| ≤ (η - 1)⁻¹ * (η⁻¹ * |y - y'|) := by
      have h := abs_ramp_sub_le hη (y / η) (y' / η)
      rwa [← sub_div, abs_div, abs_of_pos hη0, div_eq_inv_mul |y - y'|] at h
    have e1 := ramp_nonneg η (η ^ 2 * y')
    have e2 := ramp_le_one η (η ^ 2 * y')
    have e3 := ramp_nonneg η (y / η)
    have e4 := ramp_le_one η (y / η)
    set p := ramp η (η ^ 2 * y)
    set p' := ramp η (η ^ 2 * y')
    set q := ramp η (y / η)
    set q' := ramp η (y' / η)
    have d4 : |p * (1 - q) - p' * (1 - q')| ≤ (η - 1)⁻¹ * ((η ^ 2 + η⁻¹) * |y - y'|) := by
      have h : p * (1 - q) - p' * (1 - q') = (p - p') * (1 - q) - p' * (q - q') := by ring
      rw [h]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 e4), abs_of_nonneg e1]
      have h1 : |p - p'| * (1 - q) ≤ |p - p'| :=
        mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      have h2 : p' * |q - q'| ≤ |q - q'| := mul_le_of_le_one_left (abs_nonneg _) e2
      calc _ ≤ (η - 1)⁻¹ * (η ^ 2 * |y - y'|) + (η - 1)⁻¹ * (η⁻¹ * |y - y'|) := by linarith
        _ = _ := by ring
    have f1 : layerDatum R η y - layerDatum R η y' =
        R * ((etaClip η y ^ 2 - etaClip η y' ^ 2) * (p * (1 - q)) +
          (etaClip η y' ^ 2 - 1) * (p * (1 - q) - p' * (1 - q'))) := by
      simp only [layerDatum, p, p', q, q']
      ring
    rw [f1, abs_mul, abs_of_nonneg hR, constL4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hR
    rw [abs_mul (etaClip η y ^ 2 - _), abs_mul (etaClip η y' ^ 2 - 1), abs_of_nonneg a1]
    have g1 : |etaClip η y ^ 2 - etaClip η y' ^ 2| * (p * (1 - q)) ≤ 2 * η * |y - y'| :=
      (mul_le_of_le_one_right (abs_nonneg _) a2).trans d1
    have g2 : |etaClip η y' ^ 2 - 1| * |p * (1 - q) - p' * (1 - q')| ≤
        (η ^ 2 - 1) * ((η - 1)⁻¹ * ((η ^ 2 + η⁻¹) * |y - y'|)) :=
      mul_le_mul b1 d4 (abs_nonneg _) (by nlinarith)
    have g3 : (η ^ 2 - 1) * ((η - 1)⁻¹ * ((η ^ 2 + η⁻¹) * |y - y'|)) =
        (η + 1) * (η ^ 2 + η⁻¹) * |y - y'| := by
      have : (η ^ 2 - 1) * (η - 1)⁻¹ = η + 1 := by
        rw [show η ^ 2 - 1 = (η + 1) * (η - 1) by ring, mul_assoc, mul_inv_cancel₀ hη1.ne', mul_one]
      rw [← mul_assoc, this]
      ring
    linarith
  eq_left y _ hy := by rw [layerDatum_eq_zero_left hη hy, layerDatum_zero hη]
  eq_right y hy := by
    rw [layerDatum_eq_zero_right hη hy, layerDatum_eq_zero_right hη le_rfl]

end Profile

/-- The layers form a partition of unity, in `[0,∞]`. -/
theorem tsum_ofReal_layerChi_sq {η c s : ℝ} (hη : 1 < η) (hc : 0 < c) (hs : 0 < s) :
    ∑' ℓ : ℤ, ENNReal.ofReal (layerChi η (s / (c * η ^ ℓ))) ^ 2 = 1 := by
  have h1 := hasSum_layerChi_sq hη (div_pos hs hc)
  simp_rw [← ENNReal.ofReal_pow (layerChi_nonneg _ _), ← div_div]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable, h1.tsum_eq,
    ENNReal.ofReal_one]

/-- The sum of the squares of the layers is at most `1`, also where `r = 0`. -/
theorem tsum_ofReal_layerChi_sq_le {η c s : ℝ} (hη : 1 < η) (hc : 0 < c) (hs : 0 ≤ s) :
    ∑' ℓ : ℤ, ENNReal.ofReal (layerChi η (s / (c * η ^ ℓ))) ^ 2 ≤ 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [layerChi_zero hη]
  · exact (tsum_ofReal_layerChi_sq hη hc hs).le

/-! ## Theorem U21 -/

section Layers

variable {r : Pos d → ℝ}

/-- `χ_ℓ = Φ₁(r/(√R₀ η^ℓ))`. -/
def upChi (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : ℝ :=
  layerChi (etaU d) (r x / (√(constR0 d) * etaU d ^ ℓ))

/-- The error of the layer `ℓ`: `η^{2ℓ} (A_ℓ + A'_ℓ)`. -/
def upErr (r : Pos d → ℝ) (ℓ : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (etaU d ^ (2 * ℓ)) *
    (layerGrad (√(constR0 d)) (etaU d) (layerChi (etaU d)) r ℓ +
      layerGrad (√(constR0 d)) (etaU d) (layerDatum (constR0 d) (etaU d)) r ℓ)

/-- `(2L₁² + 4L₄²)/R₀`. -/
def constC21 (d : ℕ) : ℝ :=
  2 * (1 : ℕ) * (π / 2 * ((etaU d + 1) / (etaU d - 1))) ^ 2 / √(constR0 d) ^ 2 +
    2 * (2 : ℕ) * constL4 (constR0 d) (etaU d) ^ 2 / √(constR0 d) ^ 2

/-- **U21, Step 1**: the sum of the errors. -/
theorem tsum_upErr_le (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr2 : MemLp r 2) :
    ∑' ℓ, upErr r ℓ ≤ ENNReal.ofReal (constC21 d) * dirichlet r := by
  have hη := one_lt_etaU hd
  have hR := constR0_pos d
  have hc := Real.sqrt_pos.2 hR
  simp_rw [upErr, mul_add]
  rw [_root_.tsum_add, constC21, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact add_le_add (tsum_layerGrad_le hη (isLayerProfile_layerChi hη) hc hr hr0 hr2)
    (tsum_layerGrad_le hη (isLayerProfile_layerDatum hR.le hη) hc hr hr0 hr2)

theorem measurable_upChi (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (ℓ : ℤ) :
    Measurable (upChi r ℓ) := by
  have hη := one_lt_etaU hd
  have hη0 : 0 < etaU d := by linarith
  exact (isLayerProfile_layerChi hη).measurable_comp (hr.div_const _)
    fun x => div_nonneg (hr0 x) (by positivity)

/-- **U21, Step 2 (one layer)**: Corollary U19 with `K = η^{2ℓ/d}`, `d₀ = Φ₄(y_ℓ)`, `χ = χ_ℓ`. -/
theorem exists_layer_family (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ r : Pos d → ℝ, Measurable r →
    (∀ x, 0 ≤ r x) → MemLp r 2 → dirichlet r ≠ ⊤ → ∀ ℓ : ℤ,
      ∃ (κ : Type) (_ : Countable κ) (ψ : κ → Pos d → ℂ) (ρ : Pos d → ℝ), IsLocalFamily ψ ρ ∧
        MemLp (upChi r ℓ) 2 ∧ (∀ x, upChi r ℓ x ≠ 0 → ρ x = r x ^ 2) ∧
          ∑' i, dirichlet (fun x => (upChi r ℓ x : ℂ) * ψ i x) ≤
            ENNReal.ofReal (tfConst d) * (∫⁻ x, ENNReal.ofReal (upChi r ℓ x) ^ 2 *
              ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / (d : ℝ))) + C * upErr r ℓ := by
  obtain ⟨C, hC⟩ := local_upper_bound_scaled hd
  refine ⟨C, fun r hr hr0 hr2 hD ℓ => ?_⟩
  have hη := one_lt_etaU hd
  have hη0 : 0 < etaU d := by linarith
  have hR := constR0_pos d
  have hc := Real.sqrt_pos.2 hR
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have p1 := isLayerProfile_layerChi hη
  have p4 := isLayerProfile_layerDatum hR.le hη
  have hq : 0 < etaU d ^ ℓ := zpow_pos hη0 ℓ
  have hq2 : 0 < etaU d ^ (2 * ℓ) := zpow_pos hη0 _
  have hy0 : ∀ x, 0 ≤ r x / (√(constR0 d) * etaU d ^ ℓ) := fun x =>
    div_nonneg (hr0 x) (by positivity)
  -- the errors are finite
  have hfin : upErr r ℓ ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)
    ((_root_.le_tsum (upErr r) ℓ).trans (tsum_upErr_le hd hr hr0 hr2))
  have hfin2 : layerGrad (√(constR0 d)) (etaU d) (layerChi (etaU d)) r ℓ +
      layerGrad (√(constR0 d)) (etaU d) (layerDatum (constR0 d) (etaU d)) r ℓ ≠ ⊤ := fun h =>
    hfin (by rw [upErr, h, ENNReal.mul_top (by simpa using hq2)])
  rw [ENNReal.add_ne_top] at hfin2
  have hχ : IsCutoff (upChi r ℓ)
      (layerGrad (√(constR0 d)) (etaU d) (layerChi (etaU d)) r ℓ) :=
    { measurable := measurable_upChi hd hr hr0 ℓ
      nonneg := fun x => layerChi_nonneg _ _
      le_one := fun x => layerChi_le_one _ _
      memLp := by
        have h := p1.memLp_layer hη hc hr hr0 hr2 ℓ
        simp only [layerChi_zero hη, sub_zero] at h
        exact h
      gradConst := isGradConst_layer _ _ _ _ _
      ne_top := hfin2.1 }
  have hdat : IsDatum
      (fun x => layerDatum (constR0 d) (etaU d) (r x / (√(constR0 d) * etaU d ^ ℓ)))
      (layerGrad (√(constR0 d)) (etaU d) (layerDatum (constR0 d) (etaU d)) r ℓ) :=
    { measurable := p4.measurable_comp (hr.div_const _) hy0
      memLp := by
        have h := p4.memLp_layer hη hc hr hr0 hr2 ℓ
        simpa only [layerDatum_zero hη, sub_zero] using h
      abs_le := fun x => (abs_layerDatum_le hR.le hη _).trans_eq (constR0_mul_etaU hd)
      gradConst := isGradConst_layer _ _ _ _ _
      ne_top := hfin2.2 }
  have hK : 0 < (etaU d ^ (2 * ℓ)) ^ (1 / d : ℝ) := Real.rpow_pos_of_pos hq2 _
  have hKd : ((etaU d ^ (2 * ℓ)) ^ (1 / d : ℝ)) ^ d = etaU d ^ (2 * ℓ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq2.le, one_div_mul_cancel hd'.ne', Real.rpow_one]
  obtain ⟨κ, hκ, ψ, h1, h2⟩ := hC _ _ hdat _ hK
  rw [hKd] at h1 h2
  have h3 : ∀ x, upChi r ℓ x ≠ 0 → etaU d ^ (2 * ℓ) * (constR0 d +
      layerDatum (constR0 d) (etaU d) (r x / (√(constR0 d) * etaU d ^ ℓ))) = r x ^ 2 := by
    intro x hx
    obtain ⟨g1, g2⟩ := layerChi_ne_zero hη hx
    rw [layerDatum_eq hη g1.le g2.le, div_pow, mul_pow, Real.sq_sqrt hR.le, two_mul,
      zpow_add₀ hη0.ne']
    field_simp
    ring
  refine ⟨κ, hκ, ψ, _, h1, hχ.memLp, h3, (h2 _ _ hχ).trans (le_of_eq ?_)⟩
  congr 2
  refine lintegral_congr fun x => ?_
  by_cases hx : upChi r ℓ x = 0
  · simp [hx]
  · rw [h3 x hx]

/-- **Theorem U21 (scalar upper bound).** -/
theorem scalar_upper_bound (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ r : Pos d → ℝ, Measurable r →
    (∀ x, 0 ≤ r x) → MemLp r 2 → dirichlet r ≠ ⊤ →
      ∃ (ι : Type) (_ : Countable ι) (g : ι → Lp ℂ 2 (volume : Measure (Pos d))), IsBessel g ∧
        (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2)) ∧
          ∑' j, dirichlet (g j : Pos d → ℂ) ≤ ENNReal.ofReal (tfConst d) *
            (∫⁻ x, ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / (d : ℝ))) + C * dirichlet r := by
  obtain ⟨C, hC⟩ := exists_layer_family hd
  refine ⟨C * (constC21 d).toNNReal, fun r hr hr0 hr2 hD => ?_⟩
  have hη := one_lt_etaU hd
  have hc := Real.sqrt_pos.2 (constR0_pos d)
  choose κ hκ ψ ρ h1 h2 h3 h4 using hC r hr hr0 hr2 hD
  have hχm := measurable_upChi hd hr hr0
  have hχ0 : ∀ ℓ x, 0 ≤ upChi r ℓ x := fun ℓ x => layerChi_nonneg _ _
  have hχ1 : ∀ ℓ x, upChi r ℓ x ≤ 1 := fun ℓ x => layerChi_le_one _ _
  have hχe : ∀ ℓ x, ‖(upChi r ℓ x : ℂ)‖ₑ = ENNReal.ofReal (upChi r ℓ x) := fun ℓ x => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 ℓ x)]
  have hmem : ∀ ℓ i, MemLp (fun x => (upChi r ℓ x : ℂ) * ψ ℓ i x) 2 := fun ℓ i =>
    (h1 ℓ).memLp_mul (h2 ℓ) i
  have hsum : ∀ x, ∑' ℓ, ENNReal.ofReal (upChi r ℓ x) ^ 2 ≤ 1 := fun x =>
    tsum_ofReal_layerChi_sq_le hη hc (hr0 x)
  let g : (Σ ℓ, κ ℓ) → Lp ℂ 2 (volume : Measure (Pos d)) := fun p => (hmem p.1 p.2).toLp
  have hg : ∀ p, g p =ᵐ[volume] fun x => (upChi r p.1 x : ℂ) * ψ p.1 p.2 x := fun p =>
    (hmem p.1 p.2).coeFn_toLp
  refine ⟨Σ ℓ, κ ℓ, inferInstance, g, fun f => ?_, ?_, ?_⟩
  · -- Bessel's inequality
    have e1 : ∀ p, ⟪g p, f⟫_ℂ = ∫ x, conj (ψ p.1 p.2 x) * ((upChi r p.1 x : ℂ) * f x) := by
      intro p
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg p] with x hx
      rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have e2 : ∀ ℓ, ∑' i, ‖⟪g ⟨ℓ, i⟩, f⟫_ℂ‖ₑ ^ 2 ≤
        ∫⁻ x, ENNReal.ofReal (upChi r ℓ x) ^ 2 * ‖f x‖ₑ ^ 2 := fun ℓ => by
      have a1 : MemLp (fun x => (upChi r ℓ x : ℂ)) 2 := (h2 ℓ).ofReal
      have a2 : MemLp (fun x => (upChi r ℓ x : ℂ) * f x) 2 := by
        refine MemLp.of_le_mul (c := 1) (Lp.memLp f) (a1.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 ℓ x)]
        exact mul_le_mul_of_nonneg_right (hχ1 ℓ x) (norm_nonneg _)
      have a4 : Integrable fun x => (upChi r ℓ x : ℂ) * f x := a1.integrable_mul (Lp.memLp f)
      have a3 := (h1 ℓ).bessel _ a4 a2
      refine le_trans (le_of_eq (tsum_congr fun i => by rw [e1])) (a3.trans (le_of_eq ?_))
      simp_rw [eNorm_mul, mul_pow, hχe]
    have e3 : ∀ ℓ, AEMeasurable fun x => ENNReal.ofReal (upChi r ℓ x) ^ 2 * ‖f x‖ₑ ^ 2 :=
      fun ℓ => ((hχm ℓ).ennreal_ofReal.pow_const 2).aemeasurable.mul
        ((Lp.aestronglyMeasurable f).eNorm.pow_const 2)
    rw [_root_.tsum_sigma']
    refine (_root_.tsum_le_tsum e2).trans ?_
    rw [← lintegral_tsum e3, lp_enorm_sq]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (hsum x)
  · -- the density
    filter_upwards [ae_all_iff.2 hg, ae_all_iff.2 fun ℓ => (h1 ℓ).density] with x a1 a2
    simp_rw [a1]
    rw [_root_.tsum_sigma']
    have e1 : ∀ ℓ, ∑' i, ‖(upChi r ℓ x : ℂ) * ψ ℓ i x‖ₑ ^ 2 =
        ENNReal.ofReal (upChi r ℓ x) ^ 2 * ENNReal.ofReal (r x ^ 2) := fun ℓ => by
      simp_rw [eNorm_mul, mul_pow, ENNReal.tsum_mul_left, hχe]
      by_cases hx : upChi r ℓ x = 0
      · simp [hx]
      · rw [a2, h3 ℓ x hx]
    simp_rw [e1]
    rw [ENNReal.tsum_mul_right]
    rcases (hr0 x).eq_or_lt with h | h
    · simp [← h]
    · have e2 : ∑' ℓ, ENNReal.ofReal (upChi r ℓ x) ^ 2 = 1 := tsum_ofReal_layerChi_sq hη hc h
      rw [e2, one_mul]
  · -- the energy
    have e1 : ∀ p, dirichlet (g p : Pos d → ℂ) =
        dirichlet fun x => (upChi r p.1 x : ℂ) * ψ p.1 p.2 x := fun p => dirichlet_congr (hg p)
    simp_rw [e1]
    rw [_root_.tsum_sigma']
    refine (_root_.tsum_le_tsum h4).trans ?_
    rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have e3 : ∀ ℓ, AEMeasurable fun x => ENNReal.ofReal (upChi r ℓ x) ^ 2 *
        ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / (d : ℝ)) := fun ℓ =>
      (((hχm ℓ).ennreal_ofReal.pow_const 2).mul
        ((hr.pow_const 2).ennreal_ofReal.pow_const _)).aemeasurable
    refine add_le_add (mul_le_mul_right ?_ _) ?_
    · rw [← lintegral_tsum e3]
      refine lintegral_mono fun x => ?_
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left' (hsum x)
    · rw [ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (tsum_upErr_le hd hr hr0 hr2) _

end Layers

/-! ## Theorem U22 -/

/-- **The scalar upper bound for densities `ρ` with `√ρ ∈ H¹`**, from the bound for Borel functions
`r = √ρ`. -/
theorem scalarUpperBound (hd : 1 ≤ d) : ScalarUpperBound d := by
  obtain ⟨C, hC⟩ := scalar_upper_bound hd
  refine ⟨C, fun ρ hρ => ?_⟩
  obtain ⟨G, hG⟩ := hρ.sqrt_memH1
  have hm := hG.memLp.aestronglyMeasurable.aemeasurable
  let r : Pos d → ℝ := fun x => max (hm.mk _ x) 0
  have hr : (fun x => √(ρ x)) =ᵐ[volume] r := by
    filter_upwards [hm.ae_eq_mk] with x hx
    change _ = max _ 0
    rw [← hx, max_eq_left (Real.sqrt_nonneg _)]
  have hr2 : ρ =ᵐ[volume] fun x => r x ^ 2 := by
    filter_upwards [hr, hρ.nonneg] with x h1 h2
    rw [← h1, Real.sq_sqrt h2]
  have h1 : gradCost ρ = dirichlet r := dirichlet_congr hr
  obtain ⟨ι, hι, g, g1, g2, g3⟩ := hC r (hm.measurable_mk.max measurable_const)
    (fun x => le_max_right _ _) (hG.memLp.ae_eq hr) (h1 ▸ hρ.gradCost_lt_top.ne)
  refine ⟨ι, hι, g, g1, ?_, ?_⟩
  · filter_upwards [g2, hr2] with x h2 h3
    rw [h2, h3]
  · rw [bulk_congr hr2, bulk_one, h1]
    exact g3

/-- **Theorem U22: the upper bound.**  For `d ≥ 2` there is `C`, depending on `d` only, such that
every density `ρ` with `√ρ ∈ H¹(ℝ^d)` is the density of an operator `0 ≤ γ ≤ 1` on `L²(ℝ^d; ℂ^q)`
with `Tr (-Δ) γ ≤ c_TF q^{-2/d} ∫ ρ^{1+2/d} + C ∫ |∇√ρ|²`. -/
theorem upperHeadline : UpperHeadline := fun _ hd =>
  UpperBound.of_scalar (scalarUpperBound (le_trans one_le_two hd))

end Kinetic

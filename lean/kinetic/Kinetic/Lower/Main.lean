/-
Kinetic energy at prescribed density: the lower bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Lower.Local
public import Kinetic.Core.Layers

/-!
# The lower bound (`notes/proof/LOWER.md`, Lemma 22, Theorem 23, Theorem 24)

Let `r ≥ 0` be a Borel function in `L²` and `(g_j)` a Bessel family with `∑ |g_j|² = r²`.  With
`η = layerEta d`, `r_* = layerR d` and `y_ℓ = r/(r_* η^ℓ)`, `ℓ ∈ ℤ`, put `χ_ℓ = Φ₁(y_ℓ)`,
`u_ℓ = Φ₂(y_ℓ)`, `F_ℓ = χ_ℓ² r²`, `K_ℓ = layerK d ℓ = η^{2ℓ/d}`.

* `tsum_dirichlet_layers_le` is Lemma 22 (localisation of the kinetic energy).
* `layer_identity`: `K_ℓ² (Λ² + Λ u_ℓ) = (r²/|B₁|)^{2/d}` where `χ_ℓ ≠ 0`.
* `one_layer` is Step 1 of Theorem 23: Corollary 17 for the layer `ℓ`.
* `scalar_lower_bound` is Theorem 23, with the constant `constC23 d`.
* `lowerHeadline : LowerHeadline` is Theorem 24.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-! ## Lemma 22: localisation of the kinetic energy -/

/-- Lemma 22, (8.1) for one pair of complex numbers: if `∑ α_ℓ² = ∑ β_ℓ² = 1`, then
`∑_ℓ |α_ℓ a - β_ℓ b|² ≤ |a - b|² + |a| |b| ∑_ℓ |α_ℓ - β_ℓ|²`. -/
theorem tsum_layer_pair_le {κ : Type*} {α β : κ → ℝ} (hα : HasSum (fun ℓ => α ℓ ^ 2) 1)
    (hβ : HasSum (fun ℓ => β ℓ ^ 2) 1) (a b : ℂ) :
    ∑' ℓ, ‖(α ℓ : ℂ) * a - (β ℓ : ℂ) * b‖ₑ ^ 2 ≤
      ‖a - b‖ₑ ^ 2 + ‖a‖ₑ * ‖b‖ₑ * ∑' ℓ, ‖α ℓ - β ℓ‖ₑ ^ 2 := by
  have h1 : Summable fun ℓ => α ℓ * β ℓ := by
    refine Summable.of_norm_bounded (hα.summable.add hβ.summable) fun ℓ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|α ℓ| - |β ℓ|), sq_abs (α ℓ), sq_abs (β ℓ), abs_nonneg (α ℓ),
      abs_nonneg (β ℓ)]
  set T := ∑' ℓ, α ℓ * β ℓ with hT
  have h2 : HasSum (fun ℓ => (α ℓ - β ℓ) ^ 2) (2 - 2 * T) := by
    have h3 := (hα.add hβ).sub (h1.hasSum.mul_left 2)
    rw [one_add_one_eq_two] at h3
    exact h3.congr_fun fun ℓ => by ring
  have h4 : ∀ x y : ℝ, ‖(x : ℂ) * a - (y : ℂ) * b‖ ^ 2 =
      x ^ 2 * ‖a‖ ^ 2 + y ^ 2 * ‖b‖ ^ 2 - 2 * (⟪a, b⟫_ℂ).re * (x * y) := fun x y => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, RCLike.inner_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h5 : HasSum (fun ℓ => ‖(α ℓ : ℂ) * a - (β ℓ : ℂ) * b‖ ^ 2)
      (‖a - b‖ ^ 2 + (⟪a, b⟫_ℂ).re * (2 - 2 * T)) := by
    have h6 := ((hα.mul_right (‖a‖ ^ 2)).add (hβ.mul_right (‖b‖ ^ 2))).sub
      (h1.hasSum.mul_left (2 * (⟪a, b⟫_ℂ).re))
    have h7 := h4 1 1
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h7
    rw [h7]
    convert h6 using 1
    · funext ℓ
      rw [h4]
    · ring
  have e1 : ∑' ℓ, ‖(α ℓ : ℂ) * a - (β ℓ : ℂ) * b‖ₑ ^ 2 =
      ENNReal.ofReal (‖a - b‖ ^ 2 + (⟪a, b⟫_ℂ).re * (2 - 2 * T)) := by
    rw [← h5.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h5.summable]
    exact tsum_congr fun ℓ => (ofReal_norm_sq _).symm
  have e2 : ∑' ℓ, ‖α ℓ - β ℓ‖ₑ ^ 2 = ENNReal.ofReal (2 - 2 * T) := by
    rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h2.summable]
    exact tsum_congr fun ℓ => by rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs]
  have h8 : 0 ≤ 2 - 2 * T := h2.nonneg fun _ => sq_nonneg _
  rw [e1, e2, ← ofReal_norm_sq, ← ofReal_norm a, ← ofReal_norm b,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- `∑ |a_j| |b_j| ≤ R S` if `∑ |a_j|² = R²`, `∑ |b_j|² = S²` and `R, S > 0`. -/
theorem tsum_enorm_mul_le {ι : Type*} {a b : ι → ℂ} {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (ha : ∑' j, ‖a j‖ₑ ^ 2 = ENNReal.ofReal (R ^ 2))
    (hb : ∑' j, ‖b j‖ₑ ^ 2 = ENNReal.ofReal (S ^ 2)) :
    ∑' j, ‖a j‖ₑ * ‖b j‖ₑ ≤ ENNReal.ofReal (R * S) := by
  have h1 : ∀ j, ‖a j‖ₑ * ‖b j‖ₑ ≤ ENNReal.ofReal (S / (2 * R)) * ‖a j‖ₑ ^ 2 +
      ENNReal.ofReal (R / (2 * S)) * ‖b j‖ₑ ^ 2 := fun j => by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : S / (2 * R) * ‖a j‖ ^ 2 + R / (2 * S) * ‖b j‖ ^ 2 - ‖a j‖ * ‖b j‖ =
        (S * ‖a j‖ - R * ‖b j‖) ^ 2 / (2 * R * S) := by
      field_simp
      ring
    have h3 : 0 ≤ (S * ‖a j‖ - R * ‖b j‖) ^ 2 / (2 * R * S) := by positivity
    linarith
  refine (_root_.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ha, hb,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- The constant `2 L₁² η²` of Lemma 22. -/
def constC22 (η : ℝ) : ℝ :=
  2 * (1 : ℕ) * (Real.pi / 2 * ((η + 1) / (η - 1))) ^ 2 * η ^ (2 * 1)

/-- `∑_ℓ |χ_ℓ b|² ≤ |b|²`. -/
theorem tsum_layerChi_mul_le {η c : ℝ} (hη : 1 < η) (hc : 0 < c) {S : ℝ} (hS : 0 ≤ S) (b : ℂ) :
    ∑' ℓ : ℤ, ‖(layerChi η (S / (c * η ^ ℓ)) : ℂ) * b‖ₑ ^ 2 ≤ ‖b‖ₑ ^ 2 := by
  simp_rw [eNorm_mul, mul_pow, ENNReal.tsum_mul_right]
  refine mul_le_of_le_one_left' ?_
  rcases hS.eq_or_lt with rfl | hS
  · simp [layerChi_zero hη]
  · have h1 := hasSum_layerChi_sq hη (div_pos hS hc)
    have h2 : ∑' ℓ : ℤ, ‖(layerChi η (S / (c * η ^ ℓ)) : ℂ)‖ₑ ^ 2 =
        ENNReal.ofReal (∑' ℓ : ℤ, layerChi η (S / c / η ^ ℓ) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable]
      refine tsum_congr fun ℓ => ?_
      rw [← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_div]
    rw [h2, h1.tsum_eq, ENNReal.ofReal_one]

/-- Lemma 22, the pointwise inequality. -/
theorem tsum_layer_sub_le {ι : Type*} {η c : ℝ} (hη : 1 < η) (hc : 0 < c) {a b : ι → ℂ}
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (ha : ∑' j, ‖a j‖ₑ ^ 2 = ENNReal.ofReal (R ^ 2))
    (hb : ∑' j, ‖b j‖ₑ ^ 2 = ENNReal.ofReal (S ^ 2)) :
    ∑' p : ℤ × ι, ‖(layerChi η (R / (c * η ^ p.1)) : ℂ) * a p.2 -
        (layerChi η (S / (c * η ^ p.1)) : ℂ) * b p.2‖ₑ ^ 2 ≤
      ∑' j, ‖a j - b j‖ₑ ^ 2 + ENNReal.ofReal (constC22 η) * ‖R - S‖ₑ ^ 2 := by
  have h0 : ∀ {e : ι → ℂ}, ∑' j, ‖e j‖ₑ ^ 2 = ENNReal.ofReal ((0 : ℝ) ^ 2) → ∀ j, e j = 0 := by
    intro e he j
    rw [zero_pow two_ne_zero, ENNReal.ofReal_zero, tsum_eq_zero_iff] at he
    exact eNorm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (he j))
  rw [_root_.tsum_prod', _root_.tsum_comm]
  rcases hR.eq_or_lt with rfl | hR
  · refine le_trans (_root_.tsum_le_tsum fun j => ?_) le_self_add
    simp only [h0 ha j, mul_zero, zero_sub, eNorm_neg]
    exact tsum_layerChi_mul_le hη hc hS (b j)
  rcases hS.eq_or_lt with rfl | hS
  · refine le_trans (_root_.tsum_le_tsum fun j => ?_) le_self_add
    simp only [h0 hb j, mul_zero, sub_zero]
    exact tsum_layerChi_mul_le hη hc hR.le (a j)
  have hα := hasSum_layerChi_sq hη (div_pos hR hc)
  have hβ := hasSum_layerChi_sq hη (div_pos hS hc)
  simp only [div_div] at hα hβ
  refine (_root_.tsum_le_tsum fun j => tsum_layer_pair_le hα hβ (a j) (b j)).trans ?_
  rw [_root_.tsum_add, ENNReal.tsum_mul_right]
  refine add_le_add le_rfl ((mul_le_mul_left (tsum_enorm_mul_le hR hS ha hb) _).trans ?_)
  exact (isLayerProfile_layerChi hη).tsum_mul_le hη hc hR.le hS.le


/-- **Lemma 22 (localisation of the kinetic energy).** -/
theorem tsum_dirichlet_layers_le {η c : ℝ} (hη : 1 < η) (hc : 0 < c) {r : Pos d → ℝ}
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) {g : ℕ → Lp ℂ 2 (volume : Measure (Pos d))}
    (hg : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2))
    {f : ℤ → ℕ → Lp ℂ 2 (volume : Measure (Pos d))}
    (hf : ∀ ℓ j, f ℓ j =ᵐ[volume] fun x => (layerChi η (r x / (c * η ^ ℓ)) : ℂ) * g j x) :
    ∑' ℓ, ∑' j, dirichlet (f ℓ j : Pos d → ℂ) ≤
      ∑' j, dirichlet (g j : Pos d → ℂ) + ENNReal.ofReal (constC22 η) * dirichlet r := by
  set v : ℤ × ℕ → Pos d → ℂ := fun p => f p.1 p.2 with hv
  set P : Pos d → Prop := fun x =>
    (∀ ℓ j, f ℓ j x = (layerChi η (r x / (c * η ^ ℓ)) : ℂ) * g j x) ∧
      ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2) with hP
  have hPa : ∀ᵐ x, P x := (ae_all_iff.2 fun ℓ => ae_all_iff.2 (hf ℓ)).and hg
  have h0 : ∀ x y, P x → P y → ∑' p, ‖v p x - v p y‖ₑ ^ 2 ≤
      ∑' j, ‖g j x - g j y‖ₑ ^ 2 + ENNReal.ofReal (constC22 η) * ‖r x - r y‖ₑ ^ 2 := by
    intro x y hx hy
    have h2 := tsum_layer_sub_le (a := fun j => g j x) (b := fun j => g j y) hη hc (hr0 x) (hr0 y)
      hx.2 hy.2
    refine le_of_eq_of_le (tsum_congr fun p => ?_) h2
    simp only [hv]
    rw [hx.1, hy.1]
  have h1 := tsum_dirichlet_le (v := v) (w := fun j => (g j : Pos d → ℂ)) hPa
    (fun p => Lp.memLp _) (fun j => Lp.aestronglyMeasurable _) hr.aestronglyMeasurable h0
  rwa [_root_.tsum_prod'] at h1

/-! ## The parameters of the layers -/

/-- `η = (1 + b/Λ)^{d/4}`. -/
def layerEta (d : ℕ) : ℝ := (1 + potB d / fermiLam d) ^ (d / 4 : ℝ)

/-- `r_* = (|B₁| Λ^d)^{1/2}`. -/
def layerR (d : ℕ) : ℝ := √(volume.real (Metric.ball (0 : Pos d) 1) * fermiLam d ^ d)

/-- `K_ℓ = η^{2ℓ/d}`. -/
def layerK (d : ℕ) (ℓ : ℤ) : ℝ := (layerEta d ^ (2 * ℓ)) ^ (1 / d : ℝ)

theorem one_lt_layerEta (hd : 1 ≤ d) : 1 < layerEta d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < potB d / fermiLam d := div_pos (potB_pos d) (fermiLam_pos d)
  exact Real.one_lt_rpow (by linarith) (by positivity)

theorem layerEta_rpow (hd : 1 ≤ d) : fermiLam d * (layerEta d ^ (4 / d : ℝ) - 1) = potB d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hΛ := fermiLam_pos d
  have h1 : 0 < potB d / fermiLam d := div_pos (potB_pos d) hΛ
  rw [layerEta, ← Real.rpow_mul (by linarith), show (d / 4 : ℝ) * (4 / d) = 1 by field_simp,
    Real.rpow_one]
  field_simp
  ring

theorem layerR_pos (d : ℕ) : 0 < layerR d :=
  Real.sqrt_pos.2 (mul_pos (ball_pos d) (pow_pos (fermiLam_pos d) d))

theorem layerR_sq (d : ℕ) :
    layerR d ^ 2 = volume.real (Metric.ball (0 : Pos d) 1) * fermiLam d ^ d :=
  Real.sq_sqrt (mul_pos (ball_pos d) (pow_pos (fermiLam_pos d) d)).le

theorem layerK_pos (hd : 1 ≤ d) (ℓ : ℤ) : 0 < layerK d ℓ :=
  Real.rpow_pos_of_pos (zpow_pos (by linarith [one_lt_layerEta hd]) _) _

theorem layerK_pow (hd : 1 ≤ d) (ℓ : ℤ) : layerK d ℓ ^ d = layerEta d ^ (2 * ℓ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < layerEta d ^ (2 * ℓ) := zpow_pos (by linarith [one_lt_layerEta hd]) _
  rw [layerK, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hd'.ne', Real.rpow_one]

/-- The local Fermi energy `μ = (ρ/|B₁|)^{2/d}`. -/
def fermiMu (d : ℕ) (ρ : ℝ) : ℝ := (ρ / volume.real (Metric.ball (0 : Pos d) 1)) ^ (2 / d : ℝ)

/-- **On the layer `ℓ` the potential is exactly the local Fermi energy.** -/
theorem layer_identity (hd : 1 ≤ d) {s : ℝ} (ℓ : ℤ)
    (h : layerChi (layerEta d) (s / (layerR d * layerEta d ^ ℓ)) ≠ 0) :
    layerK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d *
      layerPot (fermiLam d) d (layerEta d) (s / (layerR d * layerEta d ^ ℓ))) =
        fermiMu d (s ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hη := one_lt_layerEta hd
  have hη0 : 0 < layerEta d := by linarith
  have hΛ := fermiLam_pos d
  have hR := layerR_pos d
  have hv := ball_pos d
  have hR2 := layerR_sq d
  obtain ⟨h1, h2⟩ := layerChi_ne_zero hη h
  set η := layerEta d with hηd
  set v := volume.real (Metric.ball (0 : Pos d) 1) with hvd
  have hq : 0 < η ^ ℓ := zpow_pos hη0 ℓ
  set y := s / (layerR d * η ^ ℓ) with hy
  have hy0 : 0 < y := (inv_pos.2 hη0).trans h1
  have hs : s = y * (layerR d * η ^ ℓ) := by
    rw [hy, div_mul_cancel₀ _ (by positivity)]
  have e1 : s ^ 2 / v = y ^ 2 * fermiLam d ^ d * η ^ (2 * ℓ) := by
    rw [hs, mul_pow, mul_pow, hR2, two_mul, zpow_add₀ hη0.ne']
    field_simp
  have e2 : layerK d ℓ ^ 2 = (η ^ (2 * ℓ)) ^ (2 / d : ℝ) := by
    rw [layerK, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have e3 : (fermiLam d ^ d) ^ (2 / d : ℝ) = fermiLam d ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le, mul_div_cancel₀ _ hd'.ne']
    exact Real.rpow_natCast _ 2
  have e4 : (y ^ 2) ^ (2 / d : ℝ) = y ^ (4 / d : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    congr 1
    push_cast
    ring
  rw [layerPot, etaClip_eq_self h1.le h2.le, fermiMu, ← hvd, e1, Real.mul_rpow (by positivity)
    (by positivity), Real.mul_rpow (by positivity) (by positivity), e2, e3, e4]
  ring


/-- `K₀ = d/(d+2) |B₁|^{-2/d}`, so that `tfConst d = (2π)² K₀`. -/
def constK0 (d : ℕ) : ℝ :=
  d / (d + 2) * volume.real (Metric.ball (0 : Pos d) 1) ^ (-(2 / d) : ℝ)

theorem constK0_nonneg (d : ℕ) : 0 ≤ constK0 d := by
  have := ball_pos d
  unfold constK0
  positivity

theorem tfConst_eq_constK0 (d : ℕ) : tfConst d = (2 * Real.pi) ^ 2 * constK0 d := by
  rw [tfConst, constK0]
  ring

/-- (1.2): `μ ρ = K₀ ρ^{1+2/d} + 𝓛(μ)` for `μ = (ρ/|B₁|)^{2/d}`. -/
theorem fermiMu_mul (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fermiMu d ρ * ρ = constK0 d * ρ ^ (1 + 2 / d : ℝ) + cLag d (fermiMu d ρ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv := ball_pos d
  rcases hρ.eq_or_lt with rfl | hρ
  · have h1 : (2 / d : ℝ) ≠ 0 := by positivity
    have h2 : (1 + 2 / d : ℝ) ≠ 0 := by positivity
    have h3 : (1 + d / 2 : ℝ) ≠ 0 := by positivity
    simp [fermiMu, cLag, Real.zero_rpow h1, Real.zero_rpow h2, Real.zero_rpow h3]
  set v := volume.real (Metric.ball (0 : Pos d) 1) with hvd
  have h1 : 0 < ρ / v := div_pos hρ hv
  have e1 : fermiMu d ρ ^ (1 + d / 2 : ℝ) = fermiMu d ρ * (ρ / v) := by
    have h2 : 0 < fermiMu d ρ := Real.rpow_pos_of_pos h1 _
    rw [Real.rpow_add h2, Real.rpow_one]
    congr 1
    rw [fermiMu, ← hvd, ← Real.rpow_mul h1.le, show (2 / d : ℝ) * (d / 2) = 1 by field_simp,
      Real.rpow_one]
  have e2 : fermiMu d ρ = ρ ^ (2 / d : ℝ) * v ^ (-(2 / d) : ℝ) := by
    rw [fermiMu, ← hvd, Real.div_rpow hρ.le hv.le, Real.rpow_neg hv.le, div_eq_mul_inv]
  rw [cLag, e1, constK0, ← hvd, Real.rpow_add hρ, Real.rpow_one, e2]
  field_simp


/-! ## Theorem 23 -/

/-- The three Lipschitz constants. -/
def layerL1 (d : ℕ) : ℝ := Real.pi / 2 * ((layerEta d + 1) / (layerEta d - 1))

@[inherit_doc layerL1]
def layerL2 (d : ℕ) : ℝ := 4 * fermiLam d / d * layerEta d ^ 3

@[inherit_doc layerL1]
def layerL3 (d : ℕ) : ℝ := 2 * (Real.pi / 2 * ((layerEta d + 1) / (layerEta d - 1))) *
  layerEta d ^ 2 + 2 * layerEta d

/-- The error of the layer `ℓ`: `C₁₆ η^{2ℓ} (A_{1,ℓ} + A_{2,ℓ} + r_*⁴ A_{3,ℓ})`. -/
def layerErr (r : Pos d → ℝ) (ℓ : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (constC16 d) * (ENNReal.ofReal (layerEta d ^ (2 * ℓ)) *
      layerGrad (layerR d) (layerEta d) (layerChi (layerEta d)) r ℓ +
    ENNReal.ofReal (layerEta d ^ (2 * ℓ)) *
      layerGrad (layerR d) (layerEta d) (layerPot (fermiLam d) d (layerEta d)) r ℓ +
    ENNReal.ofReal (layerR d ^ 4) * (ENNReal.ofReal (layerEta d ^ (2 * ℓ)) *
      layerGrad (layerR d) (layerEta d) (layerDens (layerEta d)) r ℓ))

/-- **Theorem 23, Step 1 (one layer).** -/
theorem one_layer (hd : 1 ≤ d) {r : Pos d → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr2 : MemLp r 2 volume) {g : ℕ → Lp ℂ 2 (volume : Measure (Pos d))} (hg : IsBessel g)
    (hgr : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2)) (ℓ : ℤ)
    {f : ℕ → Lp ℂ 2 (volume : Measure (Pos d))}
    (hf : ∀ j, f j =ᵐ[volume] fun x =>
      (layerChi (layerEta d) (r x / (layerR d * layerEta d ^ ℓ)) : ℂ) * g j x) :
    ENNReal.ofReal (constK0 d) * ∫⁻ x,
        ENNReal.ofReal (layerChi (layerEta d) (r x / (layerR d * layerEta d ^ ℓ)) ^ 2) *
          ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) ≤
      ∑' j, kinForm (f j) + layerErr r ℓ := by
  have hη := one_lt_layerEta hd
  have hη0 : 0 < layerEta d := by linarith
  have hΛ := fermiLam_pos d
  have hb := potB_pos d
  have hR := layerR_pos d
  have hK := layerK_pos hd ℓ
  have hKd := layerK_pow hd ℓ
  set η := layerEta d with hηd
  set c := layerR d with hcd
  have hq : 0 < η ^ ℓ := zpow_pos hη0 ℓ
  have hcq : 0 < c * η ^ ℓ := mul_pos hR hq
  have p1 := isLayerProfile_layerChi hη
  have p2 := isLayerProfile_layerPot hΛ hη hd
  set χ : Pos d → ℝ := fun x => layerChi η (r x / (c * η ^ ℓ)) with hχ
  set u : Pos d → ℝ := fun x => layerPot (fermiLam d) d η (r x / (c * η ^ ℓ)) with hu
  have hy0 : ∀ x, 0 ≤ r x / (c * η ^ ℓ) := fun x => div_nonneg (hr0 x) hcq.le
  have hχm : Measurable χ := p1.measurable_comp (hr.div_const _) hy0
  have hum : Measurable u := p2.measurable_comp (hr.div_const _) hy0
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => layerChi_nonneg _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => layerChi_le_one _ _
  have hub : ∀ x, |u x| ≤ potB d := fun x => abs_layerPot_le hΛ hη d (layerEta_rpow hd).le _
  have h : IsLocalData χ u (layerGrad c η (layerChi η) r ℓ)
      (layerGrad c η (layerPot (fermiLam d) d η) r ℓ) g f :=
    { measurable_chi := hχm
      chi_nonneg := hχ0
      chi_le_one := hχ1
      memLp_chi := by
        have h1 := p1.memLp_layer hη hR hr hr0 hr2 ℓ
        simpa only [layerChi_zero hη, sub_zero] using h1
      measurable_pot := hum
      abs_pot_le := hub
      gradConst_chi := isGradConst_layer _ _ _ _ _
      gradConst_pot := isGradConst_layer _ _ _ _ _
      isBessel := hg
      ae_eq := hf }
  set F : Pos d → ℝ := fun x => χ x ^ 2 * r x ^ 2 with hF
  have hr2i : Integrable fun x => r x ^ 2 := hr2.integrable_sq
  have hFm : Measurable F := (hχm.pow_const 2).mul (hr.pow_const 2)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have hFi : Integrable F := hr2i.mono' hFm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 x) (hχ1 x)))
  have hFd : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x) := by
    filter_upwards [ae_all_iff.2 hf, hgr] with x a1 a2
    simp_rw [a1, eNorm_mul, mul_pow, ENNReal.tsum_mul_left]
    rw [a2, ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hAF : IsGradConst F (ENNReal.ofReal (((c * η ^ ℓ) ^ 2) ^ 2) *
      layerGrad c η (layerDens η) r ℓ) := by
    have h1 := (isGradConst_layer c η (layerDens η) r ℓ).const_mul ((c * η ^ ℓ) ^ 2)
    have e : (fun x => (c * η ^ ℓ) ^ 2 * layerDens η (r x / (c * η ^ ℓ))) = F := by
      funext x
      simp only [hF, hχ, layerDens]
      field_simp
    rwa [e] at h1
  have main := local_lower_bound_scaled h hFm hF0 hFi hFd hAF hK
  -- the pointwise identities
  set μ : Pos d → ℝ := fun x => fermiMu d (r x ^ 2) with hμ
  have hv := ball_pos d
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => Real.rpow_nonneg (by positivity) _
  have hμm : Measurable μ := ((hr.pow_const 2).div_const _).pow_const _
  have hLm : Measurable fun x => cLag d (μ x) := (hμm.pow_const _).const_mul _
  have hL0 : ∀ x, 0 ≤ cLag d (μ x) := fun x => by
    have := Real.rpow_nonneg (hμ0 x) (1 + d / 2 : ℝ)
    unfold cLag
    positivity
  have hK0 := constK0_nonneg d
  have hid : ∀ x, χ x ≠ 0 →
      layerK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) = μ x := fun x hx =>
    layer_identity hd ℓ hx
  set X : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (constK0 d) *
    (ENNReal.ofReal (χ x ^ 2) * ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ)) with hX
  set Y : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (χ x ^ 2) * ENNReal.ofReal (cLag d (μ x)) with hY
  have hYm : Measurable Y := (hχm.pow_const 2).ennreal_ofReal.mul hLm.ennreal_ofReal
  have t1 : ∀ x, ENNReal.ofReal (layerK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) * F x) =
      X x + Y x := fun x => by
    by_cases hx : χ x = 0
    · simp [hF, hX, hY, hx]
    · have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
      have h1 := fermiMu_mul hd (sq_nonneg (r x))
      have h2 := Real.rpow_nonneg (sq_nonneg (r x)) (1 + 2 / d : ℝ)
      rw [hid x hx]
      simp only [hX, hY, hF]
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg _) (hL0 x))]
      congr 1
      linear_combination χ x ^ 2 * h1
  have t2 : ∀ x, ENNReal.ofReal (χ x ^ 2) * ∫⁻ ξ : Pos d,
      ENNReal.ofReal (layerK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * u x) - ‖ξ‖ ^ 2) = Y x :=
    fun x => by
    by_cases hx : χ x = 0
    · simp [hY, hx]
    · rw [hid x hx, lintegral_ofReal_sub_sq hd (hμ0 x)]
  simp_rw [t1, t2] at main
  rw [lintegral_add_right _ hYm] at main
  -- the Lagrange term is finite
  have hYt : ∫⁻ x, Y x ≠ ⊤ := by
    have hB := hr2i.const_mul (layerK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * potB d))
    refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
    by_cases hx : χ x = 0
    · simp [hY, hx]
    · have h1 := fermiMu_mul hd (sq_nonneg (r x))
      have h2 := Real.rpow_nonneg (sq_nonneg (r x)) (1 + 2 / d : ℝ)
      simp only [hY]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (hL0 x)
        (pow_le_one₀ (hχ0 x) (hχ1 x))).trans ?_)
      have h3 : cLag d (μ x) ≤ μ x * r x ^ 2 := by
        have h4 := mul_nonneg hK0 h2
        simp only [hμ]
        linarith
      refine h3.trans ?_
      rw [← hid x hx]
      gcongr
      exact (le_abs_self _).trans (hub x)
  rw [add_right_comm] at main
  have main2 := (ENNReal.add_le_add_iff_right hYt).1 main
  simp only [hX] at main2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at main2
  refine main2.trans (add_le_add le_rfl (le_of_eq ?_))
  have e4 : ENNReal.ofReal ((η ^ (2 * ℓ))⁻¹) * ENNReal.ofReal (((c * η ^ ℓ) ^ 2) ^ 2) =
      ENNReal.ofReal (c ^ 4) * ENNReal.ofReal (η ^ (2 * ℓ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [two_mul, zpow_add₀ hη0.ne']
    field_simp
  rw [layerErr, hKd, ← mul_assoc (ENNReal.ofReal ((η ^ (2 * ℓ))⁻¹)), e4, mul_assoc]


/-- `∑_ℓ` of the errors (Lemma 21 for the three profiles). -/
theorem tsum_layerErr_le (hd : 1 ≤ d) {r : Pos d → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr2 : MemLp r 2 volume) : ∑' ℓ, layerErr r ℓ ≤
      ENNReal.ofReal (constC16 d * (2 * (1 : ℕ) * layerL1 d ^ 2 / layerR d ^ 2 +
        2 * (1 : ℕ) * layerL2 d ^ 2 / layerR d ^ 2 +
          layerR d ^ 4 * (2 * (1 : ℕ) * layerL3 d ^ 2 / layerR d ^ 2))) * dirichlet r := by
  have hη := one_lt_layerEta hd
  have hR := layerR_pos d
  have hC := constC16_nonneg d
  have a1 := tsum_layerGrad_le hη (isLayerProfile_layerChi hη) hR hr hr0 hr2
  have a2 := tsum_layerGrad_le hη (isLayerProfile_layerPot (fermiLam_pos d) hη hd) hR hr hr0 hr2
  have a3 := tsum_layerGrad_le hη (isLayerProfile_layerDens hη) hR hr hr0 hr2
  have hn : ∀ L : ℝ, 0 ≤ 2 * ((1 : ℕ) : ℝ) * L ^ 2 / layerR d ^ 2 := fun L => by positivity
  simp only [layerErr]
  rw [ENNReal.tsum_mul_left, _root_.tsum_add, _root_.tsum_add, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (add_le_add (add_le_add a1 a2) (mul_le_mul_right a3 _)) _).trans
    (le_of_eq ?_)
  rw [← mul_assoc (ENNReal.ofReal (layerR d ^ 4)), ← ENNReal.ofReal_mul (by positivity), ← add_mul,
    ← ENNReal.ofReal_add (hn _) (hn _), ← add_mul, ← ENNReal.ofReal_add (add_nonneg (hn _) (hn _))
      (mul_nonneg (by positivity) (hn _)), ← mul_assoc, ← ENNReal.ofReal_mul hC]
  rfl


/-- `C₂₃ = 2 L₁² η² + 8π² C₁₆ r_*^{-2} (L₁² + L₂² + r_*⁴ L₃²)`. -/
def constC23 (d : ℕ) : ℝ := constC22 (layerEta d) + (2 * Real.pi) ^ 2 * (constC16 d *
  (2 * (1 : ℕ) * layerL1 d ^ 2 / layerR d ^ 2 + 2 * (1 : ℕ) * layerL2 d ^ 2 / layerR d ^ 2 +
    layerR d ^ 4 * (2 * (1 : ℕ) * layerL3 d ^ 2 / layerR d ^ 2)))

/-- **Theorem 23 (scalar lower bound).** -/
theorem scalar_lower_bound (hd : 1 ≤ d) {r : Pos d → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr2 : MemLp r 2 volume) {g : ℕ → Lp ℂ 2 (volume : Measure (Pos d))} (hg : IsBessel g)
    (hgr : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (r x ^ 2)) :
    ENNReal.ofReal (tfConst d) * ∫⁻ x, ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) ≤
      ∑' j, dirichlet (g j : Pos d → ℂ) + ENNReal.ofReal (constC23 d) * dirichlet r := by
  have hη := one_lt_layerEta hd
  have hη0 : 0 < layerEta d := by linarith
  have hR := layerR_pos d
  have hn : ∀ L : ℝ, 0 ≤ 2 * ((1 : ℕ) : ℝ) * L ^ 2 / layerR d ^ 2 := fun L => by positivity
  set χ : ℤ → Pos d → ℝ := fun ℓ x =>
    layerChi (layerEta d) (r x / (layerR d * layerEta d ^ ℓ)) with hχ
  have hχm : ∀ ℓ, Measurable (χ ℓ) := fun ℓ =>
    (isLayerProfile_layerChi hη).measurable_comp (hr.div_const _) fun x =>
      div_nonneg (hr0 x) (mul_pos hR (zpow_pos hη0 ℓ)).le
  have hχL : ∀ ℓ, MemLp (fun x => (χ ℓ x : ℂ)) ∞ (volume : Measure (Pos d)) := fun ℓ =>
    memLp_top_ofReal (hχm ℓ) (C := 1) fun x => by
      rw [abs_of_nonneg (layerChi_nonneg _ _)]
      exact layerChi_le_one _ _
  set f : ℤ → ℕ → Lp ℂ 2 (volume : Measure (Pos d)) := fun ℓ j =>
    mulFn (fun x => (χ ℓ x : ℂ)) (g j) with hfd
  have hf : ∀ ℓ j, f ℓ j =ᵐ[volume] fun x => (χ ℓ x : ℂ) * g j x := fun ℓ j =>
    mulFn_ae (hχL ℓ) (g j)
  have hpm : Measurable fun x => ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) :=
    (hr.pow_const 2).ennreal_ofReal.pow_const _
  -- the sum over the layers
  have s1 := _root_.tsum_le_tsum fun ℓ => one_layer hd hr hr0 hr2 hg hgr ℓ (hf ℓ)
  have hm : ∀ ℓ, Measurable fun x =>
      ENNReal.ofReal (χ ℓ x ^ 2) * ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) := fun ℓ =>
    ((hχm ℓ).pow_const 2).ennreal_ofReal.mul hpm
  rw [ENNReal.tsum_mul_left, _root_.tsum_add, ← lintegral_tsum fun ℓ => (hm ℓ).aemeasurable] at s1
  have s2 : ∫⁻ x, ∑' ℓ, ENNReal.ofReal (χ ℓ x ^ 2) * ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) =
      ∫⁻ x, ENNReal.ofReal (r x ^ 2) ^ (1 + 2 / d : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_right]
    rcases (hr0 x).eq_or_lt with hx | hx
    · have hp : (0 : ℝ) < 1 + 2 / d := by positivity
      rw [← hx, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]
    · have h1 := hasSum_layerChi_sq hη (div_pos hx hR)
      simp only [div_div] at h1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable, h1.tsum_eq,
        ENNReal.ofReal_one, one_mul]
  have s3 := tsum_dirichlet_layers_le hη hR hr hr0 hgr hf
  have s4 := tsum_layerErr_le hd hr hr0 hr2
  have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hC := constC16_nonneg d
  have hC22 : 0 ≤ constC22 (layerEta d) := by
    unfold constC22
    positivity
  have s5 := (s2 ▸ s1).trans (add_le_add le_rfl s4)
  rw [tfConst_eq_constK0, ENNReal.ofReal_mul hpi, mul_assoc]
  refine (mul_le_mul_right s5 _).trans ?_
  rw [mul_add, ← ENNReal.tsum_mul_left]
  simp_rw [← ENNReal.tsum_mul_left, ← dirichlet_eq_kinForm]
  refine (add_le_add s3 le_rfl).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpi, add_assoc, ← add_mul, ← ENNReal.ofReal_add hC22
    (mul_nonneg hpi (mul_nonneg hC (add_nonneg (add_nonneg (hn _) (hn _))
      (mul_nonneg (by positivity) (hn _)))))]
  rfl


/-- **Theorem 24 (the lower bound).**  In every dimension `d ≥ 2`, with a constant that depends on
`d` only, `Tr (-Δ) γ ≥ q^{-2/d} c_TF ∫ ρ^{1+2/d} - C ∫ |∇√ρ|²` for all fermionic one-body density
operators `γ` with the density `ρ`. -/
theorem lowerHeadline : LowerHeadline := fun d hd =>
  LowerBound.of_scalar_sqrt ⟨(constC23 d).toNNReal, fun _ hr hr0 hr2 _ _ hg hgr _ =>
    scalar_lower_bound (by omega) hr hr0 hr2 hg hgr⟩

end Kinetic

/-
Thinner layers of a density, and localisation of the energy of a dominated field.
-/
module

public import Determinant.Energy.Basic

/-!
# The layers

The layers of `Kinetic/Lower/Main.lean` with half the bound of the potential: `η = etaS d`,
`K_ℓ = layK d ℓ = η^(2ℓ/d)`, and for a function `r ≥ 0` the cutoffs `χ_ℓ = layChi r ℓ` and the
potentials `u_ℓ = layPot r ℓ`.

* `abs_layPot_le`: `|u_ℓ| ≤ b/2`.
* `layK_identity`: `K_ℓ² (Λ² + Λ u_ℓ) = (r²/|B₁|)^(2/d)` where `χ_ℓ ≠ 0`.
* `tsum_ofReal_layChi_sq`: `∑ χ_ℓ² = 1` where `r > 0`.
* `tsum_layGrad_le`: the sum of the gradient constants with the weights `K_ℓ^d`.
* `tsum_dirichlet_dominated_le`: `∑_ℓ ∑_j ∫ |∇(χ_ℓ g_j)|² ≤ ∑_j ∫ |∇g_j|² + 2 C ∫ |∇r|²` if
  `∑ |g_j|² ≤ 2 r²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal
open Kinetic (Pos IsGradConst potB fermiLam layerR layerChi layerPot layerDens layerGrad fermiMu
  constC22 ofReal_norm_sq)

namespace Determinant

variable {d : ℕ}

/-! ## Parameters -/

/-- `η = (1 + b/(2Λ))^(d/4)`. -/
def etaS (d : ℕ) : ℝ := (1 + potB d / 2 / fermiLam d) ^ (d / 4 : ℝ)

/-- `K_ℓ = η^(2ℓ/d)`. -/
def layK (d : ℕ) (ℓ : ℤ) : ℝ := (etaS d ^ (2 * ℓ)) ^ (1 / d : ℝ)

/-- `η > 1`. -/
theorem one_lt_etaS (hd : 1 ≤ d) : 1 < etaS d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < potB d / 2 / fermiLam d :=
    div_pos (half_pos (Kinetic.potB_pos d)) (Kinetic.fermiLam_pos d)
  exact Real.one_lt_rpow (by linarith) (by positivity)

/-- `η > 0`. -/
theorem etaS_pos (hd : 1 ≤ d) : 0 < etaS d := one_pos.trans (one_lt_etaS hd)

/-- `Λ (η^(4/d) - 1) = b/2`. -/
theorem etaS_rpow (hd : 1 ≤ d) : fermiLam d * (etaS d ^ (4 / d : ℝ) - 1) = potB d / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hΛ := Kinetic.fermiLam_pos d
  have h1 : 0 < potB d / 2 / fermiLam d := div_pos (half_pos (Kinetic.potB_pos d)) hΛ
  rw [etaS, ← Real.rpow_mul (by linarith), show (d / 4 : ℝ) * (4 / d) = 1 by field_simp,
    Real.rpow_one]
  field_simp
  ring

/-- `K_ℓ > 0`. -/
theorem layK_pos (hd : 1 ≤ d) (ℓ : ℤ) : 0 < layK d ℓ :=
  Real.rpow_pos_of_pos (zpow_pos (etaS_pos hd) _) _

/-- `K_ℓ^d = η^(2ℓ)`. -/
theorem layK_pow (hd : 1 ≤ d) (ℓ : ℤ) : layK d ℓ ^ d = etaS d ^ (2 * ℓ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < etaS d ^ (2 * ℓ) := zpow_pos (etaS_pos hd) _
  rw [layK, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hd'.ne', Real.rpow_one]

/-- The scale `r_* η^ℓ` of a layer is positive. -/
theorem layer_scale_pos (hd : 1 ≤ d) (ℓ : ℤ) : 0 < layerR d * etaS d ^ ℓ :=
  mul_pos (Kinetic.layerR_pos d) (zpow_pos (etaS_pos hd) ℓ)

/-! ## The layer functions -/

/-- The cutoff `χ_ℓ = Φ₁(r/(r_* η^ℓ))`. -/
def layChi (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : ℝ :=
  layerChi (etaS d) (r x / (layerR d * etaS d ^ ℓ))

/-- The potential `u_ℓ = Φ₂(r/(r_* η^ℓ))`. -/
def layPot (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : ℝ :=
  layerPot (fermiLam d) d (etaS d) (r x / (layerR d * etaS d ^ ℓ))

/-- `χ_ℓ ≥ 0`. -/
theorem layChi_nonneg (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : 0 ≤ layChi r ℓ x :=
  Kinetic.layerChi_nonneg _ _

/-- `χ_ℓ ≤ 1`. -/
theorem layChi_le_one (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : layChi r ℓ x ≤ 1 :=
  Kinetic.layerChi_le_one _ _

/-- `χ_ℓ² ≤ 1`. -/
theorem layChi_sq_le_one (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) : layChi r ℓ x ^ 2 ≤ 1 :=
  pow_le_one₀ (layChi_nonneg r ℓ x) (layChi_le_one r ℓ x)

/-- `|u_ℓ| ≤ b/2`. -/
theorem abs_layPot_le (hd : 1 ≤ d) (r : Pos d → ℝ) (ℓ : ℤ) (x : Pos d) :
    |layPot r ℓ x| ≤ potB d / 2 :=
  Kinetic.abs_layerPot_le (Kinetic.fermiLam_pos d) (one_lt_etaS hd) d (etaS_rpow hd).le _

section Measurable

variable {r : Pos d → ℝ}

/-- The cutoffs are measurable. -/
theorem measurable_layChi (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (ℓ : ℤ) :
    Measurable (layChi r ℓ) :=
  (Kinetic.isLayerProfile_layerChi (one_lt_etaS hd)).measurable_comp (hr.div_const _)
    fun x => div_nonneg (hr0 x) (layer_scale_pos hd ℓ).le

/-- The potentials are measurable. -/
theorem measurable_layPot (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (ℓ : ℤ) :
    Measurable (layPot r ℓ) :=
  (Kinetic.isLayerProfile_layerPot (Kinetic.fermiLam_pos d) (one_lt_etaS hd) hd).measurable_comp
    (hr.div_const _) fun x => div_nonneg (hr0 x) (layer_scale_pos hd ℓ).le

/-- The cutoffs are in `L²`. -/
theorem memLp_layChi (hd : 1 ≤ d) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr2 : MemLp r 2 volume) (ℓ : ℤ) : MemLp (layChi r ℓ) 2 volume := by
  have h1 := (Kinetic.isLayerProfile_layerChi (one_lt_etaS hd)).memLp_layer (one_lt_etaS hd)
    (Kinetic.layerR_pos d) hr hr0 hr2 ℓ
  simp only [Kinetic.layerChi_zero (one_lt_etaS hd), sub_zero] at h1
  exact h1

end Measurable

/-- Where `r = 0` no layer is present. -/
theorem layChi_eq_zero (hd : 1 ≤ d) {r : Pos d → ℝ} {x : Pos d} (hx : r x = 0) (ℓ : ℤ) :
    layChi r ℓ x = 0 := by
  rw [layChi, hx, zero_div, Kinetic.layerChi_zero (one_lt_etaS hd)]

/-- `∑ χ_ℓ² = 1` where `r > 0`. -/
theorem hasSum_layChi_sq (hd : 1 ≤ d) {r : Pos d → ℝ} {x : Pos d} (hx : 0 < r x) :
    HasSum (fun ℓ : ℤ => layChi r ℓ x ^ 2) 1 := by
  have h1 := Kinetic.hasSum_layerChi_sq (one_lt_etaS hd) (div_pos hx (Kinetic.layerR_pos d))
  simp only [div_div] at h1
  exact h1

/-- `∑ χ_ℓ² = 1` in `[0, ∞]`, where `r > 0`. -/
theorem tsum_ofReal_layChi_sq (hd : 1 ≤ d) {r : Pos d → ℝ} {x : Pos d} (hx : 0 < r x) :
    ∑' ℓ : ℤ, ENNReal.ofReal (layChi r ℓ x ^ 2) = 1 := by
  have h1 := hasSum_layChi_sq hd hx
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable, h1.tsum_eq,
    ENNReal.ofReal_one]

/-- `∑ χ_ℓ² ≤ 1` everywhere. -/
theorem tsum_ofReal_layChi_sq_le (hd : 1 ≤ d) {r : Pos d → ℝ} (hr0 : ∀ x, 0 ≤ r x) (x : Pos d) :
    ∑' ℓ : ℤ, ENNReal.ofReal (layChi r ℓ x ^ 2) ≤ 1 := by
  rcases (hr0 x).eq_or_lt with hx | hx
  · simp [layChi_eq_zero hd hx.symm]
  · exact (tsum_ofReal_layChi_sq hd hx).le

/-- **On the layer `ℓ` the potential is exactly the local Fermi energy.** -/
theorem layK_identity (hd : 1 ≤ d) {r : Pos d → ℝ} {ℓ : ℤ} {x : Pos d} (h : layChi r ℓ x ≠ 0) :
    layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d * layPot r ℓ x) = fermiMu d (r x ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hη := one_lt_etaS hd
  have hη0 := etaS_pos hd
  have hΛ := Kinetic.fermiLam_pos d
  have hR := Kinetic.layerR_pos d
  have hv := Kinetic.ball_pos d
  have hR2 := Kinetic.layerR_sq d
  obtain ⟨h1, h2⟩ := Kinetic.layerChi_ne_zero hη h
  rw [layPot]
  set η := etaS d with hηd
  set v := volume.real (Metric.ball (0 : Pos d) 1) with hvd
  have hq : 0 < η ^ ℓ := zpow_pos hη0 ℓ
  set y := r x / (layerR d * η ^ ℓ) with hy
  have hy0 : 0 < y := (inv_pos.2 hη0).trans h1
  have hs : r x = y * (layerR d * η ^ ℓ) := by
    rw [hy, div_mul_cancel₀ _ (by positivity)]
  have e1 : r x ^ 2 / v = y ^ 2 * fermiLam d ^ d * η ^ (2 * ℓ) := by
    rw [hs, mul_pow, mul_pow, hR2, two_mul, zpow_add₀ hη0.ne']
    field_simp
  have e2 : layK d ℓ ^ 2 = (η ^ (2 * ℓ)) ^ (2 / d : ℝ) := by
    rw [layK, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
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
  rw [layerPot, Kinetic.etaClip_eq_self h1.le h2.le, fermiMu, ← hvd, e1,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    e2, e3, e4]
  ring

/-! ## Gradient constants -/

/-- The gradient constant of the layer function `Φ(r/(r_* η^ℓ))`. -/
def layGrad (Φ : ℝ → ℝ) (r : Pos d → ℝ) (ℓ : ℤ) : ℝ≥0∞ := layerGrad (layerR d) (etaS d) Φ r ℓ

/-- The gradient constant of the cutoff. -/
theorem isGradConst_layChi (r : Pos d → ℝ) (ℓ : ℤ) :
    IsGradConst (layChi r ℓ) (layGrad (layerChi (etaS d)) r ℓ) :=
  Kinetic.isGradConst_layer _ _ _ _ _

/-- The gradient constant of the potential. -/
theorem isGradConst_layPot (r : Pos d → ℝ) (ℓ : ℤ) :
    IsGradConst (layPot r ℓ) (layGrad (layerPot (fermiLam d) d (etaS d)) r ℓ) :=
  Kinetic.isGradConst_layer _ _ _ _ _

/-- The gradient constant of the density `χ_ℓ² r²` of a layer. -/
theorem isGradConst_layDens (hd : 1 ≤ d) (r : Pos d → ℝ) (ℓ : ℤ) :
    IsGradConst (fun x => layChi r ℓ x ^ 2 * r x ^ 2)
      (ENNReal.ofReal (((layerR d * etaS d ^ ℓ) ^ 2) ^ 2) *
        layGrad (layerDens (etaS d)) r ℓ) := by
  have hcq := layer_scale_pos hd ℓ
  have h1 := (Kinetic.isGradConst_layer (layerR d) (etaS d) (layerDens (etaS d)) r ℓ).const_mul
    ((layerR d * etaS d ^ ℓ) ^ 2)
  have e : (fun x => (layerR d * etaS d ^ ℓ) ^ 2 *
      layerDens (etaS d) (r x / (layerR d * etaS d ^ ℓ))) =
        fun x => layChi r ℓ x ^ 2 * r x ^ 2 := by
    funext x
    simp only [layChi, layerDens]
    generalize layerR d * etaS d ^ ℓ = c at hcq
    field_simp
  rwa [e] at h1

/-- The sum of the gradient constants of the layers, for one profile. -/
theorem tsum_layGrad_le (hd : 1 ≤ d) {Φ : ℝ → ℝ} {L : ℝ}
    (h : Kinetic.IsLayerProfile (etaS d) 1 L Φ) {r : Pos d → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hr2 : MemLp r 2 volume) :
    ∑' ℓ : ℤ, ENNReal.ofReal (layK d ℓ ^ d) * layGrad Φ r ℓ ≤
      ENNReal.ofReal (2 * L ^ 2 / layerR d ^ 2) * Kinetic.dirichlet r := by
  have h1 := Kinetic.tsum_layerGrad_le (one_lt_etaS hd) h (Kinetic.layerR_pos d) hr hr0 hr2
  simp_rw [layK_pow hd, layGrad]
  simpa only [Nat.cast_one, mul_one] using h1

/-- The gradient constants of the layer `ℓ`, with the weight `K_ℓ^d`: cutoff, potential and
density. -/
def layErr (r : Pos d → ℝ) (ℓ : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (layK d ℓ ^ d) * layGrad (layerChi (etaS d)) r ℓ +
    ENNReal.ofReal (layK d ℓ ^ d) * layGrad (layerPot (fermiLam d) d (etaS d)) r ℓ +
      ENNReal.ofReal (layerR d ^ 4) *
        (ENNReal.ofReal (layK d ℓ ^ d) * layGrad (layerDens (etaS d)) r ℓ)

/-- The errors of all layers together are at most a constant times `∫ |∇r|²`. -/
theorem exists_tsum_layErr_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Pos d → ℝ, Measurable r →
    (∀ x, 0 ≤ r x) → MemLp r 2 volume →
      ∑' ℓ, layErr r ℓ ≤ ENNReal.ofReal C * Kinetic.dirichlet r := by
  have hη := one_lt_etaS hd
  have p1 := Kinetic.isLayerProfile_layerChi hη
  have p2 := Kinetic.isLayerProfile_layerPot (Kinetic.fermiLam_pos d) hη hd
  have p3 := Kinetic.isLayerProfile_layerDens hη
  have hR := Kinetic.layerR_pos d
  refine ⟨2 * (Real.pi / 2 * ((etaS d + 1) / (etaS d - 1))) ^ 2 / layerR d ^ 2 +
    2 * (4 * fermiLam d / d * etaS d ^ 3) ^ 2 / layerR d ^ 2 + layerR d ^ 4 *
      (2 * (2 * (Real.pi / 2 * ((etaS d + 1) / (etaS d - 1))) * etaS d ^ 2 + 2 * etaS d) ^ 2 /
        layerR d ^ 2), by positivity, fun r hr hr0 hr2 => ?_⟩
  simp only [layErr]
  rw [_root_.tsum_add, _root_.tsum_add, ENNReal.tsum_mul_left]
  refine (add_le_add (add_le_add (tsum_layGrad_le hd p1 hr hr0 hr2)
    (tsum_layGrad_le hd p2 hr hr0 hr2)) (mul_le_mul_right
      (tsum_layGrad_le hd p3 hr hr0 hr2) _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ layerR d ^ 4)]
  ring

/-! ## Localisation of the energy of a dominated field -/

/-- The pointwise inequality of the localisation, for `∑ |a_j|² = R² ≤ 2 r²` and
`∑ |b_j|² = S² ≤ 2 s²`. -/
theorem tsum_layer_sub_dominated_le {ι : Type*} {η c : ℝ} (hη : 1 < η) (hc : 0 < c)
    {a b : ι → ℂ} {R S r s : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hRr : R ^ 2 ≤ 2 * r ^ 2) (hSs : S ^ 2 ≤ 2 * s ^ 2)
    (ha : ∑' j, ‖a j‖ₑ ^ 2 = ENNReal.ofReal (R ^ 2))
    (hb : ∑' j, ‖b j‖ₑ ^ 2 = ENNReal.ofReal (S ^ 2)) :
    ∑' p : ℤ × ι, ‖(layerChi η (r / (c * η ^ p.1)) : ℂ) * a p.2 -
        (layerChi η (s / (c * η ^ p.1)) : ℂ) * b p.2‖ₑ ^ 2 ≤
      ∑' j, ‖a j - b j‖ₑ ^ 2 + ENNReal.ofReal (2 * constC22 η) * ‖r - s‖ₑ ^ 2 := by
  have h0 : ∀ {e : ι → ℂ}, ∑' j, ‖e j‖ₑ ^ 2 = ENNReal.ofReal ((0 : ℝ) ^ 2) → ∀ j, e j = 0 := by
    intro e he j
    rw [zero_pow two_ne_zero, ENNReal.ofReal_zero, tsum_eq_zero_iff] at he
    exact eNorm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (he j))
  rw [_root_.tsum_prod', _root_.tsum_comm]
  rcases hR.eq_or_lt with rfl | hR
  · refine le_trans (_root_.tsum_le_tsum fun j => ?_) le_self_add
    simp only [h0 ha j, mul_zero, zero_sub, eNorm_neg]
    exact Kinetic.tsum_layerChi_mul_le hη hc hs (b j)
  rcases hS.eq_or_lt with rfl | hS
  · refine le_trans (_root_.tsum_le_tsum fun j => ?_) le_self_add
    simp only [h0 hb j, mul_zero, sub_zero]
    exact Kinetic.tsum_layerChi_mul_le hη hc hr (a j)
  have hr' : 0 < r := by
    refine hr.lt_of_ne fun h => ?_
    rw [← h] at hRr
    nlinarith [pow_pos hR 2]
  have hs' : 0 < s := by
    refine hs.lt_of_ne fun h => ?_
    rw [← h] at hSs
    nlinarith [pow_pos hS 2]
  have hα := Kinetic.hasSum_layerChi_sq hη (div_pos hr' hc)
  have hβ := Kinetic.hasSum_layerChi_sq hη (div_pos hs' hc)
  simp only [div_div] at hα hβ
  refine (_root_.tsum_le_tsum fun j => Kinetic.tsum_layer_pair_le hα hβ (a j) (b j)).trans ?_
  rw [_root_.tsum_add, ENNReal.tsum_mul_right]
  refine add_le_add le_rfl ((mul_le_mul_left (Kinetic.tsum_enorm_mul_le hR hS ha hb) _).trans ?_)
  have h1 : R * S ≤ 2 * (r * s) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (R * S) ^ 2 = R ^ 2 * S ^ 2 := mul_pow _ _ _
      _ ≤ (2 * r ^ 2) * (2 * s ^ 2) := by gcongr
      _ = (2 * (r * s)) ^ 2 := by ring
  have h2 := (Kinetic.isLayerProfile_layerChi hη).tsum_mul_le hη hc hr hs
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _).trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, mul_assoc, mul_assoc]
  exact mul_le_mul_right h2 _

/-- **Localisation of the energy**, for a family whose density `R²` is at most `2 r²`, where `r`
defines the layers. -/
theorem tsum_dirichlet_dominated_le {ι : Type*} [Countable ι] (hd : 1 ≤ d) {r R : Pos d → ℝ}
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hR0 : ∀ x, 0 ≤ R x)
    (hRr : ∀ x, R x ^ 2 ≤ 2 * r x ^ 2) {g : ι → Lp ℂ 2 (volume : Measure (Pos d))}
    (hg : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (R x ^ 2))
    {f : ℤ → ι → Lp ℂ 2 (volume : Measure (Pos d))}
    (hf : ∀ ℓ j, f ℓ j =ᵐ[volume] fun x => (layChi r ℓ x : ℂ) * g j x) :
    ∑' ℓ, ∑' j, Kinetic.dirichlet (f ℓ j : Pos d → ℂ) ≤
      ∑' j, Kinetic.dirichlet (g j : Pos d → ℂ) +
        ENNReal.ofReal (2 * constC22 (etaS d)) * Kinetic.dirichlet r := by
  have hη := one_lt_etaS hd
  have hc := Kinetic.layerR_pos d
  set v : ℤ × ι → Pos d → ℂ := fun p => f p.1 p.2 with hv
  set P : Pos d → Prop := fun x => (∀ ℓ j, f ℓ j x = (layChi r ℓ x : ℂ) * g j x) ∧
      ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (R x ^ 2) with hP
  have hPa : ∀ᵐ x, P x := (ae_all_iff.2 fun ℓ => ae_all_iff.2 (hf ℓ)).and hg
  have h0 : ∀ x y, P x → P y → ∑' p, ‖v p x - v p y‖ₑ ^ 2 ≤
      ∑' j, ‖g j x - g j y‖ₑ ^ 2 +
        ENNReal.ofReal (2 * constC22 (etaS d)) * ‖r x - r y‖ₑ ^ 2 := by
    intro x y hx hy
    have h2 := tsum_layer_sub_dominated_le (a := fun j => g j x) (b := fun j => g j y) hη hc
      (hR0 x) (hR0 y) (hr0 x) (hr0 y) (hRr x) (hRr y) hx.2 hy.2
    refine le_of_eq_of_le (tsum_congr fun p => ?_) h2
    simp only [hv]
    rw [hx.1, hy.1, layChi, layChi]
  have h1 := Kinetic.tsum_dirichlet_le (v := v) (w := fun j => (g j : Pos d → ℂ)) hPa
    (fun p => Lp.memLp _) (fun j => Lp.aestronglyMeasurable _) hr.aestronglyMeasurable h0
  rwa [_root_.tsum_prod'] at h1

end Determinant

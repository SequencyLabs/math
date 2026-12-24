/-
The linear lower bound for Bessel families.
-/
module

public import Determinant.Lower.EffPot
public import Determinant.Lower.Local

/-!
# The linear lower bound for Bessel families

Let `(g_j)` be a Bessel family with density `R² ≤ 2 r²`.  On the layer `ℓ` the local bound is
applied to `χ_ℓ g_j` with the potential `(1+s)(Λ + u_ℓ) - Λ`; then the average of the potential is
`(1+s)` times the energy of the layer, and the classical term is `(1+s)^(1+d/2)` times the one for
`s = 0`.  The sum over the layers is `exists_linear_bound`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal
open Kinetic (Pos IsBessel IsGradConst IsLocalData potB fermiLam layerChi layerPot fermiMu cLag
  kinForm constC22)

namespace Determinant

variable {d : ℕ}

/-- The range `s₀ = b/(4Λ)` of the parameter `s`. -/
def sMax (d : ℕ) : ℝ := potB d / (4 * fermiLam d)

/-- `s₀ > 0`. -/
theorem sMax_pos (d : ℕ) : 0 < sMax d :=
  div_pos (Kinetic.potB_pos d) (mul_pos four_pos (Kinetic.fermiLam_pos d))

/-- `s₀ ≤ 1/8`. -/
theorem sMax_le (d : ℕ) : sMax d ≤ 1 / 8 := by
  have h1 := Kinetic.one_le_fermiLam d
  have h2 := Kinetic.potB_le_half d
  rw [sMax, div_le_iff₀ (by linarith)]
  linarith

/-- `s₀ Λ = b/4`. -/
theorem sMax_mul (d : ℕ) : sMax d * fermiLam d = potB d / 4 := by
  have := Kinetic.fermiLam_pos d
  rw [sMax]
  field_simp

/-- `|(1+s)(Λ + u) - Λ| ≤ b` for `|s| ≤ s₀` and `|u| ≤ b/2`. -/
theorem abs_shifted_pot_le {s u : ℝ} (hs : |s| ≤ sMax d) (hu : |u| ≤ potB d / 2) :
    |(1 + s) * u + s * fermiLam d| ≤ potB d := by
  have hb := Kinetic.potB_pos d
  have hΛ := Kinetic.fermiLam_pos d
  have h1 : |1 + s| ≤ 9 / 8 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith [sMax_le d]
  have h2 : |(1 + s) * u| ≤ 9 / 8 * (potB d / 2) := by
    rw [abs_mul]
    gcongr
  have h3 : |s * fermiLam d| ≤ potB d / 4 := by
    rw [abs_mul, abs_of_pos hΛ, ← sMax_mul]
    gcongr
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `𝓛(μ) ≥ 0` for `μ ≥ 0`. -/
theorem cLag_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ cLag d μ := by
  have h1 := Kinetic.ball_pos d
  have h2 := Real.rpow_nonneg hμ (1 + d / 2 : ℝ)
  unfold cLag
  positivity

/-- `𝓛(t μ) = t^(1+d/2) 𝓛(μ)`. -/
theorem cLag_mul {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    cLag d (t * μ) = t ^ (1 + (d : ℝ) / 2) * cLag d μ := by
  rw [cLag, cLag, Real.mul_rpow ht hμ]
  ring

/-- **The linear bound on one layer.** -/
theorem layer_linear_bound {ι : Type*} [Countable ι] (hd : 1 ≤ d) {r R : Pos d → ℝ}
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr2 : MemLp r 2 volume) (hR : Measurable R)
    (hRr : ∀ x, R x ^ 2 ≤ 2 * r x ^ 2) {g : ι → Lp ℂ 2 (volume : Measure (Pos d))}
    (hg : IsBessel g) (hgR : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (R x ^ 2)) (ℓ : ℤ)
    {f : ι → Lp ℂ 2 (volume : Measure (Pos d))}
    (hf : ∀ j, f j =ᵐ[volume] fun x => (layChi r ℓ x : ℂ) * g j x) {s : ℝ} (hs : |s| ≤ sMax d) :
    ENNReal.ofReal (1 + s) *
        ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * R x ^ 2) ≤
      ∑' j, kinForm (f j) + ENNReal.ofReal ((1 + s) ^ (1 + (d : ℝ) / 2)) *
        (∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2) * ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2)))) +
          ENNReal.ofReal (4 * constLoc d) * layErr r ℓ := by
  have hs8 := hs.trans (sMax_le d)
  have hs0 : 0 ≤ 1 + s := by linarith [(abs_le.1 hs8).1]
  have hs2 : 1 + s ≤ 2 := by linarith [(abs_le.1 hs8).2]
  have hχm := measurable_layChi hd hr hr0 ℓ
  have hum := measurable_layPot hd hr hr0 ℓ
  have hub := abs_layPot_le hd r ℓ
  have h : IsLocalData (layChi r ℓ) (fun x => (1 + s) * layPot r ℓ x + s * fermiLam d)
      (layGrad (layerChi (etaS d)) r ℓ)
      (ENNReal.ofReal ((1 + s) ^ 2) * layGrad (layerPot (fermiLam d) d (etaS d)) r ℓ) g f :=
    { measurable_chi := hχm
      chi_nonneg := layChi_nonneg r ℓ
      chi_le_one := layChi_le_one r ℓ
      memLp_chi := memLp_layChi hd hr hr0 hr2 ℓ
      measurable_pot := (hum.const_mul _).add_const _
      abs_pot_le := fun x => abs_shifted_pot_le hs (hub x)
      gradConst_chi := isGradConst_layChi r ℓ
      gradConst_pot := ((isGradConst_layPot r ℓ).const_mul (1 + s)).add_const _
      isBessel := hg
      ae_eq := hf }
  set F : Pos d → ℝ := fun x => layChi r ℓ x ^ 2 * R x ^ 2 with hF
  have hFm : Measurable F := (hχm.pow_const 2).mul (hR.pow_const 2)
  have hF0 (x : Pos d) : 0 ≤ F x := by positivity
  have hFi : Integrable F := (hr2.integrable_sq.const_mul 2).mono' hFm.aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
      exact (mul_le_of_le_one_left (sq_nonneg _) (layChi_sq_le_one r ℓ x)).trans (hRr x))
  have hFd : ∀ᵐ x, ∑' j, ‖f j x‖ₑ ^ 2 = ENNReal.ofReal (F x) := by
    filter_upwards [ae_all_iff.2 hf, hgR] with x a1 a2
    simp_rw [a1, eNorm_mul, mul_pow, ENNReal.tsum_mul_left]
    rw [a2, ENNReal.ofReal_mul (sq_nonneg _), ← Kinetic.ofReal_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have main := local_linear_bound_scaled h hFm hF0 hFi hFd (layK_pos hd ℓ)
  have t1 (x : Pos d) : ENNReal.ofReal (layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d *
      avgPot (layK d ℓ) (fun x => (1 + s) * layPot r ℓ x + s * fermiLam d) x) * F x) =
        ENNReal.ofReal (1 + s) * ENNReal.ofReal (layChi r ℓ x ^ 2 * layVal r ℓ x * R x ^ 2) := by
    rw [avgPot_affine hum hub, ← ENNReal.ofReal_mul hs0]
    congr 1
    simp only [hF, layVal]
    ring
  have t2 (x : Pos d) : ENNReal.ofReal (layChi r ℓ x ^ 2) * ∫⁻ ξ : Pos d,
      ENNReal.ofReal (layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d *
        ((1 + s) * layPot r ℓ x + s * fermiLam d)) - ‖ξ‖ ^ 2) =
          ENNReal.ofReal ((1 + s) ^ (1 + (d : ℝ) / 2)) *
            (ENNReal.ofReal (layChi r ℓ x ^ 2) *
              ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2)))) := by
    by_cases hx : layChi r ℓ x = 0
    · simp [hx]
    · have hμ := fermiMu_nonneg (d := d) (sq_nonneg (r x))
      have e : layK d ℓ ^ 2 * (fermiLam d ^ 2 + fermiLam d *
          ((1 + s) * layPot r ℓ x + s * fermiLam d)) = (1 + s) * fermiMu d (r x ^ 2) := by
        rw [← layK_identity hd hx]
        ring
      rw [e, Kinetic.lintegral_ofReal_sub_sq hd (mul_nonneg hs0 hμ), cLag_mul hs0 hμ,
        ENNReal.ofReal_mul (Real.rpow_nonneg hs0 _), mul_left_comm]
  simp_rw [t1, t2] at main
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at main
  refine main.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul zero_le_four, mul_comm (ENNReal.ofReal 4), mul_assoc]
  refine mul_le_mul_right ?_ _
  have h4 : ENNReal.ofReal ((1 + s) ^ 2) ≤ ENNReal.ofReal 4 :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := ENNReal.one_le_ofReal.2 (by norm_num)
  rw [layErr, mul_add, mul_add]
  refine le_trans (add_le_add (le_mul_of_one_le_left' h1) ?_) le_self_add
  rw [mul_left_comm]
  exact mul_le_mul_left h4 _

/-- **The linear lower bound for Bessel families** whose density `R²` is at most `2 r²`. -/
theorem exists_linear_bound (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Pos d → ℝ, Measurable r →
    (∀ x, 0 ≤ r x) → MemLp r 2 volume → ∀ s : ℝ, |s| ≤ sMax d →
      ∀ (ι : Type) [Countable ι] (g : ι → Lp ℂ 2 (volume : Measure (Pos d))) (R : Pos d → ℝ),
        IsBessel g → Measurable R → (∀ x, 0 ≤ R x) → (∀ x, R x ^ 2 ≤ 2 * r x ^ 2) →
        (∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (R x ^ 2)) →
          ENNReal.ofReal ((2 * Real.pi) ^ 2 * (1 + s)) *
              (∫⁻ x, effPotE r x * ENNReal.ofReal (R x ^ 2)) ≤
            ∑' j, Kinetic.dirichlet (g j : Pos d → ℂ) +
              ENNReal.ofReal ((2 * Real.pi) ^ 2 * (1 + s) ^ (1 + (d : ℝ) / 2)) *
                (∫⁻ x, ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2)))) +
                  ENNReal.ofReal C * Kinetic.dirichlet r := by
  obtain ⟨C, hC, hsum⟩ := exists_tsum_layErr_le hd
  have hη := one_lt_etaS hd
  have hη0 := etaS_pos hd
  have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hl := constLoc_nonneg d
  have hC22 : 0 ≤ constC22 (etaS d) := by
    unfold constC22
    positivity
  refine ⟨2 * constC22 (etaS d) + (2 * Real.pi) ^ 2 * (4 * constLoc d * C), by positivity,
    fun r hr hr0 hr2 s hs ι _ g R hg hR hR0 hRr hgR => ?_⟩
  have hs0 : 0 ≤ 1 + s := by linarith [(abs_le.1 (hs.trans (sMax_le d))).1]
  have hχL (ℓ : ℤ) : MemLp (fun x => (layChi r ℓ x : ℂ)) ∞ (volume : Measure (Pos d)) :=
    Kinetic.memLp_top_ofReal (measurable_layChi hd hr hr0 ℓ) (C := 1) fun x => by
      rw [abs_of_nonneg (layChi_nonneg r ℓ x)]
      exact layChi_le_one r ℓ x
  set f : ℤ → ι → Lp ℂ 2 (volume : Measure (Pos d)) := fun ℓ j =>
    Kinetic.mulFn (fun x => (layChi r ℓ x : ℂ)) (g j) with hfd
  have hf (ℓ : ℤ) (j : ι) : f ℓ j =ᵐ[volume] fun x => (layChi r ℓ x : ℂ) * g j x :=
    Kinetic.mulFn_ae (hχL ℓ) (g j)
  -- the sum over the layers
  have s1 := _root_.tsum_le_tsum fun ℓ =>
    layer_linear_bound hd hr hr0 hr2 hR hRr hg hgR ℓ (hf ℓ) hs
  rw [ENNReal.tsum_mul_left, ← lintegral_effPotE_mul hd hr hr0 (hR.pow_const 2), _root_.tsum_add,
    _root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at s1
  have hLm : Measurable fun x => ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2))) :=
    (((((hr.pow_const 2).div_const _).pow_const _).pow_const _).const_mul _).ennreal_ofReal
  have s2 : ∑' ℓ : ℤ, ∫⁻ x, ENNReal.ofReal (layChi r ℓ x ^ 2) *
      ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2))) ≤
        ∫⁻ x, ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2))) := by
    have hm (ℓ : ℤ) : Measurable fun x => ENNReal.ofReal (layChi r ℓ x ^ 2) *
        ENNReal.ofReal (cLag d (fermiMu d (r x ^ 2))) :=
      ((measurable_layChi hd hr hr0 ℓ).pow_const 2).ennreal_ofReal.mul hLm
    rw [← lintegral_tsum fun ℓ => (hm ℓ).aemeasurable]
    refine lintegral_mono fun x => ?_
    simp only
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (tsum_ofReal_layChi_sq_le hd hr0 x)
  have s3 := tsum_dirichlet_dominated_le hd hr hr0 hR0 hRr hgR hf
  simp_rw [Kinetic.dirichlet_eq_kinForm (f _ _), ENNReal.tsum_mul_left] at s3
  have s4 := s1.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right s2 _))
    (mul_le_mul_right (hsum r hr hr0 hr2) _))
  rw [ENNReal.ofReal_mul hpi, mul_assoc]
  refine (mul_le_mul_right s4 _).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add s3 le_rfl) le_rfl).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hpi, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hpi, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * constLoc d)]
  ring

end Determinant

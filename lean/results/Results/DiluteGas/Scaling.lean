import Results.DiluteGas.Defs
import D69N.Foundations.Dilation

/-! Package C19 "Scaling": the Jellium energy at density `h⁶` is `h²` times the energy at
density one with kinetic operator `-h²Δ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff Pointwise
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- Multiplying the density by `μ³` divides the radius by `μ`. -/
theorem radius_scale (N : ℕ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    radius N (μ ^ 3 * ρ) = radius N ρ / μ := by
  unfold radius
  have e : (3 * N / (4 * Real.pi * (μ ^ 3 * ρ)) : ℝ)
      = 3 * N / (4 * Real.pi * ρ) * μ⁻¹ ^ 3 := by
    field_simp
  have h3 : (μ⁻¹ ^ 3) ^ (1 / 3 : ℝ) = μ⁻¹ := by
    rw [one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast (inv_nonneg.2 hμ.le) (three_ne_zero)
  rw [e, Real.mul_rpow (by positivity) (by positivity), h3, div_eq_mul_inv _ μ]

/-- Change of variables `w = μ y` between the balls of densities `μ³ρ` and `ρ`. -/
theorem setIntegral_droplet_scale (N : ℕ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (f : E3 → ℝ) :
    ∫ y in droplet N (μ ^ 3 * ρ), f (μ • y) = (μ ^ 3)⁻¹ * ∫ w in droplet N ρ, f w := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hμ, finrank_euclideanSpace_fin,
    smul_eq_mul, droplet, droplet, radius_scale N hμ hρ, _root_.smul_ball hμ.ne', smul_zero,
    Real.norm_of_nonneg hμ.le, mul_div_cancel₀ _ hμ.ne']

/-- `1/|u - v| = μ / |μu - μv|`. -/
theorem inv_dist_scale {μ : ℝ} (hμ : 0 < μ) (u v : E3) :
    1 / ‖u - v‖ = μ * (1 / ‖μ • u - μ • v‖) := by
  rw [D69N.Dilation.div_norm_smul_sub hμ, mul_inv_cancel_left₀ hμ.ne']

/-- Potential of one charge in the background, under scaling. -/
theorem integral_inv_dist_scale (N : ℕ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (u : E3) :
    ∫ y in droplet N (μ ^ 3 * ρ), 1 / ‖u - y‖
      = (μ ^ 2)⁻¹ * ∫ w in droplet N ρ, 1 / ‖μ • u - w‖ := by
  simp only [inv_dist_scale hμ u]
  rw [integral_const_mul, setIntegral_droplet_scale N hμ hρ fun w => 1 / ‖μ • u - w‖]
  field_simp

/-- The Jellium potential is homogeneous under scaling. -/
theorem potential_scale (N : ℕ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (x : Pos N) :
    potential N (μ ^ 3 * ρ) x = μ * potential N ρ (μ • x) := by
  have h1 : (∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖)
      = μ * ∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖(μ • x) i - (μ • x) j‖ := by
    simp only [Finset.mul_sum, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => inv_dist_scale hμ _ _
  have h2 : (∑ i : Fin N, ∫ y in droplet N (μ ^ 3 * ρ), 1 / ‖x i - y‖)
      = (μ ^ 2)⁻¹ * ∑ i : Fin N, ∫ y in droplet N ρ, 1 / ‖(μ • x) i - y‖ := by
    simp only [Finset.mul_sum, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => integral_inv_dist_scale N hμ hρ _
  have h3 : (∫ y in droplet N (μ ^ 3 * ρ), ∫ z in droplet N (μ ^ 3 * ρ), 1 / ‖y - z‖)
      = (μ ^ 5)⁻¹ * ∫ y in droplet N ρ, ∫ z in droplet N ρ, 1 / ‖y - z‖ := by
    simp only [integral_inv_dist_scale N hμ hρ]
    rw [integral_const_mul,
      setIntegral_droplet_scale N hμ hρ fun u => ∫ w in droplet N ρ, 1 / ‖u - w‖]
    field_simp
  unfold potential
  rw [h1, h2, h3]
  field_simp

/-- The unitary dilation `Ψ ↦ μ^{3N/2} Ψ(μ ·)` of a trial function. -/
def Trial.dil {q N : ℕ} {ρ ρ' : ℝ} (Ψ : Trial q N ρ) (μ : ℝ) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ' : ρ' = μ ^ 3 * ρ) : Trial q N ρ' where
  ψ s x := ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * Ψ.ψ s (μ • x)
  smooth s :=
    have h := D69N.IsTestFunction.dilate (Ψ.smooth s) hμ.ne'
    ⟨contDiff_const.mul h.1, h.2.mul_left⟩
  support s x hx j := by
    have h1 : x ∈ tsupport (Ψ.ψ s ∘ fun y : Pos N => μ • y) :=
      tsupport_mul_subset_right (f := fun _ => ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ)) hx
    have h2 := Ψ.support s
      (tsupport_comp_subset_preimage (Ψ.ψ s) (continuous_const_smul μ) h1) j
    change μ • x j ∈ Metric.ball (0 : E3) (radius N ρ) at h2
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hμ.le] at h2
    rw [hρ', droplet, mem_ball_zero_iff, radius_scale N hμ hρ, lt_div_iff₀' hμ]
    exact h2
  antisymm π s x := by
    have h := Ψ.antisymm π s (μ • x)
    change _ * Ψ.ψ (s ∘ π) ((μ • x) ∘ π) = _
    rw [h]
    ring
  normalized := by
    rw [← Ψ.normalized]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← D69N.Dilation.integral_pow_mul_comp_smul hμ fun y => ‖Ψ.ψ s y‖ ^ 2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      D69N.Dilation.sq_sqrt_pow hμ]

/-- The density of the dilated function. -/
theorem Trial.norm_sq_dil {q N : ℕ} {ρ ρ' : ℝ} (Ψ : Trial q N ρ) {μ : ℝ} (hμ : 0 < μ)
    (hρ : 0 < ρ) (hρ' : ρ' = μ ^ 3 * ρ) (s : Fin N → Fin q) (x : Pos N) :
    ‖(Ψ.dil μ hμ hρ hρ').ψ s x‖ ^ 2 = μ ^ (3 * N) * ‖Ψ.ψ s (μ • x)‖ ^ 2 := by
  simp only [Trial.dil, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    D69N.Dilation.sq_sqrt_pow hμ]

/-- The kinetic energy scales with `μ²`. -/
theorem Trial.kinS_dil {q N : ℕ} {ρ ρ' : ℝ} (Ψ : Trial q N ρ) {μ : ℝ} (hμ : 0 < μ)
    (hρ : 0 < ρ) (hρ' : ρ' = μ ^ 3 * ρ) (s : Fin N → Fin q) :
    kinS Finset.univ ((Ψ.dil μ hμ hρ hρ').ψ s) = μ ^ 2 * kinS Finset.univ (Ψ.ψ s) := by
  unfold kinS
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have hd : ∀ x : Pos N, partialDeriv ((Ψ.dil μ hμ hρ hρ').ψ s) j a x
      = ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * ((μ : ℂ) * partialDeriv (Ψ.ψ s) j a (μ • x)) := by
    intro x
    have h := D69N.IsTestFunction.dilate (Ψ.smooth s) hμ.ne'
    rw [← D69N.partialDeriv_dilate]
    change partialDeriv (fun y => ((Real.sqrt μ ^ (3 * N) : ℝ) : ℂ) * Ψ.ψ s (μ • y)) j a x = _
    unfold partialDeriv
    rw [fderiv_const_mul (h.1.differentiable (by simp) x)]
    rfl
  have hn : ∀ x : Pos N, ‖partialDeriv ((Ψ.dil μ hμ hρ hρ').ψ s) j a x‖ ^ 2
      = μ ^ 2 * (μ ^ (3 * N) * ‖partialDeriv (Ψ.ψ s) j a (μ • x)‖ ^ 2) := by
    intro x
    rw [hd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, D69N.Dilation.sq_sqrt_pow hμ]
    ring
  simp only [hn]
  rw [integral_const_mul,
    D69N.Dilation.integral_pow_mul_comp_smul hμ fun y => ‖partialDeriv (Ψ.ψ s) j a y‖ ^ 2]

/-- The potential energy scales with `μ`. -/
theorem Trial.pot_dil {q N : ℕ} {ρ ρ' : ℝ} (Ψ : Trial q N ρ) {μ : ℝ} (hμ : 0 < μ)
    (hρ : 0 < ρ) (hρ' : ρ' = μ ^ 3 * ρ) (s : Fin N → Fin q) :
    ∫ x, potential N ρ' x * ‖(Ψ.dil μ hμ hρ hρ').ψ s x‖ ^ 2
      = μ * ∫ x, potential N ρ x * ‖Ψ.ψ s x‖ ^ 2 := by
  rw [← D69N.Dilation.integral_pow_mul_comp_smul hμ
    fun y => potential N ρ y * ‖Ψ.ψ s y‖ ^ 2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Ψ.norm_sq_dil hμ hρ hρ']
  rw [hρ', potential_scale N hμ hρ]
  ring

/-- Scaling: the energy at density `h⁶` is `h²` times the energy at density one. -/
theorem groundEnergy_scale (q N : ℕ) {h : ℝ} (hh : 0 < h) :
    groundEnergy q N (h ^ 6) / h ^ 2 = gse q N h := by
  have h2 : 0 < h ^ 2 := by positivity
  have h6 : 0 < h ^ 6 := by positivity
  have e1 : h ^ 6 = (h ^ 2) ^ 3 * 1 := by ring
  have e2 : (1 : ℝ) = (h ^ 2)⁻¹ ^ 3 * h ^ 6 := by field_simp
  have hset : Set.range (Trial.energy (q := q) (N := N) (ρ := h ^ 6))
      = (h ^ 2) • Set.range (fun Ψ : Trial q N 1 => enS h (potential N 1) Ψ.ψ) := by
    ext E
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨Φ, rfl⟩
      refine ⟨_, ⟨Φ.dil (h ^ 2)⁻¹ (inv_pos.2 h2) h6 e2, rfl⟩, ?_⟩
      simp only [enS, en, Trial.kinS_dil, Trial.pot_dil, Trial.energy, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold kinS
      field_simp
    · rintro ⟨_, ⟨Ψ, rfl⟩, rfl⟩
      refine ⟨Ψ.dil (h ^ 2) h2 one_pos e1, ?_⟩
      simp only [enS, en, Trial.energy, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hk := Ψ.kinS_dil h2 one_pos e1 s
      unfold kinS at hk ⊢
      rw [hk, Ψ.pot_dil h2 one_pos e1]
      ring
  rw [groundEnergy, gse, hset, Real.sInf_smul_of_nonneg h2.le, smul_eq_mul,
    mul_div_cancel_left₀ _ h2.ne']

end Results.DiluteGas

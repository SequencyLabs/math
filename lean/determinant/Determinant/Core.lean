/-
The two fields for a given density: application of the random matrices and of the exact correction.
-/
module

public import Determinant.Combine
public import Determinant.Correction
public import Determinant.GramOp
public import Determinant.RandomField

/-!
# The first and the second field for a given density

For a density `ρ` of mass `N` let `dens ρ` be the measure `ρ dx`.  A unit field is a measurable map
`v : ℝ^d → ℝ^N` with `|v| = 1`; its energy is the energy of `√ρ v`.

* `first_step`: a unit field with Gram matrix close to one and almost no loss of energy.
* `second_step`: a unit field with a prescribed Gram matrix close to one, orthogonal to a given one.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-- The measure `ρ dx`. -/
def dens (ρ : Rd d → ℝ) : Measure (Rd d) := volume.withDensity fun x => ENNReal.ofReal (ρ x)

theorem dirichlet_congr_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : Rd d → F} (h : u =ᵐ[volume] v) : dirichlet u = dirichlet v := by
  have h1 (G : Fin d → Rd d → F) : IsWeakGradient u G ↔ IsWeakGradient v G := by
    refine forall_congr' fun j => forall_congr' fun φ => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    have h2 : ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • u x =
        ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • v x :=
      integral_congr_ae (h.mono fun x hx => by simp only [hx])
    rw [h2]
  unfold dirichlet
  simp_rw [h1]

theorem energy_congr_ae {n : ℕ} {U V : Rd d → Vec n} (h : U =ᵐ[volume] V) :
    energy U = energy V :=
  Finset.sum_congr rfl fun k _ => dirichlet_congr_ae (h.mono fun x hx => by simp only [hx])

section Dens

variable {ρ : Rd d → ℝ}

theorem integral_dens (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (f : Rd d → ℝ) :
    ∫ x, f x ∂dens ρ = ∫ x, ρ x * f x := by
  rw [dens, integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, h0]

theorem isFiniteMeasure_dens (hi : Integrable ρ) : IsFiniteMeasure (dens ρ) :=
  isFiniteMeasure_withDensity_ofReal hi.2

theorem dens_real_univ (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) :
    (dens ρ).real Set.univ = ∫ x, ρ x := by
  have h := integral_dens hρ h0 fun _ => 1
  simpa using h

theorem ae_dens_iff (hρ : Measurable ρ) {p : Rd d → Prop} (h : ∀ᵐ x ∂dens ρ, p x) :
    ∀ᵐ x, 0 < ρ x → p x := by
  have h1 := (ae_withDensity_iff hρ.ennreal_ofReal).1 h
  filter_upwards [h1] with x hx h2
  exact hx (by simpa using h2)

/-- Integrals of components of `√ρ v` are integrals of components of `v` against `ρ dx`. -/
theorem integral_smul_components (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) {n m : ℕ}
    (v : Rd d → Vec n) (w : Rd d → Vec m) (a : Vec n) (b : Vec m) :
    ∫ x, ⟪a, √(ρ x) • v x⟫_ℝ * ⟪b, √(ρ x) • w x⟫_ℝ =
      ∫ x, ⟪a, v x⟫_ℝ * ⟪b, w x⟫_ℝ ∂dens ρ := by
  rw [integral_dens hρ h0]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_smul_right]
  linear_combination (⟪a, v x⟫_ℝ * ⟪b, w x⟫_ℝ) * Real.mul_self_sqrt (h0 x)

theorem inner_single_one {n : ℕ} (i : Fin n) (y : Vec n) :
    ⟪(EuclideanSpace.single i 1 : Vec n), y⟫_ℝ = y i := by
  simp [EuclideanSpace.inner_single_left]

theorem norm_sqrt_smul {n : ℕ} {v : Rd d → Vec n} (hv : ∀ x, ‖v x‖ = 1)
    (x : Rd d) : ‖√(ρ x) • v x‖ = √(ρ x) := by
  rw [norm_smul, hv x, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem memLp_sqrt_smul (hs : MemLp (fun x => √(ρ x)) 2 volume) {n : ℕ} {v : Rd d → Vec n}
    (hvm : Measurable v) (hv : ∀ x, ‖v x‖ = 1) : MemLp (fun x => √(ρ x) • v x) 2 volume := by
  refine hs.of_le_mul (c := 1) (hs.aestronglyMeasurable.smul hvm.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_smul, hv x]; simp

/-- `√ρ v` is square integrable if `|v| ≤ 1`. -/
theorem memLp_sqrt_smul_of_le (hs : MemLp (fun x => √(ρ x)) 2 volume) {n : ℕ} {v : Rd d → Vec n}
    (hvm : Measurable v) (hv : ∀ x, ‖v x‖ ≤ 1) : MemLp (fun x => √(ρ x) • v x) 2 volume := by
  refine hs.of_le_mul (c := 1) (hs.aestronglyMeasurable.smul hvm.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_smul, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv x)

/-- A vector field of length `√ρ` is `√ρ` times a unit field. -/
theorem exists_unit_field {n : ℕ} {Y : Rd d → Vec n} (hY : Measurable Y)
    (hY1 : ∀ x, ‖Y x‖ = √(ρ x)) (hne : ∃ x, 0 < ρ x) :
    ∃ w : Rd d → Vec n, Measurable w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ x, Y x = √(ρ x) • w x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 (x : Rd d) (hx : Y x ≠ 0) : ‖‖Y x‖⁻¹ • Y x‖ = 1 := norm_smul_inv_norm hx
  have h2 : Y x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hY1]; exact (Real.sqrt_pos.2 hx₀).ne')
  refine ⟨fun x => if Y x = 0 then ‖Y x₀‖⁻¹ • Y x₀ else ‖Y x‖⁻¹ • Y x, ?_, fun x => ?_,
    fun x => ?_⟩
  · exact Measurable.ite (hY (measurableSet_singleton 0)) measurable_const
      (hY.norm.inv.smul hY)
  · dsimp only
    split_ifs with h
    · exact h1 _ h2
    · exact h1 _ h
  · dsimp only
    split_ifs with h
    · rw [← hY1, h]; simp
    · rw [← hY1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem exists_pos_of_mass (h0 : ∀ x, 0 ≤ ρ x) {N : ℕ} (hN : 1 ≤ N) (hmass : ∫ x, ρ x = N) :
    ∃ x, 0 < ρ x := by
  by_contra h
  push Not at h
  have h1 : ∀ x, ρ x = 0 := fun x => le_antisymm (h x) (h0 x)
  simp only [h1, integral_zero] at hmass
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- The unit field of a realization: `renorm L ∘ w`, modified where `L w = 0`. -/
theorem exists_unit_realization {n N : ℕ} (hN : 1 ≤ N) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    {w : Rd d → Vec n} (hw : Measurable w) (hw1 : ∀ x, ‖w x‖ = 1) (L : Vec n →L[ℝ] Vec N)
    (h : ∀ᵐ x ∂dens ρ, L (w x) ≠ 0) :
    ∃ v : Rd d → Vec N, Measurable v ∧ (∀ x, ‖v x‖ = 1) ∧
      (∀ᵐ x ∂dens ρ, v x = renorm L (w x)) ∧
      (fun x => √(ρ x) • v x) =ᵐ[volume] fun x => renorm L (√(ρ x) • w x) := by
  classical
  have hLm : Measurable fun x => L (w x) := by fun_prop
  have hr : Measurable fun x => renorm L (w x) := by unfold renorm; fun_prop
  refine ⟨fun x => if L (w x) = 0 then EuclideanSpace.single ⟨0, hN⟩ 1 else renorm L (w x),
    Measurable.ite (hLm (measurableSet_singleton 0)) measurable_const hr, fun x => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h1
    · simp
    · rw [norm_renorm L h1, hw1]
  · filter_upwards [h] with x hx using ite_eq_right hx
  · filter_upwards [ae_dens_iff hρ h] with x hx
    rw [renorm_smul L (Real.sqrt_nonneg _)]
    rcases (h0 x).eq_or_lt with h2 | h2
    · simp [← h2]
    · rw [ite_eq_right (hx h2)]

end Dens

/-! ## The first field -/

/-- **The first field.**  A real field `Y` of length `√ρ` with a diagonal Gram matrix, whose entries
stay below `1 - σ`, gives a field `√ρ v` with values in `ℝ^N` and `|v| = 1` that has almost the
same energy and a Gram matrix close to one. -/
theorem first_step {σ ζ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    ∃ (N₁ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₁ ≤ N → 1 ≤ N → ∀ (d : ℕ) (ρ : Rd d → ℝ),
      Measurable ρ → (∀ x, 0 ≤ ρ x) → MemLp (fun x => √(ρ x)) 2 volume → Integrable ρ →
      ∫ x, ρ x = N → ∀ (n : ℕ) (Y : Rd d → Vec n) (lam : Fin n → ℝ), Measurable Y →
      (∀ x, ‖Y x‖ = √(ρ x)) →
      (∀ i j, ∫ x, Y x i * Y x j = if i = j then lam i else 0) →
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1 - σ) →
      ∃ v : Rd d → Vec N, Measurable v ∧ (∀ x, ‖v x‖ = 1) ∧
        (∀ a : Vec N, |∫ x, ⟪a, v x⟫_ℝ ^ 2 ∂dens ρ - ‖a‖ ^ 2| ≤ 4 * ζ * ‖a‖ ^ 2) ∧
        energy (fun x => √(ρ x) • v x) ≤ ENNReal.ofReal (1 - 2 * ζ)⁻¹ *
          (ENNReal.ofReal (1 + ζ) * energy Y + ENNReal.ofReal C * dirichlet fun x => √(ρ x)) := by
  obtain ⟨N₁, C, hmain⟩ := firstField hσ hσ1 hζ hζ1
  refine ⟨N₁, max C 0, le_max_right _ _, ?_⟩
  intro N hN hN1 d ρ hρ h0 hs hint hmass n Y lam hY hY1 hgram hlam
  have := isFiniteMeasure_dens hint
  obtain ⟨w, hw, hw1, hYw⟩ := exists_unit_field hY hY1 (exists_pos_of_mass h0 hN1 hmass)
  have hYL : MemLp Y 2 volume := by
    rw [show Y = fun x => √(ρ x) • w x from funext hYw]
    exact memLp_sqrt_smul hs hw hw1
  have hgram' (i j : Fin n) : ∫ x, w x i * w x j ∂dens ρ = if i = j then lam i else 0 := by
    rw [← hgram i j]
    have h1 := integral_smul_components hρ h0 w w (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simp_rw [← hYw, inner_single_one] at h1
    exact h1.symm
  have hsum : ∑ i, lam i = N := by
    have h2 (i : Fin n) : lam i = ∫ x, w x i * w x i ∂dens ρ := by rw [hgram' i i, ite_eq_left rfl]
    have h3 (i : Fin n) : Integrable (fun x => w x i * w x i) (dens ρ) := by
      have h4 := integrable_inner_mul_inner (μ := dens ρ) hw.aestronglyMeasurable
        hw.aestronglyMeasurable (.of_forall fun x => (hw1 x).le)
        (.of_forall fun x => (hw1 x).le) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      simpa only [inner_single_one] using h4
    simp_rw [h2]
    rw [← integral_finsetSum _ fun i _ => h3 i, ← hmass, ← dens_real_univ hρ h0]
    have h5 (x : Rd d) : ∑ i, w x i * w x i = 1 := by
      have h6 := EuclideanSpace.real_norm_sq_eq (w x)
      rw [hw1 x] at h6
      simp_rw [← sq]
      linarith
    simp_rw [h5]; simp
  obtain ⟨Ω, _, P, _, L, hLm, hL0, hLren, hLgram, hLnorm⟩ :=
    hmain N n lam hN (fun i => (hlam i).1) (fun i => (hlam i).2) hsum
  obtain ⟨good, hgood, hgood'⟩ := exists_good_first hLm ((dens_real_univ hρ h0).trans hmass) hw hw1
    hgram' hζ hζ1 hL0 hLgram hLnorm
  obtain ⟨ω, hω, hωE⟩ := exists_realization hYL hLm (A := 1 + ζ) (C := max C 0) (by linarith)
    (le_max_right _ _) (fun y y' => (hLren y y').trans (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg (‖y‖ - ‖y'‖))
      linarith))) (by positivity) (by linarith) hgood
  obtain ⟨hω1, hω2⟩ := hgood' ω hω
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_unit_realization hN1 hρ h0 hw hw1 (L ω) hω1
  refine ⟨v, hv, hv1, fun a => ?_, ?_⟩
  · have h7 : ∫ x, ⟪a, v x⟫_ℝ ^ 2 ∂dens ρ = ∫ x, ⟪a, renorm (L ω) (w x)⟫_ℝ ^ 2 ∂dens ρ :=
      integral_congr_ae (hv2.mono fun x hx => by simp only [hx])
    rw [h7]
    exact hω2 a
  · rw [energy_congr_ae hv3]
    simp_rw [← hYw, hY1] at hωE ⊢
    exact hωE

/-! ## The second field -/

/-- **The second field.**  There are universal constants `η`, `c₀`, `N₀`, `C` such that for
`N ≥ N₀`, a field `v` with `|v| ≤ 1` and Gram matrix between `1/2` and `2`, a real field `Y` of
length `√ρ` with Gram matrix at most `η`, and a symmetric matrix `D` with trace `N` and
`‖D - 1‖ ≤ c₀`, there is a unit field `y` with Gram matrix `D`, orthogonal to `v`, whose energy is
bounded by those of `v` and `Y`. -/
theorem second_step : ∃ (η c₀ C : ℝ) (N₀ : ℕ), 0 < η ∧ η ≤ 1 ∧ 0 < c₀ ∧ 0 ≤ C ∧
    ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ (d : ℕ) (ρ : Rd d → ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
      MemLp (fun x => √(ρ x)) 2 volume → Integrable ρ → ∫ x, ρ x = N →
      ∀ (n : ℕ) (Y : Rd d → Vec n), Measurable Y → (∀ x, ‖Y x‖ = √(ρ x)) →
      (∀ b : Vec n, ∫ x, ⟪b, Y x⟫_ℝ ^ 2 ≤ η * ‖b‖ ^ 2) →
      ∀ v : Rd d → Vec N, Measurable v → (∀ x, ‖v x‖ ≤ 1) →
      (∀ b : Vec N, 1 / 2 * ‖b‖ ^ 2 ≤ ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ) →
      (∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂dens ρ ≤ 2 * ‖b‖ ^ 2) →
      ∀ D : Vec N →L[ℝ] Vec N, (∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) →
      LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = N → ‖D - 1‖ ≤ c₀ →
      ∃ y : Rd d → Vec N, Measurable y ∧ (∀ x, ‖y x‖ = 1) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, y x⟫_ℝ ∂dens ρ = ⟪a, D b⟫_ℝ) ∧
        (∀ a b : Vec N, ∫ x, ⟪a, y x⟫_ℝ * ⟪b, v x⟫_ℝ ∂dens ρ = 0) ∧
        energy (fun x => √(ρ x) • y x) ≤
          ENNReal.ofReal C * (energy Y + energy fun x => √(ρ x) • v x) := by
  obtain ⟨C₁, h1⟩ := randomField
  obtain ⟨α, c₀, hα, hc₀, h2⟩ := exists_correction
  obtain ⟨η, N₀, hη, hη1, h1⟩ := h1 α hα
  obtain ⟨C₂, h3⟩ := energy_correction_le
  set K : ℝ := 2 * max C₁ 0 + 1 with hK
  have hK1 : 1 ≤ K := by have := le_max_right C₁ 0; linarith
  refine ⟨η, c₀, max C₂ 0 * K, N₀, hη, hη1, hc₀, by positivity, ?_⟩
  intro N hN hN1 d ρ hρ h0 hs hint hmass n Y hY hY1 hYg v hv hv1 hvl hvu D hD hDtr hDc
  have := isFiniteMeasure_dens hint
  have hμ := (dens_real_univ hρ h0).trans hmass
  obtain ⟨w, hw, hw1, hYw⟩ := exists_unit_field hY hY1 (exists_pos_of_mass h0 hN1 hmass)
  have hYL : MemLp Y 2 volume := by
    rw [show Y = fun x => √(ρ x) • w x from funext hYw]
    exact memLp_sqrt_smul hs hw hw1
  have hwg (b : Vec n) : ∫ x, ⟪b, w x⟫_ℝ ^ 2 ∂dens ρ ≤ η * ‖b‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hYg b)
    have h4 := integral_smul_components hρ h0 w w b b
    simp_rw [← hYw, ← sq] at h4
    exact h4.symm
  obtain ⟨Ω, _, P, _, L, good, hLm, hLren, hgood, hgood'⟩ :=
    h1 N n hN (Rd d) (dens ρ) w v hw hv hw1 hv1 hμ hwg hvu
  obtain ⟨ω, hω, hωE⟩ := exists_realization hYL hLm (A := max C₁ 0) (C := 0) (le_max_right _ _)
    le_rfl (fun y y' => (hLren y y').trans (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg ‖y - y'‖)
      linarith))) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hgood
  obtain ⟨hω1, hω2⟩ := hgood' ω hω
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := exists_unit_realization hN1 hρ h0 hw hw1 (L ω) hω1
  have hspread : Spread (dens ρ) u v α := by
    constructor
    · intro a
      rw [integral_congr_ae (hu2.mono fun x hx => by rw [hx])]
      exact hω2.gram a
    · intro a b
      rw [integral_congr_ae (hu2.mono fun x hx => by rw [hx])]
      exact hω2.cross a b
    · intro a H hH hH0
      rw [integral_congr_ae (hu2.mono fun x hx => by rw [hx])]
      exact hω2.quad a H hH hH0
    · intro a T
      rw [integral_congr_ae (hu2.mono fun x hx => by rw [hx])]
      exact hω2.bilin a T
  obtain ⟨H, T, hH, hT, hgram, hcross⟩ := h2 N (Rd d) (dens ρ) u v hu.aestronglyMeasurable
    hv.aestronglyMeasurable (.of_forall hu1) (.of_forall hv1) hμ hspread hvl hvu D hD hDtr hDc
  have hz (x : Rd d) : u x + H (u x) + T (v x) ≠ 0 := by
    have h5 : ‖H (u x)‖ ≤ 1 / 4 := by
      have := H.le_opNorm (u x); rw [hu1, mul_one] at this; linarith
    have h6 : ‖T (v x)‖ ≤ 1 / 4 := by
      have := (T.le_opNorm (v x)).trans (mul_le_of_le_one_right (norm_nonneg T) (hv1 x))
      linarith
    intro h7
    have h8 : u x = -(H (u x) + T (v x)) := by
      rw [add_assoc] at h7; exact eq_neg_of_add_eq_zero_left h7
    have h9 : ‖u x‖ ≤ 1 / 4 + 1 / 4 := by
      rw [h8, norm_neg]; exact (norm_add_le _ _).trans (add_le_add h5 h6)
    rw [hu1] at h9
    norm_num at h9
  refine ⟨fun x => ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x)), by fun_prop,
    fun x => norm_smul_inv_norm (hz x), hgram, hcross, ?_⟩
  have hU := memLp_sqrt_smul hs hu hu1
  have hV := memLp_sqrt_smul_of_le hs hv hv1
  have h10 := h3 d N _ _ hU hV
    (fun x => by
      rw [norm_sqrt_smul hu1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hv1 x)) H T hH hT
  have h11 : (fun x => √(ρ x) • ‖u x + H (u x) + T (v x)‖⁻¹ • (u x + H (u x) + T (v x))) =
      fun x => (‖√(ρ x) • u x‖ /
        ‖√(ρ x) • u x + H (√(ρ x) • u x) + T (√(ρ x) • v x)‖) •
          (√(ρ x) • u x + H (√(ρ x) • u x) + T (√(ρ x) • v x)) := by
    funext x
    have h12 : √(ρ x) • u x + H (√(ρ x) • u x) + T (√(ρ x) • v x) =
        √(ρ x) • (u x + H (u x) + T (v x)) := by simp only [map_smul, smul_add]
    rw [h12, norm_sqrt_smul hu1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      smul_smul, smul_smul]
    rcases (Real.sqrt_nonneg (ρ x)).eq_or_lt with h13 | h13
    · simp [← h13]
    · congr 1
      have := norm_ne_zero_iff.2 (hz x)
      field_simp
  rw [h11]
  refine h10.trans ?_
  rw [energy_congr_ae hu3]
  simp_rw [← hYw] at hωE ⊢
  have h14 : energy (fun x => renorm (L ω) (Y x)) ≤ ENNReal.ofReal K * energy Y := by
    refine hωE.trans ?_
    rw [ENNReal.ofReal_zero, zero_mul, add_zero, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    gcongr
    rw [hK]; norm_num
  rw [ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]
  refine mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _)) ?_ bot_le bot_le
  rw [mul_add]
  refine add_le_add h14 ?_
  calc energy (fun x => √(ρ x) • v x) = 1 * energy (fun x => √(ρ x) • v x) := (one_mul _).symm
    _ ≤ ENNReal.ofReal K * energy (fun x => √(ρ x) • v x) := by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal hK1

end Determinant

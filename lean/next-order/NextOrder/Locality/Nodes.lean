module

public import NextOrder.Locality.Link
public import NextOrder.Locality.Families
public import NextOrder.Locality.Gaussian

/-!
# What the other parts use from the folder `Locality`

In the shared definitions of `NextOrder/Defs.lean`:

* `percell_upper`: the upper half of Lemma 6.2 for positive `C¹` densities;
* `exists_periodicApprox`: Step 1 of Section 7;
* `exists_tail_le`, `limsup_of_tail`, `tendsto_energyP_cutFishEye`: Section 3.3;
* `latInf_convex`;
* `isTiling_cell`, `IsTiling.setLIntegral_eq`: the cell of the statement file, and integrals over
  different cells.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsH1Density)
open scoped ENNReal NNReal ContDiff

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ}

/-- A positive periodic `C¹` function belongs to the class of densities per cell. -/
theorem isLatDensity_of_contDiff_one {Λ : ℝ} {r : Pos d → ℝ} (hr : ContDiff ℝ 1 r)
    (h0 : ∀ x, 0 < r x) (hp : ∀ a x, r (x + latt Λ a) = r x) :
    Loc.IsLatDensity (Loc.latt Λ) (Geom.cell d (.periodic Λ)) r :=
  Loc.isLatDensity_of hp (.of_forall fun x => (h0 x).le)
    ⟨_, Loc.isLocalWeakGradient_iff.2
      (Loc.isLocWeakGradient_of_contDiff_one (hr.sqrt fun x => (h0 x).ne'))⟩

/-- The upper half of Lemma 6.2 for positive periodic `C¹` densities, with real integrals:
`T ≤ B + C₂ P` per cell. -/
theorem percell_upper (hd : 2 ≤ d) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (Λ : ℝ) (r : Pos d → ℝ), 0 < Λ →
    ContDiff ℝ 1 r → (∀ x, 0 < r x) → (∀ a x, r (x + latt Λ a) = r x) → latInf (latt Λ) r ≠ ⊤ ∧
      (latInf (latt Λ) r).toReal ≤ bulkR (Geom.cell d (.periodic Λ)) r +
        C₂ * gradR (Geom.cell d (.periodic Λ)) r := by
  obtain ⟨C, hC⟩ := Loc.exists_twoSidedWith hd
  refine ⟨C, C.2, fun Λ r hΛ hr h0 hp => ?_⟩
  have hT := (Loc.twoSidedOn_latt (by omega) hC hΛ).change (Loc.isTiling_latt hΛ)
    (Loc.isTiling_geomCell hΛ)
  obtain ⟨h1, -, h3⟩ := hT r (isLatDensity_of_contDiff_one hr h0 hp)
  refine ⟨h1, ?_⟩
  rw [← bulkOn_toReal hr.continuous h0, ← gradOn_toReal hr h0]
  have h4 := (abs_le.1 h3).2
  rw [Loc.excOn] at h4
  exact sub_le_iff_le_add'.1 h4

/-- **Section 7, Step 1**, with (7.1) and (7.2). -/
theorem exists_periodicApprox (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    ∃ σ : ℝ → Pos d → ℝ, PeriodicApprox ρ σ := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_periodic_densities hd hρ
  exact ⟨σ, h1, h2, h3, h4, h5⟩

theorem isH1Density_cutFishEye (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsH1Density (cutFishEye d R) := Loc.isH1Density_cutFishEye hd hR

/-- (3.3) of the paper: the tails of `ρ_R` and `ρ_∞`. -/
theorem exists_tail_le (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R →
    tailE (R / 2) (cutFishEye d R) ≤ ENNReal.ofReal (A * (R ^ (d + 2))⁻¹) ∧
    tailE (R / 2) (fishEye d) ≤ ENNReal.ofReal (A * (R ^ (d + 2))⁻¹) := by
  obtain ⟨A, hA, h⟩ := cutDensityTails d hd
  exact ⟨A, hA, fun R hR => ⟨(le_add_right le_rfl).trans (h R hR).1,
    (le_add_left le_rfl).trans (h R hR).1⟩⟩

/-- Corollary 3.5, second part. -/
theorem limsup_of_tail (hd : 2 ≤ d) (K : ℝ) : ∃ Rd : ℝ, 1 ≤ Rd ∧ ∀ R : ℝ, Rd ≤ R →
    ∀ ρ : Pos d → ℝ, IsH1Density ρ → (∀ᵐ x, ‖x‖ ≤ R → ρ x = fishEye d x) →
      tailE (R / 2) ρ ≤ ENNReal.ofReal (K * (R ^ (d + 2))⁻¹) →
        ((expectedCoeff d : ℝ) : EReal) < limsupRatioMult .whole ρ := Loc.gauss_aux hd K

/-- `P(ρ_R) → P(ρ_∞)`. -/
theorem tendsto_energyP_cutFishEye (hd : 2 ≤ d) :
    Tendsto (fun R => energyP .whole (cutFishEye d R)) atTop
      (𝓝 (energyP .whole (fishEye d))) := by
  obtain ⟨A, -, h⟩ := cutDensityTails d hd
  have h1 : Tendsto (fun R : ℝ => A * (R ^ (d + 2))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop (α := ℝ) (n := d + 2) (by omega)).inv_tendsto_atTop.const_mul A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun R => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR using (h R hR).2

/-- The lowest energy per cell is a convex function of the density. -/
theorem latInf_convex {Λ : ℝ} {r r' : Pos d → ℝ} (h : ∀ᵐ x, 0 ≤ r x) (h' : ∀ᵐ x, 0 ≤ r' x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    latInf (latt Λ) (fun x => a * r x + b * r' x) ≤
      ENNReal.ofReal a * latInf (latt Λ) r + ENNReal.ofReal b * latInf (latt Λ) r' := by
  obtain rfl : a = 1 - b := by linarith
  exact Loc.latInf_convex hb (by linarith) h h'

/-- The same statement under the name that the folder `Assembly` uses. -/
theorem Asm.latInf_convex {Λ : ℝ} {r r' : Pos d → ℝ} (h : ∀ᵐ x, 0 ≤ r x) (h' : ∀ᵐ x, 0 ≤ r' x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    latInf (latt Λ) (fun x => a * r x + b * r' x) ≤
      ENNReal.ofReal a * latInf (latt Λ) r + ENNReal.ofReal b * latInf (latt Λ) r' :=
  NextOrder.latInf_convex h h' ha hb hab

/-! ### Cells -/

/-- C13.  The cell of the statement file is a fundamental domain. -/
theorem isTiling_cell {Λ : ℝ} (hΛ : 0 < Λ) :
    IsTiling (latt Λ) (Geom.cell d (.periodic Λ)) := isTiling_statementCell hΛ

/-- C15.  Integrals of periodic functions do not depend on the fundamental domain. -/
theorem IsTiling.setLIntegral_eq {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q Q' : Set (Pos d)}
    (hQ : IsTiling v Q) (hQ' : IsTiling v Q') {F : Pos d → ℝ≥0∞} (hF : ∀ a x, F (x + v a) = F x) :
    ∫⁻ x in Q, F x = ∫⁻ x in Q', F x :=
  (isTiling_iff_loc.1 hQ).setLIntegral_eq (isTiling_iff_loc.1 hQ') fun a => .of_forall (hF a)

end NextOrder

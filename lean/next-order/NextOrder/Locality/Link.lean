module

public import NextOrder.Defs
public import NextOrder.Locality.Scaling

/-!
# The shared definitions, and the energies as integrals

`NextOrder/Defs.lean` has its own `IsTiling`, `latt`, `orbit`, `latInf`, `cut`.  They agree with the
definitions of the folder `Locality`.  For densities `ρ` of the class, in both geometries: finite
mass, `P(ρ) = ∫ |∇√ρ|² = ∫ |∇ρ|²/(4ρ)` with the classical gradient, `B(ρ) = c_TF ∫ ρ^{1+2/d}` as a
real integral, and `T(ρ) = latInf (latt Λ) ρ` in the periodic case.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set
open Kinetic (Pos tfConst)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

theorem isTiling_iff_loc {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)} :
    IsTiling v Q ↔ Loc.IsTiling v Q :=
  ⟨fun h => ⟨h.measurableSet, h.existsUnique, h.finite⟩,
    fun h => ⟨h.measurableSet, h.existsUnique, h.finite⟩⟩

theorem latt_eq_loc (Λ : ℝ) : latt (d := d) Λ = Loc.latt Λ := rfl

theorem centredCell_eq_loc (d : ℕ) (Λ : ℝ) : centredCell d Λ = Loc.cell d Λ := rfl

theorem orbit_eq_loc {A ι : Type} [AddCommGroup A] (v : A →+ Pos d) (g : ι → L2 d) :
    orbit v g = Loc.orbit v g := rfl

theorem latInf_eq_loc {A : Type} [AddCommGroup A] (v : A →+ Pos d) (ρ : Pos d → ℝ) :
    latInf v ρ = Loc.latInf v ρ := rfl

theorem cut_eq_loc (Q : Set (Pos d)) : cut Q = Loc.cut Q := rfl

/-- The centred cell is a cell of the lattice `Λℤ^d`. -/
theorem isTiling_centredCell {Λ : ℝ} (hΛ : 0 < Λ) : IsTiling (latt (d := d) Λ) (centredCell d Λ) :=
  isTiling_iff_loc.2 (Loc.isTiling_latt hΛ)

/-- The cell of the statement file is a cell of the lattice `Λℤ^d`. -/
theorem isTiling_statementCell {Λ : ℝ} (hΛ : 0 < Λ) :
    IsTiling (latt (d := d) Λ) (Geom.cell d (.periodic Λ)) :=
  isTiling_iff_loc.2 (Loc.isTiling_geomCell hΛ)

/-- `T` per cell is the infimum over families of orbitals. -/
theorem kineticE_periodic (_hd : 1 ≤ d) {Λ : ℝ} {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ) :
    kineticE (.periodic Λ) ρ = latInf (latt Λ) ρ :=
  Loc.kineticE_periodic_eq hρ.geom.1 hρ.isLatDensity

/-! ## The terms `B` and `P` as integrals -/

/-- The squared norm of a linear form is the sum of the squares of its coefficients. -/
theorem sum_sq_eq_norm_sq (L : Pos d →L[ℝ] ℝ) :
    ∑ j, L (EuclideanSpace.single j 1) ^ 2 = ‖L‖ ^ 2 := by
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (Pos d)).surjective L
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left]
  simp

theorem gradSq_eq_norm_fderiv (f : Pos d → ℝ) (x : Pos d) :
    Loc.gradSq f x = ‖fderiv ℝ f x‖ ^ 2 := sum_sq_eq_norm_sq _

theorem gradSq_eq_norm_gradient (f : Pos d → ℝ) (x : Pos d) :
    Loc.gradSq f x = ‖gradient f x‖ ^ 2 := by
  rw [gradSq_eq_norm_fderiv, gradient, LinearIsometryEquiv.norm_map]

/-- `|∇√ρ|² = |∇ρ|²/(4ρ)`. -/
theorem gradSq_sqrt {ρ : Pos d → ℝ} (hρ : ContDiff ℝ 1 ρ) (h0 : ∀ x, 0 < ρ x) (x : Pos d) :
    Loc.gradSq (fun y => √(ρ y)) x = ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) := by
  have h1 := ((hρ.differentiable (by simp) x).hasFDerivAt.sqrt (h0 x).ne').fderiv
  rw [gradSq_eq_norm_fderiv, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (h0 x).le]
  ring

theorem gradOn_eq_lintegral {ρ : Pos d → ℝ} (hρ : ContDiff ℝ 1 ρ) (h0 : ∀ x, 0 < ρ x)
    (Q : Set (Pos d)) :
    Loc.gradOn Q ρ = ∫⁻ x in Q, ENNReal.ofReal (Loc.gradSq (fun y => √(ρ y)) x) := by
  have e0 : ρ = fun x => √(ρ x) ^ 2 := funext fun x => (Real.sq_sqrt (h0 x).le).symm
  conv_lhs => rw [e0]
  exact Loc.gradOn_sq_one (hρ.sqrt fun x => (h0 x).ne') fun x => Real.sqrt_nonneg _

/-- The gradient term over a set as a real integral, for positive `C¹` densities. -/
theorem gradOn_toReal {ρ : Pos d → ℝ} (hρ : ContDiff ℝ 1 ρ) (h0 : ∀ x, 0 < ρ x)
    (Q : Set (Pos d)) : (Loc.gradOn Q ρ).toReal = gradR Q ρ := by
  have hc : Continuous fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) :=
    ((hρ.continuous_fderiv (by simp)).norm.pow 2).div (continuous_const.mul hρ.continuous)
      fun x => by have := h0 x; positivity
  rw [gradOn_eq_lintegral hρ h0, gradR]
  simp_rw [gradSq_sqrt hρ h0]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => ?_) hc.aestronglyMeasurable]
  have := h0 x
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- The Thomas-Fermi term over a set as a real integral, for positive continuous densities. -/
theorem bulkOn_toReal {ρ : Pos d → ℝ} (hρ : Continuous ρ) (h0 : ∀ x, 0 < ρ x) (Q : Set (Pos d)) :
    (Loc.bulkOn Q ρ).toReal = bulkR Q ρ := by
  have hp : (0 : ℝ) ≤ 1 + 2 / d := by positivity
  have hc : Continuous fun x => ρ x ^ (1 + 2 / d : ℝ) := hρ.rpow_const fun x => Or.inr hp
  have ht : 0 ≤ tfConst d := by unfold tfConst; positivity
  rw [Loc.bulkOn, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht, bulkR,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => Real.rpow_nonneg (h0 x).le _)
      hc.aestronglyMeasurable]
  congr 2
  exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (h0 x).le hp

theorem gradE_eq_gradOn {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) :
    gradE g ρ = Loc.gradOn (g.cell d) ρ := by
  cases g with
  | whole => exact (Loc.isLatDensity_triv h.isH1Density).2.symm
  | periodic Λ => exact Loc.dirichletOn_sqrt _ ρ

/-- `P(ρ) = ∫ |∇√ρ|²` with the classical gradient. -/
theorem gradE_eq {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) : gradE g ρ =
    ∫⁻ x in g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  rw [gradE_eq_gradOn h, gradOn_eq_lintegral (h.smooth.of_le (by simp)) h.pos]
  simp_rw [gradSq_eq_norm_gradient]

theorem InClass.gradE_ne_top {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) : gradE g ρ ≠ ⊤ := by
  cases g with
  | whole => exact h.isH1Density.gradCost_lt_top.ne
  | periodic Λ => rw [gradE_eq_gradOn h]; exact h.isLatDensity.grad

/-- Finite mass per cell. -/
theorem InClass.mass_ne_top {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) :
    ∫⁻ x in g.cell d, ENNReal.ofReal (ρ x) ≠ ⊤ := by
  cases g with
  | whole =>
    have := h.isH1Density.mass_lt_top.ne
    simpa [Geom.cell] using this
  | periodic Λ => exact h.isLatDensity.mass

/-- `P(ρ) = ∫ |∇ρ|²/(4ρ)`. -/
theorem energyP_eq_gradR {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) :
    energyP g ρ = gradR (g.cell d) ρ := by
  rw [energyP, gradE_eq_gradOn h, gradOn_toReal (h.smooth.of_le (by simp)) h.pos]

/-- `B(ρ) = c_TF ∫ ρ^{1+2/d}` as a real integral. -/
theorem energyB_eq_bulkR {g : Geom} {ρ : Pos d → ℝ} (h : InClass g ρ) :
    energyB g ρ = bulkR (g.cell d) ρ := by
  rw [← bulkOn_toReal h.smooth.continuous h.pos]
  cases g with
  | whole => exact congrArg _ (Loc.bulkOn_univ ρ).symm
  | periodic Λ => rfl

/-- Smooth functions are locally in `H¹`. -/
theorem memH1Loc_of_contDiff {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) : MemH1Loc u :=
  ⟨_, Loc.isLocalWeakGradient_iff.2 (Loc.isLocWeakGradient_of_contDiff hu)⟩

end NextOrder

module

public import Kinetic.TwoSided
public import Kinetic.Core.MultiplierAux
public import Kinetic.Core.Bessel

/-!
# Locality: definitions

Lattices of translations, families of orbitals, the lowest energy per cell `latInf`, local weak
gradients, and the inner and outer problems of the localisation argument (Section 3 of the paper).
All of it lives in the namespace `NextOrder.Loc`; `Link.lean` connects it with the statement file.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

/-- `L²(ℝ^d; ℂ)`. -/
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Pos d))

/-- The partial derivative `∂_j f`. -/
def pd (f : Pos d → ℝ) (j : Fin d) (x : Pos d) : ℝ := fderiv ℝ f x (EuclideanSpace.single j 1)

/-- `|∇f|²`. -/
def gradSq (f : Pos d → ℝ) (x : Pos d) : ℝ := ∑ j, pd f j x ^ 2

/-! ### lattices -/

/-- `Q` is a cell for the group of the translations by `v a`, `a ∈ A`: every point of `ℝ^d` has
exactly one translate in `Q`.  The group is discrete. -/
structure IsTiling {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q : Set (Pos d)) : Prop where
  measurableSet : MeasurableSet Q
  existsUnique : ∀ x, ∃! a, x + v a ∈ Q
  finite : ∀ r : ℝ, {a | ‖v a‖ ≤ r}.Finite

/-- The lattice `Λ ℤ^d`. -/
def latt (Λ : ℝ) : (Fin d → ℤ) →+ Pos d where
  toFun a := WithLp.toLp 2 fun i => Λ * (a i : ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [mul_add]

/-- The cell `[-Λ/2, Λ/2)^d`. -/
def cell (d : ℕ) (Λ : ℝ) : Set (Pos d) := {x | ∀ i, x i ∈ Ico (-Λ / 2) (Λ / 2)}

/-- All translates `T_a g_n` of the generators `g_n`. -/
def orbit {A ι : Type} [AddCommGroup A] (v : A →+ Pos d) (g : ι → L2 d) (p : A × ι) : L2 d :=
  shift (v p.1) (g p.2)

/-- The lowest energy per cell, for families of orbitals: the generators `g_n` are such that the
translates `T_a g_n` form a Bessel family with density `ρ`, and the energy is `∑_n ∫ |∇g_n|²`. -/
def latInf {A : Type} [AddCommGroup A] (v : A →+ Pos d) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → L2 d) (_ : IsBessel (orbit v g))
    (_ : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)), ∑' n, dirichlet (g n : Pos d → ℂ)

/-- `f` is locally in `H¹` with the weak gradient `G`. -/
structure IsLocWeakGradient (f : Pos d → ℝ) (G : Fin d → Pos d → ℝ) : Prop where
  memLp : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)
  memLp_grad : ∀ j K, IsCompact K → MemLp (G j) 2 (volume.restrict K)
  integral_eq : ∀ (j : Fin d) (φ : Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1)) • f x = - ∫ x, φ x • G j x

/-- `c_TF ∫_Q ρ^{1+2/d}`. -/
def bulkOn (Q : Set (Pos d)) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (tfConst d) * ∫⁻ x in Q, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ)

/-- `∫_Q |∇√ρ|²`. -/
def gradOn (Q : Set (Pos d)) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (G : Fin d → Pos d → ℝ) (_ : IsLocWeakGradient (fun x => √(ρ x)) G),
    ∑ j, ∫⁻ x in Q, ‖G j x‖ₑ ^ 2

/-- `∫_{Q, |x| > R/2} (|∇√ρ|² + R⁻² ρ)`. -/
def tailOn (Q : Set (Pos d)) (R : ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (G : Fin d → Pos d → ℝ) (_ : IsLocWeakGradient (fun x => √(ρ x)) G),
    (∑ j, ∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ‖G j x‖ₑ ^ 2) +
      ∫⁻ x in Q ∩ {x | R / 2 < ‖x‖}, ENNReal.ofReal (ρ x / R ^ 2)

/-- The densities of the class: nonnegative, periodic, with finite mass and finite gradient energy
per cell. -/
structure IsLatDensity {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q : Set (Pos d))
    (ρ : Pos d → ℝ) : Prop where
  nonneg : ∀ᵐ x, 0 ≤ ρ x
  periodic : ∀ a, ∀ᵐ x, ρ (x + v a) = ρ x
  grad : gradOn Q ρ ≠ ⊤
  mass : ∫⁻ x in Q, ENNReal.ofReal (ρ x) ≠ ⊤

/-- `T - B` per cell, as a real number. -/
def excOn {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q : Set (Pos d)) (ρ : Pos d → ℝ) : ℝ :=
  (latInf v ρ).toReal - (bulkOn Q ρ).toReal

/-- The two-sided bound per cell with the constant `C`, together with the finiteness of `T` and
`B`. -/
def TwoSidedOn {A : Type} [AddCommGroup A] (v : A →+ Pos d) (Q : Set (Pos d)) (C : ℝ≥0) : Prop :=
  ∀ ρ, IsLatDensity v Q ρ → latInf v ρ ≠ ⊤ ∧ bulkOn Q ρ ≠ ⊤ ∧
    |excOn v Q ρ| ≤ C * (gradOn Q ρ).toReal

/-! ### the periodic functional of the paper -/

/-- The operators of the periodic problem on `L²(ℝ^d; ℂ)`. -/
structure AdmissiblePer (Λ : ℝ) (γ : L2 d →L[ℂ] L2 d) (ρ : Pos d → ℝ) : Prop where
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  commute : ∀ (a : Fin d → ℤ) (f : L2 d), γ (shift (latt Λ a) f) = shift (latt Λ a) (γ f)
  density : ∀ E : Set (Pos d), MeasurableSet E →
    formTrace γ (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = ∫⁻ x in E, ENNReal.ofReal (ρ x)

/-- `1_Q` as an operator. -/
def cut (Q : Set (Pos d)) : L2 d →L[ℂ] L2 d := mulFn (Q.indicator fun _ => 1)

/-- The trace per cell `Tr 1_Q γ^{1/2} (-Δ) γ^{1/2} 1_Q`, `Q = cell d Λ`, in the form sense. -/
def kineticPer (Λ : ℝ) (γ : L2 d →L[ℂ] L2 d) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (u : Fin N → L2 d) (_ : Orthonormal ℂ u),
    ∑ n, dirichlet (opSqrt γ (cut (cell d Λ) (u n)) : Pos d → ℂ)

/-- The lowest energy per cell over periodic operators. -/
def kineticInfPer (Λ : ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : L2 d →L[ℂ] L2 d) (_ : AdmissiblePer Λ γ ρ), kineticPer Λ γ

/-! ### inner and outer problem -/

/-- The pointwise product `χ f`. -/
def mulR (χ : Pos d → ℝ) (f : Pos d → ℂ) (x : Pos d) : ℂ := (χ x : ℂ) * f x

/-- The inner problem: the energy of `χ g_j`, where the density is prescribed on `{χ ≠ 0}` only. -/
def innerInf (χ : Pos d → ℝ) (ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → L2 d) (_ : IsBessel g)
    (_ : ∀ᵐ x, χ x ≠ 0 → ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)), ∑' j, dirichlet (mulR χ (g j))

/-- The outer problem: the same for generators of periodic families. -/
def outerInf {A : Type} [AddCommGroup A] (v : A →+ Pos d) (χ ρ : Pos d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → L2 d) (_ : IsBessel (orbit v g))
    (_ : ∀ᵐ x, χ x ≠ 0 → ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)),
    ∑' n, dirichlet (mulR χ (g n))

/-- `∑_a φ(x + v a)`; used for `φ` with small support, where at most one term is not zero. -/
def periodize {A : Type} [AddCommGroup A] (v : A →+ Pos d) (φ : Pos d → ℝ) (x : Pos d) : ℝ :=
  ∑ᶠ a, φ (x + v a)

/-- `T(ρ) - B(ρ)` on the whole space. -/
def exc (ρ : Pos d → ℝ) : ℝ := (kineticInf 1 ρ).toReal - (bulk 1 ρ).toReal

/-- The two-sided bound on the whole space with the constant `C`, together with finiteness. -/
def TwoSidedWith (d : ℕ) (C : ℝ≥0) : Prop :=
  ∀ ρ : Pos d → ℝ, IsH1Density ρ → kineticInf 1 ρ ≠ ⊤ ∧ bulk 1 ρ ≠ ⊤ ∧
    |exc ρ| ≤ C * (gradCost ρ).toReal

theorem exists_twoSidedWith (hd : 2 ≤ d) : ∃ C, TwoSidedWith d C := by
  obtain ⟨C, hC⟩ := twoSidedHeadline d hd
  exact ⟨C, fun ρ hρ => ⟨(hC 1 le_rfl ρ hρ).1, (hC 1 le_rfl ρ hρ).2.1, (hC 1 le_rfl ρ hρ).2.2.2⟩⟩

end NextOrder.Loc

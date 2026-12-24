module

public import NextOrder.OneTheorem.DefsMoser
public import NextOrder.Locality.Nodes
public import NextOrder.Locality.StatementLink
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Change of variables on the torus

Package F5; `notes/onetheorem/PROOF.md`, Sections 5.2 and 10.  `ψ = id - w` is a diffeomorphism of
`ℝ^d` that commutes with the lattice `ℓℤ^d`, and `φ'` is its inverse (`TMap ℓ w φ'`).

* `F5.setIntegral_eq`: the integral of a periodic function with values in a normed space does not
  depend on the cell; no hypothesis of measurability;
* `F5.isTiling_image`: the image of a cell under `ψ` is a cell;
* `TMap.integral_comp`: `∫_TT det(1-Dw) G(ψ) dy = ∫_TT G dx`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F5

/-! ## Cells of the lattice -/

/-- The cells of a lattice are fundamental domains of its group of translations. -/
theorem isAddFundamentalDomain {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) : IsAddFundamentalDomain v.range Q (volume : Measure (Pos d)) := by
  refine .mk' hQ.measurableSet.nullMeasurableSet fun x => ?_
  obtain ⟨a, ha, hu⟩ := hQ.existsUnique x
  refine ⟨⟨v a, a, rfl⟩, ?_, ?_⟩
  · change v a + x ∈ Q
    rw [add_comm]; exact ha
  · rintro ⟨_, b, rfl⟩ hb
    have h1 : v b + x ∈ Q := hb
    rw [add_comm] at h1
    have h2 := hu b h1
    subst h2
    rfl

/-- Integrals of periodic functions do not depend on the cell. -/
theorem setIntegral_eq {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q Q' : Set (Pos d)}
    (hQ : IsTiling v Q) (hQ' : IsTiling v Q') {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Pos d → E} (hF : ∀ a x, F (x + v a) = F x) : ∫ x in Q, F x = ∫ x in Q', F x := by
  have h1 : Countable A := (isTiling_iff_loc.1 hQ).countable
  have h2 : Countable v.range := (Set.countable_range v).to_subtype
  refine (isAddFundamentalDomain hQ).setIntegral_eq (isAddFundamentalDomain hQ') ?_
  rintro ⟨_, a, rfl⟩ x
  change F (v a + x) = F x
  rw [add_comm, hF]

/-! ## The map -/

variable {ℓ : ℝ} {w φ' : Pos d → Pos d}

/-- `ψ` commutes with the lattice, and so does `φ'`. -/
theorem per_phi (hT : TMap ℓ w φ') (k : Fin d → ℤ) (x : Pos d) :
    φ' (x + latticeVec ℓ k) = φ' x + latticeVec ℓ k := by
  have h1 := hT.left (φ' x + latticeVec ℓ k)
  rwa [hT.per k, add_sub_right_comm, hT.right] at h1

theorem hasFDerivAt_psi (hT : TMap ℓ w φ') (y : Pos d) :
    HasFDerivAt (fun y => y - w y) (1 - fderiv ℝ w y) y :=
  (hasFDerivAt_id y).sub ((hT.smooth.differentiable (by simp)) y).hasFDerivAt

/-- The image of a cell is a cell. -/
theorem isTiling_image (hT : TMap ℓ w φ') {Q : Set (Pos d)} (hQ : IsTiling (latt ℓ) Q) :
    IsTiling (latt ℓ) ((fun y => y - w y) '' Q) := by
  have h1 : (fun y => y - w y) '' Q = φ' ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [mem_preimage, hT.left]
    · exact fun hx => ⟨φ' x, hx, hT.right x⟩
  rw [h1]
  refine ⟨hT.smooth'.continuous.measurable hQ.measurableSet, fun x => ?_, hQ.finite⟩
  have h2 : ∀ a, x + latt ℓ a ∈ φ' ⁻¹' Q ↔ φ' x + latt ℓ a ∈ Q := fun a => by
    rw [mem_preimage, show φ' (x + latt ℓ a) = φ' x + latt ℓ a from per_phi hT a x]
  simpa only [h2] using hQ.existsUnique (φ' x)

end F5

/-- **Change of variables on the torus.** -/
theorem TMap.integral_comp {ℓ : ℝ} (hℓ : 0 < ℓ) {w φ' : Pos d → Pos d} (hT : TMap ℓ w φ')
    (hdet : ∀ y, 0 < (1 - fderiv ℝ w y).det) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Pos d → E} (_hG : Continuous G)
    (hGp : Geom.Invariant G (.periodic ℓ)) :
    ∫ y in tcell d ℓ, (1 - fderiv ℝ w y).det • G (y - w y) = ∫ x in tcell d ℓ, G x := by
  have hQ : IsTiling (latt ℓ) (tcell d ℓ) := isTiling_statementCell hℓ
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Pos d))
    hQ.measurableSet (fun y _ => (F5.hasFDerivAt_psi hT y).hasFDerivWithinAt)
    (fun y _ z _ hyz => by
      have h2 := congrArg φ' hyz
      simpa only [hT.left] using h2) G
  rw [← F5.setIntegral_eq (F5.isTiling_image hT hQ) hQ hGp, h1]
  simp only [abs_of_pos (hdet _)]

end NextOrder.OneTheorem.Upper

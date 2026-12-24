module

public import NextOrder.Det.Definitions
public import NextOrder.Det.Periodic.FiniteMass

/-!
# Per cell, determinants have exactly the energy of mixed states

`periodicEquality : PeriodicEquality`: for every `ρ` the lowest kinetic energy per cell over the
projections that commute with the lattice `Λℤ^d` is equal to the lowest kinetic energy per cell
over all `0 ≤ γ ≤ 1` that commute with the lattice.

## The proof

It uses the spectral theorem for bounded self-adjoint operators (continuous functions only),
Plancherel, and the density of the trigonometric polynomials.  There is no semiclassical argument.

*The idea.*  Write `γ` in binary digits, `γ = ∑_l 2^{-(l+1)} D_l` with projections `D_l`.  Divide
the space of the momenta into slices of the width `ε = 1/(ΛM)`, and give the digit `D_l` the
fraction `2^{-(l+1)}` of each slice.  To make the density exact, stretch each of these pieces to the
full slice.  This changes momenta by at most `ε`.

*The steps*, with `μ_X(E) = ∑_k ‖X 1_E b_k‖²` for an orthonormal basis `(b_k)`, and the cell `Q`:

1. Traces over a cell: `μ_X(Q) = μ_{X*}(Q)` if `X` commutes with the lattice (`Cells.lean`).  An
   operator that commutes with the characters of the lattice commutes with all bounded periodic
   functions (`Characters.lean`, and `Coisometry.lean` for functions of the momentum).
2. Binary digits of `γ` (`Digits.lean`).
3. The stretching gives operators `W_l` with `W_l W_l* = 1`, `∑_l ‖W_l f‖² = ‖f‖²`, and
   `μ_{Y W_l}(Q) = 2^{-(l+1)} μ_Y(Q)` for every `Y` that commutes with the lattice
   (`Momenta.lean`, `Coisometry.lean`, `Family.lean`, `Traces.lean`).
4. `P = ∑_l W_l* D_l W_l` is a projection and commutes with the lattice (`Projection.lean`,
   `Rounding.lean`).
5. `μ_{D_l W_l}(E) = 2^{-(l+1)} μ_{D_l}(E)` for every Borel set `E`, because `W_l` commutes with
   periodic functions.  So `P` has exactly the density of `γ` (`Traces.lean`, `Rounding.lean`).
6. `E(P) ≤ (1+δ) E(γ) + (1+1/δ) (2πε)² m` with the mass `m` per cell (`Rounding.lean`).
7. If `E(γ)` is finite, then `m` is finite (`FiniteMass.lean`).  Let `M → ∞`, then `δ → 0` (this
   file).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder

variable {d : ℕ} {Λ : ℝ}

namespace PerDet

/-! ## From operators on `L²(ℝ^d; ℂ¹)` to operators on `L²(ℝ^d)` and back -/

/-- Traces do not change under the identification of `L²(ℝ^d; ℂ¹)` with `L²(ℝ^d)`. -/
theorem formTrace_scalarOp {γ : OneBody d 1 →L[ℂ] OneBody d 1} (h : 0 ≤ γ)
    (q : Loc.L2 d → ℝ≥0∞) :
    formTrace (Loc.scalarOp γ) q = formTrace γ fun f => q (Loc.spinOne d f) :=
  formTrace_unitary (Loc.spinOne d) h q

/-- The mass in `E`. -/
theorem massIn_eq_mu {κ : Type} (b : HilbertBasis κ ℂ (Loc.L2 d))
    {γ : OneBody d 1 →L[ℂ] OneBody d 1} (h : 0 ≤ γ) {E : Set (Pos d)} (hE : MeasurableSet E) :
    massIn γ E = mu b (opSqrt (Loc.scalarOp γ)) E := by
  rw [← formTrace_eq_mu b _ hE, formTrace_scalarOp h]
  simp only [Loc.lintegral_spinOne]; rfl

/-- `γ` commutes with the lattice also as an operator on `L²(ℝ^d)`. -/
theorem commLatt_scalarOp {γ : OneBody d 1 →L[ℂ] OneBody d 1}
    (h : ∀ (k : Fin d → ℤ) f, γ (shift (latticeVec Λ k) f) = shift (latticeVec Λ k) (γ f)) :
    CommLatt Λ (Loc.scalarOp γ) := fun a f => by
  obtain ⟨f, rfl⟩ := (Loc.spinOne d).surjective f
  rw [← Loc.spinOne_shift]
  simp only [Loc.scalarOp, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    LinearIsometryEquiv.symm_apply_apply]
  rw [← Loc.spinOne_shift, ← Loc.latticeVec_eq, h]

/-- The energy per cell. -/
theorem kineticPerCell_eq_muGrad (hΛ : 0 < Λ) {κ : Type} [Countable κ]
    (b : HilbertBasis κ ℂ (Loc.L2 d)) {γ : OneBody d 1 →L[ℂ] OneBody d 1} (h : 0 ≤ γ)
    (hc : CommLatt Λ (Loc.scalarOp γ)) : kineticPerCell Λ γ =
      muGrad b (opSqrt (Loc.scalarOp γ)) (Geom.cell d (.periodic Λ)) := by
  refine Eq.trans ?_ (Loc.cellEnergy_eq (Loc.isTiling_geomCell hΛ) (Loc.isBounded_geomCell Λ)
    (unitary_conj_nonneg (Loc.spinOne d) h) hc b)
  change _ = formTrace (Loc.scalarOp γ) _
  rw [formTrace_scalarOp h]
  simp only [Loc.dirichletOn_spinOne]; rfl

/-- A projection on `L²(ℝ^d)` that commutes with the lattice and has the density `ρ` is admissible
for the determinants. -/
theorem kineticDetE_le (hΛ : 0 < Λ) {κ : Type} [Countable κ] (b : HilbertBasis κ ℂ (Loc.L2 d))
    {P : Loc.L2 d →L[ℂ] Loc.L2 d} (P0 : 0 ≤ P) (P1 : P ≤ 1) (PP : P * P = P) (Pc : CommLatt Λ P)
    {ρ : Pos d → ℝ} (hρ : ∀ E, MeasurableSet E → Bornology.IsBounded E →
      mu b P E = ∫⁻ x in E, ENNReal.ofReal (ρ x)) :
    kineticDetE (.periodic Λ) ρ ≤ muGrad b P (Geom.cell d (.periodic Λ)) := by
  have p0 : 0 ≤ Loc.vectorOp P := unitary_conj_nonneg (Loc.spinOne d).symm P0
  have sq : opSqrt P = P := opSqrt_unique PP P0
  have adm : AdmissiblePeriodic Λ (Loc.vectorOp P) ρ := by
    refine ⟨p0, unitary_conj_le_one (Loc.spinOne d).symm P1, fun k f => ?_, fun E hE hEb => ?_⟩
    · refine (Loc.spinOne d).injective ?_
      rw [Loc.spinOne_shift]
      simp only [Loc.vectorOp, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        LinearIsometryEquiv.apply_symm_apply, Loc.spinOne_shift, Loc.latticeVec_eq]
      exact Pc k _
    · rw [massIn_eq_mu b p0 hE, Loc.scalarOp_vectorOp, sq, hρ E hE hEb]
  have idem : Loc.vectorOp P * Loc.vectorOp P = Loc.vectorOp P := by
    refine ContinuousLinearMap.ext fun f => (Loc.spinOne d).injective ?_
    change Loc.spinOne d ((Loc.spinOne d).symm (P (Loc.spinOne d ((Loc.spinOne d).symm
      (P (Loc.spinOne d f)))))) = Loc.spinOne d ((Loc.spinOne d).symm (P (Loc.spinOne d f)))
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      ← mul_apply_eq_comp, PP]
  refine (iInf₂_le_of_le (Loc.vectorOp P) adm (iInf_le _ idem)).trans_eq ?_
  rw [kineticPerCell_eq_muGrad hΛ b p0 (by rwa [Loc.scalarOp_vectorOp]), Loc.scalarOp_vectorOp, sq]

/-! ## The limits `M → ∞` and `δ → 0` -/

/-- If `x ≤ (1+δ) J + (1+1/δ) (2π/(ΛM))² m` for all `δ > 0` and `M ≥ 1`, and `J`, `m` are finite,
then `x ≤ J`. -/
theorem le_of_forall_bound {x J m : ℝ≥0∞} (hJ : J ≠ ⊤) (hm : m ≠ ⊤)
    (h : ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, 0 < M → x ≤ ENNReal.ofReal (1 + δ) * J +
      ENNReal.ofReal ((1 + 1 / δ) * (2 * Real.pi * (1 / (Λ * M))) ^ 2) * m) : x ≤ J := by
  have lim1 (δ : ℝ) (hδ : 0 < δ) : x ≤ ENNReal.ofReal (1 + δ) * J := by
    have t1 : Tendsto (fun M : ℕ => (1 + 1 / δ) * (2 * Real.pi * (1 / (Λ * M))) ^ 2) atTop
        (𝓝 0) := by
      have h2 : Tendsto (fun M : ℕ => 1 / (Λ * M)) atTop (𝓝 0) := by
        have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / Λ)
        rw [mul_zero] at this
        exact this.congr fun M => by rw [one_div_mul_one_div]
      simpa using ((h2.const_mul (2 * Real.pi)).pow 2).const_mul (1 + 1 / δ)
    have t2 := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal t1) (.inr hm)).const_add
      (ENNReal.ofReal (1 + δ) * J)
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at t2
    exact ge_of_tendsto t2 ((eventually_gt_atTop 0).mono fun M hM => h δ hδ M hM)
  have t3 : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ) * J) (𝓝[>] 0) (𝓝 J) := by
    have h2 : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 (1 + 0)) :=
        (by fun_prop : Continuous fun δ : ℝ => 1 + δ).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (.inr hJ)
  exact ge_of_tendsto t3 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using lim1 δ hδ)

end PerDet

open PerDet in
/-- **Per cell, determinants have exactly the energy of mixed states**: `T_S(ρ) = T(ρ)` for every
`d ≥ 1`, every `Λ > 0` and every `ρ`. -/
theorem periodicEquality : PeriodicEquality := fun d hd Λ hΛ ρ => by
  refine le_antisymm (le_iInf₂ fun γ hγ => ?_) (le_iInf₂ fun P hP => le_iInf fun _ =>
    iInf₂_le P hP)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Loc.L2 d)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Loc.L2 d) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  have g0 : 0 ≤ Loc.scalarOp γ := unitary_conj_nonneg (Loc.spinOne d) hγ.nonneg
  have g1 : Loc.scalarOp γ ≤ 1 := unitary_conj_le_one (Loc.spinOne d) hγ.le_one
  have gc : CommLatt Λ (Loc.scalarOp γ) := commLatt_scalarOp hγ.comm_shift
  rw [kineticPerCell_eq_muGrad hΛ b hγ.nonneg gc]
  rcases eq_or_ne (muGrad b (opSqrt (Loc.scalarOp γ)) (Geom.cell d (.periodic Λ))) ⊤ with hJ | hJ
  · rw [hJ]; exact le_top
  have hm := mu_ne_top hΛ b g0 g1 gc hJ
  refine le_of_forall_bound (Λ := Λ) hJ hm fun δ hδ M hM => ?_
  obtain ⟨P, P0, P1, PP, Pc, Pd, Pe⟩ := exists_rounding hd hΛ g0 g1 gc b hδ hM
  refine (kineticDetE_le hΛ b P0 P1 PP Pc fun E hE hEb => ?_).trans Pe
  rw [Pd E hE, ← massIn_eq_mu b hγ.nonneg hE, hγ.density E hE hEb]

end NextOrder

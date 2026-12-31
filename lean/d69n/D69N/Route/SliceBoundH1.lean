/-
D69N formalization, the route to `WitnessHartree`: node A13 of `BLUEPRINT.md`, the energy of a group
of electrons in `H¹`.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.StatementsStage2
public import D69N.Route.CoreDensity
public import D69N.Route.CoreEnergy
public import D69N.Route.SliceTransfer
public import D69N.Spectrum.FormSpace

/-!
# Node A13: energy of a group of electrons in `H¹`

`A13_SliceBoundH1_holds`: for `J_s ∈ H¹` (one for every spin configuration of `n` electrons),
antisymmetric in the electrons of `S`,
`E_Y(|S|) ∑_s ‖J_s‖² ≤ ½ ∑_s ∑_{j ∈ S} ‖∇_j J_s‖² + ∑_s ∫ coulOn Y S |J_s|²`.

## Proof

* `A13.gsE_mul_nSq_le_formOn`: the inequality for `J ∈ C_c^∞`.  This is the transfer A3 to the
  electrons of `S`, without reference states and without debit, applied to the definition of
  `E_Y(|S|)` in the form A1.
* A10 gives antisymmetric `J_m ∈ C_c^∞` with `J_m → J` in `L²` and `form_S(J_m) → form_S(J)`.  Both
  sides of the inequality for `J_m` converge.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n : ℕ}

namespace A13

/-- **Energy of a group, for test functions.**  Let `J ∈ C_c^∞` be antisymmetric in the electrons
of `S`.  Then `E_Y(|S|) ‖J‖² ≤ form_{Y,S}(J)`.  No symmetry in the other electrons is assumed. -/
theorem gsE_mul_nSq_le_formOn (Y : Finset E3) (S : Finset (Fin n))
    {J : Wavefn n} (hJ : Smooth J) (ha : AntisymmOn S J) :
    gsE S.card Y * nSq J ≤ formOn Y S J := by
  have h := A3_SliceTransfer_holds True n S.card 0 S rfl Y Set.univ (fun _ => 0) (gsE S.card Y) 0
    (fun i => i.elim0) measurable_const ⟨0, by simp⟩ (fun i => i.elim0)
    (fun f hf hf' _ => by
      simpa [mean] using D69N.gsE_mul_nSq_le_formOn Y hf (hf' trivial))
    J hJ (fun _ => ha) (fun s x _ j _ => trivial)
  simpa [mean] using h

/-- If `J_m → J` in `L²` for every spin configuration, then `‖J_m‖² → ∑_s ‖J_s‖²`. -/
theorem tendsto_nSq {J : Spin n → H1Fun n} {Jm : ℕ → Wavefn n} (hs : ∀ m, Smooth (Jm m))
    (h : ∀ s, Filter.Tendsto (fun m => eLpNorm (Jm m s - (J s).ψ) 2 volume) Filter.atTop
      (nhds 0)) : Filter.Tendsto (fun m => nSq (Jm m)) Filter.atTop (nhds (∑ s, (J s).nSq)) := by
  refine tendsto_finsetSum _ fun s _ => ?_
  have hc : Filter.Tendsto (fun m => ((hs m s).memLp_two).toLp (Jm m s)) Filter.atTop
      (nhds ((J s).ψ_memLp.toLp (J s).ψ)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h s
  have h2 := hc.norm.pow 2
  simp only [norm_toLp_sq] at h2
  exact h2

end A13

/-- **Node A13, energy of a group of electrons in `H¹`.**  Let `J_s ∈ H¹` (one for every spin
configuration of `n` electrons) be antisymmetric in the electrons of `S`.  Then
`E_Y(|S|) ∑_s ‖J_s‖² ≤ ½ ∑_s ∑_{j ∈ S} ‖∇_j J_s‖² + ∑_s ∫ coulOn Y S |J_s|²`. -/
theorem A13_SliceBoundH1_holds : A13_SliceBoundH1 := by
  intro n Y S J ha
  obtain ⟨Jm, h1, h2, -, h4, -, h6⟩ := A10_CoreDensity_holds n J
  exact le_of_tendsto_of_tendsto ((A13.tendsto_nSq h1 h4).const_mul _) (h6 Y S)
    (.of_forall fun m => A13.gsE_mul_nSq_le_formOn Y S (h1 m) (h2 S ha m))

end D69N

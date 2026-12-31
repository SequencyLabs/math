import Results.Wall.Defs

/-! Package A24: assembling a situation from its data.  The conclusion speaks only of quantities
that do not mention the number of electrons of the situation. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Molecule H1State)

noncomputable section

namespace Results.Wall.ExtractAux

/-- A situation with given data, and its mean and tests. -/
theorem exists_sit (P : Par) {n r k : ℕ} (mol : Molecule) (mem : P.c.Mem (n + 2) mol)
    (free : ∀ m, 10 * P.ρ ≤ ‖mol.pos m‖) (γ : ℝ) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 4)
    (W : Wins P.ρ) (j : Fin W.m) (pj : W.p j = 0)
    (far : ∀ i, i ≠ j → Disjoint (win P.ρ (W.p i)) P.K) (ξ : ℝ) (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1)
    (ψ ζ : Fin r → H1State (n + 2)) (unit : ∑ a, (ψ a).normSq = 1)
    (eq : ∀ (a : Fin r) (v : H1State (n + 2)),
      (molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).form v (ψ a)
        - ((molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf : ℂ) * inner ℂ v.toL2 (ψ a).toL2
        = inner ℂ v.toL2 (ζ a).toL2)
    (ζ1 : ∑ a, (ζ a).normSq ≤ ξ ^ 2)
    (ζ2 : ∑ a, ((molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).en (ζ a)
        - (molHam mol (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf * (ζ a).normSq) ≤ ξ ^ 2)
    (hmean : 2 ≤ ∑ a, avg (cnt P.K) (ψ a).ψ) (U : ℕ → Test P.ρ) (b : ℝ)
    (htest : ∀ α < k,
      ∑ a, (inner ℂ (ψ a).toL2 ((U α).op 0 (n + 2) (ψ a).toL2) : ℂ).re ≤ b) :
    ∃ S : Sit P, S.γ = γ ∧ S.ξ = ξ ∧ 2 ≤ S.mean (cnt P.K) ∧ ∀ α < k, S.test (U α) ≤ b :=
  by
  refine ⟨{ n := n, mol := mol, mem := mem, free := free, γ := γ, γ0 := γ0, γ1 := γ1, W := W,
            j := j, pj := pj, far := far, ξ := ξ, ξ0 := ξ0, ξ1 := ξ1, r := r, ψ := ψ, ζ := ζ,
            unit := unit, eq := ?_, ζ1 := ζ1, ζ2 := ?_ }, ?_, ?_, ?_, ?_⟩
  · exact eq
  · exact ζ2
  · rfl
  · rfl
  · exact hmean
  · intro α hα
    have h := htest α hα
    unfold Sit.test
    dsimp only
    -- at default transparency the unifier unfolds the inner product for a very long time
    with_reducible exact h

end Results.Wall.ExtractAux

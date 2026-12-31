import Results.DiluteGas.Replace
import Results.DiluteGas.Spins
import Results.DiluteGas.Stability.Mean
import Results.DiluteGas.Limit.Glue

/-! Package C17, fourth helper: the filler state (PROOF-2, 6.2), from the replacement of particles
(C4), the products for `q` spin states (C6) and the mean over configurations (C14).  The proofs are
those of `exists_state_of_points` and `exists_filler` in the plan, repeated here from the finished
packages only. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Limit

/-- The filler statement holds. -/
theorem filler : Filler := by
  obtain ⟨C₂, hC, H⟩ := exists_replace
  refine ⟨C₂ * 2000 ^ 2 + 1, ?_⟩
  intro q M S h hq hM hR hS hh
  obtain ⟨x, hx, -, hx0⟩ := Stab.exists_config hM hR.meas hR.bdd hR.vol
  obtain ⟨Q, ψ, hP, he⟩ :=
    exists_bumps hR.meas hR.bdd hx (b := 2 * (1 / 2000)) (by positivity) one_pos h
  obtain ⟨Q', ψ', hP', -, hF, he'⟩ :=
    H (s := 1 / 2000) (w := 0) (γ := 0) (F := Finset.univ) hR hS
      (fun _ => continuous_const) (fun _ _ => le_rfl) (by norm_num) (by norm_num) (by norm_num)
      hh hP (by simp) (fun i _ t _ => .inl le_rfl)
  rw [Finset.empty_union] at hP' he'
  have hK : ∀ i, IsCompact (Q' i) := hP'.compact
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_qstate hq hP'.unit1 (fun i => (hK i).isClosed)
    (fun i j hij => Set.disjoint_left.2 fun u hu hv => by
      have := hP'.sep i (Finset.mem_univ _) j (Finset.mem_univ _) hij u hu u hv
      norm_num at this) hP'.supp
  refine ⟨Ψ, h1, ⟨⋃ i, Q' i, isCompact_iUnion hK, Set.iUnion_subset fun i => ?_, h2⟩, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := hF i (Finset.mem_univ _)
    rwa [hc]
  have e : extW S (0 : Fin M → E3 → ℝ) Finset.univ = jell S := by
    funext y; simp [extW]
  rw [e] at he'
  rw [h3 h (jell S) (jell_comp_perm S) (integrable_jell hR.meas hR.bdd hP'.unit1.test)]
  simp only [Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at he'
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have p : 0 ≤ C₂ * M := by positivity
  have p2 : 0 ≤ h ^ 2 * M := by positivity
  have p3 := mul_nonneg p (sq_nonneg h)
  have e1 : (M : ℝ) * (C₂ * ((1 / 2000) ^ 2 + h ^ 2 / (1 / 2000) ^ 2))
      = (1 / 2000) ^ 2 * (C₂ * M) + 2000 ^ 2 * (C₂ * M * h ^ 2) := by ring
  have e2 : (C₂ * 2000 ^ 2 + 1) * (1 + h ^ 2) * M
      = 2000 ^ 2 * (C₂ * M) + 2000 ^ 2 * (C₂ * M * h ^ 2) + M + h ^ 2 * M := by ring
  rw [e1] at he'
  rw [e2]
  linarith

end Results.DiluteGas.Limit

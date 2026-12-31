import Results.Exchange.GroundState.Positive
import Results.Exchange.GroundState.Sup

/-! Package B5 of `notes/B/PLAN.md`: the ground state (Lemmas 2 and 3, corollary of Lemma 5). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Lemma 3. -/
theorem form_pos (hn : n = 2 ∨ n = 3) : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ w : H1Fun n, (∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) →
      (E1 C a + 1 / 10) * w.nSq ≤ sform (pot1 C a) w :=
  GS.form_pos' hn

/-- Lemma 2, existence. -/
theorem exists_ground (hn : n = 2 ∨ n = 3) : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    Nonempty (Ground C a) := by
  obtain ⟨A, hA⟩ := GS.gapped hn
  filter_upwards [hA] with a ha C hC
  exact GS.nonempty_ground (ha C hC)

/-- Lemma 2, distance from the product of the atomic functions. -/
theorem ground_close (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ G : Ground C a, ∫ x, (G.φ x - Uprod C x) ^ 2 ≤ A * a ^ (-(4 / 3) : ℝ) := by
  obtain ⟨A, _, h⟩ := GS.ground_close' hn
  exact ⟨A, h⟩

/-- The corollary: `φ` is bounded, and `φ/U` is close to `1` on `K_s`. -/
theorem ground_sup (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ G : Ground C a, (∀ᵐ x, G.φ x ≤ A) ∧
      ∀ᵐ x, x ∈ Ks C a → |G.φ x - Uprod C x| ≤ (√a)⁻¹ * Uprod C x :=
  GS.ground_sup' hn

end Results.Exchange

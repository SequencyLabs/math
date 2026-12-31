import Results.Wall.PairDeriv.Even
import Results.Wall.PairDeriv.Polar

/-! The off-diagonal second order bound. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-- The support condition passes to linear combinations. -/
theorem Supp.comb {ρ X : ℝ} {w v : ZState r n} (hw : Supp ρ X w) (hv : Supp ρ X v) (c : ℂ) :
    Supp ρ X (comb w v c) := by
  intro l z h
  by_cases h1 : w.w l z = 0
  · refine hv l z fun h2 => h ?_
    change w.w l z + c * v.w l z = 0
    rw [h1, h2, mul_zero, add_zero]
  · exact hw l z h1

/-- Lemma 9.1 (iii). -/
theorem even_bound {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u) (r₀ : ℝ),
      0 < r₀ → r₀ ≤ ρ → ∀ w w' : ZState r n,
        (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ r₀ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
        (∀ l z, w'.w l z ≠ 0 → ‖z 0‖ ≤ r₀ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
          ‖∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
              * (starRingEnd ℂ (w.w l z) * w'.w l z)‖
            ≤ C * r₀ ^ 2 * Real.sqrt (A.q (fun _ => 0) w) * Real.sqrt (A.q (fun _ => 0) w') := by
  obtain ⟨C, hC, h⟩ := diag_bound (R := R) (C₁ := C₁) hρ hK
  refine ⟨C, hC, fun ε r n u A r₀ hr₀ hr₀ρ w w' hw hw' => ?_⟩
  have h1 := h ε r n u A r₀ hr₀ hr₀ρ w hw
  have h2 := h ε r n u A r₀ hr₀ hr₀ρ w' hw'
  have hc : ∀ c : ℂ, _ := fun c => h ε r n u A r₀ hr₀ hr₀ρ (comb w w' c) (Supp.comb hw hw' c)
  refine polar_bound (D := Dw A.mol) (measurable_Dw A.mol) w w' h1.2.1 h2.2.1
    (fun c l => (hc c).2.1 l) (mul_nonneg hC (sq_nonneg r₀)) h1.1 h2.1 fun c => ?_
  refine (add_le_add (hc c).2.2 (hc (-c)).2.2).trans (le_of_eq ?_)
  rw [← mul_add, q_par A measurable_const w w' c]

end Results.Wall.PD

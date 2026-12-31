import Results.DiluteGas.Stability.Lower
import Results.DiluteGas.Stability.Mean
import Results.DiluteGas.Background
import Results.DiluteGas.Points
import Results.DiluteGas.Regions

/-! Package C14 of `notes/C/PLAN.md`: stability, good configurations, and the filler state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- Stability: the classical energy in the ball is at least `-C N`. -/
theorem stability : ∃ C : ℝ, ∀ {N : ℕ} (x : Pos N), Function.Injective x →
    -(C * N) ≤ jell (droplet N 1) x := by
  obtain ⟨C, H⟩ := Stab.jell_lower
  exact ⟨C, fun x hx => H Metric.isOpen_ball.measurableSet Metric.isBounded_ball x hx⟩

/-- A region of volume `M` contains `M` distinct points with `U_S ≤ 0`. -/
theorem exists_points {M : ℕ} (hM : 1 ≤ M) {S : Set E3} (hS : Region S M) :
    ∃ x : Pos M, Function.Injective x ∧ (∀ i, x i ∈ S) ∧ jell S x ≤ 0 :=
  Stab.exists_config hM hS.meas hS.bdd hS.vol

/-- Every roomy region carries a state with energy of order its volume. -/
theorem exists_filler : ∃ C : ℝ, ∀ {q M : ℕ} {S : Set E3} {h : ℝ}, 1 ≤ q → 1 ≤ M → Region S M →
    Roomy S → 0 ≤ h → ∃ Ψ : (Fin M → Fin q) → Pos M → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ interior S ∧ InSet T Ψ) ∧
      enS h (jell S) Ψ ≤ C * (1 + h ^ 2) * M := by
  obtain ⟨C₂, hC, H⟩ := exists_state_of_points
  refine ⟨C₂ * 2000 ^ 2 + 1, ?_⟩
  intro q M S h hq hM hR hS hh
  obtain ⟨x, hx, -, hx0⟩ := exists_points hM hR
  obtain ⟨Ψ, h1, h2, h3⟩ := H (s := 1 / 2000) (δ := 1) hq hR hS hx (by norm_num) le_rfl hh one_pos
  refine ⟨Ψ, h1, h2, h3.trans ?_⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have p : 0 ≤ C₂ * M := by positivity
  have p2 : 0 ≤ h ^ 2 * M := by positivity
  have p3 := mul_nonneg p (sq_nonneg h)
  have e1 : C₂ * ((1 / 2000) ^ 2 + h ^ 2 / (1 / 2000) ^ 2) * M
      = (1 / 2000) ^ 2 * (C₂ * M) + 2000 ^ 2 * (C₂ * M * h ^ 2) := by ring
  have e2 : (C₂ * 2000 ^ 2 + 1) * (1 + h ^ 2) * M
      = 2000 ^ 2 * (C₂ * M) + 2000 ^ 2 * (C₂ * M * h ^ 2) + M + h ^ 2 * M := by ring
  rw [e1, e2]
  linarith

/-- `u_N` is of order `N`. -/
theorem abs_classicalEnergy_le : ∃ C : ℝ, ∀ N : ℕ, |classicalEnergy N| ≤ C * N := by
  obtain ⟨C, hC⟩ := stability
  refine ⟨max C 0, fun N => ?_⟩
  have hG := isGLB_classicalEnergy N
  have h1 : -(C * N) ≤ classicalEnergy N := hG.2 (by
    rintro _ ⟨x, hx, rfl⟩
    rw [potential_eq_jell]
    exact hC x hx.1)
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) hN
  have h3 := mul_nonneg (le_max_right C 0) hN
  have h4 : classicalEnergy N ≤ 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · refine hG.1 ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
      simp [potential, droplet, radius]
    · obtain ⟨x, hx, hxS, hx0⟩ := exists_points hN1 (region_droplet N)
      refine (hG.1 ⟨x, ⟨hx, fun i => (mem_ball_zero_iff.1 (hxS i)).le⟩, rfl⟩).trans ?_
      rwa [potential_eq_jell]
  rw [abs_le]
  constructor <;> linarith

end Results.DiluteGas

module

public import NextOrder.Dynamics.Hamiltonian

/-!
# The potentials of the paper, and `FlowWellPosed`

For `ρ` in one of the two classes the potential `W = (ρ/L₀)^{2/d}` is smooth, positive, bounded, and
in the periodic case periodic.  So the flow exists, is unique, smooth, conserves the energy and
commutes with the lattice translations.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {ρ W : Pos d → ℝ}

theorem L0_pos (d : ℕ) : 0 < L0 d := by
  unfold L0
  have : 0 < volume.real (Metric.ball (0 : Pos d) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  positivity

/-- A continuous `Λℤ^d`-periodic function is bounded from above. -/
theorem bddAbove_of_periodic {Λ : ℝ} (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : Continuous f)
    (hp : Geom.Invariant f (.periodic Λ)) : ∃ B, ∀ x, f x ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : Pos d) (√d * Λ)) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B, fun x => ?_⟩
  have h1 := hp (fun i => -⌊x i / Λ⌋) x
  rw [← h1]
  refine (le_abs_self _).trans (hB _ ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have h2 : ∀ i, ‖(x + latticeVec Λ fun i => -⌊x i / Λ⌋ : Pos d) i‖ ^ 2 ≤ Λ ^ 2 := fun i => by
    have e : (x + latticeVec Λ fun i => -⌊x i / Λ⌋ : Pos d) i = Λ * Int.fract (x i / Λ) := by
      simp only [latticeVec, PiLp.add_apply, Int.fract]
      push_cast; field_simp; ring
    rw [e, Real.norm_eq_abs, sq_abs]
    have h3 := Int.fract_nonneg (x i / Λ)
    have h4 := (Int.fract_lt_one (x i / Λ)).le
    have h5 : Λ * Int.fract (x i / Λ) ≤ Λ * 1 := by gcongr
    have h6 : 0 ≤ Λ * Int.fract (x i / Λ) := by positivity
    nlinarith
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ.le]

theorem bdd_of_inClass (h : InClass g ρ) : ∃ B, ∀ x, ρ x ≤ B := by
  cases g with
  | whole => exact h.geom.1
  | periodic Λ => exact bddAbove_of_periodic h.geom.1 h.smooth.continuous h.geom.2

/-- For `ρ` in one of the two classes the potential satisfies the assumptions of this folder. -/
theorem isPotential_of_inClass (h : InClass g ρ) : IsPotential (potential ρ) := by
  have hL := L0_pos d
  have hpos : ∀ x, 0 < ρ x / L0 d := fun x => div_pos (h.pos x) hL
  refine ⟨?_, fun x => Real.rpow_pos_of_pos (hpos x) _, ?_⟩
  · exact (h.smooth.div_const _).rpow_const_of_ne fun x => (hpos x).ne'
  · obtain ⟨B, hB⟩ := bdd_of_inClass h
    refine ⟨(B / L0 d) ^ (2 / d : ℝ), fun x => ?_⟩
    have := hB x
    exact Real.rpow_le_rpow (hpos x).le (by gcongr) (by positivity)

theorem invariant_potential (h : InClass g ρ) : g.Invariant (potential ρ) := by
  cases g with
  | whole => trivial
  | periodic Λ => intro k x; simp only [potential, h.geom.2 k x]

/-- The gradient of a periodic function is periodic. -/
theorem gradient_add_of_periodic {a : Pos d} (h : ∀ x, W (x + a) = W x) (x : Pos d) :
    gradient W (x + a) = gradient W x := by
  have h1 : fderiv ℝ W (x + a) = fderiv ℝ W x := by
    rw [← fderiv_comp_add_right]
    congr 1; funext y; exact h y
  simp only [gradient, h1]

/-- The flow commutes with the translations under which `W` is invariant. -/
theorem flow_translate (hW : IsPotential W) {a : Pos d} (h : ∀ x, W (x + a) = W x) (t : ℝ)
    (z : Phase d) : flow W t (z.1 + a, z.2) = ((flow W t z).1 + a, (flow W t z).2) := by
  have h1 := flow_equivariant hW (fun z => z + (a, 0)) (.id ℝ (Phase d)) 1
    (fun z => (hasFDerivAt_id z).add_const _)
    (fun z => by simp [hamField, gradient_add_of_periodic h]) t z
  have e : ∀ z : Phase d, z + (a, 0) = (z.1 + a, z.2) := fun z => by ext <;> simp
  simpa only [one_mul, e] using h1

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- The proposition `FlowWellPosed` of the statement file. -/
theorem flowWellPosed : FlowWellPosed := by
  intro d _ g ρ h
  have hW := isPotential_of_inClass h
  refine ⟨hW.smooth, fun z => ?_, hW.flow_spec, ?_, fun t z => ham_flow hW t z, ?_⟩
  · obtain ⟨γ, h1, h2⟩ := hW.exists_trajectory z
    exact ⟨γ, ⟨h1, h2⟩, fun γ' h' => hW.trajectory_unique h'.1 h1 (h'.2.trans h2.symm)⟩
  · exact contDiff_flow hW.isGlobalFlow hW.contDiff_field_infty
  · rintro Λ rfl k t z
    exact flow_translate hW (invariant_potential h k) t z

end NextOrder

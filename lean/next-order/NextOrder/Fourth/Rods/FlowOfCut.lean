module

public import NextOrder.Fourth.DefsRods
public import NextOrder.Stub.D1

/-!
# The flow of `|p|² - W` is a trajectory of `m(p) - W` (node N10)

Let `(q_t,p_t) = Φ^t z` for the flow of `H = |p|² - W`.  The energy is constant, so
`|p_t|² = H(z) + W(q_t)`, and this is at most `K²` by hypothesis.  In the closed ball `|p| ≤ K` one
has `∇m(p) = 2p`: inside the ball because `m = |p|²` there, on the sphere by continuity.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R7

/-- The energy is constant along the flow. -/
theorem energyH_flow {W : Pos d → ℝ} (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    energyH W (flow W t z) = energyH W z := Dyn.ham_flow hW t z

/-- `|p_t|² = H(z) + W(q_t)`. -/
theorem norm_sq_flow {W : Pos d → ℝ} (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    ‖(flow W t z).2‖ ^ 2 = energyH W z + W (flow W t z).1 := by
  have h := energyH_flow hW t z
  rw [← h, energyH]; ring

/-- `∇m(p) = 2p` in the closed ball where `m(p) = |p|²`. -/
theorem gradient_m_of_le {B : ℝ} (C : Cut d B) {p : Pos d} (hp : ‖p‖ ≤ C.K) :
    gradient C.m p = (2 : ℝ) • p := by
  have h1 : Continuous (gradient C.m) :=
    (Dyn.contDiff_gradient (n := 1) (C.m_smooth.of_le (by norm_cast))).continuous
  have h2 : EqOn (gradient C.m) (fun p => (2 : ℝ) • p) (Metric.ball 0 C.K) := fun q hq =>
    C.gradient_m (by simpa using hq)
  have h3 := h2.closure h1 (continuous_const_smul (2 : ℝ))
  rw [closure_ball _ C.K_pos.ne'] at h3
  exact h3 (by simpa using hp)

end R7

/-- The flow of `|p|² - W` is a trajectory of `m(p) - W` as long as `|p| ≤ K`. -/
theorem traj_flow {B : ℝ} (C : Cut d B) {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d}
    (hz : ∀ x, energyH W z + W x ≤ C.K ^ 2) :
    Traj C.m W (fun t => (flow W t z).1) (fun t => (flow W t z).2) := by
  have h := (Dyn.isGlobalFlow hW).hasDerivAt
  refine ⟨fun t => ?_, fun t => (h t z).snd⟩
  have h1 : ‖(flow W t z).2‖ ≤ C.K := by
    refine (sq_le_sq₀ (norm_nonneg _) C.K_pos.le).1 ?_
    rw [R7.norm_sq_flow hW]; exact hz _
  rw [R7.gradient_m_of_le C h1]
  exact (h t z).fst

end NextOrder.Fourth.Rods

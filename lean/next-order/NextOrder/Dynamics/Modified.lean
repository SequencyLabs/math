module

public import NextOrder.Dynamics.Nodes

/-!
# The flow of the cut-off Hamiltonian `m(p) - U(x)`, and short periods

* `isGlobalFlow_flowM`: `flowM m U` is the global flow of `(∇m(p), ∇U(x))` if `m` and `U` have
  bounded derivatives;
* `flowM_eq_flow`: on the energy surface `|p|² = W(x)` the momentum stays in the ball where
  `m(p) = |p|²`, so the flows of `m(p) - W(x)` and of `|p|² - W(x)` agree there;
* `exists_period_ge`: for a periodic potential the periods of the closed orbits are bounded from
  below by a positive constant.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Dyn

/-- The norm of the gradient is the norm of the first derivative. -/
theorem norm_gradient_eq (f : Pos d → ℝ) (x : Pos d) :
    ‖gradient f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one]

theorem _root_.NextOrder.CbB.gradient_norm_le {B : ℕ → ℝ} {f : Pos d → ℝ} (hf : CbB 1 B f)
    (x : Pos d) : ‖gradient f x‖ ≤ B 1 := by
  rw [norm_gradient_eq]
  simpa using hf.bound 1 x

/-- The functions `f` with bounded derivatives of every order are in a bounded set of `C_b^∞`. -/
theorem exists_cbB {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) : ∃ B : ℕ → ℝ, CbB 1 B f := by
  choose B hB using h
  exact ⟨B, hf, fun n x => by rw [one_pow, one_mul]; exact hB n x⟩

theorem contDiff_two_of_smooth {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
  mod_cast contDiff_infty.1 hf 2

/-- For `m`, `U` with bounded gradients every point lies on a trajectory of `(∇m(p), ∇U(x))` that
exists for all times, and `flowM` is one. -/
theorem flowM_spec {m U : Pos d → ℝ} (hm : ContDiff ℝ 2 m) (hU : ContDiff ℝ 2 U) {B : ℝ}
    (hmB : ∀ p, ‖gradient m p‖ ≤ B) (hUB : ∀ x, ‖gradient U x‖ ≤ B) (z : Phase d) :
    (∀ t, HasDerivAt (fun t => flowM m U t z) (fieldM m U (flowM m U t z)) t) ∧
      flowM m U 0 z = z := by
  have hv : ContDiff ℝ 1 (sepField m U) :=
    contDiff_sepField (by exact_mod_cast hm) (by exact_mod_cast hU)
  have h : ∃ γ : ℝ → Phase d, (∀ t, HasDerivAt γ (fieldM m U (γ t)) t) ∧ γ 0 = z := by
    obtain ⟨γ, h0, h1⟩ := exists_integralCurve hv
      (.of_bounded B fun z => max_le (hmB z.2) (hUB z.1)) z
    exact ⟨γ, h1, h0⟩
  simp only [flowM, dite_eq_left h]
  exact h.choose_spec

/-- The flow of `m(p) - U(x)` for functions of class `C²` with bounded gradients. -/
theorem isGlobalFlow_flowM_of_bounded {m U : Pos d → ℝ} (hm : ContDiff ℝ 2 m)
    (hU : ContDiff ℝ 2 U) {B : ℝ} (hmB : ∀ p, ‖gradient m p‖ ≤ B)
    (hUB : ∀ x, ‖gradient U x‖ ≤ B) : IsGlobalFlow (fieldM m U) (flowM m U) :=
  isGlobalFlow_sepField hm hU hmB hUB (fun z => (flowM_spec hm hU hmB hUB z).2)
    fun z => (flowM_spec hm hU hmB hUB z).1

/-- A4, B2.  The flow of `m(p) - U(x)`. -/
theorem isGlobalFlow_flowM {B : ℕ → ℝ} {m U : Pos d → ℝ} (hm : CbB 1 B m) (hU : CbB 1 B U) :
    IsGlobalFlow (fieldM m U) (flowM m U) :=
  isGlobalFlow_flowM_of_bounded (contDiff_two_of_smooth hm.smooth)
    (contDiff_two_of_smooth hU.smooth) hm.gradient_norm_le hU.gradient_norm_le

/-- The flow of `m(p) - U(x)` is smooth in time and in the initial point. -/
theorem contDiff_flowM {B : ℕ → ℝ} {m U : Pos d → ℝ} (hm : CbB 1 B m) (hU : CbB 1 B U) :
    ContDiff ℝ ∞ fun q : ℝ × Phase d => flowM m U q.1 q.2 :=
  contDiff_flow (isGlobalFlow_flowM hm hU)
    (contDiff_sepField (hm.smooth.of_le (by simp)) (hU.smooth.of_le (by simp)))

/-- The flow of `m(p) - U(x)` is symplectic. -/
theorem isSympl_flowM {B : ℕ → ℝ} {m U : Pos d → ℝ} (hm : CbB 1 B m) (hU : CbB 1 B U) (t : ℝ)
    (z : Phase d) : IsSympl (fderiv ℝ (flowM m U t) z) :=
  isSympl_fderiv_sepFlow (mod_cast contDiff_infty.1 hm.smooth 3)
    (mod_cast contDiff_infty.1 hU.smooth 3) (isGlobalFlow_flowM hm hU) t z

/-- `∇|p|² = 2p`. -/
theorem gradient_norm_sq (p : Pos d) : gradient (fun p : Pos d => ‖p‖ ^ 2) p = (2 : ℝ) • p := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasStrictFDerivAt_norm_sq p).hasFDerivAt.congr_fderiv ?_
  ext v
  simp

/-- `∇m(p) = 2p` in the ball where `m(p) = |p|²`. -/
theorem _root_.NextOrder.Cut.gradient_m {B : ℝ} (C : Cut d B) {p : Pos d} (hp : ‖p‖ < C.K) :
    gradient C.m p = (2 : ℝ) • p := by
  have h : C.m =ᶠ[𝓝 p] fun p => ‖p‖ ^ 2 :=
    ((isOpen_lt continuous_norm continuous_const).eventually_mem hp).mono
      fun q hq => C.m_eq q (le_of_lt hq)
  rw [h.gradient_eq, gradient_norm_sq]

/-- On the energy surface the momentum is in the ball where `m(p) = |p|²`. -/
theorem _root_.NextOrder.Cut.norm_lt {B : ℝ} (C : Cut d B) (hB : ∀ x, W x ≤ B) {z : Phase d}
    (hz : z ∈ shell W) : ‖z.2‖ < C.K := by
  refine lt_of_pow_lt_pow_left₀ 2 C.K_pos.le ?_
  have h1 : ‖z.2‖ ^ 2 = W z.1 := hz
  linarith [hB z.1, C.gap]

/-- **On the shell the two flows agree**, also in a neighbourhood of every point of the shell, for
every fixed time. -/
theorem flowM_eventuallyEq_flow {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) (t : ℝ) : flowM C.m W t =ᶠ[𝓝 z] flow W t := by
  have hP : IsPotential W := hW.isPotential
  obtain ⟨B₁, h₁⟩ := exists_cbB C.m_smooth C.m_bounded
  obtain ⟨B₂, h₂⟩ := exists_cbB hW.W_smooth hW.W_bdd
  have hm := contDiff_two_of_smooth C.m_smooth
  have hU := contDiff_two_of_smooth hW.W_smooth
  have hΨ : IsGlobalFlow (fieldM C.m W) (flowM C.m W) :=
    isGlobalFlow_flowM_of_bounded hm hU (B := max (B₁ 1) (B₂ 1))
      (fun p => (h₁.gradient_norm_le p).trans (le_max_left _ _))
      fun x => (h₂.gradient_norm_le x).trans (le_max_right _ _)
  have hS : IsOpen {z : Phase d | ‖z.2‖ < C.K} :=
    isOpen_lt continuous_snd.norm continuous_const
  refine flow_congr_all (IsPotential.isGlobalFlow hP) hΨ
    (contDiff_sepField (by exact_mod_cast hm) (by exact_mod_cast hU)) hS (fun y hy => ?_)
    (fun s => C.norm_lt hW.upper ((flow_mem_shell hP s z).2 hz)) t
  simp only [hamField, fieldM, C.gradient_m hy]

/-- A6, RETURNS `T0_flow_eq`.  On the shell the two flows agree. -/
theorem flowM_eq_flow {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) (t : ℝ) : flowM C.m W t z = flow W t z :=
  (flowM_eventuallyEq_flow C hW hz t).eq_of_nhds

/-- The linearised flows agree on the shell. -/
theorem fderiv_flowM_eq_linFlow {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) (t : ℝ) : fderiv ℝ (flowM C.m W t) z = linFlow W t z :=
  (flowM_eventuallyEq_flow C hW hz t).fderiv_eq

/-! ### Periodic potentials -/

/-- A continuous positive function that is `Λℤ^d`-periodic is bounded from below by a positive
constant. -/
theorem exists_lower_of_periodic {Λ : ℝ} (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : Continuous f)
    (hp : Geom.Invariant f (.periodic Λ)) (h0 : ∀ x, 0 < f x) : ∃ b, 0 < b ∧ ∀ x, b ≤ f x := by
  obtain ⟨B, hB⟩ := bddAbove_of_periodic hΛ (hf.inv₀ fun x => (h0 x).ne')
    fun k x => congrArg Inv.inv (hp k x)
  have hB0 : 0 < B := (inv_pos.2 (h0 0)).trans_le (hB 0)
  exact ⟨B⁻¹, inv_pos.2 hB0, fun x => inv_le_of_inv_le₀ (h0 x) (hB x)⟩

/-- The gradient of a periodic smooth function is bounded. -/
theorem exists_norm_gradient_le {Λ : ℝ} (hΛ : 0 < Λ) {f : Pos d → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : Geom.Invariant f (.periodic Λ)) : ∃ G, 0 < G ∧ ∀ x, ‖gradient f x‖ ≤ G := by
  have hc : Continuous (gradient f) :=
    (contDiff_gradient (n := 0) (by simpa using hf)).continuous
  obtain ⟨G, hG⟩ := bddAbove_of_periodic hΛ hc.norm
    fun k x => congrArg norm (gradient_add_of_periodic (hp k) x)
  exact ⟨max G 1, lt_max_of_lt_right one_pos, fun x => (hG x).trans (le_max_left _ _)⟩

/-- C1, B1.  In the periodic case the periods are bounded from below. -/
theorem exists_period_ge {Λ : ℝ} (hW : Adm (.periodic Λ) W) :
    ∃ t₂, 0 < t₂ ∧ ∀ z ∈ closedPts W, t₂ ≤ period W z := by
  have hP := hW.toIsPotential
  obtain ⟨b, hb, h1⟩ := exists_lower_of_periodic hW.proper hP.smooth.continuous hW.invariant hP.pos
  obtain ⟨G, hG, h2⟩ := exists_norm_gradient_le hW.proper (IsPotential.contDiff_one hP) hW.invariant
  exact ⟨√b / G, by positivity, fun z hz =>
    le_period hP (Real.sqrt_pos.2 hb) hG (fun x => by rw [Real.sq_sqrt hb.le]; exact h1 x) h2 hz⟩

end Dyn

end NextOrder

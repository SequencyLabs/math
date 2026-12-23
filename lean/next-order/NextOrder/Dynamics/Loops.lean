module

public import NextOrder.Dynamics.ReturnFunctions
public import NextOrder.Dynamics.LevelSet

/-!
# Lemma 4.1: loops are closed orbits

For `σ`-almost every `z = (x,p)`: if the orbit of `z` returns to the position `x` at a time `t`,
then `Φ^t(z) = z`.  Proof: write `t = ϑ(z)` with a local return function.  At almost every point of
the set where `Φ^ϑ(z)` has the position `x`, also the derivative of this equation holds.  With
symplecticity and the conservation of energy it follows that the momentum at the return is `p` or
`-p`.  The value `-p` is impossible, because then the momentum would vanish at the time `t/2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

theorem continuousOn_shellMap (hW : Continuous W) :
    ContinuousOn (shellMap W) {y : Phase d | y.2 ≠ 0} := by
  have h1 : ContinuousOn (fun y : Phase d => √(W y.1)) {y : Phase d | y.2 ≠ 0} :=
    (Real.continuous_sqrt.comp (hW.comp continuous_fst)).continuousOn
  have h2 : ContinuousOn (fun y : Phase d => ‖y.2‖) {y : Phase d | y.2 ≠ 0} :=
    continuous_snd.norm.continuousOn
  have h3 : ContinuousOn (fun y : Phase d => √(W y.1) / ‖y.2‖) {y : Phase d | y.2 ≠ 0} :=
    h1.div h2 fun y hy => norm_ne_zero_iff.2 hy
  exact continuousOn_fst.prodMk (h3.smul continuousOn_snd)

/-- `Ω(X(Φ^t z), DΦ^t(z) a) = Ω(X(z), a)`: the derivative of the conservation of energy. -/
theorem omega_hamField_fderiv_flow (hW : IsPotential W) (t : ℝ) (z a : Phase d) :
    omega (hamField W (flow W t z)) (fderiv ℝ (flow W t) z a) = omega (hamField W z) a := by
  rw [← fderiv_flow_field hW.isGlobalFlow hW.contDiff_field_one t z]
  exact isSympl_linFlow hW t z _ _

/-- The derivative of `y ↦ Φ^{ϑ(y)}(ψ(y))`. -/
theorem hasFDerivAt_returnMap (hW : IsPotential W) {ψ : Phase d → Phase d}
    {P : Phase d →L[ℝ] Phase d} {y : Phase d} (hψ : HasFDerivAt ψ P y) {θ : Phase d → ℝ}
    (hθ : DifferentiableAt ℝ θ (ψ y)) :
    HasFDerivAt (fun y => flow W (θ (ψ y)) (ψ y))
      (((fderiv ℝ θ (ψ y)).comp P).smulRight (hamField W (flow W (θ (ψ y)) (ψ y))) +
        (fderiv ℝ (flow W (θ (ψ y))) (ψ y)).comp P) y := by
  have h1 := hasFDerivAt_flow hW.isGlobalFlow hW.contDiff_field_one (θ (ψ y)) (ψ y)
  have h2 : HasFDerivAt (fun y => (θ (ψ y), ψ y)) (((fderiv ℝ θ (ψ y)).comp P).prod P) y :=
    (hθ.hasFDerivAt.comp y hψ).prodMk hψ
  exact h1.comp y h2

/-- An orbit does not return with the opposite momentum. -/
theorem flow_ne_reversal (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W) (t : ℝ) :
    flow W t z ≠ reversal z := by
  intro h
  set u := flow W (t / 2) z with hu
  have h1 : flow W (t / 2) u = reversal z := by
    rw [hu, ← hW.isGlobalFlow.add, add_halves, h]
  have h2 : u = reversal u := by
    have h3 := flow_neg_flow hW (t / 2) u
    rw [h1, flow_reversal hW] at h3
    exact h3.symm
  have h4 : u.2 = -u.2 := congrArg Prod.snd h2
  have h5 : u ∈ shell W := (flow_mem_shell hW _ _).2 hz
  have h6 : (2 : ℝ) • u.2 = 0 := by
    rw [two_smul]; nth_rewrite 1 [h4]; exact neg_add_cancel _
  exact snd_ne_zero_of_mem_shell hW.pos h5 ((smul_eq_zero.1 h6).resolve_left two_ne_zero)

/-- The pointwise part of Lemma 4.1: if the derivative of the equation "position at the time `ϑ` is
`x`" holds at `y`, then the orbit is closed. -/
theorem closed_of_tangent (hW : IsPotential W) {y : Phase d} (hy : y.2 ≠ 0) {θ : Phase d → ℝ}
    (hθ : DifferentiableAt ℝ θ (shellMap W y))
    (h1 : (flow W (θ (shellMap W y)) (shellMap W y)).1 = y.1)
    (hd : fderiv ℝ (fun y => (((flow W (θ (shellMap W y)) (shellMap W y)).1 - y.1, 0) : Phase d)) y
      = 0) : flow W (θ (shellMap W y)) (shellMap W y) = shellMap W y := by
  obtain ⟨P, hP, hP1, hPo, hPs⟩ := exists_hasFDerivAt_shellMap hW hy
  have hG := hasFDerivAt_returnMap hW hP hθ
  set z := shellMap W y with hz
  set t := θ z with ht
  set M := fderiv ℝ (flow W t) z with hM
  set m := fderiv ℝ θ z with hm
  set Q := (m.comp P).smulRight (hamField W (flow W t z)) + M.comp P with hQ
  have hzs : z ∈ shell W := shellMap_mem_shell hW.pos hy
  have hz1 : z.1 = y.1 := rfl
  have hQv : ∀ w, Q w = m (P w) • hamField W (flow W t z) + M (P w) := fun w => rfl
  have hoX : ∀ w, omega (hamField W (flow W t z)) (M (P w)) = 0 := fun w => by
    rw [hM, omega_hamField_fderiv_flow hW, hPo w]
  have hQo : ∀ w w', omega (Q w) (Q w') = omega (P w) (P w') := fun w w' => by
    rw [hQv, hQv, omega_add_left, omega_add_right, omega_add_right, omega_smul_left,
      omega_smul_left, omega_smul_right, omega_smul_right, omega_self, hoX,
      omega_antisymm (M (P w)), hoX,
      show omega (M (P w)) (M (P w')) = omega (P w) (P w') from isSympl_linFlow hW t z _ _]
    ring
  have hQ1 : ∀ w, (Q w).1 = w.1 := fun w => by
    have h2 : HasFDerivAt (fun y => (((flow W (θ (shellMap W y)) (shellMap W y)).1 - y.1, 0) :
        Phase d)) (((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp Q -
          ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod 0) y :=
      ((hasFDerivAt_fst.comp y hG).sub hasFDerivAt_fst).prodMk (hasFDerivAt_const _ _)
    rw [h2.fderiv] at hd
    have h3 := congrArg (fun L : Phase d →L[ℝ] Phase d => (L w).1) hd
    simpa [sub_eq_zero] using h3
  have hQE : ∀ w, omega (hamField W (flow W t z)) (Q w) = 0 := fun w => by
    rw [hQv, omega_add_right, omega_smul_right, omega_self, hoX]; ring
  have hfs : flow W t z ∈ shell W := (flow_mem_shell hW t z).2 hzs
  have hn : ‖(flow W t z).2‖ = ‖z.2‖ := by
    have e1 : ‖(flow W t z).2‖ ^ 2 = W (flow W t z).1 := hfs
    have e2 : ‖z.2‖ ^ 2 = W z.1 := hzs
    rw [h1, ← hz1, ← e2] at e1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e1
  have h4 := loops_algebra (p := z.2) (Ξ := (flow W t z).2) (G := gradient W z.1)
    (snd_ne_zero_of_mem_shell hW.pos hzs) P Q hP1 hPs hQo hQ1 (fun w => by
      have h5 := hQE w
      simp only [omega, hamField, h1, ← hz1, inner_smul_left, conj_trivial] at h5
      linarith) hn
  rcases h4 with h4 | h4
  · exact Prod.ext h1 h4
  · exact absurd (Prod.ext h1 h4 : flow W t z = reversal z) (flow_ne_reversal hW hzs t)

/-- **Lemma 4.1**: for `σ`-almost every `z` and all `t`, if the orbit of `z` is at the time `t` at
the position of `z`, then `Φ^t(z) = z`. -/
theorem ae_loops (hd : 0 < d) (hW : IsPotential W) (A : Set (Pos d)) :
    ∀ᵐ z ∂liouvilleOn W A, ∀ t, (flow W t z).1 = z.1 → flow W t z = z := by
  refine ae_liouvilleOn_of_ae hd hW.continuous.measurable hW.pos A ?_
  obtain ⟨ι, _, U, θ, hU, hcov⟩ := exists_return_functions (n := ∞) (by simp) hW hW.smooth
  have hvol : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have key : ∀ i, ∀ᵐ y : Phase d, y.2 ≠ 0 → shellMap W y ∈ U i →
      (flow W (θ i (shellMap W y)) (shellMap W y)).1 = y.1 →
        flow W (θ i (shellMap W y)) (shellMap W y) = shellMap W y := by
    intro i
    set N : Set (Phase d) := {y | y.2 ≠ 0} ∩ shellMap W ⁻¹' U i with hN
    have hNo : IsOpen N := (continuousOn_shellMap hW.continuous).isOpen_inter_preimage
      (isOpen_ne.preimage continuous_snd) (hU i).1
    have hc : ContinuousOn (fun y => (flow W (θ i (shellMap W y)) (shellMap W y)).1 - y.1) N := by
      have h1 : ContinuousOn (shellMap W) N :=
        (continuousOn_shellMap hW.continuous).mono inter_subset_left
      have h2 : ContinuousOn (fun y => θ i (shellMap W y)) N :=
        (hU i).2.continuousOn.comp h1 fun y hy => hy.2
      exact (continuous_fst.comp_continuousOn
        (hW.isGlobalFlow.cont.comp_continuousOn (h2.prodMk h1))).sub continuousOn_fst
    set S : Set (Phase d) :=
      (fun y => (flow W (θ i (shellMap W y)) (shellMap W y)).1 - y.1) ⁻¹' {0} ∩ N with hS
    have hSm : MeasurableSet S := by
      obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hc {0} isClosed_singleton
      rw [hS, hu']
      exact hu.measurableSet.inter hNo.measurableSet
    have hθd : ∀ y ∈ S, DifferentiableAt ℝ (θ i) (shellMap W y) := fun y hy =>
      ((hU i).2.contDiffAt ((hU i).1.mem_nhds hy.2.2)).differentiableAt (by simp)
    have h1 := ae_fderiv_eq_zero_of_level (volume : Measure (Phase d)) hSm
      (fun y => (((flow W (θ i (shellMap W y)) (shellMap W y)).1 - y.1, 0) : Phase d)) 0
      (fun y hy => Prod.ext hy.1 rfl) (fun y hy => by
        obtain ⟨P, hP, -⟩ := exists_hasFDerivAt_shellMap hW hy.2.1
        have hG := hasFDerivAt_returnMap hW hP (hθd y hy)
        exact ((hasFDerivAt_fst.comp y hG).differentiableAt.sub differentiableAt_fst).prodMk
          (differentiableAt_const _))
    rw [ae_restrict_iff' hSm] at h1
    filter_upwards [h1] with y hy h2 h3 h4
    have hyS : y ∈ S := ⟨by simpa [sub_eq_zero] using h4, h2, h3⟩
    exact closed_of_tangent hW h2 (hθd y hyS) h4 (hy hyS)
  filter_upwards [ae_all_iff.2 key] with y hy h2 t ht
  have hzs := shellMap_mem_shell hW.pos h2
  obtain ⟨i, hi, hit⟩ := hcov _ t ht
    (snd_ne_zero_of_mem_shell hW.pos ((flow_mem_shell hW t _).2 hzs))
  have := hy i h2 hi (by rw [hit]; exact ht)
  rwa [hit] at this

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- **Lemma 4.1**: the proposition `LoopsAreClosedOrbits` of the statement file. -/
theorem loopsAreClosedOrbits : LoopsAreClosedOrbits := by
  intro d hd g ρ h
  filter_upwards [ae_loops (by omega) (isPotential_of_inClass h) (g.cell d)] with z hz t _ ht
  exact hz t ht

end NextOrder

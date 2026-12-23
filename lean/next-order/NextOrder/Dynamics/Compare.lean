module

public import NextOrder.Dynamics.Sign

/-!
# Flows of two fields that agree on an open set, and first consequences of energy conservation

* `globalFlow_congr`: if `v = w` on an open set `S` and the orbit of `z` under `v` stays in `S` for
  `0 ≤ t ≤ T`, then near `z` both flows agree for `0 ≤ t ≤ T`.  So for potentials that agree near
  the closed orbit of `z`, the period, the action, the orbit means and the sign exponent agree
  (`closed_orbit_congr`).
* `APriori.of_bounded`, `isSympl_fderiv_sepFlow`: the flow of a general Hamiltonian `m(p) - U(x)`
  with bounded gradients.
* `norm_pos_sub_le`, `no_return`: speed bound, and a lower bound for the periods.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

/-! ### General fields -/

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w : E → E} {Φ Ψ : ℝ → E → E}

/-- A bounded field satisfies the a priori bound. -/
theorem APriori.of_bounded (B : ℝ) (h : ∀ x, ‖v x‖ ≤ B) : APriori v := by
  intro T r
  refine ⟨r + B * |T|, fun χ γ hχ h0 hγ t ht => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have h1 : ‖γ t - γ 0‖ ≤ B * ‖t - 0‖ := by
    refine (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hγ (fun s _ => ?_)
      ⟨by linarith, hT⟩ ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    calc χ (γ s) * ‖v (γ s)‖ ≤ 1 * B := by
          gcongr
          · exact (hχ _).2
          · exact h _
      _ = B := one_mul B
  have h2 : ‖t - 0‖ ≤ |T| := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hT, abs_le]
    exact ⟨ht.1, ht.2⟩
  calc ‖γ t‖ ≤ ‖γ 0‖ + ‖γ t - γ 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ r + B * |T| := add_le_add h0 (h1.trans (by gcongr))

/-- The flow with reversed time. -/
theorem IsGlobalFlow.neg (h : IsGlobalFlow v Φ) :
    IsGlobalFlow (fun x => -v x) (fun t => Φ (-t)) where
  zero z := by rw [neg_zero]; exact h.zero z
  hasDerivAt t z := by
    simpa [Function.comp_def] using (h.hasDerivAt (-t) z).scomp t (hasDerivAt_neg t)
  add s t z := by rw [neg_add]; exact h.add _ _ z
  cont := h.cont.comp (by fun_prop : Continuous fun q : ℝ × E => (-q.1, q.2))

/-- Two flows agree at a point as long as the orbit stays in a set where the fields agree. -/
theorem flow_eq_of_eqOn [FiniteDimensional ℝ E] (hΦ : IsGlobalFlow v Φ) (hΨ : IsGlobalFlow w Ψ)
    (hw : ContDiff ℝ 1 w) {S : Set E} (hvw : EqOn v w S) {T : ℝ} {z : E}
    (hz : ∀ t ∈ Icc 0 T, Φ t z ∈ S) : ∀ t ∈ Icc 0 T, Ψ t z = Φ t z := by
  have hc : Continuous fun t => Φ t z := hΦ.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, z))
  have hc' : Continuous fun t => Ψ t z :=
    hΨ.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, z))
  obtain ⟨R, hR⟩ := (isCompact_Icc.image (s := Icc 0 T) hc).isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := (isCompact_Icc.image (s := Icc 0 T) hc').isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K w (Metric.closedBall 0 (max R R')) :=
    hw.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  intro t ht
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => w)
    (s := fun _ => Metric.closedBall 0 (max R R')) (K := K) (fun _ _ => hK) hc'.continuousOn
    (fun s _ => (hΨ.hasDerivAt s z).hasDerivWithinAt) (fun s hs => ?_) hc.continuousOn
    (fun s hs => ?_) (fun s hs => ?_) (by rw [hΨ.zero, hΦ.zero]) ht
  · exact Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hR' (mem_image_of_mem _ (Ico_subset_Icc_self hs)))
  · rw [← hvw (hz s (Ico_subset_Icc_self hs))]
    exact (hΦ.hasDerivAt s z).hasDerivWithinAt
  · exact Metric.closedBall_subset_closedBall (le_max_left _ _)
      (hR (mem_image_of_mem _ (Ico_subset_Icc_self hs)))

/-- **Two fields that agree on an open set.**  If the orbit of `z` stays in the set for `0 ≤ t ≤ T`,
then the flows agree near `z` for these times. -/
theorem globalFlow_congr [FiniteDimensional ℝ E] (hΦ : IsGlobalFlow v Φ) (hΨ : IsGlobalFlow w Ψ)
    (hw : ContDiff ℝ 1 w) {S : Set E} (hS : IsOpen S) (hvw : EqOn v w S) {T : ℝ} {z : E}
    (hz : ∀ t ∈ Icc 0 T, Φ t z ∈ S) : ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc 0 T, Ψ t z' = Φ t z' := by
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc 0 T, Φ t z' ∈ S := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : Continuous fun q : E × ℝ => Φ q.2 q.1 := hΦ.cont.comp continuous_swap
    exact h2.continuousAt.eventually (hS.mem_nhds (hz t ht))
  exact h1.mono fun z' hz' => flow_eq_of_eqOn hΦ hΨ hw hvw hz'

/-- If the whole orbit stays in an open set where the fields agree, then for every time the flows
agree near `z`. -/
theorem flow_congr_all [FiniteDimensional ℝ E] (hΦ : IsGlobalFlow v Φ) (hΨ : IsGlobalFlow w Ψ)
    (hw : ContDiff ℝ 1 w) {S : Set E} (hS : IsOpen S) (hvw : EqOn v w S) {z : E}
    (hz : ∀ t, Φ t z ∈ S) (t : ℝ) : Ψ t =ᶠ[𝓝 z] Φ t := by
  rcases le_total 0 t with h | h
  · exact (globalFlow_congr hΦ hΨ hw hS hvw (T := t) fun s _ => hz s).mono
      fun z' hz' => hz' t ⟨h, le_rfl⟩
  · refine (globalFlow_congr hΦ.neg hΨ.neg hw.neg hS (fun x hx => congrArg Neg.neg (hvw hx))
      (T := -t) fun s _ => hz _).mono fun z' hz' => ?_
    simpa using hz' (-t) ⟨by linarith, le_rfl⟩

end general

variable {d : ℕ} {W W' : Pos d → ℝ}

/-! ### General Hamiltonians `m(p) - U(x)` -/

/-- The field `(∇m(p), ∇U(x))` of the Hamiltonian `m(p) - U(x)`. -/
noncomputable def sepField (m U : Pos d → ℝ) (z : Phase d) : Phase d :=
  (gradient m z.2, gradient U z.1)

theorem contDiff_gradient {n : ℕ∞ω} (hW : ContDiff ℝ (n + 1) W) : ContDiff ℝ n (gradient W) :=
  (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp (hW.fderiv_right le_rfl)

theorem contDiff_sepField {n : ℕ∞ω} {m U : Pos d → ℝ} (hm : ContDiff ℝ (n + 1) m)
    (hU : ContDiff ℝ (n + 1) U) : ContDiff ℝ n (sepField m U) :=
  ((contDiff_gradient hm).comp contDiff_snd).prodMk ((contDiff_gradient hU).comp contDiff_fst)

/-- The derivative of the field is in the symplectic Lie algebra. -/
theorem omega_fderiv_sepField {m U : Pos d → ℝ} (hm : ContDiff ℝ 2 m) (hU : ContDiff ℝ 2 U)
    (z a b : Phase d) : omega (fderiv ℝ (sepField m U) z a) b +
      omega a (fderiv ℝ (sepField m U) z b) = 0 := by
  have hg : ∀ {f : Pos d → ℝ}, ContDiff ℝ 2 f → ∀ x, HasFDerivAt (gradient f)
      (fderiv ℝ (gradient f) x) x := fun {f} hf x => by
    have h1 : ContDiff ℝ 1 (gradient f) := contDiff_gradient (by exact_mod_cast hf)
    exact ((h1.differentiable one_ne_zero) x).hasFDerivAt
  have h1 : HasFDerivAt (sepField m U)
      (((fderiv ℝ (gradient m) z.2).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).prod
        ((fderiv ℝ (gradient U) z.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) z :=
    ((hg hm z.2).comp z hasFDerivAt_snd).prodMk ((hg hU z.1).comp z hasFDerivAt_fst)
  rw [h1.fderiv]
  have e1 := gradient_symm hm z.2 a.2 b.2
  have e2 := gradient_symm hU z.1 a.1 b.1
  simp only [omega, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  linarith

/-- For smooth `m`, `U` with bounded gradients every choice of global integral curves of
`(∇m(p), ∇U(x))` is a global flow. -/
theorem isGlobalFlow_sepField {m U : Pos d → ℝ} (hm : ContDiff ℝ 2 m) (hU : ContDiff ℝ 2 U)
    {B : ℝ} (hmB : ∀ p, ‖gradient m p‖ ≤ B) (hUB : ∀ x, ‖gradient U x‖ ≤ B)
    {Φ : ℝ → Phase d → Phase d} (hz : ∀ z, Φ 0 z = z)
    (hc : ∀ z t, HasDerivAt (fun t => Φ t z) (sepField m U (Φ t z)) t) :
    IsGlobalFlow (sepField m U) Φ :=
  .of_isIntegralCurve (contDiff_sepField (by exact_mod_cast hm) (by exact_mod_cast hU))
    (.of_bounded B fun z => max_le (hmB z.2) (hUB z.1)) hz hc

/-- The flow of `m(p) - U(x)` is symplectic. -/
theorem isSympl_fderiv_sepFlow {m U : Pos d → ℝ} (hm : ContDiff ℝ 3 m) (hU : ContDiff ℝ 3 U)
    {Φ : ℝ → Phase d → Phase d} (h : IsGlobalFlow (sepField m U) Φ) (t : ℝ) (z : Phase d) :
    IsSympl (fderiv ℝ (Φ t) z) :=
  isSympl_fderiv_flow h
    (contDiff_sepField (by exact_mod_cast hm) (by exact_mod_cast hU))
    (omega_fderiv_sepField (hm.of_le (by norm_num)) (hU.of_le (by norm_num))) t z

/-! ### Potentials that agree near a closed orbit -/

/-- **Dependence on the potential near the orbit only.**  Let `W = W'` on the open set `U`, and let
the positions of the orbit of `z` stay in `U`.  Then the orbit, the linearised flow, membership in
`𝒵`, the period, the action, the orbit means and the sign exponent at `z` are the same for `W` and
`W'`. -/
theorem closed_orbit_congr (hW : IsPotential W) (hW' : IsPotential W') {U : Set (Pos d)}
    (hU : IsOpen U) (h : EqOn W W' U) {z : Phase d} (hz : ∀ t, (flow W t z).1 ∈ U) :
    (∀ t, flow W' t z = flow W t z) ∧
    (∀ t, fderiv ℝ (flow W' t) z = fderiv ℝ (flow W t) z) ∧
    (z ∈ closedPts W' ↔ z ∈ closedPts W) ∧ period W' z = period W z ∧
    action W' z = action W z ∧ (∀ V, orbitMean W' V z = orbitMean W V z) ∧
    signExp W' z = signExp W z := by
  have hfield : EqOn (hamField W) (hamField W') (Prod.fst ⁻¹' U) := by
    intro y hy
    have h1 : W =ᶠ[𝓝 y.1] W' := h.eventuallyEq_of_mem (hU.mem_nhds hy)
    simp only [hamField, gradient, h1.fderiv_eq]
  have hev := flow_congr_all hW.isGlobalFlow hW'.isGlobalFlow hW'.contDiff_field_one
    (hU.preimage continuous_fst) hfield hz
  have h1 : ∀ t, flow W' t z = flow W t z := fun t => (hev t).self_of_nhds
  have h2 : ∀ t, fderiv ℝ (flow W' t) z = fderiv ℝ (flow W t) z := fun t => (hev t).fderiv_eq
  have h3 : W z.1 = W' z.1 := h (by simpa [hW.isGlobalFlow.zero] using hz 0)
  have hτ : period W' z = period W z := by simp only [period, h1]
  refine ⟨h1, h2, ?_, hτ, ?_, fun V => ?_, ?_⟩
  · change (_ ∧ _) ↔ (_ ∧ _)
    simp only [shell, mem_ofPred_eq, h1, h3]
  · simp only [action, hτ, h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [h (hz t)]
  · simp only [orbitMean, hτ, h1]
  · have e2 : returnPath W' z = returnPath W z := by
      funext s; simp only [returnPath, hτ, h2]
    have e1 : (∃ w : ℂ, IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow W' t) z)) (period W' z) w ∧
        IsSqrtEnd (fun s => gaussDet (returnPath W' z s)) 1 w) =
        ∃ w : ℂ, IsSqrtEnd (fun t => gaussDet (fderiv ℝ (flow W t) z)) (period W z) w ∧
          IsSqrtEnd (fun s => gaussDet (returnPath W z s)) 1 w := by
      simp only [e2, h2, hτ]
    unfold signExp
    rw [e1]

/-! ### Speed and periods -/

/-- The speed on the energy surface is at most `2B` if `W ≤ B²`. -/
theorem norm_pos_sub_le (hW : IsPotential W) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, W x ≤ B ^ 2)
    {z : Phase d} (hz : z ∈ shell W) (t : ℝ) : ‖(flow W t z).1 - z.1‖ ≤ 2 * B * |t| := by
  have h1 : ∀ s, HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • (flow W s z).2) s := fun s =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s
      (hW.isGlobalFlow.hasDerivAt s z)
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * B)
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s _ => ?_) (mem_univ 0) (mem_univ t)
  · simpa [hW.isGlobalFlow.zero] using h2
  · have h3 : ‖(flow W s z).2‖ ^ 2 = W (flow W s z).1 := (flow_mem_shell hW s z).2 hz
    have h4 : ‖(flow W s z).2‖ ≤ B :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 (h3.trans_le (hB _))
    rw [norm_smul]
    simpa using h4

/-- **No early return.**  If `W ≥ b²` and `|∇W| ≤ G`, an orbit on the energy surface does not return
to its initial position before the time `b/G`. -/
theorem no_return (hW : IsPotential W) {b G : ℝ} (hb : 0 < b) (hG : 0 < G)
    (h1 : ∀ x, b ^ 2 ≤ W x) (h2 : ∀ x, ‖gradient W x‖ ≤ G) {z : Phase d} (hz : z ∈ shell W)
    {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ b / G) : (flow W t z).1 ≠ z.1 := by
  have hp : b ≤ ‖z.2‖ :=
    (pow_le_pow_iff_left₀ hb.le (norm_nonneg _) two_ne_zero).1
      ((h1 z.1).trans_eq (show ‖z.2‖ ^ 2 = W z.1 from hz).symm)
  have hp0 : 0 < ‖z.2‖ := hb.trans_le hp
  have hd1 : ∀ s, HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • (flow W s z).2) s := fun s =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s
      (hW.isGlobalFlow.hasDerivAt s z)
  have hd2 : ∀ s, HasDerivAt (fun s => (flow W s z).2) (gradient W (flow W s z).1) s := fun s =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s
      (hW.isGlobalFlow.hasDerivAt s z)
  -- the momentum changes by at most `G |s|`
  have h3 : ∀ s, ‖(flow W s z).2 - z.2‖ ≤ G * |s| := fun s => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := G)
      (fun s _ => (hd2 s).hasDerivWithinAt) (fun s _ => h2 _) (mem_univ 0) (mem_univ s)
    simpa [hW.isGlobalFlow.zero] using this
  have hu : ∀ s, HasDerivAt (fun s => inner ℝ z.2 (flow W s z).1)
      (inner ℝ z.2 ((2 : ℝ) • (flow W s z).2)) s := fun s =>
    (innerSL ℝ z.2).hasFDerivAt.comp_hasDerivAt s (hd1 s)
  have hmono : StrictMonoOn (fun s => (inner ℝ z.2 (flow W s z).1 : ℝ))
      (Icc (-(b / G)) (b / G)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hu s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hu s).deriv, inner_smul_right]
    have hs' : |s| < b / G := abs_lt.2 hs
    have h4 : G * |s| < b := by rwa [lt_div_iff₀ hG, mul_comm] at hs'
    have h5 : (inner ℝ z.2 (flow W s z).2 : ℝ) =
        ‖z.2‖ ^ 2 + inner ℝ z.2 ((flow W s z).2 - z.2) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h6 := abs_le.1 (abs_real_inner_le_norm z.2 ((flow W s z).2 - z.2))
    have h7 : ‖z.2‖ * ‖(flow W s z).2 - z.2‖ < ‖z.2‖ * ‖z.2‖ := by
      gcongr
      exact (h3 s).trans_lt (h4.trans_le hp)
    rw [h5]
    nlinarith [h6.1]
  intro h
  have h0 : (0 : ℝ) ∈ Icc (-(b / G)) (b / G) := by
    have : 0 < b / G := by positivity
    constructor <;> linarith
  exact ht (hmono.injOn (abs_le.1 ht') h0 (by simp only [h, hW.isGlobalFlow.zero]))

/-- A lower bound for the least period. -/
theorem le_period (hW : IsPotential W) {b G : ℝ} (hb : 0 < b) (hG : 0 < G)
    (h1 : ∀ x, b ^ 2 ≤ W x) (h2 : ∀ x, ‖gradient W x‖ ≤ G) {z : Phase d} (hz : z ∈ closedPts W) :
    b / G ≤ period W z := by
  obtain ⟨h3, h4⟩ := period_spec hW hz
  by_contra hcon
  refine no_return hW hb hG h1 h2 hz.1 h3.ne' ?_ (by rw [h4])
  rw [abs_of_pos h3]
  exact (not_le.1 hcon).le

end NextOrder.Dyn

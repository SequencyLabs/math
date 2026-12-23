module

public import NextOrder.Plain.Orbits

/-!
# Proofs of the statements in `NextOrder/Plain/Definitions.lean`

Each statement of that file is derived from the theorems of the project.  The definitions are
compared in `NextOrder/Plain/Energies.lean` and `NextOrder/Plain/Orbits.lean`, the `C^∞` topology in
`mem_nhds_iff_isClose` below.

* `expectedTermFails` (Theorem 1.1), `fishEyeLimitPoints` (Theorem 1.3), `expansion` (Theorem 6.1),
  `criterion` (Theorem 9.1), `genericPeriodic` (Corollary 9.4), `converseFails` (Theorem 10.1);
* `wellDefined`: the integrals converge, the flow and the sign exponent exist and are unique;
* `expected_of_closedPoints_null`, `expectedPeriodic_of_closedPoints_null`: if the closed orbits
  have measure `0`, the expected term is right (second part of Corollary 8.1).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace NextOrder.Plain

variable {d : ℕ}

/-! ## Part I -/

theorem regular_fishEye (hd : 2 ≤ d) : Regular (fishEye d) :=
  regular_iff.2 (inClass_power hd (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith))

/-- Smooth positive densities with Gaussian decay belong to the class. -/
theorem regular_of_gaussianDecay {ρ : E d → ℝ} (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x)
    (h3 : GaussianDecay ρ) : Regular ρ := by
  obtain ⟨⟨c₁, c₂, a, b, -, hc₂, -, hb, hab⟩, hder⟩ := h3
  obtain ⟨C, hC⟩ := hder 1
  have hg0 := Kinetic.Consequences.integrable_gaussian d hb
  have hg1 := Kinetic.Consequences.integrable_gaussian d (b := b / 2) (by positivity)
  refine regular_iff.2 (inClass_whole_of_integrable h1 h2 (M := c₂) (fun x => ?_)
    ((hg0.const_mul c₂).mono' h1.continuous.aestronglyMeasurable (.of_forall fun x => ?_))
    (hg1.const_mul (C ^ 2 * (2 + 4 / b) * c₂)) fun x => ?_)
  · refine (hab x).2.trans (mul_le_of_le_one_right hc₂.le (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ b * ‖x‖ ^ 2 := by positivity
    linarith
  · rw [Real.norm_of_nonneg (h2 x).le]; exact (hab x).2
  · have e1 := hC x
    rw [norm_iteratedFDeriv_one, pow_one] at e1
    have e2 := (hab x).2
    have e3 : (1 + ‖x‖) ^ 2 ≤ (2 + 4 / b) * Real.exp (b / 2 * ‖x‖ ^ 2) := by
      have e4 := Real.add_one_le_exp (b / 2 * ‖x‖ ^ 2)
      have e5 : (2 + 4 / b) * (b / 2 * ‖x‖ ^ 2 + 1) =
          b * ‖x‖ ^ 2 + 2 * ‖x‖ ^ 2 + 2 + 4 / b := by field_simp; ring
      have e6 : 0 < 2 + 4 / b := by positivity
      have e7 := mul_le_mul_of_nonneg_left e4 e6.le
      have e8 : 0 ≤ b * ‖x‖ ^ 2 := by positivity
      have e9 : 0 < 4 / b := by positivity
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have e10 : Real.exp (-(b / 2) * ‖x‖ ^ 2) =
        Real.exp (b / 2 * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e11 := h2 x
    calc ‖fderiv ℝ ρ x‖ ^ 2 ≤ (C * (1 + ‖x‖) * ρ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ = C ^ 2 * (1 + ‖x‖) ^ 2 * ρ x * ρ x := by ring
      _ ≤ C ^ 2 * ((2 + 4 / b) * Real.exp (b / 2 * ‖x‖ ^ 2)) *
          (c₂ * Real.exp (-b * ‖x‖ ^ 2)) * ρ x := by gcongr
      _ = _ := by rw [e10]; ring

/-- **Theorem 1.1.** -/
theorem expectedTermFails : ExpectedTermFails := fun d hd => by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨⟨h1, h2⟩, ρ, h3, h4, h5, h6, h7⟩ := NextOrder.expectedTermFails d hd
  have hf := regular_fishEye hd
  have hg := regular_of_gaussianDecay h3 h4 h5
  exact ⟨⟨hf, fun h => h1 ((expected_iff hd1 hf).2 h), limsupExceeds_whole hd1 hf h2⟩, ρ, hg, h5.1,
    h5.2, fun h => h6 ((expected_iff hd1 hg).2 h), limsupExceeds_whole hd1 hg h7⟩

/-- **Theorem 1.3.** -/
theorem fishEyeLimitPoints : FishEyeLimitPoints := by
  have key : ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ, q = 2 * ((d : ℝ) ^ 2 - 1) / (3 * d ^ 2 * (d + 2)) →
      limitPoints (quotient (fishEye d)) = Icc (β d - q / 2) (β d + q) := by
    rintro d hd q rfl
    exact (limitPoints_eq (by omega) (regular_fishEye hd)).symm.trans
      (NextOrder.fishEyeLimitPoints d hd)
  refine ⟨key, (key 3 (by norm_num) _ rfl).trans ?_, (key 2 le_rfl _ rfl).trans ?_⟩ <;>
    norm_num [β]

/-! ## Part II -/

/-- **Theorem 6.1.** -/
theorem expansion : Expansion := fun d hd => by
  refine ⟨fun ρ hρ Φ hΦ μ hμ => ?_, fun Λ hΛ ρ hρ Φ hΦ μ hμ => ?_⟩
  · have h := regular_iff.1 hρ
    obtain rfl := eq_flow hd h hΦ
    rw [trial_whole]
    exact hasExpansion hd h hμ fun c hc => (energies_eq (by omega) (regular_const_mul hρ hc)).1
  · have h := (regularPeriodic_iff hΛ).1 hρ
    obtain rfl := eq_flow hd h hΦ
    rw [trial_periodic]
    refine hasExpansion hd h hμ fun c hc => (Tcell_eq hd ?_).1
    exact ⟨contDiff_const.mul h.smooth, fun x => mul_pos hc (h.pos x), hΛ,
      fun k x => congrArg (c * ·) (h.geom.2 k x)⟩

/-- **Theorem 9.1.** -/
theorem criterion : Criterion := fun d hd => by
  refine ⟨fun ρ hρ Φ hΦ => ?_, fun Λ hΛ ρ hρ Φ hΦ => ?_⟩
  · have h := regular_iff.1 hρ
    obtain rfl := eq_flow hd h hΦ
    obtain ⟨h1, -, -, h2⟩ := NextOrder.criterion d hd _ ρ h
    have e1 := expected_iff (by omega) hρ
    have e2 := isRajchman_iff_tendsto hd h
    refine ⟨fun H => e1.1 (h1 (e2.2 H)), fun H => ?_⟩
    obtain ⟨h3, h4⟩ := h2 ((actionGap_iff (Dyn.isPotential_of_inClass h)).2 H)
    exact ⟨e1.symm.trans (h3.trans e2), fun H =>
      limsupExceeds_whole (by omega) hρ (h4 fun h' => H (e1.1 h'))⟩
  · have h := (regularPeriodic_iff hΛ).1 hρ
    obtain rfl := eq_flow hd h hΦ
    obtain ⟨-, -, h1, h2⟩ := NextOrder.criterion d hd _ ρ h
    have e1 := expectedPeriodic_iff hd h
    have hW : IsPotential (potential ρ) := Dyn.isPotential_of_inClass h
    have hgap : ActionGap (.periodic Λ) (potential ρ) := h1 ⟨Λ, rfl⟩
    have e2 := isRajchman_iff_tendsto hd h
    obtain ⟨h3, h4⟩ := h2 hgap
    exact ⟨(actionGap_iff (g := .periodic Λ) hW).1 hgap, e1.symm.trans (h3.trans e2), fun H =>
      limsupExceeds_periodic hd h (h4 fun h' => H (e1.1 h'))⟩

/-- If the closed orbits have measure `0`, the transform of `ν` is `0`. -/
theorem actionTransform_eq_zero {A : Set (E d)} {W : E d → ℝ} {Φ : ℝ → E d × E d → E d × E d}
    (h : σ A W (closedPoints W Φ) = 0) : actionTransform A W Φ = fun _ => 0 := by
  funext ξ
  rw [actionTransform, setIntegral_measure_zero _ h, mul_zero]

/-- If the closed orbits have measure `0`, the expected term is right: whole space. -/
theorem expected_of_closedPoints_null (hd : 2 ≤ d) {ρ : E d → ℝ} (hρ : Regular ρ)
    {Φ : ℝ → E d × E d → E d × E d} (hΦ : IsFlow (potential ρ) Φ)
    (h : σ univ (potential ρ) (closedPoints (potential ρ) Φ) = 0) : Expected ρ :=
  (((criterion d hd).1 ρ hρ Φ hΦ).1) (by
    rw [actionTransform_eq_zero h]; exact tendsto_const_nhds)

/-- If the closed orbits have measure `0`, the expected term is right: periodic densities. -/
theorem expectedPeriodic_of_closedPoints_null (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) {ρ : E d → ℝ}
    (hρ : RegularPeriodic Λ ρ) {Φ : ℝ → E d × E d → E d × E d} (hΦ : IsFlow (potential ρ) Φ)
    (h : σ (cell d Λ) (potential ρ) (closedPoints (potential ρ) Φ) = 0) : ExpectedPeriodic Λ ρ :=
  ((criterion d hd).2 Λ hΛ ρ hρ Φ hΦ).2.1.2 (by
    rw [actionTransform_eq_zero h]; exact tendsto_const_nhds)

/-- **Theorem 10.1.** -/
theorem converseFails : ConverseFails := fun d hd => by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := NextOrder.converseFails d hd
  have hW : IsPotential (potential ρ) := Dyn.isPotential_of_inClass h2
  have h6 : 0 < σ univ (potential ρ) (closedPoints (potential ρ) (flow (potential ρ))) :=
    lt_of_lt_of_eq h4 (liouville_closedPts (g := .whole) hW)
  exact ⟨ρ, flow (potential ρ), regular_iff.2 h2, h1, isFlow_flow hd h2,
    (actionGap_iff (g := .whole) hW).1 h3, h6, (expected_iff (by omega) (regular_iff.2 h2)).1 h5⟩

/-! ## The `C^∞` topology -/

/-- The neighbourhoods in the `C^∞` topology of the statement file. -/
theorem mem_nhds_iff_isClose {Λ : ℝ} (ρ : PeriodicDensity d Λ) (S : Set (PeriodicDensity d Λ)) :
    S ∈ 𝓝 ρ ↔ ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ ρ' : PeriodicDensity d Λ, IsClose k ε ρ.1 ρ'.1 → ρ' ∈ S := by
  have hn : 𝓝 ρ = ⨅ k : ℕ, comap
      (fun ρ : PeriodicDensity d Λ => UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))
      (𝓝 (UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))) := by
    rw [nhds_iInf]
    exact iInf_congr fun k => nhds_induced _ _
  have hb : ∀ k : ℕ, ∀ V : Set (PeriodicDensity d Λ), V ∈ comap
      (fun ρ : PeriodicDensity d Λ => UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))
      (𝓝 (UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))) ↔ ∃ ε : ℝ, 0 < ε ∧
        ∀ ρ' : PeriodicDensity d Λ,
          (∀ x, ‖iteratedFDeriv ℝ k ρ'.1 x - iteratedFDeriv ℝ k ρ.1 x‖ < ε) → ρ' ∈ V := by
    intro k V
    rw [((UniformFun.hasBasis_nhds_of_basis _ _ (UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))
      Metric.uniformity_basis_dist).comap _).mem_iff]
    refine exists_congr fun ε => and_congr_right fun hε => ?_
    refine forall_congr' fun ρ' => imp_congr ?_ Iff.rfl
    change (∀ x, dist (iteratedFDeriv ℝ k ρ.1 x) (iteratedFDeriv ℝ k ρ'.1 x) < ε) ↔ _
    refine forall_congr' fun x => ?_
    rw [dist_comm, dist_eq_norm]
  rw [hn]
  constructor
  · intro h
    obtain ⟨I, hI, V, hV, -, h1, -⟩ := mem_iInf'.1 h
    choose ε hε hε' using fun k => (hb k (V k)).1 (hV k)
    obtain ⟨k, hk⟩ := hI.bddAbove
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ k, δ ≤ ε j :=
      ⟨(Finset.range (k + 1)).inf' ⟨0, by simp⟩ ε, (Finset.lt_inf'_iff _).2 fun j _ => hε j,
        fun j hj => Finset.inf'_le _ (by simp; omega)⟩
    refine ⟨k, δ, hδ, fun ρ' hρ' => ?_⟩
    rw [h1]
    refine mem_iInter₂.2 fun j hj => hε' j ρ' fun x => ?_
    exact (hρ' j (hk hj) x).trans_le (hδ' j (hk hj))
  · rintro ⟨k, ε, hε, h⟩
    have h1 : ⋂ j ∈ Finset.range (k + 1), {ρ' : PeriodicDensity d Λ |
        ∀ x, ‖iteratedFDeriv ℝ j ρ'.1 x - iteratedFDeriv ℝ j ρ.1 x‖ < ε} ∈ ⨅ k : ℕ, comap
        (fun ρ : PeriodicDensity d Λ => UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))
        (𝓝 (UniformFun.ofFun (iteratedFDeriv ℝ k ρ.1))) :=
      (biInter_finset_mem _).2 fun j _ => mem_iInf_of_mem j ((hb j _).2 ⟨ε, hε, fun _ h2 => h2⟩)
    refine mem_of_superset h1 fun ρ' h2 => h ρ' fun j hj x => ?_
    exact mem_iInter₂.1 h2 j (by simp; omega) x

/-- **Corollary 9.4.** -/
theorem genericPeriodic : GenericPeriodic := fun d hd Λ hΛ => by
  obtain ⟨G, hG, hD, hP⟩ := NextOrder.genericPeriodic d hd Λ hΛ
  obtain ⟨V, hV, rfl⟩ := hG.eq_iInter_nat
  refine ⟨fun n => {ρ | ∃ h : InClass (.periodic Λ) ρ, (⟨ρ, h⟩ : PeriodicDensity d Λ) ∈ V n},
    ?_, ?_, fun ρ h => ?_⟩
  · rintro n ρ ⟨h, h1⟩
    refine ⟨(regularPeriodic_iff hΛ).2 h, ?_⟩
    obtain ⟨k, ε, hε, h2⟩ := (mem_nhds_iff_isClose _ _).1 ((hV n).mem_nhds h1)
    exact ⟨k, ε, hε, fun ρ' h3 h4 => ⟨(regularPeriodic_iff hΛ).1 h3, h2 ⟨ρ', _⟩ h4⟩⟩
  · intro ρ h k ε hε
    have h0 := (regularPeriodic_iff hΛ).1 h
    obtain ⟨ρ', h2, h3⟩ := mem_closure_iff_nhds.1 (hD ⟨ρ, h0⟩)
      {ρ' : PeriodicDensity d Λ | IsClose k ε ρ ρ'.1}
      ((mem_nhds_iff_isClose _ _).2 ⟨k, ε, hε, fun _ h => h⟩)
    exact ⟨ρ'.1, fun n => ⟨ρ'.2, mem_iInter.1 h3 n⟩, h2⟩
  · obtain ⟨h0, -⟩ := h 0
    obtain ⟨h1, h2⟩ := hP ⟨ρ, h0⟩ (mem_iInter.2 fun n => (h n).2)
    refine ⟨(expectedPeriodic_iff hd h0).1 h2, fun Φ hΦ => ?_⟩
    obtain rfl := eq_flow hd h0 hΦ
    exact (liouville_closedPts (Dyn.isPotential_of_inClass h0)).symm.trans h1

/-! ## No default values -/

/-- The objects in the theorems exist, and the integrals converge. -/
theorem wellDefined : WellDefined := fun d hd => by
  refine ⟨fun ρ hρ => ?_, fun Λ hΛ ρ hρ => ?_⟩
  · have h := regular_iff.1 hρ
    rw [trial_whole]
    exact ⟨(T_eq (by omega) h.isH1Density).2, isWellDefined hd h⟩
  · have h := (regularPeriodic_iff hΛ).1 hρ
    rw [trial_periodic]
    exact ⟨(Tcell_eq hd h).2, isWellDefined hd h⟩

end NextOrder.Plain

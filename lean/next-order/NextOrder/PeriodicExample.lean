module

public import NextOrder.Results.Main

/-!
# Periodic densities for which the expected term is wrong (end of Section 9 of the paper)

By Corollary 9.4 the expected term is right for generic smooth periodic densities.  The last
paragraph of Section 9 says that it is not right for all of them.  Let `ρ` be a smooth, strictly
positive periodic density that is equal to the fish-eye density `ρ_∞` on a ball `{|x| ≤ R}` with
`R > 1`.  The orbits on `Σ` that start in this ball with an angular momentum `L > 2R/(1+R²)` never
leave it, and they are circles.  So `𝒵` contains a non-empty open subset of `Σ`, and by
Corollary 9.3(a) the expected term is wrong.

* `norm_flow_lt`: these orbits stay in the ball; `mem_closedPts_of_eq_fishEye`: they are closed;
* `containsOpen_of_eq_fishEye`: `𝒵` contains a non-empty open subset of `Σ`;
* `periodic_expectedTerm_fails`: the expected term is wrong for such a `ρ`, and
  `limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`;
* `exists_periodic_eq_fishEye`: there are such densities for all `R > 0` and `Λ > 2R`;
* `exists_periodic_expectedTerm_fails`: both facts together, for every `d ≥ 2` and `Λ > 2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ}

/-! ## The angular momentum for the fish-eye potential -/

/-- The gradient of the fish-eye potential is radial. -/
theorem exists_gradient_fishW_eq (x : Pos d) : ∃ c : ℝ, gradient (fishW d) x = c • x := by
  have h1 : HasFDerivAt (fun x : Pos d => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun s : ℝ => 4 / (1 + s) ^ 2) (‖x‖ ^ 2) := by
    have : (1 + ‖x‖ ^ 2) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h3 := h2.hasDerivAt.comp_hasFDerivAt x h1
  refine ⟨deriv (fun s : ℝ => 4 / (1 + s) ^ 2) (‖x‖ ^ 2) * 2, ?_⟩
  have h4 : fderiv ℝ (fishW d) x = _ := h3.fderiv
  rw [gradient, h4]
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y
  simp [mul_assoc]

/-- `L² = |x|²|p|² - (x·p)²`, the square of the angular momentum. -/
noncomputable def angMomSq (z : Phase d) : ℝ := ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 - inner ℝ z.1 z.2 ^ 2

theorem continuous_angMomSq : Continuous (angMomSq (d := d)) := by
  unfold angMomSq; fun_prop

/-- The angular momentum is constant along the trajectories of the fish-eye potential. -/
theorem angMomSq_eq {γ : ℝ → Phase d} (h : IsTrajectory (fishW d) γ) (t : ℝ) :
    angMomSq (γ t) = angMomSq (γ 0) := by
  have hd : ∀ t, HasDerivAt (fun t => angMomSq (γ t)) 0 t := fun t => by
    obtain ⟨c, hc⟩ := exists_gradient_fishW_eq (γ t).1
    have h1 : HasDerivAt (fun t => (γ t).1) ((2 : ℝ) • (γ t).2) t := (h t).fst
    have h2 : HasDerivAt (fun t => (γ t).2) (c • (γ t).1) t := by
      have := (h t).snd; rwa [hc] at this
    have h3 := (h1.norm_sq.mul h2.norm_sq).sub ((h1.inner ℝ h2).pow 2)
    refine h3.congr_deriv ?_
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real,
      real_inner_comm (γ t).1 (γ t).2]
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

theorem isTrajectory_fishW (hd : 2 ≤ d) (z : Phase d) :
    IsTrajectory (fishW d) (fun t => flow (fishW d) t z) ∧ flow (fishW d) 0 z = z := by
  have h := (flowWellPosed d hd .whole (fishEye d) (inClass_fishEye hd)).2.2.1 z
  rwa [potential_fishEye (by omega)] at h

theorem flow_fishW_mem_shell (hd : 2 ≤ d) {z : Phase d} (hz : z ∈ shell (fishW d)) (t : ℝ) :
    flow (fishW d) t z ∈ shell (fishW d) := by
  have h := (flowWellPosed d hd .whole (fishEye d) (inClass_fishEye hd)).2.2.2.2.1 t z
  rw [potential_fishEye (by omega)] at h
  have h1 : ‖z.2‖ ^ 2 = fishW d z.1 := hz
  change ‖(flow (fishW d) t z).2‖ ^ 2 = fishW d (flow (fishW d) t z).1
  linarith

/-- An orbit of the fish-eye potential on `Σ` that starts in the ball `{|x| < R}` with an angular
momentum `L > 2R/(1+R²)` never leaves the ball, because `L² ≤ R² W = (2R/(1+R²))²` for `|x| = R`. -/
theorem norm_flow_lt (hd : 2 ≤ d) {R : ℝ} {z : Phase d} (hz : z ∈ shell (fishW d))
    (h1 : ‖z.1‖ < R) (h2 : (2 * R / (1 + R ^ 2)) ^ 2 < angMomSq z) (t : ℝ) :
    ‖(flow (fishW d) t z).1‖ < R := by
  obtain ⟨h3, h4⟩ := isTrajectory_fishW hd z
  have hne : ∀ t, ‖(flow (fishW d) t z).1‖ ≠ R := fun t ht => by
    have h5 := angMomSq_eq h3 t
    simp only [h4] at h5
    have h6 : ‖(flow (fishW d) t z).2‖ ^ 2 = fishW d (flow (fishW d) t z).1 :=
      flow_fishW_mem_shell hd hz t
    have h7 : angMomSq (flow (fishW d) t z) ≤ (2 * R / (1 + R ^ 2)) ^ 2 := by
      rw [angMomSq, h6, fishW, ht]
      have : R ^ 2 * (4 / (1 + R ^ 2) ^ 2) = (2 * R / (1 + R ^ 2)) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (inner ℝ (flow (fishW d) t z).1 (flow (fishW d) t z).2 : ℝ)]
    linarith
  have hcont : Continuous fun t => ‖(flow (fishW d) t z).1‖ := by
    have : Continuous fun t => flow (fishW d) t z :=
      continuous_iff_continuousAt.2 fun t => (h3 t).continuousAt
    fun_prop
  by_contra hcon
  have h7 : R ∈ (fun t => ‖(flow (fishW d) t z).1‖) '' univ := by
    refine (isPreconnected_univ.image _ hcont.continuousOn).Icc_subset
      (mem_image_of_mem _ (mem_univ (0 : ℝ))) (mem_image_of_mem _ (mem_univ t)) ⟨?_, not_lt.1 hcon⟩
    simp only [h4]; exact h1.le
  obtain ⟨s, -, hs⟩ := h7
  exact hne s hs

/-! ## Densities that are equal to the fish-eye density on a ball -/

section EqFishEye

variable {g : Geom} {ρ : Pos d → ℝ} {R : ℝ}

theorem potential_eq_fishW (hd : 1 ≤ d) (heq : ∀ x, ‖x‖ ≤ R → ρ x = fishEye d x) {x : Pos d}
    (hx : ‖x‖ ≤ R) : potential ρ x = fishW d x := by
  rw [← potential_fishEye hd, potential, potential, heq x hx]

/-- The points of `Σ` over the ball whose angular momentum is in `(2R/(1+R²), 1)` lie on closed
orbits. -/
theorem mem_closedPts_of_eq_fishEye (hd : 2 ≤ d) (hR : 0 < R) (hρ : InClass g ρ)
    (heq : ∀ x, ‖x‖ ≤ R → ρ x = fishEye d x) {z : Phase d} (hz : z ∈ shell (potential ρ))
    (h1 : ‖z.1‖ < R) (h2 : (2 * R / (1 + R ^ 2)) ^ 2 < angMomSq z) (h3 : angMomSq z < 1) :
    z ∈ closedPts (potential ρ) := by
  have hd1 : 1 ≤ d := by omega
  have hzs : z ∈ shell (fishW d) := by
    have : ‖z.2‖ ^ 2 = potential ρ z.1 := hz
    rw [potential_eq_fishW hd1 heq h1.le] at this; exact this
  have hst := norm_flow_lt hd hzs h1 h2
  obtain ⟨h4, h5⟩ := isTrajectory_fishW hd z
  -- the same curve is a trajectory for `ρ`
  have h6 : IsTrajectory (potential ρ) fun t => flow (fishW d) t z := fun t => by
    have h7 : gradient (potential ρ) (flow (fishW d) t z).1 =
        gradient (fishW d) (flow (fishW d) t z).1 := by
      refine Filter.EventuallyEq.gradient_eq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hst t)] with x hx
      exact potential_eq_fishW hd1 heq (le_of_lt hx)
    have := h4 t
    rw [← h7] at this
    exact this
  obtain ⟨-, h7, h8, -⟩ := flowWellPosed d hd _ ρ hρ
  have h9 := (h7 z).unique (h8 z) ⟨h6, h5⟩
  have h10 : 0 < angMomSq z := lt_trans (by positivity) h2
  have hL : angMom z ∈ Ioo 0 1 := ⟨Real.sqrt_pos.2 h10, by
    rw [angMom, Real.sqrt_lt' one_pos, one_pow]; exact h3⟩
  obtain ⟨⟨-, t, ht, h11⟩, -⟩ := Ex.fishW_circles hd hzs hL
  exact ⟨hz, t, ht, (congrFun h9 t).trans h11⟩

/-- `𝒵` contains a non-empty open subset of `Σ` if `ρ = ρ_∞` on a ball of radius `R > 1`. -/
theorem containsOpen_of_eq_fishEye (hd : 2 ≤ d) (hR : 1 < R) (hρ : InClass g ρ)
    (heq : ∀ x, ‖x‖ ≤ R → ρ x = fishEye d x) : ContainsOpen (potential ρ) := by
  set LR : ℝ := 2 * R / (1 + R ^ 2) with hLR
  have hLR0 : 0 < LR := by positivity
  have hLR1 : LR < 1 := by rw [hLR, div_lt_one (by positivity)]; nlinarith
  refine ⟨{z | ‖z.1‖ < R ∧ LR ^ 2 < angMomSq z ∧ angMomSq z < 1}, ?_, ?_, fun z hz =>
    mem_closedPts_of_eq_fishEye hd (by linarith) hρ heq hz.2 hz.1.1 hz.1.2.1 hz.1.2.2⟩
  · have h1 : Continuous fun z : Phase d => ‖z.1‖ := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter ((isOpen_lt continuous_const
      continuous_angMomSq).inter (isOpen_lt continuous_angMomSq continuous_const))
  -- the point `x = e₀`, `p = s e₀ + √(1-s²) e₁` with a small `s > 0`
  let e₀ : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Pos d := EuclideanSpace.single ⟨1, by omega⟩ 1
  have n0 : ‖e₀‖ = 1 := by simp [e₀]
  have n1 : ‖e₁‖ = 1 := by simp [e₁]
  have n01 : inner ℝ e₀ e₁ = (0 : ℝ) := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 < 1 - LR ^ 2 := by
    have : 0 < 1 - LR ^ 2 := by nlinarith
    refine ⟨√((1 - LR ^ 2) / 2), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]; linarith
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  let p : Pos d := s • e₀ + √(1 - s ^ 2) • e₁
  have hin : inner ℝ e₀ p = s := by
    simp only [p, inner_add_right, inner_smul_right, n01, real_inner_self_eq_norm_sq, n0]; ring
  have hp : ‖p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [p, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, n01,
      real_inner_comm e₀ e₁, real_inner_self_eq_norm_sq, n0, n1, RCLike.conj_to_real]
    nlinarith [Real.sq_sqrt hs2]
  have hL2 : angMomSq ((e₀, p) : Phase d) = 1 - s ^ 2 := by
    simp only [angMomSq, n0, hp, hin]; ring
  refine ⟨(e₀, p), ⟨by simpa [n0] using hR, ?_, ?_⟩, ?_⟩
  · rw [hL2]; linarith
  · rw [hL2]; have := pow_pos hs0 2; linarith
  · change ‖p‖ ^ 2 = potential ρ e₀
    rw [hp, potential_eq_fishW (by omega) heq (by rw [n0]; exact hR.le), fishW, n0]; norm_num

end EqFishEye

/-- **The end of Section 9.**  Let `d ≥ 2`, and let `ρ` be a smooth, strictly positive
`Λℤ^d`-periodic density that is equal to the fish-eye density `ρ_∞ = 2^d L₀ (1+|x|²)^{-d}` for
`|x| ≤ R`, with `R > 1`.  Then the expected term is wrong for `ρ`, and
`limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`. -/
theorem periodic_expectedTerm_fails (hd : 2 ≤ d) {Λ R : ℝ} (hR : 1 < R) {ρ : Pos d → ℝ}
    (hρ : InClass (.periodic Λ) ρ) (heq : ∀ x, ‖x‖ ≤ R → ρ x = fishEye d x) :
    ¬ ExpectedTerm (.periodic Λ) ρ ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatio (.periodic Λ) ρ := by
  obtain ⟨-, -, h1, h2⟩ := criterion d hd _ ρ hρ
  have hgap := h1 ⟨Λ, rfl⟩
  obtain ⟨h3, h4, -⟩ := (criterionConsequences d hd _ ρ hρ).1 hgap
  have h5 := h3 (h4 (containsOpen_of_eq_fishEye hd hR hρ heq))
  exact ⟨h5, (h2 hgap).2 h5⟩

/-! ## Existence -/

/-- For `0 < R < Λ/2` there is a smooth, strictly positive `Λℤ^d`-periodic density that is equal to
`ρ_∞` for `|x| ≤ R`: with a cut-off `χ` that is `1` for `|x| ≤ R` and `0` for `|x| ≥ Λ/2`, take
`1 + ∑_k (χ (ρ_∞ - 1))(x + Λk)`. -/
theorem exists_periodic_eq_fishEye (hd : 2 ≤ d) {Λ R : ℝ} (hR : 0 < R) (hΛ : 2 * R < Λ) :
    ∃ ρ : Pos d → ℝ, InClass (.periodic Λ) ρ ∧ ∀ x, ‖x‖ ≤ R → ρ x = fishEye d x := by
  have hΛ0 : 0 < Λ := by linarith
  have hf := inClass_fishEye hd
  let χ : ContDiffBump (0 : Pos d) := ⟨R, Λ / 2, hR, by linarith⟩
  have hχ1 : ∀ x, ‖x‖ ≤ R → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  have hχ0 : ∀ x, Λ / 2 ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hsep : ∀ a : Fin d → ℤ, a ≠ 0 → 2 * (Λ / 2) ≤ ‖Loc.latt (d := d) Λ a‖ := fun a ha => by
    linarith [Loc.le_norm_latt hΛ0 ha]
  have h1 : Loc.IsHole (Loc.latt Λ) χ (Λ / 2) := ⟨χ.contDiff, fun _ => χ.nonneg, hχ0, hsep⟩
  have h2 : Loc.IsHole (Loc.latt Λ) (fun x => χ x * fishEye d x) (Λ / 2) :=
    ⟨χ.contDiff.mul hf.smooth, fun x => mul_nonneg χ.nonneg (hf.pos x).le,
      fun x hx => by rw [hχ0 x hx, zero_mul], hsep⟩
  have hQ := Loc.isTiling_latt (d := d) hΛ0
  refine ⟨fun x => 1 - Loc.periodize (Loc.latt Λ) χ x +
    Loc.periodize (Loc.latt Λ) (fun x => χ x * fishEye d x) x,
    ⟨(contDiff_const.sub (h1.contDiff_periodize hQ)).add (h2.contDiff_periodize hQ), fun x => ?_,
      hΛ0, fun k x => ?_⟩, fun x hx => ?_⟩
  · by_cases h : ∃ a, ‖x + Loc.latt Λ a‖ < Λ / 2
    · obtain ⟨a, ha⟩ := h
      rw [h1.periodize_eq ha, h2.periodize_eq ha]
      have h3 := hf.pos (x + Loc.latt Λ a)
      have h4 : 0 ≤ χ (x + Loc.latt Λ a) := χ.nonneg
      have h5 : χ (x + Loc.latt Λ a) ≤ 1 := χ.le_one
      rcases h5.eq_or_lt with h6 | h6
      · rw [h6]; linarith
      · linarith [mul_nonneg h4 h3.le]
    · push Not at h
      rw [Loc.periodize_eq_zero fun a => h1.zero _ (h a),
        Loc.periodize_eq_zero fun a => h2.zero _ (h a)]
      norm_num
  · have h3 := Loc.periodize_add (v := Loc.latt Λ) (φ := χ) x k
    have h4 := Loc.periodize_add (v := Loc.latt Λ) (φ := fun x => χ x * fishEye d x) x k
    change 1 - Loc.periodize _ _ (x + Loc.latt Λ k) + Loc.periodize _ _ (x + Loc.latt Λ k) = _
    rw [h3, h4]
  · have h3 : ‖x + Loc.latt (d := d) Λ 0‖ < Λ / 2 := by rw [map_zero, add_zero]; linarith
    simp only [h1.periodize_eq h3, h2.periodize_eq h3]
    rw [map_zero, add_zero, hχ1 x hx]
    ring

/-- For every `d ≥ 2` and every `Λ > 2` there is a smooth, strictly positive `Λℤ^d`-periodic density
for which the expected term is wrong, with `limsup_N ℰ(ρ_N)/P(ρ_N) > β_d`.  It can be chosen equal
to `ρ_∞` on a ball with radius `R > 1`. -/
theorem exists_periodic_expectedTerm_fails (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 2 < Λ) :
    ∃ (R : ℝ) (ρ : Pos d → ℝ), 1 < R ∧ InClass (.periodic Λ) ρ ∧
      (∀ x, ‖x‖ ≤ R → ρ x = fishEye d x) ∧ ¬ ExpectedTerm (.periodic Λ) ρ ∧
      ((expectedCoeff d : ℝ) : EReal) < limsupRatio (.periodic Λ) ρ := by
  have hR : 1 < (1 + Λ / 2) / 2 := by linarith
  obtain ⟨ρ, h1, h2⟩ := exists_periodic_eq_fishEye hd (R := (1 + Λ / 2) / 2) (Λ := Λ)
    (by linarith) (by linarith)
  exact ⟨_, ρ, hR, h1, h2, periodic_expectedTerm_fails hd hR h1 h2⟩

end NextOrder

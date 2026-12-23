module

public import NextOrder.Examples.GapStep

/-!
# The gap argument: all bounded functions (node X05)

`gap_all`: under the hypothesis of `gap_step`, `N_g(ξ) → 0` for every bounded Borel function `g`
that vanishes outside an interval `[a,b]`, `a > 0`.

**Proof.**  Let `χ` be a smoothing kernel with `χ^(s) = 0` for `|s| ≥ s₀`, and `|χ^| ≥ 1/2` on
`[0,r)`.  Cut `[0,b]` into the intervals `[jr,(j+1)r)`.  On such an interval
`g(x) = χ^(x - jr) h_j(x)` with a bounded function `h_j`.  Now use `raj_comp` on the product space
`Om × {1, ..., K}` for the function `kS(z)` and the density `h_j`.  Its hypothesis is
`gap_step_prod`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Complex Set

namespace NextOrder.Ex

variable {Om : Type*} [MeasurableSpace Om] {κ : Measure Om} [SFinite κ] {om S mu ψ : Om → ℝ}
  {s₀ A : ℝ}

/-- X04, X05.  If the variation in the direction `ψ` is at most quadratic in the limit, then the
sums `Ng` tend to zero for every bounded `g` with compact support in `(0,∞)`. -/
theorem gap_all (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ) (hψm : Measurable ψ)
    (hA : 0 ≤ A)
    (hlim : ∀ t : ℝ, ∀ η > 0, ∀ᶠ ξ in atTop, Gt κ om S mu ψ t ξ ≤ A * t ^ 2 + η) {g : ℝ → ℂ}
    (hg : Measurable g) {C a b : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (ha : 0 < a)
    (hs : ∀ x, x ∉ Icc a b → g x = 0) : Tendsto (Ng κ om S mu ψ g) atTop (𝓝 0) := by
  have hs₀ := h.s₀_pos
  have hSm := h.S_meas
  -- the kernel and an interval where its transform is not small
  obtain ⟨χ₁, hχ₁⟩ := Op.exists_kernel
  have hχ : IsKernel (kscale χ₁ s₀⁻¹) s₀ := by simpa using hχ₁.scale (inv_pos.2 hs₀)
  set χ := kscale χ₁ s₀⁻¹
  have hXc : Continuous (hatR χ) := hχ.band.continuous_hatR
  have hX0 : hatR χ 0 = 1 := by rw [hatR_zero, hχ.mass, ofReal_one]
  obtain ⟨r, hr, hXr⟩ : ∃ r > 0, ∀ x, 0 ≤ x → x < r → 1 / 2 ≤ ‖hatR χ x‖ := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), 1 / 2 < ‖hatR χ x‖ :=
      (hXc.norm.tendsto 0).eventually_const_lt (by rw [hX0]; norm_num)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨r, hr, fun x hx hxr => (h2 (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx])).le⟩
  -- the pieces
  obtain ⟨J, hJ⟩ := exists_nat_gt (b / r)
  rw [div_lt_iff₀ hr] at hJ
  obtain ⟨K, hK⟩ := exists_nat_ge ((J * r + |b|) / s₀)
  rw [div_le_iff₀ hs₀] at hK
  set q : ℕ → ℝ → ℂ := fun j x =>
    if j * r ≤ x ∧ x < (j + 1) * r then g x / hatR χ (x - j * r) else 0 with hq
  have hqm : ∀ j, Measurable (q j) := fun j => by
    refine Measurable.ite ?_ (hg.div (hXc.measurable.comp (measurable_id.sub_const _)))
      measurable_const
    exact measurableSet_Ico
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hqC : ∀ j x, ‖q j x‖ ≤ 2 * C := fun j x => by
    simp only [hq]
    split_ifs with hx
    · have h3 := hXr (x - j * r) (by linarith [hx.1]) (by linarith [hx.2])
      rw [norm_div, div_le_iff₀ (by linarith)]
      have := hC x
      nlinarith
    · simpa using hC0
  have hgq : ∀ x, g x = ∑ j ∈ Finset.range J, hatR χ (x - j * r) * q j x := fun x => by
    by_cases hx : x ∈ Icc a b
    · have hx0 : 0 ≤ x / r := div_nonneg (ha.le.trans hx.1) hr.le
      have h4 : (⌊x / r⌋₊ : ℝ) * r ≤ x := (le_div_iff₀ hr).1 (Nat.floor_le hx0)
      have h5 : x < (⌊x / r⌋₊ + 1) * r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one _)
      rw [Finset.sum_eq_single ⌊x / r⌋₊]
      · have h6 := hXr (x - ⌊x / r⌋₊ * r) (by linarith) (by linarith)
        have h7 : hatR χ (x - ⌊x / r⌋₊ * r) ≠ 0 := by
          intro h8
          rw [h8] at h6
          norm_num at h6
        simp only [hq]
        rw [ite_eq_left ⟨h4, h5⟩, mul_div_cancel₀ _ h7]
      · intro j _ hj
        simp only [hq]
        rw [ite_eq_right, mul_zero]
        rintro ⟨h6, h7⟩
        refine hj ((Nat.floor_eq_iff hx0).2 ⟨(le_div_iff₀ hr).2 h6, (div_lt_iff₀ hr).2 h7⟩).symm
      · intro h6
        exfalso
        refine h6 (Finset.mem_range.2 ((Nat.floor_lt hx0).2 ((div_lt_iff₀ hr).2 ?_)))
        exact hx.2.trans_lt hJ
    · rw [hs x hx]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hq, hs x hx]
  -- one piece
  have hpiece : ∀ j ∈ Finset.range J, Tendsto (fun ξ : ℝ => ∫ p, coefN om mu ψ K p *
      hatR χ (phS S K p - j * r) * q j (phS S K p) * cexp (-(I * ξ * phS S K p))
      ∂(κ.prod Measure.count)) atTop (𝓝 0) := fun j hj => by
    have h1 : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h2 : (j : ℝ) * r ≤ K * s₀ := by
      have := abs_nonneg b
      have : (j : ℝ) * r ≤ J * r := by gcongr
      linarith
    exact raj_comp (κ.prod Measure.count) (measurable_phS hSm K)
      (integrable_mul_hatR hSm hχ (integrable_coefN h hψ hψm K) (j * r))
      (gap_step_prod h hψ hψm hA hlim hχ (by positivity) h2) (hqm j) (hqC j)
  have hsum := tendsto_finsetSum (Finset.range J) hpiece
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun ξ => ?_
  rw [Ng_eq_prod h hψ hψm hg hC (K := K) (fun x hx => hs x fun hx' => ?_) ξ, ← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    rw [hgq (phS S K p), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro j _
    exact integrable_mul_osc_neg (measurable_phS hSm K).aemeasurable
      ((integrable_mul_hatR hSm hχ (integrable_coefN h hψ hψm K) (j * r)).mul_bdd (c := 2 * C)
        ((hqm j).comp (measurable_phS hSm K)).aestronglyMeasurable (.of_forall fun p => hqC j _)) ξ
  · have h1 := hx'.2
    have h2 := le_abs_self b
    have h3 : 0 ≤ (J : ℝ) * r := by positivity
    nlinarith

end NextOrder.Ex

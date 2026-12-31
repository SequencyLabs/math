import Results.Wall.TwoCharge.Poincare

/-! The key estimate: charges with total zero in disjoint balls have energy at most
`128 π b² Σ ‖q_j‖²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One window: the pairing with a charge of total zero sees only the gradient on the ball. -/
theorem window_le {q h : E3 → H} (hq : Continuous q) (hh : ContDiff ℝ ∞ h) (p : E3) {b : ℝ}
    (hb : 0 < b) (hs : ∀ x, q x ≠ 0 → x ∈ closedBall p b) (h0 : ∫ x, q x = 0) {l : ℝ}
    (hl : 0 < l) :
    ∫ x, ⟪q x, h x⟫ ≤ l / 2 * (∫ x, ‖q x‖ ^ 2)
      + 16 * b ^ 2 / l * ∫ z in closedBall p b, ∑ a, ‖pdv a h z‖ ^ 2 := by
  set B := closedBall p b with hB
  set μ := volume.restrict B with hμ
  have hBm : MeasurableSet B := measurableSet_closedBall
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set V : ℝ := volume.real B with hV
  have hμu : μ.real univ = V := measureReal_restrict_apply_univ _
  have hVpos : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume p hb).ne'
      measure_closedBall_lt_top.ne
  have hμμ : μ.prod μ = (volume.prod volume).restrict (B ×ˢ B) := Measure.prod_restrict _ _
  have hBc : IsCompact (B ×ˢ B) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have icont : ∀ F : E3 × E3 → ℝ, Continuous F → Integrable F (μ.prod μ) := fun F hF => by
    rw [hμμ]; exact ContinuousOn.integrableOn_compact hBc hF.continuousOn
  have hqi : Integrable q μ := hq.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hhi : Integrable h μ :=
    hh.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  -- restriction to the ball loses nothing
  have hz : ∀ x, x ∉ B → q x = 0 := fun x hx => by
    by_contra h
    exact hx (hs x h)
  have hq0 : ∫ x, q x ∂μ = 0 := by
    rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero hz, h0]
  have hA : ∫ x, ⟪q x, h x⟫ = ∫ x, ⟪q x, h x⟫ ∂μ := by
    rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [hz x hx, inner_zero_left]
  have hQ : ∫ x, ‖q x‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂μ := by
    rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp [hz x hx]
  set A : ℝ := ∫ x, ⟪q x, h x⟫ ∂μ with hAdef
  set Q : ℝ := ∫ x, ‖q x‖ ^ 2 ∂μ with hQdef
  set I : ℝ := ∫ z in B, ∑ a, ‖pdv a h z‖ ^ 2 with hIdef
  have i1 : Integrable (fun z : E3 × E3 => ⟪q z.1, h z.1⟫) (μ.prod μ) :=
    icont _ ((hq.comp continuous_fst).inner (hh.continuous.comp continuous_fst))
  have i2 : Integrable (fun z : E3 × E3 => ⟪q z.1, h z.2⟫) (μ.prod μ) :=
    icont _ ((hq.comp continuous_fst).inner (hh.continuous.comp continuous_snd))
  have e1 : ∫ z, ⟪q z.1, h z.1⟫ ∂(μ.prod μ) = V * A := by
    rw [integral_fun_fst (fun x => ⟪q x, h x⟫), hμu, smul_eq_mul]
  have e2 : ∫ z, ⟪q z.1, h z.2⟫ ∂(μ.prod μ) = 0 := by
    rw [integral_prod _ i2]
    have e3 : ∀ x, ∫ y, ⟪q x, h y⟫ ∂μ = ⟪∫ y, h y ∂μ, q x⟫ := fun x => by
      rw [integral_inner hhi, real_inner_comm]
    simp only [e3]
    rw [integral_inner hqi, hq0, inner_zero_right]
  have i3 : Integrable (fun z : E3 × E3 => ⟪q z.1, h z.1 - h z.2⟫) (μ.prod μ) := by
    simp only [inner_sub_right]
    exact i1.sub i2
  have i4 : Integrable (fun z : E3 × E3 => l / 2 * ‖q z.1‖ ^ 2) (μ.prod μ) :=
    icont _ (continuous_const.mul ((hq.comp continuous_fst).norm.pow 2))
  have i5 : Integrable (fun z : E3 × E3 => 1 / (2 * l) * ‖h z.1 - h z.2‖ ^ 2) (μ.prod μ) :=
    icont _ (continuous_const.mul (((hh.continuous.comp continuous_fst).sub
      (hh.continuous.comp continuous_snd)).norm.pow 2))
  have e4 : V * A = ∫ z, ⟪q z.1, h z.1 - h z.2⟫ ∂(μ.prod μ) := by
    simp only [inner_sub_right]
    rw [integral_sub i1 i2, e1, e2, sub_zero]
  have hpt : ∀ z : E3 × E3, ⟪q z.1, h z.1 - h z.2⟫
      ≤ l / 2 * ‖q z.1‖ ^ 2 + 1 / (2 * l) * ‖h z.1 - h z.2‖ ^ 2 := by
    intro z
    refine (real_inner_le_norm _ _).trans ?_
    have h1 : 0 ≤ (l * ‖q z.1‖ - ‖h z.1 - h z.2‖) ^ 2 / (2 * l) := by positivity
    have h2 : (l * ‖q z.1‖ - ‖h z.1 - h z.2‖) ^ 2 / (2 * l)
        = l / 2 * ‖q z.1‖ ^ 2 + 1 / (2 * l) * ‖h z.1 - h z.2‖ ^ 2
          - ‖q z.1‖ * ‖h z.1 - h z.2‖ := by
      field_simp
      ring
    linarith
  have h6 : V * A ≤ l / 2 * (V * Q)
      + 1 / (2 * l) * ∫ z, ‖h z.1 - h z.2‖ ^ 2 ∂(μ.prod μ) := by
    rw [e4]
    refine (integral_mono i3 (i4.add i5) hpt).trans (le_of_eq ?_)
    rw [integral_add' i4 i5, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun x => ‖q x‖ ^ 2), hμu, smul_eq_mul]
  have h7 := poincare hh p hb.le
  rw [← hB, ← hμ, ← hV, ← hIdef] at h7
  have h8 : V * A ≤ V * (l / 2 * Q + 16 * b ^ 2 / l * I) := by
    refine h6.trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 (by positivity))).trans
      (le_of_eq ?_)
    field_simp
    ring
  rw [hA, hQ]
  exact le_of_mul_le_mul_left h8 hVpos

/-- The key estimate for smooth charges. -/
theorem en_key_smooth {m : ℕ} {q : Fin m → E3 → H} (hq : ∀ j, Smooth (q j)) (p : Fin m → E3)
    {b : ℝ} (hb : 0 < b) (hs : ∀ j x, q j x ≠ 0 → x ∈ closedBall (p j) b)
    (hd : Pairwise (Function.onFun Disjoint fun j => closedBall (p j) b))
    (h0 : ∀ j, ∫ x, q j x = 0) :
    en (∑ j, q j) (∑ j, q j) ≤ 128 * Real.pi * b ^ 2 * ∑ j, ∫ x, ‖q j x‖ ^ 2 := by
  set f : E3 → H := ∑ j, q j with hf
  have hfs : Smooth f := by
    refine Finset.sum_induction q Smooth (fun g h hg hh => ?_) ?_ (fun j _ => hq j)
    · exact ⟨hg.1.add hh.1, hg.2.add hh.2⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  set Q : ℝ := ∑ j, ∫ x, ‖q j x‖ ^ 2 with hQ
  have hπ := Real.pi_pos
  set l : ℝ := 128 * Real.pi * b ^ 2 with hl
  have hlpos : 0 < l := by positivity
  set ρ₁ : ℝ := ∑ j, ‖p j‖ + b with hρ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR, hcut⟩ := exists_cut hfs ρ₁ (ε := 4 * Real.pi * ε) (by positivity)
  have hsub : ∀ j, closedBall (p j) b ⊆ closedBall (0 : E3) R := by
    intro j
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    have : ‖p j‖ ≤ ∑ i, ‖p i‖ :=
      Finset.single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  have hgc : Continuous (gsq f) := continuous_gsq hfs
  have hgi : ∀ j, IntegrableOn (gsq f) (closedBall (p j) b) := fun j =>
    hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsum : ∑ j, ∫ z in closedBall (p j) b, gsq f z
      ≤ 4 * Real.pi * en f f + 4 * Real.pi * ε := by
    have h1 : ∫ z in ⋃ j, closedBall (p j) b, gsq f z
        = ∑ j, ∫ z in closedBall (p j) b, gsq f z :=
      integral_iUnion_fintype (fun _ => measurableSet_closedBall) hd hgi
    rw [← h1]
    refine le_trans ?_ hcut
    refine setIntegral_mono_set
      (hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (ae_of_all _ fun z => gsq_nonneg _ _) ?_
    exact Eventually.of_forall (iUnion_subset hsub)
  have hen : en f f = ∑ j, ∫ x, ⟪q j x, pot f x⟫ := by
    rw [← integral_finsetSum _ (fun j _ => integrable_en (hq j).charge hfs.charge)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← sum_inner, hf, Finset.sum_apply]
  have h2 : en f f ≤ l / 2 * Q + 16 * b ^ 2 / l * (4 * Real.pi * en f f + 4 * Real.pi * ε) := by
    have h3 : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∫ x, ⟪q j x, pot f x⟫
        ≤ l / 2 * (∫ x, ‖q j x‖ ^ 2)
          + 16 * b ^ 2 / l * ∫ z in closedBall (p j) b, gsq f z := fun j _ =>
      window_le (hq j).charge.1 (contDiff_pot hfs) (p j) hb (hs j) (h0 j) hlpos
    calc en f f = ∑ j, ∫ x, ⟪q j x, pot f x⟫ := hen
      _ ≤ ∑ j, (l / 2 * (∫ x, ‖q j x‖ ^ 2)
            + 16 * b ^ 2 / l * ∫ z in closedBall (p j) b, gsq f z) := Finset.sum_le_sum h3
      _ = l / 2 * Q + 16 * b ^ 2 / l * ∑ j, ∫ z in closedBall (p j) b, gsq f z := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h4 : 16 * b ^ 2 / l * (4 * Real.pi * en f f + 4 * Real.pi * ε) = (en f f + ε) / 2 := by
    rw [hl]
    field_simp
    ring
  rw [h4] at h2
  linarith

/-! ### Mollification -/

/-- The mollifiers. -/
def mol (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨r / (n + 1) / 2, r / (n + 1), by positivity, half_lt_self (by positivity)⟩

/-- The mollified charge. -/
def moll (r : ℝ) (hr : 0 < r) (n : ℕ) (q : E3 → H) : E3 → H :=
  (mol r hr n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q

theorem moll_smooth {q : E3 → H} (hq : Charge q) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Smooth (moll r hr n q) := by
  refine ⟨?_, ?_⟩
  · exact (mol r hr n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (mol r hr n).contDiff_normed
      hq.1.locallyIntegrable
  · exact (mol r hr n).hasCompactSupport_normed.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hq.2

omit [CompleteSpace H] in
theorem moll_zero {q : E3 → H} {r : ℝ} (hr : 0 < r) (n : ℕ) {p : E3} {a : ℝ}
    (hs : ∀ x, q x ≠ 0 → x ∈ closedBall p a) (x : E3) (hx : moll r hr n q x ≠ 0) :
    x ∈ closedBall p (a + r) := by
  by_contra h
  refine hx (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))
  change (mol r hr n).normed volume t • q (x - t) = 0
  by_cases h1 : (mol r hr n).normed volume t = 0
  · rw [h1, zero_smul]
  by_cases h2 : q (x - t) = 0
  · rw [h2, smul_zero]
  refine absurd ?_ h
  have h3 : t ∈ ball (0 : E3) (mol r hr n).rOut := by
    rw [← (mol r hr n).support_normed_eq (μ := volume)]; exact h1
  have h4 : ‖t‖ ≤ r := by
    rw [mem_ball_zero_iff] at h3
    refine h3.le.trans ?_
    change r / (n + 1) ≤ r
    exact div_le_self hr.le (by simp)
  have h5 := mem_closedBall.1 (hs _ h2)
  rw [mem_closedBall]
  have h6 : dist x (x - t) = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel]
  linarith [dist_triangle x (x - t) p]

theorem moll_integral {q : E3 → H} (hq : Charge q) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, moll r hr n q x = ∫ x, q x := by
  unfold moll
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (mol r hr n).integrable_normed
    (hq.1.integrable_of_hasCompactSupport hq.2), (mol r hr n).integral_normed]
  simp

theorem moll_tendsto {q : E3 → H} (hq : Continuous q) {r : ℝ} (hr : 0 < r) (x : E3) :
    Tendsto (fun n => moll r hr n q x) atTop (𝓝 (q x)) := by
  refine ContDiffBump.convolution_tendsto_right_of_continuous ?_ hq x
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  change r * (1 / ((n : ℝ) + 1)) = r / (n + 1)
  ring

omit [CompleteSpace H] in
theorem moll_norm_le {q : E3 → H} {r : ℝ} (hr : 0 < r) (n : ℕ) {M : ℝ}
    (hM : ∀ x, ‖q x‖ ≤ M) (x : E3) : ‖moll r hr n q x‖ ≤ M := by
  have hi := (mol r hr n).integrable_normed (μ := volume)
  refine (norm_integral_le_of_norm_le (hi.mul_const M) (ae_of_all _ fun t => ?_)).trans
    (le_of_eq ?_)
  · change ‖(mol r hr n).normed volume t • q (x - t)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ((mol r hr n).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hM _) ((mol r hr n).nonneg_normed t)
  · rw [integral_mul_const, (mol r hr n).integral_normed, one_mul]

/-- The energy is continuous under bounded convergence with supports in one ball. -/
theorem en_tendsto {f g : ℕ → E3 → H} {f₀ g₀ : E3 → H} (hf : ∀ n, Charge (f n))
    (hg : ∀ n, Charge (g n)) {M R : ℝ} (hMf : ∀ n x, ‖f n x‖ ≤ M) (hMg : ∀ n x, ‖g n x‖ ≤ M)
    (hsf : ∀ n x, f n x ≠ 0 → x ∈ closedBall (0 : E3) R)
    (hsg : ∀ n x, g n x ≠ 0 → x ∈ closedBall (0 : E3) R)
    (hlf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hlg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g₀ x))) :
    Tendsto (fun n => en (f n) (g n)) atTop (𝓝 (en f₀ g₀)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMf 0 0)
  set K := closedBall (0 : E3) R with hK
  set k : E3 → ℝ := (closedBall (0 : E3) (R + R)).indicator cou with hk
  have hki : Integrable k :=
    (locallyIntegrable_cou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hk0 : ∀ x, 0 ≤ k x := fun x =>
    indicator_nonneg (fun _ _ => by unfold cou; positivity) _
  -- pointwise bound of the potential integrand, at points of the ball
  have hpt : ∀ n, ∀ x ∈ K, ∀ y, ‖cou (x - y) • g n y‖ ≤ M * k (x - y) := by
    intro n x hx y
    rcases eq_or_ne (g n y) 0 with h0 | h0
    · simp only [h0, smul_zero, norm_zero]; exact mul_nonneg hM0 (hk0 _)
    have hmem : x - y ∈ closedBall (0 : E3) (R + R) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 hx)
        (mem_closedBall_zero_iff.1 (hsg n y h0)))
    have hcou : 0 ≤ cou (x - y) := by unfold cou; positivity
    rw [hk, indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg hcou, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMg _ _) hcou
  have hkx : ∀ x, Integrable (fun y => M * k (x - y)) := fun x =>
    (hki.comp_sub_left x).const_mul M
  have hkint : ∀ x, ∫ y, M * k (x - y) = M * ∫ y, k y := fun x => by
    rw [integral_const_mul, integral_sub_left_eq_self k volume x]
  have hpot : ∀ x ∈ K, Tendsto (fun n => pot (g n) x) atTop (𝓝 (pot g₀ x)) := by
    intro x hx
    simp only [pot_eq]
    refine tendsto_integral_of_dominated_convergence (fun y => M * k (x - y))
      (fun n => ?_) (hkx x) (fun n => ae_of_all _ (hpt n x hx)) (ae_of_all _ fun y => ?_)
    · have h := (convEx (hg n) x).integrable_swap
      exact (by simpa using h : Integrable (fun y => cou (x - y) • g n y)).aestronglyMeasurable
    · exact (hlg y).const_smul _
  have hpotb : ∀ n, ∀ x ∈ K, ‖pot (g n) x‖ ≤ M * ∫ y, k y := by
    intro n x hx
    rw [pot_eq, ← hkint x]
    exact norm_integral_le_of_norm_le (hkx x) (ae_of_all _ (hpt n x hx))
  unfold en
  refine tendsto_integral_of_dominated_convergence
    (K.indicator fun _ => M * (M * ∫ y, k y)) (fun n => ?_) ?_ (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · exact (integrable_en (hf n) (hg n)).aestronglyMeasurable
  · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hMf _ _) (hpotb n x hx) (norm_nonneg _) hM0)
    · have h0 : f n x = 0 := by
        by_contra h
        exact hx (hsf n x h)
      rw [indicator_of_notMem hx, h0, inner_zero_left, norm_zero]
  · by_cases hx : x ∈ K
    · exact (hlf x).inner (hpot x hx)
    · have h0 : ∀ n, f n x = 0 := fun n => by
        by_contra h
        exact hx (hsf n x h)
      have h1 : f₀ x = 0 :=
        tendsto_nhds_unique (hlf x) (by simp only [h0]; exact tendsto_const_nhds)
      simp [h0, h1]

/-- A charge supported in a ball around `p` is supported in a ball around `0`. -/
theorem subset_ball_zero (p : E3) (c : ℝ) :
    closedBall p c ⊆ closedBall (0 : E3) (c + ‖p‖) :=
  closedBall_subset_closedBall' (by rw [dist_zero_right])

/-- The Coulomb energy is nonnegative. -/
theorem en_nonneg {f : E3 → H} (hf : Charge f) : 0 ≤ en f f := by
  obtain ⟨M, hM⟩ := hf.1.bounded_above_of_compact_support hf.2
  obtain ⟨R, hR⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : E3)
  have hs : ∀ x, f x ≠ 0 → x ∈ closedBall (0 : E3) R := fun x hx => hR (subset_tsupport _ hx)
  have hsub : closedBall (0 : E3) R ⊆ closedBall (0 : E3) (R + 1) :=
    closedBall_subset_closedBall (by linarith)
  have h := en_tendsto (f := fun n => moll 1 one_pos n f) (g := fun n => moll 1 one_pos n f)
    (f₀ := f) (g₀ := f) (M := M) (R := R + 1)
    (fun n => (moll_smooth hf one_pos n).charge) (fun n => (moll_smooth hf one_pos n).charge)
    (fun n x => moll_norm_le one_pos n hM x) (fun n x => moll_norm_le one_pos n hM x)
    (fun n x hx => moll_zero one_pos n hs x hx) (fun n x hx => moll_zero one_pos n hs x hx)
    (fun x => moll_tendsto hf.1 one_pos x) (fun x => moll_tendsto hf.1 one_pos x)
  exact ge_of_tendsto' h fun n => en_nonneg_smooth (moll_smooth hf one_pos n)

/-- **The key estimate**: charges with total zero in disjoint balls. -/
theorem en_key {m : ℕ} {q : Fin m → E3 → H} (hq : ∀ j, Continuous (q j)) (p : Fin m → E3)
    {a b : ℝ} (hab : a < b) (hb : 0 < b) (hs : ∀ j x, q j x ≠ 0 → x ∈ closedBall (p j) a)
    (hd : Pairwise (Function.onFun Disjoint fun j => closedBall (p j) b))
    (h0 : ∀ j, ∫ x, q j x = 0) :
    en (∑ j, q j) (∑ j, q j) ≤ 128 * Real.pi * b ^ 2 * ∑ j, ∫ x, ‖q j x‖ ^ 2 := by
  have hr : 0 < b - a := by linarith
  have hqc : ∀ j, Charge (q j) := fun j => ⟨hq j, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (p j) a) (hs j)⟩
  have hM : ∀ j, ∃ M, ∀ x, ‖q j x‖ ≤ M := fun j =>
    (hq j).bounded_above_of_compact_support (hqc j).2
  choose M hM using hM
  have hM0 : ∀ j, 0 ≤ M j := fun j => (norm_nonneg _).trans (hM j 0)
  set M' : ℝ := ∑ j, M j with hM'
  set R : ℝ := b + ∑ j, ‖p j‖ with hR
  have hsR : ∀ j x, x ∈ closedBall (p j) b → x ∈ closedBall (0 : E3) R := by
    intro j x hx
    refine closedBall_subset_closedBall ?_ (subset_ball_zero (p j) b hx)
    exact add_le_add le_rfl
      (Finset.single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  set qn : ℕ → Fin m → E3 → H := fun n j => moll (b - a) hr n (q j) with hqn
  have hqns : ∀ n j x, qn n j x ≠ 0 → x ∈ closedBall (p j) b := by
    intro n j x hx
    have := moll_zero hr n (hs j) x hx
    rwa [add_sub_cancel] at this
  have hsm : ∀ n j, Smooth (qn n j) := fun n j => moll_smooth (hqc j) hr n
  have hsumn : ∀ n x, ‖(∑ j, qn n j) x‖ ≤ M' := fun n x => by
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => moll_norm_le hr n (hM j) x)
  have hsums : ∀ n x, (∑ j, qn n j) x ≠ 0 → x ∈ closedBall (0 : E3) R := by
    intro n x hx
    rw [Finset.sum_apply] at hx
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact hsR j x (hqns n j x hj)
  have hsumc : ∀ n, Charge (∑ j, qn n j) := fun n => Charge.sum fun j => (hsm n j).charge
  have hsuml : ∀ x, Tendsto (fun n => (∑ j, qn n j) x) atTop (𝓝 ((∑ j, q j) x)) := by
    intro x
    simp only [Finset.sum_apply]
    exact tendsto_finsetSum _ fun j _ => moll_tendsto (hq j) hr x
  have h1 := en_tendsto hsumc hsumc hsumn hsumn hsums hsums hsuml hsuml
  have h2 : Tendsto (fun n => 128 * Real.pi * b ^ 2 * ∑ j, ∫ x, ‖qn n j x‖ ^ 2) atTop
      (𝓝 (128 * Real.pi * b ^ 2 * ∑ j, ∫ x, ‖q j x‖ ^ 2)) := by
    refine (tendsto_finsetSum _ fun j _ => ?_).const_mul _
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (p j) b).indicator fun _ => M j ^ 2) (fun n => ?_) ?_
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact ((hsm n j).charge.1.norm.pow 2).aestronglyMeasurable
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    · by_cases hx : x ∈ closedBall (p j) b
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (moll_norm_le hr n (hM j) x) 2
      · have h3 : qn n j x = 0 := by
          by_contra h
          exact hx (hqns n j x h)
        rw [indicator_of_notMem hx, h3]
        simp
    · exact ((moll_tendsto (hq j) hr x).norm).pow 2
  refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
  refine en_key_smooth (hsm n) p hb (hqns n) hd fun j => ?_
  rw [moll_integral (hqc j) hr n, h0]

/-- Cauchy-Schwarz for the Coulomb energy, in the form of a weighted sum. -/
theorem en_cs {f g : E3 → H} (hf : Charge f) (hg : Charge g) {l : ℝ} (hl : 0 < l) :
    |en f g| ≤ (l * en f f + en g g / l) / 2 := by
  have key : ∀ c : ℝ, 0 ≤ c * c * en f f + 2 * c * en f g + en g g := by
    intro c
    have h := en_nonneg ((hf.smul c).add hg)
    rw [en_add_left (hf.smul c) hg ((hf.smul c).add hg), en_add_right (hf.smul c) (hf.smul c) hg,
      en_add_right hg (hf.smul c) hg, en_symm hg (hf.smul c)] at h
    simp only [en_smul_left, en_smul_right] at h
    linarith
  have h1 := key l
  have h2 := key (-l)
  have e : (l * en f f + en g g / l) / 2 = (l * l * en f f + en g g) / (2 * l) := by
    field_simp
  rw [e, abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The energy is unchanged by maps that preserve the pairing. -/
theorem en_unitary {f g : E3 → H} (L₁ L₂ : H →L[ℝ] H)
    (h : ∀ u v : H, ⟪L₁ u, L₂ v⟫ = ⟪u, v⟫) (hg : Charge g) :
    en (fun z => L₁ (f z)) (fun z => L₂ (g z)) = en f g := by
  have hp : ∀ x, pot (fun z => L₂ (g z)) x = L₂ (pot g x) := by
    intro x
    have hi : Integrable (fun y => cou (x - y) • g y) := (convEx hg x).integrable_swap
    rw [pot_eq, pot_eq, ← L₂.integral_comp_comm hi]
    simp only [map_smul]
  unfold en
  simp only [hp, h]

end Results.Wall.TwoCharge

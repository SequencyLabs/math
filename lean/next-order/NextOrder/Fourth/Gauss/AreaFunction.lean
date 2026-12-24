module

public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3

/-!
# The area function (F5')

`A_δ(L²) = ∫_δ^{K(L)} I(κ,L²) dκ` with `K(L) = κ_max(L²)`.  With `P_m = per (mono 0 0 m)` one has
`I = -P_1 - L/2` for `L ≥ 0`, `∂_L P_m = m L P_{m-2}`, and `K' = -L - √(L²+4K)`.  So the first
three derivatives of `L ↦ A_δ(L²)` are explicit; the boundary term of the first one vanishes since
`I(K(L),L²) = 0`.  All remaining terms are `O(log^K(1/δ))`, because
`L^n |P_{-j}| ≤ C ℓ^K κ⁻¹` for `j ≤ n + 2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

/-! ### Derivative of an integral with a moving end point -/

/-- Leibniz' rule with a moving upper end point. -/
theorem G6.leib {F F' : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {k' a b L₀ x₁ : ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc a b ×ˢ Ioo 0 x₁))
    (hF' : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Icc a b ×ˢ Ioo 0 x₁))
    (hd : ∀ κ ∈ Icc a b, ∀ L ∈ Ioo 0 x₁, HasDerivAt (F κ) (F' κ L) L)
    (hk : HasDerivAt k k' L₀) (hL : L₀ ∈ Ioo 0 x₁) (hk0 : k L₀ ∈ Ioo a b) :
    HasDerivAt (fun L => ∫ κ in a..k L, F κ L)
      (k' * F (k L₀) L₀ + ∫ κ in a..k L₀, F' κ L₀) L₀ := by
  have slice : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2)
      (Icc a b ×ˢ Ioo 0 x₁) → ∀ L ∈ Ioo 0 x₁, ContinuousOn (fun κ => G κ L) (Icc a b) := by
    intro G hG L hL
    exact hG.comp (f := fun κ : ℝ => (κ, L)) (by fun_prop) fun κ hκ => ⟨hκ, hL⟩
  have slice_int : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2)
      (Icc a b ×ˢ Ioo 0 x₁) → ∀ L ∈ Ioo 0 x₁, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      IntervalIntegrable (fun κ => G κ L) volume u v := by
    intro G hG L hL u hu v hv
    exact ((slice hG L hL).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hab : a ≤ b := hk0.1.le.trans hk0.2.le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hk1 : k L₀ ∈ Icc a b := Ioo_subset_Icc_self hk0
  -- fixed end point
  have p1 : HasDerivAt (fun L => ∫ κ in a..k L₀, F κ L) (∫ κ in a..k L₀, F' κ L₀) L₀ := by
    obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hL)
    have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall L₀ ε) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hF'.mono (prod_mono_right hεs))
    have hsub : uIoc a (k L₀) ⊆ Icc a b :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hk1)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun L κ => F κ L) (F' := fun L κ => F' κ L) (bound := fun _ => M)
      (Metric.closedBall_mem_nhds L₀ hε) ?_ (slice_int hF L₀ hL a ha _ hk1) ?_ ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hL] with L hL'
      exact (slice_int hF L hL' a ha _ hk1).def'.aestronglyMeasurable
    · exact (slice_int hF' L₀ hL a ha _ hk1).def'.aestronglyMeasurable
    · exact Eventually.of_forall fun κ hκ L hL' => hM (κ, L) ⟨hsub hκ, hL'⟩
    · exact Eventually.of_forall fun κ hκ L hL' => hd κ (hsub hκ) L (hεs hL')
  -- moving end point
  have hkc : Tendsto k (𝓝 L₀) (𝓝 (k L₀)) := hk.continuousAt
  have hkn : ∀ᶠ L in 𝓝 L₀, k L ∈ Ioo a b := hkc.eventually (isOpen_Ioo.mem_nhds hk0)
  have hLn : ∀ᶠ L in 𝓝 L₀, L ∈ Ioo 0 x₁ := isOpen_Ioo.mem_nhds hL
  have hFc : ContinuousAt (fun q : ℝ × ℝ => F q.1 q.2) (k L₀, L₀) :=
    hF.continuousAt (prod_mem_nhds (Icc_mem_nhds hk0.1 hk0.2) (isOpen_Ioo.mem_nhds hL))
  have p2 : HasDerivAt (fun L => (∫ κ in k L₀..k L, F κ L) - (k L - k L₀) * F (k L₀) L₀) 0
      L₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, sub_self, zero_mul, smul_zero, sub_zero]
    refine Asymptotics.IsLittleO.trans_isBigO ?_ hk.isBigO_sub
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r, hr, hrF⟩ := Metric.continuousAt_iff.1 hFc c hc
    filter_upwards [hkn, hLn, Metric.ball_mem_nhds L₀ hr,
      hkc.eventually (Metric.ball_mem_nhds _ hr)] with L h1 h2 h3 h4
    have e : (∫ κ in k L₀..k L, F κ L) - (k L - k L₀) * F (k L₀) L₀ =
        ∫ κ in k L₀..k L, (F κ L - F (k L₀) L₀) := by
      rw [intervalIntegral.integral_sub
        (slice_int hF L h2 _ hk1 _ (Ioo_subset_Icc_self h1)) intervalIntegrable_const]
      simp
    rw [e]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun κ hκ => ?_
    have h5 : |κ - k L₀| ≤ |k L - k L₀| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hκ)
    have h6 : dist (κ, L) (k L₀, L₀) < r := by
      rw [Prod.dist_eq]
      exact max_lt (h5.trans_lt h4) h3
    exact (hrF h6).le
  have p3 := (p1.add p2).add ((hk.sub_const (k L₀)).mul_const (F (k L₀) L₀))
  refine (p3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hkn, hLn] with L h1 h2
  have := intervalIntegral.integral_add_adjacent_intervals
    (slice_int hF L h2 a ha _ hk1) (slice_int hF L h2 _ hk1 _ (Ioo_subset_Icc_self h1))
  simp only [Pi.add_apply]
  rw [← this]
  ring

/-! ### The largest energy as a function of `L` -/

/-- `K(L) = κ_max(L²)`. -/
noncomputable def G6.kk (L : ℝ) : ℝ := kmax (L ^ 2)

/-- `K'(L)`. -/
noncomputable def G6.kk₁ (L : ℝ) : ℝ := -L - √(L ^ 2 + 4 * G6.kk L)

/-- `K''(L)`. -/
noncomputable def G6.kk₂ (L : ℝ) : ℝ := -1 - (L + 2 * G6.kk₁ L) / √(L ^ 2 + 4 * G6.kk L)

theorem G6.sq_lt_exp {L : ℝ} (hL : 0 ≤ L) : L ^ 2 < Real.exp (-1) ↔ L < Real.exp (-(1 / 2)) := by
  have : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [this]
  exact pow_lt_pow_iff_left₀ hL (Real.exp_pos _).le two_ne_zero

theorem G6.exp_half_lt : Real.exp (-(1 / 2)) < 1 := by
  rw [Real.exp_lt_one_iff]; norm_num

theorem G6.kk_deriv {L : ℝ} (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2)))) :
    HasDerivAt G6.kk (G6.kk₁ L) L := by
  have hc : ContinuousOn (fun t : ℝ => t * Real.exp (-(t / 2))) (Icc 0 1) := by fun_prop
  have h1 := intermediate_value_Ioo zero_le_one hc
  simp only [zero_mul, one_mul] at h1
  obtain ⟨t, ht, rfl⟩ := h1 hL
  obtain ⟨h2, h3⟩ := kmax_facts.2.2.2.2.2 t ht
  have e : (t * Real.exp (-(t / 2))) ^ 2 + 4 * (Real.exp (-t) * (1 - t)) =
      ((2 - t) * Real.exp (-(t / 2))) ^ 2 := by
    have : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [this]; ring
  refine h3.congr_deriv ?_
  rw [G6.kk₁, G6.kk, h2, e, Real.sqrt_sq (mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le)]
  ring

theorem G6.kk_pos {L : ℝ} (hL : 0 ≤ L) : 0 < G6.kk L ↔ L < Real.exp (-(1 / 2)) := by
  rw [G6.kk, kmax_facts.2.1 _ (sq_nonneg L), G6.sq_lt_exp hL]

theorem G6.kk_add {L : ℝ} (hL : 0 ≤ L) (h : 0 < G6.kk L) : 1 / 4 ≤ G6.kk L + L ^ 2 :=
  kmax_facts.2.2.1 _ ⟨sq_nonneg L, (G6.sq_lt_exp hL).2 ((G6.kk_pos hL).1 h)⟩

theorem G6.kk₁_deriv {L : ℝ} (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2)))) :
    HasDerivAt G6.kk₁ (G6.kk₂ L) L := by
  have hp := (G6.kk_pos hL.1.le).2 hL.2
  have h0 : 0 < L ^ 2 + 4 * G6.kk L := by positivity
  have h1 := ((hasDerivAt_pow 2 L).add ((G6.kk_deriv hL).const_mul 4)).sqrt h0.ne'
  refine ((hasDerivAt_neg L).sub h1).congr_deriv ?_
  have h2 : √(L ^ 2 + 4 * G6.kk L) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  simp only [Pi.add_apply]
  rw [G6.kk₂]
  field_simp
  push_cast
  ring

theorem G6.kk_continuousOn : Continuous G6.kk := by
  have : ContinuousOn G6.kk univ :=
    kmax_continuousOn.comp (by fun_prop) fun L _ => sq_nonneg L
  exact continuousOn_univ.1 this

/-! ### The periods as functions of `κ` and `L` -/

/-- `P_m(κ,L)`: the period of `p^{m/2}` at `λ = L²`. -/
noncomputable def G6.pm (m : ℤ) (κ L : ℝ) : ℝ := per κ (L ^ 2) (mono 0 0 m κ (L ^ 2))

/-- The period of `τ p^{m/2}` at `λ = L²`. -/
noncomputable def G6.pq (m : ℤ) (κ L : ℝ) : ℝ := per κ (L ^ 2) (mono 1 0 m κ (L ^ 2))

theorem G6.sq_mem {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) : L ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg L, pow_le_one₀ hL.1 hL.2⟩

theorem G6.per_continuousOn (a : ℕ) (m : ℤ) :
    ContinuousOn (fun q : ℝ × ℝ => per q.1 (q.2 ^ 2) (mono a 0 m q.1 (q.2 ^ 2)))
      (Ioc 0 2 ×ˢ Icc 0 1) := by
  refine (per_cont a 0 m).comp (f := fun q : ℝ × ℝ => (q.1, q.2 ^ 2)) (by fun_prop) ?_
  rintro ⟨κ, L⟩ ⟨h1, h2⟩
  have h3 := G6.sq_mem h2
  exact ⟨h1.1.le, h1.2, h3.1, h3.2, add_pos_of_pos_of_nonneg h1.1 h3.1⟩

theorem G6.pm_deriv (m : ℤ) {κ L : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 2) (hL : L ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun κ => G6.pm m κ L) (m / 2 * G6.pq (m - 2) κ L) κ ∧
    HasDerivAt (G6.pm m κ) (m * (L * G6.pm (m - 2) κ L)) L := by
  have hl : 0 < L ^ 2 := pow_pos hL.1 2
  obtain ⟨h1, h2⟩ := per_deriv 0 0 m hκ.1.le hκ.2 hl.le (pow_lt_one₀ hL.1.le hL.2 two_ne_zero)
  refine ⟨h1 hκ.1, ?_⟩
  have h3 := HasDerivAt.comp (h := fun L : ℝ => L ^ 2) L (h2 hl) (hasDerivAt_pow 2 L)
  refine h3.congr_deriv ?_
  rw [G6.pm]
  push_cast
  ring

/-- The value at the bottom of the well as a function of `L`. -/
theorem G6.pm_kk_deriv (m : ℤ) {L : ℝ} (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2)))) :
    HasDerivAt (fun L => G6.pm m (G6.kk L) L)
      (G6.kk₁ L * (m / 2 * G6.pq (m - 2) (G6.kk L) L) +
        m * (L * G6.pm (m - 2) (G6.kk L) L)) L := by
  have hL1 : L ∈ Ioo (0 : ℝ) 1 := ⟨hL.1, hL.2.trans G6.exp_half_lt⟩
  have hk : G6.kk L ∈ Ioo (0 : ℝ) 2 :=
    ⟨(G6.kk_pos hL.1.le).2 hL.2, (kmax_le_one (sq_nonneg L)).trans_lt (by norm_num)⟩
  have hn : (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) ∈ 𝓝 (G6.kk L, L) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hk, hL1⟩
  have hsub : (Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Ioc 0 2 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self
  have c1 : ContinuousAt (fun q : ℝ × ℝ => (m : ℝ) / 2 * G6.pq (m - 2) q.1 q.2) (G6.kk L, L) :=
    (((G6.per_continuousOn 1 (m - 2)).mono hsub).continuousAt hn).const_mul _
  have c2 : ContinuousAt (fun q : ℝ × ℝ => (m : ℝ) * (q.2 * G6.pm (m - 2) q.1 q.2))
      (G6.kk L, L) :=
    (continuousAt_snd.mul
      (((G6.per_continuousOn 0 (m - 2)).mono hsub).continuousAt hn)).const_mul _
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (G6.kk L, L))
    (f := fun κ L => G6.pm m κ L)
    (f₁ := fun κ L => ContinuousLinearMap.toSpanSingleton ℝ (m / 2 * G6.pq (m - 2) κ L))
    (f₂ := fun κ L => ContinuousLinearMap.toSpanSingleton ℝ (m * (L * G6.pm (m - 2) κ L)))
    (by filter_upwards [hn] with q hq using (G6.pm_deriv m hq.1 hq.2).1.hasFDerivAt)
    (by filter_upwards [hn] with q hq using (G6.pm_deriv m hq.1 hq.2).2.hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp c1)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp c2)
  have h2 : HasDerivAt (fun L => (G6.kk L, L)) (G6.kk₁ L, 1) L :=
    (G6.kk_deriv hL).prodMk (hasDerivAt_id L)
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun L => (G6.kk L, L)) L key.hasFDerivAt h2
  refine h3.congr_deriv ?_
  simp [Function.HasUncurry.uncurry]

/-- `J_m(L) = ∫_δ^{K(L)} P_m(κ,L) dκ`. -/
noncomputable def G6.jj (m : ℤ) (δ L : ℝ) : ℝ := ∫ κ in δ..G6.kk L, G6.pm m κ L

theorem G6.jj_deriv (m : ℤ) {δ L : ℝ} (hδ : 0 < δ) (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2))))
    (h : δ < G6.kk L) :
    HasDerivAt (G6.jj m δ) (G6.kk₁ L * G6.pm m (G6.kk L) L + m * (L * G6.jj (m - 2) δ L)) L := by
  have hL1 : L ∈ Ioo (0 : ℝ) 1 := ⟨hL.1, hL.2.trans G6.exp_half_lt⟩
  have hk : G6.kk L < 3 / 2 := (kmax_le_one (sq_nonneg L)).trans_lt (by norm_num)
  have hsub : (Icc δ (3 / 2) ×ˢ Ioo (0 : ℝ) 1) ⊆ Ioc 0 2 ×ˢ Icc 0 1 :=
    prod_mono (fun x hx => ⟨hδ.trans_le hx.1, hx.2.trans (by norm_num)⟩) Ioo_subset_Icc_self
  have := G6.leib (F := G6.pm m) (F' := fun κ L => m * (L * G6.pm (m - 2) κ L)) (k := G6.kk)
    (a := δ) (b := 3 / 2) ((G6.per_continuousOn 0 m).mono hsub)
    ((continuousOn_snd.mul ((G6.per_continuousOn 0 (m - 2)).mono hsub)).const_smul (m : ℝ))
    (fun κ hκ L hL => (G6.pm_deriv m ⟨hδ.trans_le hκ.1, hκ.2.trans_lt (by norm_num)⟩ hL).2)
    (G6.kk_deriv hL) hL1 ⟨h, hk⟩
  refine this.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, G6.jj]

theorem G6.jj_continuousOn (m : ℤ) {δ x₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : x₀ ≤ 1)
    (h : ∀ L ∈ Icc 0 x₀, δ ≤ G6.kk L) : ContinuousOn (G6.jj m δ) (Icc 0 x₀) := by
  have hc : Continuous fun q : ℝ × ℝ => G6.pm m (max δ (min q.2 1)) (max 0 (min q.1 1)) := by
    rw [← continuousOn_univ]
    refine (G6.per_continuousOn 0 m).comp
      (f := fun q : ℝ × ℝ => (max δ (min q.2 1), max 0 (min q.1 1))) (by fun_prop) ?_
    intro q _
    exact ⟨⟨lt_max_of_lt_left hδ, max_le (by linarith) ((min_le_right _ _).trans (by norm_num))⟩,
      le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun L κ => G6.pm m (max δ (min κ 1)) (max 0 (min L 1))) (a₀ := δ) hc G6.kk_continuousOn
  refine this.continuousOn.congr fun L hL => ?_
  rw [G6.jj]
  refine intervalIntegral.integral_congr fun κ hκ => ?_
  rw [uIcc_of_le (h L hL)] at hκ
  have h1 : κ ≤ 1 := hκ.2.trans (kmax_le_one (sq_nonneg L))
  change _ = G6.pm m (max δ (min κ 1)) (max 0 (min L 1))
  rw [min_eq_left h1, max_eq_right hκ.1, min_eq_left (hL.2.trans hx), max_eq_right hL.1]

/-! ### Logarithmic bounds -/

/-- Bounded by a power of the logarithm of `1/δ`, uniformly on `δ < K(L)`. -/
def G6.LB (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ L ∈ Ioo (0 : ℝ) 1, δ < G6.kk L →
    |f δ L| ≤ C * (1 + Real.log (1 / δ)) ^ K

theorem G6.one_le {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) : 1 ≤ 1 + Real.log (1 / δ) := by
  have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  linarith

theorem G6.LB.of_bound {f : ℝ → ℝ → ℝ} (C : ℝ) (h : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
    ∀ L ∈ Ioo (0 : ℝ) 1, δ < G6.kk L → |f δ L| ≤ C) : G6.LB f :=
  ⟨|C|, 0, abs_nonneg C, fun δ hδ L hL hk => by
    simpa using (h δ hδ L hL hk).trans (le_abs_self C)⟩

theorem G6.LB.add {f g : ℝ → ℝ → ℝ} (hf : G6.LB f) (hg : G6.LB g) :
    G6.LB fun δ L => f δ L + g δ L := by
  obtain ⟨C, K, hC, h⟩ := hf
  obtain ⟨D, N, hD, h'⟩ := hg
  refine ⟨C + D, K + N, by positivity, fun δ hδ L hL hk => ?_⟩
  have h1 := G6.one_le hδ
  have h2 : (1 + Real.log (1 / δ)) ^ K ≤ (1 + Real.log (1 / δ)) ^ (K + N) :=
    pow_le_pow_right₀ h1 (by omega)
  have h3 : (1 + Real.log (1 / δ)) ^ N ≤ (1 + Real.log (1 / δ)) ^ (K + N) :=
    pow_le_pow_right₀ h1 (by omega)
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((h δ hδ L hL hk).trans (mul_le_mul_of_nonneg_left h2 hC))
    ((h' δ hδ L hL hk).trans (mul_le_mul_of_nonneg_left h3 hD))

theorem G6.LB.mul {f g : ℝ → ℝ → ℝ} (hf : G6.LB f) (hg : G6.LB g) :
    G6.LB fun δ L => f δ L * g δ L := by
  obtain ⟨C, K, hC, h⟩ := hf
  obtain ⟨D, N, hD, h'⟩ := hg
  refine ⟨C * D, K + N, by positivity, fun δ hδ L hL hk => ?_⟩
  have h1 := G6.one_le hδ
  rw [abs_mul, pow_add]
  have := mul_le_mul (h δ hδ L hL hk) (h' δ hδ L hL hk) (abs_nonneg _) (by positivity)
  linarith

theorem G6.LB.const (c : ℝ) : G6.LB fun _ _ => c := .of_bound |c| fun _ _ _ _ _ => le_rfl

theorem G6.LB.abs {f : ℝ → ℝ → ℝ} (hf : G6.LB f) : G6.LB fun δ L => |f δ L| := by
  obtain ⟨C, K, hC, h⟩ := hf
  exact ⟨C, K, hC, fun δ hδ L hL hk => by rw [abs_abs]; exact h δ hδ L hL hk⟩

theorem G6.lb_id : G6.LB fun _ L => L :=
  .of_bound 1 fun _ _ L hL _ => by rw [abs_of_pos hL.1]; exact hL.2.le

theorem G6.sqrt_bounds {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) (h : 0 < G6.kk L) :
    1 / 2 ≤ √(L ^ 2 + 4 * G6.kk L) ∧ √(L ^ 2 + 4 * G6.kk L) ≤ 3 := by
  have h1 := G6.kk_add hL.1.le h
  have h2 : G6.kk L ≤ 1 := kmax_le_one (sq_nonneg L)
  have h3 : L ^ 2 ≤ 1 := pow_le_one₀ hL.1.le hL.2.le
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

theorem G6.abs_kk₁_le {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) (h : 0 < G6.kk L) : |G6.kk₁ L| ≤ 4 := by
  have h1 := G6.sqrt_bounds hL h
  rw [G6.kk₁, abs_le]
  constructor <;> linarith [hL.1, hL.2, h1.1, h1.2]

theorem G6.lb_kk₁ : G6.LB fun _ L => G6.kk₁ L :=
  .of_bound 4 fun _ hδ _ hL hk => G6.abs_kk₁_le hL (hδ.1.trans hk)

theorem G6.lb_kk₂ : G6.LB fun _ L => G6.kk₂ L := by
  refine .of_bound 19 fun δ hδ L hL hk => ?_
  have h1 := G6.sqrt_bounds hL (hδ.1.trans hk)
  have h2 := G6.abs_kk₁_le hL (hδ.1.trans hk)
  have h3 : |(L + 2 * G6.kk₁ L) / √(L ^ 2 + 4 * G6.kk L)| ≤ 18 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < √(L ^ 2 + 4 * G6.kk L)),
      div_le_iff₀ (by linarith)]
    have : |L + 2 * G6.kk₁ L| ≤ 9 := by
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [hL.1, hL.2, h2.1, h2.2]
    linarith
  rw [G6.kk₂]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

/-- Periods at the bottom of the well are bounded. -/
theorem G6.lb_bottom (a : ℕ) (m : ℤ) :
    G6.LB fun _ L => per (G6.kk L) (L ^ 2) (mono a 0 m (G6.kk L) (L ^ 2)) := by
  obtain ⟨C, K, h⟩ := per_bound a 0 m (Nat.zero_le a)
  set e : ℝ := min (((0 : ℕ) : ℝ) + m / 2) 0 with he
  refine .of_bound (|C| * (1 + Real.log 12) ^ K * (1 / 4) ^ e) fun δ hδ L hL hk => ?_
  have h0 := hδ.1.trans hk
  have h1 := G6.kk_add hL.1.le h0
  have h2 : G6.kk L ≤ 1 := kmax_le_one (sq_nonneg L)
  have h3 : L ^ 2 ≤ 1 := pow_le_one₀ hL.1.le hL.2.le
  have hs : 0 < G6.kk L + L ^ 2 := by linarith
  refine (h _ _ h0.le (by linarith) (sq_nonneg L) h3 hs).trans ?_
  have h4 : 0 ≤ Real.log (3 / (G6.kk L + L ^ 2)) := Real.log_nonneg (by
    rw [le_div_iff₀ hs]; linarith)
  have h5 : Real.log (3 / (G6.kk L + L ^ 2)) ≤ Real.log 12 :=
    Real.log_le_log (by positivity) (by rw [div_le_iff₀ hs]; linarith)
  have h6 : (G6.kk L + L ^ 2) ^ e ≤ (1 / 4) ^ e :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (min_le_right _ _)
  gcongr
  exact le_abs_self C

/-- `L^n J_{-j} = O(log^K(1/δ))` for `j ≤ n + 2`. -/
theorem G6.lb_jj (n j : ℕ) (hj : j ≤ n + 2) : G6.LB fun δ L => L ^ n * G6.jj (-(j : ℤ)) δ L := by
  obtain ⟨C, K, h⟩ := per_bound 0 0 (-(j : ℤ)) le_rfl
  refine ⟨|C| * 3 ^ K * 2 ^ (n + 2 - j), K + 1, by positivity, fun δ hδ L hL hk => ?_⟩
  have hΛ := G6.one_le hδ
  set Λ := 1 + Real.log (1 / δ) with hΛd
  have hk1 : G6.kk L ≤ 1 := kmax_le_one (sq_nonneg L)
  have h3 : L ^ 2 ≤ 1 := pow_le_one₀ hL.1.le hL.2.le
  set M := |C| * (3 * Λ) ^ K * 2 ^ (n + 2 - j) with hM
  have hpt : ∀ κ ∈ Ioc δ (G6.kk L), ‖L ^ n * G6.pm (-(j : ℤ)) κ L‖ ≤ M * κ⁻¹ := by
    intro κ hκ
    have hκ0 : 0 < κ := hδ.1.trans hκ.1
    have hs : 0 < κ + L ^ 2 := by positivity
    have hs2 : κ + L ^ 2 ≤ 2 := by linarith [hκ.2]
    have h4 := h κ (L ^ 2) hκ0.le (by linarith [hκ.2]) (sq_nonneg L) h3 hs
    have h5 : 0 ≤ Real.log (3 / (κ + L ^ 2)) := Real.log_nonneg (by
      rw [le_div_iff₀ hs]; linarith)
    have h6 : 1 + Real.log (3 / (κ + L ^ 2)) ≤ 3 * Λ := by
      have h7 : Real.log (3 / (κ + L ^ 2)) ≤ Real.log (3 / δ) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) hδ.1 (by nlinarith [hκ.1]))
      have h8 : Real.log (3 / δ) = Real.log 3 + Real.log (1 / δ) := by
        rw [← Real.log_mul (by norm_num) (by have := hδ.1; positivity)]
        congr 1; ring
      have h9 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      rw [h8] at h7
      rw [hΛd] at hΛ ⊢
      linarith
    set r := √(κ + L ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hs
    have hr2 : r ^ 2 = κ + L ^ 2 := Real.sq_sqrt hs.le
    have hLr : L ≤ r := Real.le_sqrt_of_sq_le (by linarith)
    have hrt : r ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have e1 : (κ + L ^ 2) ^ (min (((0 : ℕ) : ℝ) + ((-(j : ℤ) : ℤ) : ℝ) / 2) 0) = (r ^ j)⁻¹ := by
      have : min (((0 : ℕ) : ℝ) + ((-(j : ℤ) : ℤ) : ℝ) / 2) 0 = -((1 / 2) * (j : ℝ)) := by
        rw [min_eq_left]
        · push_cast; ring
        · push_cast
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
      rw [this, Real.rpow_neg hs.le, Real.rpow_mul hs.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have e2 : L ^ n * (r ^ j)⁻¹ ≤ 2 ^ (n + 2 - j) * κ⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hκ0]
      calc L ^ n * κ ≤ r ^ n * r ^ 2 := by
            refine mul_le_mul (pow_le_pow_left₀ hL.1.le hLr n) ?_ hκ0.le (by positivity)
            rw [hr2]; linarith [sq_nonneg L]
        _ = r ^ (n + 2 - j) * r ^ j := by
            rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (n + 2 - j) * r ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hrt _) (by positivity)
    rw [e1] at h4
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL.1.le n)]
    calc L ^ n * |G6.pm (-(j : ℤ)) κ L|
        ≤ L ^ n * (|C| * (3 * Λ) ^ K * (r ^ j)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (pow_nonneg hL.1.le n)
          gcongr
          exact le_abs_self C
      _ = |C| * (3 * Λ) ^ K * (L ^ n * (r ^ j)⁻¹) := by ring
      _ ≤ |C| * (3 * Λ) ^ K * (2 ^ (n + 2 - j) * κ⁻¹) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = M * κ⁻¹ := by rw [hM]; ring
  have hint : IntervalIntegrable (fun κ : ℝ => M * κ⁻¹) volume δ (G6.kk L) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (continuousOn_inv₀.mono fun κ hκ => ?_))
    rw [uIcc_of_le hk.le] at hκ
    exact (hδ.1.trans_le hκ.1).ne'
  have h7 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hk.le
    (Eventually.of_forall hpt) hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hδ.1 (hδ.1.trans hk), Real.norm_eq_abs] at h7
  have h8 : Real.log (G6.kk L / δ) ≤ Λ := by
    have : Real.log (G6.kk L / δ) ≤ Real.log (1 / δ) :=
      Real.log_le_log (div_pos (hδ.1.trans hk) hδ.1) (div_le_div_of_nonneg_right hk1 hδ.1.le)
    linarith
  refine h7.trans ((mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_))
  rw [hM, mul_pow, pow_succ]
  ring

/-! ### The three derivatives -/

/-- `∂_L A_δ(L²)`. -/
noncomputable def G6.g₁ (δ L : ℝ) : ℝ := -(L * G6.jj (-1) δ L) - (G6.kk L - δ) / 2

/-- `∂_L² A_δ(L²)`. -/
noncomputable def G6.g₂ (δ L : ℝ) : ℝ :=
  -G6.jj (-1) δ L - L * (G6.kk₁ L * G6.pm (-1) (G6.kk L) L) + L ^ 2 * G6.jj (-3) δ L -
    G6.kk₁ L / 2

/-- `∂_L³ A_δ(L²)`. -/
noncomputable def G6.g₃ (δ L : ℝ) : ℝ :=
  -2 * (G6.kk₁ L * G6.pm (-1) (G6.kk L) L) + 3 * (L * G6.jj (-3) δ L) -
    L * (G6.kk₂ L * G6.pm (-1) (G6.kk L) L) +
    L * (G6.kk₁ L * (G6.kk₁ L * G6.pq (-3) (G6.kk L) L)) / 2 +
    2 * (L ^ 2 * (G6.kk₁ L * G6.pm (-3) (G6.kk L) L)) - 3 * (L ^ 3 * G6.jj (-5) δ L) -
    G6.kk₂ L / 2

theorem G6.aa_eq {δ L : ℝ} (hδ : 0 < δ) (hL : L ∈ Icc (0 : ℝ) 1) (h : δ ≤ G6.kk L) :
    aa δ (L ^ 2) = -G6.jj 1 δ L - L / 2 * (G6.kk L - δ) := by
  have hi : IntervalIntegrable (fun κ => G6.pm 1 κ L) volume δ (G6.kk L) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h]
    refine (G6.per_continuousOn 0 1).comp (f := fun κ : ℝ => (κ, L)) (by fun_prop) ?_
    exact fun κ hκ => ⟨⟨hδ.trans_le hκ.1, (hκ.2.trans (kmax_le_one (sq_nonneg L))).trans
      (by norm_num)⟩, hL⟩
  have e : max δ (kmax (L ^ 2)) = G6.kk L := max_eq_right h
  rw [aa, e, G6.jj]
  have : ∀ κ, act κ (L ^ 2) = -G6.pm 1 κ L - L / 2 := fun κ => by
    rw [act_eq, Real.sqrt_sq hL.1, G6.pm]
  simp only [this]
  have h1 := intervalIntegral.integral_sub hi.neg
    (intervalIntegrable_const (c := L / 2) (μ := volume) (a := δ) (b := G6.kk L))
  simp only [Pi.neg_apply] at h1
  rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The three derivatives below the zero. -/
theorem G6.derivs {δ L : ℝ} (hδ : 0 < δ) (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2))))
    (h : δ < G6.kk L) :
    HasDerivAt (fun L => -G6.jj 1 δ L - L / 2 * (G6.kk L - δ)) (G6.g₁ δ L) L ∧
    HasDerivAt (G6.g₁ δ) (G6.g₂ δ L) L ∧ HasDerivAt (G6.g₂ δ) (G6.g₃ δ L) L := by
  have hk := G6.kk_deriv hL
  have hk1 := G6.kk₁_deriv hL
  have hid := hasDerivAt_id L
  have j1 := G6.jj_deriv 1 hδ hL h
  have j2 := G6.jj_deriv (-1) hδ hL h
  have j3 := G6.jj_deriv (-3) hδ hL h
  have b1 := G6.pm_kk_deriv (-1) hL
  norm_num at j1 j2 j3 b1
  have hbot : G6.pm 1 (G6.kk L) L = -(L / 2) := by
    have h1 := (bottom (sq_nonneg L) ((G6.kk_pos hL.1.le).2 hL.2)).1
    rw [act_eq, Real.sqrt_sq hL.1.le] at h1
    rw [G6.pm, G6.kk]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine (j1.neg.sub ((hid.div_const 2).mul (hk.sub_const δ))).congr_deriv ?_
    rw [hbot, G6.g₁]
    simp only [id]
    ring
  · refine ((hid.mul j2).neg.sub ((hk.sub_const δ).div_const 2)).congr_deriv ?_
    rw [G6.g₂]
    simp only [id]
    ring
  · refine (((j2.neg.sub (hid.mul (hk1.mul b1))).add ((hasDerivAt_pow 2 L).mul j3)).sub
      (hk1.div_const 2)).congr_deriv ?_
    rw [G6.g₃]
    simp only [id, Pi.mul_apply]
    push_cast
    ring

theorem G6.lb_g₂ : G6.LB G6.g₂ := by
  have hB := G6.lb_bottom 0 (-1)
  have h1 := G6.lb_jj 0 1 (by norm_num)
  have h2 := G6.lb_jj 2 3 (by norm_num)
  have := ((((G6.LB.const (-1)).mul h1).add
    ((G6.LB.const (-1)).mul (G6.lb_id.mul (G6.lb_kk₁.mul hB)))).add h2).add
    ((G6.LB.const (-(1 / 2))).mul G6.lb_kk₁)
  convert this using 3 with δ L
  rw [G6.g₂]
  simp only [G6.pm]
  push_cast
  ring

theorem G6.lb_g₃ : G6.LB G6.g₃ := by
  have hB := G6.lb_bottom 0 (-1)
  have hB3 := G6.lb_bottom 0 (-3)
  have hQ := G6.lb_bottom 1 (-3)
  have h1 := G6.lb_jj 1 3 (by norm_num)
  have h3 := G6.lb_jj 3 5 (by norm_num)
  have := (((((((G6.LB.const (-2)).mul (G6.lb_kk₁.mul hB)).add ((G6.LB.const 3).mul h1)).add
    ((G6.LB.const (-1)).mul (G6.lb_id.mul (G6.lb_kk₂.mul hB)))).add
    ((G6.LB.const (1 / 2)).mul (G6.lb_id.mul (G6.lb_kk₁.mul (G6.lb_kk₁.mul hQ))))).add
    ((G6.LB.const 2).mul (G6.lb_id.mul (G6.lb_id.mul (G6.lb_kk₁.mul hB3))))).add
    ((G6.LB.const (-3)).mul h3)).add ((G6.LB.const (-(1 / 2))).mul G6.lb_kk₂)
  convert this using 3 with δ L
  rw [G6.g₃]
  simp only [G6.pm, G6.pq]
  push_cast
  ring

/-- The zero `x₀` of `K - δ`. -/
theorem G6.exists_zero {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ x₀ ∈ Ioo (1 / 4 : ℝ) (Real.exp (-(1 / 2))), G6.kk x₀ = δ ∧
      (∀ L ∈ Ico 0 x₀, δ < G6.kk L) ∧ ∀ L ≥ x₀, G6.kk L ≤ δ := by
  obtain ⟨k0, -, -, k3, k4, -⟩ := kmax_facts
  have hE := (Real.exp_pos (-(1 / 2)))
  have h0 : G6.kk 0 = 1 := by rw [G6.kk]; simpa using k0
  have h1 : G6.kk (Real.exp (-(1 / 2))) ≤ 0 :=
    not_lt.1 fun h => lt_irrefl _ ((G6.kk_pos hE.le).1 h)
  have hanti : AntitoneOn G6.kk (Ici 0) := fun a ha b hb hab =>
    kmax_antitoneOn (sq_nonneg a) (sq_nonneg b) (pow_le_pow_left₀ ha hab 2)
  obtain ⟨x₀, hx, hxδ⟩ := intermediate_value_Icc' hE.le G6.kk_continuousOn.continuousOn
    (show δ ∈ Icc (G6.kk (Real.exp (-(1 / 2)))) (G6.kk 0) from
      ⟨h1.trans hδ.1.le, by rw [h0]; linarith [hδ.2]⟩)
  have hx1 : x₀ < Real.exp (-(1 / 2)) := (G6.kk_pos hx.1).1 (hxδ ▸ hδ.1)
  have hq : 1 / 2 < G6.kk (1 / 4) := by
    by_contra hc
    have h2 := k3 ((1 / 4) ^ 2) (1 / 2) (3 / 10) (by norm_num) (by norm_num) (not_lt.1 hc)
    have h3 : (9 / 10 : ℝ) ^ 3 ≤ Real.exp (-(3 / 10)) := by
      have h4 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
        have := Real.add_one_le_exp (-(1 / 10) : ℝ)
        linarith
      have h5 : Real.exp (-(3 / 10)) = Real.exp (-(1 / 10)) ^ 3 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      rw [h5]
      exact pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h2 h3
    linarith
  refine ⟨x₀, ⟨?_, hx1⟩, hxδ, fun L hL => ?_, fun L hL => ?_⟩
  · by_contra hc
    have := hanti hx.1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (not_lt.1 hc)
    linarith [hδ.2]
  · rw [← hxδ]
    exact k4 ⟨hL.1, (hL.2.trans hx1).le⟩ hx hL.2
  · rw [← hxδ]
    exact hanti hx.1 (hx.1.trans hL) hL

/-- F5'.  `L ↦ A_δ(L²)` is `C³` with logarithmic bounds; `x₀` is its zero. -/
theorem aa_smooth : ∃ (C : ℝ) (K : ℕ), ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ x₀ ∈ Ioo (1 / 4 : ℝ) 1,
    ∃ g₁ g₂ g₃ : ℝ → ℝ,
    (∀ L ≥ x₀, aa δ (L ^ 2) = 0) ∧ (∀ L ∈ Ico 0 x₀, δ < kmax (L ^ 2)) ∧
    ContinuousOn (fun L => aa δ (L ^ 2)) (Icc 0 x₀) ∧ ContinuousOn g₁ (Icc 0 x₀) ∧
    g₁ 0 = -(1 - δ) / 2 ∧ g₁ x₀ = 0 ∧
    ∀ L ∈ Ioo 0 x₀, HasDerivAt (fun L => aa δ (L ^ 2)) (g₁ L) L ∧ HasDerivAt g₁ (g₂ L) L ∧
      HasDerivAt g₂ (g₃ L) L ∧
      |g₂ L| ≤ C * Real.log (1 / δ) ^ K ∧ |g₃ L| ≤ C * Real.log (1 / δ) ^ K := by
  obtain ⟨C, K, hC, hb⟩ := G6.lb_g₂.abs.add G6.lb_g₃.abs
  refine ⟨C * 3 ^ K, K, fun δ hδ => ?_⟩
  obtain ⟨x₀, hx, hxδ, hlt, hge⟩ := G6.exists_zero hδ
  have hx1 : x₀ < 1 := hx.2.trans G6.exp_half_lt
  have hx0 : 0 < x₀ := by linarith [hx.1]
  have hle : ∀ L ∈ Icc 0 x₀, δ ≤ G6.kk L := fun L hL => by
    rcases hL.2.lt_or_eq with h | h
    · exact (hlt L ⟨hL.1, h⟩).le
    · rw [h, hxδ]
  have heq : ∀ L ∈ Icc 0 x₀, aa δ (L ^ 2) = -G6.jj 1 δ L - L / 2 * (G6.kk L - δ) :=
    fun L hL => G6.aa_eq hδ.1 ⟨hL.1, hL.2.trans hx1.le⟩ (hle L hL)
  have hj := fun m => G6.jj_continuousOn m hδ.1 (by linarith [hδ.2]) hx1.le hle
  have hkc : ContinuousOn G6.kk (Icc 0 x₀) := G6.kk_continuousOn.continuousOn
  refine ⟨x₀, ⟨hx.1, hx1⟩, G6.g₁ δ, G6.g₂ δ, G6.g₃ δ, fun L hL => ?_, hlt, ?_, ?_, ?_, ?_,
    fun L hL => ?_⟩
  · have h1 : max δ (kmax (L ^ 2)) = δ := max_eq_left (hge L hL)
    rw [aa, h1, intervalIntegral.integral_same]
  · refine ContinuousOn.congr ?_ heq
    exact (hj 1).neg.sub ((by fun_prop : ContinuousOn (fun L : ℝ => L / 2) _).mul
      (hkc.sub continuousOn_const))
  · exact (continuousOn_id.mul (hj (-1))).neg.sub
      ((hkc.sub continuousOn_const).div_const 2)
  · have h0 : G6.kk 0 = 1 := by rw [G6.kk]; simpa using kmax_facts.1
    rw [G6.g₁, h0]
    ring
  · rw [G6.g₁, G6.jj, hxδ, intervalIntegral.integral_same]
    ring
  · have hk := hlt L ⟨hL.1.le, hL.2⟩
    obtain ⟨d1, d2, d3⟩ := G6.derivs hδ.1 ⟨hL.1, hL.2.trans hx.2⟩ hk
    have hb' := hb δ hδ L ⟨hL.1, hL.2.trans hx1⟩ hk
    have hlog : 1 + Real.log (1 / δ) ≤ 3 * Real.log (1 / δ) := by
      have h1 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) (by
        rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
      linarith [Real.log_two_gt_d9]
    have h2 : C * (1 + Real.log (1 / δ)) ^ K ≤ C * 3 ^ K * Real.log (1 / δ) ^ K := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [G6.one_le hδ]) hlog K) hC
    have h3 := (le_abs_self _).trans hb'
    have h4 := abs_nonneg (G6.g₂ δ L)
    have h5 := abs_nonneg (G6.g₃ δ L)
    refine ⟨d1.congr_of_eventuallyEq ?_, d2, d3, by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hL] with y hy using heq y (Ioo_subset_Icc_self hy)

end NextOrder.Fourth.Gauss

module

public import NextOrder.Fourth.Gauss.RealAxis

/-!
# Lower bounds for `J = -∂_κ I`, and the bottom of the well

`J ≥ 1/4` with equality at `(κ,λ) = (1,0)`.  The bounds are proved for `0 < κ < κ_max(λ)`, `0 < λ`,
from the real integral of the action, and carried over to the closed set by continuity.  At
`κ = κ_max` the function `p` has a double zero on the real axis, and `J` and `Ξ` are residues.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

/-! ### From the open set to its closure -/

/-- The set of `per_cont`. -/
def dom : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ 0 < q.1 + q.2}

theorem nonneg_of_curve {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g dom) {κ lam : ℝ}
    (hq : (κ, lam) ∈ dom) {c₁ c₂ : ℝ → ℝ} (h1 : Continuous c₁) (h2 : Continuous c₂) (e1 : c₁ 0 = κ)
    (e2 : c₂ 0 = lam)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (c₁ ε, c₂ ε) ∈ dom ∧ 0 ≤ g (c₁ ε, c₂ ε)) : 0 ≤ g (κ, lam) := by
  have h3 : Tendsto (fun ε => (c₁ ε, c₂ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (κ, lam)) := by
    have := ((h1.prodMk h2).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [e1, e2] using this
  exact ge_of_tendsto ((hg _ hq).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨h3, h.mono fun _ h => h.1⟩)) (h.mono fun _ h => h.2)

theorem exp_neg_one_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)

/-- A continuous function that is nonnegative below the largest energy is nonnegative up to it. -/
theorem nonneg_closure {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g dom)
    (h : ∀ κ lam, 0 < κ → 0 < lam → κ < kmax lam → 0 ≤ g (κ, lam)) {κ lam : ℝ} (hκ : 0 ≤ κ)
    (hl : 0 ≤ lam) (hl1 : lam ≤ Real.exp (-1)) (hs : 0 < κ + lam) (hk : κ ≤ kmax lam) :
    0 ≤ g (κ, lam) := by
  have e1 := exp_neg_one_lt
  have ev (r : ℝ) (hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε h using h
  have k1 := kmax_le_one hl
  have hq : (κ, lam) ∈ dom := ⟨hκ, by linarith, hl, by linarith, hs⟩
  rcases hl.eq_or_lt with h0 | h0
  · subst h0
    have hκ0 : 0 < κ := by linarith
    have c1 (κ : ℝ) (hκ0 : 0 < κ) (h1 : κ < 1) : 0 ≤ g (κ, 0) := by
      refine nonneg_of_curve hg ⟨hκ0.le, by linarith, le_rfl, zero_le_one, by simpa using hκ0⟩
        (c₁ := fun _ => κ) (c₂ := fun ε => ε) (by fun_prop) (by fun_prop) rfl rfl ?_
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), κ < kmax ε := by
        have h3 := (kmax_continuousOn 0 self_mem_Ici).mono (Ioi_subset_Ici_self)
        refine h3.eventually (lt_mem_nhds ?_)
        rw [kmax_facts.1]; exact h1
      filter_upwards [h2, ev 1 one_pos] with ε h2 h3
      exact ⟨⟨hκ0.le, by simp only; linarith, h3.1.le, h3.2.le, by simp only; linarith⟩,
        h _ _ hκ0 h3.1 h2⟩
    rcases (hk.trans k1).lt_or_eq with h1 | h1
    · exact c1 κ hκ0 h1
    · subst h1
      refine nonneg_of_curve hg hq (c₁ := fun ε => 1 - ε) (c₂ := fun _ => 0) (by fun_prop)
        (by fun_prop) (by simp) rfl ?_
      filter_upwards [ev 1 one_pos] with ε h3
      exact ⟨⟨by simp only; linarith, by simp only; linarith, le_rfl, zero_le_one, by
        simp only; linarith⟩, c1 _ (by linarith) (by linarith)⟩
  · rcases hκ.eq_or_lt with h1 | h1
    · subst h1
      have c1 (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < Real.exp (-1)) : 0 ≤ g (0, lam) := by
        refine nonneg_of_curve hg ⟨le_rfl, zero_le_two, hl0.le, by simp only; linarith,
          by simpa using hl0⟩ (c₁ := fun ε => ε) (c₂ := fun _ => lam) (by fun_prop) (by fun_prop)
          rfl rfl ?_
        filter_upwards [ev _ ((kmax_facts.2.1 lam hl0.le).2 hl1), ev 1 one_pos] with ε h3 h4
        exact ⟨⟨h4.1.le, by simp only; linarith, hl0.le, by simp only; linarith,
          by simp only; linarith⟩, h _ _ h3.1 hl0 h3.2⟩
      refine nonneg_of_curve hg hq (c₁ := fun _ => 0) (c₂ := fun ε => lam - ε) (by fun_prop)
        (by fun_prop) rfl (by simp) ?_
      filter_upwards [ev _ h0] with ε h3
      exact ⟨⟨le_rfl, zero_le_two, by simp only; linarith, by simp only; linarith,
        by simp only; linarith⟩, c1 _ (by linarith) (by linarith)⟩
    · refine nonneg_of_curve hg hq (c₁ := fun ε => κ - ε) (c₂ := fun _ => lam) (by fun_prop)
        (by fun_prop) (by simp) rfl ?_
      filter_upwards [ev _ h1] with ε h3
      exact ⟨⟨by simp only; linarith, by simp only; linarith, hl, by simp only; linarith,
        by simp only; linarith⟩, h _ _ (by linarith) h0 (by linarith)⟩

theorem act_continuousOn : ContinuousOn (fun q : ℝ × ℝ => act q.1 q.2) dom := by
  simp only [act_eq]
  exact (per_cont 0 0 1).neg.sub (by fun_prop)

theorem jac_continuousOn : ContinuousOn (fun q : ℝ × ℝ => jac q.1 q.2) dom := by
  simp only [jac_eq]
  exact (per_cont 1 0 (-1)).div_const 2

theorem act_hasDerivAt {κ lam : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hl : 0 ≤ lam) (hl1 : lam < 1) :
    HasDerivAt (fun κ => act κ lam) (-jac κ lam) κ := by
  have h := ((per_deriv 0 0 1 hκ.le hκ2 hl hl1).1 hκ).neg.sub_const (√lam / 2)
  simp only [act_eq, jac_eq]
  refine h.congr_deriv ?_
  norm_num; ring

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

/-- The action is nonnegative below the largest energy, also in the channel `λ = 0`. -/
theorem act_nonneg {κ lam : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ lam) (h0 : 0 < κ + lam) (h : κ ≤ kmax lam)
    (hl1 : lam ≤ Real.exp (-1)) : 0 ≤ act κ lam := by
  refine nonneg_closure act_continuousOn (fun κ lam h1 h2 h3 => ?_) hκ hl hl1 h0 h
  simp only
  rw [act_real h1.le h2 h3]
  exact div_nonneg (integral_nonneg fun y => Real.sqrt_nonneg _) Real.pi_pos.le

end NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

/-! ### The bound of `J` by an integral over a part of the well -/

theorem continuous_integrand (κ : ℝ) {lam : ℝ} (hl : 0 < lam) :
    Continuous fun x : ℝ => √(x * (Real.exp (-x) - κ) - lam) / x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x = 0
  · subst h
    have h1 : Continuous fun x : ℝ => x * (Real.exp (-x) - κ) - lam := by fun_prop
    have h2 := (h1.tendsto 0).eventually (gt_mem_nhds (show _ < (0 : ℝ) by simpa using hl))
    refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [h2] with x h3
    rw [Real.sqrt_eq_zero_of_nonpos h3.le, zero_div]
  · exact ContinuousAt.div (by fun_prop) continuousAt_id h

theorem jac_ge_integral {κ lam a b : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hk : κ < kmax lam)
    (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 0 < x * (Real.exp (-x) - κ) - lam) :
    (∫ x in a..b, 1 / √(x * (Real.exp (-x) - κ) - lam)) / (4 * Real.pi) ≤ jac κ lam := by
  obtain ⟨m, hm, H, hm2⟩ := exists_well hκ.le hl hk
  have hb : 0 < b := ha.trans_le hab
  have hl1 : lam < 1 := by
    by_contra h1
    have h2 := (kmax_facts.2.1 lam hl.le).1 (hκ.trans hk)
    linarith [exp_neg_one_lt]
  -- the function has a positive minimum on `[a,b]`
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (f := fun x => x * (Real.exp (-x) - κ) - lam) (by fun_prop)
  set μ := x₀ * (Real.exp (-x₀) - κ) - lam with hμ
  have hμ0 : 0 < μ := h x₀ hx₀
  have hbX : b ≤ xc κ lam := by
    by_contra h1; push Not at h1
    have := pp_pos H h1.le
    linarith [h b ⟨hab, le_rfl⟩]
  set X := xc κ lam with hX
  have hX1 : 1 < X := one_lt_xc H
  -- difference quotients
  have h1 := (act_hasDerivAt hκ (by linarith [H.hκ1]) hl.le hl1).tendsto_slope.mono_left
    (nhdsWithin_mono κ (s := Ioi κ) (t := {κ}ᶜ) fun x hx => (mem_Ioi.1 hx).ne')
  rw [← neg_le_neg_iff]
  refine le_of_tendsto h1 ?_
  have h2 : ∀ᶠ κ' in 𝓝[>] κ, κ < κ' ∧ κ' < min (kmax lam) (κ + μ / b) := by
    refine Ioo_mem_nhdsGT (lt_min hk ?_)
    have := div_pos hμ0 hb; linarith
  filter_upwards [h2] with κ' h3
  obtain ⟨h3, h4⟩ := h3
  obtain ⟨m', hm', H', -⟩ := exists_well (hκ.trans h3).le hl (h4.trans_le (min_le_left _ _))
  have h5 : (κ' - κ) * b < μ := by
    have := h4.trans_le (min_le_right _ _)
    rw [← lt_div_iff₀ hb]; linarith
  have hX' : xc κ' lam ≤ X := by
    have h6 := H.hs
    have h7 := Real.log_le_log h6 (by linarith : κ + lam ≤ κ' + lam)
    rw [hX]; unfold xc
    rw [one_div, Real.log_inv, one_div, Real.log_inv]; linarith
  rw [slope_def_field, act_segment H hm hl le_rfl, act_segment H' hm' hl hX', ← sub_div,
    ← intervalIntegral.integral_sub ((continuous_integrand κ' hl).intervalIntegrable _ _)
      ((continuous_integrand κ hl).intervalIntegrable _ _)]
  have h6 : (κ' - κ) / 2 * (∫ x in a..b, 1 / √(x * (Real.exp (-x) - κ) - lam)) ≤
      ∫ x in (-2 : ℝ)..X, (√(x * (Real.exp (-x) - κ) - lam) / x -
        √(x * (Real.exp (-x) - κ') - lam) / x) := by
    have c := ((continuous_integrand κ hl).sub (continuous_integrand κ' hl))
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (a := a) (b := b) (c := -2)
      (d := X) (by linarith) hab hbX ?_ (c.intervalIntegrable _ _))
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ (c.intervalIntegrable _ _) fun x hx => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact continuousOn_const.mul (continuousOn_const.div (by fun_prop)
          fun x hx => (Real.sqrt_pos.2 (h x hx)).ne')
      · have hx0 : 0 < x := ha.trans_le hx.1
        have q1 := h x hx
        have q2 : 0 < x * (Real.exp (-x) - κ') - lam := by
          have : μ ≤ x * (Real.exp (-x) - κ) - lam := hmin hx
          nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_pos.2 h3).le]
        have s1 := Real.sqrt_pos.2 q1
        have s2 := Real.sqrt_pos.2 q2
        have s3 := Real.sq_sqrt q1.le
        have s4 := Real.sq_sqrt q2.le
        have s5 : √(x * (Real.exp (-x) - κ') - lam) ≤ √(x * (Real.exp (-x) - κ) - lam) :=
          Real.sqrt_le_sqrt (by nlinarith)
        set A := √(x * (Real.exp (-x) - κ) - lam)
        set B := √(x * (Real.exp (-x) - κ') - lam)
        have e : (κ' - κ) * x = (A - B) * (A + B) := by linear_combination s4 - s3
        rw [← sub_div, le_div_iff₀ hx0]
        have : (κ' - κ) / 2 * (1 / A) * x = (A - B) * (A + B) / (2 * A) := by
          rw [← e]; field_simp
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 s5) (sub_nonneg.2 s5)]
    · refine Eventually.of_forall fun x => ?_
      simp only [Pi.zero_apply]
      rw [← sub_div]
      rcases le_or_gt x 0 with hx | hx
      · rw [sqrt_eq_zero_left H.hκ1 hl.le hx, sqrt_eq_zero_left H'.hκ1 hl.le hx]; simp
      · exact div_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith))) hx.le
  have h7 : ∫ x in (-2 : ℝ)..X, (√(x * (Real.exp (-x) - κ') - lam) / x -
        √(x * (Real.exp (-x) - κ) - lam) / x) =
      -∫ x in (-2 : ℝ)..X, (√(x * (Real.exp (-x) - κ) - lam) / x -
        √(x * (Real.exp (-x) - κ') - lam) / x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [h7]
  have hp := Real.pi_pos
  rw [neg_div, neg_div, neg_le_neg_iff, div_div, div_le_div_iff₀ (by positivity)
    (mul_pos (by positivity) (sub_pos.2 h3))]
  nlinarith

/-! ### `J ≥ 1/4` -/

/-- The ends of the well. -/
theorem exists_ends {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hk : κ < kmax lam) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ a * (Real.exp (-a) - κ) - lam ≤ 0 ∧
      b * (Real.exp (-b) - κ) - lam ≤ 0 ∧
      ∀ x ∈ Ioo a b, 0 < x * (Real.exp (-x) - κ) - lam := by
  obtain ⟨m, hm, H, hm2⟩ := exists_well hκ.le hl hk
  have hq : Continuous fun x : ℝ => x * (Real.exp (-x) - κ) - lam := by fun_prop
  have hc : IsClosed {x : ℝ | x * (Real.exp (-x) - κ) - lam ≤ 0} := isClosed_le hq continuous_const
  have hX := pp_pos H (x := max m (xc κ lam)) (le_max_right _ _)
  obtain ⟨a, ha, ha2⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest (s := Icc 0 m ∩ _)
    ⟨0, ⟨le_rfl, hm.le⟩, by simpa using hl.le⟩
  obtain ⟨b, hb, hb2⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (s := Icc m (max m (xc κ lam)) ∩ _) ⟨_, ⟨le_max_left _ _, le_rfl⟩, by
      simp only [mem_ofPred]; linarith⟩
  have ha3 : a * (Real.exp (-a) - κ) - lam ≤ 0 := ha.2
  have hb3 : b * (Real.exp (-b) - κ) - lam ≤ 0 := hb.2
  have ham : a < m := ha.1.2.lt_of_ne (by rintro rfl; linarith)
  have hmb : m < b := hb.1.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨a, b, ha.1.1, ham.trans hmb, ha3, hb3, fun x hx => ?_⟩
  by_contra h; push Not at h
  rcases le_total x m with h1 | h1
  · exact absurd (ha2 ⟨⟨ha.1.1.trans hx.1.le, h1⟩, h⟩) (not_le.2 hx.1)
  · exact absurd (hb2 ⟨⟨h1, hx.2.le.trans hb.1.2⟩, h⟩) (not_le.2 hx.2)

/-- `-p + x²` is convex on `[0,∞)`. -/
theorem convexOn_aux (c : ℝ) :
    ConvexOn ℝ (Ici 0) fun x : ℝ => x * Real.exp (-x) + x ^ 2 + c * x := by
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ => x * Real.exp (-x) + x ^ 2 + c * x)
      (Real.exp (-x) * (1 - x) + 2 * x + c) x := by
    have h := (((hasDerivAt_id x).mul (hasDerivAt_id x).neg.exp).add
      (hasDerivAt_pow 2 x)).add ((hasDerivAt_id x).const_mul c)
    refine h.congr_deriv ?_
    simp; ring
  have h2 (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x) * (1 - x) + 2 * x + c)
      (Real.exp (-x) * (x - 2) + 2) x := by
    have h := ((((hasDerivAt_id x).neg.exp).mul ((hasDerivAt_id x).const_sub 1)).add
      ((hasDerivAt_id x).const_mul 2)).add_const c
    refine h.congr_deriv ?_
    simp; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (by fun_prop)
    (f' := fun x => Real.exp (-x) * (1 - x) + 2 * x + c)
    (f'' := fun x => Real.exp (-x) * (x - 2) + 2)
    (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => (h2 x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx : 0 < x := hx
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_pos (Real.exp_pos (-x)) hx]

theorem well_le {κ lam a b x : ℝ} (ha : 0 ≤ a) (h1 : a * (Real.exp (-a) - κ) - lam ≤ 0)
    (h2 : b * (Real.exp (-b) - κ) - lam ≤ 0) (hx : x ∈ Icc a b) :
    x * (Real.exp (-x) - κ) - lam ≤ (x - a) * (b - x) := by
  have h := (convexOn_aux (-κ - a - b)).le_max_of_mem_Icc (mem_Ici.2 ha)
    (mem_Ici.2 (ha.trans (hx.1.trans hx.2))) hx
  have h3 : x * Real.exp (-x) + x ^ 2 + (-κ - a - b) * x ≤ lam - a * b :=
    h.trans (max_le (by linarith) (by linarith))
  linarith

theorem integral_arcsin (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) :
    ∫ x in (c - r * s)..(c + r * s), 1 / √(r ^ 2 - (x - c) ^ 2) = 2 * Real.arcsin s := by
  have hin {x : ℝ} (hx : x ∈ uIcc (c - r * s) (c + r * s)) : (x - c) ^ 2 < r ^ 2 := by
    rw [uIcc_of_le (by nlinarith [mul_pos hr hs])] at hx
    have h1 : r * s < r := by nlinarith
    exact sq_lt_sq' (by linarith [hx.1]) (by linarith [hx.2])
  have hd (x : ℝ) (hx : x ∈ uIcc (c - r * s) (c + r * s)) :
      HasDerivAt (fun x => Real.arcsin ((x - c) / r)) (1 / √(r ^ 2 - (x - c) ^ 2)) x := by
    have h1 := hin hx
    have h2 : ((x - c) / r) ^ 2 < 1 := by rwa [div_pow, div_lt_one (by positivity)]
    have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h2)
    have h4 := (Real.hasDerivAt_arcsin h3.1.ne' h3.2.ne).comp x
      (((hasDerivAt_id x).sub_const c).div_const r)
    refine h4.congr_deriv ?_
    have h5 : 1 - ((x - c) / r) ^ 2 = (r ^ 2 - (x - c) ^ 2) / r ^ 2 := by field_simp
    have h6 : 0 < √(r ^ 2 - (x - c) ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [h5, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · have h1 : (c + r * s - c) / r = s := by field_simp; ring
    have h2 : (c - r * s - c) / r = -s := by field_simp; ring
    rw [h1, h2, Real.arcsin_neg]; ring
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx => ?_)
    exact (Real.sqrt_pos.2 (by linarith [hin hx])).ne'

theorem jac_ge_quarter {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hk : κ < kmax lam) :
    1 / 4 ≤ jac κ lam := by
  obtain ⟨a, b, ha, hab, h1, h2, h3⟩ := exists_ends hκ hl hk
  have hp := Real.pi_pos
  have key (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 2 * Real.arcsin s / (4 * Real.pi) ≤ jac κ lam := by
    obtain ⟨hs, hs1⟩ := hs
    set c := (a + b) / 2 with hc
    set r := (b - a) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    have hrs : r * s < r := by nlinarith
    have hrs0 : 0 < r * s := mul_pos hr0 hs
    have hsub : ∀ x ∈ Icc (c - r * s) (c + r * s), x ∈ Ioo a b := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine le_trans ?_ (jac_ge_integral hκ hl hk (a := c - r * s) (b := c + r * s) (by linarith)
      (by linarith) fun x hx => h3 x (hsub x hx))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← integral_arcsin c hr0 hs hs1]
    have e (x : ℝ) : r ^ 2 - (x - c) ^ 2 = (x - a) * (b - x) := by rw [hr, hc]; ring
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun x hx => ?_
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      have := hsub x hx
      rw [e]
      exact (Real.sqrt_pos.2 (mul_pos (sub_pos.2 this.1) (sub_pos.2 this.2))).ne'
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      exact (Real.sqrt_pos.2 (h3 x (hsub x hx))).ne'
    · have h4 := hsub x hx
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (h3 x h4)) (Real.sqrt_le_sqrt ?_)
      rw [e]
      exact well_le ha h1 h2 ⟨h4.1.le, h4.2.le⟩
  have h4 : Tendsto (fun s => 2 * Real.arcsin s / (4 * Real.pi)) (𝓝[<] 1)
      (𝓝 (2 * Real.arcsin 1 / (4 * Real.pi))) := by
    have h : Continuous fun s => 2 * Real.arcsin s / (4 * Real.pi) := by
      have := Real.continuous_arcsin; fun_prop
    exact (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have h5 : 2 * Real.arcsin 1 / (4 * Real.pi) = 1 / 4 := by
    rw [Real.arcsin_one]; field_simp
  rw [h5] at h4
  refine le_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs using key s hs

/-! ### The size of `J` for small `κ + λ` -/

theorem jac_ge_size {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hk : κ < kmax lam) :
    1 / 100 * (1 + Real.log (3 / (κ + lam)))⁻¹ * (√(κ + lam))⁻¹ ≤ jac κ lam := by
  have hσ : 0 < κ + lam := by linarith
  have hl1 : lam < 1 := by
    have h2 := (kmax_facts.2.1 lam hl.le).1 (hκ.trans hk)
    linarith [exp_neg_one_lt]
  have hκ1 : κ < 1 := hk.trans_le (kmax_le_one hl.le)
  set σ := κ + lam with hs
  have hS : 0 < √σ := Real.sqrt_pos.2 hσ
  have hS2 := Real.sq_sqrt hσ.le
  have hℓ : 1 ≤ 1 + Real.log (3 / σ) := by
    have : 0 ≤ Real.log (3 / σ) := Real.log_nonneg (by rw [le_div_iff₀ hσ]; linarith)
    linarith
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  set ℓ := 1 + Real.log (3 / σ) with hℓ'
  rcases le_or_gt (Real.exp (-2) / 2) σ with h | h
  · -- `J ≥ 1/4` is enough
    refine le_trans ?_ (jac_ge_quarter hκ hl hk)
    have h1 : (1 / 5 : ℝ) ≤ √σ := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
      have h2 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-2)]
    have h2 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
    have h3 : (√σ)⁻¹ ≤ 5 := by
      have := inv_anti₀ (by norm_num) h1; norm_num at this; linarith
    have h4 : ℓ⁻¹ * (√σ)⁻¹ ≤ 1 * 5 := mul_le_mul h2 h3 (by positivity) zero_le_one
    linarith
  · set Y := Real.log (1 / (2 * σ)) with hY
    have hY2 : 2 ≤ Y := by
      rw [hY, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 2]
    have hYe : Real.exp (-Y) = 2 * σ := by
      rw [Real.exp_neg, hY, Real.exp_log (by positivity), one_div, inv_inv]
    have hYl : Y ≤ ℓ := by
      have h2 : Y ≤ Real.log (3 / σ) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ (by positivity) hσ]; linarith
      linarith
    have hq (x : ℝ) (hx : x ∈ Icc (Y - 1) Y) :
        0 < x * (Real.exp (-x) - κ) - lam ∧ x * (Real.exp (-x) - κ) - lam ≤ (3 * ℓ * √σ) ^ 2 := by
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have h1 : 2 * σ ≤ Real.exp (-x) := by
        rw [← hYe]; exact Real.exp_le_exp.2 (by linarith [hx.2])
      have h2 : Real.exp (-x) ≤ 3 * (2 * σ) := by
        have h3 : Real.exp (-x) ≤ Real.exp (1 + -Y) := Real.exp_le_exp.2 (by linarith [hx.1])
        rw [Real.exp_add, hYe] at h3
        nlinarith
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hx1)]
      · have h3 : x * Real.exp (-x) ≤ ℓ * (3 * (2 * σ)) :=
          mul_le_mul (hx.2.trans hYl) h2 (Real.exp_pos _).le (by linarith)
        have h4 : (3 * ℓ * √σ) ^ 2 = 9 * ℓ ^ 2 * σ := by rw [mul_pow, hS2]; ring
        rw [h4]
        nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hℓ) (sub_nonneg.2 hℓ)) hσ.le,
          mul_pos (one_pos.trans_le hx1) hκ]
    refine le_trans ?_ (jac_ge_integral hκ hl hk (a := Y - 1) (b := Y) (by linarith) (by linarith)
      fun x hx => (hq x hx).1)
    have h1 : 1 / (3 * ℓ * √σ) ≤
        ∫ x in (Y - 1)..Y, 1 / √(x * (Real.exp (-x) - κ) - lam) := by
      have h2 : ∫ _ in (Y - 1)..Y, 1 / (3 * ℓ * √σ) = 1 / (3 * ℓ * √σ) := by
        rw [intervalIntegral.integral_const]; simp
      rw [← h2]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const ?_ fun x hx => ?_
      · refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx => ?_)
        rw [uIcc_of_le (by linarith)] at hx
        exact (Real.sqrt_pos.2 (hq x hx).1).ne'
      · refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (hq x hx).1) ?_
        exact Real.sqrt_le_iff.2 ⟨by positivity, (hq x hx).2⟩
    have hℓ0 : 0 < ℓ := by linarith
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    have : 1 / 100 * ℓ⁻¹ * (√σ)⁻¹ * (4 * Real.pi) * (3 * ℓ * √σ) = 12 * Real.pi / 100 := by
      field_simp; ring
    rw [this]; linarith

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

/-- F4.  Lower bound for `J = -∂_κ I`. -/
theorem jac_lower : ∃ c > 0, ∀ κ lam : ℝ, 0 ≤ κ → 0 ≤ lam → lam ≤ Real.exp (-1) → 0 < κ + lam →
    κ ≤ kmax lam → 1 / 4 ≤ jac κ lam ∧
      c * (1 + Real.log (3 / (κ + lam))) ^ (-1 : ℝ) * (κ + lam) ^ (-(1 / 2) : ℝ) ≤ jac κ lam := by
  refine ⟨1 / 100, by norm_num, fun κ lam hκ hl hl1 hs hk => ⟨?_, ?_⟩⟩
  · have h := nonneg_closure (g := fun q => jac q.1 q.2 - 1 / 4)
      (jac_continuousOn.sub continuousOn_const)
      (fun κ lam h1 h2 h3 => sub_nonneg.2 (jac_ge_quarter h1 h2 h3)) hκ hl hl1 hs hk
    exact sub_nonneg.1 h
  · have hℓ (q : ℝ × ℝ) (hq : q ∈ dom) : 1 ≤ 1 + Real.log (3 / (q.1 + q.2)) := by
      obtain ⟨-, h2, -, h4, h5⟩ := hq
      have : 0 ≤ Real.log (3 / (q.1 + q.2)) :=
        Real.log_nonneg (by rw [le_div_iff₀ h5]; linarith)
      linarith
    have h := nonneg_closure (g := fun q => jac q.1 q.2 -
        1 / 100 * (1 + Real.log (3 / (q.1 + q.2)))⁻¹ * (√(q.1 + q.2))⁻¹) ?_
      (fun κ lam h1 h2 h3 => sub_nonneg.2 (jac_ge_size h1 h2 h3)) hκ hl hl1 hs hk
    · have hq : (κ, lam) ∈ dom := ⟨hκ, by linarith [kmax_le_one hl], hl, by
        linarith [exp_neg_one_lt], hs⟩
      rw [Real.rpow_neg_one, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
      exact sub_nonneg.1 h
    · have h5 (q : ℝ × ℝ) (hq : q ∈ dom) : q.1 + q.2 ≠ 0 := hq.2.2.2.2.ne'
      refine jac_continuousOn.sub ((continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)).mul
        (ContinuousOn.inv₀ (by fun_prop) ?_))
      · refine continuousOn_const.add (ContinuousOn.log ?_ ?_)
        · exact continuousOn_const.div (by fun_prop) h5
        · exact fun q hq => div_ne_zero (by norm_num) (h5 q hq)
      · exact fun q hq => (one_pos.trans_le (hℓ q hq)).ne'
      · exact fun q hq => (Real.sqrt_pos.2 hq.2.2.2.2).ne'

end NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

/-! ### The bottom of the well -/

/-- The values of `κ` and `λ` at the bottom of the well, `τ = m`. -/
structure Bot (κ lam m : ℝ) : Prop where
  h0 : 0 ≤ m
  h1 : m < 1
  hκ : κ = Real.exp (-m) * (1 - m)
  hl : lam = m ^ 2 * Real.exp (-m)

theorem exists_bot {lam : ℝ} (hl : 0 ≤ lam) (h : 0 < kmax lam) : ∃ m, Bot (kmax lam) lam m := by
  rcases hl.eq_or_lt with h0 | h0
  · subst h0
    exact ⟨0, le_rfl, one_pos, by simp [kmax_facts.1], by simp⟩
  · have h1 := (kmax_facts.2.1 lam hl).1 h
    have h2 : √lam < Real.exp (-(1 / 2)) := by
      rw [Real.sqrt_lt' (Real.exp_pos _), ← Real.exp_natCast_mul]
      convert h1 using 2; norm_num
    obtain ⟨t, ht, h3⟩ := exists_param ⟨Real.sqrt_pos.2 h0, h2⟩
    have h4 : lam = t ^ 2 * Real.exp (-t) := by rw [← sq_param, h3, Real.sq_sqrt hl]
    exact ⟨t, ht.1.le, ht.2, by rw [h4, kmax_param ht], h4⟩

theorem Bot.well {κ lam m : ℝ} (B : Bot κ lam m) : Well κ lam m := by
  have h0 := B.h0; have h1 := B.h1
  have h2 := Real.exp_pos (-m)
  have h3 : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-m) * (1 - m) := mul_pos h2 (by linarith)
  refine ⟨by rw [B.hκ]; exact h4.le, by rw [B.hκ]; nlinarith, by rw [B.hl]; positivity,
    by rw [B.hl]; nlinarith, ?_, h0, h1.le, by rw [B.hκ, B.hl]; apply le_of_eq; ring⟩
  rw [B.hκ, B.hl]; positivity

/-- At the bottom `p > 0` on the axis outside of `m`. -/
theorem Bot.pp_pos {κ lam m x : ℝ} (B : Bot κ lam m) (hx : x ≠ m) :
    0 < lam + κ * x - x * Real.exp (-x) := by
  have h0 := B.h0; have h1 := B.h1
  rcases lt_or_ge x 0 with h | h
  · have h2 : 1 < Real.exp (-x) := Real.one_lt_exp_iff.2 (by linarith)
    have h3 := B.well.hκ1; have h4 := B.well.hl
    nlinarith [mul_pos (neg_pos.2 h) (sub_pos.2 (h3.trans_lt h2))]
  · have h2 : Real.exp (-x) = Real.exp (-m) * Real.exp (-(x - m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(x - m)) * (1 + (x - m)) ≤ 1 := by
      have h4 := Real.add_one_le_exp (x - m)
      have h5 : Real.exp (-(x - m)) * Real.exp (x - m) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(x - m))]
    have h7 := Real.exp_pos (-(x - m))
    have h8 : 0 ≤ x - (x - m) * m := by nlinarith [mul_nonneg h (sub_nonneg.2 h1.le)]
    have h9 : x * Real.exp (-(x - m)) < x - (x - m) * m := by
      have h10 : x < (1 + (x - m)) * (x - (x - m) * m) := by
        nlinarith [mul_pos (sub_pos.2 h1) (sq_pos_of_ne_zero (sub_ne_zero.2 hx))]
      calc _ < (1 + (x - m)) * (x - (x - m) * m) * Real.exp (-(x - m)) :=
            mul_lt_mul_of_pos_right h10 h7
        _ = Real.exp (-(x - m)) * (1 + (x - m)) * (x - (x - m) * m) := by ring
        _ ≤ 1 * (x - (x - m) * m) := mul_le_mul_of_nonneg_right h3 h8
        _ = _ := one_mul _
    rw [B.hκ, B.hl, h2]
    nlinarith [mul_lt_mul_of_pos_left h9 (Real.exp_pos (-m))]

/-- The double zero is split off: `p = (τ - m)² k`. -/
theorem Bot.exists_factor {κ lam m : ℝ} (B : Bot κ lam m) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ (∀ τ, pp κ lam τ = (τ - m) ^ 2 * k τ) ∧
      k m = ((Real.exp (-m) * (2 - m) / 2 : ℝ) : ℂ) := by
  have hD {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) : Differentiable ℂ (dslope f a) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  have hp := differentiable_pp κ lam
  have h1 := hD hp m
  have dp (τ : ℂ) : HasDerivAt (pp κ lam) (κ - Complex.exp (-τ) * (1 - τ)) τ := by
    have h := (((hasDerivAt_id τ).const_mul (κ : ℂ)).const_add (lam : ℂ)).sub
      ((hasDerivAt_id τ).mul (hasDerivAt_id τ).neg.cexp)
    refine h.congr_deriv ?_
    simp; ring
  have hm0 : pp κ lam m = 0 := by
    rw [pp_ofReal, B.hκ, B.hl, Complex.ofReal_eq_zero]; ring
  have hm1 : deriv (pp κ lam) m = 0 := by
    rw [(dp m).deriv, B.hκ]; push_cast; ring
  have hk := hD h1 m
  set k := dslope (dslope (pp κ lam) m) m with hkd
  have hf (τ : ℂ) : pp κ lam τ = (τ - m) ^ 2 * k τ := by
    have h2 := sub_smul_dslope (pp κ lam) (m : ℂ) τ
    have h3 := sub_smul_dslope (dslope (pp κ lam) m) (m : ℂ) τ
    rw [dslope_same, hm1, sub_zero, smul_eq_mul] at h3
    rw [hm0, sub_zero, smul_eq_mul, ← h3] at h2
    rw [← h2]; ring
  refine ⟨k, hk, hf, ?_⟩
  -- the second derivative at `m`
  have h2 (τ : ℂ) : κ - Complex.exp (-τ) * (1 - τ) =
      2 * (τ - m) * k τ + (τ - m) ^ 2 * deriv k τ := by
    refine (dp τ).unique ?_
    have h := (((hasDerivAt_id τ).sub_const (m : ℂ)).pow 2).mul (hk τ).hasDerivAt
    rw [show pp κ lam = fun τ => (τ - m) ^ 2 * k τ from funext hf]
    refine h.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun τ : ℂ => κ - Complex.exp (-τ) * (1 - τ))
      (Complex.exp (-m) * (2 - m)) m := by
    have h := ((hasDerivAt_id (m : ℂ)).neg.cexp.mul
      ((hasDerivAt_id (m : ℂ)).const_sub 1)).const_sub (κ : ℂ)
    refine h.congr_deriv ?_
    simp; ring
  have h4 : HasDerivAt (fun τ : ℂ => κ - Complex.exp (-τ) * (1 - τ)) (2 * k m) m := by
    rw [show (fun τ : ℂ => κ - Complex.exp (-τ) * (1 - τ)) = _ from funext h2]
    have a := (((hasDerivAt_id (m : ℂ)).sub_const (m : ℂ)).const_mul 2).mul (hk m).hasDerivAt
    have b := (((hasDerivAt_id (m : ℂ)).sub_const (m : ℂ)).pow 2).mul (hk.deriv m).hasDerivAt
    refine (a.add b).congr_deriv ?_
    simp
  have h5 := h3.unique h4
  push_cast
  linear_combination -h5 / 2

/-- Near `m` the root is `(τ - m) √k`. -/
theorem Bot.SS_near {κ lam m : ℝ} (B : Bot κ lam m) {k : ℂ → ℂ} (hk : Differentiable ℂ k)
    (hf : ∀ τ, pp κ lam τ = (τ - m) ^ 2 * k τ) (hs : k m ∈ Complex.slitPlane) :
    ∀ᶠ τ in 𝓝[strip] (m : ℂ), SS κ lam m τ = (τ - m) * k τ ^ (1 / 2 : ℂ) := by
  have h1 : ∀ᶠ τ in 𝓝 (m : ℂ), k τ ∈ Complex.slitPlane :=
    hk.continuous.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs)
  obtain ⟨r₀, hr₀, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set r := min r₀ Real.pi with hr
  have hr0 : 0 < r := lt_min hr₀ Real.pi_pos
  have h3 : ∀ τ ∈ Metric.ball (m : ℂ) r, k τ ∈ Complex.slitPlane := fun τ hτ =>
    h2 τ (Metric.ball_subset_ball (min_le_left _ _) hτ)
  have him : ∀ τ ∈ Metric.ball (m : ℂ) r, τ.im ≤ Real.pi := fun τ hτ => by
    have h4 := (Complex.abs_im_le_norm (τ - m)).trans_lt (mem_ball_iff_norm.1 hτ)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h4
    exact ((le_abs_self _).trans h4.le).trans (min_le_right _ _)
  set U : Set ℂ := Metric.ball (m : ℂ) r ∩ {τ | 0 < τ.im}
  set t : Set ℂ := Metric.ball (m : ℂ) r ∩ {τ | 0 ≤ τ.im}
  have ht : t ⊆ strip := fun τ hτ => ⟨hτ.2, him τ hτ.1⟩
  have hUt : U ⊆ t := fun τ hτ => ⟨hτ.1, (mem_ofPred.1 hτ.2).le⟩
  have c1 : ContinuousOn (fun τ : ℂ => (τ - m) * k τ ^ (1 / 2 : ℂ)) t := fun τ hτ =>
    (ContinuousAt.mul (by fun_prop) (hk.continuous.continuousAt.cpow continuousAt_const
      (h3 τ hτ.1))).continuousWithinAt
  have c2 : ContinuousOn (SS κ lam m) t := (SS_continuousOn B.well).mono ht
  have hsq (τ : ℂ) : SS κ lam m τ ^ 2 = ((τ - m) * k τ ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [SS_sq, hf, mul_pow, half_sq]
  have hU : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hy : (m : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ U := by
    refine ⟨?_, by simp [hr0]⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have e1 : EqOn (SS κ lam m) (fun τ : ℂ => (τ - m) * k τ ^ (1 / 2 : ℂ)) U := by
    refine hU.eq_of_sq_eq (c2.mono hUt) (c1.mono hUt) (fun τ _ => by simpa using hsq τ)
      (fun {τ} hτ => ?_) hy ?_
    · refine mul_ne_zero (sub_ne_zero.2 ?_) fun h => ?_
      · rintro rfl; exact (lt_irrefl _ (by simpa using hτ.2 : (0 : ℝ) < 0))
      · have := half_sq (k τ)
        rw [h] at this
        exact Complex.slitPlane_ne_zero (h3 τ hτ.1) (by rw [← this]; simp)
    · refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hsq _)).resolve_right fun h => ?_
      have h4 := congrArg Complex.im h
      have h5 := half_re_pos (h3 _ hy.1)
      have hy2 : ((m : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im ≠ 0 := ne_of_gt hy.2
      have h6 := half_re_nonneg (-pp κ lam ((m : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I))
      rw [SS_of_im_ne _ _ _ hy2, add_sub_cancel_left, mul_assoc, Complex.neg_im,
        Complex.im_ofReal_mul, Complex.I_mul_im, Complex.I_mul_im] at h4
      nlinarith
  have e2 : t ⊆ closure U := by
    rintro τ ⟨h4, h5⟩
    have h6 : Tendsto (fun ε : ℝ => τ + ε * Complex.I) (𝓝[>] 0) (𝓝 τ) := by
      have h : Continuous fun ε : ℝ => τ + ε * Complex.I := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h6 ?_
    filter_upwards [h6 (Metric.isOpen_ball.mem_nhds h4), self_mem_nhdsWithin] with ε h7 h8
    refine ⟨h7, ?_⟩
    have h9 : 0 ≤ τ.im := h5
    have h10 : 0 < ε := h8
    simp only [mem_ofPred, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re]
    linarith
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (m : ℂ) hr0)]
    with τ h4 h5
  exact e1.of_subset_closure c2 c1 hUt e2 ⟨h5, h4.1⟩

/-- **At the bottom of the well the integrals of `E/√p` are residues.** -/
theorem Bot.side_eq {κ lam m : ℝ} (B : Bot κ lam m) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hE' : ∀ x : ℝ, (E x).im = 0) {X : ℝ} (hX : xc κ lam ≤ X) :
    (side (fun τ => E τ / rp κ lam τ) X).im =
      Real.pi * ((E m).re / √(Real.exp (-m) * (2 - m) / 2)) := by
  have H := B.well
  have hX1 := (one_lt_xc H).trans_le hX
  have hX2 : -2 ≤ X := by linarith
  have h0 := B.h0; have h1 := B.h1
  have sub : rect X ⊆ strip := fun τ h => h.2
  obtain ⟨k, hk, hf, hkm⟩ := B.exists_factor
  have hk0 : 0 < Real.exp (-m) * (2 - m) / 2 := by
    have := mul_pos (Real.exp_pos (-m)) (by linarith : 0 < 2 - m); linarith
  set k₀ := Real.exp (-m) * (2 - m) / 2
  have hs : k m ∈ Complex.slitPlane := by
    rw [hkm, Complex.mem_slitPlane_iff]; left; rwa [Complex.ofReal_re]
  have hne : ∀ τ ∈ rect X, τ ≠ m → SS κ lam m τ ≠ 0 := by
    intro τ hτ hτm h
    have h2 := SS_sq κ lam m τ
    rw [h, zero_pow two_ne_zero] at h2
    rcases hτ.2.1.lt_or_eq with h3 | h3
    · have h4 := neg_pp_mem H h3 hτ.2.2
      exact Complex.slitPlane_ne_zero h4 (by rw [← h2, neg_zero])
    · have e : τ = (τ.re : ℂ) := Complex.ext rfl (by simpa using h3.symm)
      rw [e, pp_ofReal, eq_comm, Complex.ofReal_eq_zero] at h2
      exact (B.pp_pos (x := τ.re) fun h5 => hτm (by rw [e, h5])).ne' h2
  set h : ℂ → ℂ := fun τ => E τ * (k τ ^ (1 / 2 : ℂ))⁻¹ with hh
  set g : ℂ → ℂ := fun τ => E τ * (τ - m) / SS κ lam m τ with hg
  have hhm : h m = (((E m).re / √k₀ : ℝ) : ℂ) := by
    simp only [hh]
    rw [hkm, half_ofReal hk0.le, eq_re_of_real (hE' m)]; push_cast; rw [Complex.ofReal_re]; rfl
  have hgh : ∀ᶠ τ : ℂ in 𝓝[rect X] (m : ℂ), τ ≠ m → g τ = h τ := by
    filter_upwards [(B.SS_near hk hf hs).filter_mono (nhdsWithin_mono _ sub)] with τ h2 h3
    have h4 := sub_ne_zero.2 h3
    simp only [hg, hh, h2]
    rw [mul_comm (τ - (m : ℂ)) _, mul_div_mul_right _ _ h4, div_eq_mul_inv]
  have hd : DifferentiableAt ℂ h m := by
    refine hE.differentiableAt.mul (((hk m).cpow_const hs).inv fun h2 => ?_)
    have h3 := half_re_pos hs
    rw [h2] at h3; exact lt_irrefl _ h3
  set G : ℂ → ℂ := fun τ => if τ = (m : ℂ) then deriv h m else (g τ - h m) / (τ - m) with hG
  have cG : ContinuousOn G (rect X) := by
    intro τ hτ
    by_cases h2 : τ = (m : ℂ)
    · rw [h2] at hτ ⊢
      exact continuousWithinAt_quot hτ hd hgh
    · have h3 : (fun τ => (g τ - h m) / (τ - m)) =ᶠ[𝓝[rect X] τ] G := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h2)] with z hz
        exact (ite_eq_right hz).symm
      refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem ?_ h3.symm hτ
      refine ((ContinuousWithinAt.div ?_ (((SS_continuousOn H).mono sub) τ hτ)
        (hne τ hτ h2)).sub continuousWithinAt_const).div (by fun_prop) (sub_ne_zero.2 h2)
      exact (hE.continuous.mul (by fun_prop)).continuousWithinAt
  have dG (τ : ℂ) (h3 : τ.re ∈ Ioo (-2) X) (h2 : τ.im ∈ Ioo 0 Real.pi) :
      DifferentiableAt ℂ G τ := by
    have h4 : τ ≠ (m : ℂ) := by rintro rfl; exact h2.1.ne (by simp)
    have h5 : (fun τ => (g τ - h m) / (τ - m)) =ᶠ[𝓝 τ] G := by
      filter_upwards [isOpen_ne.mem_nhds h4] with z hz
      exact (ite_eq_right hz).symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm
    refine (((hE.differentiableAt.mul (by fun_prop)).div (SS_differentiableAt H h2.1 h2.2.le)
      (hne τ ⟨⟨h3.1.le, h3.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩ h4)).sub_const _).div (by fun_prop)
      (sub_ne_zero.2 h4)
  have hpath : ∀ τ ∈ pathSet X, τ ≠ (m : ℂ) := by
    rintro τ (h2 | h2 | h2) rfl
    · have := h2.1; rw [Complex.ofReal_re] at this; linarith
    · have := h2.1; rw [Complex.ofReal_im] at this; exact Real.pi_pos.ne this
    · have := h2.1; rw [Complex.ofReal_re] at this; linarith
  have e1 : side (fun τ => E τ / rp κ lam τ) X =
      side G X + h m * side (fun τ => (τ - (m : ℂ))⁻¹) X := by
    rw [← side_add_mul _ hX2 (cG.mono (pathSet_subset_rect hX2))]
    · refine side_congr hX2 fun τ hτ => ?_
      have h2 := hpath τ hτ
      have h3 := sub_ne_zero.2 h2
      have h4 := rp_ne_zero H hX hτ
      simp only [hG, hg, ite_eq_right h2, SS_eq_rp H hX hτ]
      field_simp; ring
    · exact fun τ hτ => (ContinuousAt.inv₀ (f := fun τ => τ - (m : ℂ)) (by fun_prop)
        (sub_ne_zero.2 (hpath τ hτ))).continuousWithinAt
  have hi : IntervalIntegrable (fun x : ℝ => G x) volume (-2) X := by
    refine ContinuousOn.intervalIntegrable (cG.comp (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le hX2] at hx
    exact ⟨by simpa using hx, by simp [Real.pi_pos.le]⟩
  have e2 : (∫ x : ℝ in (-2 : ℝ)..X, G x).im = 0 := by
    have h2 := Complex.imCLM.intervalIntegral_comp_comm hi
    simp only [Complex.imCLM_apply] at h2
    rw [← h2]
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton m)] with x hx _
    have h3 : x ≠ m := hx
    have h4 : (x : ℂ) ≠ (m : ℂ) := by simpa using h3
    have h5 : (SS κ lam m x).im = 0 := by
      rw [SS_im]
      exact Real.sqrt_eq_zero_of_nonpos (by linarith [B.pp_pos h3])
    simp only [hG, ite_eq_right h4, hg]
    rw [hhm, eq_re_of_real h5, eq_re_of_real (hE' x), ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
  rw [e1, side_eq_neg hX2 cG dG, hhm, Complex.add_im, Complex.neg_im, e2,
    im_mul_of_real (Complex.ofReal_im _), Complex.ofReal_re, side_inv (by linarith) (by linarith)]
  ring

theorem Bot.jac_eq {κ lam m : ℝ} (B : Bot κ lam m) :
    jac κ lam = 1 / 4 / √(Real.exp (-m) * (2 - m) / 2) := by
  have H := B.well
  have hX := one_lt_xc H
  have h := B.side_eq (E := fun _ => ((1 / 4 : ℝ) : ℂ)) (differentiable_const _)
    (fun _ => Complex.ofReal_im _) le_rfl
  unfold jac per perAt
  rw [side_congr (g := fun τ => ((1 / 4 : ℝ) : ℂ) / rp κ lam τ) (by linarith) fun τ hτ => ?_, h,
    Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  have h1 := ne_zero_of_mem_pathSet (by linarith) hτ
  have h2 := rp_ne_zero H le_rfl hτ
  push_cast
  field_simp; norm_num

theorem Bot.xi_eq {κ lam m : ℝ} (B : Bot κ lam m) :
    xi κ lam = Real.exp (-m) * (2 - m) / 12 / √(Real.exp (-m) * (2 - m) / 2) := by
  have H := B.well
  have hX := one_lt_xc H
  have e (x : ℝ) : -(Complex.exp (-(x : ℂ)) * (x - 2)) / 12 =
      ((-(Real.exp (-x) * (x - 2)) / 12 : ℝ) : ℂ) := by push_cast; rfl
  have h := B.side_eq (E := fun τ => -(Complex.exp (-τ) * (τ - 2)) / 12) (by fun_prop)
    (fun x => by rw [e, Complex.ofReal_im]) le_rfl
  unfold xi per perAt
  rw [side_congr (g := fun τ => -(Complex.exp (-τ) * (τ - 2)) / 12 / rp κ lam τ) (by linarith)
    fun τ hτ => ?_, h, e, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  · congr 2; ring
  · have h1 := ne_zero_of_mem_pathSet (by linarith) hτ
    have h2 := rp_ne_zero H le_rfl hτ
    field_simp; ring

/-- At the bottom the action is `0`. -/
theorem act_kmax_pos {lam : ℝ} (hl : 0 < lam) (h : 0 < kmax lam) : act (kmax lam) lam = 0 := by
  obtain ⟨m, B⟩ := exists_bot hl.le h
  have hm : 0 < m := B.h0.lt_of_ne fun h1 => by
    have := B.hl; rw [← h1] at this; simp at this; exact hl.ne' this
  rw [act_real_of_well B.well hm hl]
  have h1 (y : ℝ) : √(Real.exp (2 * y) * (Real.exp (-Real.exp (2 * y)) - kmax lam) - lam) = 0 := by
    refine Real.sqrt_eq_zero_of_nonpos ?_
    rcases eq_or_ne (Real.exp (2 * y)) m with h2 | h2
    · rw [h2, B.hκ]
      have := B.hl
      linarith
    · linarith [B.pp_pos h2]
  simp only [h1, integral_zero, zero_div]

theorem act_kmax {lam : ℝ} (hl : 0 ≤ lam) (h : 0 < kmax lam) : act (kmax lam) lam = 0 := by
  rcases hl.eq_or_lt with h0 | h0
  swap
  · exact act_kmax_pos h0 h
  subst h0
  have hc : Continuous fun ε : ℝ => kmax |ε| :=
    kmax_continuousOn.comp_continuous continuous_abs fun ε => abs_nonneg ε
  have hq : (kmax 0, (0 : ℝ)) ∈ dom := by rw [kmax_facts.1]; simp [dom]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (kmax |ε|, ε) ∈ dom ∧ act (kmax |ε|) ε = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    rw [abs_of_pos hε.1]
    have h1 := (kmax_facts.2.1 ε hε.1.le).2 hε.2
    exact ⟨⟨h1.le, by linarith [kmax_le_one hε.1.le], hε.1.le, by
      linarith [hε.2, exp_neg_one_lt], add_pos h1 hε.1⟩, act_kmax_pos hε.1 h1⟩
  have h1 := nonneg_of_curve act_continuousOn hq hc continuous_id (by simp) rfl
    (hev.mono fun ε h => ⟨h.1, h.2.ge⟩)
  have h2 := nonneg_of_curve act_continuousOn.neg hq hc continuous_id (by simp) rfl
    (hev.mono fun ε h => ⟨h.1, by simp only [Pi.neg_apply, id]; rw [h.2, neg_zero]⟩)
  simp only [Pi.neg_apply] at h1 h2
  linarith

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

/-- F4.  The bottom of the well: the two terms of order `ħ` cancel there. -/
theorem bottom {lam : ℝ} (hl : 0 ≤ lam) (h : 0 < kmax lam) :
    act (kmax lam) lam = 0 ∧ 24 * jac (kmax lam) lam * xi (kmax lam) lam = 1 := by
  refine ⟨act_kmax hl h, ?_⟩
  obtain ⟨m, B⟩ := exists_bot hl h
  rw [B.jac_eq, B.xi_eq]
  have hk0 : 0 < Real.exp (-m) * (2 - m) / 2 := by
    have := mul_pos (Real.exp_pos (-m)) (by linarith [B.h1] : 0 < 2 - m); linarith
  have h1 := Real.sq_sqrt hk0.le
  have h2 := Real.sqrt_pos.2 hk0
  have h3 : Real.exp (-m) * (2 - m) / 12 = √(Real.exp (-m) * (2 - m) / 2) ^ 2 / 6 := by
    rw [h1]; ring
  rw [h3]
  field_simp; norm_num

end NextOrder.Fourth.Gauss

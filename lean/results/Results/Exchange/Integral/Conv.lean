import Results.Exchange.Integral.Asymp

/-! Dominated convergence for the two-electron integral. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Integral

/-- The pointwise limit on the domain. -/
theorem tendsto_pairK {ζ' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) {u : Uc}
    (hu : u ∈ box d) :
    Tendsto (fun a => √a * Real.exp (2 * a) * pairK ζ' a u) atTop (𝓝 (Llim ζ' u)) := by
  have hG : ∀ᶠ a in atTop, Good a d u :=
    (eventually_good hd).mono fun a h => h u hu
  obtain ⟨hs, ⟨hw1, hw2⟩, -, -, hsep⟩ := hu
  obtain ⟨s, hs0⟩ : ∃ s, s = u.1.1 := ⟨_, rfl⟩
  obtain ⟨w, hw0⟩ : ∃ w, w = u.1.2 := ⟨_, rfl⟩
  rw [← hw0] at hw1 hw2
  have hw : 0 < w := lt_of_lt_of_le hd hw1
  have hw' : 0 < 1 - w := by linarith
  set ρ := ‖u.2.1 - u.2.2‖ with hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le hd hsep
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have haxis : ∀ c : ℝ, Tendsto (fun a : ℝ => (a * w + c) / a) atTop (𝓝 w) := by
    intro c
    have := (tendsto_const_nhds (x := w)).add (hinv.const_mul c)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    field_simp
  have haxis' : ∀ c : ℝ, Tendsto (fun a : ℝ => (a - (a * w + c)) / a) atTop (𝓝 (1 - w)) := by
    intro c
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (haxis c)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    field_simp
  -- the four axial parts
  have pm : ∀ x y : ℝ, x + -y = x - y := fun x y => (sub_eq_add_neg x y).symm
  have L1 : Tendsto (fun a => (a * w - s / 2) / a) atTop (𝓝 w) := by
    have := haxis (-(s / 2))
    simpa only [pm] using this
  have L1' : Tendsto (fun a => (a - (a * w - s / 2)) / a) atTop (𝓝 (1 - w)) := by
    have := haxis' (-(s / 2))
    simpa only [pm] using this
  have L2 : Tendsto (fun a => (a * w + s / 2) / a) atTop (𝓝 w) := haxis (s / 2)
  have L2' : Tendsto (fun a => (a - (a * w + s / 2)) / a) atTop (𝓝 (1 - w)) := haxis' (s / 2)
  have N1 : ∀ᶠ a in atTop, Near a d (a * w - s / 2) ‖y1 a u‖ :=
    hG.mono fun a h => by rw [hs0, hw0]; exact h.rp
  have N1' : ∀ᶠ a in atTop, Near a d (a - (a * w - s / 2)) ‖y1 a u - a • e0‖ :=
    hG.mono fun a h => by rw [hs0, hw0]; exact h.Rp
  have N2 : ∀ᶠ a in atTop, Near a d (a * w + s / 2) ‖y2 a u‖ :=
    hG.mono fun a h => by rw [hs0, hw0]; exact h.Rq
  have N2' : ∀ᶠ a in atTop, Near a d (a - (a * w + s / 2)) ‖y2 a u - a • e0‖ :=
    hG.mono fun a h => by rw [hs0, hw0]; exact h.rq
  -- distances divided by `a`
  have D1 := tendsto_near N1 L1
  have D1' := tendsto_near N1' L1'
  have D2 := tendsto_near N2 L2
  have D2' := tendsto_near N2' L2'
  -- transverse excess
  have X1 : Tendsto (fun a => ‖y1 a u‖ - (a * w - s / 2)) atTop
      (𝓝 (‖u.2.1‖ ^ 2 / (2 * w))) := by
    refine tendsto_excess hw hd ?_ L1
    filter_upwards [N1, eventually_ge_atTop 0] with a h ha
    refine ⟨h, ?_⟩
    rw [y1, ← hs0, ← hw0, norm_emb_axis _ _ ha, Real.sq_sqrt (by positivity)]
  have X1' : Tendsto (fun a => ‖y1 a u - a • e0‖ - (a - (a * w - s / 2))) atTop
      (𝓝 (‖u.2.1‖ ^ 2 / (2 * (1 - w)))) := by
    refine tendsto_excess hw' hd ?_ L1'
    filter_upwards [N1', eventually_ge_atTop 0] with a h ha
    refine ⟨h, ?_⟩
    have e : y1 a u - a • e0 = emb (a * w - s / 2 - a) (√a • u.2.1) := by
      rw [y1, ← hs0, ← hw0, emb_sub_axis]
    rw [e, norm_emb_axis _ _ ha, Real.sq_sqrt (by positivity)]; ring
  have X2 : Tendsto (fun a => ‖y2 a u‖ - (a * w + s / 2)) atTop
      (𝓝 (‖u.2.2‖ ^ 2 / (2 * w))) := by
    refine tendsto_excess hw hd ?_ L2
    filter_upwards [N2, eventually_ge_atTop 0] with a h ha
    refine ⟨h, ?_⟩
    rw [y2, ← hs0, ← hw0, norm_emb_axis _ _ ha, Real.sq_sqrt (by positivity)]
  have X2' : Tendsto (fun a => ‖y2 a u - a • e0‖ - (a - (a * w + s / 2))) atTop
      (𝓝 (‖u.2.2‖ ^ 2 / (2 * (1 - w)))) := by
    refine tendsto_excess hw' hd ?_ L2'
    filter_upwards [N2', eventually_ge_atTop 0] with a h ha
    refine ⟨h, ?_⟩
    have e : y2 a u - a • e0 = emb (a * w + s / 2 - a) (√a • u.2.2) := by
      rw [y2, ← hs0, ← hw0, emb_sub_axis]
    rw [e, norm_emb_axis _ _ ha, Real.sq_sqrt (by positivity)]; ring
  -- `ξ`
  have hξ : ∀ c : ℝ, Tendsto (fun a => (‖y2 a u - y1 a u‖ + c) / √a) atTop (𝓝 ρ) := by
    intro c
    have h1 : Tendsto (fun a : ℝ => √(s ^ 2 * a⁻¹ + ρ ^ 2) + c * (√a)⁻¹) atTop
        (𝓝 (√(s ^ 2 * 0 + ρ ^ 2) + c * 0)) :=
      (((hinv.const_mul _).add_const _).sqrt).add
        ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul c)
    rw [mul_zero, zero_add, mul_zero, add_zero, Real.sqrt_sq hρ0.le] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have h2 : s ^ 2 * a⁻¹ + ρ ^ 2 = (s ^ 2 + a * ρ ^ 2) / a := by field_simp
    rw [norm_y_sub ha.le, ← hs0, ← hρ, h2, Real.sqrt_div (by positivity)]
    ring
  have hξ0 : ∀ᶠ a in atTop, 0 ≤ ‖y2 a u - y1 a u‖ + s ∧ 0 ≤ ‖y2 a u - y1 a u‖ - s := by
    filter_upwards [eventually_ge_atTop 0] with a ha
    have h1 : |s| ≤ ‖y2 a u - y1 a u‖ := by
      rw [norm_y_sub ha, ← hs0, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h2 := abs_le.1 h1
    constructor <;> linarith [h2.1, h2.2]
  have P := tendsto_frep_pair hρ0 (hξ s)
    (by
      have := hξ (-s)
      simpa only [pm] using this)
  -- the four logarithms
  have hfrac : ∀ (R r : ℝ → ℝ) (α β : ℝ), Tendsto (fun a => R a / a) atTop (𝓝 α) →
      Tendsto (fun a => r a / a) atTop (𝓝 β) → α - β + 1 ≠ 0 →
      Tendsto (fun a => (1 + 2 * a) / (1 + (R a - r a + a))) atTop (𝓝 (2 / (α - β + 1))) := by
    intro R r α β hR hr h0
    have h1 := (hinv.add_const 2).div (hinv.add ((hR.sub hr).add_const 1))
      (by rwa [zero_add])
    rw [zero_add, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have e1 : a⁻¹ + 2 = (1 + 2 * a) / a := by field_simp
    have e2 : a⁻¹ + (R a / a - r a / a + 1) = (1 + (R a - r a + a)) / a := by
      field_simp
    rw [Pi.div_apply, e1, e2, div_div_div_cancel_right₀ ha.ne']
  have e1 : (1 - w) - w + 1 = 2 * (1 - w) := by ring
  have e2 : w - (1 - w) + 1 = 2 * w := by ring
  have Q1 := hfrac _ _ _ _ D1' D1 (by rw [e1]; positivity)
  have Q2 := hfrac _ _ _ _ D2 D2' (by rw [e2]; positivity)
  have Q3 := hfrac _ _ _ _ D2' D2 (by rw [e1]; positivity)
  have Q4 := hfrac _ _ _ _ D1 D1' (by rw [e2]; positivity)
  rw [e1] at Q1 Q3
  rw [e2] at Q2 Q4
  -- `F`
  have hR0 : ∀ᶠ a in atTop, R0 a ≤ d * a / 2 := by
    filter_upwards [params d 0 hd] with a h
    obtain ⟨-, h5, h4, -⟩ := h
    linarith
  have T : ∀ (l r : ℝ → ℝ) (c : ℝ), (∀ᶠ a in atTop, Near a d (l a) (r a)) →
      (∀ᶠ a in atTop, r a ≤ a) → Tendsto (fun a => r a / a) atTop (𝓝 c) →
      Tendsto (fun a => tau (R0 a) (r a) / a) atTop (𝓝 c) := by
    intro l r c h h' hc
    refine tendsto_tau ?_ hc
    filter_upwards [h, h', hR0] with a h1 h2 h3
    exact ⟨le_trans h3 (le_trans h1.1 h1.2.2.1), h2⟩
  have hle : ∀ (l r : ℝ → ℝ), (∀ᶠ a in atTop, Near a d (l a) (r a)) →
      ∀ᶠ a in atTop, r a ≤ a := by
    intro l r h
    filter_upwards [h, params d (2 / d ^ 4) hd] with a h1 hp
    obtain ⟨ha, -, -, -, -, -, hA⟩ := hp
    have h2 : 1 / d ^ 3 ≤ d * a / 2 := by
      have := mul_le_mul_of_nonneg_left hA (show 0 ≤ d / 2 by positivity)
      have e : d / 2 * (2 / d ^ 4) = 1 / d ^ 3 := by field_simp
      linarith
    linarith [h1.2.1, h1.2.2.2]
  have T1 := T _ _ _ N1 (hle _ _ N1) D1
  have T1' := T _ _ _ N1' (hle _ _ N1') D1'
  have T2 := T _ _ _ N2 (hle _ _ N2) D2
  have T2' := T _ _ _ N2' (hle _ _ N2') D2'
  have hlw : 0 < lam w := lt_min hw hw'
  have hFlim : ∀ (r₁ r₂ : ℝ → ℝ) (c₁ c₂ : ℝ), Tendsto (fun a => r₁ a / a) atTop (𝓝 c₁) →
      Tendsto (fun a => r₂ a / a) atTop (𝓝 c₂) → c₁ + c₂ = 1 → |c₁ - c₂| = 1 - 2 * lam w →
      Tendsto (fun a => Fpq a (r₁ a) (r₂ a)) atTop
        (𝓝 (-lam w + 1 / 2 * Real.log (2 * lam w))) := by
    intro r₁ r₂ c₁ c₂ h1 h2 hs1 hs2
    have h3 := (h1.sub h2).abs
    have h4 : 1 - |c₁ - c₂| = 2 * lam w := by rw [hs2]; ring
    have h5 := (((h1.add h2).neg.div_const 2).add (h3.div_const 2)).add
      (((h3.const_sub 1).log (by rw [h4]; positivity)).const_mul (1 / 2))
    rw [h4, hs1, hs2] at h5
    have e : -(1 : ℝ) / 2 + (1 - 2 * lam w) / 2 = -lam w := by ring
    rw [e] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have h6 : |r₁ a / a - r₂ a / a| = |r₁ a - r₂ a| / a := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [Fpq, h6]
    ring
  have habs : |w - (1 - w)| = 1 - 2 * lam w := by
    rcases le_total w (1 - w) with h | h
    · rw [lam, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [lam, min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have F1 := hFlim _ _ _ _ T1 T2' (by ring) habs
  have F2 := hFlim _ _ _ _ T2 T1' (by ring) habs
  -- the Gaussian factor
  have E := (((X1.add X1').add (X2.add X2')).neg).rexp
  have M := (((((E.const_mul (Real.pi ^ 2)⁻¹).const_mul (ζ' s)).mul P).mul (Q1.mul Q2)).mul
    (Q3.mul Q4)).mul (F1.rexp.mul F2.rexp)
  have hlim : ζ' s * ((Real.pi ^ 2)⁻¹ * Real.exp (-(‖u.2.1‖ ^ 2 / (2 * w)
        + ‖u.2.1‖ ^ 2 / (2 * (1 - w)) + (‖u.2.2‖ ^ 2 / (2 * w)
        + ‖u.2.2‖ ^ 2 / (2 * (1 - w)))))) * (ρ / 2)
        * (2 / (2 * (1 - w)) * (2 / (2 * w))) * (2 / (2 * (1 - w)) * (2 / (2 * w)))
        * (Real.exp (-lam w + 1 / 2 * Real.log (2 * lam w))
          * Real.exp (-lam w + 1 / 2 * Real.log (2 * lam w))) = Llim ζ' u := by
    have h1 : Real.exp (-lam w + 1 / 2 * Real.log (2 * lam w))
        * Real.exp (-lam w + 1 / 2 * Real.log (2 * lam w))
        = Real.exp (-2 * lam w) * (2 * lam w) := by
      have h0 : 0 < 2 * lam w := by positivity
      rw [← Real.exp_add, show -lam w + 1 / 2 * Real.log (2 * lam w)
        + (-lam w + 1 / 2 * Real.log (2 * lam w)) = -2 * lam w + Real.log (2 * lam w) by ring,
        Real.exp_add, Real.exp_log h0]
    have h2 : ‖u.2.1‖ ^ 2 / (2 * w) + ‖u.2.1‖ ^ 2 / (2 * (1 - w))
        + (‖u.2.2‖ ^ 2 / (2 * w) + ‖u.2.2‖ ^ 2 / (2 * (1 - w)))
        = (‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2) / (2 * (w * (1 - w))) := by
      field_simp; ring
    have h3 : w * (1 - w) = lam w * (1 - lam w) := by
      rcases le_total w (1 - w) with h | h
      · rw [lam, min_eq_left h]
      · rw [lam, min_eq_right h]; ring
    have h4 : 0 < 1 - lam w := by
      have : lam w ≤ w := min_le_left _ _
      linarith
    have h5 : 2 / (2 * (1 - w)) * (2 / (2 * w)) = (lam w * (1 - lam w))⁻¹ := by
      rw [← h3]; field_simp
    rw [h1, h2, h5, Llim, gl, ← hs0, ← hw0, ← hρ, neg_div]
    field_simp
  rw [hlim] at M
  refine M.congr' ?_
  filter_upwards [hξ0, N1, N1', N2, N2', eventually_gt_atTop 0, params d (2 / d ^ 4) hd]
    with a hx n1 n1' n2 n2' ha hp
  obtain ⟨-, -, -, -, -, -, haA⟩ := hp
  have h2 : 1 / d ^ 3 < d * a := by
    have := mul_le_mul_of_nonneg_left haA hd.le
    have e : d * (2 / d ^ 4) = 2 * (1 / d ^ 3) := by field_simp
    have : 0 < 1 / d ^ 3 := by positivity
    linarith
  obtain ⟨a1, a2, a3, a4⟩ := n1
  obtain ⟨b1, b2, b3, b4⟩ := n1'
  obtain ⟨c1, c2, c3, c4⟩ := n2
  obtain ⟨d1, d2, d3, d4⟩ := n2'
  have p1 : 0 < 1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a) := by linarith
  have p2 : 0 < 1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a) := by linarith
  have p3 : 0 < 1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a) := by linarith
  have p4 : 0 < 1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a) := by linarith
  have A1 : Real.exp (hA a u) = frep (‖y2 a u - y1 a u‖ + s) / frep (2 * a)
      * ((1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a)))
      * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)))
      * Real.exp (Fpq a (tau (R0 a) ‖y1 a u‖) (tau (R0 a) ‖y2 a u - a • e0‖)) := by
    rw [hA, ← hs0, exp_hex ha.le hx.1 p1 p2]
  have A2 : Real.exp (hB a u) = frep (‖y2 a u - y1 a u‖ - s) / frep (2 * a)
      * ((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a)))
      * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)))
      * Real.exp (Fpq a (tau (R0 a) ‖y2 a u‖) (tau (R0 a) ‖y1 a u - a • e0‖)) := by
    rw [hB, ← hs0, exp_hex ha.le hx.2 p3 p4]
  have B : Real.exp (2 * a) * hyd4 a u = (Real.pi ^ 2)⁻¹ * Real.exp (-(
      ‖y1 a u‖ - (a * w - s / 2) + (‖y1 a u - a • e0‖ - (a - (a * w - s / 2)))
      + (‖y2 a u‖ - (a * w + s / 2) + (‖y2 a u - a • e0‖ - (a - (a * w + s / 2)))))) := by
    rw [hyd4_eq, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have e3 : ∀ x y z v : ℝ, x * y * (z * ζ' s * v) = ζ' s * (y * z) * x * v := by
    intros; ring
  rw [pairK, ← hs0, A1, A2]
  have e4 : √a * Real.exp (2 * a) * (ζ' s * hyd4 a u
      * (frep (‖y2 a u - y1 a u‖ + s) / frep (2 * a)
        * ((1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a)))
        * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)))
        * Real.exp (Fpq a (tau (R0 a) ‖y1 a u‖) (tau (R0 a) ‖y2 a u - a • e0‖)))
      * (frep (‖y2 a u - y1 a u‖ - s) / frep (2 * a)
        * ((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a)))
        * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)))
        * Real.exp (Fpq a (tau (R0 a) ‖y2 a u‖) (tau (R0 a) ‖y1 a u - a • e0‖))))
      = ζ' s * (Real.exp (2 * a) * hyd4 a u)
        * (√a * (frep (‖y2 a u - y1 a u‖ + s) / frep (2 * a))
          * (frep (‖y2 a u - y1 a u‖ - s) / frep (2 * a)))
        * (((1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a)))
          * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a))))
        * (((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a)))
          * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a))))
        * (Real.exp (Fpq a (tau (R0 a) ‖y1 a u‖)
              (tau (R0 a) ‖y2 a u - a • e0‖))
          * Real.exp (Fpq a (tau (R0 a) ‖y2 a u‖) (tau (R0 a) ‖y1 a u - a • e0‖))) := by
    ring
  rw [e4, B]

/-- Everything needed about the domain for large `a`. -/
structure Big (a d : ℝ) (u : Uc) : Prop where
  ha : 1 ≤ a
  hR : 5 ≤ R0 a
  xi1 : 0 ≤ ‖y2 a u - y1 a u‖ + u.1.1
  xi2 : 0 ≤ ‖y2 a u - y1 a u‖ - u.1.1
  xi3 : 1 + (‖y2 a u - y1 a u‖ + u.1.1) ≤ (5 + 2 / d) * √a
  xi4 : 1 + (‖y2 a u - y1 a u‖ - u.1.1) ≤ (5 + 2 / d) * √a
  r1 : 0 < ‖y1 a u‖
  r2 : 0 < ‖y2 a u - a • e0‖
  r3 : 0 < ‖y1 a u - a • e0‖
  r4 : 0 < ‖y2 a u‖
  p1 : d * a / 2 ≤ 1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a)
  p2 : d * a / 2 ≤ 1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)
  p3 : d * a / 2 ≤ 1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a)
  p4 : d * a / 2 ≤ 1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)
  q1 : |tau (R0 a) ‖y1 a u‖ - tau (R0 a) ‖y2 a u - a • e0‖| < a
  q2 : |tau (R0 a) ‖y2 a u‖ - tau (R0 a) ‖y1 a u - a • e0‖| < a
  E : 2 * a ≤ ‖y1 a u‖ + ‖y2 a u - a • e0‖ + ‖y2 a u‖ + ‖y1 a u - a • e0‖

/-- For large `a` the facts `Big` hold on the whole domain. -/
theorem eventually_big {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) :
    ∀ᶠ a in atTop, ∀ u ∈ box d, Big a d u := by
  filter_upwards [eventually_good hd, eventually_tau hd hd', params d (4 / d ^ 4) hd,
    eventually_ge_atTop (1 : ℝ)] with a hG hT hp ha1 u hu
  obtain ⟨ha, hR5, -, -, -, -, haA⟩ := hp
  have hg := hG u hu
  obtain ⟨hs, -, hn1, hn2, -⟩ := hu
  have hs' := abs_le.1 hs
  have h2 : 1 / d ^ 3 ≤ d * a / 4 := by
    have := mul_le_mul_of_nonneg_left haA hd.le
    have e : d * (4 / d ^ 4) = 4 * (1 / d ^ 3) := by field_simp
    linarith
  have hδ : ‖y2 a u - y1 a u‖ ≤ 2 + 2 * √a / d := by
    rw [norm_y_sub ha.le, Real.sqrt_le_left (by positivity)]
    have h1 : ‖u.2.1 - u.2.2‖ ≤ 2 / d := by
      refine (norm_sub_le _ _).trans ((add_le_add hn1 hn2).trans (le_of_eq ?_))
      ring
    have h3 : u.1.1 ^ 2 ≤ 4 := by nlinarith [hs'.1, hs'.2]
    have h4 : a * ‖u.2.1 - u.2.2‖ ^ 2 ≤ a * (2 / d) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) ha.le
    have h5 : (2 * √a / d) ^ 2 = a * (2 / d) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt ha.le]; ring
    have h6 : 0 ≤ 2 * √a / d := by positivity
    nlinarith
  have hsδ : |u.1.1| ≤ ‖y2 a u - y1 a u‖ := by
    rw [norm_y_sub ha.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hsδ' := abs_le.1 hsδ
  have hsa : 1 ≤ √a := Real.one_le_sqrt.2 ha1
  have hxi : ∀ c : ℝ, c ≤ 2 → 1 + (‖y2 a u - y1 a u‖ + c) ≤ (5 + 2 / d) * √a := by
    intro c hc
    have e : (5 + 2 / d) * √a = 5 * √a + 2 * √a / d := by ring
    rw [e]; linarith
  have q1 := hT _ _ _ _ hg.rp hg.rq
  have q2 := hT _ _ _ _ hg.Rq hg.Rp
  have hda : 0 < d * a := mul_pos hd ha
  obtain ⟨a1, a2, a3, a4⟩ := hg.rp
  obtain ⟨b1, b2, b3, b4⟩ := hg.Rp
  obtain ⟨c1, c2, c3, c4⟩ := hg.Rq
  obtain ⟨d1, d2, d3, d4⟩ := hg.rq
  refine ⟨ha1, hR5, by linarith [hsδ'.1], by linarith [hsδ'.2], hxi _ hs'.2, ?_,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have := hxi (-u.1.1) (by linarith [hs'.1])
  rwa [← sub_eq_add_neg] at this

/-- The first position is continuous. -/
theorem continuous_y1 (a : ℝ) : Continuous (y1 a) := by
  have h : Continuous fun u : Uc => (a * u.1.2 - u.1.1 / 2, √a • u.2.1) := by fun_prop
  exact continuous_emb.comp h

/-- The second position is continuous. -/
theorem continuous_y2 (a : ℝ) : Continuous (y2 a) := by
  have h : Continuous fun u : Uc => (a * u.1.2 + u.1.1 / 2, √a • u.2.2) := by fun_prop
  exact continuous_emb.comp h

/-- `h` depends continuously on its arguments. -/
theorem continuousAt_hex {a : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) {f₁ f₂ f₃ f₄ f₅ : Uc → ℝ}
    {u : Uc} (c₁ : ContinuousAt f₁ u) (c₂ : ContinuousAt f₂ u) (c₃ : ContinuousAt f₃ u)
    (c₄ : ContinuousAt f₄ u) (c₅ : ContinuousAt f₅ u) (p₁ : 0 < f₁ u) (p₂ : 0 < f₂ u)
    (p₃ : 0 < 1 + (f₃ u - f₁ u + a)) (p₄ : 0 < 1 + (f₄ u - f₂ u + a)) (p₅ : 0 ≤ f₅ u)
    (q : |tau (R0 a) (f₁ u) - tau (R0 a) (f₂ u)| < a) :
    ContinuousAt (fun x => hex a (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) u := by
  have h2a : (0 : ℝ) < 1 + 2 * a := by linarith
  have T1 : ContinuousAt (fun x => tau (R0 a) (f₁ x)) u :=
    (tau_deriv hR p₁).1.continuousAt.comp c₁
  have T2 : ContinuousAt (fun x => tau (R0 a) (f₂ x)) u :=
    (tau_deriv hR p₂).1.continuousAt.comp c₂
  have G : ContinuousAt (fun x => Gf a (tau (R0 a) (f₁ x) - tau (R0 a) (f₂ x))) u :=
    ContinuousAt.comp (g := Gf a) (hasDerivAt_Gf ha q).continuousAt (T1.sub T2)
  have F : ContinuousAt (fun x => Fpq a (tau (R0 a) (f₁ x)) (tau (R0 a) (f₂ x))) u := by
    simp only [Fpq_eq]
    exact ((T1.add T2).neg.div_const _).add G
  have f0 : ContinuousAt (fun x => frep (f₅ x)) u :=
    contDiff_frep.continuous.continuousAt.comp c₅
  have L0 : ContinuousAt (fun x => Real.log (frep (f₅ x) / frep (2 * a))) u :=
    (f0.div_const _).log (div_pos (frep_pos p₅) (frep_pos (by linarith))).ne'
  have L1 : ContinuousAt (fun x => Real.log ((1 + (f₃ x - f₁ x + a)) / (1 + 2 * a))) u :=
    (((continuousAt_const.add ((c₃.sub c₁).add continuousAt_const))).div_const _).log
      (div_pos p₃ h2a).ne'
  have L2 : ContinuousAt (fun x => Real.log ((1 + (f₄ x - f₂ x + a)) / (1 + 2 * a))) u :=
    (((continuousAt_const.add ((c₄.sub c₂).add continuousAt_const))).div_const _).log
      (div_pos p₄ h2a).ne'
  exact ((L0.sub L1).sub L2).add F

/-- The integrand is continuous on the domain. -/
theorem continuousAt_pairK {ζ' : ℝ → ℝ} (hζ : Continuous ζ') {a d : ℝ} (hd : 0 < d) {u : Uc}
    (h : Big a d u) : ContinuousAt (pairK ζ' a) u := by
  have ha : 0 < a := lt_of_lt_of_le one_pos h.ha
  have hpos : 0 < d * a / 2 := by positivity
  have c1 := (continuous_y1 a).continuousAt (x := u)
  have c2 := (continuous_y2 a).continuousAt (x := u)
  have cs : ContinuousAt (fun u : Uc => u.1.1) u := by fun_prop
  have n1 := c1.norm
  have n2 := (c2.sub (continuousAt_const (y := a • e0))).norm
  have n3 := (c1.sub (continuousAt_const (y := a • e0))).norm
  have n4 := c2.norm
  have nd := (c2.sub c1).norm
  have H1 : ContinuousAt (hA a) u :=
    continuousAt_hex ha h.hR n1 n2 n3 n4 (nd.add cs) h.r1 h.r2 (lt_of_lt_of_le hpos h.p1)
      (lt_of_lt_of_le hpos h.p2) h.xi1 h.q1
  have H2 : ContinuousAt (hB a) u :=
    continuousAt_hex ha h.hR n4 n3 n2 n1 (nd.sub cs) h.r4 h.r3 (lt_of_lt_of_le hpos h.p3)
      (lt_of_lt_of_le hpos h.p4) h.xi2 h.q2
  have H0 : ContinuousAt (hyd4 a) u := by
    have e : hyd4 a = fun u => (Real.pi ^ 2)⁻¹ * Real.exp (-(‖y1 a u‖
        + ‖y2 a u - a • e0‖ + ‖y2 a u‖ + ‖y1 a u - a • e0‖)) := funext (hyd4_eq a)
    rw [e]
    exact continuousAt_const.mul (((n1.add n2).add n4).add n3).neg.rexp
  have Z : ContinuousAt (fun u : Uc => ζ' u.1.1) u := hζ.continuousAt.comp cs
  exact ((Z.mul H0).mul H1.rexp).mul H2.rexp

/-- `e^F ≤ 1`. -/
theorem exp_F_le {a t₁ t₂ : ℝ} (ha : 0 < a) (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (q : |t₁ - t₂| < a) :
    Real.exp (Fpq a t₁ t₂) ≤ 1 := by
  rw [Real.exp_le_one_iff, Fpq_eq]
  have h3 := Gf_nonpos ha q
  have h4 : -(t₁ + t₂) / (2 * a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- The uniform bound. -/
theorem bound_pairK {ζ' : ℝ → ℝ} {Z d : ℝ} (hd : 0 < d)
    (hZ : ∀ s : ℝ, |s| ≤ 2 → |ζ' s| ≤ Z) : ∃ B : ℝ, ∀ a u, u ∈ box d → Big a d u →
    |√a * Real.exp (2 * a) * pairK ζ' a u| ≤ B := by
  obtain ⟨A, hA0, hAf⟩ := frep_size
  refine ⟨Z * (Real.pi ^ 2)⁻¹ * (6 / d) ^ 4 * (A ^ 4 * (5 + 2 / d)), fun a u hu h => ?_⟩
  have ha1 := h.ha
  have ha : 0 < a := lt_of_lt_of_le one_pos h.ha
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hpos : 0 < d * a / 2 := by positivity
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 (by simp))
  have htau : ∀ r : ℝ, 0 ≤ r → 0 ≤ tau (R0 a) r := by
    intro r hr
    obtain ⟨Aτ, hAτ⟩ := tau_size
    exact (hAτ (R0 a) r h.hR hr).1
  -- `f`
  have hf2 : A⁻¹ * √a ≤ frep (2 * a) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (inv_nonneg.2 hA0.le))
      (hAf (2 * a) (by linarith)).1
  have hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ frep x / frep (2 * a) ∧
      frep x / frep (2 * a) ≤ A ^ 2 * √(1 + x) / √a := by
    intro x hx
    have h2 := frep_pos (show (0 : ℝ) ≤ 2 * a by linarith)
    refine ⟨(div_pos (frep_pos hx) h2).le, ?_⟩
    have h3 := div_le_div₀ (by positivity) (hAf x hx).2.1
      (mul_pos (inv_pos.2 hA0) hsa) hf2
    refine h3.trans (le_of_eq ?_)
    field_simp
  have F : √a * (frep (‖y2 a u - y1 a u‖ + u.1.1) / frep (2 * a))
      * (frep (‖y2 a u - y1 a u‖ - u.1.1) / frep (2 * a)) ≤ A ^ 4 * (5 + 2 / d) := by
    obtain ⟨g0, g1⟩ := hf _ h.xi1
    obtain ⟨k0, k1⟩ := hf _ h.xi2
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left g1 hsa.le) k1 k0
      (mul_nonneg hsa.le (div_nonneg (by positivity) hsa.le))
    refine h1.trans ?_
    have h2 : √(1 + (‖y2 a u - y1 a u‖ + u.1.1)) * √(1 + (‖y2 a u - y1 a u‖ - u.1.1))
        ≤ (5 + 2 / d) * √a := by
      have s1 := Real.sqrt_le_sqrt h.xi3
      have s2 := Real.sqrt_le_sqrt h.xi4
      refine (mul_le_mul s1 s2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      exact Real.mul_self_sqrt (by positivity)
    have h3 : √a * (A ^ 2 * √(1 + (‖y2 a u - y1 a u‖ + u.1.1)) / √a)
        * (A ^ 2 * √(1 + (‖y2 a u - y1 a u‖ - u.1.1)) / √a)
        = A ^ 4 * (√(1 + (‖y2 a u - y1 a u‖ + u.1.1))
          * √(1 + (‖y2 a u - y1 a u‖ - u.1.1))) / √a := by
      field_simp
    rw [h3, div_le_iff₀ hsa, mul_assoc (A ^ 4)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have F0 : 0 ≤ √a * (frep (‖y2 a u - y1 a u‖ + u.1.1) / frep (2 * a))
      * (frep (‖y2 a u - y1 a u‖ - u.1.1) / frep (2 * a)) :=
    mul_nonneg (mul_nonneg hsa.le (hf _ h.xi1).1) (hf _ h.xi2).1
  -- the fractions
  have Q : ∀ x : ℝ, d * a / 2 ≤ x → 0 ≤ (1 + 2 * a) / x ∧ (1 + 2 * a) / x ≤ 6 / d := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hpos hx
    refine ⟨div_nonneg (by linarith) hx0.le, ?_⟩
    rw [div_le_iff₀ hx0]
    have h1 : 6 / d * (d * a / 2) = 3 * a := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 6 / d by positivity)
    linarith
  have Q' : (1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a))
      * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)))
      * ((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a))
      * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)))) ≤ (6 / d) ^ 4 := by
    have h6 : (0 : ℝ) ≤ 6 / d := by positivity
    have e : (6 / d) ^ 4 = 6 / d * (6 / d) * (6 / d * (6 / d)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul (Q _ h.p1).2 (Q _ h.p2).2 (Q _ h.p2).1 h6)
      (mul_le_mul (Q _ h.p3).2 (Q _ h.p4).2 (Q _ h.p4).1 h6)
      (mul_nonneg (Q _ h.p3).1 (Q _ h.p4).1) (mul_nonneg h6 h6)
  have Q0 : 0 ≤ (1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a))
      * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)))
      * ((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a))
      * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)))) :=
    mul_nonneg (mul_nonneg (Q _ h.p1).1 (Q _ h.p2).1) (mul_nonneg (Q _ h.p3).1 (Q _ h.p4).1)
  have W : Real.exp (2 * a) * hyd4 a u ≤ (Real.pi ^ 2)⁻¹ := by
    rw [hyd4_eq, mul_left_comm, ← Real.exp_add]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    linarith [h.E]
  have W0 : 0 ≤ Real.exp (2 * a) * hyd4 a u := by
    rw [hyd4_eq]; positivity
  have G1 := exp_F_le ha (htau _ h.r1.le) (htau _ h.r2.le) h.q1
  have G2 := exp_F_le ha (htau _ h.r4.le) (htau _ h.r3.le) h.q2
  have key : √a * Real.exp (2 * a) * pairK ζ' a u
      = ζ' u.1.1 * ((Real.exp (2 * a) * hyd4 a u)
        * ((1 + 2 * a) / (1 + (‖y1 a u - a • e0‖ - ‖y1 a u‖ + a))
          * ((1 + 2 * a) / (1 + (‖y2 a u‖ - ‖y2 a u - a • e0‖ + a)))
          * ((1 + 2 * a) / (1 + (‖y2 a u - a • e0‖ - ‖y2 a u‖ + a))
          * ((1 + 2 * a) / (1 + (‖y1 a u‖ - ‖y1 a u - a • e0‖ + a)))))
        * (√a * (frep (‖y2 a u - y1 a u‖ + u.1.1) / frep (2 * a))
          * (frep (‖y2 a u - y1 a u‖ - u.1.1) / frep (2 * a)))
        * (Real.exp (Fpq a (tau (R0 a) ‖y1 a u‖) (tau (R0 a) ‖y2 a u - a • e0‖))
          * Real.exp (Fpq a (tau (R0 a) ‖y2 a u‖) (tau (R0 a) ‖y1 a u - a • e0‖)))) := by
    have A1 := exp_hex (rp := ‖y1 a u‖) (rq := ‖y2 a u - a • e0‖) (Rp := ‖y1 a u - a • e0‖)
      (Rq := ‖y2 a u‖) ha.le h.xi1 (lt_of_lt_of_le hpos h.p1) (lt_of_lt_of_le hpos h.p2)
    have A2 := exp_hex (rp := ‖y2 a u‖) (rq := ‖y1 a u - a • e0‖) (Rp := ‖y2 a u - a • e0‖)
      (Rq := ‖y1 a u‖) ha.le h.xi2 (lt_of_lt_of_le hpos h.p3) (lt_of_lt_of_le hpos h.p4)
    rw [pairK, hA, hB, A1, A2]
    ring
  rw [key, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg W0 Q0) F0)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
  have h1 := mul_le_mul (mul_le_mul (mul_le_mul W Q' Q0 (by positivity)) F F0 (by positivity))
    (mul_le_mul G1 G2 (Real.exp_pos _).le zero_le_one)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
  refine (mul_le_mul (hZ _ hu.1) h1 (mul_nonneg (mul_nonneg (mul_nonneg W0 Q0) F0)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hZ0).trans (le_of_eq ?_)
  ring

/-- The two-electron integral in the new coordinates has the expected limit. -/
theorem tendsto_box_integral {ζ' : ℝ → ℝ} (hζ : Continuous ζ') {d : ℝ} (hd : 0 < d)
    (hd' : d < 1 / 4) :
    Tendsto (fun a => √a * Real.exp (2 * a) * ∫ u, (box d).indicator (pairK ζ' a) u) atTop
      (𝓝 (∫ u, (box d).indicator (Llim ζ') u)) := by
  have hbox : MeasurableSet (box d) := isCompact_box.isClosed.measurableSet
  obtain ⟨Z, hZ⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hζ.continuousOn
  obtain ⟨B, hB⟩ := bound_pairK (ζ' := ζ') (Z := Z) hd (fun s hs => by
    rw [← Real.norm_eq_abs]; exact hZ s (abs_le.1 hs))
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
    (F := fun a u => (box d).indicator (fun u => √a * Real.exp (2 * a) * pairK ζ' a u) u)
    (f := fun u => (box d).indicator (Llim ζ') u)
    ((box d).indicator fun _ => B) ?_ ?_ ?_ ?_
  · refine h.congr' (Eventually.of_forall fun a => ?_)
    refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans
      (integral_const_mul _ _)
    by_cases hu : u ∈ box d
    · simp only [Set.indicator_of_mem hu]
    · simp only [Set.indicator_of_notMem hu, mul_zero]
  · filter_upwards [eventually_big hd hd'] with a ha
    rw [aestronglyMeasurable_indicator_iff hbox]
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) hbox
    exact (continuousAt_const.mul (continuousAt_pairK hζ hd (ha u hu))).continuousWithinAt
  · filter_upwards [eventually_big hd hd'] with a ha
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ box d
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Real.norm_eq_abs]
      exact hB a u hu (ha u hu)
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, norm_zero]
  · rw [integrable_indicator_iff hbox]
    exact continuousOn_const.integrableOn_compact isCompact_box
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ box d
    · simp only [Set.indicator_of_mem hu]
      exact tendsto_pairK hd hd' hu
    · simp only [Set.indicator_of_notMem hu]
      exact tendsto_const_nhds

end Results.Exchange.Integral

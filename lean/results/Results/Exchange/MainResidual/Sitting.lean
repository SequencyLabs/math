import Results.Exchange.MainResidual.One

/-! The one-electron residual of an electron near its nucleus (`r ≤ 2R₀`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-- The radius of the smoothed position. -/
def rad (a : ℝ) (c y : E3) : ℝ := sig (‖y - c‖ / R0 a - 1) * ‖y - c‖

/-- The part of `Hone` that depends on the smoothed position, with `|y* - c| = rad`. -/
def Sone (c c' : E3) (a : ℝ) (z : E3) (y : E3) : ℝ :=
  gE (a⁻¹ • (c' - c)) (z - star a c y)
    + -Real.log (1 + (‖star a c y - c'‖ - rad a c y + a))

/-- `|y* - c| = rad`. -/
theorem norm_star_sub (a : ℝ) (c y : E3) : ‖star a c y - c‖ = rad a c y := by
  unfold star rad
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sig_bounds _).1]

/-- `Hone` splits into the two parts. -/
theorem Hone_split (c c' : E3) (a : ℝ) (z : E3) (t : ℝ) :
    Hone c c' a z t = fun y => Sone c c' a z y + Fpq a (tau (R0 a) ‖y - c‖) t := by
  funext y
  unfold Hone Sone xij
  rw [norm_star_sub, sub_eq_add_neg (gE (a⁻¹ • (c' - c)) (z - star a c y))]

/-- The jets of `r`, of `σ(r/R₀ - 1)` along a unit line. -/
theorem jet_beta {c y v : E3} {a : ℝ} (hR : 15 ≤ R0 a) (hy : y ≠ c) (hv : ‖v‖ = 1) :
    ∃ r1 r2 b1 b2 : ℝ,
      Jet (fun s : ℝ => ‖(y - c) + s • v‖) r1 r2 ∧
      Jet (fun s : ℝ => sig (‖(y - c) + s • v‖ / R0 a - 1)) b1 b2 ∧
      |r1| ≤ 1 ∧ |r2| ≤ 1 / ‖y - c‖ ∧
      (‖y - c‖ ≤ R0 a → sig (‖y - c‖ / R0 a - 1) = 0 ∧ b1 = 0 ∧ b2 = 0) ∧
      |b1| ≤ 2 / R0 a ∧ (R0 a < ‖y - c‖ → |b2| ≤ 17 / R0 a ^ 2) := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hR0 : 0 < R0 a := by linarith
  have h0 : (y - c) + (0 : ℝ) • v = y - c := by rw [zero_smul, add_zero]
  have jr := (Jet.line (y - c) v).norm (by simpa only [h0] using sub_ne_zero.2 hy)
  have jb := norm_jet_bound (w := y - c) (a1 := v) (a2 := (0 : E3)) (b1 := 1) (b2 := 0) hr le_rfl
    hv.le norm_zero.le
  simp only [h0] at jr
  rw [one_pow, add_zero] at jb
  set r1 := ⟪y - c, v⟫_ℝ / ‖y - c‖ with hr1
  set r2 := (‖v‖ ^ 2 + ⟪y - c, (0 : E3)⟫_ℝ) / ‖y - c‖ - ⟪y - c, v⟫_ℝ ^ 2 / ‖y - c‖ ^ 3 with hr2
  have hlin : ∀ t : ℝ, HasDerivAt (fun x => x / R0 a - 1) (1 / R0 a) t := fun t =>
    ((hasDerivAt_id t).div_const (R0 a)).sub_const 1
  have j := jr.comp (f := fun x => sig (x / R0 a - 1))
    (f1 := fun x => sig1 (x / R0 a - 1) / R0 a) (f2 := sig2 (‖y - c‖ / R0 a - 1) / R0 a ^ 2)
    (Eventually.of_forall fun t => by
      refine (HasDerivAt.comp (h := fun x => x / R0 a - 1) t (hasDerivAt_sig _)
        (hlin t)).congr_deriv ?_
      ring)
    (by
      simp only [h0]
      refine ((HasDerivAt.comp (h := fun x => x / R0 a - 1) ‖y - c‖ (hasDerivAt_sig1 _)
        (hlin _)).div_const (R0 a)).congr_deriv ?_
      field_simp)
  simp only [h0] at j
  have low : ‖y - c‖ ≤ R0 a → ‖y - c‖ / R0 a - 1 ≤ 0 := fun h => by
    rw [sub_nonpos, div_le_one hR0]; exact h
  obtain ⟨_, _, s1, s2⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
  refine ⟨r1, r2, _, _, jr, j, jb.1, jb.2, fun h => ?_, ?_, fun h => ?_⟩
  · obtain ⟨z0, z1, z2⟩ := sig_low (low h)
    refine ⟨z0, ?_, ?_⟩
    · rw [z1]; ring
    · rw [z1, z2]; ring
  · rw [abs_mul, abs_div, abs_of_pos hR0]
    calc |sig1 (‖y - c‖ / R0 a - 1)| / R0 a * |r1| ≤ 2 / R0 a * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right s1 hR0.le) jb.1 (abs_nonneg _) (by positivity)
      _ = 2 / R0 a := mul_one _
  · have e1 : |sig2 (‖y - c‖ / R0 a - 1) / R0 a ^ 2 * r1 ^ 2| ≤ 15 / R0 a ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hR0 2), abs_pow]
      calc |sig2 (‖y - c‖ / R0 a - 1)| / R0 a ^ 2 * |r1| ^ 2 ≤ 15 / R0 a ^ 2 * 1 ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right s2 (by positivity))
              (pow_le_pow_left₀ (abs_nonneg _) jb.1 2) (by positivity) (by positivity)
        _ = 15 / R0 a ^ 2 := by ring
    have e2 : |sig1 (‖y - c‖ / R0 a - 1) / R0 a * r2| ≤ 2 / R0 a ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hR0]
      have : |r2| ≤ 1 / R0 a := jb.2.trans (one_div_le_one_div_of_le hR0 h.le)
      calc |sig1 (‖y - c‖ / R0 a - 1)| / R0 a * |r2| ≤ 2 / R0 a * (1 / R0 a) :=
            mul_le_mul (div_le_div_of_nonneg_right s1 hR0.le) this (abs_nonneg _) (by positivity)
        _ = 2 / R0 a ^ 2 := by ring
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    ring

/-- The jets of `y* - c` and of `rad` along a unit line, for `r ≤ 2R₀`. -/
theorem jet_star {c y v : E3} {a : ℝ} (hR : 15 ≤ R0 a) (hy : y ≠ c) (h2 : ‖y - c‖ ≤ 2 * R0 a)
    (hv : ‖v‖ = 1) :
    ∃ s1 s2 : E3, ∃ p1 p2 : ℝ,
      Jet (fun s : ℝ => star a c (y + s • v) - c) s1 s2 ∧
      Jet (fun s : ℝ => rad a c (y + s • v)) p1 p2 ∧
      ‖s1‖ ≤ 5 ∧ ‖s2‖ ≤ 3 ∧ |p1| ≤ 5 ∧ |p2| ≤ 3 ∧
      (‖y - c‖ ≤ R0 a → s1 = 0 ∧ s2 = 0 ∧ p1 = 0 ∧ p2 = 0) := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hR0 : 0 < R0 a := by linarith
  have h0 : (y - c) + (0 : ℝ) • v = y - c := by rw [zero_smul, add_zero]
  obtain ⟨r1, r2, b1, b2, jr, jb, hr1, hr2, hlow, hb1, hb2⟩ := jet_beta (a := a) hR hy hv
  have js := jb.smul (Jet.line (y - c) v)
  have jp := jb.mul jr
  simp only [h0, smul_zero, zero_add] at js jp
  set β := sig (‖y - c‖ / R0 a - 1) with hβ
  have es : (fun s : ℝ => star a c (y + s • v) - c)
      = fun s : ℝ => sig (‖(y - c) + s • v‖ / R0 a - 1) • ((y - c) + s • v) := by
    funext s
    unfold star
    rw [add_sub_cancel_left, show y + s • v - c = y - c + s • v by abel]
  have ep : (fun s : ℝ => rad a c (y + s • v))
      = fun s : ℝ => sig (‖(y - c) + s • v‖ / R0 a - 1) * ‖(y - c) + s • v‖ := by
    funext s
    unfold rad
    rw [show y + s • v - c = y - c + s • v by abel]
  rw [← es] at js
  rw [← ep] at jp
  refine ⟨_, _, _, _, js, jp, ?_⟩
  have hzero : ‖y - c‖ ≤ R0 a → β • v + b1 • (y - c) = 0 ∧
      (2 : ℝ) • b1 • v + b2 • (y - c) = 0 ∧ β * r1 + b1 * ‖y - c‖ = 0 ∧
      β * r2 + 2 * (b1 * r1) + b2 * ‖y - c‖ = 0 := by
    intro h
    obtain ⟨z0, z1, z2⟩ := hlow h
    simp [z0, z1, z2]
  obtain ⟨b0, b0', _, _⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
  rw [← hβ] at b0 b0'
  have hR1 : 38 / R0 a ≤ 3 := by rw [div_le_iff₀ hR0]; linarith
  have key : ‖β • v + b1 • (y - c)‖ ≤ 5 ∧ ‖(2 : ℝ) • b1 • v + b2 • (y - c)‖ ≤ 3 ∧
      |β * r1 + b1 * ‖y - c‖| ≤ 5 ∧ |β * r2 + 2 * (b1 * r1) + b2 * ‖y - c‖| ≤ 3 := by
    rcases le_or_gt ‖y - c‖ (R0 a) with h | h
    · obtain ⟨q1, q2, q3, q4⟩ := hzero h
      rw [q1, q2, q3, q4]
      norm_num
    have hb2' := hb2 h
    have m1 : |b1| * ‖y - c‖ ≤ 4 := by
      refine (mul_le_mul hb1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have m2 : |b2| * ‖y - c‖ ≤ 34 / R0 a := by
      refine (mul_le_mul hb2' h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have m3 : |b1| ≤ 2 / R0 a := hb1
    have e4 : 2 * (2 / R0 a) + 34 / R0 a = 38 / R0 a := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hv, mul_one, Real.norm_of_nonneg b0, Real.norm_eq_abs]
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, hv, mul_one, Real.norm_two, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_norm]
      have : β * |r1| ≤ 1 * 1 := mul_le_mul b0' hr1 (abs_nonneg _) zero_le_one
      linarith
    · have n1 : |β * r2| ≤ 1 / R0 a := by
        rw [abs_mul, abs_of_nonneg b0]
        have : |r2| ≤ 1 / R0 a := hr2.trans (one_div_le_one_div_of_le hR0 h.le)
        exact (mul_le_mul b0' this (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      have n2 : |2 * (b1 * r1)| ≤ 4 / R0 a := by
        rw [abs_mul, abs_mul, abs_two]
        have : |b1| * |r1| ≤ 2 / R0 a * 1 := mul_le_mul m3 hr1 (abs_nonneg _) (by positivity)
        have e : (4 : ℝ) / R0 a = 2 * (2 / R0 a * 1) := by ring
        rw [e]; linarith
      have n3 : |b2 * ‖y - c‖| ≤ 34 / R0 a := by rw [abs_mul, abs_norm]; exact m2
      have e : 1 / R0 a + 4 / R0 a + 34 / R0 a ≤ 3 := by
        rw [← add_div, ← add_div, div_le_iff₀ hR0]; linarith
      exact (abs_add_three _ _ _).trans ((add_le_add (add_le_add n1 n2) n3).trans e)
  exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, hzero⟩

/-- `Sone` is `C²` near the nucleus when the other electron is far. -/
theorem contDiffAt_Sone {c c' y z : E3} {a L : ℝ} (ha : 0 < a) (hR : 15 ≤ R0 a)
    (hc : ‖c - c'‖ = a) (haR : 16 * R0 a ≤ a) (hy : y ≠ c) (h2 : ‖y - c‖ ≤ 2 * R0 a)
    (hL : 1 ≤ L) (hz1 : L + 2 * R0 a ≤ ‖z - c‖) :
    ContDiffAt ℝ 2 (Sone c c' a z) y := by
  have hρ : rad a c y ≤ 2 * R0 a := by
    obtain ⟨b0, b1, _, _⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
    exact (mul_le_of_le_one_left (norm_nonneg _) b1).trans h2
  have hsc : ‖star a c y - c‖ ≤ 2 * R0 a := by rw [norm_star_sub]; exact hρ
  have hd : z - star a c y ≠ 0 := by
    have h := norm_sub_norm_le (z - c) (star a c y - c)
    rw [sub_sub_sub_cancel_right] at h
    exact norm_pos_iff.1 (by linarith)
  have hc' : star a c y - c' ≠ 0 := by
    have h := norm_sub_norm_le (c - c') (c - star a c y)
    rw [sub_sub_sub_cancel_left, hc, norm_sub_rev c] at h
    exact norm_pos_iff.1 (by linarith)
  have he : ‖a⁻¹ • (c' - c)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_sub_rev, hc, inv_mul_cancel₀ ha.ne']
  have hn : ContDiffAt ℝ 2 (fun w : E3 => ‖w - c‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)
  have hs : ContDiffAt ℝ 2 (fun w : E3 => sig (‖w - c‖ / R0 a - 1)) y :=
    contDiff_sig.contDiffAt.comp y ((hn.div_const _).sub contDiffAt_const)
  have hσ : ContDiffAt ℝ 2 (star a c) y :=
    contDiffAt_const.add (hs.smul (contDiffAt_id.sub contDiffAt_const))
  have hρc : ContDiffAt ℝ 2 (rad a c) y := hs.mul hn
  have g1 := (gE_facts he hd).1
  have g2 : ContDiffAt ℝ 2 (fun w => gE (a⁻¹ • (c' - c)) (z - star a c w)) y :=
    g1.comp (f := fun w => z - star a c w) y (contDiffAt_const.sub hσ)
  have hu : ContDiffAt ℝ 2 (fun w => ‖star a c w - c'‖ - rad a c w + a) y :=
    (((hσ.sub contDiffAt_const).norm ℝ hc').sub hρc).add contDiffAt_const
  have hp : 0 < 1 + (‖star a c y - c'‖ - rad a c y + a) := by
    have := norm_nonneg (star a c y - c')
    linarith
  exact g2.add ((contDiffAt_const.add hu).log hp.ne').neg

/-- Sizes of the first two derivatives of `Sone` along a unit line. -/
theorem jet_Sone {c c' y z v : E3} {a L : ℝ} (hR : 15 ≤ R0 a) (hc : ‖c - c'‖ = a)
    (haR : 16 * R0 a ≤ a) (hy : y ≠ c) (h2 : ‖y - c‖ ≤ 2 * R0 a) (hL : 1 ≤ L) (hLa : L ≤ a)
    (hz1 : L + 2 * R0 a ≤ ‖z - c‖) (hz2 : L + 4 * R0 a ≤ ‖z - c‖ + ⟪z - c, a⁻¹ • (c' - c)⟫_ℝ)
    (hv : ‖v‖ = 1) :
    ∃ a1 a2 : ℝ, Jet (fun s : ℝ => Sone c c' a z (y + s • v)) a1 a2 ∧
      |a1| ≤ (if ‖y - c‖ ≤ R0 a then 0 else 20 / L) ∧
      |a2| ≤ (if ‖y - c‖ ≤ R0 a then 0 else 340 / L) := by
  have hR0 : 0 < R0 a := by linarith
  have ha : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  set e := a⁻¹ • (c' - c) with he_def
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_sub_rev, hc, inv_mul_cancel₀ ha.ne']
  obtain ⟨s1, s2, p1, p2, js, jp, hs1, hs2, hp1, hp2, hzero⟩ := jet_star (a := a) hR hy h2 hv
  have h0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  have hρ0 : 0 ≤ rad a c y := by
    rw [← norm_star_sub]; exact norm_nonneg _
  have hρ : rad a c y ≤ 2 * R0 a := by
    obtain ⟨b0, b1, _, _⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
    exact (mul_le_of_le_one_left (norm_nonneg _) b1).trans h2
  have hsc : ‖star a c y - c‖ = rad a c y := norm_star_sub _ _ _
  set w := star a c y - c with hw
  -- the difference to the other electron
  set d := z - star a c y with hd_def
  have hdw : d = (z - c) - w := by rw [hd_def, hw]; abel
  have hdL : L ≤ ‖d‖ := by
    have h := norm_sub_norm_le (z - c) w
    rw [← hdw] at h
    linarith
  have hd0 : d ≠ 0 := norm_pos_iff.1 (hL0.trans_le hdL)
  have hXL : L ≤ ‖d‖ + ⟪d, e⟫_ℝ := by
    have h := norm_sub_norm_le (z - c) w
    rw [← hdw] at h
    have h' := (abs_le.1 (abs_real_inner_le_norm w e)).2
    rw [he, mul_one] at h'
    have : ⟪d, e⟫_ℝ = ⟪z - c, e⟫_ℝ - ⟪w, e⟫_ℝ := by rw [hdw, inner_sub_left]
    linarith
  have hX0 : 0 ≤ ‖d‖ + ⟪d, e⟫_ℝ := hL0.le.trans hXL
  -- its jet
  have jd := (Jet.const (z - c)).sub js
  have ed : (fun s : ℝ => z - c - (star a c (y + s • v) - c))
      = fun s : ℝ => z - star a c (y + s • v) := by funext s; abel
  rw [ed, zero_sub, zero_sub] at jd
  have hd0' : z - star a c (y + (0 : ℝ) • v) = d := by rw [h0]
  have jn := jd.norm (by rw [hd0']; exact hd0)
  simp only [hd0'] at jn
  obtain ⟨n1, n2⟩ := norm_jet_bound (w := d) (a1 := -s1) (a2 := -s2) (b1 := 5) (b2 := 3) hL0 hdL
    (by rw [norm_neg]; exact hs1) (by rw [norm_neg]; exact hs2)
  have ji := jd.inner (Jet.const e)
  simp only [hd0', inner_zero_right, mul_zero, zero_add, add_zero] at ji
  have jX := jn.add ji
  set N1 := ⟪d, -s1⟫_ℝ / ‖d‖ with hN1
  set N2 := (‖-s1‖ ^ 2 + ⟪d, -s2⟫_ℝ) / ‖d‖ - ⟪d, -s1⟫_ℝ ^ 2 / ‖d‖ ^ 3 with hN2
  have hie : ∀ u : E3, |⟪-u, e⟫_ℝ| ≤ ‖u‖ := fun u => by
    have := abs_real_inner_le_norm (-u) e
    rwa [he, mul_one, norm_neg] at this
  have x1 : |N1 + ⟪-s1, e⟫_ℝ| ≤ 10 :=
    (abs_add_le _ _).trans (by linarith [(hie s1).trans hs1])
  have x2 : |N2 + ⟪-s2, e⟫_ℝ| ≤ 31 := by
    have : (5 : ℝ) ^ 2 / L ≤ 25 := by
      rw [div_le_iff₀ hL0]; nlinarith
    exact (abs_add_le _ _).trans (by linarith [(hie s2).trans hs2])
  have hlog := hasDerivAt_logf hX0
  have jg := jX.comp (f := fun t => Real.log (frep t)) (f1 := L1) (f2 := L2 (‖d‖ + ⟪d, e⟫_ℝ))
    (by simpa only [h0, ← hd_def] using hlog.1) (by simpa only [h0, ← hd_def] using hlog.2)
  simp only [h0, ← hd_def] at jg
  -- the attraction
  have jA0 := js.sub (Jet.const (c' - c))
  have eA : (fun s : ℝ => star a c (y + s • v) - c - (c' - c))
      = fun s : ℝ => star a c (y + s • v) - c' := by funext s; abel
  rw [eA, sub_zero, sub_zero] at jA0
  have hA0 : star a c (y + (0 : ℝ) • v) - c' = star a c y - c' := by rw [h0]
  have hfar : a - 2 * R0 a ≤ ‖star a c y - c'‖ := by
    have h := norm_sub_norm_le (c - c') (c - star a c y)
    rw [sub_sub_sub_cancel_left, hc, norm_sub_rev c, ← hw] at h
    linarith
  have haR2 : a / 2 ≤ ‖star a c y - c'‖ := by linarith
  have jA := jA0.norm (by rw [hA0]; exact norm_pos_iff.1 (by linarith))
  simp only [hA0] at jA
  obtain ⟨m1, m2⟩ := norm_jet_bound (w := star a c y - c') (a1 := s1) (a2 := s2) (b1 := 5) (b2 := 3)
    (by linarith : 0 < a / 2) haR2 hs1 hs2
  set A1 := ⟪star a c y - c', s1⟫_ℝ / ‖star a c y - c'‖ with hA1
  set A2 := (‖s1‖ ^ 2 + ⟪star a c y - c', s2⟫_ℝ) / ‖star a c y - c'‖
    - ⟪star a c y - c', s1⟫_ℝ ^ 2 / ‖star a c y - c'‖ ^ 3 with hA2
  have m2' : |A2| ≤ 4 := by
    have : (5 : ℝ) ^ 2 / (a / 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have ju := (jA.sub jp).add (Jet.const a)
  simp only [add_zero] at ju
  have u1 : |A1 - p1| ≤ 10 := (abs_sub _ _).trans (by linarith)
  have u2 : |A2 - p2| ≤ 7 := (abs_sub _ _).trans (by linarith)
  set u := ‖star a c y - c'‖ - rad a c y + a with hu
  have hua : a ≤ u := by linarith
  have hu0 : ‖star a c (y + (0 : ℝ) • v) - c'‖ - rad a c (y + (0 : ℝ) • v) + a = u := by rw [h0]
  have hup : 0 < 1 + u := by linarith
  have d1 : ∀ t : ℝ, 0 < 1 + t → HasDerivAt (fun t => Real.log (1 + t)) (1 + t)⁻¹ t :=
    fun t ht => by
    have := ((hasDerivAt_id t).const_add 1).log ht.ne'
    simpa [one_div] using this
  have d2 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + u) ^ 2) u := by
    exact ((hasDerivAt_id u).const_add 1).inv hup.ne'
  have jl := ju.comp (f := fun t => Real.log (1 + t)) (f1 := fun t => (1 + t)⁻¹)
    (f2 := -1 / (1 + u) ^ 2)
    (by
      simp only [hu0]
      filter_upwards [eventually_gt_nhds (show -1 < u by linarith)] with t ht
      exact d1 t (by linarith))
    (by simpa only [hu0] using d2)
  simp only [hu0] at jl
  have jS := jg.sub jl
  refine ⟨_, _, jS, ?_⟩
  split_ifs with hr
  · obtain ⟨z1, z2, z3, z4⟩ := hzero hr
    have q1 : N1 = 0 := by rw [hN1, z1]; simp
    have q2 : N2 = 0 := by rw [hN2, z1, z2]; simp
    have q3 : A1 = 0 := by rw [hA1, z1]; simp
    have q4 : A2 = 0 := by rw [hA2, z1, z2]; simp
    rw [q1, q2, q3, q4, z1, z2, z3, z4]
    simp
  obtain ⟨l0, l1, l2⟩ := L_bounds hL hXL
  have hinv : (1 + u)⁻¹ ≤ 1 / L := by
    rw [one_div]; exact inv_anti₀ hL0 (by linarith)
  have hinv0 : 0 ≤ (1 + u)⁻¹ := inv_nonneg.2 hup.le
  set X1 := N1 + ⟪-s1, e⟫_ℝ with hX1
  set X2 := N2 + ⟪-s2, e⟫_ℝ with hX2
  set l := ‖d‖ + ⟪d, e⟫_ℝ with hl
  have hL2 : 1 / L ^ 2 ≤ 1 / L :=
    one_div_le_one_div_of_le hL0 (by nlinarith)
  have g1 : |L1 l * X1| ≤ 10 / L := by
    rw [abs_mul, abs_of_nonneg l0]
    refine (mul_le_mul l1 x1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have g2 : |L2 l * X1 ^ 2 + L1 l * X2| ≤ 231 / L := by
    have t1 : |L2 l * X1 ^ 2| ≤ 200 / L := by
      rw [abs_mul, abs_pow]
      refine (mul_le_mul l2 (pow_le_pow_left₀ (abs_nonneg _) x1 2) (by positivity)
        (by positivity)).trans ?_
      have e : 2 / L ^ 2 * 10 ^ 2 = 200 * (1 / L ^ 2) := by ring
      have e' : 200 / L = 200 * (1 / L) := by ring
      rw [e, e']; linarith
    have t2 : |L1 l * X2| ≤ 31 / L := by
      rw [abs_mul, abs_of_nonneg l0]
      refine (mul_le_mul l1 x2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  have a1b : |(1 + u)⁻¹ * (A1 - p1)| ≤ 10 / L := by
    rw [abs_mul, abs_of_nonneg hinv0]
    refine (mul_le_mul hinv u1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have a2b : |-1 / (1 + u) ^ 2 * (A1 - p1) ^ 2 + (1 + u)⁻¹ * (A2 - p2)| ≤ 107 / L := by
    have t1 : |-1 / (1 + u) ^ 2 * (A1 - p1) ^ 2| ≤ 100 / L := by
      have e : -1 / (1 + u) ^ 2 = -((1 + u)⁻¹ ^ 2) := by
        rw [inv_pow, neg_div, one_div]
      rw [e, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_pow]
      refine (mul_le_mul (pow_le_pow_left₀ hinv0 hinv 2)
        (pow_le_pow_left₀ (abs_nonneg _) u1 2) (by positivity) (by positivity)).trans ?_
      have e1 : (1 / L) ^ 2 * 10 ^ 2 = 100 * (1 / L ^ 2) := by ring
      have e2 : 100 / L = 100 * (1 / L) := by ring
      rw [e1, e2]; linarith
    have t2 : |(1 + u)⁻¹ * (A2 - p2)| ≤ 7 / L := by
      rw [abs_mul, abs_of_nonneg hinv0]
      refine (mul_le_mul hinv u2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  constructor
  · refine (abs_sub _ _).trans ((add_le_add g1 a1b).trans (le_of_eq ?_))
    ring
  · refine (abs_sub _ _).trans ((add_le_add g2 a2b).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hL0.le

/-- The residual of an electron near its nucleus. -/
theorem sitting {c c' y z : E3} {a t L : ℝ} (hR : 15 ≤ R0 a) (hc : ‖c - c'‖ = a)
    (haR : 16 * R0 a ≤ a) (hy : y ≠ c) (h2 : ‖y - c‖ ≤ 2 * R0 a) (hL : 1 ≤ L) (hLa : L ≤ a)
    (hz1 : L + 2 * R0 a ≤ ‖z - c‖) (hz2 : L + 4 * R0 a ≤ ‖z - c‖ + ⟪z - c, a⁻¹ • (c' - c)⟫_ℝ)
    (hq : |tau (R0 a) ‖y - c‖ - t| ≤ a - L / 3) :
    |L3 c (Hone c c' a z t) y| ≤ 10000 * (wR (R0 a) ‖y - c‖ + cR (R0 a)) / L := by
  have ha : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hR5 : 5 ≤ R0 a := by linarith
  have hQ : 0 < L / 3 := by linarith
  have hS := contDiffAt_Sone (c' := c') ha hR hc haR hy h2 hL hz1
  obtain ⟨f1, f2, f3⟩ := F_facts (c := c) (y := y) (t := t) ha hR5 hy hQ hq
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  obtain ⟨gS, lS⟩ := grad_lap_bound hS
    (B1 := if ‖y - c‖ ≤ R0 a then 0 else 20 / L)
    (B2 := if ‖y - c‖ ≤ R0 a then 0 else 340 / L)
    (fun v hv => jet_Sone hR hc haR hy h2 hL hLa hz1 hz2 hv)
  set F := fun w => Fpq a (tau (R0 a) ‖w - c‖) t with hF
  set S := Sone c c' a z with hSd
  have hsplit : L3 c (Hone c c' a z t) y = L3 c S y + L3 c F y
      - ⟪gradient S y, gradient F y⟫_ℝ := by
    rw [Hone_split]; exact L3_add hS f1
  set w := wR (R0 a) ‖y - c‖ with hw
  obtain ⟨w0, w1, wone⟩ := wR_bounds (R0 a) ‖y - c‖
  rw [← hw] at w0 w1 wone
  have c0' : 0 ≤ cR (R0 a) := (cR_bounds hR5).1.le
  have c1' : cR (R0 a) ≤ 1 := by
    refine (cR_bounds hR5).2.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h5 : (8 : ℝ) ≤ Real.exp 5 := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num)
      linarith
    exact h5.trans (Real.exp_le_exp.2 hR5)
  set τ := tau (R0 a) ‖y - c‖ with hτ
  obtain ⟨kb1, _, kb3⟩ := k_bounds (t := t) (x := τ) ha hQ hq
  obtain ⟨t0, t1⟩ := tau1_bounds hR5 hr
  rw [← hw] at t1
  -- the F part
  have bF : |L3 c F y| ≤ (3 / 2 * (w + cR (R0 a)) + 7200 * w) / L := by
    rw [f3]
    have e1 : |k1 a t τ * (w - cR (R0 a))| ≤ 3 / 2 * (w + cR (R0 a)) / L := by
      rw [abs_mul]
      have : |w - cR (R0 a)| ≤ w + cR (R0 a) := abs_le.2 ⟨by linarith, by linarith⟩
      refine (mul_le_mul kb1 this (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have e2 : |1 / 2 * (k2 a t τ + k1 a t τ ^ 2) * tau1 (R0 a) ‖y - c‖ ^ 2|
        ≤ 7200 * w / L := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow,
        abs_of_nonneg t0]
      have t2 : tau1 (R0 a) ‖y - c‖ ^ 2 ≤ 1600 * w := by
        have := pow_le_pow_left₀ t0 t1 2
        nlinarith
      refine (mul_le_mul (mul_le_mul_of_nonneg_left kb3 (by norm_num)) t2 (sq_nonneg _)
        (by positivity)).trans ?_
      have e : 1 / 2 * (1 / (L / 3) ^ 2) * (1600 * w) = 7200 * w * (1 / L ^ 2) := by
        field_simp; ring
      have e' : 7200 * w / L = 7200 * w * (1 / L) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hL0 (by nlinarith))
        (by positivity)
    refine (abs_sub _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    ring
  have gF : ‖gradient F y‖ ≤ 60 * w / L := by
    refine f2.trans (le_of_eq ?_)
    field_simp; ring
  -- the S part and the cross term
  have bS : |L3 c S y| + |⟪gradient S y, gradient F y⟫_ℝ| ≤ 1930 * w / L := by
    have hn : ‖‖y - c‖⁻¹ • (y - c)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have h1 : |L3 c S y| ≤ ‖gradient S y‖ + 1 / 2 * |Laplacian.laplacian S y|
        + 1 / 2 * ‖gradient S y‖ ^ 2 := by
      unfold L3
      have i := abs_real_inner_le_norm (‖y - c‖⁻¹ • (y - c)) (gradient S y)
      rw [hn, one_mul] at i
      obtain ⟨i1, i2⟩ := abs_le.1 i
      obtain ⟨l1, l2⟩ := abs_le.1 (le_refl |Laplacian.laplacian S y|)
      have := sq_nonneg ‖gradient S y‖
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |⟪gradient S y, gradient F y⟫_ℝ| ≤ ‖gradient S y‖ * (60 * w / L) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left gF (norm_nonneg _))
    split_ifs at gS lS with hrr
    · have : ‖gradient S y‖ = 0 := le_antisymm gS (norm_nonneg _)
      rw [this] at h1 h3
      have : |Laplacian.laplacian S y| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      rw [this] at h1
      have : 0 ≤ 1930 * w / L := by positivity
      linarith
    have hw1 : w = 1 := wone (le_of_not_ge hrr)
    rw [hw1] at h3 ⊢
    have hsq : ‖gradient S y‖ ^ 2 ≤ 400 / L := by
      refine (pow_le_pow_left₀ (norm_nonneg _) gS 2).trans ?_
      have e : (20 / L) ^ 2 = 400 * (1 / L ^ 2) := by ring
      have e' : 400 / L = 400 * (1 / L) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hL0 (by nlinarith)) (by norm_num)
    have h4 : ‖gradient S y‖ * (60 * 1 / L) ≤ 1200 / L := by
      refine (mul_le_mul_of_nonneg_right gS (by positivity)).trans ?_
      have e : 20 / L * (60 * 1 / L) = 1200 * (1 / L ^ 2) := by ring
      have e' : 1200 / L = 1200 * (1 / L) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hL0 (by nlinarith)) (by norm_num)
    have e : 1930 * 1 / L = 20 / L + 1 / 2 * (3 * (340 / L)) + 1 / 2 * (400 / L) + 1200 / L := by
      ring
    linarith
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hfin : (3 / 2 * (w + cR (R0 a)) + 7200 * w) / L + 1930 * w / L
      ≤ 10000 * (w + cR (R0 a)) / L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  linarith

end Results.Exchange.MR

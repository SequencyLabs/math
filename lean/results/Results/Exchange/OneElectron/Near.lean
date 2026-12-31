import Results.Exchange.OneElectron.Geometry

/-! Package B13, helpers: the region `R_0 ≤ r ≤ 2 R_0` (Lemma 11(d)). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

/-- The smoothing factor `σ(ρ/R_0 - 1)`. -/
theorem d2_s (a ρ : ℝ) :
    D2 (fun ρ => sig (ρ / R0 a - 1)) ρ (sig1 (ρ / R0 a - 1) / R0 a)
      (sig2 (ρ / R0 a - 1) / R0 a ^ 2) := by
  have hz : ∀ s : ℝ, HasDerivAt (fun ρ => ρ / R0 a - 1) (1 / R0 a) s := fun s =>
    ((hasDerivAt_id s).div_const (R0 a)).sub_const 1
  refine D2.of_open (k := fun ρ => sig (ρ / R0 a - 1))
    (k1 := fun ρ => sig1 (ρ / R0 a - 1) / R0 a)
    (k2 := fun ρ => sig2 (ρ / R0 a - 1) / R0 a ^ 2) isOpen_univ
    (fun s _ => ?_) (fun s _ => ?_) ?_ (mem_univ ρ)
  · exact ((hasDerivAt_sig _).comp s (hz s)).congr_deriv (by ring)
  · exact (((hasDerivAt_sig1 _).comp s (hz s)).div_const (R0 a)).congr_deriv (by ring)
  · exact ((continuous_sig2.comp (by fun_prop)).div_const _).continuousOn

/-- The smoothed radius `ρ σ(ρ/R_0 - 1)`. -/
theorem d2_g1 (a ρ : ℝ) :
    D2 (fun ρ => ρ * sig (ρ / R0 a - 1)) ρ
      (sig (ρ / R0 a - 1) + ρ * (sig1 (ρ / R0 a - 1) / R0 a))
      (2 * (sig1 (ρ / R0 a - 1) / R0 a) + ρ * (sig2 (ρ / R0 a - 1) / R0 a ^ 2)) := by
  have hz : ∀ s : ℝ, HasDerivAt (fun ρ => ρ / R0 a - 1) (1 / R0 a) s := fun s =>
    ((hasDerivAt_id s).div_const (R0 a)).sub_const 1
  have h0 : ∀ s : ℝ, HasDerivAt (fun ρ => sig (ρ / R0 a - 1)) (sig1 (s / R0 a - 1) / R0 a) s :=
    fun s => ((hasDerivAt_sig _).comp s (hz s)).congr_deriv (by ring)
  have h1 : ∀ s : ℝ, HasDerivAt (fun ρ => sig1 (ρ / R0 a - 1) / R0 a)
      (sig2 (s / R0 a - 1) / R0 a ^ 2) s := fun s =>
    (((hasDerivAt_sig1 _).comp s (hz s)).div_const (R0 a)).congr_deriv (by ring)
  have hc : Continuous fun ρ : ℝ => ρ / R0 a - 1 := by fun_prop
  refine D2.of_open (k := fun ρ => ρ * sig (ρ / R0 a - 1))
    (k1 := fun ρ => sig (ρ / R0 a - 1) + ρ * (sig1 (ρ / R0 a - 1) / R0 a))
    (k2 := fun ρ => 2 * (sig1 (ρ / R0 a - 1) / R0 a) + ρ * (sig2 (ρ / R0 a - 1) / R0 a ^ 2))
    isOpen_univ (fun s _ => ?_) (fun s _ => ?_) ?_ (mem_univ ρ)
  · exact ((hasDerivAt_id s).mul (h0 s)).congr_deriv (by simp only [id]; ring)
  · exact ((h0 s).add ((hasDerivAt_id s).mul (h1 s))).congr_deriv (by simp only [id]; ring)
  · exact (((continuous_sig1.comp hc).div_const _).const_mul 2 |>.add
      (continuous_id.mul ((continuous_sig2.comp hc).div_const _))).continuousOn

/-- Bounds for the derivatives of the smoothing factor. -/
theorem s_bounds {a ρ : ℝ} (hR : 0 < R0 a) :
    0 ≤ sig (ρ / R0 a - 1) ∧ sig (ρ / R0 a - 1) ≤ 1 ∧
      0 ≤ sig1 (ρ / R0 a - 1) / R0 a ∧ sig1 (ρ / R0 a - 1) / R0 a ≤ 2 / R0 a ∧
      |sig2 (ρ / R0 a - 1) / R0 a ^ 2| ≤ 6 / R0 a ^ 2 := by
  refine ⟨(sig_mem _).1, (sig_mem _).2, div_nonneg (sig1_mem _).1 hR.le,
    div_le_div_of_nonneg_right (sig1_mem _).2 hR.le, ?_⟩
  rw [abs_div, abs_of_nonneg (sq_nonneg (R0 a))]
  exact div_le_div_of_nonneg_right (abs_sig2_le _) (sq_nonneg _)

/-- The square root. -/
theorem d2_sqrt {y : ℝ} (hy : 0 < y) :
    D2 Real.sqrt y (1 / (2 * √y)) (-(1 / (4 * √y ^ 3))) := by
  refine D2.of_open (k := Real.sqrt) (k1 := fun x => 1 / (2 * √x))
    (k2 := fun x => -(1 / (4 * √x ^ 3))) (s := Ioi 0) isOpen_Ioi
    (fun x hx => Real.hasDerivAt_sqrt (mem_Ioi.1 hx).ne') (fun x hx => ?_) ?_ hy
  · have hx0 := mem_Ioi.1 hx
    have h0 : √x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    have := (hasDerivAt_const x (1 : ℝ)).div
      ((Real.hasDerivAt_sqrt hx0.ne').const_mul 2) (mul_ne_zero two_ne_zero h0)
    refine this.congr_deriv ?_
    field_simp; ring
  · refine (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.pow 3)) fun x hx => ?_).neg
    exact mul_ne_zero four_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.2 (mem_Ioi.1 hx)).ne')

/-- The factor of one other nucleus for `R_0 ≤ r ≤ 2 R_0` has small derivatives. -/
theorem jet_fj_near {ci cj y : E3} {a : ℝ} (hB : Big a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) (h1 : R0 a ≤ ‖y - ci‖) (h2 : ‖y - ci‖ ≤ 2 * R0 a) :
    ∃ g l, Jet (fj ci cj a) y g l ∧ ‖g‖ ≤ 17 / a ∧ |l| ≤ 21 / a := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have ha1 : (10 : ℝ) ^ 12 ≤ a := hB.a12
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hm : (10 : ℝ) ^ 12 ≤ mm a := hB.m12
  have hma := hB.ma
  have hr0 : 0 < ‖y - ci‖ := norm_pos_iff.2 (sub_ne_zero.2 hi)
  obtain ⟨-, -, -, t1, -, -⟩ := geo hc hi hj
  obtain ⟨s0, s1, p0, p1, q1⟩ := s_bounds (ρ := ‖y - ci‖) hR0
  have hs := jet_radial hi (d2_s a ‖y - ci‖)
  have hg := jet_radial hi (d2_g1 a ‖y - ci‖)
  have hw := jet_affine (ci - cj) ci 0 y
  have hF := ((jet_const (a ^ 2) y).add ((hs.mul hw).const_mul 2)).add
    (hg.comp (d2_sq (‖y - ci‖ * sig (‖y - ci‖ / R0 a - 1))))
  have hn : ‖nv ci y‖ = 1 := norm_nv hi
  set r := ‖y - ci‖ with hrdef
  set s := sig (r / R0 a - 1) with hsdef
  set p := sig1 (r / R0 a - 1) / R0 a with hpdef
  set q := sig2 (r / R0 a - 1) / R0 a ^ 2 with hqdef
  set n := nv ci y with hndef
  set u := ci - cj with hudef
  set w := ⟪u, y - ci⟫ + 0 with hwdef
  set F := a ^ 2 + 2 * (s * w) + (r * s) ^ 2 with hFdef
  -- the two identities for all positions
  have hsq : ∀ z : E3, ‖star a ci z - cj‖ ^ 2
      = a ^ 2 + 2 * (sig (‖z - ci‖ / R0 a - 1) * (⟪u, z - ci⟫ + 0))
        + (‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) ^ 2 := by
    intro z
    have e : star a ci z - cj = u + sig (‖z - ci‖ / R0 a - 1) • (z - ci) := by
      rw [star, hudef]; abel
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, hc, Real.norm_eq_abs,
      abs_of_nonneg (sig_mem _).1]
    ring
  have hg1 : ∀ z : E3, ‖star a ci z - ci‖ = ‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1) := by
    intro z
    rw [star, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sig_mem _).1,
      mul_comm]
  -- sizes
  have hrR : r ≤ a / 500 := by linarith
  have hrs : r * s ≤ 2 * R0 a := (mul_le_of_le_one_right hr0.le s1).trans h2
  have hrs0 : 0 ≤ r * s := mul_nonneg hr0.le s0
  have hw1 : |w| ≤ a * r := by
    rw [hwdef, add_zero]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [hc]
  have hun : |⟪u, n⟫| ≤ a := by
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [hc, hn, mul_one]
  have hstar : a - 2 * R0 a ≤ ‖star a ci y - cj‖ := by
    have e : ci - cj = (star a ci y - cj) - (star a ci y - ci) := by abel
    have := norm_sub_le (star a ci y - cj) (star a ci y - ci)
    rw [← e, hc, hg1, ← hrdef, ← hsdef] at this
    linarith
  have hFP : ‖star a ci y - cj‖ ^ 2 = F := by rw [hsq]
  have hP0 : a / 2 ≤ ‖star a ci y - cj‖ := by linarith
  set P := ‖star a ci y - cj‖ with hPdef
  have hPpos : 0 < P := by linarith
  have hFpos : 0 < F := by rw [← hFP]; positivity
  have hPF : √F = P := by rw [← hFP]; exact Real.sqrt_sq hPpos.le
  have hsqrt : D2 Real.sqrt F (1 / (2 * P)) (-(1 / (4 * P ^ 3))) := by
    have h := d2_sqrt hFpos
    rwa [hPF] at h
  -- gradient and Laplacian of `F`
  set gF : E3 := (2 * (w * p)) • n + (2 * s) • u + (2 * (r * s) * (s + r * p)) • n with hgF
  set lF : ℝ := 2 * (w * (q + 2 * p / r) + 2 * p * ⟪u, n⟫)
    + (2 * (r * s) * (2 * p + r * q + 2 * (s + r * p) / r) + 2 * (s + r * p) ^ 2) with hlF
  have hF' : Jet (fun z => a ^ 2 + 2 * (sig (‖z - ci‖ / R0 a - 1) * (⟪u, z - ci⟫ + 0))
      + (‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1)) ^ 2) y gF lF := by
    refine hF.of_eq ?_ ?_
    · rw [hgF]; module
    · rw [hlF, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
        real_inner_comm u n]
      ring
  have hP := hF'.comp hsqrt
  have hxi := ((hP.add (hg.const_mul (-1))).add (jet_const a y))
  have hstarP : Jet (fun z => xij ci cj a (star a ci z)) y
      ((1 / (2 * P)) • gF + (-(s + r * p)) • n)
      (1 / (2 * P) * lF + -(1 / (4 * P ^ 3)) * ‖gF‖ ^ 2
        - (2 * p + r * q + 2 * (s + r * p) / r)) := by
    refine (hxi.congr (Eventually.of_forall fun z => ?_)).of_eq (by module) (by ring)
    unfold xij
    dsimp only
    rw [← hsq z, Real.sqrt_sq (norm_nonneg _), hg1]; ring
  set gx : E3 := (1 / (2 * P)) • gF + (-(s + r * p)) • n with hgx
  set lx : ℝ := 1 / (2 * P) * lF + -(1 / (4 * P ^ 3)) * ‖gF‖ ^ 2
    - (2 * p + r * q + 2 * (s + r * p) / r) with hlx
  -- bounds
  have hg1' : 0 ≤ s + r * p ∧ s + r * p ≤ 5 := by
    have h3 : r * p ≤ 2 * R0 a * (2 / R0 a) := mul_le_mul h2 p1 p0 (by positivity)
    have h4 : 2 * R0 a * (2 / R0 a) = 4 := by field_simp; ring
    exact ⟨add_nonneg s0 (mul_nonneg hr0.le p0), by linarith⟩
  have hwp : |w * p| ≤ 4 * a := by
    rw [abs_mul, abs_of_nonneg p0]
    have h3 := mul_le_mul hw1 p1 p0 (mul_nonneg ha.le hr0.le)
    have h4 : a * r * (2 / R0 a) ≤ a * (2 * R0 a) * (2 / R0 a) := by gcongr
    have h5 : a * (2 * R0 a) * (2 / R0 a) = 4 * a := by field_simp; ring
    linarith
  have ngF : ‖gF‖ ≤ 12 * a := by
    have b1 : ‖(2 * (w * p)) • n‖ ≤ 8 * a := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
      linarith
    have b2 : ‖(2 * s) • u‖ ≤ 2 * a := by
      rw [norm_smul, hc, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * s)]
      exact mul_le_mul_of_nonneg_right (by linarith) ha.le
    have b3 : ‖(2 * (r * s) * (s + r * p)) • n‖ ≤ a := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg zero_le_two hrs0) hg1'.1)]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hrs zero_le_two) hg1'.2 hg1'.1
        (by positivity)
      linarith
    rw [hgF]
    refine norm_add₃_le.trans ?_
    linarith
  have nP : ‖(1 / (2 * P)) • gF‖ ≤ 12 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * P)), one_div,
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have hgxb : ‖gx‖ ≤ 17 := by
    rw [hgx]
    refine (norm_add_le _ _).trans ?_
    have : ‖(-(s + r * p)) • n‖ ≤ 5 := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hg1'.1]
      exact hg1'.2
    linarith
  have hq' : |q + 2 * p / r| ≤ 10 / R0 a ^ 2 := by
    have h3 : 2 * p / r ≤ 2 * (2 / R0 a) / R0 a :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left p1 zero_le_two) hR0 h1
    have h4 : 2 * (2 / R0 a) / R0 a = 4 / R0 a ^ 2 := by field_simp; ring
    have h5 : 0 ≤ 2 * p / r := div_nonneg (mul_nonneg zero_le_two p0) hr0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h5]
    have e : (10 : ℝ) / R0 a ^ 2 = 6 / R0 a ^ 2 + 4 / R0 a ^ 2 := by ring
    linarith
  have hDg : |2 * p + r * q + 2 * (s + r * p) / r| ≤ 26 / R0 a := by
    have h3 : 2 * p ≤ 4 / R0 a := by
      have e : (4 : ℝ) / R0 a = 2 * (2 / R0 a) := by ring
      linarith
    have h4 : |r * q| ≤ 12 / R0 a := by
      rw [abs_mul, abs_of_pos hr0]
      have := mul_le_mul h2 q1 (abs_nonneg _) (by positivity)
      exact this.trans (le_of_eq (by field_simp; ring))
    have h5 : 2 * (s + r * p) / r ≤ 10 / R0 a :=
      div_le_div₀ (by norm_num) (by linarith [hg1'.2]) hR0 h1
    have h6 : 0 ≤ 2 * (s + r * p) / r := div_nonneg (mul_nonneg zero_le_two hg1'.1) hr0.le
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg zero_le_two p0), abs_of_nonneg h6]
    have e : (26 : ℝ) / R0 a = 4 / R0 a + 12 / R0 a + 10 / R0 a := by ring
    linarith
  have hlFb : |lF| ≤ 12 * a := by
    have c1 : |w * (q + 2 * p / r)| ≤ a := by
      rw [abs_mul]
      have h3 := mul_le_mul (hw1.trans (mul_le_mul_of_nonneg_left h2 ha.le)) hq' (abs_nonneg _)
        (by positivity)
      have h4 : a * (2 * R0 a) * (10 / R0 a ^ 2) = 20 * a / R0 a := by field_simp; ring
      have h5 : 20 * a / R0 a ≤ a := by
        rw [div_le_iff₀ hR0]
        have := mul_le_mul_of_nonneg_left (by linarith : (20 : ℝ) ≤ R0 a) ha.le
        linarith
      linarith
    have c2 : |2 * p * ⟪u, n⟫| ≤ a := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two p0)]
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left p1 zero_le_two) hun (abs_nonneg _)
        (by positivity)
      have h4 : 2 * (2 / R0 a) * a ≤ a := by
        rw [show 2 * (2 / R0 a) * a = 4 * a / R0 a by ring, div_le_iff₀ hR0]
        have := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ R0 a) ha.le
        linarith
      linarith
    have c3 : |2 * (r * s) * (2 * p + r * q + 2 * (s + r * p) / r)| ≤ 104 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hrs0)]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hrs zero_le_two) hDg (abs_nonneg _)
        (by positivity)
      exact this.trans (le_of_eq (by field_simp; ring))
    have c4 : (s + r * p) ^ 2 ≤ 25 :=
      (pow_le_pow_left₀ hg1'.1 hg1'.2 2).trans (by norm_num)
    have d1 := abs_le.1 c1
    have d2 := abs_le.1 c2
    have d3 := abs_le.1 c3
    have d4 := sq_nonneg (s + r * p)
    rw [hlF]
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]
  have hlxb : |lx| ≤ 20 := by
    have c1 : |1 / (2 * P) * lF| ≤ 12 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * P)), one_div,
        inv_mul_le_iff₀ (by positivity)]
      linarith
    have c2 : |-(1 / (4 * P ^ 3)) * ‖gF‖ ^ 2| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * P ^ 3)),
        abs_of_nonneg (sq_nonneg _), one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) ngF 2
      have h4 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a / 2) hP0 3
      have h5 : 288 * a ^ 2 ≤ a ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by linarith : (288 : ℝ) ≤ a) (sq_nonneg a)
        linarith
      linarith
    have c3 : 26 / R0 a ≤ 1 := by
      rw [div_le_one hR0]; linarith
    have d1 := abs_le.1 c1
    have d2 := abs_le.1 c2
    have d3 := abs_le.1 (hDg.trans c3)
    rw [hlx]
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]
  -- the logarithm
  have hxa : a ≤ xij ci cj a (star a ci y) := by
    unfold xij
    rw [← hPdef, hg1, ← hrdef, ← hsdef]
    linarith
  set ξ := xij ci cj a (star a ci y) with hξ
  have hlog := hstarP.comp (d2_hh (a := a) ha (t := ξ) (by linarith))
  have hbe : ∀ᶠ z in 𝓝 y, be a ‖z - ci‖ = 0 := by
    have hcont : Continuous fun z : E3 => ‖z - ci‖ := (continuous_id.sub continuous_const).norm
    have : ‖y - ci‖ < a - 2 * mm a := by rw [← hrdef]; linarith
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds this] with z hz
    refine sig_of_le (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have : ‖z - ci‖ < a - 2 * mm a := hz
    linarith
  have hcusp : ∀ᶠ z in 𝓝 y, cusp ‖z - cj‖ = 1 / 2 := by
    have hcont : Continuous fun z : E3 => ‖z - cj‖ := (continuous_id.sub continuous_const).norm
    have : 1 < ‖y - cj‖ := by linarith
    have ho : IsOpen {z : E3 | 1 < ‖z - cj‖} := isOpen_lt continuous_const hcont
    filter_upwards [ho.mem_nhds this] with z hz
    exact ite_eq_right (not_le.2 hz)
  have H := hlog.add (jet_const (-(1 / 2)) y)
  have H' : Jet (fj ci cj a) y ((-(1 / (1 + ξ))) • gx)
      (-(1 / (1 + ξ)) * lx + 1 / (1 + ξ) ^ 2 * ‖gx‖ ^ 2) := by
    refine (H.congr ?_).of_eq (add_zero _) (add_zero _)
    filter_upwards [hbe, hcusp] with z z1 z2
    unfold fj
    rw [z1, z2]; ring
  have hξ1 : 1 / (1 + ξ) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
  have hξ0 : 0 ≤ 1 / (1 + ξ) := one_div_nonneg.2 (by linarith)
  refine ⟨_, _, H', ?_, ?_⟩
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hξ0]
    have := mul_le_mul hξ1 hgxb (norm_nonneg _) (by positivity)
    exact this.trans (le_of_eq (by ring))
  · have c1 : |-(1 / (1 + ξ)) * lx| ≤ 20 / a := by
      rw [abs_mul, abs_neg, abs_of_nonneg hξ0]
      have := mul_le_mul hξ1 hlxb (abs_nonneg _) (by positivity)
      exact this.trans (le_of_eq (by ring))
    have c2 : |1 / (1 + ξ) ^ 2 * ‖gx‖ ^ 2| ≤ 1 / a := by
      rw [← one_div_pow,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h3 := mul_le_mul (pow_le_pow_left₀ hξ0 hξ1 2) (pow_le_pow_left₀ (norm_nonneg _) hgxb 2)
        (sq_nonneg _) (sq_nonneg _)
      have h4 : (1 / a) ^ 2 * 17 ^ 2 ≤ 1 / a := by
        rw [show (1 / a) ^ 2 * 17 ^ 2 = 289 / a / a by ring]
        refine div_le_div_of_nonneg_right ?_ ha.le
        rw [div_le_one ha]; linarith
      linarith
    refine (abs_add_le _ _).trans ?_
    have e : (21 : ℝ) / a = 20 / a + 1 / a := by ring
    linarith

/-- The lateral term for `r > 2 R_0`. -/
theorem jet_V_far {ci cj y : E3} {a : ℝ} (hR : 0 < R0 a) (hi : y ≠ ci) (hj : y ≠ cj)
    (hfar : 2 * R0 a < ‖y - ci‖) :
    Jet (fun z => c0 * exc ci cj a z * sig (‖z - ci‖ / R0 a - 1)) y
      (c0 • (nv ci y + nv cj y)) (c0 * (2 / ‖y - ci‖ + 2 / ‖y - cj‖)) := by
  refine ((jet_exc a hi hj).const_mul c0).congr ?_
  have hc : Continuous fun z : E3 => ‖z - ci‖ := (continuous_id.sub continuous_const).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hfar] with z hz
  have : 1 ≤ ‖z - ci‖ / R0 a - 1 := by
    have : 2 ≤ ‖z - ci‖ / R0 a := by
      rw [le_div_iff₀ hR]; exact (show 2 * R0 a < ‖z - ci‖ from hz).le
    linarith
  rw [sig_of_ge this, mul_one]

/-- The lateral term for `R_0 ≤ r ≤ 2 R_0`. -/
theorem jet_V_near {ci cj y : E3} {a : ℝ} (hB : Big a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) (h1 : R0 a ≤ ‖y - ci‖) (h2 : ‖y - ci‖ ≤ 2 * R0 a) :
    ∃ g l, Jet (fun z => c0 * exc ci cj a z * sig (‖z - ci‖ / R0 a - 1)) y g l ∧
      ‖g‖ ≤ 10 * c0 ∧ -(22 * c0 / R0 a) ≤ Lq (nv ci y) g l := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hR : (10 : ℝ) ^ 5 ≤ R0 a := hB.r0
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hR
  have hRa := hB.r0a
  have hr0 : 0 < ‖y - ci‖ := norm_pos_iff.2 (sub_ne_zero.2 hi)
  obtain ⟨d0, d2, -, t1, -, t3⟩ := geo hc hi hj
  obtain ⟨s0, s1, p0, p1, q1⟩ := s_bounds (ρ := ‖y - ci‖) hR0
  have H := ((jet_exc a hi hj).mul (jet_radial hi (d2_s a ‖y - ci‖))).const_mul c0
  obtain ⟨-, -, u3, u4, -⟩ := unit_facts (norm_nv hi) (norm_nv hj)
  have hn : ‖nv ci y‖ = 1 := norm_nv hi
  have hE : exc ci cj a y = ‖y - cj‖ + ‖y - ci‖ - a := by unfold exc; ring
  set r := ‖y - ci‖ with hrdef
  set R := ‖y - cj‖ with hRdef
  set s := sig (r / R0 a - 1) with hsdef
  set t := sig1 (r / R0 a - 1) / R0 a with htdef
  set q := sig2 (r / R0 a - 1) / R0 a ^ 2 with hqdef
  set n := nv ci y with hndef
  set ν := nv cj y with hνdef
  set E := exc ci cj a y with hEdef
  set P := 2 - (1 - ⟪n, ν⟫) with hPdef
  have P0 : 0 ≤ P := by linarith
  have P2 : P ≤ 2 := by linarith
  have E0 : 0 ≤ E := by linarith
  have E2 : E ≤ 2 * r := by linarith
  have hRR : R0 a ≤ R := by linarith
  have hEt : E * t ≤ 8 := by
    have := mul_le_mul (E2.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) p1 p0 (by positivity)
    exact this.trans (le_of_eq (by field_simp; ring))
  have hEt0 : 0 ≤ E * t := mul_nonneg E0 p0
  have hc0 : (0 : ℝ) ≤ c0 := by norm_num [c0]
  have hc1 : c0 = 1 / 40000 := rfl
  refine ⟨c0 • (s • (n + ν) + (E * t) • n),
    c0 * (s * (2 / r + 2 / R) + E * (q + 2 * t / r) + 2 * t * P), ?_, ?_, ?_⟩
  · refine (H.congr (Eventually.of_forall fun z => ?_)).of_eq (by module) ?_
    · ring
    · rw [real_inner_smul_right, real_inner_comm n (n + ν), u3]; ring
  · have hnv : ‖n + ν‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [hn, hνdef, norm_nv hj]; norm_num
    have : ‖s • (n + ν) + (E * t) • n‖ ≤ 10 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg s0, abs_of_nonneg hEt0]
      have := mul_le_mul s1 hnv (norm_nonneg _) zero_le_one
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left this hc0).trans (le_of_eq (by ring))
  · have i1 : ⟪n, s • (n + ν) + (E * t) • n⟫ = s * P + E * t := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, u3,
        real_inner_self_eq_norm_sq, hn]
      ring
    have i2 : ‖s • (n + ν) + (E * t) • n‖ ^ 2
        = 2 * P * s ^ 2 + 2 * P * s * (E * t) + (E * t) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, mul_pow, sq_abs, u4, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm n (n + ν), u3]
      ring
    have j1 : s * (2 / r + 2 / R) ≤ 4 / R0 a := by
      have h3 : 2 / r ≤ 2 / R0 a := div_le_div_of_nonneg_left (by norm_num) hR0 h1
      have h4 : 2 / R ≤ 2 / R0 a := div_le_div_of_nonneg_left (by norm_num) hR0 hRR
      have h5 : 0 ≤ 2 / r + 2 / R := add_nonneg (by positivity)
        (div_nonneg zero_le_two (le_trans hR0.le hRR))
      have := mul_le_of_le_one_left h5 s1
      have e : (4 : ℝ) / R0 a = 2 / R0 a + 2 / R0 a := by ring
      linarith
    have j2 : E * q ≤ 24 / R0 a := by
      have := mul_le_mul (E2.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) q1
        (abs_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left (le_abs_self q) E0).trans (this.trans (le_of_eq ?_))
      field_simp; ring
    have j3 : E * (2 * t / r) ≤ 8 / R0 a := by
      have h3 : E * (2 * t / r) = E / r * (2 * t) := by ring
      have h4 : E / r ≤ 2 := (div_le_iff₀ hr0).2 E2
      have := mul_le_mul h4 (mul_le_mul_of_nonneg_left p1 zero_le_two)
        (mul_nonneg zero_le_two p0) zero_le_two
      rw [h3]; exact this.trans (le_of_eq (by ring))
    have j4 : 2 * t * P ≤ 8 / R0 a := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left p1 zero_le_two) P2 P0 (by positivity)
      exact this.trans (le_of_eq (by ring))
    have k1 : 0 ≤ s * P * (1 - c0 * s - c0 * (E * t)) := by
      refine mul_nonneg (mul_nonneg s0 P0) ?_
      rw [hc1]; linarith
    have k2 : 0 ≤ E * t * (1 - c0 * (E * t) / 2) := by
      refine mul_nonneg hEt0 ?_
      rw [hc1]; linarith
    have e : Lq n (c0 • (s • (n + ν) + (E * t) • n))
        (c0 * (s * (2 / r + 2 / R) + E * (q + 2 * t / r) + 2 * t * P))
        = c0 * (s * P * (1 - c0 * s - c0 * (E * t)) + E * t * (1 - c0 * (E * t) / 2))
          - c0 / 2 * (s * (2 / r + 2 / R) + E * q + E * (2 * t / r) + 2 * t * P) := by
      unfold Lq
      rw [real_inner_smul_right, i1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, i2]
      ring
    rw [e]
    have k3 : 0 ≤ c0 * (s * P * (1 - c0 * s - c0 * (E * t)) + E * t * (1 - c0 * (E * t) / 2)) :=
      mul_nonneg hc0 (add_nonneg k1 k2)
    have k4 : c0 / 2 * (s * (2 / r + 2 / R) + E * q + E * (2 * t / r) + 2 * t * P)
        ≤ c0 / 2 * (44 / R0 a) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e' : (44 : ℝ) / R0 a = 4 / R0 a + 24 / R0 a + 8 / R0 a + 8 / R0 a := by ring
      linarith
    have e2 : c0 / 2 * (44 / R0 a) = 22 * c0 / R0 a := by ring
    linarith

end Results.Exchange.OneE

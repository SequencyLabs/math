import Results.Exchange.OneElectron.Jet
import Results.Exchange.OneElectron.Scalar
import Results.Exchange.Attraction

/-! Package B13, helpers: the law of cosines and the jet of the factor of one other nucleus
in the far region `r > 2 R_0`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

/-- The law of cosines, with `d = 1 - cos γ`. -/
theorem geo {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) :
    0 ≤ 1 - ⟪nv ci y, nv cj y⟫ ∧ 1 - ⟪nv ci y, nv cj y⟫ ≤ 2 ∧
    1 - ⟪nv ci y, nv cj y⟫ = (‖y - cj‖ - ‖y - ci‖ + a) / ‖y - cj‖
      * (1 - (‖y - cj‖ + ‖y - ci‖ - a) / (2 * ‖y - ci‖)) ∧
    a ≤ ‖y - ci‖ + ‖y - cj‖ ∧ ‖y - ci‖ ≤ ‖y - cj‖ + a ∧ ‖y - cj‖ ≤ ‖y - ci‖ + a := by
  have hr : 0 < ‖y - ci‖ := norm_pos_iff.2 (sub_ne_zero.2 hi)
  have hR : 0 < ‖y - cj‖ := norm_pos_iff.2 (sub_ne_zero.2 hj)
  have h1 : |⟪nv ci y, nv cj y⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (nv ci y) (nv cj y)
    rwa [norm_nv hi, norm_nv hj, one_mul] at this
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have e1 : ci - cj = (y - cj) - (y - ci) := by abel
  have e2 : (y - ci) - (y - cj) = cj - ci := by abel
  have t1 : a ≤ ‖y - ci‖ + ‖y - cj‖ := by
    rw [← hc, e1]; exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  have t2 : ‖y - ci‖ ≤ ‖y - cj‖ + a := by
    have := norm_add_le (y - cj) (cj - ci)
    rwa [show y - cj + (cj - ci) = y - ci by abel, norm_sub_rev cj ci, hc] at this
  have t3 : ‖y - cj‖ ≤ ‖y - ci‖ + a := by
    have := norm_add_le (y - ci) (ci - cj)
    rwa [show y - ci + (ci - cj) = y - cj by abel, hc] at this
  refine ⟨by linarith, by linarith, ?_, t1, t2, t3⟩
  have hcos : a ^ 2 = ‖y - ci‖ ^ 2 + ‖y - cj‖ ^ 2
      - 2 * (‖y - ci‖ * ‖y - cj‖ * ⟪nv ci y, nv cj y⟫) := by
    have h4 : ⟪y - ci, y - cj⟫ = ‖y - ci‖ * ‖y - cj‖ * ⟪nv ci y, nv cj y⟫ := by
      rw [nv, nv, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [← hc, e1, norm_sub_sq_real, real_inner_comm, h4]; ring
  field_simp
  ring_nf
  ring_nf at hcos
  linarith

/-- The jet of the attraction coordinate. -/
theorem jet_xij {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    Jet (xij ci cj a) y (nv cj y - nv ci y) (2 / ‖y - cj‖ - 2 / ‖y - ci‖) := by
  have h := ((jet_dist hj).add ((jet_dist hi).const_mul (-1))).add (jet_const a y)
  refine (h.congr (Eventually.of_forall fun z => ?_)).of_eq ?_ ?_
  · simp only [xij]; ring
  · module
  · ring

/-- The jet of the excess. -/
theorem jet_exc {ci cj y : E3} (a : ℝ) (hi : y ≠ ci) (hj : y ≠ cj) :
    Jet (exc ci cj a) y (nv ci y + nv cj y) (2 / ‖y - ci‖ + 2 / ‖y - cj‖) := by
  have h := ((jet_dist hi).add (jet_dist hj)).add (jet_const (-a) y)
  refine (h.congr (Eventually.of_forall fun z => ?_)).of_eq (add_zero _) (add_zero _)
  simp only [exc]; ring

/-- `-log ((1+t)/(1+2a))`. -/
theorem d2_hh {a t : ℝ} (ha : 0 < a) (ht : -1 < t) :
    D2 (fun t => -Real.log ((1 + t) / (1 + 2 * a))) t (-(1 / (1 + t))) (1 / (1 + t) ^ 2) := by
  have h2a : (1 + 2 * a) ≠ 0 := by positivity
  refine D2.of_open (k := fun t => -Real.log ((1 + t) / (1 + 2 * a)))
    (k1 := fun t => -(1 / (1 + t))) (k2 := fun t => 1 / (1 + t) ^ 2) (s := Ioi (-1)) isOpen_Ioi
    (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · have h1 : (1 + s) ≠ 0 := by
      have := mem_Ioi.1 hs
      exact ne_of_gt (by linarith)
    have := ((((hasDerivAt_id s).const_add 1).div_const (1 + 2 * a)).log
      (div_ne_zero h1 h2a)).neg
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  · have h1 : (1 + s) ≠ 0 := by
      have := mem_Ioi.1 hs
      exact ne_of_gt (by linarith)
    have := ((hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id s).const_add 1) h1).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  · refine ContinuousOn.div continuousOn_const
      ((continuous_const.add continuous_id).pow 2).continuousOn fun s hs => pow_ne_zero 2 ?_
    have := mem_Ioi.1 hs
    exact ne_of_gt (show (0 : ℝ) < 1 + s by linarith)

/-- `ell`. -/
theorem d2_ell {a t : ℝ} (hm : 0 < mm a) (ht : -1 < t) :
    D2 (ell a) t (1 / (1 + t + 8 * mm a) - 1 / (1 + t))
      ((1 / (1 + t)) ^ 2 - (1 / (1 + t + 8 * mm a)) ^ 2) := by
  have pos : ∀ s ∈ Ioi (-1 : ℝ), 0 < 1 + s ∧ 0 < 1 + s + 8 * mm a := fun s hs => by
    have := mem_Ioi.1 hs
    exact ⟨by linarith, by linarith⟩
  refine D2.of_open (k := ell a) (k1 := fun t => 1 / (1 + t + 8 * mm a) - 1 / (1 + t))
    (k2 := fun t => (1 / (1 + t)) ^ 2 - (1 / (1 + t + 8 * mm a)) ^ 2) (s := Ioi (-1)) isOpen_Ioi
    (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · obtain ⟨h1, h2⟩ := pos s hs
    have e : ell a =ᶠ[𝓝 s] fun t => Real.log (1 + t + 8 * mm a) - Real.log (1 + t) := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hs)] with u hu
      obtain ⟨u1, u2⟩ := pos u hu
      unfold ell
      rw [← Real.log_div u2.ne' u1.ne']
      congr 1; field_simp
    have := (((hasDerivAt_id s).const_add 1).add_const (8 * mm a)).log h2.ne'
    have := this.sub (((hasDerivAt_id s).const_add 1).log h1.ne')
    exact this.congr_of_eventuallyEq e
  · obtain ⟨h1, h2⟩ := pos s hs
    have d1 := (hasDerivAt_const s (1 : ℝ)).div
      (((hasDerivAt_id s).const_add 1).add_const (8 * mm a)) h2.ne'
    have d2 := (hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id s).const_add 1) h1.ne'
    refine (d1.sub d2).congr_deriv ?_
    have n1 := h1.ne'
    have n2 := h2.ne'
    simp only [id]; field_simp; ring
  · refine ContinuousOn.sub (ContinuousOn.pow (ContinuousOn.div continuousOn_const
      (continuous_const.add continuous_id).continuousOn fun s hs => (pos s hs).1.ne') 2)
      (ContinuousOn.pow (ContinuousOn.div continuousOn_const
      ((continuous_const.add continuous_id).add continuous_const).continuousOn
      fun s hs => (pos s hs).2.ne') 2)

/-- `b_e`. -/
theorem d2_be (a r : ℝ) :
    D2 (be a) r (sig1 ((r - a + 2 * mm a) / mm a) / mm a)
      (sig2 ((r - a + 2 * mm a) / mm a) / mm a ^ 2) := by
  have hz : ∀ s : ℝ, HasDerivAt (fun r => (r - a + 2 * mm a) / mm a) (1 / mm a) s := fun s =>
    (((hasDerivAt_id s).sub_const a).add_const (2 * mm a)).div_const (mm a)
  refine D2.of_open (k := be a) (k1 := fun r => sig1 ((r - a + 2 * mm a) / mm a) / mm a)
    (k2 := fun r => sig2 ((r - a + 2 * mm a) / mm a) / mm a ^ 2) isOpen_univ
    (fun s _ => ?_) (fun s _ => ?_) ?_ (mem_univ r)
  · exact ((hasDerivAt_sig _).comp s (hz s)).congr_deriv (by ring)
  · exact (((hasDerivAt_sig1 _).comp s (hz s)).div_const (mm a)).congr_deriv (by ring)
  · exact ((continuous_sig2.comp (by fun_prop)).div_const _).continuousOn

/-- The gradient of `-log(1+ξ) + b_e ell`. -/
def gpsi (Q b1 lg : ℝ) (n w : E3) : E3 := (-Q) • (w - n) + (b1 * lg) • n
/-- The Laplacian of `-log(1+ξ) + b_e ell`. -/
def lpsi (X Y b b1 b2 lg d R r : ℝ) : ℝ :=
  -(X + b * (X - Y)) * (2 / R - 2 / r) + (X ^ 2 + b * (X ^ 2 - Y ^ 2)) * (2 * d)
    + lg * (b2 + 2 * b1 / r) + 2 * b1 * (X - Y) * d

/-- Inner products of the two unit vectors. -/
theorem unit_facts {n w : E3} (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) :
    ‖w - n‖ ^ 2 = 2 * (1 - ⟪n, w⟫) ∧ ⟪n, w - n⟫ = -(1 - ⟪n, w⟫) ∧
      ⟪n, n + w⟫ = 2 - (1 - ⟪n, w⟫) ∧ ‖n + w‖ ^ 2 = 2 * (2 - (1 - ⟪n, w⟫)) ∧
      ⟪w - n, n + w⟫ = 0 := by
  have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h2 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have h3 : ⟪w, n⟫ = ⟪n, w⟫ := real_inner_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_sq_real, hn, hw, h3]; ring
  · rw [inner_sub_right, h1]; ring
  · rw [inner_add_right, h1]; ring
  · rw [norm_add_sq_real, hn, hw]; ring
  · rw [inner_sub_left, inner_add_right, inner_add_right, h1, h2, h3]; ring

/-- The residual of `-log(1+ξ) + b_e ell`, minus the pole, is `Lj`. -/
theorem Lq_psi {n w : E3} (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (X Y b b1 b2 lg R r : ℝ) :
    Lq n (gpsi (X + b * (X - Y)) b1 lg n w) (lpsi X Y b b1 b2 lg (1 - ⟪n, w⟫) R r) - 1 / R
      = Lj X Y b b1 b2 lg (1 - ⟪n, w⟫) R r := by
  obtain ⟨u1, u2, -, -, -⟩ := unit_facts hn hw
  have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have e1 : ∀ Q : ℝ, ⟪n, gpsi Q b1 lg n w⟫ = Q * (1 - ⟪n, w⟫) + b1 * lg := by
    intro Q
    unfold gpsi
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, u2, h1]; ring
  have e2 : ∀ Q : ℝ, ‖gpsi Q b1 lg n w‖ ^ 2
      = Q ^ 2 * (2 * (1 - ⟪n, w⟫)) + 2 * Q * (b1 * lg) * (1 - ⟪n, w⟫) + (b1 * lg) ^ 2 := by
    intro Q
    unfold gpsi
    rw [norm_add_sq_real, norm_smul, norm_smul, hn, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm n (w - n), u2, mul_pow, u1, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, sq_abs, sq_abs]
    ring
  unfold Lq
  rw [e1, e2]
  unfold lpsi Lj
  ring

/-- The factor of one other nucleus, as a function of the position. -/
def fj (ci cj : E3) (a : ℝ) (y : E3) : ℝ :=
  -Real.log ((1 + xij ci cj a (star a ci y)) / (1 + 2 * a))
    + be a ‖y - ci‖ * ell a (xij ci cj a y) - cusp ‖y - cj‖

/-- Where `r > 2 R_0` the position is not smoothed. -/
theorem star_far {a : ℝ} {ci y : E3} (hR : 0 < R0 a) (h : 2 * R0 a < ‖y - ci‖) :
    ∀ᶠ z in 𝓝 y, star a ci z = z := by
  have hc : Continuous fun z : E3 => ‖z - ci‖ := (continuous_id.sub continuous_const).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with z hz
  have : 1 ≤ ‖z - ci‖ / R0 a - 1 := by
    have : 2 ≤ ‖z - ci‖ / R0 a := by
      rw [le_div_iff₀ hR]; exact (show 2 * R0 a < ‖z - ci‖ from hz).le
    linarith
  rw [star, sig_of_ge this, one_smul, add_sub_cancel]

/-- The jet of the factor of one other nucleus for `r > 2 R_0`. -/
theorem jet_fj_far {ci cj y : E3} {a : ℝ} (ha : 0 < a) (hm : 0 < mm a) (hR0 : 0 < R0 a)
    (hc : ‖ci - cj‖ = a) (hi : y ≠ ci) (hj : y ≠ cj) (hfar : 2 * R0 a < ‖y - ci‖)
    {X Y b b1 b2 lg : ℝ} (hX : X = 1 / (1 + xij ci cj a y))
    (hY : Y = 1 / (1 + xij ci cj a y + 8 * mm a))
    (hb : b = sig ((‖y - ci‖ - a + 2 * mm a) / mm a))
    (hb1 : b1 = sig1 ((‖y - ci‖ - a + 2 * mm a) / mm a) / mm a)
    (hb2 : b2 = sig2 ((‖y - ci‖ - a + 2 * mm a) / mm a) / mm a ^ 2)
    (hlg : lg = ell a (xij ci cj a y)) :
    Jet (fj ci cj a) y
      (gpsi (X + b * (X - Y)) b1 lg (nv ci y) (nv cj y) - cusp1 ‖y - cj‖ • nv cj y)
      (lpsi X Y b b1 b2 lg (1 - ⟪nv ci y, nv cj y⟫) ‖y - cj‖ ‖y - ci‖
        - (cusp2 ‖y - cj‖ + 2 * cusp1 ‖y - cj‖ / ‖y - cj‖)) := by
  have ht : -1 < xij ci cj a y := by
    obtain ⟨-, -, -, -, t2, -⟩ := geo hc hi hj
    unfold xij; linarith
  have hxi := jet_xij a hi hj
  have h1 := hxi.comp (d2_hh ha ht)
  have h2 := (jet_radial hi (d2_be a ‖y - ci‖)).mul (hxi.comp (d2_ell hm ht))
  have h3 := (jet_radial hj (d2_cusp ‖y - cj‖)).const_mul (-1)
  have H := (h1.add h2).add h3
  obtain ⟨u1, u2, -, -, -⟩ := unit_facts (norm_nv hi) (norm_nv hj)
  have hX' : 1 / (1 + xij ci cj a y) = X := hX.symm
  have hY' : 1 / (1 + xij ci cj a y + 8 * mm a) = Y := hY.symm
  have hX2 : 1 / (1 + xij ci cj a y) ^ 2 = X ^ 2 := by rw [← hX', div_pow, one_pow]
  have hb' : be a ‖y - ci‖ = b := by rw [hb]; rfl
  refine (H.congr ?_).of_eq ?_ ?_
  · filter_upwards [star_far hR0 hfar] with z hz
    unfold fj
    rw [hz]; ring
  · rw [hX', hY', hb', ← hb1, ← hlg]
    unfold gpsi
    module
  · rw [hX2, hX', hY', hb', ← hb1, ← hb2, ← hlg, real_inner_smul_left, real_inner_smul_right,
      u1, u2]
    unfold lpsi
    ring

end Results.Exchange.OneE

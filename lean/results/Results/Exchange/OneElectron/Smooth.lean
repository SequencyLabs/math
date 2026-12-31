import Results.Exchange.OneElectron.Wrong

/-! Package B13, helpers: the exponents of the one-electron factors are `C²` off the nuclei. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff RealInnerProductSpace

namespace Results.Exchange.OneE

variable {n : ℕ}

/-- Composition of `C²` functions, the inner one given first. -/
theorem smooth_comp {k : ℝ → ℝ} {f : E3 → ℝ} {y : E3} (hf : ContDiffAt ℝ 2 f y)
    (hk : ContDiffAt ℝ 2 k (f y)) : ContDiffAt ℝ 2 (fun z => k (f z)) y := hk.comp y hf

/-- The distance to a point is `C²` off the point. -/
theorem smooth_dist {c y : E3} (h : y ≠ c) : ContDiffAt ℝ 2 (fun z => ‖z - c‖) y :=
  (jet_dist h).smooth

/-- The smoothed position does not meet the other nucleus. -/
theorem star_ne {ci cj y : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (hR : 0 < R0 a)
    (hRa : 2 * R0 a ≤ a) (hj : y ≠ cj) : star a ci y ≠ cj := by
  intro h
  unfold star at h
  set s := sig (‖y - ci‖ / R0 a - 1) with hs
  have e : s • (y - ci) = cj - ci := by rw [← h, add_sub_cancel_left]
  have en : s * ‖y - ci‖ = a := by
    have := congrArg norm e
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [hs]; exact (sig_mem _).1),
      norm_sub_rev cj ci, hc] at this
  have hr : a ≤ ‖y - ci‖ := by
    have := mul_le_of_le_one_left (norm_nonneg (y - ci))
      (show s ≤ 1 by rw [hs]; exact (sig_mem _).2)
    linarith
  have s1 : s = 1 := by
    rw [hs]
    refine sig_of_ge ?_
    have : 2 ≤ ‖y - ci‖ / R0 a := by
      rw [le_div_iff₀ hR]; linarith
    linarith
  rw [s1, one_smul] at e
  exact hj (sub_left_injective e)

/-- The attraction coordinate is nonnegative. -/
theorem xij_nonneg {ci cj : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (z : E3) : 0 ≤ xij ci cj a z := by
  have := norm_add_le (z - cj) (cj - ci)
  rw [show z - cj + (cj - ci) = z - ci by abel, norm_sub_rev cj ci, hc] at this
  unfold xij; linarith

/-- The factor of one other nucleus is `C²` off the two nuclei. -/
theorem smooth_fj {ci cj y : E3} {a : ℝ} (hB : Big a) (hc : ‖ci - cj‖ = a) (hi : y ≠ ci)
    (hj : y ≠ cj) : ContDiffAt ℝ 2 (fj ci cj a) y := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hm : 0 < mm a := lt_of_lt_of_le (by positivity) hB.m12
  have hR0 : 0 < R0 a := lt_of_lt_of_le (by positivity) hB.r0
  have hRa : 2 * R0 a ≤ a := by linarith [hB.r0a]
  have hr := smooth_dist hi
  have hs : ContDiffAt ℝ 2 (fun z => sig (‖z - ci‖ / R0 a - 1)) y :=
    smooth_comp ((hr.div_const _).sub contDiffAt_const) (d2_sig _).smooth
  have hstar : ContDiffAt ℝ 2 (fun z => star a ci z) y :=
    contDiffAt_const.add (hs.smul (contDiffAt_id.sub contDiffAt_const))
  have hxs : ContDiffAt ℝ 2 (fun z => xij ci cj a (star a ci z)) y := by
    have h2 : ContDiffAt ℝ 2 (fun z => ‖star a ci z - cj‖) y :=
      (hstar.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (star_ne hc hR0 hRa hj))
    refine ((h2.sub (hr.mul hs)).add (contDiffAt_const (c := a))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    have hg1 : ‖star a ci z - ci‖ = ‖z - ci‖ * sig (‖z - ci‖ / R0 a - 1) := by
      rw [star, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sig_mem _).1,
        mul_comm]
    simp only [xij, hg1]
  have hlog : ContDiffAt ℝ 2
      (fun z => Real.log ((1 + xij ci cj a (star a ci z)) / (1 + 2 * a))) y := by
    refine ((contDiffAt_const.add hxs).div_const _).log (div_pos ?_ ?_).ne'
    · have := xij_nonneg hc (star a ci y)
      linarith
    · linarith
  have hbe : ContDiffAt ℝ 2 (fun z => be a ‖z - ci‖) y :=
    smooth_comp hr (d2_be a ‖y - ci‖).smooth
  have hx : ContDiffAt ℝ 2 (xij ci cj a) y := (jet_xij a hi hj).smooth
  have hx0 := xij_nonneg hc y
  have hell : ContDiffAt ℝ 2 (fun z => ell a (xij ci cj a z)) y :=
    smooth_comp hx (d2_ell hm (show -1 < xij ci cj a y by linarith)).smooth
  have hcusp : ContDiffAt ℝ 2 (fun z => cusp ‖z - cj‖) y :=
    smooth_comp (smooth_dist hj) (d2_cusp _).smooth
  exact (hlog.neg.add (hbe.mul hell)).sub hcusp

/-- `tau R` of the distance is `C²` off the point. -/
theorem smooth_tau {R : ℝ} (hR : 5 ≤ R) {c y : E3} (h : y ≠ c) :
    ContDiffAt ℝ 2 (fun z => tau R ‖z - c‖) y :=
  smooth_comp (smooth_dist h) (d2_tau hR (norm_pos_iff.2 (sub_ne_zero.2 h))).smooth

/-- The exponent of an own electron is `C²`. -/
theorem smooth_logO (c : Ch) {a : ℝ} (hB : Big a) (hn : 1 ≤ n) {C : Fin n → E3} (hC : Equi a C)
    (k : ℕ) (i : Fin n) (v : Ver n) {y : E3} (hy : ∀ l, y ≠ C l) :
    ContDiffAt ℝ 2 (logO c C a k i v) y := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hB.a12
  have hR : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hs : (5 : ℝ) ≤ Rs a := le_trans (by norm_num) hB.rs
  have hyi := hy i
  have hr0 : 0 < ‖y - C i‖ := norm_pos_iff.2 (sub_ne_zero.2 hyi)
  obtain ⟨A, hA⟩ := tau_size
  have hτ : 0 ≤ tau (R0 a) ‖y - C i‖ := (hA _ _ hR hr0.le).1
  have hsum : ContDiffAt ℝ 2 (fun z => ∑ j ∈ Finset.univ.erase i, fj (C i) (C j) a z) y := by
    refine ContDiffAt.sum fun j hj => ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact smooth_fj hB (hC i j hji) hyi (hy j)
  have hkap : ContDiffAt ℝ 2 (fun z => kap c a k v (tau (R0 a) ‖z - C i‖)) y :=
    smooth_comp (smooth_tau hR hyi)
      (d2_kap c hB hn k v (lt_of_lt_of_le neg_one_lt_zero hτ)).smooth
  have hA0 : ContDiffAt ℝ 2 (fun z => A0 a * tau (Rs a) ‖z - C i‖) y :=
    contDiffAt_const.mul (smooth_tau hs hyi)
  have hV : ContDiffAt ℝ 2 (Vt C a i v) y := by
    cases v with
    | plain => exact contDiffAt_const (c := (0 : ℝ))
    | front => exact contDiffAt_const (c := (0 : ℝ))
    | lat j =>
      have h1 : ContDiffAt ℝ 2 (exc (C i) (C j) a) y := (jet_exc a hyi (hy j)).smooth
      have h2 : ContDiffAt ℝ 2 (fun z => sig (‖z - C i‖ / R0 a - 1)) y :=
        smooth_comp (((smooth_dist hyi).div_const _).sub contDiffAt_const) (d2_sig _).smooth
      exact ((contDiffAt_const (c := c0)).mul h1).mul h2
  refine (((hsum.add (hkap.add hA0)).add hV).sub (smooth_dist hyi)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  have := logO_eq c C a k i v z
  change logO c C a k i v z = ∑ j ∈ Finset.univ.erase i, fj (C i) (C j) a z
    + (kap c a k v (tau (R0 a) ‖z - C i‖) + A0 a * tau (Rs a) ‖z - C i‖) + Vt C a i v z
    - ‖z - C i‖
  linarith

/-- The exponent of a wrong electron is `C²`. -/
theorem smooth_logQ (c : Ch) {a : ℝ} (hB : Big a) (hn : 1 ≤ n) (C : Fin n → E3)
    (k : ℕ) (j : Fin n) (v : Ver n) {y : E3} (hy : ∀ l, y ≠ C l) :
    ContDiffAt ℝ 2 (logQ c C a k j v) y := by
  have hR : (5 : ℝ) ≤ R0 a := le_trans (by norm_num) hB.r0
  have hyj := hy j
  have hr0 : 0 < ‖y - C j‖ := norm_pos_iff.2 (sub_ne_zero.2 hyj)
  obtain ⟨A, hA⟩ := tau_size
  have hτ : 0 ≤ tau (R0 a) ‖y - C j‖ := (hA _ _ hR hr0.le).1
  have hsum : ContDiffAt ℝ 2 (fun z => ∑ l ∈ Finset.univ.erase j, -1 * cusp ‖z - C l‖) y := by
    refine ContDiffAt.sum fun l _ => ?_
    exact contDiffAt_const.mul (smooth_comp (smooth_dist (hy l)) (d2_cusp _).smooth)
  have hk : ContDiffAt ℝ 2 (fun z => kW c a k v (tau (R0 a) ‖z - C j‖)) y :=
    smooth_comp (smooth_tau hR hyj)
      (d2_kW c hB hn k v (lt_of_lt_of_le neg_one_lt_zero hτ)).smooth
  refine ((smooth_dist hyj).neg.add (hsum.add (hk.add
    (contDiffAt_const (c := qc a j v))))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
  exact logQ_eq c C a k j v z

end Results.Exchange.OneE

import Results.Wall.Ultra.Basic

/-! Package A51 "Ultra": the local translations of Section 12 and what they do to orbitals. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall

namespace UltraAux

/-! ### The bump -/

/-- A smooth function, `1` on `|x| ≤ 1/2` and `0` for `|x| ≥ 3/4`. -/
def bb : ContDiffBump (0 : E3) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The first derivatives of the bump are bounded. -/
lemma exists_bb_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k bb x‖ ≤ B := by
  have h : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k bb x‖ ≤ C := fun k =>
    (bb.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
      ((bb.contDiff (n := ⊤)).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using h
  have h0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 0)
  refine ⟨C 0 + C 1 + C 2, add_nonneg (add_nonneg (h0 0) (h0 1)) (h0 2), fun k hk x => ?_⟩
  have := h0 0
  have := h0 1
  have := h0 2
  interval_cases k
  · linarith [hC 0 x]
  · linarith [hC 1 x]
  · linarith [hC 2 x]

/-- The displacement `c σ² 𝖻((x - z)/σ)`. -/
def wz (c σ : ℝ) (z x : E3) : ℝ := c * σ ^ 2 * bb (σ⁻¹ • (x - z))

/-- `wz` is smooth. -/
lemma wz_contDiff (c σ : ℝ) (z : E3) : ContDiff ℝ ∞ (wz c σ z) :=
  contDiff_const.mul (bb.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul σ⁻¹))

/-- `wz` is nonnegative. -/
lemma wz_nonneg {c σ : ℝ} (hc : 0 ≤ c) (z x : E3) : 0 ≤ wz c σ z x :=
  mul_nonneg (mul_nonneg hc (sq_nonneg _)) bb.nonneg

/-- The maximum of `wz`. -/
lemma wz_le {c σ : ℝ} (hc : 0 ≤ c) (z x : E3) : wz c σ z x ≤ c * σ ^ 2 :=
  mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) bb.le_one

/-- `wz` is maximal near `z`. -/
lemma wz_eq {c σ : ℝ} (hσ : 0 < σ) {z x : E3} (h : ‖x - z‖ ≤ σ / 2) :
    wz c σ z x = c * σ ^ 2 := by
  unfold wz
  rw [bb.one_of_mem_closedBall, mul_one]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hσ.le]
  change σ⁻¹ * ‖x - z‖ ≤ 1 / 2
  rw [inv_mul_le_iff₀ hσ]
  linarith

/-- `wz` vanishes away from `z`. -/
lemma wz_zero {c σ : ℝ} (hσ : 0 < σ) {z x : E3} (h : 3 * σ / 4 ≤ ‖x - z‖) : wz c σ z x = 0 := by
  unfold wz
  rw [bb.zero_of_le_dist, mul_zero]
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hσ.le]
  change 3 / 4 ≤ σ⁻¹ * ‖x - z‖
  rw [le_inv_mul_iff₀ hσ]
  linarith

/-- The support of `wz`. -/
lemma wz_tsupport {c σ : ℝ} (hσ : 0 < σ) (z : E3) :
    tsupport (wz c σ z) ⊆ Metric.closedBall z (3 * σ / 4) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_iff_norm]
  by_contra h
  exact hx (wz_zero hσ (not_le.1 h).le)

/-- The derivatives of order at most two of `wz` are at most one. -/
lemma wz_deriv {B c σ : ℝ} (hB : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k bb x‖ ≤ B) (hB0 : 0 ≤ B)
    (hc : 0 ≤ c) (hcB : c * B ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (z : E3) :
    ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (wz c σ z) x‖ ≤ 1 := by
  intro k hk x
  set L : E3 →L[ℝ] E3 := σ⁻¹ • ContinuousLinearMap.id ℝ E3 with hL
  set g : E3 → ℝ := fun y => bb (L y) with hg
  have hgs : ContDiff ℝ ∞ g := bb.contDiff.comp L.contDiff
  have hw : wz c σ z = (c * σ ^ 2) • fun y => g (y - z) := by
    funext y
    rfl
  have hk' : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hs : ContDiffAt ℝ k (fun y => g (y - z)) x :=
    ((hgs.comp (contDiff_id.sub contDiff_const)).of_le hk').contDiffAt
  have hgk : ‖iteratedFDeriv ℝ k g (x - z)‖ ≤ B * σ⁻¹ ^ k := by
    have e : iteratedFDeriv ℝ k g (x - z)
        = (iteratedFDeriv ℝ k bb (L (x - z))).compContinuousLinearMap fun _ => L :=
      L.iteratedFDeriv_comp_right (bb.contDiff (n := ⊤)) (x - z) hk'
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul (hB k hk _) (pow_le_pow_left₀ (norm_nonneg _) ?_ k)
      (pow_nonneg (norm_nonneg _) _) hB0
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hσ.le) fun y => ?_
    simp [hL, norm_smul, abs_of_pos hσ]
  rw [hw, iteratedFDeriv_const_smul_apply hs, norm_smul, iteratedFDeriv_comp_sub,
    Real.norm_of_nonneg (mul_nonneg hc (sq_nonneg _))]
  have h2 : σ ^ 2 * σ⁻¹ ^ k ≤ 1 := by
    have : σ ^ 2 * σ⁻¹ ^ k = σ ^ (2 - k) := by
      rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ σ hσ.ne' hk, div_eq_mul_inv]
    rw [this]
    exact pow_le_one₀ hσ.le hσ1
  calc c * σ ^ 2 * ‖iteratedFDeriv ℝ k g (x - z)‖
      ≤ c * σ ^ 2 * (B * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left hgk (mul_nonneg hc (sq_nonneg _))
    _ = (c * B) * (σ ^ 2 * σ⁻¹ ^ k) := by ring
    _ ≤ 1 * 1 := mul_le_mul hcB h2 (mul_nonneg (sq_nonneg _)
        (pow_nonneg (inv_nonneg.2 hσ.le) _)) zero_le_one
    _ = 1 := one_mul 1

/-- `wz` is an admissible displacement. -/
lemma wz_isPush {B c σ : ℝ} (hB : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k bb x‖ ≤ B) (hB0 : 0 ≤ B)
    (hc : 0 ≤ c) (hcB : c * B ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) {z e : E3} (he : ‖e‖ = 1)
    {U : Set E3} (hU : Metric.closedBall z (3 * σ / 4) ⊆ U) {mol : Molecule}
    (hmol : ∀ m, 3 * σ / 4 ≤ ‖mol.pos m - z‖) : IsPush U mol (wz c σ z) e where
  smooth := wz_contDiff c σ z
  compact := (isCompact_closedBall z (3 * σ / 4)).of_isClosed_subset (isClosed_tsupport _)
    (wz_tsupport hσ z)
  supp := (wz_tsupport hσ z).trans hU
  small := wz_deriv hB hB0 hc hcB hσ hσ1 z
  nuc m := wz_zero hσ (hmol m)
  unit := he

/-! ### Motions: measure and Jacobian -/

/-- A motion keeps null sets. -/
lemma motion_qmp {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) :
    QuasiMeasurePreserving m volume volume := by
  obtain ⟨g, hg, hgm, hmg⟩ := IsMotion.inv hm
  refine ⟨hm.smooth.continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply hm.smooth.continuous.measurable hN]
  have e : m ⁻¹' N = g '' N := by
    ext x
    constructor
    · intro hx
      exact ⟨m x, hx, hgm x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [Set.mem_preimage, hmg]
  rw [e]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hg.smooth.differentiable (by simp)).differentiableOn h0

/-- The Jacobian of a local translation is one. -/
lemma jac_of_translation {m : E3 → E3} {x a : E3} (h : m =ᶠ[𝓝 x] fun y => y + a) :
    jac m x = 1 := by
  have h1 : HasFDerivAt (fun y : E3 => y + a) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).add_const a
  unfold jac
  rw [(h1.congr_of_eventuallyEq h).fderiv]
  simp [ContinuousLinearMap.det]

/-! ### The moved orbitals -/

variable {c σ s : ℝ} {z e : E3}

/-- Near `z` the motion is a translation. -/
lemma push_wz_of_near (hσ : 0 < σ) {x : E3} (h : ‖x - z‖ < σ / 2) :
    push (wz c σ z) e s =ᶠ[𝓝 x] fun y => y + (s * (c * σ ^ 2)) • e := by
  have hn : Metric.ball z (σ / 2) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 h)
  filter_upwards [hn] with y hy
  unfold push
  rw [wz_eq hσ (mem_ball_iff_norm.1 hy).le]

/-- Far from `z` the motion is the identity. -/
lemma push_wz_of_far (hσ : 0 < σ) {x : E3} (h : 3 * σ / 4 < ‖x - z‖) :
    push (wz c σ z) e s =ᶠ[𝓝 x] fun y => y + 0 := by
  have hn : (Metric.closedBall z (3 * σ / 4))ᶜ ∈ 𝓝 x :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (by rw [Set.mem_compl_iff, mem_closedBall_iff_norm]; exact not_le.2 h)
  filter_upwards [hn] with y hy
  rw [Set.mem_compl_iff, mem_closedBall_iff_norm, not_le] at hy
  unfold push
  rw [wz_zero hσ hy.le, mul_zero, zero_smul]

/-- An orbital supported in `B(z, σ/4)` is the pull back of its translate. -/
lemma orb_near (hσ : 0 < σ) (hc : 0 ≤ c) (he : ‖e‖ = 1) {U : Set E3}
    (hm : IsMotion U (push (wz c σ z) e s)) (ht : |s * (c * σ ^ 2)| ≤ σ / 4) {f : Orbital}
    (hf : SuppIn (Metric.ball z (σ / 4)) f) :
    ∀ᵐ x, f x = ((jac (push (wz c σ z) e s) x : ℝ) : ℂ)
      • shiftOrb ((s * (c * σ ^ 2)) • e) f (push (wz c σ z) e s x) := by
  set t := s * (c * σ ^ 2) with htdef
  set m := push (wz c σ z) e s with hmdef
  have hq := motion_qmp hm
  have hq2 : QuasiMeasurePreserving (fun x => m x - t • e) volume volume :=
    (measurePreserving_sub_right volume (t • e)).quasiMeasurePreserving.comp hq
  filter_upwards [hq.ae (shiftOrb_ae (t • e) f), hq2.ae hf, hf] with x h1 h2 h3
  rw [h1]
  by_cases hx : ‖x - z‖ < σ / 4
  · have hn := push_wz_of_near (c := c) (s := s) (e := e) (z := z) hσ (x := x) (by linarith)
    have hj : jac m x = 1 := jac_of_translation hn
    have hmx : m x = x + t • e := hn.self_of_nhds
    rw [hj, Complex.ofReal_one, one_smul, hmx, add_sub_cancel_right]
  · have h4 : f x = 0 := h3 (by rwa [mem_ball_iff_norm])
    have h5 : m x - t • e ∉ Metric.ball z (σ / 4) := by
      rw [mem_ball_iff_norm, not_lt]
      rcases le_or_gt ‖x - z‖ (σ / 2) with hx2 | hx2
      · have : m x = x + t • e := by
          rw [hmdef]
          unfold push
          rw [wz_eq hσ hx2]
        rw [this, add_sub_cancel_right]
        exact not_lt.1 hx
      · have hd : ‖(m x - t • e) - x‖ ≤ σ / 4 := by
          have e1 : (m x - t • e) - x = (s * (wz c σ z x - c * σ ^ 2)) • e := by
            rw [hmdef, htdef]
            unfold push
            rw [mul_sub, sub_smul]
            abel
          rw [e1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul]
          refine le_trans ?_ ht
          rw [htdef, abs_mul s]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := wz_le (σ := σ) hc z x
          have := wz_nonneg (σ := σ) hc z x
          rw [abs_le, abs_of_nonneg (mul_nonneg hc (sq_nonneg σ))]
          exact ⟨by linarith, by linarith⟩
        have h6 := norm_sub_le_norm_sub_add_norm_sub x (m x - t • e) z
        rw [norm_sub_rev x (m x - t • e)] at h6
        linarith
    rw [h4, h2 h5, smul_zero]

/-- An orbital supported outside `B(z, σ)` is not moved. -/
lemma orb_far (hσ : 0 < σ) {U V : Set E3} (hm : IsMotion U (push (wz c σ z) e s))
    {g : Orbital} (hg : SuppIn (V \ Metric.ball z σ) g) :
    ∀ᵐ x, g x = ((jac (push (wz c σ z) e s) x : ℝ) : ℂ) • g (push (wz c σ z) e s x) := by
  set m := push (wz c σ z) e s with hmdef
  have hq := motion_qmp hm
  filter_upwards [hq.ae hg, hg] with x h1 h2
  by_cases hx : ‖x - z‖ < σ
  · have h3 : g x = 0 := h2 fun h => h.2 (mem_ball_iff_norm.2 hx)
    have h4 : m x ∈ Metric.ball z σ := by
      by_contra h
      have h5 : m (m x) = m x := by
        rw [mem_ball_iff_norm, not_lt] at h
        have h6 : wz c σ z (m x) = 0 := wz_zero hσ (by linarith)
        change m x + (s * wz c σ z (m x)) • e = m x
        rw [h6, mul_zero, zero_smul, add_zero]
      rw [hm.bij.1 h5] at h
      exact h (mem_ball_iff_norm.2 hx)
    rw [h3, h1 fun h => h.2 h4, smul_zero]
  · have hn := push_wz_of_far (c := c) (s := s) (e := e) (z := z) hσ (x := x) (by linarith)
    have hj : jac m x = 1 := jac_of_translation hn
    have hmx : m x = x := by simpa using hn.self_of_nhds
    rw [hj, Complex.ofReal_one, one_smul, hmx]

/-! ### The moved state -/

/-- Moving the states is the same as transporting the orbitals. -/
lemma vec_moved {J : Set E3} (hJ : MeasurableSet J) {m : E3 → E3} (hm : IsMotion J m)
    {f g f' g' : Orbital} (hf : ∀ᵐ x, f x = ((jac m x : ℝ) : ℂ) • f' (m x))
    (hg : ∀ᵐ x, g x = ((jac m x : ℝ) : ℂ) • g' (m x)) {r n : ℕ} (Ψ : Fin r → Sec (n + 2)) :
    vec J f' g' Ψ = vec J f g (fun a => moved m (Ψ a)) := by
  refine PiLp.ext fun a => ?_
  rw [vec_apply, vec_apply]
  have h1 : two f g (moved m (Ψ a)) = moved m (two f' g' (Ψ a)) := by
    unfold two
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ann_moved hm hf,
      ann_moved hm hg]
  rw [h1, out_moved hJ hm]

end UltraAux

end Results.Wall

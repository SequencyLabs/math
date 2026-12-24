module

public import NextOrder.OneTheorem.Fermi.Reversal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The property of the phase in Lemma 9 (package C1)

For a fixed centre `x` the action `Th W lg x y` of the short orbit from `x` to `y` is a function of
its end point `y`.

* `contDiffAt_lg`: `y ↦ lg x y` is `C¹` near every `y ≠ x` that a short orbit from `x` reaches
  (inverse function theorem; the derivative of `Dyn.expMap W x` is injective, because this map is
  anti-Lipschitz).
* `hasDerivAt_act_end`: along a family of orbits of energy `0` that start at the same point the
  derivative of the action is `⟨p, v⟩`, `p` the momentum and `v` the velocity of the end point.
* `mem_curve`: if the orbits from `x ≠ x'` to `y` have the same momentum at `y`, then `y` lies on
  the orbit through `x` and `x'`.
* `volume_orbit`: an orbit has measure `0`, since `d ≥ 2`.
* `IsLog.phase`: the statement that Lemma 9 uses.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {W : Pos d → ℝ}

namespace C1

/-! ### Curves have measure `0` -/

/-- An orbit in the position space has measure `0`, if `d ≥ 2`. -/
theorem volume_orbit (hd : 2 ≤ d) (hW : IsPotential W) (z : Phase d) :
    volume (range fun t : ℝ => (flow W t z).1) = 0 := by
  have h1 : Differentiable ℝ fun t : ℝ => (flow W t z).1 := fun t =>
    ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t
      ((Dyn.IsPotential.isGlobalFlow hW).hasDerivAt t z)).differentiableAt
  have h2 := h1.dimH_range_le
  rw [Module.finrank_self] at h2
  have h3 : (volume : Measure (Pos d)) =
      Measure.addHaarScalarFactor volume (Measure.hausdorffMeasure (d : ℝ)) •
        (Measure.hausdorffMeasure (d : ℝ) : Measure (Pos d)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have h4 : (volume : Measure (Pos d)) ≪ Measure.hausdorffMeasure ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast, h3]
    exact Measure.smul_absolutelyContinuous
  refine measure_zero_of_dimH_lt h4 (h2.trans_lt ?_)
  have h5 : ((1 : ℕ) : ℝ≥0∞) < (d : ℕ) := Nat.cast_lt.2 (by omega)
  simpa using h5

/-! ### The inverse of the exponential map -/

/-- `dirz W x` is `C¹` away from `0`. -/
theorem contDiffAt_dirz (x : Pos d) {w : Pos d} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (dirz W x) w :=
  contDiffAt_const.prodMk
    ((contDiffAt_const.div (contDiffAt_norm ℝ hw) (norm_ne_zero_iff.2 hw)).smul contDiffAt_id)

theorem contDiff_flow_one (hW : IsPotential W) :
    ContDiff ℝ 1 fun q : ℝ × Phase d => flow W q.1 q.2 :=
  Dyn.contDiff_flow' hW (by exact_mod_cast Dyn.IsPotential.contDiffNat hW 2)

theorem contDiff_act_one (hW : IsPotential W) :
    ContDiff ℝ 1 fun q : ℝ × Phase d => act W q.1 q.2 :=
  Dyn.contDiff_act hW (by exact_mod_cast Dyn.IsPotential.contDiffNat hW 2)

theorem contDiffAt_expMap (hW : IsPotential W) (x : Pos d) {w : Pos d} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (Dyn.expMap W x) w := by
  have h1 : ContDiffAt ℝ 1 (fun w => (‖w‖, dirz W x w)) w :=
    (contDiffAt_norm ℝ hw).prodMk (contDiffAt_dirz x hw)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × Phase d => flow W q.1 q.2) (‖w‖, dirz W x w) :=
    (contDiff_flow_one hW).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun w => flow W ‖w‖ (dirz W x w)) w :=
    ContDiffAt.comp (g := fun q : ℝ × Phase d => flow W q.1 q.2)
      (f := fun w => (‖w‖, dirz W x w)) w h2 h1
  exact h3.fst

/-- The derivative of a map with `c |w-w'| ≤ |f w - f w'|` near `w` is bounded from below. -/
theorem le_norm_fderiv {f : Pos d → Pos d} {f' : Pos d →L[ℝ] Pos d} {w : Pos d} {c : ℝ}
    (hf : HasFDerivAt f f' w) (h : ∀ᶠ w' in 𝓝 w, c * ‖w' - w‖ ≤ ‖f w' - f w‖) (v : Pos d) :
    c * ‖v‖ ≤ ‖f' v‖ := by
  have h0 : HasDerivAt (fun s : ℝ => w + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have h1 : HasDerivAt (fun s : ℝ => f (w + s • v)) (f' v) 0 := by
    have hf' : HasFDerivAt f f' (w + (0 : ℝ) • v) := by simpa using hf
    exact hf'.comp_hasDerivAt (0 : ℝ) h0
  have h2 := h1.tendsto_slope_zero.norm
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      c * ‖v‖ ≤ ‖s⁻¹ • (f (w + (0 + s) • v) - f (w + (0 : ℝ) • v))‖ := by
    have h4 : Tendsto (fun s : ℝ => w + s • v) (𝓝[≠] 0) (𝓝 w) := by
      have := h0.continuousAt.tendsto
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h4.eventually h, self_mem_nhdsWithin] with s hs hs0
    have hs1 : 0 < |s| := abs_pos.2 hs0
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hs
    rw [zero_add, zero_smul, add_zero, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div,
      le_div_iff₀ hs1]
    linarith
  exact ge_of_tendsto h2 h3

/-- The derivative of `expMap W x` at a point of the ball is invertible. -/
theorem exists_equiv (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x : Pos d} (hx : ‖x‖ ≤ R) {w : Pos d} (hw : w ≠ 0) (hws : ‖w‖ < s) :
    ∃ e : Pos d ≃L[ℝ] Pos d, HasFDerivAt (Dyn.expMap W x) (e : Pos d →L[ℝ] Pos d) w := by
  have h1 := ((contDiffAt_expMap hW x hw).differentiableAt one_ne_zero).hasFDerivAt
  have h0 := Real.sqrt_pos.2 (hW.pos x)
  have h2 : ∀ᶠ w' in 𝓝 w, √(W x) * ‖w' - w‖ ≤ ‖Dyn.expMap W x w' - Dyn.expMap W x w‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hws)] with w' hw'
    exact hL.anti x hx (√(W x)) (by linarith) (by linarith) w' hw' w (mem_ball_zero_iff.2 hws)
  have h3 := le_norm_fderiv h1 h2
  have h4 : Function.Injective (fderiv ℝ (Dyn.expMap W x) w) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h5 := h3 v
      rw [hv, norm_zero] at h5
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h5 h0) (norm_nonneg _))
  let e : Pos d ≃ₗ[ℝ] Pos d :=
    LinearEquiv.ofInjectiveEndo (fderiv ℝ (Dyn.expMap W x) w).toLinearMap h4
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have he : (e.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d) = fderiv ℝ (Dyn.expMap W x) w :=
    ContinuousLinearMap.ext fun v => rfl
  rw [he]
  exact h1

/-- `y ↦ lg x y` is `C¹` near every `y ≠ x` that a short orbit from `x` reaches, and there
`lg x y' ≠ 0`. -/
theorem contDiffAt_lg (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x y : Pos d} (h : lg x y ≠ 0) :
    ContDiffAt ℝ 1 (lg x) y ∧ ∀ᶠ y' in 𝓝 y, lg x y' ≠ 0 := by
  obtain ⟨hx, hs, he, -⟩ := hL.spec h
  set w := lg x y with hw
  obtain ⟨e, hE⟩ := exists_equiv hW hL hx h hs
  have hC := contDiffAt_expMap hW x h
  have h1 := hC.to_localInverse hE one_ne_zero
  have h2 := hC.localInverse_apply_image hE one_ne_zero
  have h3 : ∀ᶠ y' in 𝓝 (Dyn.expMap W x w),
      Dyn.expMap W x (hC.localInverse hE one_ne_zero y') = y' :=
    (hC.hasStrictFDerivAt hE one_ne_zero).eventually_right_inverse
  have h4 : ∀ᶠ y' in 𝓝 (Dyn.expMap W x w), ‖hC.localInverse hE one_ne_zero y'‖ < s := by
    refine h1.continuousAt.norm.eventually_lt continuousAt_const ?_
    rw [h2]; exact hs
  rw [he] at h1 h3 h4
  have h5 : lg x =ᶠ[𝓝 y] hC.localInverse hE one_ne_zero := by
    filter_upwards [h3, h4] with y' h6 h7
    conv_lhs => rw [← h6]
    exact hL.inv x hx _ (mem_ball_zero_iff.2 h7)
  have h6 : ContDiffAt ℝ 1 (lg x) y := h1.congr_of_eventuallyEq h5
  exact ⟨h6, h6.continuousAt.eventually_ne h⟩

/-! ### The variation of the action -/

/-- A family of orbits of the same energy that start at the same point: the derivative of the
action is `⟨p, v⟩`, where `p` is the momentum and `v` the velocity of the end point. -/
theorem hasDerivAt_act_end (hW : IsPotential W) {τ : ℝ → ℝ} {ζ : ℝ → Phase d} {a s₀ : ℝ}
    {b : Phase d} {v : Pos d} (hτ : HasDerivAt τ a s₀) (hζ : HasDerivAt ζ b s₀) (h1 : b.1 = 0)
    (h2 : ⟪(ζ s₀).2, b.2⟫_ℝ = 0) (hv : HasDerivAt (fun s => (flow W (τ s) (ζ s)).1) v s₀) :
    HasDerivAt (fun s => act W (τ s) (ζ s)) ⟪(flow W (τ s₀) (ζ s₀)).2, v⟫_ℝ s₀ := by
  set t := τ s₀ with ht
  set z := ζ s₀ with hz
  have hq : HasDerivAt (fun s => (τ s, ζ s)) (a, b) s₀ := hτ.prodMk hζ
  have hΦ := Dyn.IsPotential.isGlobalFlow hW
  -- the end point
  have h3 : HasFDerivAt (fun q : ℝ × Phase d => flow W q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight (hamField W (flow W t z)) +
        (linFlow W t z).comp (.snd ℝ ℝ (Phase d))) (t, z) :=
    Dyn.hasFDerivAt_of_partial (((contDiff_flow_one hW).differentiable one_ne_zero) (t, z))
      (hΦ.hasDerivAt t z)
      (Dyn.differentiableAt_flow hΦ (Dyn.IsPotential.contDiff_field_one hW) t z).hasFDerivAt
  have h4 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s₀
    (HasFDerivAt.comp_hasDerivAt s₀ (f := fun s => (τ s, ζ s)) h3 hq)
  have h5 : v = (2 * a) • (flow W t z).2 + (linFlow W t z b).1 := by
    rw [hv.unique h4]
    simp [hamField, smul_smul, mul_comm]
  -- the action
  have h6 : HasFDerivAt (fun q : ℝ × Phase d => act W q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight (2 * ‖(flow W t z).2‖ ^ 2) +
        (fderiv ℝ (act W t) z).comp (.snd ℝ ℝ (Phase d))) (t, z) :=
    Dyn.hasFDerivAt_of_partial (((contDiff_act_one hW).differentiable one_ne_zero) (t, z))
      (Dyn.hasDerivAt_act hW t z) (Dyn.hasFDerivAt_act hW t z)
  have h7 := HasFDerivAt.comp_hasDerivAt s₀ (f := fun s => (τ s, ζ s)) h6 hq
  refine h7.congr_deriv ?_
  have h8 : omega (hamField W z) b = 0 := by
    simp [omega, hamField, h1, inner_smul_left, h2]
  have h9 := Dyn.fderiv_act hW t z b
  rw [h8, h1, inner_zero_right, mul_zero, sub_zero, add_zero] at h9
  rw [h5, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, h9]
  ring

/-- The momentum at `y` of the short orbit from `x` to `y`. -/
noncomputable def endp (W : Pos d → ℝ) (lg : Pos d → Pos d → Pos d) (x y : Pos d) : Pos d :=
  (flow W ‖lg x y‖ (dirz W x (lg x y))).2

/-- The derivative of the action with respect to the end point is the momentum. -/
theorem hasFDerivAt_Th (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x y : Pos d} (h : lg x y ≠ 0) :
    ContDiffAt ℝ 1 (Th W lg x) y ∧
      ∀ v, fderiv ℝ (Th W lg x) y v = ⟪endp W lg x y, v⟫_ℝ := by
  obtain ⟨h1, h2⟩ := contDiffAt_lg hW hL h
  have h3 : ContDiffAt ℝ 1 (fun y => ‖lg x y‖) y := h1.norm ℝ h
  have h4 : ContDiffAt ℝ 1 (fun y => dirz W x (lg x y)) y :=
    ContDiffAt.comp (g := dirz W x) (f := lg x) y (contDiffAt_dirz x h) h1
  have h5 : ContDiffAt ℝ 1 (Th W lg x) y := by
    have h6 : ContDiffAt ℝ 1 (fun y => (‖lg x y‖, dirz W x (lg x y))) y := h3.prodMk h4
    have h7 := ContDiffAt.comp (g := fun q : ℝ × Phase d => act W q.1 q.2) y
      (contDiff_act_one hW).contDiffAt h6
    have e : Th W lg x = (fun q : ℝ × Phase d => act W q.1 q.2) ∘
        fun y => (‖lg x y‖, dirz W x (lg x y)) := funext fun y => by
      simp only [Function.comp, Th]
    rw [e]
    exact h7
  refine ⟨h5, fun v => ?_⟩
  -- the line `y + r v`
  have hl : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hl0 : y + (0 : ℝ) • v = y := by simp
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), lg x (y + r • v) ≠ 0 := by
    have h6 := hl.continuousAt.tendsto
    rw [hl0] at h6
    exact h6.eventually h2
  have h6 : HasDerivAt (fun r : ℝ => Th W lg x (y + r • v)) (fderiv ℝ (Th W lg x) y v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Th W lg x) (f := fun r : ℝ => y + r • v)
      (by rw [hl0]; exact (h5.differentiableAt one_ne_zero).hasFDerivAt) hl
  have hτ : HasDerivAt (fun r : ℝ => ‖lg x (y + r • v)‖) (fderiv ℝ (fun y => ‖lg x y‖) y v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun y => ‖lg x y‖) (f := fun r : ℝ => y + r • v)
      (by rw [hl0]; exact (h3.differentiableAt one_ne_zero).hasFDerivAt) hl
  have hζ : HasDerivAt (fun r : ℝ => dirz W x (lg x (y + r • v)))
      (fderiv ℝ (fun y => dirz W x (lg x y)) y v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun y => dirz W x (lg x y))
      (f := fun r : ℝ => y + r • v)
      (by rw [hl0]; exact (h4.differentiableAt one_ne_zero).hasFDerivAt) hl
  set b := fderiv ℝ (fun y => dirz W x (lg x y)) y v with hb
  have hb1 : b.1 = 0 := by
    have h7 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζ
    exact h7.unique (hasDerivAt_const (0 : ℝ) x)
  have hb2 : ⟪(dirz W x (lg x (y + (0 : ℝ) • v))).2, b.2⟫_ℝ = 0 := by
    have h7 := ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hζ).norm_sq
    have h8 : HasDerivAt (fun _ : ℝ => W x) (2 * ⟪(dirz W x (lg x (y + (0 : ℝ) • v))).2, b.2⟫_ℝ)
        0 := by
      refine h7.congr_of_eventuallyEq ?_
      filter_upwards [hev] with r hr
      exact (norm_dirz_snd hW x hr).symm
    have h9 := h8.unique (hasDerivAt_const (0 : ℝ) (W x))
    linarith
  have hv : HasDerivAt (fun r : ℝ => (flow W ‖lg x (y + r • v)‖
      (dirz W x (lg x (y + r • v)))).1) v 0 := by
    refine hl.congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    exact (hL.spec hr).2.2.1
  have h7 := hasDerivAt_act_end hW hτ hζ hb1 hb2 hv
  rw [hl0] at h7
  exact h6.unique h7

/-! ### Equal momenta -/

/-- If the short orbits from `x` and from `x'` arrive at `y` with the same momentum, the first one
after a longer time, then `y` lies on the orbit from `x` in the direction of `x'`. -/
theorem mem_curve (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x x' y : Pos d} (h : lg x y ≠ 0) (h' : lg x' y ≠ 0)
    (hp : endp W lg x y = endp W lg x' y) (ht : ‖lg x' y‖ < ‖lg x y‖) :
    y ∈ range fun t : ℝ => (flow W t (dirz W x (lg x x'))).1 := by
  obtain ⟨hx, hs, he, -⟩ := hL.spec h
  obtain ⟨hx', hs', he', -⟩ := hL.spec h'
  have hΦ := Dyn.IsPotential.isGlobalFlow hW
  set z := dirz W x (lg x y) with hz
  set z' := dirz W x' (lg x' y) with hz'
  have h1 : flow W ‖lg x y‖ z = flow W ‖lg x' y‖ z' := by
    refine Prod.ext ?_ hp
    exact he.trans he'.symm
  have h2 : flow W (‖lg x y‖ - ‖lg x' y‖) z = z' := by
    rw [sub_eq_neg_add, hΦ.add, h1, Dyn.flow_neg_flow hW]
  have h3 := norm_dirz_snd hW x h
  have h4 := lg_eq hW hL h3 hx (sub_pos.2 ht) (by linarith [norm_nonneg (lg x' y)])
  rw [← hz, h2] at h4
  have h5 : dirz W x (lg x x') = z := by
    have h6 : lg x x' = ((‖lg x y‖ - ‖lg x' y‖) / ‖z.2‖) • z.2 := h4
    rw [h6]
    exact dirz_smul hW h3 (div_pos (sub_pos.2 ht) (norm_pos_iff.2 (snd_ne_zero hW h3)))
  refine ⟨‖lg x y‖, ?_⟩
  simp only [h5]
  exact he

/-- If the times are equal too, then the two orbits have the same initial point. -/
theorem norm_lg_ne (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x x' y : Pos d} (hne : x ≠ x') (h : lg x y ≠ 0) (h' : lg x' y ≠ 0)
    (hp : endp W lg x y = endp W lg x' y) : ‖lg x y‖ ≠ ‖lg x' y‖ := by
  intro ht
  have he := (hL.spec h).2.2.1
  have he' := (hL.spec h').2.2.1
  have h1 : flow W ‖lg x y‖ (dirz W x (lg x y)) = flow W ‖lg x' y‖ (dirz W x' (lg x' y)) :=
    Prod.ext (he.trans he'.symm) hp
  have h2 := congrArg (flow W (-‖lg x' y‖)) h1
  rw [ht, Dyn.flow_neg_flow hW, Dyn.flow_neg_flow hW] at h2
  exact hne (congrArg Prod.fst h2)

end C1

open C1

/-- **The property of the phase** in Lemma 9.  For `x ≠ x'` the difference of the actions of the
orbits from `y` to `x` and from `y` to `x'` is, as a function of `y`, continuously differentiable
with a non-zero derivative, for almost every `y`.  The derivative of `y ↦ Th W lg y x` is the
momentum at `y` of the orbit from `x` to `y`; if the two momenta are equal, then `y` lies on one of
two curves, which have measure `0` because `d ≥ 2`. -/
theorem IsLog.phase (hd : 2 ≤ d) (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {x x' : Pos d} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hne : x ≠ x') :
    ∀ᵐ y : Pos d, ‖y‖ < R → lg y x ≠ 0 → lg y x' ≠ 0 →
      ContDiffAt ℝ 1 (fun y => Th W lg y x - Th W lg y x') y ∧
      fderiv ℝ (fun y => Th W lg y x - Th W lg y x') y ≠ 0 := by
  have hN1 := compl_mem_ae_iff.2 (volume_orbit hd hW (dirz W x (lg x x')))
  have hN2 := compl_mem_ae_iff.2 (volume_orbit hd hW (dirz W x' (lg x' x)))
  filter_upwards [hN1, hN2] with y h1 h2 hy h3 h4
  -- exchange of the end points
  have h5 : lg x y ≠ 0 := by
    rw [← norm_ne_zero_iff, (hL.symm hW hx hy.le).1]; exact norm_ne_zero_iff.2 h3
  have h6 : lg x' y ≠ 0 := by
    rw [← norm_ne_zero_iff, (hL.symm hW hx' hy.le).1]; exact norm_ne_zero_iff.2 h4
  obtain ⟨h7, h8⟩ := hasFDerivAt_Th hW hL h5
  obtain ⟨h9, h10⟩ := hasFDerivAt_Th hW hL h6
  have h11 : (fun y => Th W lg y x - Th W lg y x') =ᶠ[𝓝 y]
      fun y => Th W lg x y - Th W lg x' y := by
    filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show y ∈ (fun y : Pos d => ‖y‖) ⁻¹' Iio R from hy)] with y' hy'
    have hy'' : ‖y'‖ ≤ R := le_of_lt hy'
    rw [(hL.symm hW hx hy'').2.1, (hL.symm hW hx' hy'').2.1]
  refine ⟨(h7.sub h9).congr_of_eventuallyEq h11, fun h0 => ?_⟩
  rw [h11.fderiv_eq, fderiv_fun_sub (h7.differentiableAt one_ne_zero)
    (h9.differentiableAt one_ne_zero)] at h0
  have hp : endp W lg x y = endp W lg x' y := by
    refine ext_inner_right ℝ fun v => ?_
    have h12 := congrArg (fun L : Pos d →L[ℝ] ℝ => L v) h0
    simp only [sub_apply, zero_apply, h8, h10] at h12
    exact sub_eq_zero.1 h12
  rcases lt_or_gt_of_ne (norm_lg_ne hW hL hne h5 h6 hp) with ht | ht
  · exact h2 (mem_curve hW hL h6 h5 hp.symm ht)
  · exact h1 (mem_curve hW hL h5 h6 hp ht)

end NextOrder.OneTheorem.Upper

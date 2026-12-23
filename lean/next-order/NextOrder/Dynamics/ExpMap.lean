module

public import NextOrder.Dynamics.Compare
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# The map from velocities to positions for short times

For a position `x` the map `E_x(w) = X(|w|, x, √W(x) w/|w|)` sends `w` to the position at the time
`|w|` of the orbit on the energy surface that starts at `x` in the direction `w/|w|`.

* `antilipschitz_expMap`: for `x` in a compact set and `|w|, |w'| < s`,
  `|E_x(w) - E_x(w')| ≥ √W(x) |w - w'|`.
* `lintegral_expMap_le`: `∫_{|w|<s} ψ(E_x(w)) dw ≤ W(x)^{-d/2} ∫ ψ`.

The second statement follows from the first one by the behaviour of the Hausdorff measure under
Lipschitz maps.  No Jacobian is computed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- The map `E_x(w) = X(|w|, x, √W(x) w/|w|)`. -/
noncomputable def expMap (W : Pos d → ℝ) (x w : Pos d) : Pos d :=
  (flow W ‖w‖ (x, (√(W x) / ‖w‖) • w)).1

namespace Seg

/-! ### Volume of preimages -/

/-- If `c |w-w'| ≤ |f w - f w'|` on `A`, then `|A ∩ f⁻¹(B)| ≤ c^{-d} |B|`. -/
theorem volume_inter_preimage_le {c : ℝ} (hc : 0 < c) {f : Pos d → Pos d} {A : Set (Pos d)}
    (h : ∀ w ∈ A, ∀ w' ∈ A, c * ‖w - w'‖ ≤ ‖f w - f w'‖) (B : Set (Pos d)) :
    volume (A ∩ f ⁻¹' B) ≤ ENNReal.ofReal (c⁻¹ ^ d) * volume B := by
  classical
  have hinj : InjOn f A := fun w hw w' hw' hf => by
    have h1 := h w hw w' hw'
    rw [hf, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ = 0 := le_antisymm (by
      by_contra h3
      exact absurd h1 (not_le.2 (mul_pos hc (not_le.1 h3)))) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  set g : Pos d → Pos d := Function.invFunOn f A with hg
  have hgf : ∀ w ∈ A, g (f w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  set K : ℝ≥0 := Real.toNNReal c⁻¹ with hK
  have hL : LipschitzOnWith K g (f '' (A ∩ f ⁻¹' B)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    rw [hgf w hw.1, hgf w' hw'.1, dist_eq_norm, dist_eq_norm]
    rw [hK, Real.coe_toNNReal _ (inv_pos.2 hc).le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h w hw.1 w' hw'.1
  have himg : g '' (f '' (A ∩ f ⁻¹' B)) = A ∩ f ⁻¹' B := by
    rw [image_image]
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      simp only
      rwa [hgf w' hw'.1]
    · exact fun hw => ⟨w, hw, hgf w hw.1⟩
  have h1 := hL.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [himg] at h1
  have h2 : (volume : Measure (Pos d)) =
      Measure.addHaarScalarFactor volume (Measure.hausdorffMeasure (d : ℝ)) •
        (Measure.hausdorffMeasure (d : ℝ) : Measure (Pos d)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set k := Measure.addHaarScalarFactor (volume : Measure (Pos d))
    (Measure.hausdorffMeasure (d : ℝ)) with hk
  have h3 : ∀ S : Set (Pos d), volume S = (k : ℝ≥0∞) *
      (Measure.hausdorffMeasure (d : ℝ) : Measure (Pos d)) S := fun S => by
    conv_lhs => rw [h2]
    rfl
  have h4 : ((K : ℝ≥0∞) ^ (d : ℝ)) = ENNReal.ofReal (c⁻¹ ^ d) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (inv_pos.2 hc).le]
    rfl
  rw [h4] at h1
  rw [h3, h3, mul_left_comm]
  gcongr
  refine h1.trans ?_
  gcongr
  rintro _ ⟨w, hw, rfl⟩
  exact hw.2

/-- The image under `f` of Lebesgue measure on `A` is at most `c^{-d} dx`, if
`c |w-w'| ≤ |f w - f w'|` on `A`. -/
theorem map_restrict_le {c : ℝ} (hc : 0 < c) {f : Pos d → Pos d} (hf : Measurable f)
    {A : Set (Pos d)} (hA : MeasurableSet A)
    (h : ∀ w ∈ A, ∀ w' ∈ A, c * ‖w - w'‖ ≤ ‖f w - f w'‖) :
    (volume.restrict A).map f ≤ ENNReal.ofReal (c⁻¹ ^ d) • (volume : Measure (Pos d)) := by
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.map_apply hf hB, Measure.restrict_apply' hA, inter_comm]
  exact volume_inter_preimage_le hc h B

/-! ### The estimate for the flow -/

/-- `y(t,z) = X(t,z) - x - 2tp` satisfies `|y(t,z) - y(t,z')| ≤ 2C t² |z-z'|` and
`|y(t,z) - y(t',z)| ≤ 2C |t-t'| max(t,t')` for `t, t' ∈ [0,1]` and `z, z'` in a ball. -/
theorem exists_second_order (hW : IsPotential W) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : Phase d) R,
      ∀ z' ∈ Metric.closedBall (0 : Phase d) R,
      ‖((flow W t z).1 - z.1 - (2 * t) • z.2) - ((flow W t z').1 - z'.1 - (2 * t) • z'.2)‖ ≤
        2 * C * t ^ 2 * ‖z - z'‖) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) t, ∀ z ∈ Metric.closedBall (0 : Phase d) R,
      ‖((flow W t z).1 - z.1 - (2 * t) • z.2) - ((flow W t' z).1 - z.1 - (2 * t') • z.2)‖ ≤
        2 * C * t * (t - t') := by
  have hΦ : ContDiff ℝ 1 fun q : ℝ × Phase d => flow W q.1 q.2 :=
    contDiff_flow' hW (by exact_mod_cast hW.contDiffNat 2)
  have hg : ContDiff ℝ 1 (gradient W) :=
    (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp
      ((hW.contDiffNat 2).fderiv_right (by norm_num))
  have hcvx : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Phase d) R) :=
    (convex_Icc _ _).prod (convex_closedBall _ _)
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Phase d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C₁, h₁⟩ := (contDiff_snd.comp hΦ).contDiffOn.exists_lipschitzOnWith one_ne_zero
    hcvx hcpt
  obtain ⟨C₂, h₂⟩ := (hg.comp (contDiff_fst.comp hΦ)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    hcvx hcpt
  have h0 := hW.isGlobalFlow.zero
  have hd1 : ∀ z s, HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • (flow W s z).2) s := fun z s =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s
      (hW.isGlobalFlow.hasDerivAt s z)
  have hd2 : ∀ z s, HasDerivAt (fun s => (flow W s z).2) (gradient W (flow W s z).1) s := fun z s =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt s
      (hW.isGlobalFlow.hasDerivAt s z)
  have hy : ∀ z s, HasDerivAt (fun s => (flow W s z).1 - z.1 - (2 * s) • z.2)
      ((2 : ℝ) • ((flow W s z).2 - z.2)) s := fun z s => by
    refine (((hd1 z s).sub_const z.1).sub
      (((hasDerivAt_id s).const_mul (2 : ℝ)).smul_const z.2)).congr_deriv ?_
    simp [smul_sub]
  refine ⟨max C₁ C₂, by positivity, fun t ht z hz z' hz' => ?_, fun t ht t' ht' z hz => ?_⟩
  · -- the momenta
    have h3 : ∀ s ∈ Icc (0 : ℝ) t,
        ‖((flow W s z).2 - z.2) - ((flow W s z').2 - z'.2)‖ ≤ C₂ * ‖z - z'‖ * s := by
      intro s hs
      have h4 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := C₂ * ‖z - z'‖)
        (fun r _ => ((hd2 z r).sub (hd2 z' r)).hasDerivWithinAt)
        (fun r hr => ?_) ⟨le_rfl, ht.1⟩ hs
      · simp only [sub_zero] at h4
        rw [Real.norm_eq_abs, abs_of_nonneg hs.1] at h4
        refine (congrArg norm ?_).trans_le h4
        simp only [Pi.sub_apply, h0]
        abel
      · have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
        have h5 := h₂.dist_le_mul (r, z) ⟨hr1, hz⟩ (r, z') ⟨hr1, hz'⟩
        rw [dist_eq_norm, Prod.dist_eq] at h5
        simpa [dist_eq_norm] using h5
    have h4 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 2 * (C₂ * ‖z - z'‖ * t))
      (fun r _ => ((hy z r).sub (hy z' r)).hasDerivWithinAt)
      (fun r hr => ?_) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    · simp only [Pi.sub_apply, h0, sub_zero, sub_self, mul_zero, zero_smul] at h4
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at h4
      refine h4.trans ?_
      have : (C₂ : ℝ) ≤ max (C₁ : ℝ) C₂ := le_max_right _ _
      calc 2 * (C₂ * ‖z - z'‖ * t) * t = 2 * C₂ * t ^ 2 * ‖z - z'‖ := by ring
        _ ≤ _ := by gcongr
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      refine mul_le_mul_of_nonneg_left ((h3 r hr).trans ?_) zero_le_two
      gcongr
      exact hr.2
  · have h4 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 2 * (C₁ * t)) (fun r _ => (hy z r).hasDerivWithinAt)
      (fun r hr => ?_) ht' ⟨ht'.1.trans ht'.2, le_rfl⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht'.2)] at h4
      refine h4.trans ?_
      have : (C₁ : ℝ) ≤ max (C₁ : ℝ) C₂ := le_max_left _ _
      have := ht.1
      have := sub_nonneg.2 ht'.2
      calc 2 * (C₁ * t) * (t - t') = 2 * C₁ * t * (t - t') := by ring
        _ ≤ _ := by gcongr
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h5 := h₁.dist_le_mul (r, z) ⟨⟨hr.1, hr.2.trans ht.2⟩, hz⟩
        (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩
      rw [dist_eq_norm, Prod.dist_eq] at h5
      simp only [Function.comp, h0, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at h5
      rw [max_eq_left hr.1] at h5
      exact h5.trans (by gcongr; exact hr.2)

/-- E5a for `|w'| ≤ |w|`. -/
theorem expMap_aux {C s a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hs : 2 * C * s * (1 + 2 * a) ≤ a)
    {y : ℝ → Pos d → Pos d} {E : Pos d → Pos d} {x : Pos d}
    (hE : ∀ w, E w = x + (2 * a) • w + y ‖w‖ ((a / ‖w‖) • w))
    {w w' : Pos d} (hw : ‖w‖ < s) (hww : ‖w'‖ ≤ ‖w‖)
    (h1 : ‖y ‖w‖ ((a / ‖w‖) • w) - y ‖w'‖ ((a / ‖w‖) • w)‖ ≤ 2 * C * ‖w‖ * (‖w‖ - ‖w'‖))
    (h2 : ‖y ‖w'‖ ((a / ‖w‖) • w) - y ‖w'‖ ((a / ‖w'‖) • w')‖ ≤
      2 * C * ‖w'‖ ^ 2 * ‖(a / ‖w‖) • w - (a / ‖w'‖) • w'‖) :
    a * ‖w - w'‖ ≤ ‖E w - E w'‖ := by
  have h3 : ‖w‖ - ‖w'‖ ≤ ‖w - w'‖ := norm_sub_norm_le _ _
  have h4 : ‖w'‖ * ‖(a / ‖w‖) • w - (a / ‖w'‖) • w'‖ ≤ 2 * a * ‖w - w'‖ := by
    rcases eq_or_ne w' 0 with h0 | h0
    · subst h0; simp; positivity
    have hn' : 0 < ‖w'‖ := norm_pos_iff.2 h0
    have hn : 0 < ‖w‖ := hn'.trans_le hww
    have e1 : ‖w'‖ * ‖(a / ‖w‖) • w - (a / ‖w'‖) • w'‖ =
        ‖a • (w - w') - (a * (‖w‖ - ‖w'‖) / ‖w‖) • w‖ := by
      rw [← abs_of_pos hn', ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, smul_smul,
        Real.norm_eq_abs, abs_of_pos hn']
      congr 1
      rw [show ‖w'‖ * (a / ‖w'‖) = a by field_simp,
        show a * (‖w‖ - ‖w'‖) / ‖w‖ = a - ‖w'‖ * (a / ‖w‖) by field_simp]
      module
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg ha.le (sub_nonneg.2 hww)) hn.le),
      div_mul_cancel₀ _ hn.ne']
    nlinarith
  set u := y ‖w‖ ((a / ‖w‖) • w) with hu
  set u' := y ‖w'‖ ((a / ‖w'‖) • w') with hu'
  set v := y ‖w'‖ ((a / ‖w‖) • w) with hv
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hw.le
  have h5 : ‖u - u'‖ ≤ a * ‖w - w'‖ := by
    have e : u - u' = (u - v) + (v - u') := by abel
    have h6 : 2 * C * ‖w‖ * (‖w‖ - ‖w'‖) ≤ 2 * C * s * ‖w - w'‖ := by
      have := sub_nonneg.2 hww
      gcongr
    have h7 : 2 * C * ‖w'‖ ^ 2 * ‖(a / ‖w‖) • w - (a / ‖w'‖) • w'‖ ≤
        2 * C * s * (2 * a * ‖w - w'‖) := by
      calc _ = 2 * C * ‖w'‖ * (‖w'‖ * ‖(a / ‖w‖) • w - (a / ‖w'‖) • w'‖) := by ring
        _ ≤ _ := by
          have := hww.trans hw.le
          gcongr
    rw [e]
    calc _ ≤ ‖u - v‖ + ‖v - u'‖ := norm_add_le _ _
      _ ≤ 2 * C * s * (1 + 2 * a) * ‖w - w'‖ := by linarith
      _ ≤ _ := by gcongr
  have h8 : E w - E w' = (2 * a) • (w - w') + (u - u') := by
    rw [hE w, hE w', smul_sub]; abel
  rw [h8]
  have h9 := norm_sub_le_norm_add ((2 * a) • (w - w')) (u - u')
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * a)] at h9
  linarith

end Seg

open Seg in
/-- **E5a.**  For `x` in a compact set and short times the map `E_x` is injective, and
`|E_x(w) - E_x(w')| ≥ √W(x) |w - w'|`. -/
theorem antilipschitz_expMap (hW : NextOrder.IsPotential W) {K : Set (Pos d)} (hK : IsCompact K) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
      √(W x) * ‖w - w'‖ ≤ ‖expMap W x w - expMap W x w'‖ := by
  replace hW : IsPotential W := hW
  have hsq : Continuous fun x => √(W x) := hW.continuous.sqrt
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hsq.continuousOn
    (fun x _ => Real.sqrt_pos.2 (hW.pos x))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hsq.continuousOn
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := Pos d)).continuousOn
  obtain ⟨C, hC, h1, h2⟩ := exists_second_order hW (max M' M)
  set s : ℝ := min 1 (m / (2 * (C + 1) * (1 + 2 * m))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have key : ∀ x ∈ K, 2 * C * s * (1 + 2 * √(W x)) ≤ √(W x) := fun x hx => by
    have h3 : m ≤ √(W x) := hmK x hx
    have h4 : s * (2 * (C + 1) * (1 + 2 * m)) ≤ m := (le_div_iff₀ (by positivity)).1
      (min_le_right _ _)
    have h5 : 2 * C * s * (1 + 2 * m) ≤ m := by nlinarith [mul_pos hs0 hm]
    have h6 : 4 * C * s ≤ 1 := by
      by_contra hcon
      nlinarith [mul_nonneg hC hs0.le]
    nlinarith
  refine ⟨s, ⟨hs0, hs1⟩, fun x hx => ?_⟩
  -- the case `|w'| ≤ |w|`
  have main : ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s, ‖w'‖ ≤ ‖w‖ →
      √(W x) * ‖w - w'‖ ≤ ‖expMap W x w - expMap W x w'‖ := by
    intro w hw w' hw' hww
    rw [mem_ball_zero_iff] at hw hw'
    have hz : ∀ w : Pos d, ((x, (√(W x) / ‖w‖) • w) : Phase d) ∈
        Metric.closedBall (0 : Phase d) (max M' M) := fun w => by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le_max (hM' x hx) ?_
      rw [norm_smul, norm_div, norm_norm]
      rcases eq_or_ne w 0 with h0 | h0
      · subst h0; simpa using (norm_nonneg _).trans (hM x hx)
      · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]; exact hM x hx
    refine expMap_aux hC (Real.sqrt_pos.2 (hW.pos x)) (key x hx)
      (y := fun t p => (flow W t (x, p)).1 - x - (2 * t) • p) (x := x) (fun w => ?_) hw hww ?_ ?_
    · rcases eq_or_ne w 0 with h0 | h0
      · subst h0; simp [expMap]
      · have e : (2 * ‖w‖) • ((√(W x) / ‖w‖) • w) = (2 * √(W x)) • w := by
          rw [smul_smul]
          congr 1
          have := norm_ne_zero_iff.2 h0
          field_simp
        simp only [expMap, e]
        abel
    · exact h2 ‖w‖ ⟨norm_nonneg _, hw.le.trans hs1⟩ ‖w'‖ ⟨norm_nonneg _, hww⟩ _ (hz w)
    · refine (h1 ‖w'‖ ⟨norm_nonneg _, hw'.le.trans hs1⟩ _ (hz w) _ (hz w')).trans_eq ?_
      congr 1
      simp [Prod.norm_def]
  intro w hw w' hw'
  rcases le_total ‖w'‖ ‖w‖ with h | h
  · exact main w hw w' hw' h
  · rw [norm_sub_rev w, norm_sub_rev (expMap W x w)]
    exact main w' hw' w hw h

theorem measurable_expMap (hW : IsPotential W) (x : Pos d) : Measurable (expMap W x) := by
  have h1 : Measurable fun w : Pos d =>
      ((‖w‖, (x, (√(W x) / ‖w‖) • w)) : ℝ × Phase d) := by fun_prop
  exact (hW.isGlobalFlow.cont.measurable.comp h1).fst

/-- The image of Lebesgue measure on the ball `|w| < s` under `E_x` is at most `W(x)^{-d/2} dy`. -/
theorem map_expMap_le (hW : IsPotential W) {x : Pos d} {s : ℝ}
    (h : ∀ w ∈ Metric.ball (0 : Pos d) s, ∀ w' ∈ Metric.ball (0 : Pos d) s,
      √(W x) * ‖w - w'‖ ≤ ‖expMap W x w - expMap W x w'‖) :
    (volume.restrict (Metric.ball (0 : Pos d) s)).map (expMap W x) ≤
      ENNReal.ofReal (W x ^ (-(d : ℝ) / 2)) • (volume : Measure (Pos d)) := by
  have h1 := Seg.map_restrict_le (Real.sqrt_pos.2 (hW.pos x)) (measurable_expMap hW x)
    measurableSet_ball h
  have h2 : (√(W x))⁻¹ ^ d = W x ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hW.pos x).le, ← Real.rpow_mul_natCast (hW.pos x).le]
    congr 1
    ring
  rwa [h2] at h1

/-- **E5a, consequence.**  `∫_{|w|<s} ψ(E_x(w)) dw ≤ W(x)^{-d/2} ∫ ψ` for `x ∈ K` and Borel
functions `ψ ≥ 0`. -/
theorem lintegral_expMap_le (hW : NextOrder.IsPotential W) {K : Set (Pos d)} (hK : IsCompact K) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ψ : Pos d → ℝ≥0∞, Measurable ψ →
      ∫⁻ w in Metric.ball (0 : Pos d) s, ψ (expMap W x w) ≤
        ENNReal.ofReal (W x ^ (-(d : ℝ) / 2)) * ∫⁻ y, ψ y := by
  obtain ⟨s, hs, h⟩ := antilipschitz_expMap hW hK
  refine ⟨s, hs, fun x hx ψ hψ => ?_⟩
  have h1 := lintegral_mono' (map_expMap_le hW (h x hx)) (le_refl ψ)
  rwa [lintegral_map hψ (measurable_expMap hW x), lintegral_smul_measure, smul_eq_mul] at h1

end NextOrder.Dyn

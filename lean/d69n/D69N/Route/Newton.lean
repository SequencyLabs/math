/-
D69N formalization, node K8: Newton's theorem for the hydrogen density.  Everything is proved.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.HydrogenTrial
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Newton's theorem for the hydrogen density

`K8_NewtonHydrogen_holds`: for `φ(z)² = e^{-2|z|}/π` and `x ≠ 0`,
`∫ φ(z)²/|x - z| dz = 1/|x| - e^{-2|x|} (1 + 1/|x|)`, and for the density cut off to the ball of
radius `b` the error is at most `(18 + 4e) e^{-b}`.

The proof is a direct computation; no other node is used (in particular not K7).

1. The potential of a ball, `K8.integral_ballFun`: rotate `x` to the first axis
   (`Submodule.reflection_sub`), cut the ball into discs orthogonal to the axis (`K8.split`), use
   the potential `2π ((c² + t)^{1/2} - |c|)` of a disc on its axis (`K8.integral_disc`), and
   integrate over the discs (`K8.integral_slices`).  The result is `4π s³/(3|x|)` for `s ≤ |x|` and
   `2π (s² - |x|²/3)` for `s ≥ |x|`.
2. The density is a superposition of balls: `φ(z)² = ∫_{s > |z|} (2/π) e^{-2s} ds`
   (`K8.integral_cake`).  Fubini's theorem and two integrals in `s` give the first part.
3. Outside the ball of radius `b` one has `φ(y)² ≤ π⁻¹ e^{-b} e^{-|y|}`; so the second part follows
   from the first.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace K8

/-- `∫₀^ρ r (c² + r²)^(-1/2) dr = (c² + ρ²)^(1/2) - |c|`. -/
theorem integral_disc_radial (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ r in (0 : ℝ)..ρ, r / √(c ^ 2 + r ^ 2) = √(c ^ 2 + ρ ^ 2) - |c| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ
    (f := fun r => √(c ^ 2 + r ^ 2)) (f' := fun r => r / √(c ^ 2 + r ^ 2)) (by fun_prop) ?_ ?_
  · rw [h]
    simp [Real.sqrt_sq_eq_abs]
  · intro r hr
    have hr0 : 0 < c ^ 2 + r ^ 2 := by
      have := hr.1
      positivity
    have h1 : HasDerivAt (fun r : ℝ => c ^ 2 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (c ^ 2)
    refine (h1.sqrt hr0.ne').congr_deriv ?_
    have := Real.sqrt_pos.2 hr0
    field_simp
  · refine intervalIntegrable_const (c := (1 : ℝ)) |>.mono_fun
      (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_one]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg c])) (Real.sqrt_nonneg _)

/-- Polar coordinates in the plane. -/
theorem integral_comp_norm_E2 (f : ℝ → ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin 2), f ‖w‖ = 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) f
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [finrank_euclideanSpace_fin, h2] at h
  rw [h]
  simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  ring

/-- The Coulomb potential of a disc on its axis. -/
theorem integral_disc (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ w : EuclideanSpace ℝ (Fin 2), (if ‖w‖ ^ 2 < t then 1 / √(c ^ 2 + ‖w‖ ^ 2) else 0)
      = 2 * Real.pi * (√(c ^ 2 + t) - |c|) := by
  rw [integral_comp_norm_E2 (fun r => if r ^ 2 < t then 1 / √(c ^ 2 + r ^ 2) else 0)]
  have h := integral_disc_radial c (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt ht, intervalIntegral.integral_of_le (Real.sqrt_nonneg t),
    integral_Ioc_eq_integral_Ioo] at h
  rw [← h, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 2
  funext r
  by_cases h0 : 0 < r
  · have e : r ^ 2 < t ↔ r < √t := (Real.lt_sqrt h0.le).symm
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h0, e, true_and, ite_true]
    split_ifs
    · ring
    · ring
  · simp [Set.indicator, h0]

/-- `t |t|` is differentiable everywhere, with derivative `2 |t|`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs h.ne)).congr_deriv ?_
    simp only [id, abs_of_neg h, sign_neg h, SignType.coe_neg_one]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |(0 : ℝ)|)) := by
      have : Filter.Tendsto (fun t : ℝ => |t|) (nhds 0) (nhds |(0 : ℝ)|) :=
        continuous_abs.tendsto 0
      rw [abs_zero] at this ⊢
      rw [mul_zero]
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs h.ne')).congr_deriv ?_
    simp only [id, abs_of_pos h, sign_pos h, SignType.coe_one]
    ring

/-- The sum of the disc potentials of a ball. -/
theorem integral_slices {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ∫ a in (-s)..s, (√((R - a) ^ 2 + (s ^ 2 - a ^ 2)) - |R - a|)
      = ((R + s) ^ 3 - |R - s| ^ 3) / (3 * R)
        - ((R + s) ^ 2 - (R - s) * |R - s|) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -s) (b := s) (by linarith)
    (f := fun a => -((s ^ 2 + R ^ 2 - 2 * R * a) * √(s ^ 2 + R ^ 2 - 2 * R * a)) / (3 * R)
      + (R - a) * |R - a| / 2)
    (f' := fun a => √((R - a) ^ 2 + (s ^ 2 - a ^ 2)) - |R - a|) (by fun_prop) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [h]
    have e1 : s ^ 2 + R ^ 2 - 2 * R * s = (R - s) ^ 2 := by ring
    have e2 : s ^ 2 + R ^ 2 - 2 * R * -s = (R + s) ^ 2 := by ring
    rw [e1, e2, Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity), sub_neg_eq_add,
      abs_of_pos (by positivity : 0 < R + s), ← sq_abs (R - s)]
    ring
  · intro a ha
    have hu : 0 < s ^ 2 + R ^ 2 - 2 * R * a := by
      nlinarith [sq_nonneg (R - s), mul_pos hR (sub_pos.2 ha.2)]
    have e : (R - a) ^ 2 + (s ^ 2 - a ^ 2) = s ^ 2 + R ^ 2 - 2 * R * a := by ring
    have h1 : HasDerivAt (fun a : ℝ => s ^ 2 + R ^ 2 - 2 * R * a) (-(2 * R)) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 * R)).const_sub (s ^ 2 + R ^ 2)
    have h2 := h1.mul (h1.sqrt hu.ne')
    have h3 : HasDerivAt (fun a : ℝ => R - a) (-1) a := by
      simpa using (hasDerivAt_id a).const_sub R
    have h4 := (hasDerivAt_mul_abs (R - a)).comp a h3
    refine ((h2.neg.div_const (3 * R)).add (h4.div_const 2)).congr_deriv ?_
    rw [e]
    have h5 := Real.sqrt_pos.2 hu
    have h6 := Real.sq_sqrt hu.le
    set u := √(s ^ 2 + R ^ 2 - 2 * R * a)
    rw [← h6]
    field_simp
    ring

/-- Cartesian coordinates `z = (a, w)`, `a ∈ ℝ`, `w ∈ ℝ²`. -/
noncomputable def split : E3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem measurePreserving_split : MeasurePreserving split volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2)))

theorem split_fst (z : E3) : (split z).1 = z 0 := rfl

theorem norm_split_snd_sq (z : E3) : ‖(split z).2‖ ^ 2 = z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_sq_eq_split (z : E3) : ‖z‖ ^ 2 = (split z).1 ^ 2 + ‖(split z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, norm_split_snd_sq, split_fst]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem norm_axis_sub_sq (R : ℝ) (z : E3) :
    ‖R • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - z‖ ^ 2
      = (R - (split z).1) ^ 2 + ‖(split z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, norm_split_snd_sq, split_fst]
  simp [sq_abs]
  ring

/-- The function `z ↦ 1/|x - z|` cut off to the ball `|z| < s`; its integral is the Coulomb
potential of the ball at `x`. -/
noncomputable def ballFun (s : ℝ) (x z : E3) : ℝ := if ‖z‖ < s then 1 / ‖x - z‖ else 0

theorem integrable_ballFun (s : ℝ) (x : E3) : Integrable (ballFun s x) := by
  have h := (integrable_exp_neg_mul_norm_sub_div one_pos 0 x).const_mul (Real.exp s)
  have m : Measurable (ballFun s x) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
      measurable_const
  refine h.mono' m.aestronglyMeasurable (.of_forall fun z => ?_)
  unfold ballFun
  split_ifs with hz
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_sub_rev, ← mul_div_assoc,
      ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.one_le_exp ?_) (norm_nonneg _)
    rw [sub_zero, one_mul]
    linarith
  · rw [norm_zero]
    positivity

/-- The Coulomb potential of a ball at a point of the axis. -/
theorem integral_ballFun_axis {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ∫ z, ballFun s (R • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) z
      = 2 * Real.pi * (((R + s) ^ 3 - |R - s| ^ 3) / (3 * R)
        - ((R + s) ^ 2 - (R - s) * |R - s|) / 2) := by
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    if ‖p.2‖ ^ 2 < s ^ 2 - p.1 ^ 2 then 1 / √((R - p.1) ^ 2 + ‖p.2‖ ^ 2) else 0 with hF
  have e : ∀ z, ballFun s (R • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) z = F (split z) := by
    intro z
    simp only [hF, ballFun]
    rw [← norm_axis_sub_sq, Real.sqrt_sq (norm_nonneg _)]
    have : ‖z‖ < s ↔ ‖(split z).2‖ ^ 2 < s ^ 2 - (split z).1 ^ 2 := by
      rw [← sq_lt_sq₀ (norm_nonneg z) hs.le, norm_sq_eq_split]
      constructor <;> intro h <;> linarith
    simp only [this]
  have hi : Integrable F := by
    have h := integrable_ballFun s (R • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [funext e] at h
    exact (measurePreserving_split.integrable_comp_emb split.measurableEmbedding).1 h
  rw [integral_congr_ae (.of_forall e), measurePreserving_split.integral_comp' F,
    Measure.volume_eq_prod, integral_prod _ hi]
  have h1 : ∀ a, ∫ w, F (a, w)
      = (Set.Ioc (-s) s).indicator
        (fun a => 2 * Real.pi * (√((R - a) ^ 2 + (s ^ 2 - a ^ 2)) - |R - a|)) a := by
    intro a
    simp only [hF]
    by_cases ha : a ∈ Set.Ioc (-s) s
    · rw [Set.indicator_of_mem ha]
      exact integral_disc (R - a) (by nlinarith [ha.1, ha.2])
    · rw [Set.indicator_of_notMem ha]
      have h2 : ∀ w : EuclideanSpace ℝ (Fin 2), ¬ ‖w‖ ^ 2 < s ^ 2 - a ^ 2 := by
        intro w hw
        have h3 : a ^ 2 < s ^ 2 := by nlinarith [sq_nonneg ‖w‖]
        have h4 := abs_lt_of_sq_lt_sq' h3 hs.le
        exact ha ⟨h4.1, h4.2.le⟩
      simp [h2]
  rw [integral_congr_ae (.of_forall h1), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    integral_slices hR hs]

/-- **Newton's theorem for a ball.**  The Coulomb potential of the ball of radius `s` at `x ≠ 0`. -/
theorem integral_ballFun {x : E3} (hx : x ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∫ z, ballFun s x z
      = 2 * Real.pi * (((‖x‖ + s) ^ 3 - |‖x‖ - s| ^ 3) / (3 * ‖x‖)
        - ((‖x‖ + s) ^ 2 - (‖x‖ - s) * |‖x‖ - s|) / 2) := by
  rw [← integral_ballFun_axis (norm_pos_iff.2 hx) hs]
  set e : E3 := ‖x‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he
  have hn : ‖e‖ = ‖x‖ := by simp [he, norm_smul]
  let O : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (e - x))ᗮ.reflection
  have hO : O e = x := Submodule.reflection_sub hn
  have hp : MeasurePreserving O volume volume := O.measurePreserving
  rw [← hp.integral_comp O.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ballFun, O.norm_map]
  rw [← hO, ← map_sub, O.norm_map]

/-! ## Layer cake -/

theorem hyd_sq (z : E3) : hyd z ^ 2 = Real.pi⁻¹ * Real.exp (-(2 * ‖z‖)) := by
  rw [hyd, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul, div_eq_inv_mul]
  congr 3
  push_cast
  ring

theorem integrable_sq : Integrable fun z => hyd z ^ 2 := by
  refine ((integrable_exp_neg_mul_norm_sub two_pos 0).const_mul Real.pi⁻¹).congr
    (.of_forall fun z => ?_)
  simp only [hyd_sq, sub_zero]

theorem integrable_hyd_sq_div (x : E3) : Integrable fun z => hyd z ^ 2 / ‖x - z‖ := by
  refine ((integrable_exp_neg_mul_norm_sub_div two_pos 0 x).const_mul Real.pi⁻¹).congr
    (.of_forall fun z => ?_)
  simp only [hyd_sq, sub_zero, norm_sub_rev z x, mul_div_assoc]

/-- The weight of the ball of radius `s` in the density `φ²`. -/
noncomputable def cake (x z : E3) (s : ℝ) : ℝ :=
  2 / Real.pi * Real.exp (-2 * s) * ballFun s x z

theorem cake_eq (x z : E3) {s : ℝ} : cake x z s
    = (Set.Ioi ‖z‖).indicator (fun s => 2 / Real.pi / ‖x - z‖ * Real.exp (-2 * s)) s := by
  unfold cake ballFun Set.indicator
  simp only [Set.mem_Ioi]
  split_ifs <;> ring

theorem integral_cake (x z : E3) : ∫ s in Set.Ioi 0, cake x z s = hyd z ^ 2 / ‖x - z‖ := by
  simp only [cake_eq]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (norm_nonneg z),
    integral_const_mul, integral_exp_mul_Ioi (by norm_num), hyd_sq]
  ring_nf

theorem integrable_cake (x z : E3) : IntegrableOn (cake x z) (Set.Ioi 0) := by
  have h : cake x z
      = (Set.Ioi ‖z‖).indicator (fun s => 2 / Real.pi / ‖x - z‖ * Real.exp (-2 * s)) :=
    funext fun s => cake_eq x z
  rw [h]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi |>.integrableOn
  exact (integrableOn_exp_mul_Ioi (by norm_num) _).const_mul _

theorem integrable_cake_prod (x : E3) : Integrable (Function.uncurry (cake x))
    (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have m : Measurable (Function.uncurry (cake x)) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite (measurableSet_lt ?_ ?_) ?_ ?_)
    all_goals fun_prop
  refine (integrable_prod_iff m.aestronglyMeasurable).2
    ⟨.of_forall fun z => integrable_cake x z, ?_⟩
  refine (integrable_hyd_sq_div x).congr (.of_forall fun z => ?_)
  simp only [Function.uncurry]
  rw [← integral_cake]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have : 0 ≤ cake x z s := by
    unfold cake ballFun
    have := Real.pi_pos
    split_ifs <;> positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg this]

/-- The contribution of the balls with radius `s ≤ R`. -/
theorem integral_inner {R : ℝ} (hR : 0 < R) :
    ∫ s in (0 : ℝ)..R, 8 / (3 * R) * s ^ 3 * Real.exp (-2 * s)
      = 1 / R - Real.exp (-2 * R) * (4 / 3 * R ^ 2 + 2 * R + 2 + 1 / R) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (f := fun s => -(8 / (3 * R)) *
      (Real.exp (-2 * s) * (s ^ 3 / 2 + 3 * s ^ 2 / 4 + 3 * s / 4 + 3 / 8)))
    (f' := fun s => 8 / (3 * R) * s ^ 3 * Real.exp (-2 * s)) (fun s _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [h]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  · have h1 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * s) * -2) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2)).exp
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 2 + 3 * s ^ 2 / 4 + 3 * s / 4 + 3 / 8)
        (3 * s ^ 2 / 2 + 3 * (2 * s) / 4 + 3 / 4) s := by
      have a1 := (hasDerivAt_pow 3 s).div_const 2
      have a2 := ((hasDerivAt_pow 2 s).const_mul 3).div_const 4
      have a3 := ((hasDerivAt_id s).const_mul 3).div_const 4
      refine (((a1.add a2).add a3).add_const (3 / 8)).congr_deriv ?_
      norm_num
    refine ((h1.mul h2).const_mul _).congr_deriv ?_
    ring

/-- The contribution of the balls with radius `s > R`. -/
theorem integral_outer {R : ℝ} (hR : 0 < R) :
    ∫ s in Set.Ioi R, (4 * s ^ 2 - 4 / 3 * R ^ 2) * Real.exp (-2 * s)
      = Real.exp (-2 * R) * (4 / 3 * R ^ 2 + 2 * R + 1) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := R) (l := 0)
    (g := fun s => -(Real.exp (-2 * s) * (2 * s ^ 2 + 2 * s + (1 - 2 / 3 * R ^ 2))))
    (g' := fun s => (4 * s ^ 2 - 4 / 3 * R ^ 2) * Real.exp (-2 * s)) (fun s _ => ?_)
    (fun s hs => ?_) ?_
  · rw [h]
    ring
  · have h1 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * s) * -2) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2)).exp
    have h2 : HasDerivAt (fun s : ℝ => 2 * s ^ 2 + 2 * s + (1 - 2 / 3 * R ^ 2))
        (2 * (2 * s) + 2) s := by
      have a2 := (hasDerivAt_pow 2 s).const_mul 2
      have a3 := (hasDerivAt_id s).const_mul 2
      refine ((a2.add a3).add_const (1 - 2 / 3 * R ^ 2)).congr_deriv ?_
      norm_num
    refine (h1.mul h2).neg.congr_deriv ?_
    ring
  · have : R < s := hs
    exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
  · have t : Filter.Tendsto (fun s : ℝ => 2 * s) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop two_pos
    have p := fun n => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp t
    have := (((p 2).const_mul (1 / 2)).add ((p 1).add ((p 0).const_mul (1 - 2 / 3 * R ^ 2)))).neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr fun s => ?_
    simp only [Function.comp, neg_mul]
    ring

/-- The potential of the ball, `|x| ≥ s`. -/
theorem integral_ballFun_of_le {x : E3} (hx : x ≠ 0) {s : ℝ} (hs : 0 < s) (h : s ≤ ‖x‖) :
    ∫ z, ballFun s x z = 4 * Real.pi * s ^ 3 / 3 / ‖x‖ := by
  have hR := norm_pos_iff.2 hx
  rw [integral_ballFun hx hs, abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- The potential of the ball, `|x| ≤ s`. -/
theorem integral_ballFun_of_ge {x : E3} (hx : x ≠ 0) {s : ℝ} (h : ‖x‖ ≤ s) :
    ∫ z, ballFun s x z = 2 * Real.pi * (s ^ 2 - ‖x‖ ^ 2 / 3) := by
  have hR := norm_pos_iff.2 hx
  rw [integral_ballFun hx (hR.trans_le h), abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- **Newton's theorem for the hydrogen density**, first part of `K8_NewtonHydrogen`. -/
theorem integral_hyd_sq_div {x : E3} (hx : x ≠ 0) :
    ∫ z, hyd z ^ 2 / ‖x - z‖ = 1 / ‖x‖ - Real.exp (-2 * ‖x‖) * (1 + 1 / ‖x‖) := by
  have hR := norm_pos_iff.2 hx
  have hpi := Real.pi_pos
  have hc := integrable_cake_prod x
  have hs : IntegrableOn (fun s => ∫ z, cake x z s) (Set.Ioi 0) := hc.integral_prod_right
  have e : ∀ s, ∫ z, cake x z s = 2 / Real.pi * Real.exp (-2 * s) * ∫ z, ballFun s x z :=
    fun s => integral_const_mul _ _
  calc ∫ z, hyd z ^ 2 / ‖x - z‖ = ∫ z, ∫ s in Set.Ioi 0, cake x z s := by
        simp only [integral_cake]
    _ = ∫ s in Set.Ioi 0, ∫ z, cake x z s := integral_integral_swap hc
    _ = (∫ s in (0 : ℝ)..‖x‖, ∫ z, cake x z s) + ∫ s in Set.Ioi ‖x‖, ∫ z, cake x z s :=
        (intervalIntegral.integral_interval_add_Ioi hs
          (hs.mono_set (Set.Ioi_subset_Ioi hR.le))).symm
    _ = (∫ s in (0 : ℝ)..‖x‖, 8 / (3 * ‖x‖) * s ^ 3 * Real.exp (-2 * s))
        + ∫ s in Set.Ioi ‖x‖, (4 * s ^ 2 - 4 / 3 * ‖x‖ ^ 2) * Real.exp (-2 * s) := by
        congr 1
        · rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          simp only [e]
          rw [integral_ballFun_of_le hx hs.1 hs.2]
          field_simp
          ring
        · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          simp only [e]
          rw [integral_ballFun_of_ge hx (le_of_lt hs)]
          field_simp
          ring
    _ = _ := by
        rw [integral_inner hR, integral_outer hR]
        ring

/-! ## The density cut off to a ball -/

/-- The part of the density outside the ball of radius `b`. -/
theorem abs_tail_le {b : ℝ} {z y : E3} (hz : 1 ≤ ‖z‖) (hy : b < ‖y‖) :
    |hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)|
      ≤ Real.pi⁻¹ * Real.exp (-b) * (2 * Real.exp (-(1 * ‖y - 0‖))
        + Real.exp 1 * (Real.exp (-(1 * ‖y - -z‖)) / ‖y - -z‖)) := by
  have e1 : ‖y - -z‖ = ‖z + y‖ := by rw [sub_neg_eq_add, add_comm]
  rw [e1, hyd_sq, abs_mul, abs_of_nonneg (by positivity), mul_assoc, mul_assoc, sub_zero, one_mul,
    one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : Real.exp (-(2 * ‖y‖)) ≤ Real.exp (-b) * Real.exp (-‖y‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : |1 / ‖z‖ - 1 / ‖z + y‖| ≤ 1 + 1 / ‖z + y‖ := by
    have a1 : 1 / ‖z‖ ≤ 1 := (div_le_one (by linarith)).2 hz
    have a2 : 0 ≤ 1 / ‖z‖ := by positivity
    have a3 : 0 ≤ 1 / ‖z + y‖ := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h3 : Real.exp (-‖y‖) * (1 / ‖z + y‖)
      ≤ Real.exp (-‖y‖) + Real.exp 1 * (Real.exp (-‖z + y‖) / ‖z + y‖) := by
    rcases le_total 1 ‖z + y‖ with h | h
    · have a1 : 1 / ‖z + y‖ ≤ 1 := (div_le_one (by linarith)).2 h
      have a2 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos (-‖y‖)).le
      have a3 : 0 ≤ Real.exp 1 * (Real.exp (-‖z + y‖) / ‖z + y‖) := by positivity
      linarith
    · have a1 : Real.exp (-‖y‖) ≤ Real.exp 1 * Real.exp (-‖z + y‖) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [norm_nonneg y])
      have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ 1 / ‖z + y‖)
      have a3 := Real.exp_pos (-‖y‖)
      calc _ ≤ _ := a2
        _ = Real.exp 1 * (Real.exp (-‖z + y‖) / ‖z + y‖) := by ring
        _ ≤ _ := by linarith
  calc _ ≤ Real.exp (-b) * Real.exp (-‖y‖) * (1 + 1 / ‖z + y‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = Real.exp (-b) * (Real.exp (-‖y‖) + Real.exp (-‖y‖) * (1 / ‖z + y‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Second part of `K8_NewtonHydrogen`, with the constant `18 + 4e`. -/
theorem abs_integral_cutoff_le {b : ℝ} {z : E3} (hz : 1 ≤ ‖z‖) (hb : b ≤ ‖z‖) :
    |∫ y in Metric.closedBall (0 : E3) b, hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)|
      ≤ (18 + 4 * Real.exp 1) * Real.exp (-b) := by
  have hpi := Real.pi_pos
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : (fun y => hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖))
      = fun y => 1 / ‖z‖ * hyd y ^ 2 - hyd y ^ 2 / ‖-z - y‖ := by
    funext y
    rw [show -z - y = -(z + y) by abel, norm_neg]
    ring
  have i1 : Integrable fun y : E3 => 1 / ‖z‖ * hyd y ^ 2 := integrable_sq.const_mul _
  have i2 := integrable_hyd_sq_div (-z)
  have i : Integrable fun y => hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖) := by
    rw [e]
    exact i1.sub i2
  have h1 : ∫ y, hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)
      = Real.exp (-2 * ‖z‖) * (1 + 1 / ‖z‖) := by
    rw [e, integral_sub i1 i2, integral_const_mul, integral_hyd_sq,
      integral_hyd_sq_div (neg_ne_zero.2 hz0), norm_neg]
    ring
  have h2 : |∫ y in (Metric.closedBall (0 : E3) b)ᶜ, hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)|
      ≤ Real.exp (-b) * (16 + 4 * Real.exp 1) := by
    have j1 := (integrable_exp_neg_mul_norm_sub one_pos (0 : E3)).const_mul 2
    have j2 := (integrable_exp_neg_mul_norm_sub_div one_pos (-z) (-z)).const_mul (Real.exp 1)
    have j := (j1.add j2).const_mul (Real.pi⁻¹ * Real.exp (-b))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le j.integrableOn ?_).trans ?_
    · refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).2
        (.of_forall fun y hy => ?_)
      have hy : b < ‖y‖ := by simpa using hy
      exact abs_tail_le hz hy
    · refine (setIntegral_le_integral j (.of_forall fun y => ?_)).trans (le_of_eq ?_)
      · simp only [Pi.zero_apply, Pi.add_apply]
        positivity
      · simp only [Pi.add_apply]
        rw [integral_const_mul, integral_add j1 j2, integral_const_mul, integral_const_mul,
          integral_exp_neg_mul_norm_sub one_pos, integral_exp_neg_mul_norm_sub_div one_pos]
        field_simp
        ring
  have h3 : Real.exp (-2 * ‖z‖) * (1 + 1 / ‖z‖) ≤ 2 * Real.exp (-b) := by
    have a1 : 1 / ‖z‖ ≤ 1 := (div_le_one (by linarith)).2 hz
    have a2 : Real.exp (-2 * ‖z‖) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    have a3 : 0 ≤ 1 / ‖z‖ := by positivity
    nlinarith [Real.exp_pos (-2 * ‖z‖), Real.exp_pos (-b)]
  have h4 : 0 ≤ Real.exp (-2 * ‖z‖) * (1 + 1 / ‖z‖) := by positivity
  have h5 := integral_add_compl (s := Metric.closedBall (0 : E3) b)
    Metric.isClosed_closedBall.measurableSet i
  rw [h1] at h5
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

end K8

/-- **K8, Newton's theorem for hydrogen.**  For `x ≠ 0` the integral `∫ φ(z)²/|x - z| dz` converges
and is equal to `1/|x| - e^{-2|x|} (1 + 1/|x|)`; and for `b ≥ 0`, `|z| ≥ max(1, b)`,
`|∫_{|y| ≤ b} φ(y)² (1/|z| - 1/|z + y|) dy| ≤ C e^{-b}` with `C = 18 + 4e`. -/
theorem K8_NewtonHydrogen_holds : K8_NewtonHydrogen :=
  ⟨fun x hx => ⟨K8.integrable_hyd_sq_div x, K8.integral_hyd_sq_div hx⟩,
    18 + 4 * Real.exp 1, by positivity, fun _ _ _ h1 hb => K8.abs_integral_cutoff_le h1 hb⟩

end D69N

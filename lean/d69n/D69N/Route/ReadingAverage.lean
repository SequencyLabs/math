/-
D69N formalization, node S4b (`S4b_ReadingAverage`): the potential of a state in the mean over a
small ball.  Proved from the nodes A4 and S4a, which are proved; nothing is assumed.
-/
module

public import D69N.Route.Reading
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# S4b: reading the potential in the mean over a small ball

Let `v ≥ 0` be a weight with `∫ v = 1` and `v ≤ M ϱ⁻³` that vanishes outside the ball `B(z₀, ϱ)`.

* `S4b.weight_coulomb`: `∫ v(z)/|z - x| dz ≤ 11 M/ϱ` for every `x`.  Near `x` one uses `v ≤ M ϱ⁻³`
  and `∫_{|z - x| < ϱ} dz/|z - x| = 2 π ϱ²`, away from `x` one uses `∫ v = 1`.
* `S4b.weight_mean`: hence, by Fubini's theorem, the mean over `v` of the repulsion by the electrons
  of a group `T` in the state `Ψ` is at most `11 M/ϱ · |T| ‖Ψ‖²`.

S4a bounds `⟨Θ(z)⟩_Ψ` from below by `B_w(z) - X(z)` minus the error, where `v(z) ≠ 0`.  The second
item, for the exterior electrons of all branches, gives `∫ v X ≤ 11 M/ϱ · 𝓜(Ψ)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace S4b

variable {n : ℕ} {v : E3 → ℝ} {M ϱ : ℝ} {z₀ : E3}

theorem integrable_of_integral_one {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h1 : ∫ z, f z ∂μ = 1) : Integrable f μ := by
  by_contra h
  rw [integral_undef h] at h1
  exact zero_ne_one h1

theorem nonneg_of_bounds (hϱ : 0 < ϱ) (h0 : ∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3) : 0 ≤ M := by
  have := mul_nonneg ((h0 0).1.trans (h0 0).2) (pow_pos hϱ 3).le
  rwa [div_mul_cancel₀ _ (pow_pos hϱ 3).ne'] at this

/-- `1 ≤ (4π/3) M`: the weight has mass `1` and is at most `M ϱ⁻³` on a ball of radius `ϱ`. -/
theorem one_le_weight (hϱ : 0 < ϱ) (h0 : ∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3) (h1 : ∫ z, v z = 1)
    (hs : ∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ) : 1 ≤ Real.pi * 4 / 3 * M := by
  have hvol : (volume : Measure E3).real (Metric.closedBall z₀ ϱ) = ϱ ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, Measure.addHaar_closedBall _ _ hϱ.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact congrArg _ measureReal_unitBall_E3
  have h2 : ∫ z in Metric.closedBall z₀ ϱ, v z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h1]
    intro z hz
    by_contra h
    exact hz (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hs z h)
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall z₀ ϱ)
    (f := v) (C := M / ϱ ^ 3) measure_closedBall_lt_top fun z _ => by
      rw [Real.norm_of_nonneg (h0 z).1]; exact (h0 z).2
  rw [h2, hvol, norm_one] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- The function `1/|z|` cut off at `|z| = ϱ` is integrable, with integral `2 π ϱ²`. -/
theorem integral_near (hϱ : 0 < ϱ) :
    Integrable (fun z : E3 => if ‖z‖ < ϱ then 1 / ‖z‖ else 0) ∧
      ∫ z : E3, (if ‖z‖ < ϱ then 1 / ‖z‖ else 0) = 2 * Real.pi * ϱ ^ 2 := by
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ 2 * (if r < ϱ then 1 / r else 0)
      = (Set.Iio ϱ).indicator (fun r => r) r := by
    intro r hr
    rw [Set.indicator_apply]
    simp only [Set.mem_Iio]
    split_ifs
    · have := (Set.mem_Ioi.1 hr).ne'
      field_simp
    · simp
  have hio : Set.Ioi (0 : ℝ) ∩ Set.Iio ϱ = Set.Ioo 0 ϱ := rfl
  constructor
  · rw [integrable_comp_norm_E3_iff fun r => if r < ϱ then 1 / r else 0]
    refine (integrableOn_congr_fun e measurableSet_Ioi).2 ?_
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hio]
    exact (continuous_id.integrableOn_Icc (a := 0) (b := ϱ)).mono_set Set.Ioo_subset_Icc_self
  · rw [integral_comp_norm_E3 fun r => if r < ϱ then 1 / r else 0,
      setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iio, hio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hϱ.le, integral_id]
    ring

/-- `∫ v(z)/|z - x| dz ≤ 11 M/ϱ` for every `x`; the integral converges. -/
theorem weight_coulomb (hϱ : 0 < ϱ) (hv : Measurable v) (h0 : ∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3)
    (h1 : ∫ z, v z = 1) (hs : ∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ) (x : E3) :
    Integrable (fun z => v z * (1 / ‖z - x‖)) ∧
      ∫ z, v z * (1 / ‖z - x‖) ≤ 11 * M / ϱ := by
  have hM := nonneg_of_bounds hϱ h0
  have hM1 := one_le_weight hϱ h0 h1 hs
  obtain ⟨hf, hf2⟩ := integral_near hϱ
  have hf3 := (hf.comp_sub_right x).const_mul (M / ϱ ^ 3)
  have hv3 := (integrable_of_integral_one h1).const_mul (1 / ϱ)
  have hbd : ∀ z, v z * (1 / ‖z - x‖)
      ≤ M / ϱ ^ 3 * (if ‖z - x‖ < ϱ then 1 / ‖z - x‖ else 0) + 1 / ϱ * v z := fun z => by
    obtain ⟨hz0, hz1⟩ := h0 z
    split_ifs with h
    · have h3 : v z * (1 / ‖z - x‖) ≤ M / ϱ ^ 3 * (1 / ‖z - x‖) := by gcongr
      have h4 : 0 ≤ 1 / ϱ * v z := by positivity
      linarith
    · rw [mul_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hϱ (not_lt.1 h)) hz0
  have hint : Integrable fun z => v z * (1 / ‖z - x‖) := by
    refine (hf3.add hv3).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Measurable fun z => v z * (1 / ‖z - x‖)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (h0 z).1 (by positivity))]
      exact hbd z
  refine ⟨hint, (integral_mono hint (hf3.add hv3) hbd).trans ?_⟩
  rw [integral_add' hf3 hv3, integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun z : E3 => if ‖z‖ < ϱ then 1 / ‖z‖ else 0) x, hf2, h1, mul_one]
  have hpi := Real.pi_lt_d2
  calc M / ϱ ^ 3 * (2 * Real.pi * ϱ ^ 2) + 1 / ϱ
      = (2 * Real.pi * M + 1) / ϱ := by field_simp
    _ ≤ (2 * Real.pi * M + Real.pi * 4 / 3 * M) / ϱ := by gcongr
    _ ≤ 11 * M / ϱ := by gcongr; nlinarith

/-- The mean over `v` of the repulsion by the electrons of a group `T` in the state `Ψ` is at most
`11 M/ϱ · |T| ‖Ψ‖²`; the integral converges. -/
theorem weight_mean (hϱ : 0 < ϱ) (hv : Measurable v) (h0 : ∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3)
    (h1 : ∫ z, v z = 1) (hs : ∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ) {Ψ : Wavefn n} (hΨ : Smooth Ψ)
    (T : Finset (Fin n)) :
    Integrable (fun z => v z * mean Ψ fun x => ∑ j ∈ T, 1 / ‖z - x j‖) ∧
      ∫ z, v z * mean Ψ (fun x => ∑ j ∈ T, 1 / ‖z - x j‖) ≤ 11 * M / ϱ * (T.card * nSq Ψ) := by
  have hw := weight_coulomb hϱ hv h0 h1 hs
  have hsq := fun s => M5.integrable_sq (hΨ s).memLp_two
  have hnn : ∀ z x : E3, 0 ≤ v z * (1 / ‖z - x‖) := fun z x =>
    mul_nonneg (h0 z).1 (by positivity)
  -- the integrand in both variables
  have hprod : ∀ s, Integrable (Function.uncurry fun (x : Pos n) (z : E3) =>
      ∑ j ∈ T, v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2) (volume.prod volume) := fun s =>
    integrable_finsetSum _ fun j _ => by
      have hc : Measurable (Ψ s) := (hΨ s).1.continuous.measurable
      have hm : Measurable (Function.uncurry fun (x : Pos n) (z : E3) =>
          v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2) := by
        unfold Function.uncurry
        fun_prop
      change Integrable (Function.uncurry fun (x : Pos n) (z : E3) =>
        v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2) (volume.prod volume)
      rw [integrable_prod_iff hm.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun x => (hw (x j)).1.mul_const (‖Ψ s x‖ ^ 2), ?_⟩
      refine ((hsq s).const_mul (11 * M / ϱ)).mono'
        hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have e : ∀ z, ‖v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2‖
          = v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2 := fun z =>
        Real.norm_of_nonneg (mul_nonneg (hnn z _) (sq_nonneg _))
      simp only [Function.uncurry, e, integral_mul_const]
      rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun z => hnn z _) (sq_nonneg _))]
      gcongr
      exact (hw (x j)).2
  have e1 : ∀ z, v z * mean Ψ (fun x => ∑ j ∈ T, 1 / ‖z - x j‖)
      = ∑ s, ∫ x, ∑ j ∈ T, v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2 := fun z => by
    simp only [mean, Finset.mul_sum, Finset.sum_mul, ← integral_const_mul, mul_assoc]
  have pl : ∀ s, Integrable fun z => ∫ x, ∑ j ∈ T, v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2 := fun s =>
    (hprod s).integral_prod_right
  simp only [e1]
  refine ⟨integrable_finsetSum _ fun s _ => pl s, ?_⟩
  rw [integral_finsetSum _ fun s _ => pl s, nSq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_integral_swap (hprod s)]
  have e2 : ∀ x, ∫ z, ∑ j ∈ T, v z * (1 / ‖z - x j‖) * ‖Ψ s x‖ ^ 2
      ≤ 11 * M / ϱ * T.card * ‖Ψ s x‖ ^ 2 := fun x => by
    rw [integral_finsetSum _ fun j _ => (hw (x j)).1.mul_const _]
    calc _ ≤ ∑ j ∈ T, 11 * M / ϱ * ‖Ψ s x‖ ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [integral_mul_const]
            exact mul_le_mul_of_nonneg_right (hw (x j)).2 (sq_nonneg _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc _ ≤ ∫ x, 11 * M / ϱ * T.card * ‖Ψ s x‖ ^ 2 :=
        integral_mono (hprod s).integral_prod_left ((hsq s).const_mul _) e2
    _ = _ := by rw [integral_const_mul]; ring

/-- The mean potential is integrable against `v`. -/
theorem integrable_theta (hϱ : 0 < ϱ) (hv : Measurable v) (h0 : ∀ z, 0 ≤ v z ∧ v z ≤ M / ϱ ^ 3)
    (h1 : ∫ z, v z = 1) (hs : ∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ) {Ψ : Wavefn n} (hΨ : Smooth Ψ)
    (hn : nSq Ψ = 1) (Y : Finset E3) : Integrable fun z => v z * mean Ψ (theta Y z) := by
  have hp : Integrable fun z => ∑ a ∈ Y, v z * (1 / ‖z - a‖) :=
    integrable_finsetSum _ fun a _ => (weight_coulomb hϱ hv h0 h1 hs a).1
  refine (hp.sub (weight_mean hϱ hv h0 h1 hs hΨ Finset.univ).1).congr
    (Filter.Eventually.of_forall fun z => ?_)
  have e : mean Ψ (theta Y z) = ∑ a ∈ Y, 1 / ‖z - a‖ - mean Ψ fun x => ∑ j, 1 / ‖z - x j‖ := by
    unfold theta
    rw [M5.mean_sub (M5.mInt_const hΨ _) (S4a.mInt_rep hΨ _ z), M5.mean_const, hn, mul_one]
  simp only [Pi.sub_apply]
  rw [e, ← Finset.mul_sum]
  ring

end S4b

open S4b in
/-- **S4b, reading the potential in the mean over a small ball.**  In the setting of S4a let `v ≥ 0`
be a weight with `∫ v = 1`, `v ≤ M ϱ⁻³`, that vanishes outside the ball `B(z₀, ϱ)` and at all points
closer than `d/2` to a site, and let `B_w ≥ β` where `v ≠ 0`.  Then
`∫ v(z) ⟨Θ(z)⟩_Ψ dz ≥ β - C [ (b/d²) (1 + 𝒩(Ψ)) + 𝓜(Ψ)/d + M 𝓜(Ψ)/ϱ ]` with `C` depending on the
quality only. -/
theorem S4b_ReadingAverage_holds : S4b_ReadingAverage := by
  intro q hq
  obtain ⟨C, hC, H⟩ := S4a_Reading_holds q hq
  refine ⟨max C 11, lt_max_of_lt_left hC, fun A b η d row w χ hA hL hb h16 hw hχ n Ψ hΨ ha hn v M ϱ
    β z₀ hϱ hv h0 h1 hs => ?_⟩
  have hd : 0 < d := by linarith
  have hJ := smooth_branch hχ hΨ
  have hex := S1.exc_nonneg hA hJ
  have hmi := S1.mis_nonneg A χ Ψ
  obtain ⟨err, herr⟩ : ∃ err, err = b / d ^ 2 * (1 + A.exc χ Ψ) + A.mis χ Ψ / d := ⟨_, rfl⟩
  have herr0 : 0 ≤ err := by rw [herr]; positivity
  have hM := nonneg_of_bounds hϱ h0
  have hvi := (integrable_of_integral_one h1).mul_const (β - C * err)
  have hs' : ∀ z, v z ≠ 0 → ‖z - z₀‖ ≤ ϱ := fun z hz => (hs z hz).1
  -- the exterior electrons
  obtain ⟨hX, hX2⟩ : Integrable (fun z => v z * A.extPot χ Ψ z) ∧
      ∫ z, v z * A.extPot χ Ψ z ≤ 11 * M / ϱ * A.mis χ Ψ := by
    have hl := fun lab => weight_mean hϱ hv h0 h1 hs' (hJ lab) (grp lab none)
    simp only [Arr.extPot, Finset.mul_sum]
    refine ⟨integrable_finsetSum _ fun lab _ => (hl lab).1, ?_⟩
    rw [integral_finsetSum _ fun lab _ => (hl lab).1, Arr.mis, Finset.mul_sum]
    refine Finset.sum_le_sum fun lab _ => (hl lab).2.trans ?_
    have := M5.nSq_nonneg (branch χ lab Ψ)
    gcongr
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- S4a, multiplied by `v` and integrated
  have hlow : ∀ z, v z * (β - C * err) - v z * A.extPot χ Ψ z ≤ v z * mean Ψ (theta A.tot z) := by
    intro z
    by_cases hz : v z = 0
    · simp [hz]
    obtain ⟨-, h2, h3⟩ := hs z hz
    have h5 := (abs_le.1 (H A b η d row w χ hA hL hb h16 hw hχ n Ψ hΨ ha hn z h2)).1
    rw [← herr] at h5
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (h0 z).1
  have h6 := integral_mono (hvi.sub hX) (integrable_theta hϱ hv h0 h1 hs' hΨ hn A.tot) hlow
  simp only [Pi.sub_apply] at h6
  rw [integral_sub hvi hX, integral_mul_const, h1, one_mul] at h6
  refine le_trans ?_ h6
  rw [← herr]
  have h7 : C * err ≤ max C 11 * err := by gcongr; exact le_max_left _ _
  have h8 : 11 * (M * A.mis χ Ψ / ϱ) ≤ max C 11 * (M * A.mis χ Ψ / ϱ) := by
    gcongr; exact le_max_right _ _
  have h9 : 11 * M / ϱ * A.mis χ Ψ = 11 * (M * A.mis χ Ψ / ϱ) := by ring
  linarith

end D69N

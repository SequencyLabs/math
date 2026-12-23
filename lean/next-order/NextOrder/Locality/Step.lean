module

public import NextOrder.Locality.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth steps and bumps with explicit slopes
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Step

/-- A smooth step from `0` (for `t ≤ 0`) to `1` (for `t ≥ 1`) with slope at most `1 + ε`. -/
theorem exists_smooth_step {ε : ℝ} (hε : 0 < ε) : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t ≤ 0, s t = 0) ∧
    (∀ t, 1 ≤ t → s t = 1) ∧ (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧ ∀ t, |deriv s t| ≤ 1 + ε := by
  set a : ℝ := ε / (2 * (1 + ε)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : 1 - 2 * a = 1 / (1 + ε) := by rw [ha]; field_simp; ring
  have ha2 : 2 * a < 1 := by have : 0 < 1 / (1 + ε) := by positivity
                             linarith
  let b : ℝ → ℝ := fun t => Real.smoothTransition (t / a) * Real.smoothTransition ((1 - t) / a)
  have hb : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const a)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a))
  have b0 : ∀ t, 0 ≤ b t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have b1 : ∀ t, b t ≤ 1 := fun t =>
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)
  have bz : ∀ t, t ≤ 0 → b t = 0 := fun t ht => by
    simp only [b, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha0.le),
      zero_mul]
  have bz' : ∀ t, 1 ≤ t → b t = 0 := fun t ht => by
    simp only [b, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) ha0.le), mul_zero]
  have bi : ∀ p q, IntervalIntegrable b volume p q := fun p q =>
    hb.continuous.intervalIntegrable p q
  set I : ℝ := ∫ t in (0 : ℝ)..1, b t with hI
  have hI1 : 1 / (1 + ε) ≤ I := by
    have e1 : ∫ t in a..(1 - a), b t = 1 - 2 * a := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
      · simp; ring
      · rw [uIcc_of_le (by linarith)] at ht
        have ht2 : a ≤ 1 - t := by linarith [ht.2]
        simp only [b, Real.smoothTransition.one_of_one_le ((one_le_div ha0).2 ht.1),
          Real.smoothTransition.one_of_one_le ((one_le_div ha0).2 ht2), mul_one]
    rw [← ha1, ← e1]
    exact intervalIntegral.integral_mono_interval ha0.le (by linarith) (by linarith)
      (.of_forall b0) (bi _ _)
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hI1
  let s : ℝ → ℝ := fun t => (∫ u in (0 : ℝ)..t, b u) / I
  have sd : ∀ t, HasDerivAt s (b t / I) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (bi _ _)
      hb.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hb.continuous.continuousAt).div_const I
  have sd' : deriv s = fun t => b t / I := funext fun t => (sd t).deriv
  have s0 : ∀ t ≤ 0, s t = 0 := fun t ht => by
    simp only [s]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [uIcc_of_ge ht] at hu; exact bz u hu.2
  have s1 : ∀ t, 1 ≤ t → s t = 1 := fun t ht => by
    simp only [s]
    rw [← intervalIntegral.integral_add_adjacent_intervals (bi 0 1) (bi 1 t),
      intervalIntegral.integral_congr (a := 1) (b := t) (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp [hI0.ne', ← hI]
    · rw [uIcc_of_le ht] at hu; exact bz' u hu.1
  have sm : Monotone s := monotone_of_deriv_nonneg (fun t => (sd t).differentiableAt) fun t => by
    rw [sd']; exact div_nonneg (b0 t) hI0.le
  refine ⟨s, contDiff_infty_iff_deriv.2 ⟨fun t => (sd t).differentiableAt, ?_⟩, s0, s1,
    fun t => ⟨?_, ?_⟩, fun t => ?_⟩
  · rw [sd']; exact hb.div_const I
  · rcases le_total t 0 with h | h
    · exact (s0 t h).ge
    · exact (s0 0 le_rfl).symm.trans_le (sm h)
  · rcases le_total t 1 with h | h
    · exact (sm h).trans_eq (s1 1 le_rfl)
    · exact (s1 t h).le
  · rw [sd', abs_of_nonneg (div_nonneg (b0 t) hI0.le), div_le_iff₀ hI0]
    have : 1 ≤ (1 + ε) * I := by
      rw [div_le_iff₀ (by positivity)] at hI1; linarith
    exact (b1 t).trans this

theorem sum_sq_le_norm_sq (L : Pos d →L[ℝ] ℝ) :
    ∑ j, L (EuclideanSpace.single j 1) ^ 2 ≤ ‖L‖ ^ 2 := by
  set S := ∑ j, L (EuclideanSpace.single j 1) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let w : Pos d := WithLp.toLp 2 fun j => L (EuclideanSpace.single j 1)
  have h1 : L w = S := by
    have : w = ∑ j, L (EuclideanSpace.single j 1) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [w, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, hS]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, sq]
  have h2 : ‖w‖ ^ 2 = S := by rw [EuclideanSpace.norm_sq_eq]; simp [w, hS]
  have h3 := L.le_opNorm w
  rw [h1, Real.norm_of_nonneg hS0] at h3
  have h4 : S ^ 2 ≤ ‖L‖ ^ 2 * S := by
    rw [← h2]; rw [← h2] at h3; nlinarith [norm_nonneg w, norm_nonneg L]
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

theorem gradSq_le_norm (f : Pos d → ℝ) (x : Pos d) : gradSq f x ≤ ‖fderiv ℝ f x‖ ^ 2 :=
  sum_sq_le_norm_sq _

theorem abs_pd_le (f : Pos d → ℝ) (j : Fin d) (x : Pos d) : |pd f j x| ≤ ‖fderiv ℝ f x‖ := by
  refine ((fderiv ℝ f x).le_opNorm _).trans_eq ?_
  simp

/-- A function `F(‖x‖)` with `F` smooth and constant near `0` is smooth, and its gradient is at most
`sup |F'|`. -/
theorem radial {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {r₀ : ℝ} (hr : 0 < r₀) {k : ℝ}
    (hk : ∀ t < r₀, F t = k) {c : ℝ} (hc : ∀ t, |deriv F t| ≤ c) :
    ContDiff ℝ ∞ (fun x : Pos d => F ‖x‖) ∧
      ∀ x : Pos d, ‖fderiv ℝ (fun x : Pos d => F ‖x‖) x‖ ≤ c := by
  have h0 : ∀ x : Pos d, ‖x‖ < r₀ → (fun x : Pos d => F ‖x‖) =ᶠ[𝓝 x] fun _ => k := fun x hx => by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
      using hk _ hy
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : ‖x‖ < r₀
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 x hx)
    · exact hF.contDiffAt.comp x (contDiffAt_norm ℝ (by rintro rfl; simp at hx; linarith))
  · by_cases hx : ‖x‖ < r₀
    · rw [(h0 x hx).fderiv_eq]; simpa using (abs_nonneg _).trans (hc 0)
    · have h1 : DifferentiableAt ℝ (fun x : Pos d => ‖x‖) x :=
        (contDiffAt_norm ℝ (n := 1)
          (by rintro rfl; simp at hx; linarith)).differentiableAt (by simp)
      have h2 := (hF.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x h1.hasFDerivAt
      have h3 : ‖fderiv ℝ (fun x : Pos d => ‖x‖) x‖ ≤ 1 := by
        simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := Pos d)) (x₀ := x)
      rw [show (fun x : Pos d => F ‖x‖) = F ∘ fun x => ‖x‖ from rfl, h2.fderiv, norm_smul]
      have h4 := hc ‖x‖
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (deriv F ‖x‖), norm_nonneg (fderiv ℝ (fun x : Pos d => ‖x‖) x)]

/-- The bump `β (1 - s(m ‖x‖ / R - 1))`: equal to `β` for `m‖x‖ ≤ R` and to `0` for `m‖x‖ ≥ 2 R`. -/
theorem exists_bump {β m R : ℝ} (hβ : 0 < β) (hm : 0 < m) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Pos d → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ β) ∧ (∀ x, m * ‖x‖ ≤ R → φ x = β) ∧
      (∀ x, 2 * R ≤ m * ‖x‖ → φ x = 0) ∧ ∀ x, ‖fderiv ℝ φ x‖ ≤ β * m * (1 + ε) / R := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_smooth_step hε
  let F : ℝ → ℝ := fun t => β * (1 - s (m / R * t - 1))
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_const.sub
    (h1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hF' : ∀ t, |deriv F t| ≤ β * m * (1 + ε) / R := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => m / R * t - 1) (m / R) t := by
      simpa using ((hasDerivAt_id t).const_mul (m / R)).sub_const 1
    have e2 := (((h1.differentiable (by simp) _).hasDerivAt.comp t e1).const_sub 1).const_mul β
    have e3 : deriv F t = β * -(deriv s (m / R * t - 1) * (m / R)) := e2.deriv
    rw [e3, abs_mul, abs_neg, abs_mul, abs_of_pos hβ, abs_of_pos (show 0 < m / R by positivity)]
    calc β * (|deriv s (m / R * t - 1)| * (m / R)) ≤ β * ((1 + ε) * (m / R)) := by
          gcongr; exact h5 _
      _ = _ := by ring
  have e : ∀ x : Pos d, m / R * ‖x‖ - 1 = (m * ‖x‖ - R) / R := fun x => by field_simp
  obtain ⟨r1, r2⟩ := radial (d := d) hF (r₀ := R / m) (by positivity) (k := β) (fun t ht => by
    rw [lt_div_iff₀ hm] at ht
    have : m / R * t - 1 ≤ 0 := by
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hR]; linarith
    simp only [F, h2 _ this]; ring) hF'
  refine ⟨fun x => F ‖x‖, r1, fun x => ?_, fun x hx => ?_, fun x hx => ?_, r2⟩
  · have := h4 (m / R * ‖x‖ - 1)
    constructor <;> simp only [F] <;> nlinarith [this.1, this.2]
  · simp only [F]
    rw [h2 _ (by rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]; ring
  · simp only [F]
    rw [h3 _ (by rw [e, one_le_div hR]; linarith)]; ring

end Step

end NextOrder.Loc

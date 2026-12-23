module

public import NextOrder.Defs

/-!
# The profile of an analytic radial potential (node X27)

* `contDiffAt_invFunOn`: the inverse of a `C^n` function with positive derivative on an open
  interval is `C^n`, for `n = 1, 2, ..., ∞, ω`.
* `RadProf.exists_root`: let `w > 0` be analytic with exactly one critical point `t₀`, a
  nondegenerate maximum, and let `w → 0` at `±∞`.  Then `w = w(t₀) - Z²` with an analytic increasing
  bijection `Z` from the line to `(-√w(t₀), √w(t₀))`.
* `exists_profile`: if `|x|² W(x) = w(log |x|)`, then `W` has a profile (`RadialProfile`) with an
  analytic `u`.

*Proof.*  `D = w(t₀) - w` vanishes to second order at `t₀`, so `D = (t-t₀)² B` with the analytic
function `B = dslope (dslope D t₀) t₀`, which is positive; `Z = (t-t₀) √B`.  From `Z² = D` one gets
`2 Z Z' = -w'`, so `Z' > 0`.  `U` is the inverse of `Z` and `u = U' = 1/Z'(U)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Ex

/-- The inverse of a function with positive derivative, for X27, X30, X34. -/
theorem contDiffAt_invFunOn {n : WithTop ℕ∞} (hn : n ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hI' : OrdConnected I) {f : ℝ → ℝ} (hf : ∀ z ∈ I, ContDiffAt ℝ n f z)
    (hf' : ∀ z ∈ I, 0 < deriv f z) : ∀ z ∈ I, Function.invFunOn f I (f z) = z ∧
      ContDiffAt ℝ n (Function.invFunOn f I) (f z) := by
  have hmono : StrictMonoOn f I := strictMonoOn_of_deriv_pos hI'.convex
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    fun z hz => hf' z (interior_subset hz)
  have hleft : ∀ z ∈ I, Function.invFunOn f I (f z) = z := hmono.injOn.leftInvOn_invFunOn
  intro z hz
  refine ⟨hleft z hz, ?_⟩
  have hd : HasDerivAt f (deriv f z) z := ((hf z hz).differentiableAt hn).hasDerivAt
  have hF : HasFDerivAt f (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hf' z hz).ne') :
      ℝ →L[ℝ] ℝ) z := by
    convert hd.hasFDerivAt using 1
    ext; simp
  set e := (hf z hz).toOpenPartialHomeomorph f hF hn with he
  have hef : (e : ℝ → ℝ) = f := ContDiffAt.toOpenPartialHomeomorph_coe (hf z hz) hF hn
  have hzs : z ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source (hf z hz) hF hn
  have hinv : ContDiffAt ℝ n e.symm (f z) := by
    have := (hf z hz).to_localInverse hF hn
    exact this
  refine hinv.congr_of_eventuallyEq ?_
  have ht : f z ∈ e.target := by rw [← hef]; exact e.map_source hzs
  have hc : Tendsto e.symm (𝓝 (f z)) (𝓝 z) := by
    have := e.tendsto_symm hzs
    rwa [hef] at this
  filter_upwards [e.open_target.mem_nhds ht, hc (hI.mem_nhds hz)] with y hy hy'
  have h1 : f (e.symm y) = y := by rw [← hef]; exact e.right_inv hy
  have h2 := hleft _ hy'
  rwa [h1] at h2

/-- The square root of `w(t₀) - w`, with a sign. -/
theorem RadProf.exists_root {w : ℝ → ℝ} (hw : AnalyticOnNhd ℝ w univ) (h0 : ∀ t, 0 < w t)
    (h1 : Tendsto w atBot (𝓝 0)) (h2 : Tendsto w atTop (𝓝 0)) {t₀ : ℝ}
    (h3 : ∀ t < t₀, 0 < deriv w t) (h4 : ∀ t > t₀, deriv w t < 0) (h5 : deriv (deriv w) t₀ < 0) :
    ∃ Z : ℝ → ℝ, (∀ t, AnalyticAt ℝ Z t) ∧ (∀ t, 0 < deriv Z t) ∧ (∀ t, Z t ^ 2 = w t₀ - w t) ∧
      Z t₀ = 0 ∧ deriv Z t₀ = √(-(deriv (deriv w) t₀) / 2) ∧
      (∀ t, 2 * Z t * deriv Z t = -deriv w t) ∧
      range Z = Ioo (-√(w t₀)) √(w t₀) := by
  have hdiff : Differentiable ℝ w := fun t => (hw t trivial).differentiableAt
  have hcont : Continuous w := hdiff.continuous
  have hw0 : deriv w t₀ = 0 := by
    have hc : ContinuousAt (deriv w) t₀ := (hw t₀ trivial).deriv.continuousAt
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto (hc.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] t₀) _)
        (eventually_nhdsWithin_of_forall fun t ht => (h4 t ht).le)
    · exact ge_of_tendsto (hc.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] t₀) _)
        (eventually_nhdsWithin_of_forall fun t ht => (h3 t ht).le)
  have hlt : ∀ t, t ≠ t₀ → w t < w t₀ := by
    intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · exact strictMonoOn_of_deriv_pos (convex_Iic t₀) hcont.continuousOn
        (fun x hx => h3 x (by simpa using hx)) h.le le_rfl h
    · exact strictAntiOn_of_deriv_neg (convex_Ici t₀) hcont.continuousOn
        (fun x hx => h4 x (by simpa using hx)) le_rfl h.le h
  let D : ℝ → ℝ := fun t => w t₀ - w t
  let B : ℝ → ℝ := dslope (dslope D t₀) t₀
  have hDan : ∀ t, AnalyticAt ℝ D t := fun t => analyticAt_const.sub (hw t trivial)
  have hBan : ∀ t, AnalyticAt ℝ B t := fun t => ((hDan t).dslope t₀).dslope t₀
  have hD' : ∀ t, HasDerivAt D (-deriv w t) t := fun t => (hdiff t).hasDerivAt.const_sub _
  have hDB : ∀ t, D t = (t - t₀) ^ 2 * B t := by
    intro t
    have e1 : (t - t₀) • dslope D t₀ t = D t - D t₀ := sub_smul_dslope D t₀ t
    have e2 : (t - t₀) • B t = dslope D t₀ t - dslope D t₀ t₀ := sub_smul_dslope _ t₀ t
    have e3 : dslope D t₀ t₀ = 0 := by rw [dslope_same, (hD' t₀).deriv, hw0, neg_zero]
    have e4 : D t₀ = 0 := sub_self _
    simp only [smul_eq_mul] at e1 e2
    rw [e3, sub_zero] at e2
    rw [e4, sub_zero, ← e2] at e1
    rw [← e1]; ring
  have hB0 : deriv (deriv w) t₀ = -(2 * B t₀) := by
    have hBd : ∀ t, HasDerivAt B (deriv B t) t := fun t => (hBan t).differentiableAt.hasDerivAt
    have hwd : deriv w = fun t => -((t - t₀) * (2 * B t + (t - t₀) * deriv B t)) := by
      funext t
      have hp : HasDerivAt (fun s => (s - t₀) ^ 2 * B s)
          (2 * (t - t₀) * B t + (t - t₀) ^ 2 * deriv B t) t := by
        have := (((hasDerivAt_id t).sub_const t₀).pow 2).mul (hBd t)
        refine this.congr_deriv ?_
        simp
      have hp' : HasDerivAt D (2 * (t - t₀) * B t + (t - t₀) ^ 2 * deriv B t) t :=
        hp.congr_of_eventuallyEq (Eventually.of_forall hDB)
      have := (hD' t).unique hp'
      linear_combination -this
    have hB2 : DifferentiableAt ℝ (deriv B) t₀ := (hBan t₀).deriv.differentiableAt
    have hG : HasDerivAt (fun t => 2 * B t + (t - t₀) * deriv B t)
        (2 * deriv B t₀ + (1 * deriv B t₀ + (t₀ - t₀) * deriv (deriv B) t₀)) t₀ :=
      ((hBd t₀).const_mul 2).add (((hasDerivAt_id t₀).sub_const t₀).mul hB2.hasDerivAt)
    have := (((hasDerivAt_id t₀).sub_const t₀).mul hG).neg
    rw [hwd]
    refine (this.congr_deriv ?_).deriv
    simp
  have hBpos : ∀ t, 0 < B t := by
    intro t
    by_cases ht : t = t₀
    · subst ht; linarith
    · have h := hDB t
      have hD0 : 0 < D t := sub_pos.2 (hlt t ht)
      rw [h] at hD0
      exact (mul_pos_iff_of_pos_left (by have := sub_ne_zero.2 ht; positivity)).1 hD0
  let Z : ℝ → ℝ := fun t => (t - t₀) * √(B t)
  have hZan : ∀ t, AnalyticAt ℝ Z t := fun t =>
    (analyticAt_id.sub analyticAt_const).mul
      (((Real.contDiffAt_sqrt (n := ω) (hBpos t).ne').analyticAt).comp (hBan t))
  have hZsq : ∀ t, Z t ^ 2 = w t₀ - w t := by
    intro t
    change ((t - t₀) * √(B t)) ^ 2 = D t
    rw [mul_pow, Real.sq_sqrt (hBpos t).le, ← hDB]
  have hZd : ∀ t, HasDerivAt Z (deriv Z t) t := fun t => (hZan t).differentiableAt.hasDerivAt
  have hZ0 : Z t₀ = 0 := by simp [Z]
  have hZ1 : deriv Z t₀ = √(B t₀) := by
    have hs : HasDerivAt (fun t => √(B t)) (deriv (fun t => √(B t)) t₀) t₀ :=
      (((Real.contDiffAt_sqrt (n := ω) (hBpos t₀).ne').analyticAt).comp
        (hBan t₀)).differentiableAt.hasDerivAt
    refine ((((hasDerivAt_id t₀).sub_const t₀).mul hs).congr_deriv ?_).deriv
    simp
  have h2Z : ∀ t, 2 * Z t * deriv Z t = -deriv w t := by
    intro t
    have e : HasDerivAt (fun s => Z s ^ 2) (2 * Z t * deriv Z t) t :=
      ((hZd t).pow 2).congr_deriv (by simp)
    exact (e.congr_of_eventuallyEq (Eventually.of_forall fun s => (hZsq s).symm)).unique (hD' t)
  have hZ' : ∀ t, 0 < deriv Z t := by
    intro t
    rcases lt_trichotomy t t₀ with h | h | h
    · have hz : Z t < 0 := mul_neg_of_neg_of_pos (sub_neg.2 h) (Real.sqrt_pos.2 (hBpos t))
      have e := h2Z t
      have := h3 t h
      by_contra hcon
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hz.le (not_lt.1 hcon)]
    · rw [h, hZ1]; exact Real.sqrt_pos.2 (hBpos t₀)
    · have hz : 0 < Z t := mul_pos (sub_pos.2 h) (Real.sqrt_pos.2 (hBpos t))
      have e := h2Z t
      have := h4 t h
      by_contra hcon
      nlinarith [mul_nonneg hz.le (neg_nonneg.2 (not_lt.1 hcon))]
  refine ⟨Z, hZan, hZ', hZsq, hZ0, ?_, h2Z, ?_⟩
  · rw [hZ1, hB0]; congr 1; ring
  · have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZan t).continuousAt
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      refine abs_lt.1 (Real.lt_sqrt_of_sq_lt ?_)
      rw [sq_abs, hZsq]; linarith [h0 t]
    · rintro y ⟨hy1, hy2⟩
      have hy : y ^ 2 < w t₀ := by
        rw [← sq_abs]
        have : |y| < √(w t₀) := abs_lt.2 ⟨hy1, hy2⟩
        exact (Real.lt_sqrt (abs_nonneg y)).1 this
      have hsq : ∀ t, w t < w t₀ - y ^ 2 → |y| < |Z t| := by
        intro t ht
        refine sq_lt_sq.1 ?_
        rw [hZsq]; linarith
      obtain ⟨a, ha, ha'⟩ := ((h1.eventually_lt_const (sub_pos.2 hy)).and
        (eventually_lt_atBot t₀)).exists
      obtain ⟨b, hb, hb'⟩ := ((h2.eventually_lt_const (sub_pos.2 hy)).and
        (eventually_gt_atTop t₀)).exists
      have hza : Z a < 0 := mul_neg_of_neg_of_pos (sub_neg.2 ha') (Real.sqrt_pos.2 (hBpos a))
      have hzb : 0 < Z b := mul_pos (sub_pos.2 hb') (Real.sqrt_pos.2 (hBpos b))
      have h6 := hsq a ha
      have h7 := hsq b hb
      rw [abs_of_neg hza] at h6
      rw [abs_of_pos hzb] at h7
      exact mem_range_of_exists_le_of_exists_ge hZc ⟨a, by linarith [neg_abs_le y]⟩
        ⟨b, (le_abs_self y).trans h7.le⟩

/-- X27, with more information: also `Z(t₀) = 0`, and the relation between `Z` and `w`.  `U` is the
inverse of `Z`, and `u = U'`. -/
theorem RadProf.exists_profile' {w : ℝ → ℝ} (hw : AnalyticOnNhd ℝ w univ) (h0 : ∀ t, 0 < w t)
    (h1 : Tendsto w atBot (𝓝 0)) (h2 : Tendsto w atTop (𝓝 0)) {t₀ : ℝ}
    (h3 : ∀ t < t₀, 0 < deriv w t) (h4 : ∀ t > t₀, deriv w t < 0) (h5 : deriv (deriv w) t₀ < 0)
    (hW : ∀ x : Pos d, x ≠ 0 → ‖x‖ ^ 2 * W x = w (Real.log ‖x‖)) :
    ∃ U u Z : ℝ → ℝ, RadialProfile W √(w t₀) U u Z ∧
      (∀ ζ ∈ Ioo (-√(w t₀)) √(w t₀), AnalyticAt ℝ u ζ) ∧
      u 0 = 1 / √(-(deriv (deriv w) t₀) / 2) ∧
      (∀ t, t ≠ t₀ → u (Z t) = 2 * Z t / -(deriv w t)) ∧ Z t₀ = 0 ∧
      (∀ t, Z t ^ 2 = w t₀ - w t) := by
  obtain ⟨Z, hZan, hZ', hZsq, hZ0, hZ1, h2Z, hZr⟩ := RadProf.exists_root hw h0 h1 h2 h3 h4 h5
  let U : ℝ → ℝ := Function.invFunOn Z univ
  let u : ℝ → ℝ := fun ζ => (deriv Z (U ζ))⁻¹
  have hinv : ∀ t, U (Z t) = t ∧ ContDiffAt ℝ ω U (Z t) := fun t =>
    contDiffAt_invFunOn (n := ω) (by simp) isOpen_univ ordConnected_univ
      (fun z _ => (hZan z).contDiffAt) (fun z _ => hZ' z) t trivial
  have hUZ : ∀ t, U (Z t) = t := fun t => (hinv t).1
  have hUan : ∀ t, AnalyticAt ℝ U (Z t) := fun t => (hinv t).2.analyticAt
  have huZ : ∀ t, u (Z t) = (deriv Z t)⁻¹ := fun t => by simp only [u, hUZ]
  have huan : ∀ t, AnalyticAt ℝ u (Z t) := fun t => by
    have h : AnalyticAt ℝ (fun ζ => deriv Z (U ζ)) (Z t) :=
      AnalyticAt.comp (g := deriv Z) (by rw [hUZ]; exact (hZan t).deriv) (hUan t)
    exact h.inv (by rw [hUZ]; exact (hZ' t).ne')
  have hZu : ∀ t, HasDerivAt U (u (Z t)) (Z t) := fun t => by
    have e1 := (hUan t).differentiableAt.hasDerivAt
    have e2 : HasDerivAt (fun s => U (Z s)) (deriv U (Z t) * deriv Z t) t :=
      e1.comp t (hZan t).differentiableAt.hasDerivAt
    have e3 : HasDerivAt (fun s => U (Z s)) 1 t := by simpa only [hUZ] using hasDerivAt_id' t
    have e4 := e2.unique e3
    rw [huZ, ← eq_inv_of_mul_eq_one_left e4]
    exact e1
  have hon : ∀ {p : ℝ → Prop}, (∀ t, p (Z t)) → ∀ ζ ∈ Ioo (-√(w t₀)) √(w t₀), p ζ := by
    intro p hp ζ hζ
    rw [← hZr] at hζ
    obtain ⟨t, rfl⟩ := hζ
    exact hp t
  have hmem : ∀ t, Z t ∈ Ioo (-√(w t₀)) √(w t₀) := fun t => hZr ▸ mem_range_self t
  refine ⟨U, u, Z, ⟨Real.sqrt_pos.2 (h0 t₀), hon hZu, fun ζ hζ => ?_, hon fun t => ?_, hmem, hUZ,
    fun x hx => ?_⟩, hon huan, ?_, fun t ht => ?_, hZ0, hZsq⟩
  · exact (hon huan ζ hζ).continuousAt.continuousWithinAt
  · rw [huZ]; exact inv_pos.2 (hZ' t)
  · rw [hW x hx, Real.sq_sqrt (h0 t₀).le, hZsq]; ring
  · rw [← hZ0, huZ, hZ1, one_div]
  · have hz : Z t ≠ 0 := fun h => ht (by rw [← hUZ t, h, ← hZ0, hUZ])
    rw [huZ, ← h2Z t]
    have := (hZ' t).ne'
    field_simp

/-- X27.  The profile of an analytic radial potential with one maximum of `|x|² W(x)`. -/
theorem exists_profile {w : ℝ → ℝ} (hw : AnalyticOnNhd ℝ w univ) (h0 : ∀ t, 0 < w t)
    (h1 : Tendsto w atBot (𝓝 0)) (h2 : Tendsto w atTop (𝓝 0)) {t₀ : ℝ}
    (h3 : ∀ t < t₀, 0 < deriv w t) (h4 : ∀ t > t₀, deriv w t < 0) (h5 : deriv (deriv w) t₀ < 0)
    (hW : ∀ x : Pos d, x ≠ 0 → ‖x‖ ^ 2 * W x = w (Real.log ‖x‖)) :
    ∃ U u Z : ℝ → ℝ, RadialProfile W √(w t₀) U u Z ∧
      (∀ ζ ∈ Ioo (-√(w t₀)) √(w t₀), AnalyticAt ℝ u ζ) ∧
      u 0 = 1 / √(-(deriv (deriv w) t₀) / 2) ∧
      ∀ t, t ≠ t₀ → u (Z t) = 2 * Z t / -(deriv w t) := by
  obtain ⟨U, u, Z, h, hu, hu0, huZ, -⟩ := RadProf.exists_profile' hw h0 h1 h2 h3 h4 h5 hW
  exact ⟨U, u, Z, h, hu, hu0, huZ⟩

end Ex

end NextOrder

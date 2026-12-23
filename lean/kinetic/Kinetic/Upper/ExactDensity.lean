/-
Kinetic energy at prescribed density: a trial field with exactly the prescribed density.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.Nonlinear

/-!
# Exact density (`notes/proof/UPPER.md`, Proposition U17)

`exists_trial_exact`: for `d₀ ∈ L²` with `|d₀| ≤ t₀/2` and the gradient constant `A` there is `w` in
the ball `InBall` such that the trial field at `w` has the density `R₀ + d₀`, the functions `u_w`,
`z_w` have gradient constants proportional to `A`, and `‖z_w‖²` is bounded by a multiple of `A`.
The factors are `constAu d`, `constAz d`, `constZz d`.  The gradient constant `4 A` of `w` itself is
`isGradConst_fixedPoint`; it is not part of the conclusion.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-- `4 ν⁻²`. -/
def constAu (d : ℕ) : ℝ := 4 * (nu d)⁻¹ ^ 2

/-- `4 (λ r_A)⁻²`. -/
def constAz (d : ℕ) : ℝ := 4 * (lam d * volA d)⁻¹ ^ 2

/-- `(2πc₀)⁻² d · 4 (λ r_A)⁻²`. -/
def constZz (d : ℕ) : ℝ := (2 * π * freq0 d)⁻¹ ^ 2 * (d * constAz d)

theorem constAu_nonneg (d : ℕ) : 0 ≤ constAu d := by unfold constAu; positivity

theorem constAz_nonneg (d : ℕ) : 0 ≤ constAz d := by unfold constAz; positivity

theorem constZz_nonneg (d : ℕ) : 0 ≤ constZz d := by
  have := constAz_nonneg d
  unfold constZz
  positivity

variable {d₀ : Pos d → ℝ}

/-- **U17, Step 1**: the fixed point.  Proof: `exists_fixedPoint_supBall` for the map
`w ↦ d₀ - 𝒩(w)` on `Lp ℝ 2`, with the value `0` off the ball; `abs_nonlinN_le`, `memLp_nonlinN`,
`eLpNorm_nonlinN_sub_le`, `nonlinN_congr`. -/
theorem exists_fixedPoint (hd : 1 ≤ d) (hd2 : MemLp d₀ 2)
    (hdb : ∀ x, |d₀ x| ≤ t0 d / 2) :
    ∃ w : Pos d → ℝ, Measurable w ∧ InBall w ∧ ∀ᵐ x, w x + nonlinN w x = d₀ x := by
  classical
  have hsub : ∀ {w : Pos d → ℝ}, InBall w → MemLp (fun x => d₀ x - nonlinN w x) 2 :=
    fun hw => hd2.sub (memLp_nonlinN hd hw)
  let N : Lp ℝ 2 (volume : Measure (Pos d)) → Lp ℝ 2 (volume : Measure (Pos d)) := fun f =>
    if h : InBall f then (hsub h).toLp else 0
  have hN : ∀ {f : Lp ℝ 2 (volume : Measure (Pos d))}, InBall f →
      N f =ᵐ[volume] fun x => d₀ x - nonlinN f x := fun {f} h => by
    have e : N f = (hsub h).toLp := dite_eq_left h
    rw [e]
    exact (hsub h).coeFn_toLp
  have hmap : ∀ f : Lp ℝ 2 (volume : Measure (Pos d)), (∀ᵐ x, |f x| ≤ t0 d) →
      ∀ᵐ x, |N f x| ≤ t0 d := fun f hf => by
    have hb : InBall f := ⟨Lp.memLp f, hf⟩
    filter_upwards [hN hb] with x hx
    rw [hx]
    exact (abs_sub _ _).trans (by linarith [hdb x, abs_nonlinN_le hd hb x])
  have hL : ∀ f g : Lp ℝ 2 (volume : Measure (Pos d)), (∀ᵐ x, |f x| ≤ t0 d) →
      (∀ᵐ x, |g x| ≤ t0 d) → ‖N f - N g‖ ≤ 1 / 2 * ‖f - g‖ := fun f g hf hg => by
    have hb : InBall f := ⟨Lp.memLp f, hf⟩
    have hb' : InBall g := ⟨Lp.memLp g, hg⟩
    have h1 : (N f - N g : Lp ℝ 2 (volume : Measure (Pos d))) =ᵐ[volume]
        fun x => nonlinN g x - nonlinN f x := by
      filter_upwards [hN hb, hN hb', Lp.coeFn_sub (N f) (N g)] with x a1 a2 a3
      rw [a3, Pi.sub_apply, a1, a2]
      ring
    have h2 : eLpNorm (fun x => g x - f x) 2 volume = ‖f - g‖ₑ := by
      rw [eNorm_sub_rev, Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g f] with x hx
      rw [hx, Pi.sub_apply]
    have h3 := eLpNorm_nonlinN_sub_le hd hb' hb
    rw [← eLpNorm_congr_ae h1, ← Lp.eNorm_def, h2, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by norm_num)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  obtain ⟨f, hf, hfix⟩ := exists_fixedPoint_supBall (t0_pos hd).le hmap hL
  have hb : InBall f := ⟨Lp.memLp f, hf⟩
  refine ⟨f, (Lp.stronglyMeasurable f).measurable, hb, ?_⟩
  have h := hN hb
  rw [hfix] at h
  filter_upwards [h] with x hx
  linarith

/-- **U17, Step 2**: the gradient constant of the fixed point.  Proof: `w_a = w(· + a)` satisfies
`w_a - w = Δ_a d₀ - (𝒩(w_a) - 𝒩(w))` by `nonlinN_shift`, so `‖w_a - w‖ ≤ ‖Δ_a d₀‖ + ½ ‖w_a - w‖`
with a finite norm. -/
theorem isGradConst_fixedPoint (hd : 1 ≤ d) (hd2 : MemLp d₀ 2) {w : Pos d → ℝ} (hw : InBall w)
    (h : ∀ᵐ x, w x + nonlinN w x = d₀ x) {A : ℝ≥0∞} (hA : IsGradConst d₀ A) :
    IsGradConst w (4 * A) := by
  intro a
  have hwa := hw.shift a
  have h1 := (measurePreserving_add_right (volume : Measure (Pos d)) a).quasiMeasurePreserving.ae h
  have hdm : AEStronglyMeasurable fun x => d₀ (x + a) - d₀ x :=
    (aestronglyMeasurable_shift hd2.aestronglyMeasurable a).sub hd2.aestronglyMeasurable
  have e : (fun x => w (x + a) - w x) =ᵐ[volume] (fun x => d₀ (x + a) - d₀ x) -
      fun x => nonlinN (fun y => w (y + a)) x - nonlinN w x := by
    filter_upwards [h, h1, nonlinN_shift hd hw a] with x a1 a2 a3
    rw [Pi.sub_apply, a3, ← a1, ← a2]
    ring
  set X := eLpNorm (fun x => w (x + a) - w x) 2 volume with hX
  set Y := eLpNorm (fun x => d₀ (x + a) - d₀ x) 2 volume with hY
  have hXt : X ≠ ⊤ := ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1
    (hwa.memLp.sub hw.memLp)).ne
  have h2 : X ≤ Y + ENNReal.ofReal (1 / 2) * X := by
    calc X ≤ Y + eLpNorm (fun x => nonlinN (fun y => w (y + a)) x - nonlinN w x) 2 volume := by
          rw [hX, eLpNorm_congr_ae e]
          exact eLpNorm_sub_le one_le_two
      _ ≤ _ := by
          gcongr
          exact eLpNorm_nonlinN_sub_le hd hwa hw
  have h3 : X ≤ 2 * Y := by
    rcases eq_or_ne Y ⊤ with hYt | hYt
    · rw [hYt, ENNReal.mul_top two_ne_zero]
      exact le_top
    · lift X to ℝ≥0 using hXt with X'
      lift Y to ℝ≥0 using hYt with Y'
      rw [ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe] at h2
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      rw [← NNReal.coe_le_coe] at h2 ⊢
      push_cast at h2 ⊢
      rw [Real.coe_toNNReal _ (by norm_num)] at h2
      linarith
  rw [diffSq_eq_eLpNorm_sq hw.memLp.aestronglyMeasurable, ← hX]
  calc X ^ 2 ≤ (2 * Y) ^ 2 := by gcongr
    _ = 4 * diffSq d₀ a := by
        rw [diffSq_eq_eLpNorm_sq hd2.aestronglyMeasurable, mul_pow, ← hY]
        norm_num
    _ ≤ 4 * (‖a‖ₑ ^ 2 * A) := by
        gcongr
        exact hA a
    _ = _ := by ring

/-- A gradient constant of `u_w`. -/
theorem isGradConst_uOf (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : InBall w) {A : ℝ≥0∞}
    (hA : IsGradConst w A) : IsGradConst (uOf w) (ENNReal.ofReal ((nu d)⁻¹ ^ 2) * A) := by
  intro z
  have h := eLpNorm_uOf_sub_le hd (hw.shift z).memLp hw.memLp
  simp only [uOf_shift] at h
  have h1 : 0 ≤ (nu d)⁻¹ := (inv_pos.2 (nu_pos hd)).le
  calc diffSq (uOf w) z ≤ (ENNReal.ofReal (nu d)⁻¹ *
        eLpNorm (fun x => w (x + z) - w x) 2 volume) ^ 2 := by
        rw [diffSq_eq_eLpNorm_sq (continuous_uOf hw.memLp).aestronglyMeasurable]
        gcongr
    _ = ENNReal.ofReal ((nu d)⁻¹ ^ 2) * diffSq w z := by
        rw [mul_pow, ← diffSq_eq_eLpNorm_sq hw.memLp.aestronglyMeasurable,
          ENNReal.ofReal_pow h1]
    _ ≤ ENNReal.ofReal ((nu d)⁻¹ ^ 2) * (‖z‖ₑ ^ 2 * A) := by
        gcongr
        exact hA z
    _ = _ := by ring

/-- A gradient constant of `z_w`. -/
theorem isGradConst_zOf (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : InBall w) {A : ℝ≥0∞}
    (hA : IsGradConst w A) :
    IsGradConst (zOf w) (ENNReal.ofReal ((lam d * volA d)⁻¹ ^ 2) * A) := by
  intro z
  have h := eLpNorm_zOf_sub_le hd (hw.shift z) hw
  have h1 : 0 ≤ (lam d * volA d)⁻¹ := (inv_pos.2 (mul_pos (lam_pos hd) (volA_pos hd))).le
  have e : (fun x => zOf (fun y => w (y + z)) x - zOf w x) =ᵐ[volume]
      fun x => zOf w (x + z) - zOf w x := by
    filter_upwards [zOf_shift hd hw z] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae e] at h
  calc diffSq (zOf w) z ≤ (ENNReal.ofReal (lam d * volA d)⁻¹ *
        eLpNorm (fun x => w (x + z) - w x) 2 volume) ^ 2 := by
        rw [diffSq_eq_eLpNorm_sq (measurable_zOf w).aestronglyMeasurable]
        gcongr
    _ = ENNReal.ofReal ((lam d * volA d)⁻¹ ^ 2) * diffSq w z := by
        rw [mul_pow, ← diffSq_eq_eLpNorm_sq hw.memLp.aestronglyMeasurable,
          ENNReal.ofReal_pow h1]
    _ ≤ ENNReal.ofReal ((lam d * volA d)⁻¹ ^ 2) * (‖z‖ₑ ^ 2 * A) := by
        gcongr
        exact hA z
    _ = _ := by ring

/-- **Proposition U17 (exact density)**, without the gradient constant `4 A` of `w`, which is
`isGradConst_fixedPoint`. -/
theorem exists_trial_exact (hd : 1 ≤ d) (hd2 : MemLp d₀ 2)
    (hdb : ∀ x, |d₀ x| ≤ t0 d / 2) {A : ℝ≥0∞} (hA : IsGradConst d₀ A) :
    ∃ w : Pos d → ℝ, InBall w ∧ (∀ᵐ x, fieldDens (trialField w) x = constR0 d + d₀ x) ∧
      IsGradConst (uOf w) (ENNReal.ofReal (constAu d) * A) ∧
      IsGradConst (zOf w) (ENNReal.ofReal (constAz d) * A) ∧
      ∫⁻ x, ‖zOf w x‖ₑ ^ 2 ≤ ENNReal.ofReal (constZz d) * A := by
  obtain ⟨w, -, hw, h⟩ := exists_fixedPoint hd hd2 hdb
  have h1 := isGradConst_fixedPoint hd hd2 hw h hA
  have e : ∀ r : ℝ, ENNReal.ofReal (4 * r) * A = ENNReal.ofReal r * (4 * A) := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    ring
  have hz : IsGradConst (zOf w) (ENNReal.ofReal (constAz d) * A) := by
    rw [constAz, e]
    exact isGradConst_zOf hd hw h1
  refine ⟨w, hw, ?_, ?_, hz, ?_⟩
  · filter_upwards [fieldDens_trialField_ae hd hw, h] with x h2 h3
    rw [h2, add_assoc, h3]
  · rw [constAu, e]
    exact isGradConst_uOf hd hw h1
  · refine (lintegral_zOf_sq_le hd hw).trans ?_
    have h2 := hz.dirichlet_le (memLp_zOf hd hw)
    have e2 : ENNReal.ofReal (constZz d) * A = ENNReal.ofReal ((2 * π * freq0 d)⁻¹ ^ 2) *
        (d * (ENNReal.ofReal (constAz d) * A)) := by
      rw [constZz, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ENNReal.ofReal_natCast]
      ring
    rw [e2]
    exact mul_le_mul_right h2 _

end Kinetic

module

public import NextOrder.Locality.CutTails
public import NextOrder.Locality.Headlines
public import NextOrder.Sphere.Link

/-!
# Corollary 3.5 and Theorem 1.1

The expected term is false for the densities `ρ_R` with Gaussian decay, and for every density that
agrees with `ρ_∞` in a large ball and has small tails (`gaussianCounterexample`).  Theorem 1.1 is
`expectedTermFails`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology Asymptotics
open scoped ENNReal NNReal ContDiff

namespace NextOrder.Loc

variable {d : ℕ}

theorem fishEye_eq_rhoInf (d : ℕ) : (fishEye d : Pos d → ℝ) = Sphere.rhoInf d :=
  funext fun x => (Sphere.rhoInf_eq x).symm

theorem isH1Density_fishEye (hd : 2 ≤ d) : IsH1Density (fishEye d) := by
  rw [fishEye_eq_rhoInf]; exact Sphere.isH1Density_rho hd

theorem energyP_fishEye_pos (hd : 2 ≤ d) : 0 < energyP .whole (fishEye d) := by
  change 0 < (gradCost _).toReal
  rw [fishEye_eq_rhoInf, Sphere.gradCost_rho hd, ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- Theorem 2.1 in the form that is used here: for some `b > β_d` the quotient for `Nρ_∞` is larger
than `b` for arbitrarily large `N`. -/
theorem frequently_ratioMult_fishEye (hd : 2 ≤ d) : ∃ b : ℝ, expectedCoeff d < b ∧
    ∃ᶠ N : ℝ in atTop, b < ratioMult .whole (fishEye d) N := by
  obtain ⟨b, h1, h2⟩ := Sphere.frequently_slow hd
  refine ⟨b, h1, ?_⟩
  have hK : 0 < 2 ^ d * L0 d := mul_pos (by positivity) (L0_pos d)
  have h3 : Tendsto (fun N : ℝ => N * (2 ^ d * L0 d)⁻¹) atTop atTop :=
    tendsto_id.atTop_mul_const (inv_pos.2 hK)
  refine h3.frequently ((h2.and_eventually (eventually_gt_atTop 0)).mono fun N hN => ?_)
  have h4 := hN.1
  rw [Sphere.ratio_slow (by omega) _ hN.2] at h4
  have h5 : mult (N * (2 ^ d * L0 d)⁻¹) (fishEye d) =
      fun x : Pos d => N * Sphere.powerDensity d d x := by
    funext x
    change N * (2 ^ d * L0 d)⁻¹ * (2 ^ d * L0 d * powerDensity d d x) = N * powerDensity d d x
    rw [← mul_assoc, mul_assoc N, inv_mul_cancel₀ hK.ne', mul_one]
  rw [ratioMult, h5]
  exact h4

theorem excess_mult_le {ρ : Pos d → ℝ} {C : ℝ≥0} (hC : TwoSidedWith d C) (hρ : IsH1Density ρ)
    {ρ' : Pos d → ℝ} (hρ' : IsH1Density ρ') {R : ℝ} (hR : 0 < R)
    (heq : ∀ᵐ x, ‖x‖ ≤ R → ρ x = ρ' x) {N : ℝ} (hN : 0 < N) :
    |excess .whole (mult N ρ) - excess .whole (mult N ρ')| ≤
      N * ((8 * C + 5 / 2) * (tail (R / 2) ρ + tail (R / 2) ρ')) := by
  have h := Loc.locality hC hρ hρ' (R := R / 2) (by positivity)
    (heq.mono fun x hx h1 => hx (by linarith)) hN
  rwa [one_div, inv_mul_le_iff₀ hN] at h

theorem energyP_mult (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    energyP .whole (mult N ρ) = N * energyP .whole ρ := by
  change (gradCost fun x => N * ρ x).toReal = N * (gradCost ρ).toReal
  rw [gradCost_const_mul hN.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le]

/-- If two densities agree in the ball of radius `R`, their gradient terms differ by the tails. -/
theorem energyP_le_add_tail {ρ ρ' : Pos d → ℝ} (hρ : IsH1Density ρ) (hρ' : IsH1Density ρ') {R : ℝ}
    (hR : 0 < R) (heq : ∀ᵐ x, ‖x‖ ≤ R → ρ x = ρ' x) :
    energyP .whole ρ ≤ energyP .whole ρ' + tail (R / 2) ρ := by
  obtain ⟨G, hG⟩ := hρ.sqrt_memH1
  obtain ⟨G', hG'⟩ := hρ'.sqrt_memH1
  have h1 := fun j => hG.loc.ae_eq_on hG'.loc (U := Metric.ball 0 R) Metric.isOpen_ball
    (heq.mono fun x hx h1 => by rw [hx (mem_ball_zero_iff.1 h1).le]) j
  have ht := (isLatDensity_triv hρ).1.tailOn_ne_top (R := R / 2) (by positivity)
  have key : gradCost ρ ≤ gradCost ρ' + tailOn univ (R / 2) ρ := by
    rw [← (isLatDensity_triv hρ).2, ← (isLatDensity_triv hρ').2, gradOn_eq hG.loc,
      gradOn_eq hG'.loc, tailOn_eq hG.loc, univ_inter, ← add_assoc]
    refine le_add_of_le_of_nonneg ?_ bot_le
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Measure.restrict_univ,
      ← lintegral_add_compl _ (Metric.isOpen_ball (x := (0 : Pos d)) (ε := R)).measurableSet]
    refine add_le_add ?_ (lintegral_mono_set fun x hx => ?_)
    · refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Metric.ball 0 R) _)
      refine lintegral_congr_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_)
      filter_upwards [h1 j] with x hx hxU
      rw [hx hxU]
    · have h2 : R ≤ ‖x‖ := by simpa using hx
      change R / 2 / 2 < ‖x‖
      linarith
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hρ'.gradCost_lt_top.ne, ht⟩) key
  rwa [ENNReal.toReal_add hρ'.gradCost_lt_top.ne ht] at h3

/-- **Corollary 3.5**, second part, with the constant `K`. -/
theorem gauss_aux (hd : 2 ≤ d) (K : ℝ) : ∃ Rd : ℝ, 1 ≤ Rd ∧ ∀ R : ℝ, Rd ≤ R →
    ∀ ρ : Pos d → ℝ, IsH1Density ρ → (∀ᵐ x, ‖x‖ ≤ R → ρ x = fishEye d x) →
      tailE (R / 2) ρ ≤ ENNReal.ofReal (K * (R ^ (d + 2))⁻¹) →
        ((expectedCoeff d : ℝ) : EReal) < limsupRatioMult .whole ρ := by
  obtain ⟨C, hC⟩ := exists_twoSidedWith hd
  obtain ⟨A, A0, hA⟩ := exists_tail_bound hd
  obtain ⟨b, hb, hfr⟩ := frequently_ratioMult_fishEye hd
  set p := energyP .whole (fishEye d) with hp
  have p0 : 0 < p := energyP_fishEye_pos hd
  have hβ : 0 ≤ expectedCoeff d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨b₁, hb1, hb2⟩ := exists_between hb
  have hb0 : 0 < b₁ := hβ.trans_lt hb1
  set C' : ℝ := 8 * C + 5 / 2 with hC'
  have C0 : 0 < C' := by have := C.2; positivity
  -- the size of the tails
  let τ : ℝ → ℝ := fun R => (max K 0 + A) * (R ^ (d + 2))⁻¹
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (α := ℝ) (n := d + 2) (by omega)).inv_tendsto_atTop.const_mul
      (max K 0 + A)
    simpa using this
  have hsmall : 0 < min p ((b - b₁) * p / (C' + b₁)) :=
    lt_min p0 (div_pos (mul_pos (by linarith) p0) (by linarith))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hτ.eventually (gt_mem_nhds hsmall))
  refine ⟨max R₀ 1, le_max_right _ _, fun R hR ρ hρ heq ht => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hsm := hR₀ R ((le_max_left _ _).trans hR)
  have hpow : 0 < (R ^ (d + 2))⁻¹ := by positivity
  have hρ' := isH1Density_fishEye hd
  have t1 : tail (R / 2) ρ ≤ max K 0 * (R ^ (d + 2))⁻¹ := by
    rw [← tailE_toReal hρ]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (ht.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
  have t2 : tail (R / 2) (fishEye d) ≤ A * (R ^ (d + 2))⁻¹ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hA R hR0).1
  have t1' : 0 ≤ tail (R / 2) ρ := ENNReal.toReal_nonneg
  have t2' : 0 ≤ tail (R / 2) (fishEye d) := ENNReal.toReal_nonneg
  have t3 : tail (R / 2) ρ + tail (R / 2) (fishEye d) ≤ τ R := by
    simp only [τ]; rw [add_mul]; exact add_le_add t1 t2
  have hτp : τ R < p := hsm.trans_le (min_le_left _ _)
  have hτb : τ R * (C' + b₁) < (b - b₁) * p := by
    have := hsm.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by linarith)] at this
  have P1 : energyP .whole ρ ≤ p + τ R :=
    (energyP_le_add_tail hρ hρ' hR0 heq).trans (by linarith)
  have P2 : 0 < energyP .whole ρ := by
    have := energyP_le_add_tail hρ' hρ hR0 (heq.mono fun x hx h => (hx h).symm)
    linarith
  -- the quotient
  have key : ∃ᶠ N : ℝ in atTop, b₁ ≤ ratioMult .whole ρ N := by
    refine (hfr.and_eventually (eventually_gt_atTop 0)).mono fun N hN => ?_
    obtain ⟨h1, hN0⟩ := hN
    rw [ratioMult, energyP_mult _ hN0, lt_div_iff₀ (mul_pos hN0 p0)] at h1
    rw [ratioMult, energyP_mult _ hN0, le_div_iff₀ (mul_pos hN0 P2)]
    have h2 := (abs_le.1 (excess_mult_le hC hρ hρ' hR0 heq hN0)).1
    rw [← hC'] at h2
    have h3 : N * (C' * (tail (R / 2) ρ + tail (R / 2) (fishEye d))) ≤ N * (C' * τ R) := by gcongr
    have h4 : b₁ * (N * energyP .whole ρ) ≤ b₁ * (N * (p + τ R)) := by gcongr
    have h5 : N * (τ R * (C' + b₁)) ≤ N * ((b - b₁) * p) := by gcongr
    linarith
  have h1 : ((b₁ : ℝ) : EReal) ≤ limsupRatioMult .whole ρ :=
    le_limsup_of_frequently_le (key.mono fun N hN => EReal.coe_le_coe_iff.2 hN)
  exact (EReal.coe_lt_coe_iff.2 hb1).trans_le h1

/-- For `N > 0` the quotients of `ρ_N` and of `Nρ` agree, in the whole space. -/
theorem ratio_whole_eq (hd : 1 ≤ d) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    ratio .whole ρ N = ratioMult .whole ρ N := Sphere.ratio_slow hd ρ hN

theorem limsupRatio_whole_eq (hd : 1 ≤ d) (ρ : Pos d → ℝ) :
    limsupRatio .whole ρ = limsupRatioMult .whole ρ :=
  limsup_congr ((eventually_gt_atTop 0).mono fun N hN => by rw [ratio_whole_eq hd ρ hN])

/-- If the limit superior of the quotient is larger than `β_d`, the expected term is false. -/
theorem not_expectedTerm (hd : 2 ≤ d) {g : Geom} {ρ : Pos d → ℝ}
    (h : ((expectedCoeff d : ℝ) : EReal) < limsupRatio g ρ) : ¬ ExpectedTerm g ρ := by
  intro he
  obtain ⟨b, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have h1' : expectedCoeff d < b := EReal.coe_lt_coe_iff.1 h1
  have h3 : ∃ᶠ N : ℝ in atTop, ((b : ℝ) : EReal) < ((ratio g ρ N : ℝ) : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) h2
  have h4 := he.def (sub_pos.2 h1')
  obtain ⟨N, hN1, hN2⟩ := (h3.and_eventually h4).exists
  have hN1' : b < ratio g ρ N := EReal.coe_lt_coe_iff.1 hN1
  rw [ratio] at hN1'
  set P := energyP (slowGeom d g N) (slow ρ N) with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hβ : 0 ≤ expectedCoeff d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by positivity)
  rcases hP0.eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hN1'; linarith
  · rw [lt_div_iff₀ h0, excess] at hN1'
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hP0] at hN2
    have := (le_abs_self _).trans hN2
    linarith

end NextOrder.Loc

namespace NextOrder
open Loc

/-- **Corollary 3.5** of the paper. -/
theorem gaussianCounterexample : GaussianCounterexample := fun d hd => by
  refine ⟨?_, gauss_aux hd⟩
  obtain ⟨A, A0, hA⟩ := exists_tail_bound hd
  obtain ⟨Rd, h1, h2⟩ := gauss_aux hd A
  refine ⟨Rd, h1, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hH := isH1Density_cutFishEye hd hR0
  obtain ⟨G, hG⟩ := hH.sqrt_memH1
  refine h2 R hR _ hH (.of_forall fun x hx => cutFishEye_eq_fishEye hR0 hx) ?_
  rw [tailE_eq ⟨G, hG.loc⟩]
  exact (hA R hR0).2

/-- **(3.3)**, second part of Lemma 3.4: with a constant `A` that depends on `d` only, the tails of
`ρ_R` and `ρ_∞` and the difference of their gradient terms are at most `A R^{-d-2}`.  (The paper has
`R ≥ 2`; it is true for all `R > 0`.) -/
theorem cutDensityTails : CutDensityTails := by
  intro d hd
  obtain ⟨A, A0, hA⟩ := exists_tail_bound hd
  refine ⟨2 * A, by positivity, fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := hA R hR
  have hH := isH1Density_cutFishEye hd hR
  have hH' := isH1Density_fishEye hd
  have hp : 0 ≤ A * (R ^ (d + 2))⁻¹ := by positivity
  have e : 2 * A * (R ^ (d + 2))⁻¹ = A * (R ^ (d + 2))⁻¹ + A * (R ^ (d + 2))⁻¹ := by ring
  constructor
  · obtain ⟨G, hG⟩ := hH.sqrt_memH1
    obtain ⟨G', hG'⟩ := hH'.sqrt_memH1
    rw [tailE_eq ⟨G, hG.loc⟩, tailE_eq ⟨G', hG'.loc⟩, e, ENNReal.ofReal_add hp hp]
    exact add_le_add h2 h1
  · have heq : ∀ x : Pos d, ‖x‖ ≤ R → cutFishEye d R x = fishEye d x := fun x hx =>
      cutFishEye_eq_fishEye hR hx
    have p1 := energyP_le_add_tail hH hH' hR (.of_forall heq)
    have p2 := energyP_le_add_tail hH' hH hR (.of_forall fun x hx => (heq x hx).symm)
    have q1 : tail (R / 2) (cutFishEye d R) ≤ A * (R ^ (d + 2))⁻¹ :=
      ENNReal.toReal_le_of_le_ofReal hp h2
    have q2 : tail (R / 2) (fishEye d) ≤ A * (R ^ (d + 2))⁻¹ :=
      ENNReal.toReal_le_of_le_ofReal hp h1
    rw [abs_le, e]
    constructor <;> linarith

/-- **Theorem 1.1** of the paper: the expected term is false for `(1+|x|²)^{-d}`, and for a smooth,
strictly positive density with Gaussian decay. -/
theorem expectedTermFails : ExpectedTermFails := fun d hd => by
  refine ⟨expectedTerm_fails_power d hd, ?_⟩
  obtain ⟨Rd, h1, h2⟩ := (gaussianCounterexample d hd).1
  obtain ⟨a1, a2, -, a4⟩ := cutDensityDecay d hd Rd h1
  have h3 : ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole (cutFishEye d Rd) := by
    rw [limsupRatio_whole_eq (by omega)]; exact h2 Rd le_rfl
  exact ⟨_, a1, a2, a4, not_expectedTerm hd h3, h3⟩

end NextOrder

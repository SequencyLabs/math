/-
The rounds of the proof of the sharp bound: from a good state to a better one.
-/
module

public import Determinant.Finish
public import Determinant.NextState
public import Determinant.RoundStep
public import Determinant.StartState
public import Determinant.Tolerance

/-!
# The rounds

`IsGood A N ρ G W lam` collects what one rounding step needs from a state.

* `exists_good_start`: the first state is good and its slack moment is at most `C N^(-3)`.
* `exists_good_step`: rounding and going back to a state gives a good state again, and the slack
  moment is smaller by the factor `N^(-2)`.
* `exists_slater_large_data`: the first state, three such steps, a fourth rounding and the last
  step give the bound `B 1 ρ + C errJ` for all large `N`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}

/-! ## The allowed error -/

/-- The allowed error is not negative. -/
theorem errJ_nonneg (N : ℕ) (G : Fin d → Rd d → ℝ) (h0 : ∀ x, 0 ≤ ρ x) : 0 ≤ errJ N ρ G :=
  add_nonneg (sum_integral_sq_nonneg G) (mul_nonneg (by positivity) (B_nonneg 1 h0))

/-- The gradient term is at most the allowed error. -/
theorem grad_le_errJ (N : ℕ) (G : Fin d → Rd d → ℝ) (h0 : ∀ x, 0 ≤ ρ x) :
    ∑ j, ∫ x, G j x ^ 2 ≤ errJ N ρ G :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (B_nonneg 1 h0))

/-- The semiclassical energy is at most `N^(2/3)` times the allowed error. -/
theorem B_le_errJ (hN : 1 ≤ N) (G : Fin d → Rd d → ℝ) :
    B 1 ρ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * errJ N ρ G := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hN0]
    norm_num
  have h2 : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * ∑ j, ∫ x, G j x ^ 2 :=
    mul_nonneg (by positivity) (sum_integral_sq_nonneg G)
  rw [errJ, mul_add, ← mul_assoc, h1, one_mul]
  linarith

/-- The excess of a state with energy at most `B 1 ρ + A errJ`. -/
theorem excess_le {A : ℝ} (hA : 0 ≤ A) (h0 : ∀ x, 0 ≤ ρ x) {W : Rd d → Vec n}
    (h : energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G)) :
    excess ρ G W ≤ (A + 1) * errJ N ρ G := by
  have hJ := errJ_nonneg N G h0
  have h1 : (energy W).toReal ≤ B 1 ρ + A * errJ N ρ G :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg (B_nonneg 1 h0) (by positivity)) h
  have h2 : max ((energy W).toReal - B 1 ρ) 0 ≤ A * errJ N ρ G :=
    max_le (by linarith) (by positivity)
  rw [excess, add_mul, one_mul]
  exact add_le_add h2 (grad_le_errJ N G h0)

/-! ## The slack -/

/-- The slack density is at most `ρ`. -/
theorem IsState.norm_slack_sq_le {W : Rd d → Vec n} {lam : Fin n → ℝ} (h : IsState ρ W lam)
    (h0 : ∀ x, 0 ≤ ρ x) (x : Rd d) : ‖slack lam W x‖ ^ 2 ≤ ρ x := by
  rw [← Real.sq_sqrt (h0 x), ← h.norm_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slack_apply, mul_pow, Real.sq_sqrt (sub_nonneg.2 (h.le_one i))]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [h.nonneg i])

/-- The slack moment is not negative. -/
theorem slackMoment_nonneg (h0 : ∀ x, 0 ≤ ρ x) (lam : Fin n → ℝ) (W : Rd d → Vec n) :
    0 ≤ slackMoment ρ lam W :=
  mul_nonneg (Even.pow_nonneg (by decide) _)
    (integral_nonneg fun x => mul_nonneg (h0 x) (Even.pow_nonneg (by decide) _))

/-- The integral in the slack moment is at most `N`. -/
theorem IsState.integral_slack_le {W : Rd d → Vec n} {lam : Fin n → ℝ} (h : IsState ρ W lam)
    (hD : IsData N ρ G) : ∫ x, ρ x * (‖slack lam W x‖ ^ 2 / ρ x) ^ 12 ≤ N := by
  have h0 := hD.admissible.nonneg
  rw [← hD.mass]
  refine integral_mono_of_nonneg
    (.of_forall fun x => mul_nonneg (h0 x) (Even.pow_nonneg (by decide) _))
    (admissible_integrable hD.admissible) (.of_forall fun x => ?_)
  refine mul_le_of_le_one_right (h0 x) (pow_le_one₀ (div_nonneg (sq_nonneg _) (h0 x)) ?_)
  exact div_le_one_of_le₀ (h.norm_slack_sq_le h0 x) (h0 x)

/-! ## Good states -/

/-- What a rounding step needs from a state. -/
structure IsGood (A : ℝ) (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ) (W : Rd d → Vec n)
    (lam : Fin n → ℝ) : Prop where
  state : IsState ρ W lam
  energy_le : energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G)
  one_le_frac : 1 ≤ frac lam
  slack_le : (√(frac lam))⁻¹ * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
    (energy (slack lam W)).toReal) ≤ A * errJ N ρ G

/-- A state with energy at most `B 1 ρ + A errJ`, whose slack has the potential energy `K T errJ`
with `T ≤ 2 √(frac lam)`, is good. -/
theorem exists_good (hd : 2 ≤ d) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) : ∃ C : ℝ, A ≤ C ∧
    ∀ (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam →
        energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G) → 1 ≤ frac lam →
        ∀ T : ℝ, 1 ≤ T → T ≤ 2 * √(frac lam) →
        ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 ≤ K * T * errJ N ρ G →
        IsGood C N ρ G W lam := by
  obtain ⟨C₂, hC₂, h2⟩ := slack_energy hd
  set M : ℝ := K + C₂ * (A + 1 + K) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨A + 2 * M, by linarith, fun N ρ G hD n W lam hW hE hf T hT hT2 hpot => ?_⟩
  have h0 := hD.admissible.nonneg
  have hJ := errJ_nonneg N G h0
  have hs : 0 < √(frac lam) := Real.sqrt_pos.2 (by linarith)
  refine ⟨hW, hE.trans (ENNReal.ofReal_le_ofReal ?_), hf, ?_⟩
  · gcongr
    linarith
  have h3 := h2 ρ G hD.measurable hD.admissible n W lam hW
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have h4 := excess_le hA h0 hE
  have h5 : (A + 1) * errJ N ρ G ≤ (A + 1) * T * errJ N ρ G := by
    rw [mul_assoc]
    gcongr
    exact le_mul_of_one_le_left hJ hT
  set p : ℝ := ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2
  have h6 : p + (energy (slack lam W)).toReal ≤ M * T * errJ N ρ G := by
    calc p + (energy (slack lam W)).toReal
        ≤ K * T * errJ N ρ G + C₂ * ((A + 1) * T * errJ N ρ G + K * T * errJ N ρ G) := by
          refine add_le_add hpot (h3.trans ?_)
          gcongr
          exact h4.trans h5
      _ = M * T * errJ N ρ G := by rw [hM]; ring
  rw [inv_mul_le_iff₀ hs]
  calc _ ≤ M * T * errJ N ρ G := h6
    _ ≤ M * (2 * √(frac lam)) * errJ N ρ G := by gcongr
    _ ≤ √(frac lam) * ((A + 2 * M) * errJ N ρ G) := by
        have : 0 ≤ √(frac lam) * (A * errJ N ρ G) := by positivity
        linarith

/-- **The first state is good.** -/
theorem exists_good_start (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (N : ℕ), 3 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsGood A N ρ G W lam ∧
        slackMoment ρ lam W ≤ A * (N : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_start_state hd
  obtain ⟨C₁, hC₁, h1⟩ := slack_potential hd
  obtain ⟨C, hC, h2⟩ := exists_good hd C₀ (C₁ * (2 * (C₀ + 1))) hC₀ (by positivity)
  refine ⟨C + 64, by linarith, fun N hN ρ G hD => ?_⟩
  obtain ⟨n, W, lam, hW, hE, hf⟩ := h0 N hN ρ G hD.measurable hD.admissible hD.mass
  have hE' : energy W ≤ ENNReal.ofReal (B 1 ρ + C₀ * errJ N ρ G) := hE
  have hf' : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ frac lam := hf
  have hρ := hD.admissible.nonneg
  have hJ := errJ_nonneg N G hρ
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  have hT2 : (N : ℝ) ^ ((2 : ℝ) / 3) = T ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hT3 : T ^ 3 = N := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  rw [hT2] at hf'
  have hf1 : 1 ≤ frac lam := by
    refine le_trans ?_ hf'
    by_contra h3
    push Not at h3
    have h4 : T ^ 2 < 2 := by linarith
    have h5 : T < 3 / 2 := by nlinarith
    nlinarith
  have hTf : T ≤ 2 * √(frac lam) := by
    have h3 := Real.sq_sqrt (by linarith : 0 ≤ frac lam)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, h3]
    nlinarith
  have hex := excess_le hC₀ hρ hE'
  have hex0 : 0 ≤ excess ρ G W := add_nonneg (le_max_right _ _) (sum_integral_sq_nonneg G)
  have hB := B_le_errJ (ρ := ρ) (by lia : 1 ≤ N) G
  rw [hT2] at hB
  have hB0 := B_nonneg 1 hρ
  have hsq : √(excess ρ G W * B 1 ρ) ≤ (C₀ + 1) * T * errJ N ρ G := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc excess ρ G W * B 1 ρ ≤ ((C₀ + 1) * errJ N ρ G) * (T ^ 2 * errJ N ρ G) := by gcongr
      _ = (C₀ + 1) * (T * errJ N ρ G) ^ 2 := by ring
      _ ≤ (C₀ + 1) ^ 2 * (T * errJ N ρ G) ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  have hpot := h1 ρ G hD.measurable hD.admissible n W lam hW
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have hgood := h2 N ρ G hD n W lam hW hE' hf1 T hT1 hTf (hpot.trans (by
    rw [mul_assoc C₁, mul_assoc C₁]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h3 : (C₀ + 1) * errJ N ρ G ≤ (C₀ + 1) * T * errJ N ρ G := by
      rw [mul_assoc]
      gcongr
      exact le_mul_of_one_le_left hJ hT1
    linarith))
  refine ⟨n, W, lam, ⟨hgood.state, hgood.energy_le.trans (ENNReal.ofReal_le_ofReal ?_), hf1,
    hgood.slack_le.trans ?_⟩, ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · have h3 : (frac lam)⁻¹ ≤ 2 * (T ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, ← inv_div]
      exact inv_anti₀ (by positivity) hf'
    have h4 : (N : ℝ) ^ (-3 : ℝ) = (T ^ 9)⁻¹ := by
      rw [Real.rpow_neg hN0.le, ← hT3]
      norm_num
      ring
    calc slackMoment ρ lam W ≤ (2 * (T ^ 2)⁻¹) ^ 6 * N := by
          refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h3 6)
            (hW.integral_slack_le hD) ?_ (by positivity)
          exact integral_nonneg fun x => mul_nonneg (hρ x) (Even.pow_nonneg (by decide) _)
      _ = 64 * (N : ℝ) ^ (-3 : ℝ) := by
          rw [h4, ← hT3]
          field_simp
          norm_num
      _ ≤ (C + 64) * (N : ℝ) ^ (-3 : ℝ) := by
          gcongr
          linarith

/-- The constant of a round can be made larger. -/
theorem IsRound.mono {A A' X : ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}
    (h : IsRound A N ρ G X S e k) (hA : A ≤ A') (hX : 0 ≤ X) (h0 : ∀ x, 0 ≤ ρ x) :
    IsRound A' N ρ G X S e k := by
  have hJ := errJ_nonneg N G h0
  have h1 : A * errJ N ρ G ≤ A' * errJ N ρ G := by gcongr
  exact
    { h with
      energy_le := h.energy_le.trans (ENNReal.ofReal_le_ofReal (by linarith))
      pot_le := h.pot_le.trans h1
      moment_le := h.moment_le.trans (by gcongr)
      cost := fun m f hf hf1 => (h.cost m f hf hf1).trans (by gcongr) }

/-- **Rounding, then back to a state.**  The slack moment is multiplied by `C N^(-2)`. -/
theorem exists_good_step (hd : 2 ≤ d) (A s : ℝ) (hA : 0 ≤ A) (hs : 3 ≤ s) (hs7 : s ≤ 7) :
    ∃ (A' : ℝ) (N₀ : ℕ), 0 ≤ A' ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      (∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsGood A N ρ G W lam ∧
        slackMoment ρ lam W ≤ A * (N : ℝ) ^ (-s)) →
      ∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsGood A' N ρ G W lam ∧
        slackMoment ρ lam W ≤ A' * (N : ℝ) ^ (-(s + 2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_round hd A hA
  obtain ⟨C₂, N₀, hC₂, h2⟩ := exists_next_state hd (max A C₁) (hA.trans (le_max_left _ _))
  obtain ⟨C, hC, h3⟩ := exists_good hd C₂ C₂ hC₂ hC₂
  have hC' : 0 ≤ C := hC₂.trans hC
  refine ⟨C + C₂ * (A + 1), N₀, by positivity, fun N hNN hN ρ G hD => ?_⟩
  rintro ⟨n, W, lam, hW, hX⟩
  have hρ := hD.admissible.nonneg
  have hJ := errJ_nonneg N G hρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hX0 := slackMoment_nonneg hρ lam W
  obtain ⟨S, e, k, hS⟩ := h1 N hN ρ G hD n W lam hW.state hW.energy_le hW.one_le_frac hW.slack_le
  have hX3 : slackMoment ρ lam W ≤ max A C₁ * (N : ℝ) ^ (-3 : ℝ) := by
    refine hX.trans ?_
    gcongr
    exact le_max_left _ _
  obtain ⟨n', W', lam', hW', hE', hf', hX', hp'⟩ :=
    h2 N hNN hN ρ G hD _ S e k (hS.mono (le_max_right _ _) hX0 hρ) hX0 hX3
  have hf1 : 1 ≤ frac lam' := (Real.one_le_rpow hN1 (by norm_num)).trans hf'
  have hTf : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 * √(frac lam') := by
    have h4 : (N : ℝ) ^ ((1 : ℝ) / 6) = √((N : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      norm_num
    have h5 := Real.sqrt_le_sqrt hf'
    rw [h4]
    linarith [Real.sqrt_nonneg (frac lam')]
  have hgood := h3 N ρ G hD n' W' lam' hW' hE' hf1 _ (Real.one_le_rpow hN1 (by norm_num)) hTf hp'
  have hC0 : C ≤ C + C₂ * (A + 1) := le_add_of_nonneg_right (by positivity)
  refine ⟨n', W', lam', ⟨hgood.state, hgood.energy_le.trans (ENNReal.ofReal_le_ofReal ?_), hf1,
    hgood.slack_le.trans ?_⟩, hX'.trans ?_⟩
  · gcongr
  · gcongr
  · have h4 : (N : ℝ) ^ (-7 : ℝ) ≤ (N : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc C₂ * (N : ℝ) ^ (-2 : ℝ) * (slackMoment ρ lam W + (N : ℝ) ^ (-7 : ℝ))
        ≤ C₂ * (N : ℝ) ^ (-2 : ℝ) * (A * (N : ℝ) ^ (-s) + (N : ℝ) ^ (-s)) := by gcongr
      _ = C₂ * (A + 1) * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (-s)) := by ring
      _ = C₂ * (A + 1) * (N : ℝ) ^ (-(s + 2)) := by
          rw [← Real.rpow_add hN0]
          congr 2
          ring
      _ ≤ (C + C₂ * (A + 1)) * (N : ℝ) ^ (-(s + 2)) := by
          gcongr
          linarith

/-- After three steps the slack moment is at most `A N^(-9)`. -/
theorem exists_good_nine (hd : 2 ≤ d) : ∃ (A : ℝ) (N₀ : ℕ), 0 ≤ A ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsGood A N ρ G W lam ∧
        slackMoment ρ lam W ≤ A * (N : ℝ) ^ (-9 : ℝ) := by
  obtain ⟨A₀, hA₀, h0⟩ := exists_good_start hd
  obtain ⟨A₁, N₁, hA₁, h1⟩ := exists_good_step hd A₀ 3 hA₀ (by norm_num) (by norm_num)
  obtain ⟨A₂, N₂, hA₂, h2⟩ := exists_good_step hd A₁ (3 + 2) hA₁ (by norm_num) (by norm_num)
  obtain ⟨A₃, N₃, hA₃, h3⟩ := exists_good_step hd A₂ (3 + 2 + 2) hA₂ (by norm_num) (by norm_num)
  refine ⟨A₃, 3 + N₁ + N₂ + N₃, hA₃, fun N hNN hN ρ G hD => ?_⟩
  have h4 := h3 N (by lia) hN ρ G hD <| h2 N (by lia) hN ρ G hD <| h1 N (by lia) hN ρ G hD <|
    h0 N (by lia) ρ G hD
  norm_num at h4 ⊢
  exact h4

/-- **The sharp bound for one spin state and large `N`.** -/
theorem exists_slater_large_data (hd : 2 ≤ d) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) := by
  obtain ⟨A, N₁, hA, h1⟩ := exists_good_nine hd
  obtain ⟨C₁, hC₁, h2⟩ := exists_round hd A hA
  obtain ⟨C, N₂, hC, h3⟩ := exists_slater_of_round hd (max A C₁) (hA.trans (le_max_left _ _))
  refine ⟨C, max N₁ N₂, hC, fun N hNN hN ρ G hD => ?_⟩
  have hρ := hD.admissible.nonneg
  obtain ⟨n, W, lam, hW, hX⟩ := h1 N ((le_max_left _ _).trans hNN) hN ρ G hD
  obtain ⟨S, e, k, hS⟩ := h2 N hN ρ G hD n W lam hW.state hW.energy_le hW.one_le_frac hW.slack_le
  refine h3 N ((le_max_right _ _).trans hNN) hN ρ G hD _ S e k
    (hS.mono (le_max_right _ _) (slackMoment_nonneg hρ lam W) hρ) (hX.trans ?_)
  gcongr
  exact le_max_left _ _

end Determinant

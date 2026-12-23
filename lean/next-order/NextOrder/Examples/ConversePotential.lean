module

public import NextOrder.Stub.X1
public import NextOrder.Stub.X5
public import NextOrder.Stub.X6
public import NextOrder.Stub.X8
public import NextOrder.Stub.X14

/-!
# A radial potential whose closed orbits have a Rajchman measure of actions (node X34)

`exists_converse_potential`: Lemmas 10.4 and 10.5 of the paper.

*The potential.*  Let `Q ∈ C^∞(ℝ)` vanish near `[1, ∞)`, `q(ζ) = Q(1-ζ²)` for `ζ > 0` and `q = 0`
otherwise, `τ(ζ) = -ζ - log (1-ζ) + q(ζ)` and `U = artanh + c τ` with a small number `c > 0`.  Then
`s = e^{2U} = (1+ζ)/(1-ζ) e^{2cτ}` is smooth with `s' > 0` on `(-2, 1)`, and it maps `[-1, 1)` onto
`[0, ∞)`.  So `W(x) = (1-ζ)² e^{-2cτ(ζ)}`, `s(ζ) = |x|²`, is a smooth function on `ℝ^d` with
`|x|² W = 1 - ζ²` (`Conv.pot`), also at `x = 0`.

*The angle.*  `turn L = 2π (1 + c E(L))` with `E(L) = 1 - L + v(L)/π`, where `v` and `Q` are
related by Abel's equation (`exists_abel_of_tsupport`).  So every `v ∈ C_c^∞((0,1))` occurs.

*The coefficients* (`Conv.exists_data`).  With `k` and `K` from `exists_fat_critical` and a smooth
function `B ≥ 0` with `{B ≠ 0} = (1/8, 7/8) \ K` one takes, near `K`,
`E = 1/2 - k'/π + c₁ B' + c₂ (L B)'`.  This is `1/2` on `K`, and irrational almost everywhere
outside `K` for suitable `c₁, c₂` (`exists_generic`).

*The action.*  With `c = 1/j`, `n = 2j`, `m = 2j+1` the derivative of
`n (radAction L - L turn L) + 2π m L` is `4π (1/2 - E)`, by `radAction_deriv`.  So
`n radAction L = s₀ + 4 k(L)` on `K`, and the integral tends to `0` by the choice of `k`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Complex
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ}

namespace Ex

namespace Conv

/-! ### The profile with a perturbation `q` -/

/-- The conditions on the perturbation `q` and the small number `c`. -/
structure Pert (q : ℝ → ℝ) (c M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  dzero : ∀ ζ ≤ 0, deriv q ζ = 0
  bd : ∀ ζ < 1, |q ζ| ≤ M
  dbd : ∀ ζ, 0 ≤ ζ → ζ < 1 → |deriv q ζ| ≤ M
  c_pos : 0 < c
  c_le : 2 * c ≤ 1
  c_small : c * (1 / 4 + M) ≤ 1 / 2

/-- `τ(ζ) = -ζ - log (1-ζ) + q(ζ)`. -/
def tau (q : ℝ → ℝ) (ζ : ℝ) : ℝ := -ζ - Real.log (1 - ζ) + q ζ

/-- `|x|²` as a function of `ζ`: `s(ζ) = (1+ζ)/(1-ζ) e^{2cτ(ζ)}`. -/
def prS (q : ℝ → ℝ) (c ζ : ℝ) : ℝ := (1 + ζ) / (1 - ζ) * Real.exp (2 * c * tau q ζ)

/-- `U = artanh + cτ`, so that `e^{2U} = s`. -/
def prU (q : ℝ → ℝ) (c ζ : ℝ) : ℝ :=
  (Real.log (1 + ζ) - Real.log (1 - ζ)) / 2 + c * tau q ζ

/-- `u = U'`. -/
def pru (q : ℝ → ℝ) (c ζ : ℝ) : ℝ := 1 / (1 - ζ ^ 2) + c * (ζ / (1 - ζ) + deriv q ζ)

/-- The inverse of `s` on `(-2, 1)`. -/
def zOf (q : ℝ → ℝ) (c : ℝ) : ℝ → ℝ := Function.invFunOn (prS q c) (Ioo (-2) 1)

/-- The potential: `W(x) = (1-ζ)² e^{-2cτ(ζ)}` at `s(ζ) = |x|²`. -/
def pot (d : ℕ) (q : ℝ → ℝ) (c : ℝ) (x : Pos d) : ℝ :=
  (1 - zOf q c (‖x‖ ^ 2)) ^ 2 * Real.exp (-(2 * c * tau q (zOf q c (‖x‖ ^ 2))))

/-- `(1-ζ²) u(ζ) = 1 + c (ζ(1+ζ) + (1-ζ²) q'(ζ))`. -/
def fac (q : ℝ → ℝ) (c ζ : ℝ) : ℝ := 1 + c * (ζ * (1 + ζ) + (1 - ζ ^ 2) * deriv q ζ)

section

variable {q : ℝ → ℝ} {c M ζ : ℝ}

theorem Pert.M_nonneg (h : Pert q c M) : 0 ≤ M := (abs_nonneg _).trans (h.bd 0 one_pos)

theorem half_le_fac (h : Pert q c M) (h1 : ζ < 1) : 1 / 2 ≤ fac q c ζ := by
  have h2 : -(1 / 4 + M) ≤ ζ * (1 + ζ) + (1 - ζ ^ 2) * deriv q ζ := by
    have h3 : -(1 / 4) ≤ ζ * (1 + ζ) := by nlinarith [sq_nonneg (ζ + 1 / 2)]
    rcases le_total ζ 0 with h0 | h0
    · rw [h.dzero ζ h0]
      linarith [h.M_nonneg]
    · have h4 := abs_le.1 (h.dbd ζ h0 h1)
      have h5 : 0 ≤ 1 - ζ ^ 2 := by nlinarith
      have h6 : 1 - ζ ^ 2 ≤ 1 := by nlinarith
      nlinarith [h.M_nonneg]
  have := mul_le_mul_of_nonneg_left h2 h.c_pos.le
  have := h.c_small
  unfold fac
  linarith

theorem hasDerivAt_tau (hq : ContDiff ℝ ∞ q) (h1 : ζ < 1) :
    HasDerivAt (tau q) (ζ / (1 - ζ) + deriv q ζ) ζ := by
  have h2 : (1 - ζ) ≠ 0 := by linarith
  have h3 := (((hasDerivAt_id ζ).neg).sub (((hasDerivAt_id ζ).const_sub 1).log h2)).add
    (hq.differentiable (by simp) ζ).hasDerivAt
  refine h3.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_prS (hq : ContDiff ℝ ∞ q) (h1 : ζ < 1) :
    HasDerivAt (prS q c) (2 * Real.exp (2 * c * tau q ζ) / (1 - ζ) ^ 2 * fac q c ζ) ζ := by
  have h2 : (1 - ζ) ≠ 0 := by linarith
  have h3 := ((((hasDerivAt_id ζ).const_add 1).div ((hasDerivAt_id ζ).const_sub 1) h2)).mul
    ((hasDerivAt_tau hq h1).const_mul (2 * c)).exp
  refine h3.congr_deriv ?_
  simp only [id, fac, Pi.div_apply]
  field_simp
  ring

theorem contDiffAt_tau (hq : ContDiff ℝ ∞ q) (h1 : ζ < 1) : ContDiffAt ℝ ∞ (tau q) ζ :=
  (contDiffAt_id.neg.sub ((contDiffAt_const.sub contDiffAt_id).log
    (by simp only [id]; linarith))).add hq.contDiffAt

theorem contDiffAt_prS (hq : ContDiff ℝ ∞ q) (h1 : ζ < 1) : ContDiffAt ℝ ∞ (prS q c) ζ :=
  ((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
    (by simp only [id]; linarith)).mul (contDiffAt_const.mul (contDiffAt_tau hq h1)).exp

theorem deriv_prS_pos (h : Pert q c M) (h1 : ζ < 1) : 0 < deriv (prS q c) ζ := by
  rw [(hasDerivAt_prS h.smooth h1).deriv]
  have := half_le_fac h h1
  have h2 : 0 < 1 - ζ := by linarith
  have h3 : 0 < fac q c ζ := by linarith
  positivity

theorem zOf_prS (h : Pert q c M) (h1 : ζ ∈ Ioo (-2) 1) : zOf q c (prS q c ζ) = ζ ∧
    ContDiffAt ℝ ∞ (zOf q c) (prS q c ζ) :=
  contDiffAt_invFunOn (by simp) isOpen_Ioo ordConnected_Ioo
    (fun _ hz => contDiffAt_prS h.smooth hz.2) (fun _ hz => deriv_prS_pos h hz.2) ζ h1

theorem neg_le_tau (h : Pert q c M) (h1 : ζ < 1) : -M ≤ tau q ζ := by
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 - ζ by linarith)
  have h3 := (abs_le.1 (h.bd ζ h1)).1
  unfold tau
  linarith

theorem neg_le_mul_tau (h : Pert q c M) (h1 : ζ < 1) : -M ≤ 2 * c * tau q ζ := by
  have h2 := mul_le_mul_of_nonneg_left (neg_le_tau h h1) (show 0 ≤ 2 * c by linarith [h.c_pos])
  nlinarith [h.M_nonneg, h.c_le]

theorem prS_neg_one : prS q c (-1) = 0 := by simp [prS]

/-- `s` maps `[-1, 1)` onto `[0, ∞)`. -/
theorem exists_prS_eq (h : Pert q c M) {y : ℝ} (hy : 0 ≤ y) :
    ∃ ζ ∈ Ico (-1 : ℝ) 1, prS q c ζ = y := by
  set A := y * Real.exp M with hA
  have hA0 : 0 ≤ A := by positivity
  set ζ₁ := 1 - 1 / (1 + A) with h1
  have h2 : 0 < 1 / (1 + A) := by positivity
  have h3 : 1 / (1 + A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h4 : ζ₁ < 1 := by linarith
  have h5 : y ≤ prS q c ζ₁ := by
    have h6 : 1 + A ≤ (1 + ζ₁) / (1 - ζ₁) := by
      rw [show 1 - ζ₁ = 1 / (1 + A) by rw [h1]; ring, div_div_eq_mul_div, div_one]
      nlinarith
    have h7 : Real.exp (-M) ≤ Real.exp (2 * c * tau q ζ₁) :=
      Real.exp_le_exp.2 (neg_le_mul_tau h h4)
    calc y = A * Real.exp (-M) := by rw [hA, mul_assoc, ← Real.exp_add]; simp
      _ ≤ (1 + A) * Real.exp (-M) := by gcongr; linarith
      _ ≤ prS q c ζ₁ := mul_le_mul h6 h7 (Real.exp_pos _).le (by linarith)
  have h8 : ContinuousOn (prS q c) (Icc (-1) ζ₁) := fun z hz =>
    (contDiffAt_prS h.smooth (hz.2.trans_lt h4)).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, h9⟩ := intermediate_value_Icc (by linarith) h8 ⟨by rw [prS_neg_one]; exact hy, h5⟩
  exact ⟨ζ, ⟨hζ.1, hζ.2.trans_lt h4⟩, h9⟩

theorem zOf_spec (h : Pert q c M) {y : ℝ} (hy : 0 ≤ y) :
    zOf q c y ∈ Ico (-1 : ℝ) 1 ∧ prS q c (zOf q c y) = y ∧ ContDiffAt ℝ ∞ (zOf q c) y := by
  obtain ⟨ζ, h1, rfl⟩ := exists_prS_eq h hy
  have h2 := zOf_prS h (ζ := ζ) ⟨by linarith [h1.1], h1.2⟩
  rw [h2.1]
  exact ⟨h1, rfl, h2.2⟩

theorem contDiff_pot (h : Pert q c M) : ContDiff ℝ ∞ (pot d q c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 := zOf_spec h (sq_nonneg ‖x‖)
  have h2 : ContDiffAt ℝ ∞ (fun x : Pos d => zOf q c (‖x‖ ^ 2)) x :=
    ContDiffAt.comp (g := zOf q c) x h1.2.2 (contDiff_norm_sq ℝ).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x : Pos d => tau q (zOf q c (‖x‖ ^ 2))) x :=
    ContDiffAt.comp (g := tau q) x (contDiffAt_tau h.smooth h1.1.2) h2
  exact ((contDiffAt_const.sub h2).pow 2).mul (contDiffAt_const.mul h3).neg.exp

theorem pot_pos (h : Pert q c M) (x : Pos d) : 0 < pot d q c x := by
  have h1 := (zOf_spec h (sq_nonneg ‖x‖)).1.2
  have : 0 < 1 - zOf q c (‖x‖ ^ 2) := by linarith
  unfold pot
  positivity

theorem radial_pot : Radial (pot d q c) :=
  ⟨fun r => (1 - zOf q c (r ^ 2)) ^ 2 * Real.exp (-(2 * c * tau q (zOf q c (r ^ 2)))),
    fun _ => rfl⟩

/-- `|x|² W(x) = 1 - ζ²`. -/
theorem sq_mul_pot (h : Pert q c M) (x : Pos d) :
    ‖x‖ ^ 2 * pot d q c x = 1 - zOf q c (‖x‖ ^ 2) ^ 2 := by
  have h1 := zOf_spec h (sq_nonneg ‖x‖)
  unfold pot
  generalize zOf q c (‖x‖ ^ 2) = ζ at h1 ⊢
  have h2 : 1 - ζ ≠ 0 := by linarith [h1.1.2]
  rw [← h1.2.1, prS, Real.exp_neg]
  field_simp
  ring

theorem exp_prU (h1 : -1 < ζ) (h2 : ζ < 1) : Real.exp (2 * prU q c ζ) = prS q c ζ := by
  have h3 : 0 < 1 + ζ := by linarith
  have h4 : 0 < 1 - ζ := by linarith
  rw [show 2 * prU q c ζ = Real.log (1 + ζ) - Real.log (1 - ζ) + 2 * c * tau q ζ by
    unfold prU; ring, Real.exp_add, Real.exp_sub, Real.exp_log h3, Real.exp_log h4, prS]

theorem pru_eq (h1 : -1 < ζ) (h2 : ζ < 1) : pru q c ζ = fac q c ζ / (1 - ζ ^ 2) := by
  have h3 : 1 - ζ ≠ 0 := by linarith
  have h4 : 1 - ζ ^ 2 ≠ 0 := by nlinarith
  unfold pru fac
  field_simp
  ring

theorem hasDerivAt_prU (hq : ContDiff ℝ ∞ q) (h1 : -1 < ζ) (h2 : ζ < 1) :
    HasDerivAt (prU q c) (pru q c ζ) ζ := by
  have h3 : 1 + ζ ≠ 0 := by linarith
  have h4 : 1 - ζ ≠ 0 := by linarith
  have h5 : 1 - ζ ^ 2 ≠ 0 := by nlinarith
  have h6 := (((((hasDerivAt_id ζ).const_add 1).log h3).sub
    (((hasDerivAt_id ζ).const_sub 1).log h4)).div_const 2).add ((hasDerivAt_tau hq h2).const_mul c)
  refine h6.congr_deriv ?_
  simp only [id, pru]
  field_simp
  ring

theorem radialProfile_pot (h : Pert q c M) : RadialProfile (pot d q c) 1 (prU q c) (pru q c)
    fun t => zOf q c (Real.exp (2 * t)) where
  Lm_pos := one_pos
  hasDeriv ζ hζ := hasDerivAt_prU h.smooth hζ.1 hζ.2
  u_cont := by
    have := h.smooth.continuous_deriv (by simp)
    unfold pru
    refine ((continuousOn_const.div (by fun_prop) ?_)).add
      (continuousOn_const.mul ((continuousOn_id.div (by fun_prop) ?_).add this.continuousOn))
    · intro ζ hζ; nlinarith [hζ.1, hζ.2]
    · intro ζ hζ; linarith [hζ.2]
  u_pos ζ hζ := by
    rw [pru_eq hζ.1 hζ.2]
    have := half_le_fac h hζ.2
    exact div_pos (by linarith) (by nlinarith [hζ.1, hζ.2])
  Z_mem t := by
    have h1 := zOf_spec h (Real.exp_pos (2 * t)).le
    refine ⟨lt_of_le_of_ne h1.1.1 fun h2 => ?_, h1.1.2⟩
    have h3 := h1.2.1
    rw [← h2, prS_neg_one] at h3
    exact (Real.exp_pos _).ne h3
  U_Z t := by
    have h1 := zOf_spec h (Real.exp_pos (2 * t)).le
    have h4 : -1 < zOf q c (Real.exp (2 * t)) := by
      refine lt_of_le_of_ne h1.1.1 fun h2 => ?_
      have h3 := h1.2.1
      rw [← h2, prS_neg_one] at h3
      exact (Real.exp_pos _).ne h3
    have h5 := exp_prU (q := q) (c := c) h4 h1.1.2
    rw [h1.2.1, Real.exp_eq_exp] at h5
    linarith
  eq x hx := by
    rw [sq_mul_pot h, one_pow, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 hx), ← pow_two]

/-- `(1-ζ) |x| ≤ A` at `s(ζ) = |x|²`. -/
theorem mul_norm_le (h : Pert q c M) (x : Pos d) :
    (1 - zOf q c (‖x‖ ^ 2)) * ‖x‖ ≤ 2 * Real.exp ((1 + M) / 2) := by
  have h1 := zOf_spec h (sq_nonneg ‖x‖)
  generalize zOf q c (‖x‖ ^ 2) = ζ at h1 ⊢
  obtain ⟨⟨h2, h3⟩, h4, -⟩ := h1
  have h5 : 0 < 1 - ζ := by linarith
  have h6 : (1 - ζ) * Real.exp (2 * c * tau q ζ) ≤ 2 * Real.exp (1 + M) := by
    have e1 : (1 - ζ) * Real.exp (2 * c * tau q ζ) =
        Real.exp ((1 - 2 * c) * Real.log (1 - ζ)) * Real.exp (2 * c * (-ζ + q ζ)) := by
      conv_lhs => rw [← Real.exp_log h5]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold tau; ring
    have e2 : (1 - 2 * c) * Real.log (1 - ζ) ≤ Real.log 2 := by
      have l1 : Real.log (1 - ζ) ≤ Real.log 2 := Real.log_le_log h5 (by linarith)
      have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have := h.c_le
      have := h.c_pos
      nlinarith
    have e3 : 2 * c * (-ζ + q ζ) ≤ 1 + M := by
      have := (abs_le.1 (h.bd ζ h3)).2
      have h7 : -ζ + q ζ ≤ 1 + M := by linarith
      have := h.c_le
      have := h.c_pos
      have := h.M_nonneg
      nlinarith
    rw [e1]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 e3) (Real.exp_pos _).le two_pos.le
    exact (Real.exp_le_exp.2 e2).trans (Real.exp_log two_pos).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← h4, mul_pow, ← Real.exp_natCast_mul, prS]
  have h7 : (1 - ζ) ^ 2 * ((1 + ζ) / (1 - ζ) * Real.exp (2 * c * tau q ζ)) =
      (1 + ζ) * ((1 - ζ) * Real.exp (2 * c * tau q ζ)) := by field_simp
  rw [h7, show ((2 : ℕ) : ℝ) * ((1 + M) / 2) = 1 + M by push_cast; ring]
  have := Real.exp_pos (1 + M)
  have h8 : 0 ≤ (1 - ζ) * Real.exp (2 * c * tau q ζ) := by positivity
  nlinarith

theorem pot_le (h : Pert q c M) (x : Pos d) : pot d q c x ≤ 4 * Real.exp M := by
  have h1 := (zOf_spec h (sq_nonneg ‖x‖)).1
  unfold pot
  generalize zOf q c (‖x‖ ^ 2) = ζ at h1 ⊢
  have h2 := neg_le_mul_tau h h1.2
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
  nlinarith [h1.1, h1.2]

/-- `W(x) ≤ A (1+|x|)⁻³`. -/
theorem pot_decay (h : Pert q c M) (x : Pos d) :
    pot d q c x ≤ (16 * Real.exp M + 16 * Real.exp ((1 + M) / 2)) * (1 + ‖x‖) ^ (-3 : ℝ) := by
  have h1 := (zOf_spec h (sq_nonneg ‖x‖)).1
  have h2 := sq_mul_pot h x
  have h3 := mul_norm_le h x
  have h4 := pot_le h x
  have h5 := pot_pos h x
  have h0 := norm_nonneg x
  have h6 : pot d q c x * ‖x‖ ^ 3 ≤ 4 * Real.exp ((1 + M) / 2) := by
    generalize zOf q c (‖x‖ ^ 2) = ζ at h1 h2 h3
    have : pot d q c x * ‖x‖ ^ 3 = (1 + ζ) * ((1 - ζ) * ‖x‖) := by
      linear_combination ‖x‖ * h2
    rw [this]
    have h7 : 0 ≤ (1 - ζ) * ‖x‖ := mul_nonneg (by linarith [h1.2]) h0
    nlinarith [h1.1, h1.2]
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, le_div_iff₀ (by positivity)]
  have h8 : (1 + ‖x‖) ^ 3 ≤ 4 * (1 + ‖x‖ ^ 3) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + ‖x‖ by linarith) (sq_nonneg (‖x‖ - 1))]
  nlinarith [mul_le_mul_of_nonneg_left h8 h5.le]

/-- `|∇W| ≤ 6 W` for `|x| ≥ 1`. -/
theorem norm_gradient_pot_le (h : Pert q c M) {x : Pos d} (hx : 1 ≤ ‖x‖) :
    ‖gradient (pot d q c) x‖ ≤ 6 * pot d q c x := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hx1 : x ≠ 0 := norm_pos_iff.1 hx0
  have hp := radialProfile_pot (d := d) h
  have h1 := hp.Z_mem (Real.log ‖x‖)
  have h2 := hp.eq x hx1
  rw [Orbit.gradient_eq hp hx1, norm_smul, Real.norm_eq_abs]
  generalize zOf q c (Real.exp (2 * Real.log ‖x‖)) = ζ at h1 h2 ⊢
  have h3 := half_le_fac h h1.2
  have h4 : 0 < 1 - ζ ^ 2 := by nlinarith [h1.1, h1.2]
  have h5 : |ζ * (pru q c ζ)⁻¹| ≤ 2 * (1 - ζ ^ 2) := by
    rw [pru_eq h1.1 h1.2, inv_div, abs_mul, abs_of_pos (div_pos h4 (by linarith))]
    have h6 : |ζ| ≤ 1 := abs_le.2 ⟨h1.1.le, h1.2.le⟩
    have h7 : (1 - ζ ^ 2) / fac q c ζ ≤ 2 * (1 - ζ ^ 2) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc |ζ| * ((1 - ζ ^ 2) / fac q c ζ) ≤ 1 * (2 * (1 - ζ ^ 2)) :=
          mul_le_mul h6 h7 (div_nonneg h4.le (by linarith)) one_pos.le
      _ = _ := one_mul _
  have h8 : |-(2 * (ζ * (pru q c ζ)⁻¹ + (1 ^ 2 - ζ ^ 2)) / ‖x‖ ^ 4)| ≤
      6 * (1 - ζ ^ 2) / ‖x‖ ^ 4 := by
    rw [abs_neg, abs_div, abs_of_pos (pow_pos hx0 4)]
    gcongr
    have := abs_le.1 h5
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  refine (mul_le_mul_of_nonneg_right h8 hx0.le).trans ?_
  rw [one_pow] at h2
  rw [← h2]
  have h9 := pot_pos h x
  have : 6 * (‖x‖ ^ 2 * pot d q c x) / ‖x‖ ^ 4 * ‖x‖ = 6 * pot d q c x / ‖x‖ := by
    field_simp
  rw [this]
  exact div_le_self (by positivity) hx

theorem exists_decay (h : Pert q c M) : ∃ A, ∀ x : Pos d,
    pot d q c x ≤ A * (1 + ‖x‖) ^ (-3 : ℝ) ∧ ‖gradient (pot d q c) x‖ ≤ A * pot d q c x := by
  have h1 : Continuous (gradient (pot d q c)) :=
    (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
      ((contDiff_pot h).continuous_fderiv (by simp))
  have h2 : Continuous fun x : Pos d => ‖gradient (pot d q c) x‖ / pot d q c x :=
    h1.norm.div (contDiff_pot h).continuous fun x => (pot_pos h x).ne'
  obtain ⟨A₂, hA₂⟩ := (isCompact_closedBall (0 : Pos d) 1).exists_bound_of_continuousOn
    h2.continuousOn
  set A₁ := 16 * Real.exp M + 16 * Real.exp ((1 + M) / 2)
  refine ⟨max A₁ (max A₂ 6), fun x => ⟨(pot_decay h x).trans ?_, ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · have h3 := pot_pos h x
    rcases le_total 1 ‖x‖ with hx | hx
    · refine (norm_gradient_pot_le h hx).trans ?_
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · have h4 := (le_abs_self _).trans (hA₂ x (by simpa using hx))
      rw [div_le_iff₀ h3] at h4
      refine h4.trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)

/-! ### The angle -/

/-- `∫_0^{2π} L da / (1 - (1-L²) sin² a) = 2π`, by the primitive
`a + arctan ((L-1) sin a cos a / (cos² a + L sin² a))`. -/
theorem integral_fish {L : ℝ} (hL : 0 < L) :
    ∫ a in (0 : ℝ)..2 * Real.pi, L / (1 - (1 - L ^ 2) * Real.sin a ^ 2) = 2 * Real.pi := by
  have hpos (a : ℝ) : 0 < 1 - (1 - L ^ 2) * Real.sin a ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 : 1 - (1 - L ^ 2) * Real.sin a ^ 2 = Real.cos a ^ 2 + (L * Real.sin a) ^ 2 := by
      linear_combination -h1
    rw [h2]
    rcases eq_or_ne (Real.cos a) 0 with h | h
    · rw [h] at h1 ⊢
      nlinarith [mul_pos hL hL]
    · positivity
  have hpos' (a : ℝ) : 0 < Real.cos a ^ 2 + L * Real.sin a ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq a
    rcases eq_or_ne (Real.cos a) 0 with h | h
    · rw [h] at h1 ⊢
      nlinarith
    · positivity
  have hd (a : ℝ) : HasDerivAt (fun a => a + Real.arctan
      ((L - 1) * (Real.sin a * Real.cos a) / (Real.cos a ^ 2 + L * Real.sin a ^ 2)))
      (L / (1 - (1 - L ^ 2) * Real.sin a ^ 2)) a := by
    have h1 := (hasDerivAt_id a).add ((((((Real.hasDerivAt_sin a).mul
      (Real.hasDerivAt_cos a)).const_mul (L - 1))).div
      (((Real.hasDerivAt_cos a).pow 2).add (((Real.hasDerivAt_sin a).pow 2).const_mul L))
      (hpos' a).ne').arctan)
    refine h1.congr_deriv ?_
    have e1 := (hpos a).ne'
    have e2 := (hpos' a).ne'
    have e3 := Real.sin_sq_add_cos_sq a
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.div_apply]
    generalize Real.sin a = s at *
    generalize Real.cos a = k at *
    have e5 : ((L - 1) * (s * k)) ^ 2 + (k ^ 2 + L * s ^ 2) ^ 2 = 1 - (1 - L ^ 2) * s ^ 2 := by
      linear_combination (k ^ 2 + L ^ 2 * s ^ 2 + 1) * e3
    have e4 : 1 + ((L - 1) * (s * k) / (k ^ 2 + L * s ^ 2)) ^ 2 =
        (1 - (1 - L ^ 2) * s ^ 2) / (k ^ 2 + L * s ^ 2) ^ 2 := by
      rw [← e5]
      field_simp
      ring
    rw [e4]
    field_simp
    push_cast
    linear_combination ((L - 1) * (1 + k ^ 2 - L * s ^ 2)) * e3
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun a _ => hd a) ((continuous_const.div (by fun_prop) fun a => (hpos a).ne').intervalIntegrable
      _ _)
  rw [h1]
  simp

/-- `∫_0^{2π} L da / (1 - R sin a) = 2π` for `R² = 1 - L²`. -/
theorem integral_fish' {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) :
    ∫ a in (0 : ℝ)..2 * Real.pi, L / (1 - √(1 - L ^ 2) * Real.sin a) = 2 * Real.pi := by
  have hR0 : 0 < 1 - L ^ 2 := by nlinarith [hL.1, hL.2]
  have hR := Real.sq_sqrt hR0.le
  have hR1 := Real.sqrt_nonneg (1 - L ^ 2)
  set R := √(1 - L ^ 2)
  have hR2 : R < 1 := by nlinarith [mul_pos hL.1 hL.1]
  have hs (a : ℝ) : |R * Real.sin a| < 1 := by
    rw [abs_mul, abs_of_nonneg hR1]
    nlinarith [Real.abs_sin_le_one a, abs_nonneg (Real.sin a)]
  have h1 (a : ℝ) : 1 - R * Real.sin a ≠ 0 := by linarith [(abs_lt.1 (hs a)).2]
  have h2 (a : ℝ) : 1 + R * Real.sin a ≠ 0 := by linarith [(abs_lt.1 (hs a)).1]
  have c1 : Continuous fun a => L / (1 - R * Real.sin a) :=
    continuous_const.div (by fun_prop) h1
  have c2 : Continuous fun a => L / (1 + R * Real.sin a) :=
    continuous_const.div (by fun_prop) h2
  have h3 : ∫ a in (0 : ℝ)..2 * Real.pi, L / (1 + R * Real.sin a) =
      ∫ a in (0 : ℝ)..2 * Real.pi, L / (1 - R * Real.sin a) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
      (fun a => L / (1 - R * Real.sin a)) (2 * Real.pi)
    simpa [Real.sin_two_pi_sub] using this
  have h4 : ∫ a in (0 : ℝ)..2 * Real.pi, (L / (1 - R * Real.sin a) + L / (1 + R * Real.sin a)) =
      ∫ a in (0 : ℝ)..2 * Real.pi, 2 * (L / (1 - (1 - L ^ 2) * Real.sin a ^ 2)) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    have h5 : 1 - (1 - L ^ 2) * Real.sin a ^ 2 = (1 - R * Real.sin a) * (1 + R * Real.sin a) := by
      rw [← hR]; ring
    rw [h5]
    field_simp [h1 a, h2 a]
    ring
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), h3,
    intervalIntegral.integral_const_mul, integral_fish hL.1] at h4
  linarith

/-- The angle: `turn L = 2π + 2πc (1-L) + c L ∫_0^{2π} q'(R sin a) da`. -/
theorem turn_pru (hq : ContDiff ℝ ∞ q) {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) :
    turn 1 (pru q c) L = 2 * Real.pi + c * (2 * Real.pi * (1 - L)) +
      c * ∫ a in (0 : ℝ)..2 * Real.pi, L * deriv q (√(1 - L ^ 2) * Real.sin a) := by
  have hR0 : 0 < 1 - L ^ 2 := by nlinarith [hL.1, hL.2]
  have hR := Real.sq_sqrt hR0.le
  have hR1 := Real.sqrt_nonneg (1 - L ^ 2)
  rw [turn, rad, one_pow]
  have h1 := integral_fish' hL
  have h2 := integral_fish hL.1
  set R := √(1 - L ^ 2)
  have hR2 : R < 1 := by nlinarith [mul_pos hL.1 hL.1]
  have hs (a : ℝ) : |R * Real.sin a| < 1 := by
    rw [abs_mul, abs_of_nonneg hR1]
    nlinarith [Real.abs_sin_le_one a, abs_nonneg (Real.sin a)]
  have h3 (a : ℝ) : 1 - R * Real.sin a ≠ 0 := by linarith [(abs_lt.1 (hs a)).2]
  have h4 (a : ℝ) : 1 - (1 - L ^ 2) * Real.sin a ^ 2 ≠ 0 := by
    rw [← hR]
    nlinarith [abs_lt.1 (hs a)]
  have c1 : Continuous fun a => L / (1 - (1 - L ^ 2) * Real.sin a ^ 2) :=
    continuous_const.div (by fun_prop) h4
  have c2 : Continuous fun a => L / (1 - R * Real.sin a) :=
    continuous_const.div (by fun_prop) h3
  have c3 : Continuous fun a => L * deriv q (R * Real.sin a) :=
    continuous_const.mul ((hq.continuous_deriv (by simp)).comp (by fun_prop))
  have h5 (a : ℝ) : L * pru q c (R * Real.sin a) = L / (1 - (1 - L ^ 2) * Real.sin a ^ 2) +
      c * (L / (1 - R * Real.sin a) - L) + c * (L * deriv q (R * Real.sin a)) := by
    have e1 := h3 a
    have e2 := h4 a
    have e3 : (1 - L ^ 2) * Real.sin a ^ 2 = (R * Real.sin a) ^ 2 := by rw [mul_pow, hR]
    rw [e3] at e2 ⊢
    generalize R * Real.sin a = ζ at *
    rw [pru]
    field_simp
    ring
  have c4 : Continuous fun a => c * (L / (1 - R * Real.sin a) - L) :=
    continuous_const.mul (c2.sub continuous_const)
  have c5 : Continuous fun a => L / (1 - (1 - L ^ 2) * Real.sin a ^ 2) +
      c * (L / (1 - R * Real.sin a) - L) := c1.add c4
  have c6 : Continuous fun a => c * (L * deriv q (R * Real.sin a)) := continuous_const.mul c3
  simp_rw [h5]
  rw [intervalIntegral.integral_add (c5.intervalIntegrable _ _) (c6.intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c4.intervalIntegrable _ _), h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (c2.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), h1, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The integral of a function of `sin a` that vanishes for `sin a ≤ 0`. -/
theorem integral_sin_half {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ ζ ≤ 0, g ζ = 0) {R : ℝ}
    (hR : 0 ≤ R) : ∫ a in (0 : ℝ)..2 * Real.pi, g (R * Real.sin a) =
      2 * ∫ a in (0 : ℝ)..Real.pi / 2, g (R * Real.sin a) := by
  have hc : Continuous fun a => g (R * Real.sin a) := by fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (fun a => g (R * Real.sin a)) volume a b :=
    hc.intervalIntegrable a b
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2)) (hi _ Real.pi)]
  have h1 : ∫ a in Real.pi..2 * Real.pi, g (R * Real.sin a) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun a ha => ?_).trans (by simp)
    rw [uIcc_of_le (by linarith)] at ha
    refine h0 _ (mul_nonpos_of_nonneg_of_nonpos hR ?_)
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a - Real.pi) (by linarith [ha.1])
      (by linarith [ha.2])
    rw [Real.sin_sub_pi] at this
    linarith
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun a => g (R * Real.sin a)) Real.pi
  simp only [Real.sin_pi_sub] at h2
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at h2
  rw [h1, ← h2]
  ring

end

/-! ### The perturbation from the solution of Abel's equation -/

/-- `q(ζ) = Q(1-ζ²)` for `ζ > 0`, and `0` otherwise. -/
def qOf (Q : ℝ → ℝ) (ζ : ℝ) : ℝ := if 0 < ζ then Q (1 - ζ ^ 2) else 0

section

variable {Q : ℝ → ℝ} {s₁ ζ : ℝ}

theorem qOf_eventuallyEq_zero (hs : s₁ < 1) (h0 : ∀ s, s₁ ≤ s → Q s = 0) (hζ : ζ ≤ 0) :
    qOf Q =ᶠ[𝓝 ζ] fun _ => 0 := by
  have h1 : 0 < √(1 - s₁) := Real.sqrt_pos.2 (by linarith)
  filter_upwards [Iio_mem_nhds (hζ.trans_lt h1)] with x hx
  rw [mem_Iio] at hx
  unfold qOf
  split_ifs with h2
  · refine h0 _ ?_
    have := (Real.lt_sqrt h2.le).1 hx
    linarith
  · rfl

theorem qOf_eventuallyEq (hζ : 0 < ζ) : qOf Q =ᶠ[𝓝 ζ] fun ζ => Q (1 - ζ ^ 2) := by
  filter_upwards [Ioi_mem_nhds hζ] with x hx
  exact ite_eq_left hx

theorem contDiff_qOf (hQ : ContDiff ℝ ∞ Q) (hs : s₁ < 1) (h0 : ∀ s, s₁ ≤ s → Q s = 0) :
    ContDiff ℝ ∞ (qOf Q) := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  rcases le_or_gt ζ 0 with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (qOf_eventuallyEq_zero hs h0 h)
  · exact (hQ.comp (contDiff_const.sub (contDiff_id.pow 2))).contDiffAt.congr_of_eventuallyEq
      (qOf_eventuallyEq h)

theorem deriv_qOf_of_nonpos (hs : s₁ < 1) (h0 : ∀ s, s₁ ≤ s → Q s = 0) (hζ : ζ ≤ 0) :
    deriv (qOf Q) ζ = 0 := by
  rw [(qOf_eventuallyEq_zero hs h0 hζ).deriv_eq, deriv_const]

theorem deriv_qOf_of_pos (hQ : ContDiff ℝ ∞ Q) (hζ : 0 < ζ) :
    deriv (qOf Q) ζ = -(2 * ζ) * deriv Q (1 - ζ ^ 2) := by
  rw [(qOf_eventuallyEq hζ).deriv_eq]
  have h1 := (hQ.differentiable (by simp) (1 - ζ ^ 2)).hasDerivAt.comp ζ
    (((hasDerivAt_id ζ).pow 2).const_sub 1)
  refine h1.deriv.trans ?_
  simp only [id]
  push_cast
  ring

theorem exists_pert (hQ : ContDiff ℝ ∞ Q) (hs : s₁ < 1) (h0 : ∀ s, s₁ ≤ s → Q s = 0) :
    ∃ M, 0 ≤ M ∧ ∀ c, 0 < c → 2 * c ≤ 1 → c * (1 / 4 + M) ≤ 1 / 2 → Pert (qOf Q) c M := by
  obtain ⟨M₁, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hQ.continuous.continuousOn
  obtain ⟨M₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hQ.continuous_deriv (by simp)).continuousOn
  simp only [Real.norm_eq_abs] at h1 h2
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (h1 0 (by simp))
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (h2 0 (by simp))
  refine ⟨max M₁ (2 * M₂), hM₁.trans (le_max_left _ _), fun c c1 c2 c3 =>
    ⟨contDiff_qOf hQ hs h0, fun ζ => deriv_qOf_of_nonpos hs h0, fun ζ hζ => ?_, fun ζ hζ hζ1 => ?_,
      c1, c2, c3⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    unfold qOf
    split_ifs with h
    · exact h1 _ ⟨by nlinarith, by nlinarith⟩
    · simpa using hM₁
  · refine le_trans ?_ (le_max_right _ _)
    rcases hζ.eq_or_lt with rfl | h
    · rw [deriv_qOf_of_nonpos hs h0 le_rfl, abs_zero]; positivity
    · rw [deriv_qOf_of_pos hQ h, abs_mul, abs_neg, abs_of_pos (by positivity)]
      have := h2 (1 - ζ ^ 2) ⟨by nlinarith, by nlinarith⟩
      nlinarith

/-- The perturbation changes the angle by `2 c v(L)`. -/
theorem integral_deriv_qOf (hQ : ContDiff ℝ ∞ Q) (hs : s₁ < 1) (h0 : ∀ s, s₁ ≤ s → Q s = 0)
    {v : ℝ → ℝ} {L : ℝ} (hv : ∫ a in (0 : ℝ)..Real.pi / 2,
      -(2 * L * √(1 - L ^ 2) * Real.sin a) * deriv Q (1 - (1 - L ^ 2) * Real.sin a ^ 2) = v L)
    (hL : L ∈ Ioo (0 : ℝ) 1) :
    ∫ a in (0 : ℝ)..2 * Real.pi, L * deriv (qOf Q) (√(1 - L ^ 2) * Real.sin a) = 2 * v L := by
  have hR0 : 0 < 1 - L ^ 2 := by nlinarith [hL.1, hL.2]
  have hR := Real.sq_sqrt hR0.le
  have hR1 := Real.sqrt_pos.2 hR0
  have h1 := integral_sin_half (g := fun ζ => L * deriv (qOf Q) ζ)
    (continuous_const.mul ((contDiff_qOf hQ hs h0).continuous_deriv (by simp)))
    (fun ζ hζ => by rw [deriv_qOf_of_nonpos hs h0 hζ, mul_zero]) hR1.le
  rw [h1, ← hv]
  congr 1
  refine intervalIntegral.integral_congr fun a ha => ?_
  have hpi := Real.pi_pos
  rw [uIcc_of_le (by positivity)] at ha
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero, deriv_qOf_of_nonpos hs h0 le_rfl]; simp
  · rw [deriv_qOf_of_pos hQ (mul_pos hR1 h3), mul_pow, hR]
    ring

end

/-! ### The coefficients -/

/-- The set `K`, the function `E` of the paper, and a primitive `F` of `1/2 - E` near `K`. -/
theorem exists_data : ∃ (K : Set ℝ) (v F : ℝ → ℝ), IsClosed K ∧ K ⊆ Icc (3 / 8) (5 / 8) ∧
    0 < volume K ∧ ContDiff ℝ ∞ v ∧ tsupport v ⊆ Ioo 0 1 ∧
    (∀ L ∈ K, 1 - L + v L / Real.pi = 1 / 2) ∧
    (∀ᵐ L, L ∈ Ioo (0 : ℝ) 1 → L ∉ K → ∀ q : ℚ, 1 - L + v L / Real.pi ≠ q) ∧
    (∀ L ∈ Ioo (1 / 4 : ℝ) (3 / 4), HasDerivAt F (1 / 2 - (1 - L + v L / Real.pi)) L) ∧
    Tendsto (fun ξ : ℝ => ∫ L in K, cexp (I * ξ * F L)) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, K₀, hk₀, hK₀, hK₀s, hK₀v, hk₀d, hk₀t⟩ := exists_fat_critical
  let e : ℝ → ℝ := fun y => 4 * y - 3 / 2
  have he : Continuous e := by fun_prop
  have hed (y : ℝ) : HasDerivAt e 4 y :=
    (((hasDerivAt_id y).const_mul 4).sub_const (3 / 2)).congr_deriv (mul_one 4)
  let K := e ⁻¹' K₀
  let k := k₀ ∘ e
  have hK : IsClosed K := hK₀.preimage he
  have hKs : K ⊆ Icc (3 / 8) (5 / 8) := fun y hy => by
    have : 4 * y - 3 / 2 ∈ Icc (0 : ℝ) 1 := hK₀s hy
    constructor <;> linarith [this.1, this.2]
  have hk : ContDiff ℝ ∞ k := hk₀.comp (by fun_prop)
  have hkd (y : ℝ) (hy : y ∈ K) : deriv k y = 0 := by
    have := (hk₀.differentiable (by simp) (e y)).hasDerivAt.comp y (hed y)
    rw [this.deriv, hk₀d _ hy, zero_mul]
  have hKv : volume K = ENNReal.ofReal |(4 : ℝ)⁻¹| * volume K₀ := by
    rw [← measure_preimage_add_right volume (-(3 / 2) : ℝ) K₀,
      ← Real.volume_preimage_mul_left (by norm_num : (4 : ℝ) ≠ 0)]
    rfl
  -- the cut-off
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  have hχ1 (L : ℝ) (hL : L ∈ Icc (1 / 4 : ℝ) (3 / 4)) : χ L = 1 := by
    refine χ.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]
    constructor <;> (simp only [χ]; linarith [hL.1, hL.2])
  have hχ0 (L : ℝ) (hL : L ∉ Ioo (1 / 8 : ℝ) (7 / 8)) : χ L = 0 := by
    refine χ.zero_of_le_dist ?_
    by_contra h
    rw [not_le, Real.dist_eq, abs_lt] at h
    simp only [χ] at h
    exact hL ⟨by linarith [h.1], by linarith [h.2]⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  -- the function `B`
  obtain ⟨B, hB1, hB, hB2⟩ := (isOpen_Ioo.sdiff hK :
    IsOpen (Ioo (1 / 8 : ℝ) (7 / 8) \ K)).exists_contDiff_support_eq (n := ⊤)
  have hB0 (L : ℝ) (hL : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K) : B L = 0 := by
    rw [← hB1] at hL
    exact Function.notMem_support.1 hL
  have hBd (L : ℝ) (hL : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K) : deriv B L = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [hB0 L hL]; exact (hB2 (mem_range_self x)).1)
  have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hk' : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk).2
  let f : ℝ → ℝ := fun L => 1 - L + (χ L * (L - 1 / 2) - χ L * deriv k L / Real.pi)
  have hf : Continuous f := by
    have h1 := hχs.continuous
    have h2 := hk'.continuous
    fun_prop
  obtain ⟨c₁, c₂, hc⟩ := exists_generic f B hf hB
  let v : ℝ → ℝ := fun L => Real.pi * (χ L * (L - 1 / 2) - χ L * deriv k L / Real.pi +
    c₁ * deriv B L + c₂ * (B L + L * deriv B L))
  have hE (L : ℝ) : 1 - L + v L / Real.pi =
      f L + c₁ * deriv B L + c₂ * (B L + L * deriv B L) := by
    simp only [v, f]
    field_simp
    ring
  refine ⟨K, v, fun L => k L / Real.pi - c₁ * B L - c₂ * (L * B L), hK, hKs, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hKv]
    refine ENNReal.mul_pos (by norm_num) (ne_of_gt (lt_of_lt_of_le (by norm_num) hK₀v))
  · exact contDiff_const.mul ((((hχs.mul (contDiff_id.sub contDiff_const)).sub
      ((hχs.mul hk').div_const _)).add (contDiff_const.mul hB')).add
        (contDiff_const.mul (hB.add (contDiff_id.mul hB'))))
  · have h1 : tsupport v ⊆ Icc (1 / 8) (7 / 8) := by
      refine closure_minimal (fun L hL => ?_) isClosed_Icc
      by_contra h
      have h2 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) := fun h' => h (Ioo_subset_Icc_self h')
      have h3 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K := fun h' => h2 h'.1
      refine hL ?_
      simp only [v]
      rw [hχ0 L h2, hB0 L h3, hBd L h3]
      simp
    exact h1.trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  · intro L hL
    have h1 := hKs hL
    have h2 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K := fun h => h.2 hL
    rw [hE, hB0 L h2, hBd L h2]
    simp only [f]
    rw [hχ1 L ⟨by linarith [h1.1], by linarith [h1.2]⟩, hkd L hL]
    ring
  · have h1 : ∀ᵐ L : ℝ, L ∉ range fun q : ℚ => (1 - q : ℝ) :=
      (countable_range _).ae_notMem _
    filter_upwards [hc, h1] with L hL hL1 hL0 hLK q hq
    by_cases h2 : B L = 0
    · have h3 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) := fun h => by
        have : L ∈ Function.support B := by rw [hB1]; exact ⟨h, hLK⟩
        exact this h2
      have h4 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K := fun h' => h3 h'.1
      rw [hE, h2, hBd L h4] at hq
      simp only [f] at hq
      rw [hχ0 L h3] at hq
      refine hL1 ⟨q, ?_⟩
      simp only
      rw [← hq]
      ring
    · exact hL h2 q (by rw [← hE]; exact hq)
  · intro L hL
    have h1 := (((hk.differentiable (by simp) L).hasDerivAt.div_const Real.pi).sub
      ((hB.differentiable (by simp) L).hasDerivAt.const_mul c₁)).sub
        (((hasDerivAt_id L).mul (hB.differentiable (by simp) L).hasDerivAt).const_mul c₂)
    refine h1.congr_deriv ?_
    rw [hE]
    simp only [f, id]
    rw [hχ1 L ⟨hL.1.le, hL.2.le⟩]
    ring
  · have h1 (ξ : ℝ) : ∫ L in K, cexp (I * ξ * (k L / Real.pi - c₁ * B L - c₂ * (L * B L) : ℝ)) =
        |(4 : ℝ)⁻¹| • ∫ y in K₀, cexp (I * (ξ / Real.pi : ℝ) * k₀ y) := by
      let G : ℝ → ℂ := K₀.indicator fun y => cexp (I * (ξ / Real.pi : ℝ) * k₀ y)
      have h2 := Measure.integral_comp_mul_left (fun y => G (y - 3 / 2)) 4
      rw [integral_sub_right_eq_self G (3 / 2 : ℝ)] at h2
      rw [← integral_indicator hK₀.measurableSet, ← integral_indicator hK.measurableSet, ← h2]
      refine integral_congr_ae (.of_forall fun L => ?_)
      simp only [G]
      by_cases hL : L ∈ K
      · have h2 : L ∉ Ioo (1 / 8 : ℝ) (7 / 8) \ K := fun h => h.2 hL
        rw [indicator_of_mem hL, indicator_of_mem (show 4 * L - 3 / 2 ∈ K₀ from hL), hB0 L h2]
        simp only [k, e, Function.comp_apply]
        congr 1
        push_cast
        ring
      · rw [indicator_of_notMem hL, indicator_of_notMem (show 4 * L - 3 / 2 ∉ K₀ from hL)]
    simp_rw [h1]
    rw [← smul_zero |(4 : ℝ)⁻¹|]
    exact (hk₀t.comp (tendsto_id.atTop_div_const hpi)).const_smul _

end Conv

open Conv

/-- X34, Lemmas 10.4 and 10.5 of the paper.  There are a smooth, positive, radial potential `W` with
`W ≤ A (1+|x|)⁻³` and `|∇W| ≤ A W`, a profile of `W` with `Lm = 1`, a closed set `K ⊆ [3/8, 5/8]` of
positive measure and numbers `m, n ≥ 1` in lowest terms such that

* the angle of a radial oscillation is `2π m/n` for `L ∈ K`, and for almost every `L ∈ (0,1) \ K` it
  is not a rational multiple of `2π`;
* `∫_K exp (i ξ n radAction(L)) dL → 0` for `ξ → ∞`. -/
theorem exists_converse_potential (d : ℕ) :
    ∃ (W : Pos d → ℝ) (U u Z : ℝ → ℝ) (K : Set ℝ) (m n : ℕ),
      ContDiff ℝ ∞ W ∧ (∀ x, 0 < W x) ∧ Radial W ∧
      (∃ A, ∀ x, W x ≤ A * (1 + ‖x‖) ^ (-3 : ℝ) ∧ ‖gradient W x‖ ≤ A * W x) ∧
      RadialProfile W 1 U u Z ∧ IsClosed K ∧ K ⊆ Icc (3 / 8) (5 / 8) ∧ 0 < volume K ∧ 0 < n ∧
      m.Coprime n ∧ (∀ L ∈ K, turn 1 u L = 2 * Real.pi * m / n) ∧
      (∀ᵐ L, L ∈ Ioo (0 : ℝ) 1 → L ∉ K → ∀ q : ℚ, turn 1 u L ≠ 2 * Real.pi * q) ∧
      Tendsto (fun ξ : ℝ => ∫ L in K, cexp (I * ξ * (n * radAction 1 u L : ℝ))) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨K, v, F, hK, hKs, hK0, hv, hvs, hEK, hEae, hF, hFt⟩ := exists_data
  obtain ⟨Q, hQ, ⟨s₁, hs₁, hQ0⟩, hQv⟩ := exists_abel_of_tsupport hv hvs
  obtain ⟨M, hM0, hM⟩ := exists_pert hQ hs₁.2 hQ0
  obtain ⟨j, hj⟩ := exists_nat_ge (max 2 (2 * (1 / 4 + M)))
  have hj2 : (2 : ℝ) ≤ j := (le_max_left _ _).trans hj
  have hjM : 2 * (1 / 4 + M) ≤ j := (le_max_right _ _).trans hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hj0' : 0 < j := by exact_mod_cast hj0
  have hP : Pert (qOf Q) (1 / j) M := by
    refine hM _ (by positivity) ?_ ?_
    · rw [mul_one_div, div_le_one hj0]; exact hj2
    · rw [one_div_mul_eq_div, div_le_iff₀ hj0]; linarith
  set u := pru (qOf Q) (1 / j) with hu
  have hprof := radialProfile_pot (d := d) hP
  have hturn (L : ℝ) (hL : L ∈ Ioo (0 : ℝ) 1) :
      turn 1 u L = 2 * Real.pi * (1 + (1 - L + v L / Real.pi) / j) := by
    rw [hu, turn_pru hP.smooth hL, integral_deriv_qOf hQ hs₁.2 hQ0 (hQv L hL) hL]
    field_simp
    ring
  have hK1 (L : ℝ) (hL : L ∈ K) : L ∈ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num) (hKs hL)
  have hturnK (L : ℝ) (hL : L ∈ K) : turn 1 u L = 2 * Real.pi * (2 * j + 1 : ℕ) / (2 * j : ℕ) := by
    rw [hturn L (hK1 L hL), hEK L hL]
    push_cast
    field_simp
  refine ⟨pot d (qOf Q) (1 / j), _, u, _, K, 2 * j + 1, 2 * j, contDiff_pot hP, pot_pos hP,
    radial_pot, exists_decay hP, hprof, hK, hKs, hK0, by omega, by simp, hturnK, ?_, ?_⟩
  · filter_upwards [hEae] with L hL hL0 hLK q hq
    rw [hturn L hL0] at hq
    refine hL hL0 hLK (j * (q - 1)) ?_
    have h1 : 1 + (1 - L + v L / Real.pi) / j = q := by
      have h2 : (2 * Real.pi) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2 hq
    push_cast
    rw [← h1]
    field_simp
    ring
  · -- the action
    let G : ℝ → ℝ := fun L => (2 * j : ℕ) * (radAction 1 u L - L * turn 1 u L) +
      2 * Real.pi * (2 * j + 1 : ℕ) * L - 4 * Real.pi * F L
    have hG (L : ℝ) (hL : L ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : HasDerivAt G 0 L := by
      have hL' : L ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hL.1], by linarith [hL.2]⟩
      have h1 := (((radAction_deriv hprof hL').const_mul ((2 * j : ℕ) : ℝ)).add
        ((hasDerivAt_id L).const_mul (2 * Real.pi * (2 * j + 1 : ℕ)))).sub
          ((hF L hL).const_mul (4 * Real.pi))
      refine h1.congr_deriv ?_
      rw [← hu, hturn L hL']
      push_cast
      field_simp
      ring
    obtain ⟨s₀, hs₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (f := G)
      (s := Ioo (1 / 4 : ℝ) (3 / 4)) isPreconnected_Ioo
      (fun L hL => (hG L hL).differentiableAt.differentiableWithinAt) fun L hL => (hG L hL).deriv
    have h1 (L : ℝ) (hL : L ∈ K) :
        (2 * j : ℕ) * radAction 1 u L = s₀ + 4 * Real.pi * F L := by
      have h2 := hs₀ L (Icc_subset_Ioo (by norm_num) (by norm_num) (hKs hL))
      simp only [G] at h2
      rw [hturnK L hL] at h2
      have h3 : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : ((2 * j : ℕ) : ℝ) * (L * (2 * Real.pi * (2 * j + 1 : ℕ) / (2 * j : ℕ))) =
          2 * Real.pi * (2 * j + 1 : ℕ) * L := by field_simp
      linear_combination h2 + h4
    have h5 (ξ : ℝ) : ∫ L in K, cexp (I * ξ * ((2 * j : ℕ) * radAction 1 u L : ℝ)) =
        cexp (I * ξ * s₀) * ∫ L in K, cexp (I * (4 * Real.pi * ξ : ℝ) * F L) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK.measurableSet fun L hL => ?_
      rw [h1 L hL, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [h5]
    refine squeeze_zero_norm (fun ξ => ?_) ((tendsto_zero_iff_norm_tendsto_zero.1 hFt).comp
      (tendsto_id.const_mul_atTop (show 0 < 4 * Real.pi by positivity)))
    rw [norm_mul, norm_osc, one_mul]
    rfl

end Ex

end NextOrder

/-
D69N formalization, the route to `WitnessHartree`: tools for node C6a, second part: the cut-off
interaction of two hydrogen atoms, from the nodes K5 and K8 (hypotheses).
-/
module

public import D69N.Route.CertPositive
public import D69N.Route.Moments
public import D69N.Route.ResponseProps
public import D69N.Route.StatementsStage2

/-!
# The cut-off interaction `𝒱 = dimInt b L` of two hydrogen atoms

`p = φ ⊗ φ` is the product of the ground states, `dq(X,Y) = qd(X,Y) - qd(Y,X)`, `s = |X| + |Y|`.

* `C6a.newton` (K8): `|⟨p, 𝒱 p⟩| ≤ C e^{-b}`.  One integrates over `Y` first; the density `φ(Y)²` is
  spherical, so that the potential of the second atom at `L e₃` and at `L e₃ - X` is exponentially
  small.
* `C6a.exists_bounds` (K5): `|𝒱| ≤ C b² L⁻³`; and for `L = b⁸`, with the weight `(1 + s)¹⁹`,
  `|𝒱| ≤ C (1 + s)¹⁹ L⁻³`, `|𝒱 - L⁻³ dd - L⁻⁴ dq| ≤ C (1 + s)¹⁹ L⁻⁵`.  Outside the balls, where
  `𝒱 = 0`, the last bound uses `s ≥ b`, that is `1 ≤ s¹⁶ L⁻²`.
* `C6a.exists_norms`: the same two bounds for the norms of `𝒱 p` and `𝒱 p - (L⁻³ dd + L⁻⁴ dq) p`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6a

open ResponseProps

/-! ## Measurability, a crude bound -/

/-- `dimInt b L` as a function of the two points. -/
noncomputable def vint (b L : ℝ) (X Y : E3) : ℝ :=
  if ‖X‖ ≤ b ∧ ‖Y‖ ≤ b then
    1 / L - 1 / ‖ax L - X‖ - 1 / ‖ax L + Y‖ + 1 / ‖ax L + Y - X‖ else 0

theorem dimInt_eq (b L : ℝ) (x : Pos 2) : dimInt b L x = vint b L (x 0) (x 1) := rfl

theorem measurable_vint (b L : ℝ) : Measurable fun q : E3 × E3 => vint b L q.1 q.2 := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  · fun_prop

theorem measurable_pair : Measurable fun x : Pos 2 => (x 0, x 1) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

theorem measurable_dimInt (b L : ℝ) : Measurable (dimInt b L) := by
  have h := (measurable_vint b L).comp measurable_pair
  have e : dimInt b L = fun x => vint b L (x 0) (x 1) := funext (dimInt_eq b L)
  rw [e]
  exact h

/-- `1/|z| ≤ 1` for `|z| ≥ 1`. -/
theorem inv_norm_mem {z : E3} (h : 1 ≤ ‖z‖) : 0 ≤ 1 / ‖z‖ ∧ 1 / ‖z‖ ≤ 1 :=
  ⟨by positivity, (div_le_one (by linarith)).2 h⟩

theorem le_norm_ax_add {L : ℝ} (hL : 0 ≤ L) (z : E3) : L - ‖z‖ ≤ ‖ax L + z‖ := by
  have h := norm_sub_le_norm_add (ax L) z
  rwa [norm_ax, abs_of_nonneg hL] at h

theorem abs_vint_le {b L : ℝ} (hb : 1 ≤ b) (hL : 3 * b ≤ L) (X Y : E3) : |vint b L X Y| ≤ 4 := by
  unfold vint
  split_ifs with h
  · have hL0 : 0 ≤ L := by linarith
    have h1 := le_norm_ax_add hL0 (-X)
    have h2 := le_norm_ax_add hL0 Y
    have h3 := le_norm_ax_add hL0 (Y - X)
    have h4 := norm_sub_le Y X
    rw [norm_neg, ← sub_eq_add_neg] at h1
    rw [← add_sub_assoc] at h3
    have g1 := inv_norm_mem (z := ax L - X) (by linarith)
    have g2 := inv_norm_mem (z := ax L + Y) (by linarith)
    have g3 := inv_norm_mem (z := ax L + Y - X) (by linarith)
    have g4 : 0 ≤ 1 / L ∧ 1 / L ≤ 1 :=
      ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    rw [abs_le]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2]
  · norm_num

/-! ## Newton's theorem -/

theorem integrable_hyd_sq : Integrable fun z : E3 => hyd z ^ 2 := by
  simpa using (H7_Moments_holds.1 0).1

/-- The potential difference of the density in the ball is integrable. -/
theorem integrableOn_newton {b : ℝ} {z : E3} (hz : b + 1 ≤ ‖z‖) :
    IntegrableOn (fun y => hyd y ^ 2 * (1 / ‖z‖ - 1 / ‖z + y‖)) (Metric.closedBall (0 : E3) b) := by
  refine Integrable.mono' ((integrable_hyd_sq.const_mul 1).integrableOn) ?_ ?_
  · have := measurable_hyd1
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2 (.of_forall fun y hy => ?_)
    have h0 : ‖y‖ ≤ b := by simpa using hy
    have hb := norm_nonneg y
    have h1 := norm_sub_le_norm_add z y
    have g1 := inv_norm_mem (z := z) (by linarith)
    have g2 := inv_norm_mem (z := z + y) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (hyd y)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_le]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

/-- The integral over `Y`, for `|X| ≤ b`. -/
theorem integral_vint_eq {b L : ℝ} (hb : 1 ≤ b) (hL : 3 * b ≤ L) {X : E3} (hX : ‖X‖ ≤ b) :
    ∫ Y, vint b L X Y * hyd Y ^ 2 =
      (∫ y in Metric.closedBall (0 : E3) b, hyd y ^ 2 * (1 / ‖ax L‖ - 1 / ‖ax L + y‖))
      - ∫ y in Metric.closedBall (0 : E3) b, hyd y ^ 2 * (1 / ‖ax L - X‖ - 1 / ‖ax L - X + y‖) := by
  have hL0 : 0 ≤ L := by linarith
  have h1 := le_norm_ax_add hL0 (-X)
  rw [norm_neg, ← sub_eq_add_neg] at h1
  have h2 : ‖ax L‖ = L := by rw [norm_ax, abs_of_nonneg hL0]
  rw [← integral_sub (integrableOn_newton (by linarith)) (integrableOn_newton (by linarith)),
    ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  by_cases h : ‖Y‖ ≤ b
  · have h3 : Y ∈ Metric.closedBall (0 : E3) b := by simpa using h
    simp only [Set.indicator_of_mem h3, vint, hX, h, and_self, ite_true, h2]
    rw [show ax L + Y - X = ax L - X + Y by abel]
    ring
  · have h3 : Y ∉ Metric.closedBall (0 : E3) b := by simpa using h
    simp only [Set.indicator_of_notMem h3, vint, h, and_false, ite_false, zero_mul]

/-- **Newton's theorem for the first-order term**: `|⟨p, 𝒱 p⟩| ≤ C e^{-b}`. -/
theorem newton (h8 : K8_NewtonHydrogen) : ∃ C : ℝ, 0 < C ∧ ∀ b L : ℝ, 1 ≤ b → 3 * b ≤ L →
    |∫ x : Pos 2, dimInt b L x * pairGs x ^ 2| ≤ C * Real.exp (-b) := by
  obtain ⟨-, C, hC, h⟩ := h8
  have mp : MemLp pairGs 2 volume := by
    have h1 : PolyBdd fun _ _ => 1 := ⟨measurable_const, 1, 0, fun X Y => by simp⟩
    have h2 : MemLp (fun x : Pos 2 => 1 * pairGs x) 2 volume := h1.memLp.re
    simpa only [one_mul] using h2
  refine ⟨2 * C, by positivity, fun b L hb hL => ?_⟩
  have iF : Integrable fun x : Pos 2 => vint b L (x 0) (x 1) * pairGs x ^ 2 :=
    mp.integrable_sq.bdd_mul (c := 4) (measurable_dimInt b L).aestronglyMeasurable
      (.of_forall fun x => abs_vint_le hb hL _ _)
  have e2 : ∀ X, ∫ Y, vint b L X Y * (hyd X ^ 2 * hyd Y ^ 2)
      = (∫ Y, vint b L X Y * hyd Y ^ 2) * hyd X ^ 2 := fun X => by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    ring
  have e3 : ∀ X, |∫ Y, vint b L X Y * hyd Y ^ 2| ≤ 2 * C * Real.exp (-b) := fun X => by
    by_cases hX : ‖X‖ ≤ b
    · have hL0 : 0 ≤ L := by linarith
      have h1 := le_norm_ax_add hL0 (-X)
      rw [norm_neg, ← sub_eq_add_neg] at h1
      have h2 : ‖ax L‖ = L := by rw [norm_ax, abs_of_nonneg hL0]
      have g1 := h b (ax L) (by linarith) (by linarith) (by linarith)
      have g2 := h b (ax L - X) (by linarith) (by linarith) (by linarith)
      rw [integral_vint_eq hb hL hX]
      refine (abs_sub _ _).trans ?_
      linarith
    · simp only [vint, hX, false_and, ite_false, zero_mul, integral_zero, abs_zero]
      positivity
  simp only [dimInt_eq]
  rw [CertPos.integral_pair iF, av2]
  simp only [e2]
  have h3 : ‖∫ X, (∫ Y, vint b L X Y * hyd Y ^ 2) * hyd X ^ 2‖
      ≤ ∫ X, 2 * C * Real.exp (-b) * hyd X ^ 2 := by
    refine norm_integral_le_of_norm_le (integrable_hyd_sq.const_mul _) (.of_forall fun X => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg (hyd X))]
    exact mul_le_mul_of_nonneg_right (e3 X) (sq_nonneg _)
  rwa [integral_const_mul, integral_hyd_sq, mul_one, Real.norm_eq_abs] at h3

/-! ## The multipole expansion -/

/-- The antisymmetric part `qd(X,Y) - qd(Y,X)` of the quadrupole–dipole term. -/
noncomputable def dq (X Y : E3) : ℝ := qd X Y - qd Y X

/-- The two leading terms `L⁻³ dd + L⁻⁴ dq` of the interaction. -/
noncomputable def lead (L : ℝ) (X Y : E3) : ℝ := 1 / L ^ 3 * dd X Y + 1 / L ^ 4 * dq X Y

theorem measurable_dq : Measurable fun q : E3 × E3 => dq q.1 q.2 :=
  measurable_qd.sub (measurable_qd.comp measurable_swap)

theorem measurable_lead (L : ℝ) : Measurable fun q : E3 × E3 => lead L q.1 q.2 :=
  (measurable_dd.const_mul _).add (measurable_dq.const_mul _)

theorem abs_dd_le_sq {X Y : E3} {s : ℝ} (hs : ‖X‖ + ‖Y‖ ≤ s) : |dd X Y| ≤ 4 * s ^ 2 := by
  have h := abs_dd_le X Y
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  have h1 : ‖X‖ * ‖Y‖ ≤ s * s := mul_le_mul (by linarith) (by linarith) hY (by linarith)
  linarith

theorem abs_dq_le_cube {X Y : E3} {s : ℝ} (hs : ‖X‖ + ‖Y‖ ≤ s) : |dq X Y| ≤ 24 * s ^ 3 := by
  have h1 := abs_qd_le X Y
  have h2 := abs_qd_le Y X
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  have a1 : ‖X‖ ≤ s := by linarith
  have a2 : ‖Y‖ ≤ s := by linarith
  have h3 : ‖X‖ ^ 2 * ‖Y‖ ≤ s ^ 2 * s :=
    mul_le_mul (pow_le_pow_left₀ hX a1 2) a2 hY (by positivity)
  have h4 : ‖Y‖ ^ 2 * ‖X‖ ≤ s ^ 2 * s :=
    mul_le_mul (pow_le_pow_left₀ hY a2 2) a1 hX (by positivity)
  rw [dq]
  refine (abs_sub _ _).trans ?_
  linarith

/-- `|L⁻³ dd + L⁻⁴ dq| ≤ (4 s² + 24 s³/L)/L³` for `|X| + |Y| ≤ s`. -/
theorem abs_lead_le {L : ℝ} (hL : 0 < L) {X Y : E3} {s : ℝ} (hs : ‖X‖ + ‖Y‖ ≤ s) :
    |lead L X Y| ≤ (4 * s ^ 2 + 24 * s ^ 3 / L) / L ^ 3 := by
  have h1 := abs_dd_le_sq hs
  have h2 := abs_dq_le_cube hs
  calc |lead L X Y| ≤ |1 / L ^ 3 * dd X Y| + |1 / L ^ 4 * dq X Y| := abs_add_le _ _
    _ = 1 / L ^ 3 * |dd X Y| + 1 / L ^ 4 * |dq X Y| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / L ^ 3),
        abs_of_pos (by positivity : 0 < 1 / L ^ 4)]
    _ ≤ 1 / L ^ 3 * (4 * s ^ 2) + 1 / L ^ 4 * (24 * s ^ 3) := by gcongr
    _ = _ := by field_simp

/-- **Pointwise bounds** for the interaction, `L = b⁸`: `|𝒱| ≤ C b² L⁻³`, and with the weight
`(1 + |X| + |Y|)¹⁹` the multipole expansion on the whole space. -/
theorem exists_bounds (h5 : K5_Multipole) : ∃ C : ℝ, 0 < C ∧ ∀ b L : ℝ, 2 ≤ b → L = b ^ 8 →
    (∀ x, |dimInt b L x| ≤ C * b ^ 2 / L ^ 3) ∧
    ∀ x, |dimInt b L x - lead L (x 0) (x 1)| ≤ C * (1 + ‖x 0‖ + ‖x 1‖) ^ 19 / L ^ 5 := by
  obtain ⟨C, hC, -, h5⟩ := h5
  refine ⟨220 + 16 * C, by positivity, fun b L hb hL => ?_⟩
  have hb0 : 0 < b := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hbL : 8 * b ≤ L := by
    have h1 : (2 : ℝ) ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ (by norm_num) hb 7
    rw [hL, show b ^ 8 = b ^ 7 * b by ring]
    nlinarith
  have hb8 : b ≤ L / 8 := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- the expansion in the balls
  have key : ∀ x : Pos 2, ‖x 0‖ ≤ b → ‖x 1‖ ≤ b →
      |dimInt b L x - lead L (x 0) (x 1)| ≤ C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5 := fun x h0 h1 => by
    refine le_of_eq_of_le (congrArg _ ?_) (h5 L (x 0) (x 1) hL0 (h0.trans hb8) (h1.trans hb8))
    simp only [dimInt, h0, h1, and_self, ite_true, lead, dq]
    ring
  refine ⟨fun x => ?_, fun x => ?_⟩
  · by_cases h : ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b
    · have h1 := key x h.1 h.2
      have hs : ‖x 0‖ + ‖x 1‖ ≤ 2 * b := by linarith [h.1, h.2]
      have h2 := abs_lead_le hL0 hs
      have h3 : 24 * (2 * b) ^ 3 / L ≤ 24 * b ^ 2 := by
        rw [div_le_iff₀ hL0]
        nlinarith [mul_le_mul_of_nonneg_left hbL (sq_nonneg b)]
      have h4 : (4 * (2 * b) ^ 2 + 24 * (2 * b) ^ 3 / L) / L ^ 3 ≤ 220 * b ^ 2 / L ^ 3 := by
        gcongr
        nlinarith [sq_nonneg b]
      have h5 : C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5 ≤ 16 * C * b ^ 2 / L ^ 3 := by
        have a1 : (‖x 0‖ + ‖x 1‖) ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ (by positivity) hs 4
        have a2 : b ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hb0.le (by linarith) 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc C * (‖x 0‖ + ‖x 1‖) ^ 4 * L ^ 3 ≤ C * (2 * b) ^ 4 * L ^ 3 := by gcongr
          _ = 16 * C * b ^ 2 * L ^ 3 * b ^ 2 := by ring
          _ ≤ 16 * C * b ^ 2 * L ^ 3 * L ^ 2 := by gcongr
          _ = _ := by ring
      have h6 : |dimInt b L x| ≤ |dimInt b L x - lead L (x 0) (x 1)| + |lead L (x 0) (x 1)| := by
        have := abs_add_le (dimInt b L x - lead L (x 0) (x 1)) (lead L (x 0) (x 1))
        rwa [sub_add_cancel] at this
      calc _ ≤ 16 * C * b ^ 2 / L ^ 3 + 220 * b ^ 2 / L ^ 3 := by linarith
        _ = _ := by ring
    · rw [dimInt, ite_eq_right h, abs_zero]
      positivity
  · set s := ‖x 0‖ + ‖x 1‖ with hs
    have hs0 : 0 ≤ s := by positivity
    have e1 : 1 + ‖x 0‖ + ‖x 1‖ = 1 + s := by rw [hs]; ring
    rw [e1]
    have hs1 : 1 ≤ 1 + s := by linarith
    by_cases h : ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b
    · refine (key x h.1 h.2).trans ?_
      have a1 : s ^ 4 ≤ (1 + s) ^ 19 :=
        (pow_le_pow_left₀ hs0 (by linarith) 4).trans (pow_le_pow_right₀ hs1 (by norm_num))
      have a2 : C ≤ 220 + 16 * C := by linarith
      gcongr
    · have hbs : b ≤ s := by
        by_contra hc
        exact h ⟨by linarith [norm_nonneg (x 0), norm_nonneg (x 1)],
          by linarith [norm_nonneg (x 0), norm_nonneg (x 1)]⟩
      rw [dimInt, ite_eq_right h, zero_sub, abs_neg]
      refine (abs_lead_le hL0 hs.ge).trans ?_
      have a1 : 4 * s ^ 2 + 24 * s ^ 3 / L ≤ 28 * (1 + s) ^ 3 := by
        have b1 : 24 * s ^ 3 / L ≤ 24 * s ^ 3 := div_le_self (by positivity) hL1
        have b2 : s ^ 3 ≤ (1 + s) ^ 3 := pow_le_pow_left₀ hs0 (by linarith) 3
        have b3 : s ^ 2 ≤ (1 + s) ^ 3 :=
          (pow_le_pow_left₀ hs0 (by linarith) 2).trans (pow_le_pow_right₀ hs1 (by norm_num))
        linarith
      have a2 : L ^ 2 ≤ (1 + s) ^ 16 := by
        rw [hL, ← pow_mul]
        exact pow_le_pow_left₀ hb0.le (by linarith) 16
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (4 * s ^ 2 + 24 * s ^ 3 / L) * L ^ 5 ≤ 28 * (1 + s) ^ 3 * L ^ 5 := by gcongr
        _ = 28 * (1 + s) ^ 3 * L ^ 3 * L ^ 2 := by ring
        _ ≤ 28 * (1 + s) ^ 3 * L ^ 3 * (1 + s) ^ 16 := by gcongr
        _ = 28 * (1 + s) ^ 19 * L ^ 3 := by ring
        _ ≤ (220 + 16 * C) * (1 + s) ^ 19 * L ^ 3 := by gcongr; linarith

/-! ## Norms -/

theorem polyBdd_wt : PolyBdd fun X Y => (1 + ‖X‖ + ‖Y‖) ^ 19 := by
  refine ⟨by fun_prop, 1, 19, fun X Y => ?_⟩
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  rw [abs_of_nonneg (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 19

/-- `F p ∈ L²` with `‖F p‖ ≤ a ‖(1 + |X| + |Y|)¹⁹ p‖`, if `|F| ≤ a (1 + |X| + |Y|)¹⁹`. -/
theorem norm_le_wt {F : Pos 2 → ℝ} (hF : Measurable F) {a : ℝ}
    (h : ∀ x, |F x| ≤ a * (1 + ‖x 0‖ + ‖x 1‖) ^ 19) :
    ∃ hm : MemLp (fun x => ((F x * pairGs x : ℝ) : ℂ)) 2 volume,
      ‖hm.toLp _‖ ≤ a * ‖polyBdd_wt.memLp.toLp _‖ := by
  have hw := polyBdd_wt.memLp
  have hp : Measurable pairGs := by
    have := measurable_hyd1
    unfold pairGs
    fun_prop
  have hle : ∀ x, ‖((F x * pairGs x : ℝ) : ℂ)‖
      ≤ a * ‖timesGs (fun X Y => (1 + ‖X‖ + ‖Y‖) ^ 19) x‖ := fun x => by
    rw [timesGs, Complex.norm_real, Complex.norm_real, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact h x
  have hm : MemLp (fun x => ((F x * pairGs x : ℝ) : ℂ)) 2 volume :=
    hw.of_le_mul (Complex.measurable_ofReal.comp (hF.mul hp)).aestronglyMeasurable
      (.of_forall hle)
  refine ⟨hm, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hm.coeFn_toLp, hw.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact hle x

theorem polyBdd_lead (L : ℝ) : PolyBdd (lead L) := by
  refine ⟨measurable_lead L, |1 / L ^ 3| * 4 + |1 / L ^ 4| * 24, 3, fun X Y => ?_⟩
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  have hs : ‖X‖ + ‖Y‖ ≤ (1 + ‖X‖) * (1 + ‖Y‖) := by nlinarith
  have h1 : 1 ≤ (1 + ‖X‖) * (1 + ‖Y‖) := by nlinarith
  have h2 := (abs_dd_le_sq hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)) (by norm_num))
  have h3 := abs_dq_le_cube hs
  rw [← mul_pow]
  calc |lead L X Y| ≤ |1 / L ^ 3 * dd X Y| + |1 / L ^ 4 * dq X Y| := abs_add_le _ _
    _ = |1 / L ^ 3| * |dd X Y| + |1 / L ^ 4| * |dq X Y| := by rw [abs_mul, abs_mul]
    _ ≤ |1 / L ^ 3| * (4 * ((1 + ‖X‖) * (1 + ‖Y‖)) ^ 3)
        + |1 / L ^ 4| * (24 * ((1 + ‖X‖) * (1 + ‖Y‖)) ^ 3) := by gcongr
    _ = _ := by ring

/-- **Bounds in `L²`**, `L = b⁸`: `‖𝒱 p‖ ≤ C L⁻³` and `‖𝒱 p - (L⁻³ dd + L⁻⁴ dq) p‖ ≤ C L⁻⁵`. -/
theorem exists_norms (h5 : K5_Multipole) : ∃ C : ℝ, 0 < C ∧ ∀ b L : ℝ, 2 ≤ b → L = b ^ 8 →
    (∀ x, |dimInt b L x| ≤ C * b ^ 2 / L ^ 3) ∧
    ∃ (h1 : MemLp (fun x => ((dimInt b L x * pairGs x : ℝ) : ℂ)) 2 volume)
      (h2 : MemLp (timesGs (lead L)) 2 volume),
      ‖h1.toLp _‖ ≤ C / L ^ 3 ∧ ‖h1.toLp _ - h2.toLp _‖ ≤ C / L ^ 5 := by
  obtain ⟨C, hC, H⟩ := exists_bounds h5
  set K := ‖polyBdd_wt.memLp.toLp _‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨(C + 28) * (K + 1), by positivity, fun b L hb hL => ?_⟩
  obtain ⟨H1, H2⟩ := H b L hb hL
  have hb0 : 0 < b := by linarith
  have hL1 : 1 ≤ L := by rw [hL]; exact one_le_pow₀ (by linarith)
  have hL0 : 0 < L := by linarith
  have hCK : C ≤ (C + 28) * (K + 1) := by nlinarith
  refine ⟨fun x => (H1 x).trans (by gcongr), ?_⟩
  obtain ⟨m2, n2⟩ := norm_le_wt ((measurable_dimInt b L).sub ((measurable_lead L).comp
    measurable_pair)) (a := C / L ^ 5)
    fun x => (H2 x).trans (le_of_eq (by ring))
  obtain ⟨m1, n1⟩ := norm_le_wt (F := dimInt b L) (measurable_dimInt b L) (a := (C + 28) / L ^ 3)
    fun x => by
      set s := ‖x 0‖ + ‖x 1‖ with hs
      have hs0 : 0 ≤ s := by positivity
      have e1 : 1 + ‖x 0‖ + ‖x 1‖ = 1 + s := by rw [hs]; ring
      have hs1 : 1 ≤ 1 + s := by linarith
      have h1 := H2 x
      have h2 := abs_lead_le hL0 hs.ge
      rw [e1] at h1 ⊢
      have b1 : 24 * s ^ 3 / L ≤ 24 * s ^ 3 := div_le_self (by positivity) hL1
      have b2 : s ^ 3 ≤ (1 + s) ^ 19 :=
        (pow_le_pow_left₀ hs0 (by linarith) 3).trans (pow_le_pow_right₀ hs1 (by norm_num))
      have b3 : s ^ 2 ≤ (1 + s) ^ 19 :=
        (pow_le_pow_left₀ hs0 (by linarith) 2).trans (pow_le_pow_right₀ hs1 (by norm_num))
      have b4 : (4 * s ^ 2 + 24 * s ^ 3 / L) / L ^ 3 ≤ 28 * (1 + s) ^ 19 / L ^ 3 := by
        gcongr
        linarith
      have b5 : C * (1 + s) ^ 19 / L ^ 5 ≤ C * (1 + s) ^ 19 / L ^ 3 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hL1 (by norm_num))
      have h6 : |dimInt b L x| ≤ |dimInt b L x - lead L (x 0) (x 1)| + |lead L (x 0) (x 1)| := by
        have := abs_add_le (dimInt b L x - lead L (x 0) (x 1)) (lead L (x 0) (x 1))
        rwa [sub_add_cancel] at this
      calc _ ≤ C * (1 + s) ^ 19 / L ^ 3 + 28 * (1 + s) ^ 19 / L ^ 3 := by linarith
        _ = _ := by ring
  refine ⟨m1, (polyBdd_lead L).memLp, n1.trans ?_, ?_⟩
  · rw [← hK, div_mul_eq_mul_div]
    gcongr
    linarith
  · rw [← MemLp.toLp_sub]
    refine le_trans (le_of_eq ?_) (n2.trans ?_)
    · refine congrArg _ (MemLp.toLp_congr _ _ (.of_forall fun x => ?_))
      simp only [Pi.sub_apply, timesGs, Function.comp_apply]
      push_cast
      ring
    · rw [← hK, div_mul_eq_mul_div]
      gcongr <;> linarith

end C6a

end D69N

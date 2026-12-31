/-
D69N formalization, node C10 (`C10_DipoleLaw`), first part: the expansion of the interaction of a
dimer with a hydrogen atom, and the limit of its integrals.  Input: K5, as a visible hypothesis.
-/
module

public import D69N.Route.StatementsStage2

/-!
# C10, first part: expansion of `polInt`

`D3 L x / R³ + D4 L x / R⁴` are the first two terms of the interaction `polInt b L R x` of a dimer
with a hydrogen atom at distance `R` (`polInt_approx`).  With `R = b⁸` the difference
`R⁴ polInt - D4 - R D3` is at most `K N(x)¹¹ / b` for **all** configurations `x`, also outside the
balls to which `polInt` is cut off, `N(x) = 1 + |x₁| + |x₂| + |X|` (`remainder_le`).  Hence, if `F`
has eleven moments and `∫ F D3 = 0`, then `R⁴ ∫ F polInt → ∫ F D4` (`tendsto_polInt`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace D69N

namespace C10

/-! ## The first terms of the expansion -/

/-- The dipole–dipole term of the interaction. -/
noncomputable def D3 (L : ℝ) (x : Pos 3) : ℝ :=
  dd (x 0) (x 2) + dd (x 1) (x 2) - dd (ax L) (x 2)

/-- The quadrupole–dipole terms of the interaction. -/
noncomputable def D4 (L : ℝ) (x : Pos 3) : ℝ :=
  (qd (x 0) (x 2) - qd (x 2) (x 0)) + (qd (x 1) (x 2) - qd (x 2) (x 1))
    - (qd (ax L) (x 2) - qd (x 2) (ax L))

/-- The weight `N(x) = 1 + |x₁| + |x₂| + |X|`. -/
noncomputable def wt (x : Pos 3) : ℝ := 1 + ‖x 0‖ + ‖x 1‖ + ‖x 2‖

theorem one_le_wt (x : Pos 3) : 1 ≤ wt x := by
  have h0 := norm_nonneg (x 0)
  have h1 := norm_nonneg (x 1)
  have h2 := norm_nonneg (x 2)
  rw [wt]
  linarith

theorem continuous_wt : Continuous wt := by
  unfold wt
  fun_prop

/-- One pair interaction of K5. -/
noncomputable def pairW (R : ℝ) (y X : E3) : ℝ :=
  1 / R - 1 / ‖ax R - y‖ - 1 / ‖ax R + X‖ + 1 / ‖ax R + X - y‖

/-- The interaction is a sum of pair interactions: the constants cancel, because the dimer has two
protons and two electrons. -/
theorem polInt_eq {b L R : ℝ} (hL : 0 < L) (hR : 0 < R) {x : Pos 3} (h0 : ‖x 0‖ ≤ b)
    (h1 : ‖x 1‖ ≤ b) (h2 : ‖x 2‖ ≤ b) :
    polInt b L R x = pairW R (x 0) (x 2) + pairW R (x 1) (x 2) - pairW R (ax L) (x 2) := by
  have h : (0 : E3) ≠ ax L := fun h => hL.ne' (by
    simpa [ax] using congrArg (fun v : E3 => v 2) h.symm)
  rw [polInt, ite_eq_left ⟨h0, h1, h2⟩, dimer, Finset.sum_pair h]
  simp only [pairW, sub_zero, norm_ax, abs_of_pos hR]
  ring

theorem abs_apply_le (X : E3) (i : Fin 3) : |X i| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le X i

theorem abs_dd_le (X Y : E3) : |dd X Y| ≤ 4 * (‖X‖ * ‖Y‖) := by
  have h : ∀ i, |X i * Y i| ≤ ‖X‖ * ‖Y‖ := fun i => by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le X i) (abs_apply_le Y i) (abs_nonneg _) (norm_nonneg _)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  rw [dd, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem abs_quad_le (X : E3) : |quad X| ≤ 2 * ‖X‖ ^ 2 := by
  have h : ∀ i, X i ^ 2 ≤ ‖X‖ ^ 2 := fun i => sq_le_sq.2 (by
    rw [abs_of_nonneg (norm_nonneg X)]; exact abs_apply_le X i)
  rw [quad, abs_le]
  constructor <;> nlinarith [h 0, h 1, h 2, sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2)]

theorem abs_qd_le (X Y : E3) : |qd X Y| ≤ 12 * (‖X‖ ^ 2 * ‖Y‖) := by
  have h : ∀ i, |X 2 * (X i * Y i)| ≤ ‖X‖ ^ 2 * ‖Y‖ := fun i => by
    rw [abs_mul, abs_mul, sq, mul_assoc]
    exact mul_le_mul (abs_apply_le X 2) (mul_le_mul (abs_apply_le X i) (abs_apply_le Y i)
      (abs_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  have hq : |quad X * Y 2| ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_quad_le X) (abs_apply_le Y 2) (abs_nonneg _) (by positivity)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 hq
  rw [qd, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- All lengths that occur are at most `(1 + L) N(x)`. -/
theorem norm_le_wt {L : ℝ} (hL : 0 < L) (x : Pos 3) :
    ‖x 0‖ ≤ (1 + L) * wt x ∧ ‖x 1‖ ≤ (1 + L) * wt x ∧ ‖x 2‖ ≤ (1 + L) * wt x ∧
      ‖ax L‖ ≤ (1 + L) * wt x := by
  have h0 := norm_nonneg (x 0)
  have h1 := norm_nonneg (x 1)
  have h2 := norm_nonneg (x 2)
  have h3 : wt x ≤ (1 + L) * wt x := by nlinarith [one_le_wt x]
  have h4 : L ≤ (1 + L) * wt x := by nlinarith [one_le_wt x]
  rw [norm_ax, abs_of_pos hL]
  have h5 : wt x = 1 + ‖x 0‖ + ‖x 1‖ + ‖x 2‖ := rfl
  exact ⟨by linarith, by linarith, by linarith, h4⟩

theorem abs_D3_le {L : ℝ} (hL : 0 < L) (x : Pos 3) :
    |D3 L x| ≤ 12 * (1 + L) ^ 2 * wt x ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := norm_le_wt hL x
  have hM : 0 ≤ (1 + L) * wt x := (norm_nonneg _).trans h0
  have h : ∀ Y : E3, ‖Y‖ ≤ (1 + L) * wt x →
      |dd Y (x 2)| ≤ 4 * ((1 + L) * wt x) ^ 2 := fun Y hY => by
    refine (abs_dd_le Y (x 2)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hY h2 (norm_nonneg _) hM) (by norm_num)
  have e0 := abs_le.1 (h _ h0)
  have e1 := abs_le.1 (h _ h1)
  have e2 := abs_le.1 (h _ h3)
  rw [mul_assoc, ← mul_pow, D3, abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]

theorem abs_D4_le {L : ℝ} (hL : 0 < L) (x : Pos 3) :
    |D4 L x| ≤ 72 * (1 + L) ^ 3 * wt x ^ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := norm_le_wt hL x
  have hM : 0 ≤ (1 + L) * wt x := (norm_nonneg _).trans h0
  have h : ∀ Y Z : E3, ‖Y‖ ≤ (1 + L) * wt x → ‖Z‖ ≤ (1 + L) * wt x →
      |qd Y Z| ≤ 12 * ((1 + L) * wt x) ^ 3 := fun Y Z hY hZ => by
    refine (abs_qd_le Y Z).trans ?_
    rw [pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY 2) hZ
      (norm_nonneg _) (by positivity)) (by norm_num)
  have e0 := abs_le.1 (h _ _ h0 h2)
  have e1 := abs_le.1 (h _ _ h1 h2)
  have e2 := abs_le.1 (h _ _ h3 h2)
  have e3 := abs_le.1 (h _ _ h2 h0)
  have e4 := abs_le.1 (h _ _ h2 h1)
  have e5 := abs_le.1 (h _ _ h2 h3)
  rw [mul_assoc, ← mul_pow, D4, abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]

/-- The expansion of the interaction on the balls, by K5. -/
theorem polInt_approx (hK : K5_Multipole) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧
    ∀ b R : ℝ, 0 < R → 8 * L ≤ R → 8 * b ≤ R → ∀ x : Pos 3, ‖x 0‖ ≤ b → ‖x 1‖ ≤ b → ‖x 2‖ ≤ b →
      |polInt b L R x - D3 L x / R ^ 3 - D4 L x / R ^ 4| ≤ C * wt x ^ 4 / R ^ 5 := by
  obtain ⟨C, hC, -, hK⟩ := hK
  refine ⟨3 * C * (2 * (1 + L)) ^ 4, by positivity, fun b R hR hLR hbR x h0 h1 h2 => ?_⟩
  obtain ⟨n0, n1, n2, n3⟩ := norm_le_wt hL x
  have hb8 : b ≤ R / 8 := by linarith
  have h : ∀ Y : E3, ‖Y‖ ≤ (1 + L) * wt x → ‖Y‖ ≤ R / 8 →
      |pairW R Y (x 2) - dd Y (x 2) / R ^ 3 - (qd Y (x 2) - qd (x 2) Y) / R ^ 4|
        ≤ C * (2 * (1 + L)) ^ 4 * wt x ^ 4 / R ^ 5 := fun Y hY hYR => by
    refine (hK R Y (x 2) hR hYR (h2.trans hb8)).trans ?_
    rw [mul_assoc C, ← mul_pow]
    gcongr
    linarith
  have e0 := h _ n0 (h0.trans hb8)
  have e1 := h _ n1 (h1.trans hb8)
  have e2 := h _ n3 (by rw [norm_ax, abs_of_pos hL]; linarith)
  rw [polInt_eq hL hR h0 h1 h2]
  have key : pairW R (x 0) (x 2) + pairW R (x 1) (x 2) - pairW R (ax L) (x 2)
        - D3 L x / R ^ 3 - D4 L x / R ^ 4
      = (pairW R (x 0) (x 2) - dd (x 0) (x 2) / R ^ 3
          - (qd (x 0) (x 2) - qd (x 2) (x 0)) / R ^ 4)
        + (pairW R (x 1) (x 2) - dd (x 1) (x 2) / R ^ 3
          - (qd (x 1) (x 2) - qd (x 2) (x 1)) / R ^ 4)
        - (pairW R (ax L) (x 2) - dd (ax L) (x 2) / R ^ 3
          - (qd (ax L) (x 2) - qd (x 2) (ax L)) / R ^ 4) := by
    rw [D3, D4]
    ring
  have e : 3 * C * (2 * (1 + L)) ^ 4 * wt x ^ 4 / R ^ 5
      = 3 * (C * (2 * (1 + L)) ^ 4 * wt x ^ 4 / R ^ 5) := by ring
  rw [key, e]
  have a0 := abs_le.1 e0
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-- The remainder of the expansion, for all configurations. -/
theorem remainder_le (hK : K5_Multipole) {L : ℝ} (hL : 0 < L) : ∃ K : ℝ, 0 < K ∧
    ∀ b : ℝ, 2 ≤ b → 8 * L ≤ b → ∀ x : Pos 3,
      |(b ^ 8) ^ 4 * polInt b L (b ^ 8) x - D4 L x - b ^ 8 * D3 L x| ≤ K * wt x ^ 11 / b := by
  obtain ⟨C, hC, hA⟩ := polInt_approx hK hL
  refine ⟨C + (72 * (1 + L) ^ 3 + 12 * (1 + L) ^ 2), by positivity, fun b hb hLb x => ?_⟩
  have hb0 : 0 < b := by linarith
  have hN := one_le_wt x
  have hR : 0 < b ^ 8 := by positivity
  have h8 : 8 * b ≤ b ^ 8 := by
    have h7 : (2 : ℝ) ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ two_pos.le hb 7
    have : b ^ 8 = b ^ 7 * b := by ring
    nlinarith
  have hbR : b ≤ b ^ 8 := by linarith
  by_cases hx : ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b
  · have h1 := hA b (b ^ 8) hR (hLb.trans hbR) h8 x hx.1 hx.2.1 hx.2.2
    have e : (b ^ 8) ^ 4 * polInt b L (b ^ 8) x - D4 L x - b ^ 8 * D3 L x
        = (b ^ 8) ^ 4 * (polInt b L (b ^ 8) x - D3 L x / (b ^ 8) ^ 3 - D4 L x / (b ^ 8) ^ 4) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (b ^ 8) ^ 4)]
    calc (b ^ 8) ^ 4 * |polInt b L (b ^ 8) x - D3 L x / (b ^ 8) ^ 3 - D4 L x / (b ^ 8) ^ 4|
        ≤ (b ^ 8) ^ 4 * (C * wt x ^ 4 / (b ^ 8) ^ 5) := by gcongr
      _ = C * wt x ^ 4 / b ^ 8 := by field_simp
      _ ≤ (C + (72 * (1 + L) ^ 3 + 12 * (1 + L) ^ 2)) * wt x ^ 11 / b := by
        have h4 : wt x ^ 4 ≤ wt x ^ 11 := pow_le_pow_right₀ hN (by norm_num)
        have h5 : 0 ≤ 72 * (1 + L) ^ 3 + 12 * (1 + L) ^ 2 := by positivity
        gcongr
        linarith
  · have hbN : b ≤ wt x := by
      have h0 := norm_nonneg (x 0)
      have h1 := norm_nonneg (x 1)
      have h2 := norm_nonneg (x 2)
      by_contra hlt
      rw [wt] at hlt
      exact hx ⟨by linarith, by linarith, by linarith⟩
    rw [polInt, ite_eq_right hx, mul_zero, zero_sub, le_div_iff₀ hb0]
    have hD4 := abs_D4_le hL x
    have hD3 := abs_D3_le hL x
    have h1 : |(-D4 L x - b ^ 8 * D3 L x)| ≤ |D4 L x| + b ^ 8 * |D3 L x| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos hR]
    have h2 : wt x ^ 3 * b ≤ wt x ^ 11 :=
      calc wt x ^ 3 * b ≤ wt x ^ 3 * wt x := by gcongr
        _ = wt x ^ 4 := by ring
        _ ≤ wt x ^ 11 := pow_le_pow_right₀ hN (by norm_num)
    have h3 : b ^ 8 * wt x ^ 2 * b ≤ wt x ^ 11 :=
      calc b ^ 8 * wt x ^ 2 * b ≤ wt x ^ 8 * wt x ^ 2 * wt x := by gcongr
        _ = wt x ^ 11 := by ring
    calc |(-D4 L x - b ^ 8 * D3 L x)| * b ≤ (|D4 L x| + b ^ 8 * |D3 L x|) * b := by gcongr
      _ ≤ (72 * (1 + L) ^ 3 * wt x ^ 3 + b ^ 8 * (12 * (1 + L) ^ 2 * wt x ^ 2)) * b := by gcongr
      _ = 72 * (1 + L) ^ 3 * (wt x ^ 3 * b) + 12 * (1 + L) ^ 2 * (b ^ 8 * wt x ^ 2 * b) := by ring
      _ ≤ 72 * (1 + L) ^ 3 * wt x ^ 11 + 12 * (1 + L) ^ 2 * wt x ^ 11 := by gcongr
      _ ≤ (C + (72 * (1 + L) ^ 3 + 12 * (1 + L) ^ 2)) * wt x ^ 11 := by
        have : 0 ≤ C * wt x ^ 11 := by positivity
        linarith

/-! ## The limit of the integrals -/

theorem continuous_D3 (L : ℝ) : Continuous (D3 L) := by
  unfold D3 dd
  fun_prop

theorem continuous_D4 (L : ℝ) : Continuous (D4 L) := by
  unfold D4 qd quad
  fun_prop

theorem measurable_polInt (b L R : ℝ) : Measurable (polInt b L R) := by
  unfold polInt
  refine Measurable.ite ?_ ?_ measurable_const
  · have h : ∀ i : Fin 3, MeasurableSet {x : Pos 3 | ‖x i‖ ≤ b} := fun i =>
      measurableSet_le (by fun_prop) measurable_const
    exact (h 0).inter ((h 1).inter (h 2))
  · fun_prop

/-- A function with eleven moments may be multiplied by a function of growth `N¹¹`. -/
theorem integrable_mul_of_growth {F : Pos 3 → ℂ} (hF : AEStronglyMeasurable F volume)
    (hm : Integrable fun x => ‖F x‖ * wt x ^ 11) {G : Pos 3 → ℝ} (hG : Measurable G) {K : ℝ}
    (hGK : ∀ x, |G x| ≤ K * wt x ^ 11) : Integrable fun x => F x * (G x : ℂ) := by
  refine (hm.const_mul K).mono' (hF.mul
    (Complex.measurable_ofReal.comp hG).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖F x‖ * |G x| ≤ ‖F x‖ * (K * wt x ^ 11) := by gcongr; exact hGK x
    _ = K * (‖F x‖ * wt x ^ 11) := by ring

/-- **The limit.**  If `F` has eleven moments and `∫ F D3 = 0`, then `R⁴ ∫ F polInt → ∫ F D4` for
`R = b⁸`. -/
theorem tendsto_polInt (hK : K5_Multipole) {L : ℝ} (hL : 0 < L) {F : Pos 3 → ℂ}
    (hF : AEStronglyMeasurable F volume) (hm : Integrable fun x => ‖F x‖ * wt x ^ 11)
    (h3 : ∫ x, F x * (D3 L x : ℂ) = 0) :
    Tendsto (fun b : ℕ => ((((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ)
      * ∫ x, F x * (polInt b L ((b : ℝ) ^ 8) x : ℂ)) atTop (𝓝 (∫ x, F x * (D4 L x : ℂ))) := by
  obtain ⟨K, hK0, hr⟩ := remainder_le hK hL
  have i3 : Integrable fun x => F x * (D3 L x : ℂ) :=
    integrable_mul_of_growth hF hm (continuous_D3 L).measurable (K := 12 * (1 + L) ^ 2)
      fun x => (abs_D3_le hL x).trans (by gcongr; exacts [one_le_wt x, by norm_num])
  have i4 : Integrable fun x => F x * (D4 L x : ℂ) :=
    integrable_mul_of_growth hF hm (continuous_D4 L).measurable (K := 72 * (1 + L) ^ 3)
      fun x => (abs_D4_le hL x).trans (by gcongr; exacts [one_le_wt x, by norm_num])
  have hlim : Tendsto (fun b : ℕ => K * (∫ x, ‖F x‖ * wt x ^ 11) / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (max 2 ⌈8 * L⌉₊)] with b hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  have hbL : 8 * L ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
  have hb0 : (0 : ℝ) < b := by linarith
  have hE := hr b hb2 hbL
  have iE : Integrable fun x => F x * ((((b : ℝ) ^ 8) ^ 4 * polInt b L ((b : ℝ) ^ 8) x - D4 L x
      - (b : ℝ) ^ 8 * D3 L x : ℝ) : ℂ) :=
    integrable_mul_of_growth hF hm (((measurable_polInt _ _ _).const_mul _).sub
      (continuous_D4 L).measurable |>.sub ((continuous_D3 L).measurable.const_mul _)) (K := K / b)
      fun x => (hE x).trans (le_of_eq (by ring))
  have key : (((((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ) * ∫ x, F x * (polInt b L ((b : ℝ) ^ 8) x : ℂ))
        - ∫ x, F x * (D4 L x : ℂ)
      = ∫ x, F x * ((((b : ℝ) ^ 8) ^ 4 * polInt b L ((b : ℝ) ^ 8) x - D4 L x
        - (b : ℝ) ^ 8 * D3 L x : ℝ) : ℂ) := by
    have e : ∀ x, (((((b : ℝ) ^ 8) ^ 4 : ℝ) : ℂ) * (F x * (polInt b L ((b : ℝ) ^ 8) x : ℂ)))
        = F x * ((((b : ℝ) ^ 8) ^ 4 * polInt b L ((b : ℝ) ^ 8) x - D4 L x
        - (b : ℝ) ^ 8 * D3 L x : ℝ) : ℂ) + F x * (D4 L x : ℂ)
          + (((b : ℝ) ^ 8 : ℝ) : ℂ) * (F x * (D3 L x : ℂ)) := fun x => by
      push_cast
      ring
    rw [← integral_const_mul]
    simp only [e]
    have iE4 : Integrable fun x => F x * ((((b : ℝ) ^ 8) ^ 4 * polInt b L ((b : ℝ) ^ 8) x - D4 L x
        - (b : ℝ) ^ 8 * D3 L x : ℝ) : ℂ) + F x * (D4 L x : ℂ) := iE.add i4
    rw [integral_add iE4 (i3.const_mul _), integral_add iE i4, integral_const_mul, h3]
    ring
  rw [key]
  calc ‖∫ x, F x * ((((b : ℝ) ^ 8) ^ 4 * polInt b L ((b : ℝ) ^ 8) x - D4 L x
        - (b : ℝ) ^ 8 * D3 L x : ℝ) : ℂ)‖
      ≤ ∫ x, K / b * (‖F x‖ * wt x ^ 11) := by
        refine norm_integral_le_of_norm_le (hm.const_mul _) (ae_of_all _ fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ ‖F x‖ * (K * wt x ^ 11 / b) := by gcongr; exact hE x
          _ = K / b * (‖F x‖ * wt x ^ 11) := by ring
    _ = K * (∫ x, ‖F x‖ * wt x ^ 11) / (b : ℝ) := by
      rw [integral_const_mul]
      ring

end C10

end D69N

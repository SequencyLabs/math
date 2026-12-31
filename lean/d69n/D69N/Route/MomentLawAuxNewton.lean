/-
D69N formalization, the route to `WitnessHartree`: the first-order term in node C6b vanishes up to
an exponentially small error, by Newton's theorem (node K8, a hypothesis here).
-/
module

public import D69N.Route.MomentLawAux
public import D69N.Route.Moments

/-!
# The cut-off interaction of two hydrogen atoms: bounds, and Newton's theorem

`𝒱 = dimInt b L` is the interaction of two hydrogen atoms at distance `L` in relative coordinates,
cut off to `|X|, |Y| ≤ b`.

* `C6b.abs_dimInt_le`: `|𝒱| ≤ 4` for `1 ≤ b`, `3 b ≤ L`.
* `C6b.newton`: `|∫ 𝒱 k p| ≤ C e^{-b}` for `k = K(X) p`.  One integrates over `Y` first; the density
  `φ(Y)²` is spherical, so that by K8 the potential of the second atom at the points `L e₃` and
  `L e₃ - X` is exponentially small.
* `C6b.abs_dimInt_sub_le`: by K5, `𝒱 = 1_b (L⁻³ dd + L⁻⁴ dq) + O(L⁻⁵ (|X| + |Y|)⁴)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6b

open ResponseProps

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

theorem measurable_dimInt (b L : ℝ) : Measurable (dimInt b L) := by
  have h := (measurable_vint b L).comp (measurable_X.prodMk measurable_Y)
  have e : dimInt b L = fun x => vint b L (x 0) (x 1) := funext (dimInt_eq b L)
  rw [e]
  exact h

/-- `1/|z| ≤ 1` for `|z| ≥ 1`. -/
theorem inv_norm_mem {z : E3} (h : 1 ≤ ‖z‖) : 0 ≤ 1 / ‖z‖ ∧ 1 / ‖z‖ ≤ 1 :=
  ⟨by positivity, (div_le_one (by linarith)).2 h⟩

/-- `|L e₃ + z| ≥ L - |z|`. -/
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

theorem abs_dimInt_le {b L : ℝ} (hb : 1 ≤ b) (hL : 3 * b ≤ L) (x : Pos 2) :
    |dimInt b L x| ≤ 4 := abs_vint_le hb hL _ _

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

/-- **Newton's theorem for the first-order term.**  For `k = K(X) p` the integral
`∫ 𝒱 k p` is at most `C e^{-b}`. -/
theorem newton (h8 : K8_NewtonHydrogen) {K : E3 → ℝ} (hK : PolyBdd fun X _ => K X) :
    ∃ C : ℝ, 0 < C ∧ ∀ b L : ℝ, 1 ≤ b → 3 * b ≤ L →
      |∫ x : Pos 2, dimInt b L x * (K (x 0) * pairGs x) * pairGs x| ≤ C * Real.exp (-b) := by
  obtain ⟨-, C, hC, h⟩ := h8
  obtain ⟨mK, D, k, hD⟩ := hK
  have mK' : Measurable K :=
    mK.comp (measurable_id.prodMk (measurable_const (α := E3) (a := (0 : E3))))
  have iK : Integrable fun X : E3 => K X * hyd X ^ 2 := by
    have hh := measurable_hyd1
    have i0 : Integrable fun X : E3 => D * 2 ^ k * (hyd X ^ 2 + ‖X‖ ^ k * hyd X ^ 2) :=
      (integrable_hyd_sq.add (H7_Moments_holds.1 k).1).const_mul _
    refine i0.mono' (by fun_prop) (.of_forall fun X => ?_)
    have h1 : |K X| ≤ D * (1 + ‖X‖) ^ k := by simpa using hD X 0
    have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0 0)
    have h2 : (1 + ‖X‖) ^ k ≤ 2 ^ k * (1 + ‖X‖ ^ k) := by
      have := add_pow_le (zero_le_one' ℝ) (norm_nonneg X) k
      rw [one_pow] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (hyd X))]
    calc |K X| * hyd X ^ 2 ≤ (D * (2 ^ k * (1 + ‖X‖ ^ k))) * hyd X ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hD0)) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨2 * C * ((∫ X, |K X * hyd X ^ 2|) + 1), by positivity, fun b L hb hL => ?_⟩
  have iF : Integrable fun x : Pos 2 => (vint b L (x 0) (x 1) * K (x 0)) * pairGs x ^ 2 := by
    have i1 := integrable_poly (Q := fun X _ => K X) ⟨mK, D, k, hD⟩
    refine (i1.bdd_mul (c := 4) (measurable_dimInt b L).aestronglyMeasurable
      (.of_forall fun x => abs_dimInt_le hb hL x)).congr (.of_forall fun x => ?_)
    simp only [dimInt_eq]
    ring
  have e1 : ∫ x : Pos 2, dimInt b L x * (K (x 0) * pairGs x) * pairGs x
      = av2 fun X Y => vint b L X Y * K X := by
    rw [← CertPos.integral_pair (F := fun X Y => vint b L X Y * K X) iF]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [dimInt_eq]
    ring
  have e2 : ∀ X, ∫ Y, vint b L X Y * K X * (hyd X ^ 2 * hyd Y ^ 2)
      = (∫ Y, vint b L X Y * hyd Y ^ 2) * (K X * hyd X ^ 2) := fun X => by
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
  rw [e1, av2]
  simp only [e2]
  have h3 : ‖∫ X, (∫ Y, vint b L X Y * hyd Y ^ 2) * (K X * hyd X ^ 2)‖
      ≤ ∫ X, 2 * C * Real.exp (-b) * |K X * hyd X ^ 2| := by
    refine norm_integral_le_of_norm_le (iK.abs.const_mul _) (.of_forall fun X => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (e3 X) (abs_nonneg _)
  rw [integral_const_mul, Real.norm_eq_abs] at h3
  refine h3.trans ?_
  have h4 : 0 ≤ 2 * C * Real.exp (-b) := by positivity
  calc _ ≤ 2 * C * Real.exp (-b) * ((∫ X, |K X * hyd X ^ 2|) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h4
    _ = _ := by ring

/-- The remainder of the multipole expansion of the cut-off interaction. -/
noncomputable def rem (b L : ℝ) (x : Pos 2) : ℝ :=
  dimInt b L x - ind b x * (dd (x 0) (x 1) / L ^ 3 + dq (x 0) (x 1) / L ^ 4)

/-- **Multipole expansion** of the cut-off interaction, from K5:
`𝒱 = 1_b (L⁻³ dd + L⁻⁴ dq) + O(L⁻⁵ (|X| + |Y|)⁴)`. -/
theorem abs_rem_le {C : ℝ} (hC : 0 < C)
    (h5 : ∀ (L : ℝ) (X Y : E3), 0 < L → ‖X‖ ≤ L / 8 → ‖Y‖ ≤ L / 8 →
      |1 / L - 1 / ‖ax L - X‖ - 1 / ‖ax L + Y‖ + 1 / ‖ax L + Y - X‖
        - dd X Y / L ^ 3 - (qd X Y - qd Y X) / L ^ 4| ≤ C * (‖X‖ + ‖Y‖) ^ 4 / L ^ 5)
    {b L : ℝ} (hL : 0 < L) (hb : b ≤ L / 8) (x : Pos 2) :
    |rem b L x| ≤ C * (‖x 0‖ + ‖x 1‖) ^ 4 / L ^ 5 := by
  rw [rem, dimInt, ind]
  split_ifs with h
  · refine le_of_eq_of_le (congrArg _ ?_) (h5 L (x 0) (x 1) hL (h.1.trans hb) (h.2.trans hb))
    rw [dq]
    ring
  · simp only [zero_mul, sub_zero, abs_zero]
    positivity

end C6b

end D69N

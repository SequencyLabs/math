module

public import NextOrder.Defs

/-!
# The periodic Bernoulli function `bern2`

Bounds, Lipschitz continuity, and the concavity of `y ↦ -y² + ω² bern2(α - y/ω)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

theorem measurable_bern2 : Measurable bern2 := by
  unfold bern2
  exact ((measurable_fract.pow_const 2).sub measurable_fract).add_const _

theorem bern2_le (x : ℝ) : bern2 x ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  unfold bern2; nlinarith

theorem le_bern2 (x : ℝ) : -(1 / 12) ≤ bern2 x := by
  unfold bern2; nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

theorem abs_bern2_le (x : ℝ) : |bern2 x| ≤ 1 / 6 :=
  abs_le.2 ⟨by linarith [le_bern2 x], bern2_le x⟩

/-- `bern2` in terms of the distance to the nearest integer. -/
theorem bern2_eq (x : ℝ) : bern2 x = |x - round x| ^ 2 - |x - round x| + 1 / 6 := by
  rw [abs_sub_round_eq_min, bern2]
  rcases min_choice (Int.fract x) (1 - Int.fract x) with h | h <;> rw [h]
  ring

/-- `bern2` is Lipschitz continuous with the constant `1`. -/
theorem abs_bern2_sub_le (x y : ℝ) : |bern2 x - bern2 y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, |x - round x| - |y - round y| ≤ |x - y| := fun x y => by
    have h1 := round_le x (round y)
    have h2 : |x - round y| ≤ |x - y| + |y - round y| := abs_sub_le x y _
    linarith
  have h1 : |(|x - round x| - |y - round y|)| ≤ |x - y| :=
    abs_le.2 ⟨by have := key y x; rw [abs_sub_comm y x] at this; linarith, key x y⟩
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hx0 := abs_nonneg (x - round x)
  have hy0 := abs_nonneg (y - round y)
  have h2 : bern2 x - bern2 y =
      (|x - round x| - |y - round y|) * (|x - round x| + |y - round y| - 1) := by
    rw [bern2_eq, bern2_eq]; ring
  rw [h2, abs_mul]
  have h3 : |(|x - round x| + |y - round y| - 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ |x - y| * 1 := by gcongr
    _ = _ := mul_one _

/-- `bern2(t) - t²` is a minimum of affine functions. -/
lemma bern2_sub_sq_eq_min (t : ℝ) (n : ℤ) : bern2 t - t ^ 2 ≤ n * (n + 1) - (2 * n + 1) * t + 1 / 6
    := by
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  have h2 : (Int.fract t : ℝ) = t - ⌊t⌋ := rfl
  have h3 : (0 : ℝ) ≤ ((n : ℝ) - ⌊t⌋) * ((n : ℝ) - ⌊t⌋ + 1 - 2 * Int.fract t) := by
    rcases lt_trichotomy n ⌊t⌋ with h | h | h
    · have : (n : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
      nlinarith
    · simp [h]
    · have : (⌊t⌋ : ℝ) + 1 ≤ n := by exact_mod_cast h
      nlinarith
  unfold bern2
  rw [h2] at h3 ⊢
  linear_combination h3

/-- `y ↦ -y² + ω² bern2(α - y/ω)` is concave. -/
theorem concaveOn_bern2 (α w : ℝ) (hw : 0 < w) :
    ConcaveOn ℝ univ fun y : ℝ => - y ^ 2 + w ^ 2 * bern2 (α - y / w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have key : ∀ (y : ℝ) (n : ℤ), - y ^ 2 + w ^ 2 * bern2 (α - y / w) ≤
      w ^ 2 * (α ^ 2 + n * (n + 1) - (2 * n + 1) * α + 1 / 6) + y * (w * ((2 * n + 1) - 2 * α)) :=
          by
    intro y n
    have h := bern2_sub_sq_eq_min (α - y / w) n
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg w)
    have e : w ^ 2 * (α - y / w) ^ 2 = (w * α - y) ^ 2 := by field_simp
    have e2 : w ^ 2 * ((2 * n + 1) * (α - y / w)) = w * (2 * n + 1) * (w * α - y) := by field_simp
    nlinarith [h', e, e2]
  set z := a • x + b • y with hz
  have h1 := key x ⌊α - z / w⌋
  have h2 := key y ⌊α - z / w⌋
  have h3 : - z ^ 2 + w ^ 2 * bern2 (α - z / w) =
      w ^ 2 * (α ^ 2 + ⌊α - z / w⌋ * (⌊α - z / w⌋ + 1) - (2 * ⌊α - z / w⌋ + 1) * α + 1 / 6) + z *
          (w * ((2 * ⌊α - z / w⌋ + 1) - 2 * α)) := by
    have h2 : (Int.fract (α - z / w) : ℝ) = α - z / w - ⌊α - z / w⌋ := rfl
    unfold bern2; rw [h2]; generalize (⌊α - z / w⌋ : ℝ) = N; field_simp; ring
  have hz' : z = a * x + b * y := by simp [hz]
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 := mul_le_mul_of_nonneg_left h2 hb
  have : b = 1 - a := by linarith
  subst this
  simp only [smul_eq_mul]
  rw [h3]
  linear_combination h4 + h5 - (w * ((2 * ⌊α - z / w⌋ + 1) - 2 * α)) * hz'

end NextOrder.Dyn

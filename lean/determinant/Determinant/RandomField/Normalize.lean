/-
From the field `X` to the unit field `u = X / |X|`.
-/
module

public import Determinant.Spread
public import Determinant.RandomField.Clip
public import Determinant.RandomField.L2
public import Determinant.RandomField.Mat

/-!
# Normalization of a field that is almost a unit field

`FieldBounds μ X v s t m` collects the uniform estimates for a field `X` with values in `ℝᴺ`; they
imply `Spread μ (X / |X|) v α` if `s`, `t` and `m² N s` are small.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant.Second

/-- Uniform estimates for the field `X`. -/
structure FieldBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (X v : Ω → Vec N)
    (s t m : ℝ) : Prop where
  gram : ∀ a : Vec N, ‖a‖ = 1 → |l2 μ (fun x => ⟪a, X x⟫_ℝ) - 1| ≤ s
  cross : ∀ a b : Vec N, ‖a‖ = 1 → ‖b‖ = 1 → |∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ s
  large : ∀ a : Vec N, ‖a‖ = 1 → l2 μ (fun x => max (|⟪a, X x⟫_ℝ| - m) 0) ≤ t
  quad : ∀ H : Vec N →L[ℝ] Vec N, (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) →
    LinearMap.trace ℝ (Vec N) (H : Vec N →ₗ[ℝ] Vec N) = 0 → ‖H‖ ≤ 1 →
      ∫ x, |⟪clip (X x), H (clip (X x))⟫_ℝ| ∂μ ≤ s * N
  lin : ∀ T : Vec N →L[ℝ] Vec N, ‖T‖ ≤ 1 → ∫ x, |⟪clip (X x), T (v x)⟫_ℝ| ∂μ ≤ s * N
  radius : ∫ x, max (|‖X x‖ ^ 2 - 1| - s) 0 ∂μ ≤ s

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
  {X v : Ω → Vec N} {s t m B : ℝ}

/-- `dir` is measurable. -/
theorem measurable_dir {N : ℕ} : Measurable (dir : Vec N → Vec N) := by
  unfold dir
  fun_prop

/-- `clip` is measurable. -/
theorem measurable_clip {N : ℕ} : Measurable (clip : Vec N → Vec N) := continuous_clip.measurable

/-- The inner product of two vectors of the unit ball. -/
theorem abs_inner_le_one {a u : Vec N} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ ≤ 1) : |⟪a, u⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans (mul_le_one_aux (norm_nonneg _) ha hu)

/-- `(a · dir y) |y| = a · y`. -/
theorem inner_dir_mul_norm (a y : Vec N) : ⟪a, dir y⟫_ℝ * ‖y‖ = ⟪a, y⟫_ℝ := by
  conv_rhs => rw [← smul_dir y, real_inner_smul_right]
  ring

section

variable (hX : Measurable X) (hB : ∀ x, ‖X x‖ ≤ B) (h : FieldBounds μ X v s t m)

omit [MeasurableSpace Ω] in
include hB in
/-- The defect of the length is bounded. -/
theorem abs_defect_le (x : Ω) : |‖X x‖ ^ 2 - 1| ≤ B ^ 2 + 1 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖X x‖]

include hX in
/-- `(a · u)²` is integrable. -/
theorem integrable_sq_inner_dir {a : Vec N} (ha : ‖a‖ = 1) :
    Integrable (fun x => ⟪a, dir (X x)⟫_ℝ ^ 2) μ := by
  have := measurable_dir.comp hX
  simp only [Function.comp_def] at this
  refine integrable_of_bdd (by fun_prop) 1 fun x => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_inner_le_one ha.le (norm_dir_le_one _))

include hX hB

/-- The defect of the length is integrable. -/
theorem integrable_defect : Integrable (fun x => |‖X x‖ ^ 2 - 1|) μ :=
  integrable_of_bdd (by fun_prop) (B ^ 2 + 1) fun x => by
    rw [abs_abs]; exact abs_defect_le hB x

/-- The part of the defect above `s` is integrable. -/
theorem integrable_excess (hs : 0 ≤ s) :
    Integrable (fun x => max (|‖X x‖ ^ 2 - 1| - s) 0) μ :=
  integrable_of_bdd (by fun_prop) (B ^ 2 + 1) fun x => by
    have := abs_defect_le hB x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by positivity)

/-- `(a · X)²` is integrable. -/
theorem integrable_sq_inner {a : Vec N} (ha : ‖a‖ = 1) :
    Integrable (fun x => ⟪a, X x⟫_ℝ ^ 2) μ := by
  refine integrable_of_bdd (by fun_prop) (B ^ 2) fun x => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
  rw [ha, one_mul]; exact hB x

include h

/-- `∫ (a·u)² | |X|² - 1 | ≤ s ∫ (a·u)² + s`. -/
theorem integral_defect_le (hs : 0 ≤ s) {a : Vec N} (ha : ‖a‖ = 1) :
    Integrable (fun x => ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1|) μ ∧
    ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ ≤
      s * ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ∂μ + s := by
  have i1 := integrable_sq_inner_dir (μ := μ) hX ha
  have i2 := integrable_excess (μ := μ) hX hB hs
  have hd := measurable_dir.comp hX
  simp only [Function.comp_def] at hd
  have h1 : ∀ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ≤ 1 := fun x => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_inner_le_one ha.le (norm_dir_le_one _))
  have i3 : Integrable (fun x => ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1|) μ := by
    refine integrable_of_bdd (by fun_prop) (B ^ 2 + 1) fun x => ?_
    rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1 x)).trans (abs_defect_le hB x)
  refine ⟨i3, ?_⟩
  calc ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ
      ≤ ∫ x, (s * ⟪a, dir (X x)⟫_ℝ ^ 2 + max (|‖X x‖ ^ 2 - 1| - s) 0) ∂μ := by
        refine integral_mono i3 ((i1.const_mul s).add i2) fun x => ?_
        have h2 := le_max_left (|‖X x‖ ^ 2 - 1| - s) 0
        have h3 := le_max_right (|‖X x‖ ^ 2 - 1| - s) 0
        have h4 := h1 x
        have h5 := sq_nonneg ⟪a, dir (X x)⟫_ℝ
        dsimp only
        nlinarith
    _ ≤ _ := by
        rw [integral_add (i1.const_mul s) i2, integral_const_mul]
        exact add_le_add le_rfl h.radius

/-- The Gram matrix of `u` in the direction of the unit vector `a`. -/
theorem gram_unit (hs : 0 ≤ s) (hs1 : s ≤ 1 / 10) {a : Vec N} (ha : ‖a‖ = 1) :
    |∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ∂μ - 1| ≤ 6 * s ∧
      ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ ≤ 3 * s := by
  obtain ⟨i3, h1⟩ := integral_defect_le hX hB h hs ha
  have i1 := integrable_sq_inner_dir (μ := μ) hX ha
  have i2 := integrable_sq_inner (μ := μ) hX hB ha
  have h2 : |∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ∂μ - ∫ x, ⟪a, X x⟫_ℝ ^ 2 ∂μ| ≤
      ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ := by
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    congr 1; ext x
    have e : ⟪a, dir (X x)⟫_ℝ ^ 2 - ⟪a, X x⟫_ℝ ^ 2 =
        -(⟪a, dir (X x)⟫_ℝ ^ 2 * (‖X x‖ ^ 2 - 1)) := by
      rw [← inner_dir_mul_norm a (X x)]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h3 := h.gram a ha
  rw [← sq_l2 μ fun x => ⟪a, X x⟫_ℝ] at h2
  set A := ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ∂μ
  set D := ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ
  set b := l2 μ fun x => ⟪a, X x⟫_ℝ
  rw [abs_le] at h2 h3
  have h4 : b ^ 2 ≤ 1 + 3 * s := by nlinarith
  have h5 : 1 - 3 * s ≤ b ^ 2 := by nlinarith
  have h6 : A ≤ 2 := by nlinarith
  have h7 : D ≤ 3 * s := by nlinarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, h7⟩

/-- `u` is almost orthogonal to `v`. -/
theorem cross_unit (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hv2 : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2)
    (hs : 0 ≤ s) (hs1 : s ≤ 1 / 10) {a b : Vec N} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |∫ x, ⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ 4 * s := by
  have hd := measurable_dir.comp hX
  simp only [Function.comp_def] at hd
  have i1 := integrable_sq_inner_dir (μ := μ) hX ha
  have i2 := integrable_excess (μ := μ) hX hB hs
  have b1 : ∀ x, |⟪a, dir (X x)⟫_ℝ| ≤ 1 := fun x => abs_inner_le_one ha.le (norm_dir_le_one _)
  have b2 : ∀ x, |⟪b, v x⟫_ℝ| ≤ 1 := fun x => abs_inner_le_one hb.le (hv1 x)
  have b3 : ∀ x, |⟪a, X x⟫_ℝ| ≤ B := fun x => (abs_real_inner_le_norm _ _).trans (by
    rw [ha, one_mul]; exact hB x)
  have i3 : Integrable (fun x => ⟪b, v x⟫_ℝ ^ 2) μ :=
    integrable_of_bdd (by fun_prop) 1 fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b2 x)
  have i4 : Integrable (fun x => ⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ) μ :=
    integrable_of_bdd (by fun_prop) 1 fun x => by
      rw [abs_mul]; exact mul_le_one_aux (abs_nonneg _) (b1 x) (b2 x)
  have i5 : Integrable (fun x => ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ) μ :=
    integrable_of_bdd (by fun_prop) (B * 1) fun x => by
      rw [abs_mul]
      exact mul_le_mul (b3 x) (b2 x) (abs_nonneg _) ((abs_nonneg _).trans (b3 x))
  have key : |∫ x, ⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ - ∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤
      3 * s := by
    rw [← integral_sub i4 i5]
    calc |∫ x, (⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ - ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ) ∂μ|
        ≤ ∫ x, |⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ - ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (s / 2 * ⟪a, dir (X x)⟫_ℝ ^ 2 + s / 2 * ⟪b, v x⟫_ℝ ^ 2 +
            max (|‖X x‖ ^ 2 - 1| - s) 0) ∂μ := by
          refine integral_mono (i4.sub i5).abs
            (((i1.const_mul _).add (i3.const_mul _)).add i2) fun x => ?_
          have h1 : ⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ - ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ =
              ⟪a, dir (X x)⟫_ℝ * ⟪b, v x⟫_ℝ * (1 - ‖X x‖) := by
            rw [← inner_dir_mul_norm a (X x)]; ring
          have h2 : |1 - ‖X x‖| ≤ |‖X x‖ ^ 2 - 1| := by
            have h3 : ‖X x‖ ^ 2 - 1 = -((1 - ‖X x‖) * (1 + ‖X x‖)) := by ring
            rw [h3, abs_neg, abs_mul]
            exact le_mul_of_one_le_right (abs_nonneg _)
              ((by linarith [norm_nonneg (X x)] : 1 ≤ 1 + ‖X x‖).trans (le_abs_self _))
          have h4 := le_max_left (|‖X x‖ ^ 2 - 1| - s) 0
          have h5 := le_max_right (|‖X x‖ ^ 2 - 1| - s) 0
          have h6 := b1 x
          have h7 := b2 x
          dsimp only
          rw [h1, abs_mul, abs_mul, ← sq_abs ⟪a, dir (X x)⟫_ℝ, ← sq_abs ⟪b, v x⟫_ℝ]
          set p := |⟪a, dir (X x)⟫_ℝ|
          set q := |⟪b, v x⟫_ℝ|
          set e := max (|‖X x‖ ^ 2 - 1| - s) 0
          have hp0 : 0 ≤ p := abs_nonneg _
          have hq0 : 0 ≤ q := abs_nonneg _
          have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
          have hpq : p * q ≤ 1 := mul_le_one_aux hp0 h6 h7
          have h8 : |1 - ‖X x‖| ≤ s + e := by linarith
          calc p * q * |1 - ‖X x‖| ≤ p * q * (s + e) := by gcongr
            _ ≤ _ := by nlinarith [mul_nonneg hs (sq_nonneg (p - q)),
                mul_nonneg h5 (sub_nonneg.2 hpq)]
      _ ≤ 3 * s := by
          have h9 : Integrable (fun x => s / 2 * ⟪a, dir (X x)⟫_ℝ ^ 2 +
            s / 2 * ⟪b, v x⟫_ℝ ^ 2) μ := (i1.const_mul _).add (i3.const_mul _)
          rw [integral_add h9 i2, integral_add (i1.const_mul _) (i3.const_mul _),
            integral_const_mul, integral_const_mul]
          have h10 := hv2 b
          rw [hb] at h10
          have h11 := (abs_le.1 (gram_unit hX hB h hs hs1 ha).1).2
          have h12 := h.radius
          nlinarith
  have h1 := h.cross a b ha hb
  rw [abs_le] at key h1 ⊢
  constructor <;> linarith

/-- Averages with the weight `(a · u)²`. -/
theorem weight_unit (hN : 0 < N) (hμ : μ.real Set.univ = N) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 10)
    (hm : 0 ≤ m) {a : Vec N}
    (ha : ‖a‖ = 1) {q q' : Ω → ℝ} (hq : Measurable q) (hq' : Integrable q' μ)
    (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1) (hqq : ∀ x, q x ≤ q' x + |‖X x‖ ^ 2 - 1|)
    (hq2 : ∫ x, q' x ∂μ ≤ s * N) :
    ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * q x ∂μ ≤ 4 * t ^ 2 + 3 * s + 3 * (4 * m ^ 2 * N) * s := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd := measurable_dir.comp hX
  simp only [Function.comp_def] at hd
  have i0 := (integral_defect_le hX hB h hs ha).1
  have i2 := integrable_excess (μ := μ) hX hB hs
  have i3 := integrable_defect (μ := μ) hX hB
  have iq : Integrable q μ := integrable_of_bdd hq 1 fun x => by
    rw [abs_of_nonneg (h0 x)]; exact h1 x
  have b1 : ∀ x, ⟪a, dir (X x)⟫_ℝ ^ 2 ≤ 1 := fun x => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_inner_le_one ha.le (norm_dir_le_one _))
  have b3 : ∀ x, |⟪a, X x⟫_ℝ| ≤ B := fun x => (abs_real_inner_le_norm _ _).trans (by
    rw [ha, one_mul]; exact hB x)
  have i4 : Integrable (fun x => max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2) μ :=
    integrable_of_bdd (by fun_prop) (B ^ 2) fun x => by
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (b3 x)
      rw [abs_pow, abs_of_nonneg (le_max_right _ _)]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hB0) 2
      linarith [b3 x]
  have i5 : Integrable (fun x => ⟪a, dir (X x)⟫_ℝ ^ 2 * q x) μ :=
    integrable_of_bdd (by fun_prop) 1 fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (h0 x)]
      exact mul_le_one_aux (sq_nonneg _) (b1 x) (h1 x)
  have hqi : ∫ x, q x ∂μ ≤ 3 * s * N := by
    have e1 : ∫ x, |‖X x‖ ^ 2 - 1| ∂μ ≤ s * N + s := by
      calc ∫ x, |‖X x‖ ^ 2 - 1| ∂μ ≤ ∫ x, (s + max (|‖X x‖ ^ 2 - 1| - s) 0) ∂μ := by
            refine integral_mono i3 ((integrable_const _).add i2) fun x => ?_
            have := le_max_left (|‖X x‖ ^ 2 - 1| - s) 0
            dsimp only
            linarith
        _ ≤ s * N + s := by
            rw [integral_add (integrable_const _) i2, integral_const, hμ, smul_eq_mul,
              mul_comm (N : ℝ)]
            exact add_le_add le_rfl h.radius
    calc ∫ x, q x ∂μ ≤ ∫ x, (q' x + |‖X x‖ ^ 2 - 1|) ∂μ := integral_mono iq (hq'.add i3) hqq
      _ = ∫ x, q' x ∂μ + ∫ x, |‖X x‖ ^ 2 - 1| ∂μ := integral_add hq' i3
      _ ≤ 3 * s * N := by nlinarith
  have hpt : ∀ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * q x ≤ 4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2 +
      ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| + 4 * m ^ 2 * q x := fun x => by
    have e1 : ⟪a, dir (X x)⟫_ℝ ^ 2 * ‖X x‖ ^ 2 = |⟪a, X x⟫_ℝ| ^ 2 := by
      rw [← mul_pow, inner_dir_mul_norm, sq_abs]
    have e2 : ⟪a, dir (X x)⟫_ℝ ^ 2 ≤ |⟪a, X x⟫_ℝ| ^ 2 +
        ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| := by
      rw [← e1, ← mul_add]
      refine le_mul_of_one_le_right (sq_nonneg _) ?_
      linarith [neg_abs_le (‖X x‖ ^ 2 - 1)]
    have e3 : |⟪a, X x⟫_ℝ| ^ 2 ≤ 4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2 + 4 * m ^ 2 := by
      set y := |⟪a, X x⟫_ℝ|
      have hy : 0 ≤ y := abs_nonneg _
      rcases le_total y m with hym | hym
      · rw [max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg (y - 2 * m)]
    have h0' := h0 x
    have h1' := h1 x
    have e4 : 0 ≤ ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| :=
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have e5 : 0 ≤ 4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2 := by positivity
    set f := ⟪a, dir (X x)⟫_ℝ ^ 2
    set g := f * |‖X x‖ ^ 2 - 1|
    set p := 4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2
    have e6 : f * q x ≤ (p + g + 4 * m ^ 2) * q x :=
      mul_le_mul_of_nonneg_right (by linarith) h0'
    nlinarith [mul_nonneg (add_nonneg e5 e4) (sub_nonneg.2 h1')]
  have i6 : Integrable (fun x => 4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2 +
      ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1|) μ := (i4.const_mul 4).add i0
  calc ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * q x ∂μ
      ≤ ∫ x, (4 * max (|⟪a, X x⟫_ℝ| - m) 0 ^ 2 +
        ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| + 4 * m ^ 2 * q x) ∂μ :=
        integral_mono i5 (i6.add (iq.const_mul _)) hpt
    _ = 4 * (l2 μ fun x => max (|⟪a, X x⟫_ℝ| - m) 0) ^ 2 +
        ∫ x, ⟪a, dir (X x)⟫_ℝ ^ 2 * |‖X x‖ ^ 2 - 1| ∂μ + 4 * m ^ 2 * ∫ x, q x ∂μ := by
        rw [integral_add i6 (iq.const_mul _), integral_add (i4.const_mul 4) i0,
          integral_const_mul, integral_const_mul, sq_l2]
    _ ≤ 4 * t ^ 2 + 3 * s + 4 * m ^ 2 * (3 * s * N) := by
        have e7 := h.large a ha
        have e8 := (gram_unit hX hB h hs hs1 ha).2
        have e9 := pow_le_pow_left₀ l2_nonneg e7 2
        gcongr
    _ = _ := by ring

end

/-- Every vector is a multiple of a unit vector. -/
theorem exists_unit (hN : 0 < N) (a : Vec N) : ∃ e : Vec N, ‖e‖ = 1 ∧ a = ‖a‖ • e := by
  by_cases ha : a = 0
  · exact ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp, by simp [ha]⟩
  · exact ⟨dir a, by rw [dir, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)], (smul_dir a).symm⟩

/-- A matrix divided by its norm has norm at most one. -/
theorem norm_dir_opNorm_le (H : Vec N →L[ℝ] Vec N) : ‖‖H‖⁻¹ • H‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

/-- A matrix is its norm times the normalized matrix. -/
theorem norm_smul_dir_op (H : Vec N →L[ℝ] Vec N) : ‖H‖ • ‖H‖⁻¹ • H = H := by
  by_cases h : H = 0
  · refine ContinuousLinearMap.ext fun x => ?_
    change ‖H‖ • ‖H‖⁻¹ • H x = H x
    have h0 : H x = 0 := by rw [h]; rfl
    rw [h0, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- **The normalized field is spread out.** -/
theorem spread_of_fieldBounds {α : ℝ} (hX : Measurable X) (hB : ∀ x, ‖X x‖ ≤ B)
    (h : FieldBounds μ X v s t m) (hN : 0 < N) (hμ : μ.real Set.univ = N)
    (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hv2 : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2)
    (hs : 0 ≤ s) (hs1 : s ≤ 1 / 10) (hm : 0 ≤ m) (h6 : 6 * s ≤ α)
    (hα : 4 * t ^ 2 + 3 * s + 3 * (4 * m ^ 2 * N) * s ≤ α) :
    Spread μ (fun x => dir (X x)) v α := by
  have hd := measurable_dir.comp hX
  have hc := measurable_clip.comp hX
  simp only [Function.comp_def] at hd hc
  refine ⟨fun a => ?_, fun a b => ?_, fun a H hH htr => ?_, fun a T => ?_⟩
  · obtain ⟨e, he, hae⟩ := exists_unit hN a
    have h1 := (gram_unit hX hB h hs hs1 he).1
    set r := ‖a‖
    rw [hae]
    simp only [real_inner_smul_left, mul_pow, integral_const_mul]
    rw [← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans h6) (sq_nonneg r)
  · obtain ⟨e, he, hae⟩ := exists_unit hN a
    obtain ⟨e', he', hbe⟩ := exists_unit hN b
    have h1 := cross_unit hX hB h hv hv1 hv2 hs hs1 he he'
    set r := ‖a‖
    set r' := ‖b‖
    have hr : 0 ≤ r * r' := by positivity
    rw [hae, hbe]
    have h2 : ∀ x, ⟪r • e, dir (X x)⟫_ℝ * ⟪r' • e', v x⟫_ℝ =
        r * r' * (⟪e, dir (X x)⟫_ℝ * ⟪e', v x⟫_ℝ) := fun x => by
      rw [real_inner_smul_left, real_inner_smul_left]; ring
    simp only [h2, integral_const_mul]
    rw [abs_mul, abs_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) hr
  · obtain ⟨e, he, hae⟩ := exists_unit hN a
    set H' := ‖H‖⁻¹ • H with hH'
    have hH1 : ‖H'‖ ≤ 1 := norm_dir_opNorm_le H
    have hsym : ∀ x y, ⟪H' x, y⟫_ℝ = ⟪x, H' y⟫_ℝ := fun x y => by
      change ⟪‖H‖⁻¹ • H x, y⟫_ℝ = ⟪x, ‖H‖⁻¹ • H y⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right, hH]
    have htr' : LinearMap.trace ℝ (Vec N) (H' : Vec N →ₗ[ℝ] Vec N) = 0 := by
      have : (H' : Vec N →ₗ[ℝ] Vec N) = ‖H‖⁻¹ • (H : Vec N →ₗ[ℝ] Vec N) := rfl
      rw [this, map_smul, htr, smul_zero]
    have h1 := weight_unit hX hB h hN hμ hs hs1 hm he
      (q := fun x => |⟪dir (X x), H' (dir (X x))⟫_ℝ|)
      (q' := fun x => |⟪clip (X x), H' (clip (X x))⟫_ℝ|) (by fun_prop)
      (integrable_of_bdd (by fun_prop) 1 fun x => by
        rw [abs_abs]
        exact abs_inner_le_one (norm_clip_le_one _) ((H'.le_of_opNorm_le hH1 _).trans (by
          rw [one_mul]; exact norm_clip_le_one _)))
      (fun x => abs_nonneg _)
      (fun x => abs_inner_le_one (norm_dir_le_one _) ((H'.le_of_opNorm_le hH1 _).trans (by
          rw [one_mul]; exact norm_dir_le_one _)))
      (fun x => abs_inner_dir_le H' hH1 (X x)) (h.quad H' hsym htr' hH1)
    set r := ‖a‖
    have hr : 0 ≤ ‖H‖ * r ^ 2 := by positivity
    have h2 : ∀ x, ⟪r • e, dir (X x)⟫_ℝ ^ 2 * |⟪dir (X x), H (dir (X x))⟫_ℝ| =
        ‖H‖ * r ^ 2 * (⟪e, dir (X x)⟫_ℝ ^ 2 * |⟪dir (X x), H' (dir (X x))⟫_ℝ|) := fun x => by
      have h3 : H (dir (X x)) = ‖H‖ • H' (dir (X x)) :=
        congrArg (fun F : Vec N →L[ℝ] Vec N => F (dir (X x))) (norm_smul_dir_op H).symm
      rw [h3, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _)]
      ring
    rw [hae]
    simp only [h2, integral_const_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans hα) hr
  · obtain ⟨e, he, hae⟩ := exists_unit hN a
    set H' := ‖T‖⁻¹ • T with hH'
    have hH1 : ‖H'‖ ≤ 1 := norm_dir_opNorm_le T
    have hTv : ∀ x, ‖H' (v x)‖ ≤ 1 := fun x => (H'.le_of_opNorm_le hH1 _).trans (by
          rw [one_mul]; exact hv1 x)
    have h1 := weight_unit hX hB h hN hμ hs hs1 hm he
      (q := fun x => |⟪dir (X x), H' (v x)⟫_ℝ|)
      (q' := fun x => |⟪clip (X x), H' (v x)⟫_ℝ|) (by fun_prop)
      (integrable_of_bdd (by fun_prop) 1 fun x => by
        rw [abs_abs]
        exact abs_inner_le_one (norm_clip_le_one _) (hTv x))
      (fun x => abs_nonneg _)
      (fun x => abs_inner_le_one (norm_dir_le_one _) (hTv x))
      (fun x => abs_inner_dir_le' (hTv x) (X x)) (h.lin H' hH1)
    set r := ‖a‖
    have hr : 0 ≤ ‖T‖ * r ^ 2 := by positivity
    have h2 : ∀ x, ⟪r • e, dir (X x)⟫_ℝ ^ 2 * |⟪dir (X x), T (v x)⟫_ℝ| =
        ‖T‖ * r ^ 2 * (⟪e, dir (X x)⟫_ℝ ^ 2 * |⟪dir (X x), H' (v x)⟫_ℝ|) := fun x => by
      have h3 : T (v x) = ‖T‖ • H' (v x) :=
        congrArg (fun F : Vec N →L[ℝ] Vec N => F (v x)) (norm_smul_dir_op T).symm
      rw [h3, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _)]
      ring
    rw [hae]
    simp only [h2, integral_const_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans hα) hr

end Determinant.Second

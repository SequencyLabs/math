import Results.Exchange.SlabSize.Geometry
import Results.Exchange.Imports

/-! Bounds for slab integrals through measurable majorants (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ} {C : Fin n → E3} {a : ℝ} {p q : Fin n}

/-- `g² ω` has on the slab a measurable majorant with integral at most `B`. -/
def Maj (C : Fin n → E3) (a : ℝ) (p q : Fin n) (g : Pos n → ℝ) (B : ℝ≥0∞) : Prop :=
  ∃ M : Pos n → ℝ≥0∞, Measurable M ∧
    (∀ x, |slab C a p q x| ≤ 2 → ENNReal.ofReal (g x ^ 2 * omg C p q x) ≤ M x) ∧
    ∫⁻ x, M x ≤ B

/-- A majorant bounds the slab norm. -/
theorem Maj.Nsl_le {g : Pos n → ℝ} {B : ℝ≥0∞} (h : Maj C a p q g B) (T : Set (Pos n)) :
    Nsl C a p q g T ≤ B := by
  obtain ⟨M, mM, h1, h2⟩ := h
  exact (Slab.Nsl_le mM fun x _ hs => h1 x hs).trans h2

/-- The bound of a majorant may be enlarged. -/
theorem Maj.mono {g : Pos n → ℝ} {B B' : ℝ≥0∞} (h : Maj C a p q g B) (hB : B ≤ B') :
    Maj C a p q g B' := by
  obtain ⟨M, mM, h1, h2⟩ := h
  exact ⟨M, mM, h1, h2.trans hB⟩

/-- The weight `ω` is nonnegative. -/
theorem omg_nonneg (x : Pos n) : 0 ≤ omg C p q x := (Real.exp_pos _).le

/-- A constant factor. -/
theorem Maj.const_mul {g : Pos n → ℝ} {B : ℝ≥0∞} (h : Maj C a p q g B) (c : ℝ) :
    Maj C a p q (fun x => c * g x) (ENNReal.ofReal (c ^ 2) * B) := by
  obtain ⟨M, mM, h1, h2⟩ := h
  refine ⟨fun x => ENNReal.ofReal (c ^ 2) * M x, mM.const_mul _, fun x hs => ?_, ?_⟩
  · rw [mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg c)]
    exact mul_le_mul_right (h1 x hs) _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right h2 _

/-- A finite sum. -/
theorem Maj.sum {ι : Type*} (s : Finset ι) {g : ι → Pos n → ℝ} {B : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, Maj C a p q (g i) (B i)) :
    Maj C a p q (fun x => ∑ i ∈ s, g i x) (s.card * ∑ i ∈ s, B i) := by
  choose! M mM h1 h2 using h
  refine ⟨fun x => s.card * ∑ i ∈ s, M i x,
    (Finset.measurable_sum s mM).const_mul _, fun x hs => ?_, ?_⟩
  · have e : (∑ i ∈ s, g i x) ^ 2 * omg C p q x
        ≤ s.card * ∑ i ∈ s, g i x ^ 2 * omg C p q x := by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq (omg_nonneg x)
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (omg_nonneg x)]
    exact mul_le_mul_right (Finset.sum_le_sum fun i hi => h1 i hi x hs) _
  · rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum s mM]
    exact mul_le_mul_right (Finset.sum_le_sum h2) _

/-- A sum of two. -/
theorem Maj.add {g₁ g₂ : Pos n → ℝ} {B₁ B₂ : ℝ≥0∞} (h : Maj C a p q g₁ B₁)
    (h' : Maj C a p q g₂ B₂) : Maj C a p q (fun x => g₁ x + g₂ x) (2 * (B₁ + B₂)) := by
  obtain ⟨M, mM, h1, h2⟩ := h
  obtain ⟨M', mM', h1', h2'⟩ := h'
  refine ⟨fun x => 2 * (M x + M' x), (mM.add mM').const_mul _, fun x hs => ?_, ?_⟩
  · have e : (g₁ x + g₂ x) ^ 2 * omg C p q x
        ≤ 2 * (g₁ x ^ 2 * omg C p q x + g₂ x ^ 2 * omg C p q x) := by
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right add_sq_le (omg_nonneg x)
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (omg_nonneg x))
        (mul_nonneg (sq_nonneg _) (omg_nonneg x))]
    exact mul_le_mul_right (add_le_add (h1 x hs) (h1' x hs)) _
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left mM]
    exact mul_le_mul_right (add_le_add h2 h2') _

/-- The roles of `p` and `q` can be exchanged. -/
theorem slab_swap (x : Pos n) : slab C a q p x = slab C a p q x := by
  unfold slab ax
  rw [← neg_sub (x q) (x p), ← neg_sub (C q) (C p), smul_neg, inner_neg_neg]

/-- The weight `ω` is symmetric in `p`, `q`. -/
theorem omg_swap (x : Pos n) : omg C q p x = omg C p q x := by
  unfold omg
  congr 1
  ring

/-- A majorant for `(q, p)` is one for `(p, q)`. -/
theorem Maj.swap {g : Pos n → ℝ} {B : ℝ≥0∞} (h : Maj C a q p g B) : Maj C a p q g B := by
  obtain ⟨M, mM, h1, h2⟩ := h
  refine ⟨M, mM, fun x hs => ?_, h2⟩
  have := h1 x (by rwa [slab_swap])
  rwa [omg_swap] at this

end Slab
end Results.Exchange

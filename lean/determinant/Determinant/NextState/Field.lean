/-
The field that leads from orthonormal functions back to a state, and its Gram form.
-/
module

public import Determinant.Angle
public import Determinant.Join
public import Determinant.TwoPoint

/-!
# The new field

`nextF ρ S e k Y = (cut ρ S e k, sin t Y)` with `t = mixAngle N e k` has the length `√ρ` and a Gram
form at most one, if `Y` has the length `√ρ` and a Gram form at most `1/16`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- `Y` is a measurable field of length `√ρ` with a Gram form at most `1/16`. -/
structure IsAux (ρ : Rd d → ℝ) (Y : Rd d → Vec n) : Prop where
  measurable : Measurable Y
  norm_eq : ∀ x, ‖Y x‖ = √(ρ x)
  gram : ∀ c : Vec n, ∫ x, ⟪c, Y x⟫_ℝ ^ 2 ≤ 1 / 16 * ‖c‖ ^ 2

/-- `sin² t` for the angle `t = mixAngle N e k`. -/
def sinSq (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : ℝ := Real.sin (mixAngle N e k x) ^ 2

/-- The size of the error, `|e| + k + N^(-2/3)`. -/
def rad (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : ℝ := |e x| + (k x + (N : ℝ) ^ (-(2 : ℝ) / 3))

/-- The field `sin t Y`. -/
def sinF (N : ℕ) (e k : Rd d → ℝ) (Y : Rd d → Vec n) (x : Rd d) : Vec n :=
  Real.sin (mixAngle N e k x) • Y x

/-- The new field `(cut ρ S e k, sin t Y)`. -/
def nextF (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (Y : Rd d → Vec n) :
    Rd d → Vec (N + n) := joinF (cut ρ S e k) (sinF N e k Y)

/-- `sin² t` is not negative. -/
theorem sinSq_nonneg (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : 0 ≤ sinSq N e k x := sq_nonneg _

/-- `sin² t` is at most one. -/
theorem sinSq_le_one (N : ℕ) (e k : Rd d → ℝ) (x : Rd d) : sinSq N e k x ≤ 1 :=
  Real.sin_sq_le_one _

/-- The length of `sin t Y`. -/
theorem norm_sinF_sq (N : ℕ) (e k : Rd d → ℝ) (Y : Rd d → Vec n) (x : Rd d) :
    ‖sinF N e k Y x‖ ^ 2 = sinSq N e k x * ‖Y x‖ ^ 2 := by
  rw [sinF, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sinSq]

/-! ## Size of the angle -/

section Size

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}

/-- The second argument of the angle is not negative. -/
theorem IsRound.arg_nonneg (h : IsRound A N ρ G X S e k) (x : Rd d) :
    0 ≤ k x + (N : ℝ) ^ (-(2 : ℝ) / 3) := add_nonneg (h.k_nonneg x) (by positivity)

/-- The size of the error is not negative. -/
theorem IsRound.rad_nonneg (h : IsRound A N ρ G X S e k) (x : Rd d) : 0 ≤ rad N e k x :=
  add_nonneg (abs_nonneg _) (h.arg_nonneg x)

/-- `sin² t ≤ 16 r` with `r = rad N e k`. -/
theorem IsRound.sinSq_le (h : IsRound A N ρ G X S e k) (x : Rd d) :
    sinSq N e k x ≤ 16 * rad N e k x := sin_ang_sq_le (e x) (h.arg_nonneg x)

/-- The weight `e + sin² t` is not negative. -/
theorem IsRound.weight_nonneg (h : IsRound A N ρ G X S e k) (x : Rd d) : 0 ≤ weight N e k x :=
  Determinant.weight_nonneg (h.e_ge x) (h.arg_nonneg x)

/-- `e + sin² t ≤ 17 r` with `r = rad N e k`. -/
theorem IsRound.weight_le_rad (h : IsRound A N ρ G X S e k) (x : Rd d) :
    weight N e k x ≤ 17 * rad N e k x := Determinant.weight_le (h.arg_nonneg x)

/-- `sin² t ≥ 2 N^(-2/3)`. -/
theorem IsRound.two_mul_le_sinSq (h : IsRound A N ρ G X S e k)
    (hN : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2) (x : Rd d) :
    2 * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ sinSq N e k x := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
  rcases ang_eq_or_le (e x) (h.arg_nonneg x) with h1 | h1
  · rw [sinSq, mixAngle, h1, Real.sin_pi_div_two]
    linarith
  · refine le_trans ?_ h1
    linarith [abs_nonneg (e x), h.k_nonneg x]

/-- The angle is measurable. -/
theorem IsRound.measurable_mixAngle (h : IsRound A N ρ G X S e k) :
    Measurable (mixAngle N e k) :=
  measurable_ang h.measurable_e (h.measurable_k.add_const _)

/-- `sin² t` is measurable. -/
theorem IsRound.measurable_sinSq (h : IsRound A N ρ G X S e k) : Measurable (sinSq N e k) :=
  (Real.measurable_sin.comp h.measurable_mixAngle).pow_const 2

/-- The weight is measurable. -/
theorem IsRound.measurable_weight (h : IsRound A N ρ G X S e k) : Measurable (weight N e k) :=
  h.measurable_e.add h.measurable_sinSq

/-- The size of the error is measurable. -/
theorem IsRound.measurable_rad (h : IsRound A N ρ G X S e k) : Measurable (rad N e k) :=
  h.measurable_e.norm.add (h.measurable_k.add_const _)

/-- The direction `S / |S|` is measurable. -/
theorem IsRound.measurable_dir (h : IsRound A N ρ G X S e k) : Measurable (dir S) :=
  h.measurable.norm.inv.smul h.measurable

/-- The length of `S / |S|` is at most one. -/
theorem norm_dir_le (S : Rd d → Vec N) (x : Rd d) : ‖dir S x‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

end Size

/-! ## The field -/

section Field

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}
  {Y : Rd d → Vec n}

/-- The field `sin t Y` is measurable. -/
theorem IsRound.measurable_sinF (h : IsRound A N ρ G X S e k) (hY : IsAux ρ Y) :
    Measurable (sinF N e k Y) :=
  (Real.measurable_sin.comp h.measurable_mixAngle).smul hY.measurable

/-- The new field is measurable. -/
theorem IsRound.measurable_nextF (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) : Measurable (nextF ρ S e k Y) :=
  measurable_joinF (h.measurable_cut hD) (h.measurable_sinF hY)

/-- `|Y|² = ρ`. -/
theorem IsAux.norm_sq (hY : IsAux ρ Y) (hD : IsData N ρ G) (x : Rd d) : ‖Y x‖ ^ 2 = ρ x := by
  rw [hY.norm_eq, Real.sq_sqrt (hD.admissible.nonneg x)]

/-- `|cut|² = ρ cos² t`. -/
theorem IsRound.norm_cut_sq (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    ‖cut ρ S e k x‖ ^ 2 = ρ x * (1 - sinSq N e k x) := by
  rw [h.norm_cut hD, mul_pow, Real.sq_sqrt (hD.admissible.nonneg x), Real.cos_sq', sinSq]

/-- `|cut|² ≤ ρ`. -/
theorem IsRound.norm_cut_sq_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (x : Rd d) :
    ‖cut ρ S e k x‖ ^ 2 ≤ ρ x := by
  rw [h.norm_cut_sq hD]
  nlinarith [hD.admissible.nonneg x, sinSq_nonneg N e k x]

/-- The new field has the length `√ρ`. -/
theorem IsRound.norm_nextF_sq (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (x : Rd d) : ‖nextF ρ S e k Y x‖ ^ 2 = ρ x := by
  rw [nextF, norm_joinF_sq, h.norm_cut_sq hD, norm_sinF_sq, hY.norm_sq hD]
  ring

/-- The length of the new field, without squares. -/
theorem IsRound.norm_nextF (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (x : Rd d) : ‖nextF ρ S e k Y x‖ = √(ρ x) := by
  rw [← h.norm_nextF_sq hD hY x, Real.sqrt_sq (norm_nonneg _)]

/-- The auxiliary field is in `L²`. -/
theorem IsAux.memLp (hY : IsAux ρ Y) (hD : IsData N ρ G) : MemLp Y 2 volume :=
  memLp_of_norm_sq_le hD.admissible hY.measurable zero_le_one fun x => by
    rw [hY.norm_sq hD, one_mul]

/-- The cut field is in `L²`. -/
theorem IsRound.memLp_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    MemLp (cut ρ S e k) 2 volume :=
  memLp_of_norm_sq_le hD.admissible (h.measurable_cut hD) zero_le_one fun x => by
    rw [one_mul]
    exact h.norm_cut_sq_le hD x

/-- The field `sin t Y` is in `L²`. -/
theorem IsRound.memLp_sinF (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) : MemLp (sinF N e k Y) 2 volume :=
  memLp_of_norm_sq_le hD.admissible (h.measurable_sinF hY) zero_le_one fun x => by
    rw [norm_sinF_sq, hY.norm_sq hD]
    exact mul_le_mul_of_nonneg_right (sinSq_le_one N e k x) (hD.admissible.nonneg x)

/-- The new field is in `L²`. -/
theorem IsRound.memLp_nextF (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) : MemLp (nextF ρ S e k Y) 2 volume :=
  memLp_joinF (h.memLp_cut hD) (h.memLp_sinF hD hY)

/-- The cut field is `c S` with a factor `c`. -/
theorem cut_eq (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (x : Rd d) :
    cut ρ S e k x = (√(ρ x) * Real.cos (mixAngle N e k x) / ‖S x‖) • S x := by
  rw [cut, dir, smul_smul, div_eq_mul_inv]

/-- **The Gram form of the new field is at most one.** -/
theorem IsRound.gram_nextF_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (w : Vec (N + n)) :
    ∫ x, ⟪w, nextF ρ S e k Y x⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_joinV w
  have hp (x : Rd d) : ⟪joinV a b, nextF ρ S e k Y x⟫_ℝ ^ 2 ≤
      ⟪a, S x⟫_ℝ ^ 2 + ⟪b, Y x⟫_ℝ ^ 2 / (1 / 16) := by
    rw [nextF, inner_joinV_joinF, cut_eq, sinF, real_inner_smul_right, real_inner_smul_right]
    refine mix_sq_le (by norm_num) (by norm_num) (cutFac_sq_add_le (h.arg_nonneg x) ?_) _ _
    rw [h.norm_sq, Real.sq_sqrt (hD.admissible.nonneg x)]
  have hS := integrable_inner_sq h.memLp a
  have hYi := (integrable_inner_sq (hY.memLp hD) b).div_const (1 / 16)
  have h1 : ∫ x, ⟪a, S x⟫_ℝ ^ 2 = ‖a‖ ^ 2 := by
    have h2 := h.gram a a
    rw [real_inner_self_eq_norm_sq] at h2
    simpa only [sq] using h2
  calc ∫ x, ⟪joinV a b, nextF ρ S e k Y x⟫_ℝ ^ 2
      ≤ ∫ x, (⟪a, S x⟫_ℝ ^ 2 + ⟪b, Y x⟫_ℝ ^ 2 / (1 / 16)) :=
        integral_mono (integrable_inner_sq (h.memLp_nextF hD hY) _) (hS.add hYi) hp
    _ = ‖a‖ ^ 2 + (∫ x, ⟪b, Y x⟫_ℝ ^ 2) / (1 / 16) := by
        rw [integral_add hS hYi, h1, integral_div]
    _ ≤ ‖joinV a b‖ ^ 2 := by
        rw [norm_joinV_sq]
        linarith [hY.gram b]

/-- The Gram form of the cut field is at most one. -/
theorem IsRound.gram_cut_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hY : IsAux ρ Y) (a : Vec N) : ∫ x, ⟪a, cut ρ S e k x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 := by
  have h1 := h.gram_nextF_le hD hY (joinV a 0)
  simp only [nextF, inner_joinV_joinF, inner_zero_left, add_zero, norm_joinV_sq, norm_zero,
    zero_pow two_ne_zero] at h1
  exact h1

/-- The energy of the new field. -/
theorem energy_nextF (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (Y : Rd d → Vec n) :
    energy (nextF ρ S e k Y) =
      energy (cut ρ S e k) + energy (fun x => Real.sin (mixAngle N e k x) • Y x) :=
  energy_joinF _ _

end Field

end Determinant

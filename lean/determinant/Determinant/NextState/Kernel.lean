/-
A pointwise bound of the kernel in the potential energy of the slack.
-/
module

public import Determinant.NextState.Pointwise

/-!
# The kernel of the slack

Let `U = cut ρ S e k`, `v = dir S`, `w = weight N e k`, `θ = ρ^(2/d)`.  For every threshold
`b ∈ (0, 1/32]` the kernel `θ(x) ρ(y) w(y) ⟪U x, v y⟫²` is at most the sum of four terms:

* `kerBad`: the points `y` where the error is larger than `b`;
* `kerNear`: `θ(x) ≤ 2 θ(y)`;
* `kerFar` and `kerAux`: `θ(x) > 2 θ(y)`; this is the coupling of points with different densities
  for the new field, and a remainder from the auxiliary field.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d N n : ℕ}

/-- The part with a large error. -/
def kerBad (N : ℕ) (ρ : Rd d → ℝ) (e k : Rd d → ℝ) (b : ℝ) (x y : Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (17 / b ^ 11) * (ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ρ x) *
    ENNReal.ofReal (ρ y * rad N e k y ^ 12))

/-- The part of points with similar densities. -/
def kerNear (ρ : Rd d → ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ) (x y : Rd d) : ℝ≥0∞ :=
  34 * (ENNReal.ofReal (ρ y ^ ((2 : ℝ) / d) * (ρ y * rad N e k y)) *
    ENNReal.ofReal (⟪dir S y, cut ρ S e k x⟫_ℝ ^ 2))

/-- The remainder from the auxiliary field. -/
def kerAux (N : ℕ) (ρ : Rd d → ℝ) (e k : Rd d → ℝ) (Y : Rd d → Vec n) (b : ℝ) (x y : Rd d) :
    ℝ≥0∞ :=
  ENNReal.ofReal (68 * b) *
    ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪sinF N e k Y x, Y y⟫_ℝ ^ 2)

/-- The coupling of points with different densities. -/
def kerFar (ρ : Rd d → ℝ) (W : Rd d → Vec n) (x y : Rd d) : ℝ≥0∞ :=
  {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}.indicator
    (fun y => ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) * ⟪W x, W y⟫_ℝ ^ 2)) y

/-- Points with similar densities: `ρ(x)^(2/d) ≤ 2 ρ(y)^(2/d)`. -/
theorem rpow_le_two_mul (hd : 2 ≤ d) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : ¬ (2 : ℝ) ^ ((d : ℝ) / 2) * r' ≤ r) :
    r ^ ((2 : ℝ) / d) ≤ 2 * r' ^ ((2 : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  have h1 := Real.rpow_le_rpow hr (not_le.1 h).le (by positivity : 0 ≤ (2 : ℝ) / d)
  rw [Real.mul_rpow (by positivity) hr', ← Real.rpow_mul two_pos.le] at h1
  have h2 : (d : ℝ) / 2 * (2 / d) = 1 := by field_simp
  rwa [h2, Real.rpow_one] at h1

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ} {Y : Rd d → Vec n}

/-- `⟪U x, v y⟫² ≤ ρ x`. -/
theorem IsRound.inner_cut_dir_sq_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (x y : Rd d) : ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 ≤ ρ x := by
  have h1 : |⟪cut ρ S e k x, dir S y⟫_ℝ| ≤ ‖cut ρ S e k x‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_dir_le S y))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (h.norm_cut_sq_le hD x)

/-- `⟪U x, U y⟫² = ρ(y) cos² t(y) ⟪U x, v y⟫²`. -/
theorem IsRound.inner_cut_sq (hD : IsData N ρ G) (a : Vec N) (y : Rd d) :
    ⟪a, cut ρ S e k y⟫_ℝ ^ 2 = ρ y * (1 - sinSq N e k y) * ⟪a, dir S y⟫_ℝ ^ 2 := by
  rw [cut, real_inner_smul_right, mul_pow, mul_pow, Real.sq_sqrt (hD.admissible.nonneg y),
    Real.cos_sq', sinSq]

/-- Where the angle is small, the coupling of `U x` with `v y` is seen in the new field. -/
theorem IsRound.coupling_le (hD : IsData N ρ G) (x y : Rd d) (hs : sinSq N e k y ≤ 1 / 2) :
    ρ y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 ≤
      4 * (⟪nextF ρ S e k Y x, nextF ρ S e k Y y⟫_ℝ ^ 2 + ⟪sinF N e k Y x, Y y⟫_ℝ ^ 2) := by
  have h1 := IsRound.inner_cut_sq (S := S) (e := e) (k := k) hD (cut ρ S e k x) y
  have h2 : ⟪nextF ρ S e k Y x, nextF ρ S e k Y y⟫_ℝ =
      ⟪cut ρ S e k x, cut ρ S e k y⟫_ℝ + ⟪sinF N e k Y x, sinF N e k Y y⟫_ℝ := inner_joinF _ _ _ _
  have h3 : ⟪sinF N e k Y x, sinF N e k Y y⟫_ℝ ^ 2 ≤ ⟪sinF N e k Y x, Y y⟫_ℝ ^ 2 := by
    rw [sinF, sinF, real_inner_smul_right, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one _)
  have h4 : 0 ≤ ρ y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 :=
    mul_nonneg (hD.admissible.nonneg y) (sq_nonneg _)
  have h5 : ρ y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 ≤ 2 * ⟪cut ρ S e k x, cut ρ S e k y⟫_ℝ ^ 2 := by
    rw [h1]
    nlinarith
  rw [h2]
  nlinarith [sq_nonneg (⟪cut ρ S e k x, cut ρ S e k y⟫_ℝ +
    2 * ⟪sinF N e k Y x, sinF N e k Y y⟫_ℝ)]

/-- **The kernel is at most the sum of the four parts.** -/
theorem IsRound.kernel_le (hd : 2 ≤ d) (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    {b : ℝ} (hb : 0 < b) (hb1 : 16 * b ≤ 1 / 2) (x y : Rd d) :
    ENNReal.ofReal (ρ x ^ ((2 : ℝ) / d) *
        (ρ y * (weight N e k y * ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2))) ≤
      kerBad N ρ e k b x y + (kerNear ρ S e k x y + (kerAux N ρ e k Y b x y +
        ENNReal.ofReal (68 * b) * kerFar ρ (nextF ρ S e k Y) x y)) := by
  have hρ := hD.admissible.nonneg
  have hx := hρ x
  have hy := hρ y
  have hθx : 0 ≤ ρ x ^ ((2 : ℝ) / d) := Real.rpow_nonneg hx _
  have hθy : 0 ≤ ρ y ^ ((2 : ℝ) / d) := Real.rpow_nonneg hy _
  have hw := h.weight_nonneg y
  have hw1 := h.weight_le_rad y
  have hr := h.rad_nonneg y
  set I : ℝ := ⟪cut ρ S e k x, dir S y⟫_ℝ ^ 2 with hI
  have hI0 : 0 ≤ I := sq_nonneg _
  by_cases h1 : b < rad N e k y
  · refine le_trans ?_ le_self_add
    rw [kerBad, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : weight N e k y ≤ 17 / b ^ 11 * rad N e k y ^ 12 := by
      have h3 : b ^ 11 ≤ rad N e k y ^ 11 := pow_le_pow_left₀ hb.le h1.le 11
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc weight N e k y * b ^ 11 ≤ 17 * rad N e k y * rad N e k y ^ 11 :=
            mul_le_mul hw1 h3 (by positivity) (by positivity)
        _ = _ := by ring
    calc _ ≤ ρ x ^ ((2 : ℝ) / d) * (ρ y * (17 / b ^ 11 * rad N e k y ^ 12 * ρ x)) := by
          gcongr
          exact h.inner_cut_dir_sq_le hD x y
      _ = _ := by ring
  · rw [not_lt] at h1
    by_cases h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x
    · refine le_trans ?_ (le_add_self.trans le_add_self)
      have h3 : kerFar ρ (nextF ρ S e k Y) x y = ENNReal.ofReal
          (ρ x ^ ((2 : ℝ) / d) * ⟪nextF ρ S e k Y x, nextF ρ S e k Y y⟫_ℝ ^ 2) :=
        Set.indicator_of_mem (s := {y | (2 : ℝ) ^ ((d : ℝ) / 2) * ρ y ≤ ρ x}) h2 _
      rw [h3, kerAux, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := IsRound.coupling_le (S := S) (e := e) (k := k) (Y := Y) hD x y
        (by linarith [h.sinSq_le y])
      have h5 : weight N e k y ≤ 17 * b := hw1.trans (by linarith)
      calc _ = ρ x ^ ((2 : ℝ) / d) * (weight N e k y * (ρ y * I)) := by ring
        _ ≤ ρ x ^ ((2 : ℝ) / d) * (17 * b * (4 * (⟪nextF ρ S e k Y x, nextF ρ S e k Y y⟫_ℝ ^ 2 +
              ⟪sinF N e k Y x, Y y⟫_ℝ ^ 2))) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (le_self_add.trans le_add_self)
      have h3 := rpow_le_two_mul hd hx hy h2
      have h6 : (34 : ℝ≥0∞) = ENNReal.ofReal 34 := by simp
      rw [kerNear, h6, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        real_inner_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ 2 * ρ y ^ ((2 : ℝ) / d) * (ρ y * (17 * rad N e k y * I)) := by gcongr
        _ = _ := by rw [hI]; ring

end Determinant

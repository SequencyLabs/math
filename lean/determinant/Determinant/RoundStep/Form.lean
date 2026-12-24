/-
The relative error and the relative slack as quadratic forms of one normalized vector.
-/
module

public import Determinant.RoundStep.Field
public import Determinant.TwoPoint

/-!
# Quadratic forms

`nv x = ρ(x)^(-1/2) lam^(-1/2) W x` is the normalized vector of a state.  For `S = R lam^(-1/2) W`
the relative error of the density is `|S|²/ρ - 1 = qf (Rᵀ R - lam) x`, where
`qf M x = nv x · M nv x`, and the relative slack `|slack|²/ρ` is the form of `lam - lam²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n m : ℕ}

/-! ## Matrices -/

/-- The sum of the squares of the entries. -/
def fro (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- `fro` is not negative. -/
theorem fro_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ fro M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `(y · M y')² ≤ ‖M‖² |y|² |y'|²`. -/
theorem sq_dot_le (M : Matrix (Fin n) (Fin n) ℝ) (y y' : Fin n → ℝ) :
    (y ⬝ᵥ M *ᵥ y') ^ 2 ≤ fro M * ((y ⬝ᵥ y) * (y' ⬝ᵥ y')) := by
  have h0 (v : Fin n → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have h1 : (y ⬝ᵥ M *ᵥ y') ^ 2 ≤ (∑ i, y i ^ 2) * ∑ i, (M *ᵥ y') i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 (i : Fin n) : (M *ᵥ y') i ^ 2 ≤ (∑ j, M i j ^ 2) * ∑ j, y' j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) y'
  calc _ ≤ (∑ i, y i ^ 2) * ∑ i, ((∑ j, M i j ^ 2) * ∑ j, y' j ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, h0, h0, fro]; ring

/-- `(a - b) · M (a + b) = a · M a - b · M b` for a symmetric matrix. -/
theorem dot_sub_add {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (a b : Fin n → ℝ) :
    (a - b) ⬝ᵥ M *ᵥ (a + b) = a ⬝ᵥ M *ᵥ a - b ⬝ᵥ M *ᵥ b := by
  have h1 : b ⬝ᵥ M *ᵥ a = a ⬝ᵥ M *ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  rw [Matrix.mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add, h1]
  ring

/-- The matrix `Rᵀ R - lam`. -/
def dev (R : Matrix (Fin m) (Fin n) ℝ) (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Rᵀ * R - Matrix.diagonal lam

/-- The matrix `Rᵀ R - lam` is symmetric. -/
theorem dev_transpose (R : Matrix (Fin m) (Fin n) ℝ) (lam : Fin n → ℝ) :
    (dev R lam)ᵀ = dev R lam := by
  simp [dev, Matrix.transpose_mul]

/-- The quadratic form of a diagonal matrix. -/
theorem dot_diagonal (a u : Fin n → ℝ) :
    u ⬝ᵥ Matrix.diagonal a *ᵥ u = ∑ i, a i * u i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form of `lam - lam²`. -/
theorem dot_slack {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1) {u : Fin n → ℝ}
    {w : Vec n} (h : ∀ i, √(lam i * (1 - lam i)) * u i = w i) :
    u ⬝ᵥ (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ u = ‖w‖ ^ 2 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub, dot_diagonal,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h i, mul_pow, Real.sq_sqrt (mul_nonneg (h0 i) (sub_nonneg.2 (h1 i)))]
  ring

/-! ## The normalized vector -/

/-- `(√(∑ lam_i (1 - lam_i)))⁻¹`. -/
def kp (lam : Fin n → ℝ) : ℝ := (√(frac lam))⁻¹

/-- The normalized vector `ρ^(-1/2) lam^(-1/2) W`. -/
def nv (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) : Fin n → ℝ :=
  fun i => (√(ρ x))⁻¹ * unc lam W x i

/-- The form `nv x · M nv x`. -/
def qf (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Rd d) : ℝ := nv ρ lam W x ⬝ᵥ M *ᵥ nv ρ lam W x

/-- The scaled relative slack `kp |slack|²/ρ`. -/
def rk (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) : ℝ :=
  kp lam * ‖slack lam W x‖ ^ 2 / ρ x

/-- The function `rk + N^(-2/3)`. -/
def rph (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) : ℝ :=
  rk ρ lam W x + (N : ℝ) ^ (-(2 : ℝ) / 3)

/-- A state with positive occupation numbers and `frac lam ≥ 1`. -/
structure PosState (ρ : Rd d → ℝ) (W : Rd d → Vec n) (lam : Fin n → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  state : IsState ρ W lam
  pos : ∀ i, 0 < lam i
  one_le : 1 ≤ frac lam

namespace PosState

variable {ρ : Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- `|W|² = ρ`. -/
theorem norm_sq (h : PosState ρ W lam) (x : Rd d) : ‖W x‖ ^ 2 = ρ x := by
  rw [h.state.norm_eq, Real.sq_sqrt (h.nonneg x)]

/-- `frac lam` is positive. -/
theorem frac_pos (h : PosState ρ W lam) : 0 < frac lam := zero_lt_one.trans_le h.one_le

/-- `kp lam` is positive. -/
theorem kp_pos (h : PosState ρ W lam) : 0 < kp lam := inv_pos.2 (Real.sqrt_pos.2 h.frac_pos)

/-- `kp lam ≤ 1`. -/
theorem kp_le_one (h : PosState ρ W lam) : kp lam ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h.one_le)

/-- `kp lam ² = (frac lam)⁻¹`. -/
theorem kp_sq (h : PosState ρ W lam) : kp lam ^ 2 = (frac lam)⁻¹ := by
  rw [kp, inv_pow, Real.sq_sqrt h.frac_pos.le]

/-- `|slack|² ≤ ρ`. -/
theorem norm_slack_sq_le (h : PosState ρ W lam) (x : Rd d) : ‖slack lam W x‖ ^ 2 ≤ ρ x := by
  rw [← h.norm_sq x, slack_eq_scale, norm_scale_sq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.sq_sqrt (sub_nonneg.2 (h.state.le_one i))]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [h.pos i])

/-- `|slack| ≤ √ρ`. -/
theorem norm_slack_le (h : PosState ρ W lam) (x : Rd d) : ‖slack lam W x‖ ≤ √(ρ x) :=
  Real.le_sqrt_of_sq_le (h.norm_slack_sq_le x)

/-- The relative slack is not negative. -/
theorem div_nonneg (h : PosState ρ W lam) (x : Rd d) : 0 ≤ ‖slack lam W x‖ ^ 2 / ρ x :=
  _root_.div_nonneg (sq_nonneg _) (h.nonneg x)

/-- The relative slack is at most one. -/
theorem div_le_one (h : PosState ρ W lam) (x : Rd d) : ‖slack lam W x‖ ^ 2 / ρ x ≤ 1 :=
  div_le_one_of_le₀ (h.norm_slack_sq_le x) (h.nonneg x)

/-- `rk` is `kp lam` times the relative slack. -/
theorem rk_eq (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) :
    rk ρ lam W x = kp lam * (‖slack lam W x‖ ^ 2 / ρ x) := mul_div_assoc _ _ _

/-- `rk` is not negative. -/
theorem rk_nonneg (h : PosState ρ W lam) (x : Rd d) : 0 ≤ rk ρ lam W x := by
  rw [rk_eq]
  exact mul_nonneg h.kp_pos.le (h.div_nonneg x)

/-- `rk ≤ 1`. -/
theorem rk_le_one (h : PosState ρ W lam) (x : Rd d) : rk ρ lam W x ≤ 1 := by
  rw [rk_eq]
  exact (mul_le_mul h.kp_le_one (h.div_le_one x) (h.div_nonneg x) zero_le_one).trans_eq (one_mul 1)

/-- `N^(-2/3) ≤ φ`. -/
theorem rpow_le_rph (h : PosState ρ W lam) (N : ℕ) (x : Rd d) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ rph N ρ lam W x := le_add_of_nonneg_left (h.rk_nonneg x)

/-- `N^(-2/3)` is positive. -/
theorem rpow_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `φ` is positive. -/
theorem rph_pos (h : PosState ρ W lam) {N : ℕ} (hN : 1 ≤ N) (x : Rd d) : 0 < rph N ρ lam W x :=
  (rpow_pos hN).trans_le (h.rpow_le_rph N x)

/-- `rk ≤ φ`. -/
theorem rk_le_rph {N : ℕ} (hN : 1 ≤ N) (x : Rd d) : rk ρ lam W x ≤ rph N ρ lam W x :=
  le_add_of_nonneg_right (rpow_pos hN).le

/-- `√ρ nv = lam^(-1/2) W`. -/
theorem sqrt_mul_nv (h : PosState ρ W lam) (x : Rd d) (i : Fin n) :
    √(ρ x) * nv ρ lam W x i = unc lam W x i := by
  rcases eq_or_ne (√(ρ x)) 0 with h0 | h0
  · have h1 : W x = 0 := norm_eq_zero.1 ((h.state.norm_eq x).trans h0)
    rw [h0, zero_mul, unc_apply, h1]
    simp
  · rw [nv, mul_inv_cancel_left₀ h0]

/-- The normalized vector is zero where `ρ = 0`. -/
theorem nv_eq_zero {x : Rd d} (hx : ρ x = 0) : nv ρ lam W x = 0 := by
  funext i
  simp [nv, hx]

/-- All forms are zero where `ρ = 0`. -/
theorem qf_eq_zero (M : Matrix (Fin n) (Fin n) ℝ) {x : Rd d} (hx : ρ x = 0) :
    qf ρ lam W M x = 0 := by
  rw [qf, nv_eq_zero hx, zero_dotProduct]

/-- `|nv|² ≤ ∑ lam_i⁻¹`. -/
theorem nv_dot_le (h : PosState ρ W lam) (x : Rd d) :
    nv ρ lam W x ⬝ᵥ nv ρ lam W x ≤ ∑ i, (lam i)⁻¹ := by
  have hc : 0 ≤ ∑ i, (lam i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (h.pos i)).le
  rcases (h.nonneg x).eq_or_lt with h0 | h0
  · rw [nv_eq_zero h0.symm, zero_dotProduct]
    exact hc
  have h1 : nv ρ lam W x ⬝ᵥ nv ρ lam W x = (ρ x)⁻¹ * ‖unc lam W x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (√(ρ x))⁻¹ ^ 2 = (ρ x)⁻¹ := by rw [inv_pow, Real.sq_sqrt h0.le]
    rw [← h2, nv]
    ring
  rw [h1, inv_mul_le_iff₀ h0, mul_comm, ← h.norm_sq x]
  exact norm_unc_sq_le h.pos x

/-- `|nv|²` is not negative. -/
theorem nv_dot_nonneg (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (x : Rd d) :
    0 ≤ nv ρ lam W x ⬝ᵥ nv ρ lam W x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The form of `lam` is one where `ρ > 0`. -/
theorem nv_dot_diagonal (h : PosState ρ W lam) {x : Rd d} (hx : ρ x ≠ 0) :
    nv ρ lam W x ⬝ᵥ Matrix.diagonal lam *ᵥ nv ρ lam W x = 1 := by
  have h0 : 0 < ρ x := (h.nonneg x).lt_of_ne' hx
  rw [dot_diagonal]
  have h1 (i : Fin n) : lam i * nv ρ lam W x i ^ 2 = (ρ x)⁻¹ * W x i ^ 2 := by
    rw [nv, unc_apply, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt h0.le,
      Real.sq_sqrt (h.pos i).le]
    have := (h.pos i).ne'
    field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, h.norm_sq, inv_mul_cancel₀ hx]

/-- **The density of `R lam^(-1/2) W`.** -/
theorem norm_mulF_sq (h : PosState ρ W lam) (R : Matrix (Fin m) (Fin n) ℝ) (x : Rd d) :
    ‖mulF R (unc lam W) x‖ ^ 2 = ρ x * (1 + qf ρ lam W (dev R lam) x) := by
  have h1 : ‖mulF R (unc lam W) x‖ ^ 2 =
      ρ x * (nv ρ lam W x ⬝ᵥ (Rᵀ * R) *ᵥ nv ρ lam W x) := by
    have h2 : (unc lam W x).ofLp = √(ρ x) • nv ρ lam W x := by
      funext i
      exact (h.sqrt_mul_nv x i).symm
    have h3 : ‖mulF R (unc lam W) x‖ ^ 2 =
        (R *ᵥ (unc lam W x).ofLp) ⬝ᵥ (R *ᵥ (unc lam W x).ofLp) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [h3, h2, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt (h.nonneg x), ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ Rᵀ, Matrix.vecMul_transpose]
  rcases eq_or_ne (ρ x) 0 with hx | hx
  · rw [h1, hx, zero_mul, zero_mul]
  · rw [h1, qf, dev, Matrix.sub_mulVec, dotProduct_sub, h.nv_dot_diagonal hx]
    ring

/-- The relative error is at least `-1`. -/
theorem neg_one_le_qf (h : PosState ρ W lam) (R : Matrix (Fin m) (Fin n) ℝ) (x : Rd d) :
    -1 ≤ qf ρ lam W (dev R lam) x := by
  rcases eq_or_ne (ρ x) 0 with hx | hx
  · rw [qf_eq_zero _ hx]
    norm_num
  · have h0 : 0 < ρ x := (h.nonneg x).lt_of_ne' hx
    have h1 := h.norm_mulF_sq R x
    have h2 : 0 ≤ 1 + qf ρ lam W (dev R lam) x := by
      by_contra h3
      have h4 := mul_neg_of_pos_of_neg h0 (not_le.1 h3)
      rw [← h1] at h4
      exact absurd h4 (not_lt.2 (sq_nonneg _))
    linarith

/-- The form is bounded. -/
theorem qf_sq_le (h : PosState ρ W lam) (M : Matrix (Fin n) (Fin n) ℝ) (x : Rd d) :
    qf ρ lam W M x ^ 2 ≤ fro M * (∑ i, (lam i)⁻¹) ^ 2 := by
  refine (sq_dot_le M _ _).trans (mul_le_mul_of_nonneg_left ?_ (fro_nonneg M))
  rw [sq]
  have h1 := nv_dot_nonneg ρ lam W x
  exact mul_le_mul (h.nv_dot_le x) (h.nv_dot_le x) h1 (h1.trans (h.nv_dot_le x))

/-! ## The slack -/

/-- The slack field in terms of the normalized vector. -/
theorem sqrt_mul_nv_slack (h : PosState ρ W lam) (x : Rd d) (i : Fin n) :
    √(lam i * (1 - lam i)) * nv ρ lam W x i = ((√(ρ x))⁻¹ • slack lam W x) i := by
  have h1 := congrFun (scale_unc_slack (W := W) h.pos) x
  rw [← h1, PiLp.smul_apply, scale_apply, nv, smul_eq_mul]
  ring

/-- The form of `lam - lam²` at one point. -/
theorem nv_dot_slack (h : PosState ρ W lam) (x : Rd d) :
    nv ρ lam W x ⬝ᵥ (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
      nv ρ lam W x = ‖slack lam W x‖ ^ 2 / ρ x := by
  rw [dot_slack h.state.nonneg h.state.le_one (h.sqrt_mul_nv_slack x), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (h.nonneg x)]
  ring

/-- The form of `lam - lam²` at a difference. -/
theorem nv_sub_dot_slack (h : PosState ρ W lam) (x y : Rd d) :
    (nv ρ lam W x - nv ρ lam W y) ⬝ᵥ
      (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
        (nv ρ lam W x - nv ρ lam W y) =
      ‖(√(ρ x))⁻¹ • slack lam W x - (√(ρ y))⁻¹ • slack lam W y‖ ^ 2 := by
  refine dot_slack h.state.nonneg h.state.le_one fun i => ?_
  rw [Pi.sub_apply, mul_sub, h.sqrt_mul_nv_slack, h.sqrt_mul_nv_slack, PiLp.sub_apply]

/-- The form of `lam - lam²` at a sum. -/
theorem nv_add_dot_slack_le (h : PosState ρ W lam) (x y : Rd d) :
    (nv ρ lam W x + nv ρ lam W y) ⬝ᵥ
      (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
        (nv ρ lam W x + nv ρ lam W y) ≤
      2 * (‖slack lam W x‖ ^ 2 / ρ x + ‖slack lam W y‖ ^ 2 / ρ y) := by
  have h1 (z : Rd d) : ‖(√(ρ z))⁻¹ • slack lam W z‖ ^ 2 = ‖slack lam W z‖ ^ 2 / ρ z := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (h.nonneg z)]
    ring
  rw [dot_slack h.state.nonneg h.state.le_one
    (w := (√(ρ x))⁻¹ • slack lam W x + (√(ρ y))⁻¹ • slack lam W y) fun i => by
      rw [Pi.add_apply, mul_add, h.sqrt_mul_nv_slack, h.sqrt_mul_nv_slack, PiLp.add_apply],
    ← h1 x, ← h1 y]
  have h2 := norm_add_le ((√(ρ x))⁻¹ • slack lam W x) ((√(ρ y))⁻¹ • slack lam W y)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖(√(ρ x))⁻¹ • slack lam W x‖ - ‖(√(ρ y))⁻¹ • slack lam W y‖)]

/-! ## Measurability -/

/-- The slack field is measurable. -/
theorem measurable_slack (h : PosState ρ W lam) : Measurable (slack lam W) := by
  rw [slack_eq_scale]
  exact measurable_scale _ h.state.measurable

/-- `rk` is measurable. -/
theorem measurable_rk (h : PosState ρ W lam) : Measurable (rk ρ lam W) :=
  ((h.measurable_slack.norm.pow_const 2).const_mul _).div h.measurable

/-- `φ` is measurable. -/
theorem measurable_rph (h : PosState ρ W lam) (N : ℕ) : Measurable (rph N ρ lam W) :=
  h.measurable_rk.add_const _

/-- The normalized vector is measurable. -/
theorem measurable_nv (h : PosState ρ W lam) : Measurable (nv ρ lam W) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact h.measurable.sqrt.inv.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
    (measurable_unc h.state.measurable))

/-- Dot products of measurable vectors are measurable. -/
theorem measurable_dot {Ω : Type*} [MeasurableSpace Ω] {u v : Ω → Fin n → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun x => u x ⬝ᵥ v x :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

/-- Matrix elements between measurable vectors are measurable. -/
theorem measurable_dot_mulVec {Ω : Type*} [MeasurableSpace Ω] {u v : Ω → Fin n → ℝ}
    (hu : Measurable u) (hv : Measurable v) (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun x => u x ⬝ᵥ M *ᵥ v x :=
  measurable_dot hu (measurable_pi_iff.2 fun _ => measurable_dot measurable_const hv)

/-- The form `qf M` is measurable. -/
theorem measurable_qf (h : PosState ρ W lam) (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (qf ρ lam W M) := measurable_dot_mulVec h.measurable_nv h.measurable_nv M

end PosState

end Determinant.RoundStep

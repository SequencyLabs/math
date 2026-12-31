import Results.Exchange.SlabSize.Frame
import Results.Exchange.SlabSize.Transverse
import Results.Exchange.Channels.Basic

/-! The slab in the coordinates along the axis, and the integrals used on it (part of
package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-! ### The longitudinal quantities -/

/-- The distance from the nearer nucleus along the axis, `0` outside the segment. -/
def Hl (a l : ℝ) : ℝ := max 0 (min l (a - l))
/-- The distance from the segment `[0, a]`. -/
def Dl (a l : ℝ) : ℝ := max (max (-l) (l - a)) 0
/-- The transverse excess. -/
def chi (h r : ℝ) : ℝ := √(h ^ 2 + r ^ 2) - h
/-- The excess in coordinates. -/
def excl (a l r : ℝ) : ℝ := √(l ^ 2 + r ^ 2) + √((a - l) ^ 2 + r ^ 2) - a

/-- `Hl` is nonnegative. -/
theorem Hl_nonneg (a l : ℝ) : 0 ≤ Hl a l := le_max_left _ _

/-- `Dl` is nonnegative. -/
theorem Dl_nonneg (a l : ℝ) : 0 ≤ Dl a l := le_max_right _ _

/-- `chi` is nonnegative. -/
theorem chi_nonneg {h r : ℝ} : 0 ≤ chi h r := by
  have : h ≤ √(h ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  unfold chi; linarith

/-- `H` moves by at most as much as `l` does. -/
theorem Hl_window {a l l' : ℝ} (h : |l' - l| ≤ 2) : Hl a l' ≤ Hl a l + 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have : min l' (a - l') ≤ min l (a - l) + 2 := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  unfold Hl
  refine max_le (add_nonneg (le_max_left _ _) zero_le_two) (this.trans ?_)
  have := le_max_right 0 (min l (a - l))
  linarith

/-- `Hl` is continuous. -/
theorem continuous_Hl (a : ℝ) : Continuous (Hl a) := by unfold Hl; fun_prop

/-- The excess bounds the transverse excess. -/
theorem chi_le_excl {a l r : ℝ} (hr : 0 ≤ r) : chi (Hl a l) r ≤ excl a l r := by
  have s1 : |l| ≤ √(l ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have s2 : |a - l| ≤ √((a - l) ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have r1 : r ≤ √(l ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l])
  have r2 : r ≤ √((a - l) ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - l)])
  have b1 := le_abs_self l
  have b2 := le_abs_self (a - l)
  have b3 := neg_le_abs l
  have b4 := neg_le_abs (a - l)
  have h0 : chi 0 r = r := by
    unfold chi
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr, sub_zero]
  unfold excl
  rcases le_total l 0 with hl | hl
  · have : Hl a l = 0 := by
      unfold Hl; exact max_eq_left ((min_le_left _ _).trans hl)
    rw [this, h0]; linarith
  rcases le_total a l with hla | hla
  · have : Hl a l = 0 := by
      unfold Hl; exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, h0]; linarith
  have : Hl a l = min l (a - l) := by
    unfold Hl; exact max_eq_right (le_min hl (by linarith))
  rw [this]
  unfold chi
  rcases le_total l (a - l) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- The excess bounds twice the distance from the segment. -/
theorem Dl_le_excl {a l r : ℝ} : 2 * Dl a l ≤ excl a l r := by
  have s1 : |l| ≤ √(l ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have s2 : |a - l| ≤ √((a - l) ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have b1 := le_abs_self l
  have b2 := le_abs_self (a - l)
  have b3 := neg_le_abs l
  have b4 := neg_le_abs (a - l)
  have h : Dl a l ≤ excl a l r / 2 := by
    unfold Dl excl
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  linarith

/-- The window of length `a + 4` outside which `e^(-D/2)` is small. -/
theorem lintegral_expD {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ l, ENNReal.ofReal (Real.exp (-(Dl a l / 2))) ≤ ENNReal.ofReal (a + 4) := by
  have key : ∀ l, ENNReal.ofReal (Real.exp (-(Dl a l / 2)))
      ≤ (Icc 0 a).indicator 1 l
        + (Iio 0).indicator (fun l => ENNReal.ofReal (Real.exp (1 / 2 * l))) l
        + (Ioi a).indicator (fun l => ENNReal.ofReal (Real.exp (a / 2)
          * Real.exp (-(1 / 2) * l))) l := by
    intro l
    have h1 : -l ≤ Dl a l := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : l - a ≤ Dl a l := le_trans (le_max_right _ _) (le_max_left _ _)
    rcases lt_or_ge l 0 with hl | hl
    · refine le_add_right (le_add_left ?_)
      rw [indicator_of_mem (show l ∈ Iio 0 from hl)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    rcases le_or_gt l a with hla | hla
    · refine le_add_right (le_add_right ?_)
      rw [indicator_of_mem (show l ∈ Icc 0 a from ⟨hl, hla⟩), Pi.one_apply]
      refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
      have := Dl_nonneg a l
      linarith
    · refine le_add_left ?_
      rw [indicator_of_mem (show l ∈ Ioi a from hla), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  refine (lintegral_mono key).trans ?_
  have m1 : Measurable ((Icc 0 a).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Icc
  have m2 : Measurable ((Iio (0 : ℝ)).indicator
      (fun l => ENNReal.ofReal (Real.exp (1 / 2 * l)))) :=
    (by fun_prop : Measurable _).indicator measurableSet_Iio
  have m3 : Measurable (fun l => (Icc 0 a).indicator (1 : ℝ → ℝ≥0∞) l
      + (Iio (0 : ℝ)).indicator (fun l => ENNReal.ofReal (Real.exp (1 / 2 * l))) l) := m1.add m2
  rw [lintegral_add_left m3, lintegral_add_left m1, lintegral_indicator_one
    measurableSet_Icc, lintegral_indicator measurableSet_Iio,
    lintegral_indicator measurableSet_Ioi, Real.volume_Icc, sub_zero]
  have i1 : ∫⁻ l in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (1 / 2 * l)) = ENNReal.ofReal 2 := by
    rw [setLIntegral_congr Iio_ae_eq_Iic, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Iic (by norm_num) 0) (.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_mul_Iic (by norm_num)]
    norm_num
  have i2 : ∫⁻ l in Ioi a, ENNReal.ofReal (Real.exp (a / 2) * Real.exp (-(1 / 2) * l))
      = ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (by norm_num) a).const_mul _)
      (.of_forall fun _ => by positivity), integral_const_mul,
      integral_exp_mul_Ioi (by norm_num)]
    have : Real.exp (a / 2) * Real.exp (-(1 / 2) * a) = 1 := by
      rw [← Real.exp_add, show a / 2 + -(1 / 2) * a = 0 by ring, Real.exp_zero]
    congr 1
    linear_combination 2 * this
  rw [i1, i2, ← ENNReal.ofReal_add ha zero_le_two,
    ← ENNReal.ofReal_add (by linarith) zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The transverse integrals -/

/-- (9.4) with values in `[0, ∞]`. -/
theorem transverse' {b : ℝ} (hb : 0 < b) : ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 ≤ h →
    (∫⁻ w : E2, ENNReal.ofReal (Real.exp (-(b * chi h ‖w‖))) ≤ ENNReal.ofReal (A * (1 + h))) ∧
    ∫⁻ w : E2, ENNReal.ofReal (Real.exp (-(b * chi h ‖w‖)) * (1 + ‖w‖))
      ≤ ENNReal.ofReal (A * (1 + h) ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA⟩ := transverse hb
  refine ⟨max A 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun h hh => ?_⟩
  obtain ⟨hi, h1, h2⟩ := hA h hh
  have e : ∀ w : E2, Real.exp (-(b * chi h ‖w‖)) = Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) :=
    fun w => by unfold chi; rw [neg_mul]
  simp only [e]
  have nn : ∀ w : E2, 0 ≤ Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h)) * (1 + ‖w‖) :=
    fun w => mul_nonneg (Real.exp_pos _).le (by positivity)
  have i0 : Integrable (fun w : E2 => Real.exp (-b * (√(h ^ 2 + ‖w‖ ^ 2) - h))) := by
    refine hi.mono' (by fun_prop) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right (norm_nonneg w))
  constructor
  · rw [← ofReal_integral_eq_lintegral_ofReal i0 (.of_forall fun w => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)))
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall nn)]
    exact ENNReal.ofReal_le_ofReal (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)))

/-! ### The nuclei -/

/-- The axis is a unit vector. -/
theorem norm_ax {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 := by
  rw [ax, norm_smul, hC q p hpq.symm, norm_inv, Real.norm_of_nonneg ha.le,
    inv_mul_cancel₀ ha.ne']

/-- The second nucleus lies on the axis. -/
theorem ax_add {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) :
    C p + a • ax C a p q = C q := by
  rw [ax, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]

/-- The coordinates of the moving pair `p`, `q`. -/
structure Frame (C : Fin n → E3) (a : ℝ) (p q : Fin n) where
  /-- The map. -/
  φ : Cyl → E3
  mp : MeasurePreserving φ volume volume
  nP : ∀ z, ‖φ z - C p‖ = √(z.1 ^ 2 + ‖z.2‖ ^ 2)
  nQ : ∀ z, ‖φ z - C q‖ = √((a - z.1) ^ 2 + ‖z.2‖ ^ 2)
  lon : ∀ z, inner ℝ (φ z - C p) (ax C a p q) = z.1
  per : ∀ z, ‖perp (C p) (ax C a p q) (φ z)‖ = ‖z.2‖
  per2 : ∀ z z', ‖perp (C p) (ax C a p q) (φ z) - perp (C p) (ax C a p q) (φ z')‖ = ‖z.2 - z'.2‖

/-- Coordinates along the axis from `C p` to `C q` exist. -/
theorem exists_Frame {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) : Nonempty (Frame C a p q) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := exists_frame (C p) (ax C a p q) (norm_ax ha hC hpq) a
  rw [ax_add ha] at h3
  exact ⟨⟨φ, h1, h2, h3, h4, h5, h6⟩⟩

/-- The longitudinal coordinate. -/
def lon (C : Fin n → E3) (a : ℝ) (p q : Fin n) (y : E3) : ℝ := inner ℝ (y - C p) (ax C a p q)
/-- The transverse distance. -/
def rad (C : Fin n → E3) (a : ℝ) (p q : Fin n) (y : E3) : ℝ := ‖perp (C p) (ax C a p q) y‖

/-- The slab variable is the difference of the longitudinal coordinates. -/
theorem slab_eq (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    slab C a p q x = lon C a p q (x q) - lon C a p q (x p) := by
  unfold slab lon
  rw [← inner_sub_left]
  congr 1
  abel

/-- The square of the distance to a point of the line, in coordinates. -/
theorem norm_sq_lon {e : E3} (he : ‖e‖ = 1) (c y : E3) (t : ℝ) :
    ‖y - (c + t • e)‖ ^ 2 = (inner ℝ (y - c) e - t) ^ 2 + ‖perp c e y‖ ^ 2 := by
  have h : y - (c + t • e) = perp c e y + (inner ℝ (y - c) e - t) • e := by
    unfold perp; module
  have o : inner ℝ (perp c e y) e = (0 : ℝ) := by
    unfold perp
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  rw [h, norm_add_sq_real, real_inner_smul_right, o, norm_smul, he, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

/-- The distance to `C p` in coordinates. -/
theorem norm_P {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q)
    (y : E3) : ‖y - C p‖ = √(lon C a p q y ^ 2 + rad C a p q y ^ 2) := by
  have h := norm_sq_lon (norm_ax ha hC hpq) (C p) y 0
  rw [zero_smul, add_zero, sub_zero] at h
  unfold lon rad
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The distance to `C q` in coordinates. -/
theorem norm_Q {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q)
    (y : E3) : ‖y - C q‖ = √((a - lon C a p q y) ^ 2 + rad C a p q y ^ 2) := by
  have h := norm_sq_lon (norm_ax ha hC hpq) (C p) y a
  rw [ax_add ha] at h
  unfold lon rad
  rw [show (a - inner ℝ (y - C p) (ax C a p q)) ^ 2
      = (inner ℝ (y - C p) (ax C a p q) - a) ^ 2 by ring,
    ← h, Real.sqrt_sq (norm_nonneg _)]

/-- The excess of a moving electron in coordinates. -/
theorem excess_eq {a : ℝ} {C : Fin n → E3} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) (y : E3) :
    ‖y - C p‖ + ‖y - C q‖ - a = excl a (lon C a p q y) (rad C a p q y) := by
  rw [norm_P ha hC hpq, norm_Q ha hC hpq]; rfl

/-- The longitudinal coordinate is continuous. -/
theorem continuous_lon (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Continuous (lon C a p q) := by
  unfold lon; fun_prop

/-- The transverse distance is continuous. -/
theorem continuous_rad (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Continuous (rad C a p q) := by
  unfold rad perp; fun_prop

/-! ### The slab integral -/

/-- `N[g; T]` is at most the integral of a majorant of `g² ω` on the slab. -/
theorem Nsl_le {C : Fin n → E3} {a : ℝ} {p q : Fin n} {g : Pos n → ℝ} {T : Set (Pos n)}
    {M : Pos n → ℝ≥0∞} (hM : Measurable M)
    (h : ∀ x, x ∈ T → |slab C a p q x| ≤ 2 → ENNReal.ofReal (g x ^ 2 * omg C p q x) ≤ M x) :
    Nsl C a p q g T ≤ ∫⁻ x, M x := by
  refine le_trans ?_ (setLIntegral_le_lintegral (T ∩ {x | |slab C a p q x| ≤ 2}) M)
  exact setLIntegral_mono hM fun x hx => h x hx.1 hx.2

/-- The integral of `e^(-b|y|)`. -/
def Wint (b : ℝ) : ℝ≥0∞ := ∫⁻ y : E3, ENNReal.ofReal (Real.exp (-(b * ‖y‖)))

/-- The exponential has a finite integral. -/
theorem Wint_ne_top {b : ℝ} (hb : 0 < b) : Wint b ≠ ∞ := by
  have h := D69N.integrable_exp_neg_mul_norm_sub_div hb (0 : E3) 0
  have h1 : Integrable (fun y : E3 => Real.exp (-(b * ‖y‖))) := by
    refine (integrable_fun_norm_addHaar (volume : Measure E3)
      (f := fun r => Real.exp (-(b * r)))).2 ?_
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (2 : ℕ)) (b := b)
      (by norm_num) one_pos hb
    refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp [neg_mul]
  unfold Wint
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- A translate has the same integral. -/
theorem lintegral_expc (b : ℝ) (c : E3) :
    ∫⁻ y : E3, ENNReal.ofReal (Real.exp (-(b * ‖y - c‖))) = Wint b :=
  lintegral_sub_right_eq_self (fun y : E3 => ENNReal.ofReal (Real.exp (-(b * ‖y‖)))) c

end Slab
end Results.Exchange

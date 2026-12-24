/-
The Gram matrices of the cut field and of the auxiliary field when the error is small.
-/
module

public import Determinant.Angle
public import Determinant.Finish.Slater

/-!
# Estimates for a round with a small error

Let `α = N^(-1/3)`, `t = mixAngle N e k`, `U = cut ρ S e k` and let the moment
`∫ ρ (|e| + k)^12` be at most `s^12`.  With `m = sin² (4 α)`:

* `abs_quad_sub_le`: the Gram matrix of `U` differs from `1 - m` by at most `51 s`;
* `mean_sin_sq`: `m N ≤ ∫ ρ sin² t ≤ (m + 51 s) N`;
* `source_gram_le`: the Gram matrix of `sin t Y` is at most `m η + 32 s` if that of `Y` is at most
  `η ≤ 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant.Finish

variable {d N n : ℕ} {A X α s : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ}

/-- The numbers `α = N^(-1/3)` and `s`, a bound for the moment of the error. -/
structure Small (A X : ℝ) (N : ℕ) (α s : ℝ) : Prop where
  pos : 0 < α
  le : α ≤ 1 / 16
  sq : α ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3)
  s_pos : 0 < s
  s_le : s ≤ 1 / 2
  moment : A * X ≤ s ^ 12

/-- The angle in terms of `α`. -/
theorem Small.mix (hs : Small A X N α s) (e k : Rd d → ℝ) (x : Rd d) :
    mixAngle N e k x = ang (e x) (k x + α ^ 2) := by rw [mixAngle, hs.sq]

/-- `α ≤ 1 / 4`. -/
theorem Small.le' (hs : Small A X N α s) : α ≤ 1 / 4 := hs.le.trans (by norm_num)

/-- The angle is measurable. -/
theorem measurable_mix (h : IsRound A N ρ G X S e k) : Measurable (mixAngle N e k) :=
  measurable_const.min (((h.measurable_e.norm.add (h.measurable_k.add_const _)).sqrt).const_mul 4)

/-- `|e| + k ≥ 0`. -/
theorem err_nonneg (h : IsRound A N ρ G X S e k) (x : Rd d) : 0 ≤ |e x| + k x :=
  add_nonneg (abs_nonneg _) (h.k_nonneg x)

/-- `|e| + k` is measurable. -/
theorem measurable_err (h : IsRound A N ρ G X S e k) : Measurable fun x => |e x| + k x :=
  h.measurable_e.norm.add h.measurable_k

/-- The density of the data is integrable. -/
theorem integrable_rho (hD : IsData N ρ G) : Integrable ρ := admissible_integrable hD.admissible

/-- `ρ (|e| + k)` is integrable. -/
theorem integrable_err (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    Integrable fun x => ρ x * (|e x| + k x) := by
  refine ((integrable_rho hD).add h.moment_int).mono'
    (hD.measurable.mul (measurable_err h)).aestronglyMeasurable (.of_forall fun x => ?_)
  have h0 := hD.admissible.nonneg x
  have h1 := err_nonneg h x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 h1)]
  change _ ≤ ρ x + ρ x * (|e x| + k x) ^ 12
  rw [← mul_one_add]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rcases le_total (|e x| + k x) 1 with h2 | h2
  · exact h2.trans (le_add_of_nonneg_right (by positivity))
  · exact (le_self_pow₀ h2 (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)

/-- `|S/|S|| ≤ 1`. -/
theorem norm_dir_le_one (S : Rd d → Vec N) (x : Rd d) : ‖dir S x‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The direction `S/|S|` is measurable. -/
theorem measurable_dir_field (h : IsRound A N ρ G X S e k) : Measurable (dir S) :=
  h.measurable.norm.inv.smul h.measurable

/-- The components of `S/|S|` are bounded. -/
theorem inner_dir_sq_le_norm (S : Rd d → Vec N) (a : Vec N) (x : Rd d) :
    ⟪a, dir S x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 := by
  rw [← sq_abs]
  gcongr
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_dir_le_one S x))

/-- An integrable weight times a squared component of `S/|S|` is integrable. -/
theorem integrable_mul_dir (h : IsRound A N ρ G X S e k) {f : Rd d → ℝ} (hf : Integrable f)
    (a : Vec N) : Integrable fun x => f x * ⟪a, dir S x⟫_ℝ ^ 2 := by
  refine hf.mul_bdd (c := ‖a‖ ^ 2)
    ((measurable_const.inner (measurable_dir_field h)).pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact inner_dir_sq_le_norm S a x

/-- `ρ (1 + e) (a · S/|S|)² = (a · S)²`. -/
theorem mul_dir_eq (h : IsRound A N ρ G X S e k) (a : Vec N) (x : Rd d) :
    ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2 = ⟪a, S x⟫_ℝ ^ 2 := by
  rw [← h.norm_sq, dir, inner_smul_right]
  rcases eq_or_ne (S x) 0 with h0 | h0
  · simp [h0]
  · have := norm_ne_zero_iff.2 h0
    field_simp

/-- The twelfth root of the moment. -/
theorem root_moment_le (hs : Small A X N α s) (h : IsRound A N ρ G X S e k)
    (hD : IsData N ρ G) : (∫ x, ρ x * (|e x| + k x) ^ 12) ^ ((1 : ℝ) / 12) ≤ s := by
  have h1 : 0 ≤ ∫ x, ρ x * (|e x| + k x) ^ 12 := integral_nonneg fun x =>
    mul_nonneg (hD.admissible.nonneg x) (pow_nonneg (err_nonneg h x) _)
  refine (Real.rpow_le_rpow h1 (h.moment_le.trans hs.moment) (by norm_num)).trans (le_of_eq ?_)
  have h2 := Real.pow_rpow_inv_natCast hs.s_pos.le (n := 12) (by norm_num)
  rw [one_div]
  exact_mod_cast h2

/-- **The Gram matrix of the cut field.** -/
theorem abs_quad_sub_le (hs : Small A X N α s) (h : IsRound A N ρ G X S e k)
    (hD : IsData N ρ G) (a : Vec N) :
    |(∫ x, ⟪a, cut ρ S e k x⟫_ℝ ^ 2) - (1 - Real.sin (4 * α) ^ 2) * ‖a‖ ^ 2| ≤
      51 * s * ‖a‖ ^ 2 := by
  set m := Real.sin (4 * α) ^ 2 with hm
  have h0 := hD.admissible.nonneg
  have hX : A * X ≤ (1 / 2) ^ 12 :=
    hs.moment.trans (pow_le_pow_left₀ hs.s_pos.le hs.s_le _)
  have hi := integrable_err h hD
  -- the three integrands
  have i1 : Integrable fun x => ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2 := by
    simp_rw [mul_dir_eq h]
    exact (memLp_inner_left h.memLp a).integrable_sq
  have hw1 : Integrable fun x => ρ x * weight N e k x := by
    refine ((integrable_rho hD).add hi).mono' (hD.measurable.mul (h.measurable_e.add
      ((measurable_mix h).sin.pow_const 2))).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    change _ ≤ ρ x + ρ x * (|e x| + k x)
    rw [← mul_one_add]
    refine mul_le_mul_of_nonneg_left ?_ (h0 x)
    have h1 : |Real.sin (mixAngle N e k x) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
    refine (abs_add_le _ _).trans ?_
    linarith [h.k_nonneg x]
  have i2 := integrable_mul_dir h hw1 a
  have i3 := integrable_mul_dir h hi a
  have e1 : ∫ x, ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2 = ‖a‖ ^ 2 := by
    simp_rw [mul_dir_eq h, sq]
    rw [h.gram, real_inner_self_eq_norm_mul_norm]
  have e2 : ∫ x, ⟪a, cut ρ S e k x⟫_ℝ ^ 2 =
      ‖a‖ ^ 2 - ∫ x, ρ x * weight N e k x * ⟪a, dir S x⟫_ℝ ^ 2 := by
    have := h.gram_cut hD a a
    rw [real_inner_self_eq_norm_sq] at this
    simp_rw [← sq, ← mul_assoc] at this
    exact this
  have e3 : (∫ x, ⟪a, cut ρ S e k x⟫_ℝ ^ 2) - (1 - m) * ‖a‖ ^ 2 =
      ∫ x, (m * (ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2) -
        ρ x * weight N e k x * ⟪a, dir S x⟫_ℝ ^ 2) := by
    rw [integral_sub (i1.const_mul m) i2, integral_const_mul, e1, e2]
    ring
  rw [e3]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |m * (ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2) -
          ρ x * weight N e k x * ⟪a, dir S x⟫_ℝ ^ 2|
      ≤ ∫ x, 17 * (ρ x * (|e x| + k x) * ⟪a, dir S x⟫_ℝ ^ 2) := by
        refine integral_mono ((i1.const_mul m).sub i2).abs (i3.const_mul 17) fun x => ?_
        have h2 := abs_weight_sub_le (e := e x) (h.k_nonneg x) hs.pos.le hs.le'
        rw [← hs.mix] at h2
        have h3 : 0 ≤ ρ x * ⟪a, dir S x⟫_ℝ ^ 2 := mul_nonneg (h0 x) (sq_nonneg _)
        have h4 : m * (ρ x * (1 + e x) * ⟪a, dir S x⟫_ℝ ^ 2) -
            ρ x * weight N e k x * ⟪a, dir S x⟫_ℝ ^ 2 = -((weight N e k x - m * (1 + e x)) *
              (ρ x * ⟪a, dir S x⟫_ℝ ^ 2)) := by ring
        dsimp only
        rw [h4, abs_neg, abs_mul, abs_of_nonneg h3]
        refine (mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq (by ring))
    _ = 17 * ∫ x, ρ x * ((|e x| + k x) * ⟪a, dir S x⟫_ℝ ^ 2) := by
        rw [integral_const_mul]; simp_rw [mul_assoc]
    _ ≤ 17 * (3 * s * ‖a‖ ^ 2) := by
        have h5 := h.gram_dir_weight_le hD hX (measurable_err h) (err_nonneg h) h.moment_int a
        have h6 := root_moment_le hs h hD
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by norm_num)
        gcongr
    _ = _ := by ring

/-- **The mean of `sin² t`.** -/
theorem mean_sin_sq (hs : Small A X N α s) (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    Real.sin (4 * α) ^ 2 * N ≤ ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 ∧
      ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 ≤ (Real.sin (4 * α) ^ 2 + 51 * s) * N := by
  have h0 := hD.admissible.nonneg
  have hi := integrable_rho hD
  have his : Integrable fun x => ρ x * Real.sin (mixAngle N e k x) ^ 2 := by
    refine hi.mul_bdd (c := 1) ((measurable_mix h).sin.pow_const 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  constructor
  · rw [← hD.mass, ← integral_const_mul]
    refine integral_mono (hi.const_mul _) his fun x => ?_
    have h1 := (sin_sq_ang_sub (e := e x) (h.k_nonneg x) hs.pos.le hs.le').1
    rw [← hs.mix, sub_nonneg] at h1
    dsimp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (h0 x)
  · have hU : MemLp (cut ρ S e k) 2 volume := by
      refine hD.admissible.sqrt_memLp.of_le_mul (c := 1) (h.measurable_cut hD).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [h.norm_cut hD, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)
    have e1 : ∫ x, ‖cut ρ S e k x‖ ^ 2 =
        N - ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 := by
      rw [← hD.mass, ← integral_sub hi his]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [h.norm_cut hD, mul_pow, Real.sq_sqrt (h0 x), Real.cos_sq']
      ring
    rw [← sum_integral_sq_basis hU] at e1
    have h2 : ∑ _i : Fin N, (1 - Real.sin (4 * α) ^ 2 - 51 * s) ≤
        ∑ i, ∫ x, ⟪EuclideanSpace.basisFun (Fin N) ℝ i, cut ρ S e k x⟫_ℝ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := (abs_le.1 (abs_quad_sub_le hs h hD (EuclideanSpace.basisFun (Fin N) ℝ i))).1
      rw [(EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one i] at h3
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e1] at h2
    linarith

/-- **The Gram matrix of the source field**, by the splitting `|e| + k ≤ s` or `> s`. -/
theorem source_gram_le (hs : Small A X N α s) (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    {η : ℝ} (hη : η ≤ 1) {Y : Rd d → Vec n} (hY : Measurable Y)
    (hY1 : ∀ x, ‖Y x‖ = √(ρ x)) (hYg : ∀ c : Vec n, ∫ x, ⟪c, Y x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2)
    (b : Vec n) : ∫ x, Real.sin (mixAngle N e k x) ^ 2 * ⟪b, Y x⟫_ℝ ^ 2 ≤
      (Real.sin (4 * α) ^ 2 * η + 32 * s) * ‖b‖ ^ 2 := by
  set m := Real.sin (4 * α) ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg _
  have h0 := hD.admissible.nonneg
  have hs0 := hs.s_pos
  have hYL : MemLp Y 2 volume := by
    refine hD.admissible.sqrt_memLp.of_le_mul (c := 1) hY.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [hY1, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have i1 := (memLp_inner_left hYL b).integrable_sq
  have i2 := h.moment_int
  have hb (x : Rd d) : ⟪b, Y x⟫_ℝ ^ 2 ≤ ‖b‖ ^ 2 * ρ x := by
    have h1 := abs_real_inner_le_norm b (Y x)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, hY1, Real.sq_sqrt (h0 x)]
  have hp (x : Rd d) : Real.sin (mixAngle N e k x) ^ 2 * ⟪b, Y x⟫_ℝ ^ 2 ≤
      (m + 16 * s) * ⟪b, Y x⟫_ℝ ^ 2 +
        16 * (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * (|e x| + k x) ^ 12) := by
    have h1 := (sin_sq_ang_sub (e := e x) (h.k_nonneg x) hs.pos.le hs.le').2
    rw [← hs.mix, sub_le_iff_le_add] at h1
    have h2 := err_nonneg h x
    set w := |e x| + k x
    set q := ⟪b, Y x⟫_ℝ ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have h3 : w * q ≤ s * q + (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * w ^ 12) := by
      rcases le_total w s with h4 | h4
      · have h5 : 0 ≤ (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * w ^ 12) :=
          mul_nonneg (by positivity) (mul_nonneg (h0 x) (by positivity))
        have h6 : w * q ≤ s * q := by gcongr
        linarith
      · have h5 : w ≤ (s ^ 11)⁻¹ * w ^ 12 := by
          rw [le_inv_mul_iff₀ (by positivity)]
          calc s ^ 11 * w ≤ w ^ 11 * w := by gcongr
            _ = w ^ 12 := by ring
        have h6 : w * q ≤ (s ^ 11)⁻¹ * w ^ 12 * (‖b‖ ^ 2 * ρ x) :=
          mul_le_mul h5 (hb x) hq (by positivity)
        have h7 : 0 ≤ s * q := by positivity
        calc _ ≤ _ := h6
          _ = (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * w ^ 12) := by ring
          _ ≤ _ := le_add_of_nonneg_left h7
    calc _ ≤ (16 * w + m) * q := by gcongr
      _ = m * q + 16 * (w * q) := by ring
      _ ≤ m * q + 16 * (s * q + (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * w ^ 12)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫ x, ((m + 16 * s) * ⟪b, Y x⟫_ℝ ^ 2 +
        16 * (s ^ 11)⁻¹ * ‖b‖ ^ 2 * (ρ x * (|e x| + k x) ^ 12)) :=
        integral_mono_of_nonneg (.of_forall fun x => by positivity)
          ((i1.const_mul _).add (i2.const_mul _)) (.of_forall hp)
    _ = (m + 16 * s) * (∫ x, ⟪b, Y x⟫_ℝ ^ 2) +
        16 * (s ^ 11)⁻¹ * ‖b‖ ^ 2 * ∫ x, ρ x * (|e x| + k x) ^ 12 := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ (m + 16 * s) * (η * ‖b‖ ^ 2) + 16 * (s ^ 11)⁻¹ * ‖b‖ ^ 2 * s ^ 12 := by
        gcongr
        · exact hYg b
        · exact h.moment_le.trans hs.moment
    _ = (m * η + 16 * s * η + 16 * s) * ‖b‖ ^ 2 := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : s * η ≤ s := mul_le_of_le_one_right hs0.le hη
        linarith

end Determinant.Finish

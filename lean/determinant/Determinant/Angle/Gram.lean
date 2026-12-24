/-
Gram matrices of the directions of a round and of the cut field.
-/
module

public import Determinant.Angle.Field
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gram matrices

Let `v = S / |S|` for the functions `S` of a round.

* `IsRound.gram_dir_le`: `∫ ρ ⟪c, v⟫² ≤ 3 |c|²`.
* `IsRound.gram_dir_weight_le`: `∫ ρ g ⟪c, v⟫² ≤ 3 (∫ ρ g¹²)^(1/12) |c|²`.
* `IsRound.integrable_weighted_inner_sq`: the integrand is integrable.
* `IsRound.gram_cut`: the Gram matrix of the cut field is `1 - ∫ ρ w v vᵀ`, `w = e + sin² t`.
* `IsRound.integral_weight`: `∫ ρ w = ∫ ρ sin² t`, since `∫ ρ e = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d N : ℕ} {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N}
  {e k : Rd d → ℝ}

/-- `ρ (1 + e) v vᵀ = S Sᵀ`. -/
theorem IsRound.density_mul_inner_dir_mul (h : IsRound A N ρ G X S e k) (a c : Vec N) (x : Rd d) :
    ρ x * (1 + e x) * (⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ) = ⟪a, S x⟫_ℝ * ⟪c, S x⟫_ℝ := by
  rw [← h.norm_sq x]
  conv_rhs => rw [← norm_smul_direction S x, inner_smul_right, inner_smul_right]
  ring

/-- Products of two components of `S` are integrable. -/
theorem IsRound.integrable_inner_mul_inner (h : IsRound A N ρ G X S e k) (a c : Vec N) :
    Integrable fun x => ⟪a, S x⟫_ℝ * ⟪c, S x⟫_ℝ :=
  (h.memLp.const_inner (𝕜 := ℝ) a).integrable_mul (h.memLp.const_inner (𝕜 := ℝ) c)

/-- Products of components of the directions are measurable. -/
theorem IsRound.measurable_inner_dir_mul (h : IsRound A N ρ G X S e k) (a c : Vec N) :
    Measurable fun x => ⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ :=
  ((measurable_direction h.measurable).const_inner (𝕜 := ℝ)).mul
    ((measurable_direction h.measurable).const_inner (𝕜 := ℝ))

/-- Products of components of the directions are bounded. -/
theorem abs_inner_direction_mul_le (S : Rd d → Vec N) (a c : Vec N) (x : Rd d) :
    |⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ| ≤ ‖a‖ * ‖c‖ := by
  rw [abs_mul]
  exact mul_le_mul (abs_inner_direction_le S a x) (abs_inner_direction_le S c x) (abs_nonneg _)
    (norm_nonneg _)

/-- The weight times a bounded function is integrable against `ρ dx`. -/
theorem IsRound.integrable_density_mul_weight (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    {f : Rd d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable fun x => ρ x * (weight N e k x * f x) := by
  have h1 : Integrable fun x => ρ x * e x * f x :=
    (h.integrable_density_mul_e hD).mul_bdd (c := C) hf.aestronglyMeasurable (.of_forall hC)
  have h2 : Integrable fun x => ρ x * (Real.sin (mixAngle N e k x) ^ 2 * f x) := by
    refine hD.integrable_density_mul (C := C) ((h.measurable_angle.sin.pow_const 2).mul hf)
      fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_sq_le_one _)).trans (hC x)
  refine (h1.add h2).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, weight]
  ring

/-- **The directions `S / |S|` have an almost normalised Gram matrix** with respect to `ρ dx`. -/
theorem IsRound.gram_dir_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hX : A * X ≤ (1 / 2) ^ 12) (c : Vec N) :
    ∫ x, ρ x * ⟪c, dir S x⟫_ℝ ^ 2 ≤ 3 * ‖c‖ ^ 2 := by
  have h1 (x : Rd d) : ρ x * ⟪c, dir S x⟫_ℝ ^ 2 ≤
      2 * (⟪c, S x⟫_ℝ * ⟪c, S x⟫_ℝ) + 2 ^ 12 * ‖c‖ ^ 2 * (ρ x * (|e x| + k x) ^ 12) := by
    have hρ := hD.admissible.nonneg x
    have hk := h.k_nonneg x
    have he := h.e_ge x
    have hc := inner_direction_sq_le S c x
    rw [← h.density_mul_inner_dir_mul c c x]
    have h2 : 1 ≤ 2 * (1 + e x) ∨ 1 ≤ 2 ^ 12 * (|e x| + k x) ^ 12 := by
      by_cases h3 : |e x| ≤ 1 / 2
      · left
        linarith [neg_abs_le (e x)]
      · right
        have h4 : 1 ≤ 2 * (|e x| + k x) := by linarith
        rw [← mul_pow]
        exact one_le_pow₀ h4
    have h5 : 0 ≤ ρ x * ⟪c, dir S x⟫_ℝ ^ 2 := by positivity
    have h6 : 0 ≤ (|e x| + k x) ^ 12 := by positivity
    have h7 : 0 ≤ 1 + e x := by linarith
    rcases h2 with h2 | h2
    · have h8 := mul_le_mul_of_nonneg_left h2 h5
      have h9 : 0 ≤ 2 ^ 12 * ‖c‖ ^ 2 * (ρ x * (|e x| + k x) ^ 12) := by positivity
      linarith
    · have h8 := mul_le_mul_of_nonneg_left h2 h5
      have h9 : 0 ≤ ρ x * ⟪c, dir S x⟫_ℝ ^ 2 * (1 + e x) := by positivity
      have h10 : ρ x * ⟪c, dir S x⟫_ℝ ^ 2 * (2 ^ 12 * (|e x| + k x) ^ 12) ≤
          ρ x * ‖c‖ ^ 2 * (2 ^ 12 * (|e x| + k x) ^ 12) := by gcongr
      linarith
  have h2 := (h.integrable_inner_mul_inner c c).const_mul 2
  have h3 := h.moment_int.const_mul (2 ^ 12 * ‖c‖ ^ 2)
  have h4 : ∫ x, ρ x * ⟪c, dir S x⟫_ℝ ^ 2 ≤ ∫ x, (2 * (⟪c, S x⟫_ℝ * ⟪c, S x⟫_ℝ) +
      2 ^ 12 * ‖c‖ ^ 2 * (ρ x * (|e x| + k x) ^ 12)) :=
    integral_mono_of_nonneg
      (.of_forall fun x => mul_nonneg (hD.admissible.nonneg x) (sq_nonneg _)) (h2.add h3)
      (.of_forall h1)
  rw [integral_add h2 h3, integral_const_mul, integral_const_mul, h.gram,
    real_inner_self_eq_norm_sq] at h4
  have h5 : 2 ^ 12 * ‖c‖ ^ 2 * ∫ x, ρ x * (|e x| + k x) ^ 12 ≤ 2 ^ 12 * ‖c‖ ^ 2 * (1 / 2) ^ 12 :=
    mul_le_mul_of_nonneg_left (h.moment_le.trans hX) (by positivity)
  linarith

/-- `g ≤ (g¹² / m¹¹ + 11 m) / 12`. -/
theorem le_inv_pow_mul_pow_twelve {g m : ℝ} (hg : 0 ≤ g) (hm : 0 < m) :
    g ≤ (m ^ 11)⁻¹ / 12 * g ^ 12 + 11 / 12 * m := by
  have h1 := one_add_mul_le_pow (a := g / m - 1) (by have := div_nonneg hg hm.le; linarith) 12
  rw [add_sub_cancel, div_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hm.le
  have h3 : m * (g ^ 12 / m ^ 12) = (m ^ 11)⁻¹ * g ^ 12 := by field_simp
  have h4 : m * (1 + (12 : ℕ) * (g / m - 1)) = 12 * g - 11 * m := by
    push_cast
    field_simp
    ring
  rw [h3, h4] at h2
  linarith

/-- The components of the directions with a weight `g` are integrable if `ρ g¹²` is. -/
theorem IsRound.integrable_weighted_inner_sq (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    {g : Rd d → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable fun x => ρ x * g x ^ 12) (c : Vec N) :
    Integrable fun x => ρ x * (g x * ⟪c, dir S x⟫_ℝ ^ 2) := by
  have hm : Measurable fun x => ⟪c, dir S x⟫_ℝ ^ 2 :=
    ((measurable_direction h.measurable).const_inner (𝕜 := ℝ)).pow_const 2
  refine ((hgi.add hD.integrable_density).const_mul (‖c‖ ^ 2)).mono'
    (hD.measurable.mul (hg.mul hm)).aestronglyMeasurable (.of_forall fun x => ?_)
  have hρ := hD.admissible.nonneg x
  have hgx := hg0 x
  have h1 := le_inv_pow_mul_pow_twelve hgx one_pos
  have h2 : g x ≤ g x ^ 12 + 1 := by
    have : 0 ≤ g x ^ 12 := by positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc ρ x * (g x * ⟪c, dir S x⟫_ℝ ^ 2) ≤ ρ x * ((g x ^ 12 + 1) * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 (inner_direction_sq_le S c x) (sq_nonneg _)
          (by positivity)) hρ
    _ = ‖c‖ ^ 2 * (ρ x * g x ^ 12 + ρ x) := by ring

/-- The same with a weight `g`, by Hölder's inequality. -/
theorem IsRound.gram_dir_weight_le (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G)
    (hX : A * X ≤ (1 / 2) ^ 12) {g : Rd d → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable fun x => ρ x * g x ^ 12) (c : Vec N) :
    ∫ x, ρ x * (g x * ⟪c, dir S x⟫_ℝ ^ 2) ≤
      3 * (∫ x, ρ x * g x ^ 12) ^ ((1 : ℝ) / 12) * ‖c‖ ^ 2 := by
  set I : ℝ := ∫ x, ρ x * g x ^ 12 with hI
  have hI0 : 0 ≤ I :=
    integral_nonneg fun x => mul_nonneg (hD.admissible.nonneg x) (pow_nonneg (hg0 x) _)
  set M : ℝ := I ^ ((1 : ℝ) / 12) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg hI0 _
  have hMI : M ^ 12 = I := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hI0]
    norm_num
  have h1 := h.gram_dir_le hD hX c
  have hi : Integrable fun x => ρ x * ⟪c, dir S x⟫_ℝ ^ 2 :=
    hD.integrable_density_mul (C := ‖c‖ ^ 2)
      (((measurable_direction h.measurable).const_inner (𝕜 := ℝ)).pow_const 2)
      fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact inner_direction_sq_le S c x
  have key (m : ℝ) (hm : M < m) :
      ∫ x, ρ x * (g x * ⟪c, dir S x⟫_ℝ ^ 2) ≤ 3 * m * ‖c‖ ^ 2 := by
    have hm0 : 0 < m := hM0.trans_lt hm
    have h2 := hgi.const_mul ((m ^ 11)⁻¹ / 12 * ‖c‖ ^ 2)
    have h3 := hi.const_mul (11 / 12 * m)
    have h4 : ∫ x, ρ x * (g x * ⟪c, dir S x⟫_ℝ ^ 2) ≤
        ∫ x, ((m ^ 11)⁻¹ / 12 * ‖c‖ ^ 2 * (ρ x * g x ^ 12) +
          11 / 12 * m * (ρ x * ⟪c, dir S x⟫_ℝ ^ 2)) := by
      refine integral_mono (h.integrable_weighted_inner_sq hD hg hg0 hgi c) (h2.add h3) fun x => ?_
      have hρ := hD.admissible.nonneg x
      have hgx := hg0 x
      have h5 : ρ x * ⟪c, dir S x⟫_ℝ ^ 2 * g x ≤
          ρ x * ⟪c, dir S x⟫_ℝ ^ 2 * ((m ^ 11)⁻¹ / 12 * g x ^ 12 + 11 / 12 * m) :=
        mul_le_mul_of_nonneg_left (le_inv_pow_mul_pow_twelve (hg0 x) hm0) (by positivity)
      have h6 : ρ x * ⟪c, dir S x⟫_ℝ ^ 2 * ((m ^ 11)⁻¹ / 12 * g x ^ 12) ≤
          ρ x * ‖c‖ ^ 2 * ((m ^ 11)⁻¹ / 12 * g x ^ 12) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inner_direction_sq_le S c x) hρ)
          (by positivity)
      dsimp only
      linarith
    rw [integral_add h2 h3, integral_const_mul, integral_const_mul, ← hI] at h4
    have h5 : (m ^ 11)⁻¹ * I ≤ m := by
      rw [inv_mul_le_iff₀ (by positivity), ← hMI, ← pow_succ]
      exact pow_le_pow_left₀ hM0 hm.le 12
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ‖c‖ ^ 2 / 12)
    have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 11 / 12 * m)
    have h8 : 0 ≤ m * ‖c‖ ^ 2 := by positivity
    linarith
  have h2 : Tendsto (fun m : ℝ => 3 * m * ‖c‖ ^ 2) (𝓝[>] M) (𝓝 (3 * M * ‖c‖ ^ 2)) :=
    ((by fun_prop : Continuous fun m : ℝ => 3 * m * ‖c‖ ^ 2).tendsto M).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono key)

/-- **The Gram matrix of the cut field.** -/
theorem IsRound.gram_cut (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) (a c : Vec N) :
    ∫ x, ⟪a, cut ρ S e k x⟫_ℝ * ⟪c, cut ρ S e k x⟫_ℝ =
      ⟪a, c⟫_ℝ - ∫ x, ρ x * (weight N e k x * (⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ)) := by
  rw [← h.gram a c, ← integral_sub (h.integrable_inner_mul_inner a c)
    (h.integrable_density_mul_weight hD (h.measurable_inner_dir_mul a c)
      (abs_inner_direction_mul_le S a c))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [cut, inner_smul_right, weight]
  rw [← h.density_mul_inner_dir_mul a c x]
  linear_combination
    (Real.cos (mixAngle N e k x) ^ 2 * ⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ) *
      Real.sq_sqrt (hD.admissible.nonneg x) +
    (ρ x * ⟪a, dir S x⟫_ℝ * ⟪c, dir S x⟫_ℝ) * Real.sin_sq_add_cos_sq (mixAngle N e k x)

/-- The functions of a round have total mass `N`. -/
theorem IsRound.integral_norm_sq_eq (h : IsRound A N ρ G X S e k) : ∫ x, ‖S x‖ ^ 2 = N := by
  have h1 (i : Fin N) := h.gram (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  have h2 (i : Fin N) := h.integrable_inner_mul_inner (EuclideanSpace.single i 1)
    (EuclideanSpace.single i 1)
  have h3 (x : Rd d) : ‖S x‖ ^ 2 = ∑ i, ⟪(EuclideanSpace.single i 1 : Vec N), S x⟫_ℝ *
      ⟪(EuclideanSpace.single i 1 : Vec N), S x⟫_ℝ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_single_one, sq]
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => h2 i]
  simp_rw [h1]
  simp

/-- The error of the density has mean zero. -/
theorem IsRound.integral_density_mul_e (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    ∫ x, ρ x * e x = 0 := by
  have h1 : ∫ x, ρ x * e x = ∫ x, (‖S x‖ ^ 2 - ρ x) :=
    integral_congr_ae (.of_forall fun x => by simp only [h.norm_sq x]; ring)
  rw [h1, integral_sub (h.memLp.integrable_norm_pow two_ne_zero) hD.integrable_density,
    h.integral_norm_sq_eq, hD.mass, sub_self]

/-- `∫ ρ (e + sin² t) = ∫ ρ sin² t`. -/
theorem IsRound.integral_weight (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    ∫ x, ρ x * weight N e k x = ∫ x, ρ x * Real.sin (mixAngle N e k x) ^ 2 := by
  have h1 : Integrable fun x => ρ x * Real.sin (mixAngle N e k x) ^ 2 :=
    hD.integrable_density_mul (C := 1) (h.measurable_angle.sin.pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
  simp_rw [weight, mul_add]
  rw [integral_add (h.integrable_density_mul_e hD) h1, h.integral_density_mul_e hD, zero_add]

end Determinant

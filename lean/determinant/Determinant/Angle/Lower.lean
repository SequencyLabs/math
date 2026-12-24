/-
A lower bound for the energy of the auxiliary field times the cosine of the angle.
-/
module

public import Determinant.Angle.Gram
public import Determinant.Slack
public import Determinant.Tolerance

/-!
# The part `cos t Y` of the auxiliary field

Let `|Y| = √ρ` and let the Gram matrix of `Y` be at most `η`.  Then `η^(-1/2) cos t Y` has a Gram
matrix of size at most one, and the lower bound `energy_lower` for the density `ρ / η` shows that
the energy of `cos t Y` is at least `η^(-2/d) B 1 ρ - C errJ` (`exists_energy_cos_ge`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d N : ℕ}

/-- The energy of a multiple of a field is at most the multiple of the energy. -/
theorem energy_smul_field_le {n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) (c : ℝ) :
    energy (fun x => c • V x) ≤ ENNReal.ofReal (c ^ 2) * energy V := by
  have h1 := energy_le_of_sq_le (V := fun _ : Rd d => (0 : Vec 0)) (hV.const_smul c) hV
    MemLp.zero (sq_nonneg c) fun x y => by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp
  have h2 : energy (fun _ : Rd d => (0 : Vec 0)) = 0 := by simp [energy]
  rw [h2, add_zero] at h1
  exact h1

/-- A bounded real factor keeps a field in `L²`. -/
theorem memLp_smul_of_abs_le_one {n : ℕ} {Y : Rd d → Vec n} (hY : MemLp Y 2 volume) {f : Rd d → ℝ}
    (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) : MemLp (fun x => f x • Y x) 2 volume :=
  hY.mono (hf.aestronglyMeasurable.smul hY.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x))

/-- A real factor of modulus at most one makes the Gram matrix smaller. -/
theorem integral_inner_smul_sq_le {n : ℕ} {Y : Rd d → Vec n} (hY : MemLp Y 2 volume)
    {f : Rd d → ℝ} (h1 : ∀ x, |f x| ≤ 1) (c : Vec n) :
    ∫ x, ⟪c, f x • Y x⟫_ℝ ^ 2 ≤ ∫ x, ⟪c, Y x⟫_ℝ ^ 2 := by
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    (hY.const_inner (𝕜 := ℝ) c).integrable_sq (.of_forall fun x => ?_)
  dsimp only
  rw [inner_smul_right, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (h1 x))

section Round

variable {A X : ℝ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {S : Rd d → Vec N} {e k : Rd d → ℝ}

/-- `N^(-2/3) ∫ ρ^(1+2/d) ≤ C errJ`. -/
theorem IsData.rpow_mul_integral_le_errJ (hD : IsData N ρ G) (hd : 1 ≤ d) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) * ∫ x, ρ x ^ (1 + (2 : ℝ) / d) ≤
      (tfConst d 1)⁻¹ * errJ N ρ G := by
  have h1 := hD.errJ_parts.2.2.2
  have h2 : 0 < tfConst d 1 := by
    rw [tfConst_eq]
    simpa using Kinetic.tfConst_pos hd
  rw [le_inv_mul_iff₀ h2]
  refine le_trans (le_of_eq ?_) h1
  rw [B]
  ring

/-- **The potential energy of `sin² t`**: `∫ ρ^(2/d) ρ sin² t ≤ C errJ`. -/
theorem IsRound.potential_sin_sq_le (hd : 2 ≤ d) (h : IsRound A N ρ G X S e k) (hD : IsData N ρ G) :
    ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * Real.sin (mixAngle N e k x) ^ 2) ≤
      16 * (A + (tfConst d 1)⁻¹) * errJ N ρ G := by
  have h1 := h.pot_int.const_mul 16
  have h2 := ((mainTheorem d hd).1 ρ G hD.admissible).const_mul
    (16 * (N : ℝ) ^ (-(2 : ℝ) / 3))
  have h3 : ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * Real.sin (mixAngle N e k x) ^ 2) ≤
      ∫ x, (16 * (ρ x ^ ((2 : ℝ) / d) * (ρ x * (|e x| + k x))) +
        16 * (N : ℝ) ^ (-(2 : ℝ) / 3) * ρ x ^ (1 + (2 : ℝ) / d)) := by
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (hD.admissible.nonneg x) _)
      (mul_nonneg (hD.admissible.nonneg x) (sq_nonneg _))) (h1.add h2) (.of_forall fun x => ?_)
    have hρ := hD.admissible.nonneg x
    have h4 : 0 ≤ ρ x ^ ((2 : ℝ) / d) * ρ x := mul_nonneg (Real.rpow_nonneg hρ _) hρ
    have h5 := mul_le_mul_of_nonneg_left (sin_sq_ang_le (e := e x) (h.angle_arg_nonneg x)) h4
    have h6 : ρ x ^ (1 + (2 : ℝ) / d) = ρ x ^ ((2 : ℝ) / d) * ρ x := by
      rw [Real.rpow_one_add' hρ (by positivity), mul_comm]
    simp only [h6, mixAngle]
    linarith
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at h3
  have h4 := h.pot_le
  have h5 := hD.rpow_mul_integral_le_errJ (by lia : 1 ≤ d)
  linarith

/-- **Lower bound for the energy of `cos t Y`** if `|Y| = √ρ` and the Gram matrix of `Y` is at
most `η`. -/
theorem exists_energy_cos_ge (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (X : ℝ) (S : Rd d → Vec N) (e k : Rd d → ℝ), IsRound A N ρ G X S e k →
        ∀ (n : ℕ) (Y : Rd d → Vec n), Measurable Y → (∀ x, ‖Y x‖ = √(ρ x)) →
          (∀ c : Vec n, ∫ x, ⟪c, Y x⟫_ℝ ^ 2 ≤ η * ‖c‖ ^ 2) →
          energy (fun x => Real.cos (mixAngle N e k x) • Y x) ≠ ⊤ →
          η ^ (-(2 : ℝ) / d) * B 1 ρ ≤
            (energy fun x => Real.cos (mixAngle N e k x) • Y x).toReal + C * errJ N ρ G := by
  obtain ⟨C₀, hC₀, hlow⟩ := energy_lower hd
  set κ : ℝ := (tfConst d 1)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := inv_nonneg.2 tfConst_nonneg
  set p : ℝ := η ^ (-(2 : ℝ) / d) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hη.le _
  refine ⟨C₀ * (1 + p * (16 * (A + κ))), by positivity, ?_⟩
  intro N ρ G hD X S e k h n Y hY hY1 hYg hfin
  have hρ := hD.admissible
  have hYL : MemLp Y 2 volume := hρ.sqrt_memLp.mono hY.aestronglyMeasurable
    (.of_forall fun x => by rw [hY1]; exact le_abs_self _)
  have hc1 (x : Rd d) : |Real.cos (mixAngle N e k x)| ≤ 1 := Real.abs_cos_le_one _
  set U : Rd d → Vec n := fun x => Real.cos (mixAngle N e k x) • Y x with hU
  have hUL : MemLp U 2 volume := memLp_smul_of_abs_le_one hYL h.measurable_angle.cos hc1
  have hUm : Measurable U := h.measurable_angle.cos.smul hY
  set s : ℝ := (√η)⁻¹ with hs
  have hs2 : s ^ 2 = η⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hη.le]
  have hE : energy (fun x => s • U x) ≤ ENNReal.ofReal η⁻¹ * energy U := by
    rw [← hs2]; exact energy_smul_field_le hUL s
  have hEfin : ENNReal.ofReal η⁻¹ * energy U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hE' : (energy fun x => s • U x).toReal ≤ η⁻¹ * (energy U).toReal := by
    have h1 := ENNReal.toReal_mono hEfin hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hη.le)] at h1
  have h1 := hlow _ _ (hD.measurable.div_const η) (admissible_div hρ hη) n (fun x => s • U x)
    (hUm.const_smul s) (hUL.const_smul s) (fun u => by
      have h2 : ∫ x, ⟪s • U x, u⟫_ℝ ^ 2 = η⁻¹ * ∫ x, ⟪u, U x⟫_ℝ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [real_inner_comm u, inner_smul_right, mul_pow, hs2]
      rw [h2, inv_mul_le_iff₀ hη]
      exact (integral_inner_smul_sq_le hYL hc1 u).trans (hYg u)) (ne_top_of_le_ne_top hEfin hE)
  have h2 : ∑ j, ∫ x, ((√η)⁻¹ * G j x) ^ 2 = η⁻¹ * ∑ j, ∫ x, G j x ^ 2 := by
    simp_rw [mul_pow, integral_const_mul, ← hs, hs2]
    rw [← Finset.mul_sum]
  have h3 (x : Rd d) : (ρ x / η) ^ ((2 : ℝ) / d) * max (ρ x / η - ‖s • U x‖ ^ 2) 0 =
      p * η⁻¹ * (ρ x ^ ((2 : ℝ) / d) * (ρ x * Real.sin (mixAngle N e k x) ^ 2)) := by
    have h4 : ‖s • U x‖ ^ 2 = ρ x / η * Real.cos (mixAngle N e k x) ^ 2 := by
      rw [hU, norm_smul, norm_smul, mul_pow, mul_pow, hY1, Real.sq_sqrt (hρ.nonneg x),
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs2]
      ring
    have h5 : ρ x / η - ρ x / η * Real.cos (mixAngle N e k x) ^ 2 =
        ρ x / η * Real.sin (mixAngle N e k x) ^ 2 := by
      linear_combination -(ρ x / η) * Real.sin_sq_add_cos_sq (mixAngle N e k x)
    have h6 : 0 ≤ ρ x / η * Real.sin (mixAngle N e k x) ^ 2 :=
      mul_nonneg (div_nonneg (hρ.nonneg x) hη.le) (sq_nonneg _)
    rw [h4, h5, max_eq_left h6, Real.div_rpow (hρ.nonneg x) hη.le, hp, neg_div,
      Real.rpow_neg hη.le]
    ring
  have h4 : η * η ^ (-(1 + (2 : ℝ) / d)) = p := by
    rw [hp, neg_add, Real.rpow_add hη, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hη.ne',
      one_mul, neg_div]
  simp_rw [h3] at h1
  rw [integral_const_mul, h2, B_div 1 hρ.nonneg hη] at h1
  have h5 := h.potential_sin_sq_le hd hD
  set T : ℝ := ∫ x, ρ x ^ ((2 : ℝ) / d) * (ρ x * Real.sin (mixAngle N e k x) ^ 2) with hT
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have h6 : P ≤ errJ N ρ G := hD.errJ_parts.2.2.1
  have h7 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left (add_le_add_left hE' _) _)) hη.le
  have h8 : η * (η⁻¹ * (energy U).toReal + C₀ * (η⁻¹ * P) + C₀ * (p * η⁻¹ * T)) =
      (energy U).toReal + C₀ * P + C₀ * p * T := by
    field_simp
  rw [h8, ← mul_assoc, h4] at h7
  have h9 : C₀ * P ≤ C₀ * errJ N ρ G := mul_le_mul_of_nonneg_left h6 hC₀
  have h10 : C₀ * p * T ≤ C₀ * p * (16 * (A + κ) * errJ N ρ G) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

end Round

end Determinant

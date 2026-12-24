/-
One application of the rounding lemma, for one translation length.
-/
module

public import Determinant.RoundStep.Diff
public import Determinant.RoundStep.Pot
public import Determinant.RoundStep.Reduce
public import Determinant.Rounding
public import Determinant.Slack

/-!
# Rounding for one translation length

`exists_one_step`: for every `t ≠ 0` there are `N` orthonormal rows `R` such that `R lam^(-1/2) W`
has almost the energy `B 1 ρ`, and the potential energy of its density error, a high moment of it,
and its differences over the distance `t` are controlled.  The constant does not depend on `t`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

open Rounding

variable {d n N : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- The tests: potential energy, high moment, and the differences in the coordinate directions. -/
def tests (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (κ c t : ℝ) :
    Option (Option (Fin d)) → Test (Rd d) n
  | none => testA N ρ lam W κ
  | some none => testB ρ lam W c
  | some (some j) => testC N ρ lam W (κ * (t ^ 2)⁻¹) (t • ev j)

/-- The state is `L²`. -/
theorem PosState.memLp (h : PosState ρ W lam) (hρ : Admissible ρ G) : MemLp W 2 volume :=
  memLp_of_norm_sq_le hρ h.state.measurable zero_le_one fun x => by rw [h.norm_sq x, one_mul]

/-- The energies of the state and of its slack as traces, and of every field `R lam^(-1/2) W`. -/
theorem exists_trace (hρ : Admissible ρ G) (h : PosState ρ W lam) (hE : energy W ≠ ⊤) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, L.PosSemidef ∧
      (L * Matrix.diagonal lam).trace = (energy W).toReal ∧
      (L * Matrix.diagonal fun i => lam i * (1 - lam i)).trace =
        (energy (slack lam W)).toReal ∧
      ∀ (m : ℕ) (R : Matrix (Fin m) (Fin n) ℝ),
        (L * (Rᵀ * R)).trace = (energy (mulF R (unc lam W))).toReal := by
  have hWL := h.memLp hρ
  obtain ⟨g, hg, -⟩ := exists_hasGrad (memLp_unc (lam := lam) hWL) (energy_scale_ne_top hWL hE _)
  refine ⟨gradMat g, posSemidef_gradMat hg, ?_, ?_, fun m R => (toReal_energy_mulF hg R).symm⟩
  · have h1 := toReal_energy_scale_eq_trace hg fun i => √(lam i)
    rw [scale_unc h.pos] at h1
    rw [h1]
    congr 3
    funext i
    exact (Real.sq_sqrt (h.pos i).le).symm
  · have h1 := toReal_energy_scale_eq_trace hg fun i => √(lam i * (1 - lam i))
    rw [scale_unc_slack h.pos] at h1
    rw [h1]
    congr 3
    funext i
    exact (Real.sq_sqrt (mul_nonneg (h.pos i).le (sub_nonneg.2 (h.state.le_one i)))).symm

/-- The energy of `R lam^(-1/2) W` is finite. -/
theorem energy_mulF_ne_top {m : ℕ} (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (hE : energy W ≠ ⊤) (R : Matrix (Fin m) (Fin n) ℝ) :
    energy (mulF R (unc lam W)) ≠ ⊤ := by
  have hWL := h.memLp hρ
  obtain ⟨g, hg, -⟩ := exists_hasGrad (memLp_unc (lam := lam) hWL) (energy_scale_ne_top hWL hE _)
  exact (hg.clm_apply (matL R)).energy_ne_top

/-- The relative error is bounded, with a bound that depends on the state. -/
theorem abs_qf_le (h : PosState ρ W lam) (M : Matrix (Fin n) (Fin n) ℝ) (x : Rd d) :
    |qf ρ lam W M x| ≤ √(fro M * (∑ i, (lam i)⁻¹) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.qf_sq_le M x)

/-- **The lower bound** for the energy of `R lam^(-1/2) W`. -/
theorem exists_lower (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (N : ℕ), 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), PosState ρ W lam → energy W ≠ ⊤ →
        kp lam * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
          (energy (slack lam W)).toReal) ≤ A * errJ N ρ G →
        ∀ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 →
          B 1 ρ ≤ (energy (mulF R (unc lam W))).toReal +
            C * (∫ x, ρ x ^ ((2 : ℝ) / d) *
              (ρ x / rph N ρ lam W x * qf ρ lam W (dev R lam) x ^ 2)) +
            C * (1 + 2 * (A + (tfConst d 1)⁻¹)) * errJ N ρ G := by
  obtain ⟨C, hC, hlow⟩ := energy_lower hd
  refine ⟨C, hC, fun A N hN ρ G hD n W lam h hE hS R hR => ?_⟩
  have hρ := hD.admissible
  have hWL := h.memLp hρ
  have hg := gram_mulF hR (memLp_unc hWL) (gram_unc h.state.gram h.pos)
  have h1 := hlow ρ G hD.measurable hρ N (mulF R (unc lam W))
    (measurable_mulF R (measurable_unc h.state.measurable)) (memLp_mulF R (memLp_unc hWL))
    (fun u => by
      have h2 := hg u u
      rw [real_inner_self_eq_norm_sq] at h2
      rw [← h2]
      refine le_of_eq (integral_congr_ae (.of_forall fun x => ?_))
      simp only
      rw [real_inner_comm, sq]) (energy_mulF_ne_top hρ h hE R)
  have hm := h.measurable_qf (dev R lam)
  have hb := abs_qf_le h (dev R lam)
  have h2 := integral_missing_le hd hρ h hm hb (h.norm_mulF_sq R)
  have h3 := integral_pot_le hd hN hρ h hm hb
  have h4 := integral_rph_le hd hD h hS
  have h5 := mul_le_mul_of_nonneg_left (grad_le_errJ hd hN hD) hC
  have h6 := mul_le_mul_of_nonneg_left (h2.trans (h3.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h4 zero_le_two) _))) hC
  linarith

/-- The arithmetic of the absorption: `E` energy of the new field, `T` potential energy of the
error, `M` moment, `D` differences. -/
theorem absorb {C₁ C₂ A b J b₀ E E₀ s T M D r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : 0 ≤ A) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hM : 0 ≤ M) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (h1 : E + ((C₂ + 1) * T + (M + (C₂ + 1) * D)) ≤
      E₀ + C₁ * s + C₁ * (r₁ + (J + r₂)) + J)
    (hE₀ : E₀ ≤ b₀ + A * J) (hs : s ≤ A * J) (hr₁ : r₁ ≤ (C₂ + 1) * (A * J))
    (hr₂ : r₂ ≤ (C₂ + 1) * (8 * ((A + 1) * J)))
    (h2 : b₀ ≤ E + C₂ * T + C₂ * (1 + 2 * (A + b)) * J) :
    E ≤ b₀ + (A + C₁ * A + C₁ * ((C₂ + 1) * (9 * A + 8) + 1) + 1 +
        C₂ * (1 + 2 * (A + b))) * J ∧
      T + M + D ≤ (A + C₁ * A + C₁ * ((C₂ + 1) * (9 * A + 8) + 1) + 1 +
        C₂ * (1 + 2 * (A + b))) * J := by
  have h3 := mul_le_mul_of_nonneg_left hs hC₁
  have h4 : C₁ * (r₁ + (J + r₂)) ≤
      C₁ * ((C₂ + 1) * (A * J) + (J + (C₂ + 1) * (8 * ((A + 1) * J)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₁
  have h5 : 0 ≤ C₂ * (1 + 2 * (A + b)) * J := by positivity
  have h6 : 0 ≤ C₂ * T := mul_nonneg hC₂ hT
  have h7 : 0 ≤ C₂ * D := mul_nonneg hC₂ hD
  constructor <;> linarith

/-- **Rounding for one translation length.** -/
theorem exists_one_step (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), IsData N ρ G →
      ∀ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), PosState ρ W lam →
        energy W ≤ ENNReal.ofReal (B 1 ρ + A * errJ N ρ G) →
        kp lam * ((∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) +
          (energy (slack lam W)).toReal) ≤ A * errJ N ρ G →
        ∀ t : ℝ, t ≠ 0 → ∃ R : Matrix (Fin N) (Fin n) ℝ, R * Rᵀ = 1 ∧
          energy (mulF R (unc lam W)) ≤ ENNReal.ofReal (B 1 ρ + K * errJ N ρ G) ∧
          ∫ x, ρ x ^ ((2 : ℝ) / d) *
            (ρ x / rph N ρ lam W x * qf ρ lam W (dev R lam) x ^ 2) ≤ K * errJ N ρ G ∧
          ∫ x, ρ x * qf ρ lam W (dev R lam) x ^ 12 ≤ K * slackMoment ρ lam W ∧
          ∑ j, dform N ρ lam W (dev R lam) (t • ev j) ≤
            ENNReal.ofReal (t ^ 2 * (K * errJ N ρ G)) := by
  obtain ⟨C₁, hC₁, hround⟩ := exists_rounding
  obtain ⟨C₂, hC₂, hlow⟩ := exists_lower hd
  have hb : 0 ≤ (tfConst d 1)⁻¹ := (inv_pos.2 (tfConst_one_pos hd)).le
  set b := (tfConst d 1)⁻¹
  set K := A + C₁ * A + C₁ * ((C₂ + 1) * (9 * A + 8) + 1) + 1 + C₂ * (1 + 2 * (A + b)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun N hN ρ G hD n W lam h hEW hS t ht => ?_⟩
  have hρ := hD.admissible
  have hi := admissible_integrable hρ
  have hE : energy W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEW
  have hJ : 0 < errJ N ρ G := errJ_pos hd hN hD
  set J := errJ N ρ G with hJdef
  have hX := slackMoment_pos hi h
  set X := slackMoment ρ lam W
  have hB : 0 ≤ B 1 ρ := (mul_pos (tfConst_one_pos hd) (integral_rpow_pos hd hN hD)).le
  have ht2 : 0 < t ^ 2 := by positivity
  have hκ : 0 ≤ C₂ + 1 := by linarith
  have hκt : 0 ≤ (C₂ + 1) * (t ^ 2)⁻¹ := by positivity
  have hc : 0 ≤ J / X := by positivity
  obtain ⟨L, hL, hLW, hLs, hLR⟩ := exists_trace hρ h hE
  have hsum : ∑ i, lam i = N := by
    rw [sum_lam_eq h.nonneg hρ.sqrt_memLp h.state, hD.mass]
  obtain ⟨R, hR, hmain⟩ := hround n N lam hN h.state.nonneg h.state.le_one hsum h.frac_pos L hL
    volume (tests N ρ lam W (C₂ + 1) (J / X) t) (fun i => by
      match i with
      | none => exact testA_adm hd hN hρ h hκ
      | some none => exact testB_adm hi h hc
      | some (some j) => exact testC_adm hN hi h hκt _) J hJ
  have hdev : Rᵀ * R - Matrix.diagonal lam = dev R lam := rfl
  have hsym := dev_transpose R lam
  have hEs := ENNReal.toReal_nonneg (a := energy (slack lam W))
  have hSl : 0 ≤ ∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (h.nonneg x) _) (sq_nonneg _)
  have hk := h.kp_pos
  have hP := grad_le_errJ hd hN hD
  have hP0 := grad_nonneg G
  rw [hLR, hLW, hLs, hdev] at hmain
  simp only [Fintype.sum_option, tests] at hmain
  rw [testA_val, testB_val, testB_slack h, div_mul_cancel₀ _ hX.ne'] at hmain
  simp only [testC_val_eq hsym, integral_const_mul] at hmain
  rw [← Finset.mul_sum] at hmain
  set D := ∑ j, ∫ x, dfun N ρ lam W (t • ev j) (qf ρ lam W (dev R lam)) x with hDdef
  set T := ∫ x, ρ x ^ ((2 : ℝ) / d) *
    (ρ x / rph N ρ lam W x * qf ρ lam W (dev R lam) x ^ 2) with hT
  set M := ∫ x, ρ x * qf ρ lam W (dev R lam) x ^ 12 with hM
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => integral_nonneg (dfun_nonneg h hN _ _)
  have hT0 : 0 ≤ T := integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (h.nonneg x) _)
    (mul_nonneg (div_nonneg (h.nonneg x) (h.rph_pos hN x).le) (sq_nonneg _))
  have hM0 : 0 ≤ M := integral_nonneg fun x => mul_nonneg (h.nonneg x)
    ((even_two_mul 6).pow_nonneg _)
  have hr₁ := testA_slack hd hN hρ h hκ
  have hr₂ := testC_slack hN hρ h hE hκt t
  have h1 : kp lam * (∫ x, ρ x ^ ((2 : ℝ) / d) * ‖slack lam W x‖ ^ 2) ≤ A * J := by
    have := mul_nonneg hk.le hEs
    linarith
  have h2 : kp lam * (energy (slack lam W)).toReal ≤ A * J := by
    have := mul_nonneg hk.le hSl
    linarith
  have h3 : kp lam * (∑ j, ∫ x, G j x ^ 2) ≤ J :=
    (mul_le_of_le_one_left hP0 h.kp_le_one).trans hP
  have hEW' : (energy W).toReal ≤ B 1 ρ + A * J :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hEW
  have h4 : (energy (slack lam W)).toReal / √(∑ i, lam i * (1 - lam i)) =
      kp lam * (energy (slack lam W)).toReal := by
    rw [div_eq_inv_mul]
    rfl
  rw [h4] at hmain
  have h5 := absorb (b := b) (J := J) (b₀ := B 1 ρ) (T := T) (M := J / X * M)
    (D := (t ^ 2)⁻¹ * D) hC₁ hC₂ hA hJ.le hT0 (mul_nonneg hc hM0) (by positivity) hb
    (by rw [← mul_assoc]; exact hmain) hEW' h2
    (hr₁.trans (mul_le_mul_of_nonneg_left h1 hκ))
    (hr₂.trans (by
      have h6 : t ^ 2 * ((C₂ + 1) * (t ^ 2)⁻¹ * (8 * kp lam) *
          ((energy (slack lam W)).toReal + ∑ j, ∫ x, G j x ^ 2)) =
          (C₂ + 1) * (8 * (kp lam * (energy (slack lam W)).toReal +
            kp lam * ∑ j, ∫ x, G j x ^ 2)) := by
        field_simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      linarith))
    (hlow A N hN ρ G hD n W lam h hE hS R hR)
  rw [← hK] at h5
  obtain ⟨h7, h8⟩ := h5
  have h9 : 0 ≤ J / X * M := mul_nonneg hc hM0
  have h10 : 0 ≤ (t ^ 2)⁻¹ * D := by positivity
  refine ⟨R, hR, ?_, by linarith, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (energy_mulF_ne_top hρ h hE R)]
    exact ENNReal.ofReal_le_ofReal h7
  · have h11 : J / X * M ≤ K * J := by linarith
    have h12 : J * M ≤ J * (K * X) := by
      calc J * M = J / X * M * X := by field_simp
        _ ≤ K * J * X := mul_le_mul_of_nonneg_right h11 hX.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h12 hJ
  · simp_rw [dform_eq hN hi h hsym]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg (dfun_nonneg h hN _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h11 : (t ^ 2)⁻¹ * D ≤ K * J := by linarith
    rwa [inv_mul_le_iff₀ ht2] at h11

end Determinant.RoundStep

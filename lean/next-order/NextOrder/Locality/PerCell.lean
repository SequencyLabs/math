module

public import NextOrder.Locality.Lower

/-!
# Lemma 6.2: the two-sided bound per cell
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

/-- **Lemma 6.2** (`lem:percell`).  The two-sided bound holds per cell with the constant of the
whole space, and the energies per cell are finite. -/
theorem twoSidedOn_latt (hd : 1 ≤ d) {C : ℝ≥0} (hC : TwoSidedWith d C) {Λ : ℝ} (hΛ : 0 < Λ) :
    TwoSidedOn (latt (d := d) Λ) (cell d Λ) C := by
  intro ρ hρ
  have hBt := (percell_upper hC hΛ hρ le_rfl one_pos).1
  have hPt := hρ.grad
  have hmt := hρ.mass
  have hTt : latInf (latt Λ) ρ ≠ ⊤ := by
    have h := (percell_upper hC hΛ hρ le_rfl one_pos).2
    simp only [Nat.cast_one, one_pow, one_mul] at h
    exact ne_top_of_le_ne_top (by finiteness) h
  set T := (latInf (latt Λ) ρ).toReal with hT
  set B := (bulkOn (cell d Λ) ρ).toReal with hB
  set P := (gradOn (cell d Λ) ρ).toReal with hP
  set m := (∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x)).toReal with hm
  set E : ℝ → ℝ := fun x => (1 + x) * x * (d * 49 / Λ ^ 2) * m with hE
  -- the two inequalities in real numbers, `x = 1 / K`
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have base : ∀ K : ℕ, 1 ≤ K → (0 : ℝ) < K ∧ (0 : ℝ) < ((K ^ 2 : ℕ) : ℝ) ^ d ∧
      ((K ^ 2 + 3 * K : ℕ) : ℝ) ^ d = ((K ^ 2 : ℕ) : ℝ) ^ d * (1 + 3 * (1 / K : ℝ)) ^ d ∧
      ((K ^ 2 + K : ℕ) : ℝ) ^ d = ((K ^ 2 : ℕ) : ℝ) ^ d * (1 + (1 / K : ℝ)) ^ d ∧
      ((K ^ 2 - K : ℕ) : ℝ) ^ d = ((K ^ 2 : ℕ) : ℝ) ^ d * (1 - (1 / K : ℝ)) ^ d ∧
      1 = ((K ^ 2 : ℕ) : ℝ) ^ d * (1 / K : ℝ) ^ (2 * d) ∧
      (1 + 1 / (1 / K : ℝ)) * (d * (7 / (K * Λ)) ^ 2 * m) = E (1 / K) := fun K hK => by
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hK2 : K ≤ K ^ 2 := by nlinarith
    refine ⟨hK0, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mul_pow]; congr 1; push_cast; field_simp
    · rw [← mul_pow]; congr 1; push_cast; field_simp
    · rw [← mul_pow, Nat.cast_sub hK2]; congr 1; push_cast; field_simp
    · rw [pow_mul, ← mul_pow]; push_cast; field_simp; simp
    · simp only [hE]; field_simp; ring
  have up : ∀ K : ℕ, 1 ≤ K → T ≤ (1 + (1 / K : ℝ)) * ((1 + 3 * (1 / K : ℝ)) ^ d *
      (B + C * ((1 + 1 / K) * P + E (1 / K))) + (1 / K : ℝ) ^ (2 * d)) +
        (1 + (1 / K : ℝ)) ^ d * E (1 / K) := fun K hK => by
    obtain ⟨hK0, hN, n₃, n₂, -, h1, hEe⟩ := base K hK
    have hx : (0 : ℝ) < 1 / K := by positivity
    have h := ENNReal.toReal_mono (by finiteness) (percell_upper hC hΛ hρ hK hx).2
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simp only [ENNReal.toReal_mul] at h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simp only [ENNReal.toReal_mul] at h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ENNReal.toReal_one] at h
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← hT, ← hB, ← hP, ← hm, hEe, n₃, n₂] at h
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hN
    rw [mul_left_comm (1 + 1 / (1 / (K : ℝ))), hEe]
    linear_combination (1 + 1 / (K : ℝ)) * h1
  have lo : ∀ K : ℕ, 1 ≤ K → (1 - (1 / K : ℝ)) ^ d * B ≤ (1 + (1 / K : ℝ)) * T +
      (1 + (1 / K : ℝ)) ^ d * E (1 / K) +
        C * ((1 + (1 / K : ℝ)) ^ d * ((1 + 1 / K) * P + E (1 / K))) := fun K hK => by
    obtain ⟨hK0, hN, -, n₂, n₁, -, hEe⟩ := base K hK
    have hx : (0 : ℝ) < 1 / K := by positivity
    have h := ENNReal.toReal_mono (by finiteness) (percell_lower hC hΛ hρ hK hx)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simp only [ENNReal.toReal_mul] at h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.coe_toReal] at h
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← hT, ← hB, ← hP, ← hm, hEe, n₁, n₂] at h
    refine le_of_mul_le_mul_left ((le_of_eq ?_).trans (h.trans (le_of_eq ?_))) hN
    · ring
    · rw [mul_left_comm (1 + 1 / (1 / (K : ℝ))), hEe]
      ring
  have lim : ∀ {f : ℝ → ℝ}, Continuous f →
      Tendsto (fun K : ℕ => f (1 / K : ℝ)) atTop (𝓝 (f 0)) := fun {f} hf =>
    (hf.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have e0 : E 0 = 0 := by simp [hE]
  have r1 : T ≤ B + C * P := by
    have h := ge_of_tendsto (lim (f := fun x => (1 + x) * ((1 + 3 * x) ^ d *
      (B + C * ((1 + x) * P + E x)) + x ^ (2 * d)) + (1 + x) ^ d * E x) (by fun_prop))
      ((eventually_ge_atTop 1).mono up)
    simpa [e0, (show d ≠ 0 by omega)] using h
  have r2 : B ≤ T + C * P := by
    have h := le_of_tendsto_of_tendsto (lim (f := fun x => (1 - x) ^ d * B) (by fun_prop))
      (lim (f := fun x => (1 + x) * T + (1 + x) ^ d * E x + C * ((1 + x) ^ d * ((1 + x) * P + E x)))
        (by fun_prop)) ((eventually_ge_atTop 1).mono lo)
    simpa [e0] using h
  refine ⟨hTt, hBt, ?_⟩
  rw [excOn, abs_le]
  constructor <;> linarith

end NextOrder.Loc

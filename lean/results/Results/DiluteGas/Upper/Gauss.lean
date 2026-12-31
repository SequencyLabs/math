import Results.DiluteGas.Defs

/-! Package C13, first step: the choice of the widths of the Gaussian state (PROOF-2, 5.1). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas
namespace Upper

/-- One mode with frequency `max η t`, where `t = √(λ₊/2)`. -/
theorem mode_le {h η lam : ℝ} (hh : 0 < h) (hη : 0 < η) :
    h ^ 2 / (4 * (h / (2 * max η √(max lam 0 / 2))))
        + lam * (h / (2 * max η √(max lam 0 / 2))) / 2
      ≤ h * (√(max lam 0 / 2) + η / 2) := by
  set t := √(max lam 0 / 2) with ht
  set om := max η t with hom
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hom0 : 0 < om := lt_of_lt_of_le hη (le_max_left _ _)
  have ht2 : t ^ 2 = max lam 0 / 2 := Real.sq_sqrt (by positivity)
  have hlam : lam ≤ 2 * t ^ 2 := by
    rw [ht2]
    linarith [le_max_left lam 0]
  have key : om / 2 + lam / (4 * om) ≤ t + η / 2 := by
    have h1 : om / 2 + lam / (4 * om) ≤ om / 2 + t ^ 2 / (2 * om) := by
      have : lam / (4 * om) ≤ t ^ 2 / (2 * om) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    refine h1.trans ?_
    rcases le_total t η with htη | htη
    · have e : om = η := max_eq_left htη
      rw [e]
      have : t ^ 2 / (2 * η) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have e : om = t := max_eq_right htη
      have htp : 0 < t := lt_of_lt_of_le hη htη
      rw [e]
      have : t ^ 2 / (2 * t) = t / 2 := by field_simp
      rw [this]
      linarith
  have e : h ^ 2 / (4 * (h / (2 * om))) + lam * (h / (2 * om)) / 2
      = h * (om / 2 + lam / (4 * om)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left key hh.le

/-- The powers of `h` used with `η = h^(1/5)` and `τ = h^(4/5)`. -/
theorem pow_facts {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    h * h ^ (1 / 5 : ℝ) = h ^ (6 / 5 : ℝ) ∧ h / h ^ (1 / 5 : ℝ) = h ^ (4 / 5 : ℝ) ∧
      (h ^ (4 / 5 : ℝ)) ^ (3 / 2 : ℝ) = h ^ (6 / 5 : ℝ) ∧
      (h ^ (4 / 5 : ℝ)) ^ 3 / √h ≤ h ^ (6 / 5 : ℝ) ∧ h ^ 2 ≤ h ^ (6 / 5 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : h ^ (1 : ℝ) * h ^ (1 / 5 : ℝ) = h ^ (6 / 5 : ℝ) := by
      rw [← Real.rpow_add hh]; norm_num
    rwa [Real.rpow_one] at this
  · have : h ^ (1 : ℝ) / h ^ (1 / 5 : ℝ) = h ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_sub hh]; norm_num
    rwa [Real.rpow_one] at this
  · rw [← Real.rpow_mul hh.le]; norm_num
  · have e : (h ^ (4 / 5 : ℝ)) ^ 3 / √h = h ^ (19 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num)

/-- The Gaussian state at `X` with frequencies `max (h^(1/5)) t_k`. -/
theorem gauss_step {N : ℕ} {X : Pos N} {Cg CZ h : ℝ} (hN : 1 ≤ N) (hh : 0 < h) (h1 : h ≤ 1)
    (hCZ : 0 ≤ CZ) (lam : Fin N × Fin 3 → ℝ) (Z : ℝ)
    (hZ : Z = ∑ k, √(max (lam k) 0 / 2)) (hZN : Z ≤ CZ * N)
    (Hg : ∀ (v : Fin N × Fin 3 → ℝ) (τ h δ : ℝ), (∀ k, 0 < v k) → (∀ k, 2 * v k ≤ τ) →
      0 ≤ h → 0 < δ →
      ∃ ψ : Pos N → ℂ, Unit1 ψ ∧ Integrable (fun x => ext N x * ‖ψ x‖ ^ 2) ∧
        en h (ext N) Finset.univ ψ ≤ ext N X
          + ∑ k, (h ^ 2 / (4 * v k) + lam k * v k / 2)
          + Cg * (N * τ ^ (3 / 2 : ℝ) + τ ^ 3 * √(N * ∑ k, 1 / (4 * v k))) + δ) :
    ∃ ψ : Pos N → ℂ, Unit1 ψ ∧ Integrable (fun x => ext N x * ‖ψ x‖ ^ 2) ∧
      en h (ext N) Finset.univ ψ ≤ ext N X + h * Z
        + (5 / 2 + max Cg 0 * (1 + √((CZ + 3) / 2))) * (N * h ^ (6 / 5 : ℝ)) := by
  obtain ⟨p1, p2, p3, p4, -⟩ := pow_facts hh h1
  set η : ℝ := h ^ (1 / 5 : ℝ) with hη
  set τ : ℝ := h ^ (4 / 5 : ℝ) with hτ
  set P : ℝ := h ^ (6 / 5 : ℝ) with hP
  have hη0 : 0 < η := Real.rpow_pos_of_pos hh _
  have hη1 : η ≤ 1 := Real.rpow_le_one hh.le h1 (by norm_num)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hh _
  have hP0 : 0 < P := Real.rpow_pos_of_pos hh _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  set t : Fin N × Fin 3 → ℝ := fun k => √(max (lam k) 0 / 2) with ht
  set om : Fin N × Fin 3 → ℝ := fun k => max η (t k) with hom
  have hom0 : ∀ k, 0 < om k := fun k => lt_of_lt_of_le hη0 (le_max_left _ _)
  set v : Fin N × Fin 3 → ℝ := fun k => h / (2 * om k) with hv
  have hv0 : ∀ k, 0 < v k := fun k => div_pos hh (mul_pos two_pos (hom0 k))
  have hvτ : ∀ k, 2 * v k ≤ τ := by
    intro k
    have e : 2 * v k = h / om k := by
      have := (hom0 k).ne'
      simp only [hv]
      field_simp
    rw [e, ← p2]
    exact div_le_div_of_nonneg_left hh.le hη0 (le_max_left _ _)
  obtain ⟨ψ, hψ, hi, he⟩ := Hg v τ h (N * P) hv0 hvτ hh.le (mul_pos hN0 hP0)
  refine ⟨ψ, hψ, hi, he.trans ?_⟩
  have hcard : (Finset.univ : Finset (Fin N × Fin 3)).card = 3 * N := by
    simp [mul_comm]
  have hconst : ∀ c : ℝ, ∑ _k : Fin N × Fin 3, c = 3 * N * c := fun c => by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  -- kinetic and quadratic part
  have hA : ∑ k, (h ^ 2 / (4 * v k) + lam k * v k / 2) ≤ h * Z + 3 / 2 * (N * P) := by
    refine (Finset.sum_le_sum (g := fun k => h * (t k + η / 2))
      fun k _ => mode_le (lam := lam k) hh hη0).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hconst, hZ, ← p1]
    ring
  -- the error term
  have hsumom : ∑ k, om k ≤ (CZ + 3) * N := by
    have h2 : ∑ k, om k ≤ ∑ k, (t k + 1) := Finset.sum_le_sum fun k _ => by
      refine max_le ?_ ?_
      · exact hη1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      · exact le_add_of_nonneg_right zero_le_one
    rw [Finset.sum_add_distrib, hconst, ← hZ] at h2
    linarith
  have hsumv : ∑ k, 1 / (4 * v k) = (∑ k, om k) / (2 * h) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hom0 k).ne'
    have := hh.ne'
    simp only [hv]
    field_simp
    ring
  have hroot : √(N * ∑ k, 1 / (4 * v k)) ≤ N * √((CZ + 3) / 2) / √h := by
    have h2 : (N : ℝ) * ∑ k, 1 / (4 * v k) ≤ (N : ℝ) ^ 2 * ((CZ + 3) / 2) / h := by
      rw [hsumv]
      have : (∑ k, om k) / (2 * h) ≤ (CZ + 3) * N / (2 * h) :=
        div_le_div_of_nonneg_right hsumom (by positivity)
      refine (mul_le_mul_of_nonneg_left this hN0.le).trans (le_of_eq ?_)
      field_simp
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_div' _ hh.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN0.le]
  have hB : (N : ℝ) * τ ^ (3 / 2 : ℝ) + τ ^ 3 * √(N * ∑ k, 1 / (4 * v k))
      ≤ (1 + √((CZ + 3) / 2)) * (N * P) := by
    have h2 : τ ^ 3 * √(N * ∑ k, 1 / (4 * v k)) ≤ √((CZ + 3) / 2) * (N * P) := by
      refine (mul_le_mul_of_nonneg_left hroot (pow_nonneg hτ0.le 3)).trans ?_
      have e : τ ^ 3 * (N * √((CZ + 3) / 2) / √h)
          = (√((CZ + 3) / 2) * N) * (τ ^ 3 / √h) := by ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left p4 (by positivity)
    rw [p3]
    linarith
  have hC : Cg * ((N : ℝ) * τ ^ (3 / 2 : ℝ) + τ ^ 3 * √(N * ∑ k, 1 / (4 * v k)))
      ≤ max Cg 0 * ((1 + √((CZ + 3) / 2)) * (N * P)) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left Cg 0) ?_).trans
      (mul_le_mul_of_nonneg_left hB (le_max_right _ _))
    have := Real.rpow_nonneg hτ0.le (3 / 2 : ℝ)
    positivity
  have e : (5 / 2 + max Cg 0 * (1 + √((CZ + 3) / 2))) * (N * P)
      = 3 / 2 * (N * P) + max Cg 0 * ((1 + √((CZ + 3) / 2)) * (N * P)) + N * P := by ring
  rw [e]
  linarith

end Upper
end Results.DiluteGas

/-
Few particles: a Slater determinant with energy `C N² ∫ |∇√ρ|²`.
-/
module

public import Determinant.Statement
public import Kinetic.Core.Difference
public import Kinetic.Textbook.Main
public import Determinant.Few.Orbitals
public import Determinant.Few.Scale

/-!
# Few particles

`exists_waves`: for every admissible `ρ` of mass `N` and every unit vector `v ∈ ℂ^q` the orbitals
`(ρ/N)^(1/2) e^{2πikF(x_1)} v`, `k = 0, …, N-1`, form a Slater determinant with density `ρ` and
energy at most `2 d (1 + 16π²) N² ∫ |∇√ρ|²`.  Here `F(t)` is `N⁻¹ ∫_{x_1 ≤ t} ρ`.
The case `q = 1` is `few_particles`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- The deformed plane waves with a fixed spin vector `v`. -/
theorem exists_waves {d q N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {v : Cq q} (hv : ‖v‖ = 1)
    {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (hm : ∫ x, ρ x = N) :
    ∃ ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
      slaterKinetic ψ ≤ ENNReal.ofReal
        (2 * d * (1 + 16 * Real.pi ^ 2) * (N : ℝ) ^ 2 * ∑ j, ∫ x, G j x ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have h' := admissible_const_mul h hc
  set P : ℝ := ∑ j, ∫ x, G j x ^ 2 with hP
  have hP0 : 0 ≤ P := sum_integral_sq_nonneg G
  set g : Rd d → ℝ := fun x => √((N : ℝ)⁻¹ * ρ x) with hg
  have hg2 (x : Rd d) : g x ^ 2 = (N : ℝ)⁻¹ * ρ x := Real.sq_sqrt (h'.nonneg x)
  have h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1 := by
    have h2 (x : Rd d) : ‖g x‖ₑ ^ 2 = ENNReal.ofReal ((N : ℝ)⁻¹ * ρ x) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, hg2]
    simp_rw [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal (h.isH1Density.integrable.const_mul _)
      (Filter.Eventually.of_forall h'.nonneg), integral_const_mul, hm, inv_mul_cancel₀ hN0.ne',
      ENNReal.ofReal_one]
  set a : NNReal := (√((N : ℝ)⁻¹ * P)).toNNReal with ha
  have ha2 : (a : ℝ) ^ 2 = (N : ℝ)⁻¹ * P := by
    rw [ha, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hgc : Kinetic.IsGradConst g ((a : ℝ≥0∞) ^ 2) := by
    have h2 := Kinetic.isGradConst_sqrt fun x => (N : ℝ)⁻¹ * ρ x
    rwa [gradCost_eq_ofReal h', sum_integral_sq_const_mul G hc, ← hP, ← ha2,
      ENNReal.ofReal_pow a.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h2
  let i : Fin d := ⟨0, hd⟩
  refine ⟨fun k => wave h'.sqrt_memLp h1 hgc i hv k, ⟨?_, ?_⟩, ?_⟩
  · exact (orthonormal_wave h'.sqrt_memLp h1 hgc i hv).comp _ Fin.val_injective
  · filter_upwards [ae_all_iff.2 fun k : ℕ => norm_wave_sq h'.sqrt_memLp h1 hgc i hv k] with x hx
    simp only [hx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (congrArg _ (hg2 x)).trans (mul_inv_cancel_left₀ hN0.ne' _)
  · calc slaterKinetic (fun k : Fin N => wave h'.sqrt_memLp h1 hgc i hv k)
        ≤ ∑ _k : Fin N, ENNReal.ofReal
            (d * (2 * (1 + 16 * Real.pi ^ 2 * (N : ℝ) ^ 2) * (a : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [dirichlet_eq (Lp.memLp _)]
          refine (dirichlet_wave_le h'.sqrt_memLp h1 hgc i hv k).trans ?_
          have : (k : ℝ) ≤ N := by exact_mod_cast k.2.le
          gcongr
      _ = ENNReal.ofReal
            (N * (d * (2 * (1 + 16 * Real.pi ^ 2 * (N : ℝ) ^ 2) * (a : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul hN0.le, ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (1 : ℝ) + 16 * Real.pi ^ 2 * (N : ℝ) ^ 2 ≤
              (1 + 16 * Real.pi ^ 2) * (N : ℝ) ^ 2 := by
            nlinarith [one_le_pow₀ hN1 (n := 2)]
          have h4 : (N : ℝ) * (d * (2 * (1 + 16 * Real.pi ^ 2 * (N : ℝ) ^ 2) * (a : ℝ) ^ 2)) =
              2 * d * (1 + 16 * Real.pi ^ 2 * (N : ℝ) ^ 2) * P := by
            rw [ha2]
            field_simp
          rw [h4, mul_assoc (2 * (d : ℝ)) _ ((N : ℝ) ^ 2)]
          gcongr

/-- The bound for few particles, by deformation of plane waves in one variable. -/
theorem few_particles {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal (C * (N : ℝ) ^ 2 * ∑ j, ∫ x, G j x ^ 2) :=
  ⟨2 * d * (1 + 16 * Real.pi ^ 2), by positivity, fun _ hN _ _ h hm =>
    exists_waves hd hN (v := EuclideanSpace.single 0 1) (by simp) h hm⟩

end Determinant

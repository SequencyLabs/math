/-
The sharp bound for one spin state, for every number of particles.
-/
module

public import Determinant.Few
public import Determinant.Sharp.Rounds
public import Determinant.Tolerance

/-!
# One spin state

`exists_slater_one`: the bound of `exists_slater_large_data` for large `N`, `few_particles` for the
finitely many other `N`, and a measurable representative of the density.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- The semiclassical energy depends on the class of `ρ` only. -/
theorem B_congr_ae {d : ℕ} (q : ℕ) {ρ ρ' : Rd d → ℝ} (h : ρ =ᵐ[volume] ρ') : B q ρ = B q ρ' := by
  have h1 : ∫ x, ρ x ^ (1 + (2 : ℝ) / d) = ∫ x, ρ' x ^ (1 + (2 : ℝ) / d) :=
    integral_congr_ae (h.mono fun x hx => by simp only [hx])
  unfold B
  rw [h1]

/-- A Slater determinant for `ρ` is one for every density that is equal almost everywhere. -/
theorem IsSlater.congr_ae {d q N : ℕ} {ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))}
    {ρ ρ' : Rd d → ℝ} (h : IsSlater ψ ρ) (hρ : ρ =ᵐ[volume] ρ') : IsSlater ψ ρ' := by
  refine ⟨h.orthonormal, ?_⟩
  filter_upwards [h.density, hρ] with x h1 h2
  rw [h1, h2]

/-- **The sharp bound for one spin state.** -/
theorem exists_slater_one {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
      ∃ ψ : Fin N → Lp (Cq 1) 2 (volume : Measure (Rd d)), IsSlater ψ ρ ∧
        slaterKinetic ψ ≤ ENNReal.ofReal (B 1 ρ + C * errJ N ρ G) := by
  obtain ⟨C, N₀, hC, h1⟩ := exists_slater_large_data hd
  obtain ⟨CF, hCF, hfew⟩ := few_particles (d := d) (by lia)
  refine ⟨C + CF * (N₀ : ℝ) ^ 2, by positivity, fun N hN ρ₀ G hρ₀ hm₀ => ?_⟩
  by_cases hNN : N₀ ≤ N
  · obtain ⟨ρ, hρm, hρ, hρρ⟩ := admissible_exists_measurable hρ₀
    have hB : B 1 ρ = B 1 ρ₀ := B_congr_ae 1 hρρ
    have hJ : errJ N ρ G = errJ N ρ₀ G := by rw [errJ, errJ, hB]
    obtain ⟨ψ, hψ, hE⟩ := h1 N hNN hN ρ G ⟨hρm, hρ, (integral_congr_ae hρρ).trans hm₀⟩
    refine ⟨ψ, hψ.congr_ae hρρ, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hB, hJ]
    have := errJ_nonneg N G hρ₀.nonneg
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨ψ, hψ, hE⟩ := hfew N hN ρ₀ G hρ₀ hm₀
    refine ⟨ψ, hψ, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h2 : (N : ℝ) ≤ N₀ := by exact_mod_cast (not_le.1 hNN).le
    have h3 := errJ_nonneg N G hρ₀.nonneg
    have h4 := grad_le_errJ N G hρ₀.nonneg
    have h5 := sum_integral_sq_nonneg G
    calc CF * (N : ℝ) ^ 2 * ∑ j, ∫ x, G j x ^ 2 ≤ CF * (N₀ : ℝ) ^ 2 * errJ N ρ₀ G := by gcongr
      _ ≤ (C + CF * (N₀ : ℝ) ^ 2) * errJ N ρ₀ G := by
          gcongr
          linarith
      _ ≤ _ := le_add_of_nonneg_left (B_nonneg 1 hρ₀.nonneg)

end Determinant

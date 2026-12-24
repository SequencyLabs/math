/-
Real unit fields with a small Gram matrix and controlled energy, from the theorem on mixed states.
-/
module

public import Determinant.Source.Diagonal
public import Determinant.Source.Field

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
open Kinetic.Textbook

namespace Determinant

/-- `ρ / θ` is an admissible density if `ρ` is. -/
theorem admissible_div {d : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) {θ : ℝ}
    (hθ : 0 < θ) : Admissible (fun x => ρ x / θ) fun j x => (√θ)⁻¹ * G j x := by
  have h1 : (fun x => √(ρ x / θ)) = fun x => (√θ)⁻¹ * √(ρ x) := by
    funext x
    rw [Real.sqrt_div (h.nonneg x), div_eq_inv_mul]
  refine ⟨fun x => div_nonneg (h.nonneg x) hθ.le, ?_, fun j => (h.grad_memLp j).const_mul _, ?_⟩
  · rw [h1]
    exact h.sqrt_memLp.const_mul _
  · rw [h1]
    intro j φ hφ hc
    have h2 := h.isWeakGradient j φ hφ hc
    simp_rw [smul_eq_mul, mul_left_comm _ (√θ)⁻¹, integral_const_mul]
    simp_rw [smul_eq_mul] at h2
    rw [h2, mul_neg]

/-- `B(ρ / θ) = θ^(-(1 + 2/d)) B(ρ)`. -/
theorem B_div {d : ℕ} (q : ℕ) {ρ : Rd d → ℝ} (h : ∀ x, 0 ≤ ρ x) {θ : ℝ} (hθ : 0 < θ) :
    B q (fun x => ρ x / θ) = θ ^ (-(1 + (2 : ℝ) / d)) * B q ρ := by
  have h1 (x : Rd d) : (ρ x / θ) ^ (1 + (2 : ℝ) / d) =
      θ ^ (-(1 + (2 : ℝ) / d)) * ρ x ^ (1 + (2 : ℝ) / d) := by
    rw [Real.div_rpow (h x) hθ.le, Real.rpow_neg hθ.le, div_eq_inv_mul]
  simp_rw [B, h1, integral_const_mul]
  ring

/-- The density of `γ` in terms of the functions `√(θ λ_i) ψ_i`. -/
theorem hasSum_orb {d : ℕ} {γ : DensityMatrix d 1} {ρ : Rd d → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hγ : γ.HasDensity fun x => ρ x / θ) :
    ∀ᵐ x, HasSum (fun i => ‖orb γ.ψ (fun i => θ * γ.occ i) i x‖ ^ 2) (ρ x) := by
  refine hγ.mono fun x hx => ?_
  have h1 := hx.mul_left θ
  rw [mul_div_cancel₀ _ hθ.ne'] at h1
  refine h1.congr_fun fun i => ?_
  rw [norm_orb_sq fun i => mul_nonneg hθ.le (γ.occ_nonneg i), mul_assoc]

/-- For every `θ ∈ (0,1]` the density `ρ` is `|Y|²` for a real vector field `Y` with finitely many
components, whose Gram matrix is diagonal with entries at most `θ + τ` and whose energy is at most
`θ^(-2/d) B(ρ) + C ∫ |∇√ρ|²`. -/
theorem source {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G → ∀ τ : ℝ, 0 < τ →
      ∃ (n : ℕ) (Y : Rd d → Vec n) (lam : Fin n → ℝ), Measurable Y ∧ (∀ x, ‖Y x‖ = √(ρ x)) ∧
        (∀ i j, ∫ x, Y x i * Y x j = if i = j then lam i else 0) ∧
        (∀ i, 0 ≤ lam i ∧ lam i ≤ θ + τ) ∧
        energy Y ≤ ENNReal.ofReal (θ ^ (-(2 : ℝ) / d) * B 1 ρ + C * ∑ j, ∫ x, G j x ^ 2) := by
  obtain ⟨C, hC⟩ := upper d hd
  refine ⟨|C|, abs_nonneg C, fun θ hθ _ ρ G hρm hρ τ hτ => ?_⟩
  obtain ⟨γ, hγ, hfin, hle⟩ := hC 1 le_rfl _ _ (admissible_div hρ hθ)
  set w : ℕ → ℝ := fun i => θ * γ.occ i with hwdef
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg hθ.le (γ.occ_nonneg i)
  have hwθ (i : ℕ) : w i ≤ θ := mul_le_of_le_one_right hθ.le (γ.occ_le_one i)
  have hws : Summable w := γ.summable_occ.mul_left θ
  have hs := hasSum_orb hθ hγ
  -- the number of orbitals that are kept
  obtain ⟨m, hm⟩ : ∃ m, ∑' i, ENNReal.ofReal (w (i + m)) ≤ ENNReal.ofReal τ := by
    have h1 : ∑' i, ENNReal.ofReal (w i) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hw hws]; exact ENNReal.ofReal_ne_top
    exact ((ENNReal.tendsto_sum_nat_add _ h1).eventually_le_const
      (ENNReal.ofReal_pos.2 hτ)).exists
  have hn : ∀ᵐ x, ‖field γ.ψ w ρ m x‖ = √(ρ x) := hs.mono fun x hx => norm_field hx m
  have hW : MemLp (field γ.ψ w ρ m) 2 volume :=
    MemLp.mono hρ.sqrt_memLp (aestronglyMeasurable_field hρm.aemeasurable m)
      (hn.mono fun x hx => by rw [hx]; exact le_abs_self _)
  obtain ⟨n, Y, lam, h1, h2, h3, h4, h5⟩ := exists_diagonal hW hρm hn
    (integral_inner_field_sq_le γ.orthonormal hw hθ hτ hwθ hs hρm.aemeasurable hm)
    (sum_diffSq_field_le hw hs m)
  refine ⟨n, Y, lam, h1, h2, h3, h4, h5.trans ?_⟩
  have e1 : ∑' i, ENNReal.ofReal (w i) * dirichlet (γ.ψ i) = ENNReal.ofReal θ * γ.kinetic := by
    rw [DensityMatrix.kinetic, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [hwdef, ENNReal.ofReal_mul hθ.le, mul_assoc]
  rw [e1, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hθ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set S : ℝ := ∑ j, ∫ x, G j x ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have e2 : ∑ j, ∫ x, ((√θ)⁻¹ * G j x) ^ 2 = θ⁻¹ * S := by
    simp_rw [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hθ.le]
    rw [← Finset.mul_sum]
  have e3 : θ * θ ^ (-(1 + (2 : ℝ) / d)) = θ ^ (-(2 : ℝ) / d) := by
    rw [← Real.rpow_one_add' hθ.le]
    · congr 1; ring
    · have h6 : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
      have h7 : 1 + -(1 + (2 : ℝ) / d) = -(2 / d) := by ring
      rw [h7]
      exact neg_ne_zero.2 (by positivity)
  rw [B_div 1 hρ.nonneg hθ, e2] at hle
  calc θ * γ.kinetic.toReal ≤ θ * (θ ^ (-(1 + (2 : ℝ) / d)) * B 1 ρ + C * (θ⁻¹ * S)) := by gcongr
    _ = θ * θ ^ (-(1 + (2 : ℝ) / d)) * B 1 ρ + C * S := by field_simp
    _ ≤ θ ^ (-(2 : ℝ) / d) * B 1 ρ + |C| * S := by
        rw [e3]
        gcongr
        exact le_abs_self C

end Determinant

import Results.Wall.AmpSmall.Basic

/-! Reduction to unit orthogonal orbitals. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.AmpSmallAux

/-- A bound for unit orthogonal pairs gives the bound for all pairs. -/
lemma reduce_unit {E 𝒦 : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] (U : E →L⋆[ℂ] E →L⋆[ℂ] 𝒦)
    (anti : ∀ f g, U f g = -U g f) (P Q : E → Prop) (Psmul : ∀ f, P f → ∀ c : ℂ, P (c • f))
    (Psub : ∀ f g, P f → P g → P (f - g)) (Qsmul : ∀ f, Q f → ∀ c : ℂ, Q (c • f))
    (M : ℝ) (hhm : 0 ≤ M)
    (core : ∀ f g : E, ‖f‖ = 1 → ‖g‖ = 1 → (inner ℂ f g : ℂ) = 0 → P f → P g → Q f →
      ‖U f g‖ ≤ M)
    (f g : E) (hf : P f) (hg : P g) (horth : Q f) : ‖U f g‖ ≤ M * ‖f‖ * ‖g‖ := by
  by_cases hf0 : f = 0
  · subst hf0
    simp
  have nf0 : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf0
  obtain ⟨f₁, hf₁⟩ : ∃ u : E, u = (‖f‖⁻¹ : ℂ) • f := ⟨_, rfl⟩
  have nf₁ : ‖f₁‖ = 1 := by
    rw [hf₁, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ nf0]
  have sf₁ : P f₁ := hf₁ ▸ Psmul _ hf _
  have of₁ : Q f₁ := hf₁ ▸ Qsmul _ horth _
  have ff : f = (‖f‖ : ℂ) • f₁ := by
    rw [hf₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 nf0), one_smul]
  obtain ⟨α, hα⟩ : ∃ a : ℂ, a = inner ℂ f₁ g := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ u : E, u = g - α • f₁ := ⟨_, rfl⟩
  have o2 : (inner ℂ f₁ g₂ : ℂ) = 0 := by
    rw [hg₂, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, nf₁]
    simp [hα]
  have le2 : ‖g₂‖ ≤ ‖g‖ := by
    have o3 : (inner ℂ g₂ (α • f₁) : ℂ) = 0 := by
      rw [inner_smul_right, inner_eq_zero_symm.1 o2, mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g₂ (α • f₁) o3
    rw [show g₂ + α • f₁ = g by rw [hg₂]; abel] at h1
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by nlinarith [mul_self_nonneg ‖α • f₁‖])
  have self : U f₁ f₁ = 0 := by
    have h1 : U f₁ f₁ + U f₁ f₁ = 0 := by
      nth_rw 1 [anti f₁ f₁]
      exact neg_add_cancel _
    rw [← two_smul ℂ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have Ug : U f₁ g = U f₁ g₂ := by
    rw [hg₂, map_sub, map_smulₛₗ, self, smul_zero, sub_zero]
  have bound : ‖U f₁ g‖ ≤ M * ‖g‖ := by
    rw [Ug]
    by_cases g0 : g₂ = 0
    · rw [g0, map_zero, norm_zero]
      exact mul_nonneg hhm (norm_nonneg _)
    have ng0 : ‖g₂‖ ≠ 0 := norm_ne_zero_iff.2 g0
    obtain ⟨g₁, hg₁⟩ : ∃ u : E, u = (‖g₂‖⁻¹ : ℂ) • g₂ := ⟨_, rfl⟩
    have ng₁ : ‖g₁‖ = 1 := by
      rw [hg₁, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ng0]
    have sg₁ : P g₁ := hg₁ ▸ Psmul _ (hg₂ ▸ Psub _ _ hg (Psmul _ sf₁ _)) _
    have o1 : (inner ℂ f₁ g₁ : ℂ) = 0 := by rw [hg₁, inner_smul_right, o2, mul_zero]
    have gg : g₂ = (‖g₂‖ : ℂ) • g₁ := by
      rw [hg₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ng0), one_smul]
    have h1 := core f₁ g₁ nf₁ ng₁ o1 sf₁ sg₁ of₁
    rw [gg, map_smulₛₗ, norm_smul, RingHomIsometric.norm_map, Complex.norm_real, norm_norm,
      mul_comm M]
    exact mul_le_mul le2 h1 (norm_nonneg _) (norm_nonneg _)
  have Uf : ‖U f g‖ = ‖f‖ * ‖U f₁ g‖ := by
    conv_lhs => rw [ff]
    rw [map_smulₛₗ, smul_apply, norm_smul, RingHomIsometric.norm_map,
      Complex.norm_real, norm_norm]
  rw [Uf]
  refine (mul_le_mul_of_nonneg_left bound (norm_nonneg f)).trans_eq ?_
  ring

end Results.Wall.AmpSmallAux

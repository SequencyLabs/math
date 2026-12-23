/-
Kinetic energy at prescribed density: the local upper bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Upper.LocalAux
public import Kinetic.Core.Bessel

/-!
# The local upper bound (`notes/proof/UPPER.md`, Theorem U18 and Corollary U19)

* `IsLocalFamily ψ ρ`: the functions `ψ_i` are measurable and uniformly bounded, satisfy Bessel's
  inequality on `L¹ ∩ L²`, and have the density `ρ`.
* `local_upper_bound` is Theorem U18, from the statements of `Kinetic/Upper/LocalAux.lean`.
* `local_upper_bound_scaled` is Corollary U19: the same with the density `K^d (R₀ + d₀)`.

The family does not depend on the cutoff `χ`.  The constant depends on `d` only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-- Measurable, uniformly bounded functions `ψ_i` with Bessel's inequality on `L¹ ∩ L²` and
`∑ |ψ_i|² = ρ` almost everywhere. -/
structure IsLocalFamily {κ : Type} (ψ : κ → Pos d → ℂ) (ρ : Pos d → ℝ) : Prop where
  measurable : ∀ i, Measurable (ψ i)
  bounded : ∃ M : ℝ, ∀ i x, ‖ψ i x‖ ≤ M
  bessel : ∀ g : Pos d → ℂ, Integrable g → MemLp g 2 →
    ∑' i, ‖∫ x, conj (ψ i x) * g x‖ₑ ^ 2 ≤ ∫⁻ x, ‖g x‖ₑ ^ 2
  density : ∀ᵐ x, ∑' i, ‖ψ i x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)

theorem IsLocalFamily.memLp_mul {κ : Type} {ψ : κ → Pos d → ℂ} {ρ : Pos d → ℝ}
    (h : IsLocalFamily ψ ρ) {χ : Pos d → ℝ} (hχ : MemLp χ 2) (i : κ) :
    MemLp (fun x => (χ x : ℂ) * ψ i x) 2 := by
  obtain ⟨M, hM⟩ := h.bounded
  refine MemLp.of_le_mul (c := M) hχ
    (hχ.ofReal.aestronglyMeasurable.mul (h.measurable i).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM i x) (norm_nonneg _)

/-- **Theorem U18 (local upper bound).** -/
theorem local_upper_bound (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ (d₀ : Pos d → ℝ) (A : ℝ≥0∞), IsDatum d₀ A →
    ∃ (κ : Type) (_ : Countable κ) (ψ : κ → Pos d → ℂ),
      IsLocalFamily ψ (fun x => constR0 d + d₀ x) ∧
        ∀ (χ : Pos d → ℝ) (B : ℝ≥0∞), IsCutoff χ B →
          ∑' i, dirichlet (fun x => (χ x : ℂ) * ψ i x) ≤
            ENNReal.ofReal (tfConst d) * (∫⁻ x, ENNReal.ofReal (χ x) ^ 2 *
              ENNReal.ofReal (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ))) + C * (B + A) := by
  obtain ⟨C₁, h1⟩ := lintegral_trial_diff_le hd
  obtain ⟨C₂, h2⟩ := lintegral_trialE_le hd
  refine ⟨C₁ + C₂, fun d₀ A hA => ?_⟩
  obtain ⟨w, hw⟩ := hA.exists_trialData hd
  obtain ⟨κ, hκ, ψ, p1, p2, p3, p4, p5⟩ := (isBesselField_trialField hd hw.ball).exists_orbitals
  have hψ : IsLocalFamily ψ (fun x => constR0 d + d₀ x) :=
    ⟨p1, p2, p3, by
      filter_upwards [hw.density] with x hx
      rw [p4, hx]⟩
  refine ⟨κ, hκ, ψ, hψ, fun χ B hχ => ?_⟩
  obtain ⟨a', ha', h3⟩ := h1 w d₀ A hw χ B hχ
  have h4 : ∑' i, dirichlet (fun x => (χ x : ℂ) * ψ i x) ≤
      ENNReal.ofReal (4 * π ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2 * trialE w x)) +
        C₁ * (B + A) := by
    refine tsum_dirichlet_le_of_error (fun i => hψ.memLp_mul hχ.memLp i) ha' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine le_of_eq_of_le ?_ (h3 t ht.1 ht.2)
    have e : ∀ l, ∑' i, diffSq (fun x => (χ x : ℂ) * ψ i x) (stepVec d t l) =
        ∫⁻ x, ∑ i, ‖(χ (x + stepVec d t l) : ℂ) • trialField w i (x + stepVec d t l) -
            (χ x : ℂ) • trialField w i x‖ₑ ^ 2 := fun l => p5 χ hχ.measurable _
    rw [← Finset.sum_congr rfl fun l _ => e l]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  refine h4.trans ((add_le_add_left (h2 w d₀ A hw χ B hχ) _).trans (le_of_eq ?_))
  push_cast
  ring

/-- The dilated datum `d₀(·/K)`. -/
theorem IsDatum.dilate {d₀ : Pos d → ℝ} {A : ℝ≥0∞} (h : IsDatum d₀ A) {K : ℝ} (hK : 0 < K) :
    IsDatum (fun x => d₀ (K⁻¹ • x)) (ENNReal.ofReal (K ^ d / K ^ 2) * A) where
  measurable := h.measurable.comp (measurable_const_smul _)
  memLp := memLp_comp_dilation h.memLp (inv_pos.2 hK)
  abs_le _ := h.abs_le _
  gradConst := h.gradConst.comp_dilation_inv hK
  ne_top := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne_top

/-- The dilated cutoff `χ(·/K)`. -/
theorem IsCutoff.dilate {χ : Pos d → ℝ} {B : ℝ≥0∞} (h : IsCutoff χ B) {K : ℝ} (hK : 0 < K) :
    IsCutoff (fun x => χ (K⁻¹ • x)) (ENNReal.ofReal (K ^ d / K ^ 2) * B) where
  measurable := h.measurable.comp (measurable_const_smul _)
  nonneg _ := h.nonneg _
  le_one _ := h.le_one _
  memLp := memLp_comp_dilation h.memLp (inv_pos.2 hK)
  gradConst := h.gradConst.comp_dilation_inv hK
  ne_top := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne_top

theorem enorm_sqrt_ofReal_sq {a : ℝ} (ha : 0 ≤ a) : ‖((√a : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal a := by
  rw [← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]

/-- The dilated family `K^{d/2} ψ_i(K x)` has the density `K^d ρ(K x)`. -/
theorem IsLocalFamily.dilate {κ : Type} {ψ : κ → Pos d → ℂ} {ρ : Pos d → ℝ}
    (h : IsLocalFamily ψ ρ) {K : ℝ} (hK : 0 < K) :
    IsLocalFamily (fun i x => ((√(K ^ d) : ℝ) : ℂ) * ψ i (K • x))
      (fun x => K ^ d * ρ (K • x)) where
  measurable i := ((h.measurable i).comp (measurable_const_smul K)).const_mul _
  bounded := by
    obtain ⟨M, hM⟩ := h.bounded
    refine ⟨‖((√(K ^ d) : ℝ) : ℂ)‖ * M, fun i x => ?_⟩
    rw [norm_mul]
    gcongr
    exact hM i _
  bessel g h1 h2 := by
    have hKd : 0 < K ^ d := pow_pos hK d
    have hK' := inv_pos.2 hK
    have e1 : ∀ i, ∫ x, conj (((√(K ^ d) : ℝ) : ℂ) * ψ i (K • x)) * g x =
        ((√(K ^ d) : ℝ) : ℂ) * (((K ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ y, conj (ψ i y) * g (K⁻¹ • y) := fun i => by
      have h3 := Measure.integral_comp_smul (volume : Measure (Pos d))
        (fun y => conj (ψ i y) * g (K⁻¹ • y)) K
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hKd), Complex.real_smul] at h3
      rw [mul_assoc, ← h3, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_ofReal, inv_smul_smul₀ hK.ne']
      ring
    have h3 := h.bessel (fun y => g (K⁻¹ • y)) (h1.comp_smul hK'.ne')
      (memLp_comp_dilation h2 hK')
    have h4 : ∫⁻ y, ‖g (K⁻¹ • y)‖ₑ ^ 2 = ENNReal.ofReal (K ^ d) * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      rw [lintegral_comp_dilation (fun x => ‖g x‖ₑ ^ 2) hK', inv_pow, inv_inv]
    simp_rw [e1, eNorm_mul, mul_pow, ENNReal.tsum_mul_left]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [h4, enorm_sqrt_ofReal_sq hKd.le, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← mul_assoc, ← ENNReal.ofReal_mul hKd.le, ← ENNReal.ofReal_mul (by positivity)]
    have e2 : K ^ d * (K ^ d)⁻¹ ^ 2 * K ^ d = 1 := by field_simp
    rw [e2, ENNReal.ofReal_one, one_mul]
  density := by
    filter_upwards [ae_comp_dilation h.density hK] with x hx
    simp_rw [eNorm_mul, mul_pow, ENNReal.tsum_mul_left]
    rw [hx, enorm_sqrt_ofReal_sq (pow_pos hK d).le, ← ENNReal.ofReal_mul (pow_pos hK d).le]

/-- **Corollary U19 (every scale).** -/
theorem local_upper_bound_scaled (hd : 1 ≤ d) : ∃ C : ℝ≥0, ∀ (d₀ : Pos d → ℝ) (A : ℝ≥0∞),
    IsDatum d₀ A → ∀ K : ℝ, 0 < K →
      ∃ (κ : Type) (_ : Countable κ) (ψ : κ → Pos d → ℂ),
        IsLocalFamily ψ (fun x => K ^ d * (constR0 d + d₀ x)) ∧
          ∀ (χ : Pos d → ℝ) (B : ℝ≥0∞), IsCutoff χ B →
            ∑' i, dirichlet (fun x => (χ x : ℂ) * ψ i x) ≤
              ENNReal.ofReal (tfConst d) * (∫⁻ x, ENNReal.ofReal (χ x) ^ 2 *
                ENNReal.ofReal (K ^ d * (constR0 d + d₀ x)) ^ (1 + 2 / (d : ℝ))) +
                  C * (ENNReal.ofReal (K ^ d) * (B + A)) := by
  obtain ⟨C, hC⟩ := local_upper_bound hd
  refine ⟨C, fun d₀ A hA K hK => ?_⟩
  obtain ⟨κ, hκ, ψ, h1, h2⟩ := hC _ _ (hA.dilate hK)
  have hKd : 0 < K ^ d := pow_pos hK d
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h3 := h1.dilate hK
  simp only [inv_smul_smul₀ hK.ne'] at h3
  refine ⟨κ, hκ, _, h3, fun χ B hχ => ?_⟩
  have h4 := h2 _ _ (hχ.dilate hK)
  have e1 : ∀ i, dirichlet (fun x => (χ x : ℂ) * (((√(K ^ d) : ℝ) : ℂ) * ψ i (K • x))) =
      ENNReal.ofReal (K ^ 2) * dirichlet (fun x => (χ (K⁻¹ • x) : ℂ) * ψ i x) := fun i => by
    rw [← dirichlet_dilation _ hK, ← enorm_sqrt_ofReal_sq hKd.le, ← dirichlet_const_smul]
    congr 1
    funext x
    rw [inv_smul_smul₀ hK.ne', smul_eq_mul]
    ring
  have e2 : ∫⁻ x, ENNReal.ofReal (χ (K⁻¹ • x)) ^ 2 *
      ENNReal.ofReal (constR0 d + d₀ (K⁻¹ • x)) ^ (1 + 2 / (d : ℝ)) = ENNReal.ofReal (K ^ d) *
        ∫⁻ x, ENNReal.ofReal (χ x) ^ 2 * ENNReal.ofReal (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ)) := by
    rw [lintegral_comp_dilation (fun x => ENNReal.ofReal (χ x) ^ 2 *
      ENNReal.ofReal (constR0 d + d₀ x) ^ (1 + 2 / (d : ℝ))) (inv_pos.2 hK), inv_pow, inv_inv]
  have e3 : ∀ y : ℝ, ENNReal.ofReal (K ^ d * y) ^ (1 + 2 / (d : ℝ)) =
      ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (K ^ d) * ENNReal.ofReal y ^ (1 + 2 / (d : ℝ)) := by
    intro y
    rw [ENNReal.ofReal_mul hKd.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos hKd, ← ENNReal.ofReal_mul (sq_nonneg K)]
    congr 2
    rw [← Real.rpow_natCast K d, ← Real.rpow_mul hK.le, ← Real.rpow_natCast K 2,
      ← Real.rpow_add hK]
    congr 1
    push_cast
    field_simp
    ring
  have e4 : ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (K ^ d / K ^ 2) = ENNReal.ofReal (K ^ d) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg K), mul_div_cancel₀ _ (by positivity)]
  simp_rw [e1, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
  rw [e2]
  simp_rw [e3]
  rw [← e4, mul_add]
  congr 1
  · rw [mul_left_comm]
    congr 1
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_congr fun x => by ring
  · ring

end Kinetic

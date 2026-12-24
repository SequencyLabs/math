module

public import NextOrder.Det.Periodic.Rounding
public import NextOrder.Assembly.Cell
public import NextOrder.Assembly.Cutoffs

/-!
# Finite energy per cell implies finite mass per cell

Let `0 ≤ γ ≤ 1` commute with the lattice.  The part of its mass per cell with momenta `|p| ≥ 1` is
at most the energy per cell.  The part with bounded momenta is at most the number of states with
these momenta per cell, which is finite.  So the mass per cell is finite if the energy is
(`mu_ne_top`), and the theorem in `Main.lean` needs no hypothesis on the density.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.PerDet

/-- `‖γ^{1/2} f‖ ≤ ‖f‖` for `0 ≤ γ ≤ 1`. -/
theorem enorm_opSqrt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {γ : E →L[ℂ] E} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (f : E) : ‖opSqrt γ f‖ₑ ≤ ‖f‖ₑ := by
  have h2 := form_nonneg (N := 1 - γ) (sub_nonneg.2 h1) f
  rw [sub_apply, inner_sub_right, Complex.sub_re, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    ← norm_sqrt_sq h0] at h2
  have h3 : (((‖f‖ : ℝ) : ℂ) ^ 2).re = ‖f‖ ^ 2 := by norm_cast
  have h4 : 0 ≤ ‖f‖ ^ 2 - ‖opSqrt γ f‖ ^ 2 := h3 ▸ h2
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (sub_nonneg.1 h4))

variable {d : ℕ} {κ : Type}

/-- `‖f‖² ≤ ‖χ(-i∇) f‖² + ∫ |∇f|²`, because `χ(p) = 1` for `|p| ≤ 1`. -/
theorem enorm_sq_le_cut (C : Cut d 0) (f : L2 d) :
    ‖f‖ₑ ^ 2 ≤ ‖opP 1 C.χ f‖ₑ ^ 2 + dirichlet (f : Pos d → ℂ) := by
  have nF (g : L2 d) : ‖g‖ₑ ^ 2 = ∫⁻ ζ, ‖(𝓕 g : L2 d) ζ‖ₑ ^ 2 := by
    rw [← lp_enorm_sq, ← ofReal_norm_sq, ← ofReal_norm_sq, Lp.norm_fourier_eq]
  have hm : MemLp (fun ζ : Pos d => (C.χ ((2 * Real.pi * 1) • ζ) : ℂ)) ∞ volume := by
    refine memLp_top_of_bound (C := 1) ?_ (.of_forall fun ζ => ?_)
    · have := C.χ_smooth.continuous
      exact (by fun_prop : Continuous fun ζ : Pos d =>
        (C.χ ((2 * Real.pi * 1) • ζ) : ℂ)).aestronglyMeasurable
    · have := C.χ_mem ((2 * Real.pi * 1) • ζ)
      rw [Complex.norm_real, Real.norm_of_nonneg this.1]
      exact this.2
  have m1 : Measurable fun ζ => ‖(𝓕 (opP 1 C.χ f) : L2 d) ζ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2
  rw [dirichlet_eq_fourier, nF f, nF (opP 1 C.χ f), ← lintegral_add_left m1]
  refine lintegral_mono_ae ?_
  filter_upwards [fourier_fourierMul_ae hm f] with ζ h
  rw [show (𝓕 (opP 1 C.χ f) : L2 d) ζ = _ from h]
  rcases le_total ‖(2 * Real.pi * 1) • ζ‖ C.K with hζ | hζ
  · rw [C.χ_eq _ hζ]
    simp
  · refine le_add_left (le_mul_of_one_le_left bot_le ?_)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : C.K ≤ 2 * Real.pi * ‖ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_one] at hζ
      exact hζ
    have h2 := C.gap
    have h3 : C.K ^ 2 ≤ (2 * Real.pi * ‖ζ‖) ^ 2 := by
      have := C.K_pos
      gcongr
    linarith

/-- The number of states per cell with bounded momenta is finite. -/
theorem mu_opP_ne_top (C : Cut d 0) {Λ : ℝ} (hΛ : 0 < Λ) [Countable κ]
    (b : HilbertBasis κ ℂ (L2 d)) : mu b (opP 1 C.χ) (Geom.cell d (.periodic Λ)) ≠ ⊤ := by
  have hQ := isTiling_iff_loc.2 (Loc.isTiling_geomCell (d := d) hΛ)
  have hb := Loc.isBounded_geomCell (d := d) Λ
  have h1 := Asm.tsum_frame_eq hQ b (Asm.represents_pt C one_pos) (B := 1) fun _ _ => rfl
  have h2 (x : Pos d) : ‖pt 1 x C.χS‖ₑ = ‖pt 1 0 C.χS‖ₑ := by
    have := Asm.pt_covariant 1 C.χS x 0
    rw [zero_add] at this
    rw [this, ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  have h3 : mu b (opP 1 C.χ) (Geom.cell d (.periodic Λ)) =
      ‖pt 1 0 C.χS‖ₑ ^ 2 * volume (Geom.cell d (.periodic Λ)) := by
    rw [← setLIntegral_const, ← setLIntegral_congr_fun
      (Loc.isTiling_geomCell hΛ).measurableSet fun x _ => congrArg (· ^ 2) (h2 x)]
    refine (tsum_congr fun k => ?_).trans h1
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
    rfl
  rw [h3]
  exact ENNReal.mul_ne_top (by finiteness) hb.measure_lt_top.ne

/-- **Finite energy per cell implies finite mass per cell**, for `0 ≤ γ ≤ 1` that commute with the
lattice. -/
theorem mu_ne_top {Λ : ℝ} (hΛ : 0 < Λ) [Countable κ] (b : HilbertBasis κ ℂ (L2 d))
    {γ : L2 d →L[ℂ] L2 d} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hc : CommLatt Λ γ)
    (hE : muGrad b (opSqrt γ) (Geom.cell d (.periodic Λ)) ≠ ⊤) :
    mu b (opSqrt γ) (Geom.cell d (.periodic Λ)) ≠ ⊤ := by
  have hS : CommLatt Λ (opSqrt γ) := fun a f => Loc.opSqrt_shift h0 (hc a) f
  obtain ⟨C⟩ := Op.exists_cut d (B := 0) le_rfl
  set Q := Geom.cell d (.periodic Λ)
  have hχ : CommLatt Λ (opP 1 C.χ : L2 d →L[ℂ] L2 d) := fun _ _ => (shift_fourierMul _ _ _).symm
  have h2 : mu b (opP 1 C.χ ∘L opSqrt γ) Q ≤ mu b (opP 1 C.χ) Q := by
    rw [mu_adjoint_cell hΛ (hχ.comp hS), mu_adjoint_cell hΛ hχ, ContinuousLinearMap.adjoint_comp,
      (IsSelfAdjoint.of_nonneg (opSqrt_nonneg γ)).adjoint_eq]
    exact tsum_le_tsum fun k => by
      rw [ContinuousLinearMap.comp_apply]
      gcongr
      exact enorm_opSqrt_le h0 h1 _
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top (mu_opP_ne_top C hΛ b) h2, hE⟩) ?_
  rw [mu, mu, muGrad, ← tsum_add]
  exact tsum_le_tsum fun k => enorm_sq_le_cut C _

end NextOrder.PerDet

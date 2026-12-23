module

public import NextOrder.Dynamics.WellPosed
public import NextOrder.Dynamics.SigmaInvariant
public import NextOrder.Locality.LocalGrad
public import NextOrder.Locality.Smooth

/-!
# The gradient term of a density of the class, in terms of the potential

For `ρ` in one of the two classes `P(ρ) = ∫ |∇√ρ|²` with the classical gradient (`gradE_eq`), it is
finite, and it is positive unless `ρ` is constant.  With `ρ = L₀ W^{d/2}`:
`|∇√ρ|² = (d²/16) L₀ W^{d/2-2} |∇W|²` (`norm_gradient_sqrt_sq`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

theorem contDiff_sqrt_of_inClass (h : InClass g ρ) : ContDiff ℝ ∞ fun x => √(ρ x) :=
  h.smooth.sqrt fun x => (h.pos x).ne'

theorem norm_gradient (u : Pos d → ℝ) (x : Pos d) : ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
  (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _

/-- `∑_j |∂_j u|² = |∇u|²`. -/
theorem sum_enorm_fderiv (u : Pos d → ℝ) (x : Pos d) :
    ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ₑ ^ 2 =
      ENNReal.ofReal (‖gradient u x‖ ^ 2) := by
  have h1 : ∀ j : Fin d, fderiv ℝ u x (EuclideanSpace.single j 1) = gradient u x j := fun j => by
    have : fderiv ℝ u x = InnerProductSpace.toDual ℝ (Pos d) (gradient u x) :=
      ((InnerProductSpace.toDual ℝ (Pos d)).apply_symm_apply _).symm
    rw [this, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **The gradient term** of a density of the class is the integral of the classical `|∇√ρ|²`. -/
theorem gradE_eq (h : InClass g ρ) :
    gradE g ρ = ∫⁻ x in g.cell d, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
  have hu := contDiff_sqrt_of_inClass h
  have hG : IsLocalWeakGradient (fun x => √(ρ x))
      (fun j x => fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1)) :=
    Loc.isLocalWeakGradient_iff.2 (Loc.isLocWeakGradient_of_contDiff hu)
  have hm : ∀ j : Fin d, Measurable fun x =>
      ‖fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1)‖ₑ ^ 2 := fun j =>
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.eNorm.pow_const 2
  have h1 : ∀ A : Set (Pos d),
      ∑ j : Fin d, ∫⁻ x in A, ‖fderiv ℝ (fun y => √(ρ y)) x (EuclideanSpace.single j 1)‖ₑ ^ 2 =
        ∫⁻ x in A, ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := fun A => by
    rw [← lintegral_finsetSum _ fun j _ => hm j]
    exact lintegral_congr fun x => sum_enorm_fderiv _ x
  cases g with
  | periodic Λ => exact (Loc.dirichletOn_eq hG).trans (h1 _)
  | whole =>
    obtain ⟨G, hG'⟩ := h.geom.2
    have h2 : gradE .whole ρ = ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 := Kinetic.dirichlet_eq hG'
    rw [h2, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Geom.cell d .whole = univ from rfl, Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hG'.local.unique hG j] with x hx
    rw [hx]

theorem gradE_ne_top (h : InClass g ρ) : gradE g ρ ≠ ⊤ := by
  cases g with
  | whole =>
    exact (Kinetic.IsH1Density.gradCost_lt_top
      ⟨Eventually.of_forall fun x => (h.pos x).le, h.geom.2⟩).ne
  | periodic Λ =>
    rw [gradE_eq h]
    have hc : Continuous fun x => ‖gradient (fun y => √(ρ y)) x‖ ^ 2 := by
      simp only [norm_gradient]
      exact ((contDiff_sqrt_of_inClass h).continuous_fderiv (by simp)).norm.pow 2
    have hK : IsCompact (Metric.closedBall (0 : Pos d) (√d * Λ)) := isCompact_closedBall _ _
    have hsub : Geom.cell d (.periodic Λ) ⊆ Metric.closedBall 0 (√d * Λ) := fun x hx => by
      have hΛ := h.geom.1
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        show ‖x i‖ ^ 2 ≤ Λ ^ 2 by
          rw [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (hx i).1 (hx i).2.le 2
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ.le]
    refine ((lintegral_mono_set hsub).trans_lt ?_).ne
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    calc _ ≤ ∫⁻ _ in Metric.closedBall (0 : Pos d) (√d * Λ), ENNReal.ofReal B :=
          setLIntegral_mono measurable_const fun x hx =>
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A periodic set that has measure `0` per cell has measure `0`. -/
theorem volume_null_of_cell_null (hg : ∀ Λ, g = .periodic Λ → 0 < Λ) {S : Set (Pos d)}
    (hS : g.Invariant fun x => x ∈ S) (h : volume (S ∩ g.cell d) = 0) : volume S = 0 := by
  cases g with
  | whole => simpa [Geom.cell] using h
  | periodic Λ =>
    have h1 : ∀ k : Fin d → ℤ, volume ((fun x : Pos d => x + latticeVec Λ k) ⁻¹'
        (S ∩ Geom.cell d (.periodic Λ))) = 0 := fun k =>
      (measurePreserving_add_right volume _).quasiMeasurePreserving.preimage_null h
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h1)
    obtain ⟨k, hk, -⟩ := existsUnique_translate (hg Λ rfl) x
    refine mem_iUnion.2 ⟨k, ?_, hk⟩
    have h2 : (x + latticeVec Λ k ∈ S) = (x ∈ S) := hS k x
    exact h2.symm ▸ hx

/-- The gradient term is positive unless `ρ` is constant. -/
theorem gradE_pos (h : InClass g ρ) (hne : ∃ x y, ρ x ≠ ρ y) : 0 < gradE g ρ := by
  rw [pos_iff_ne_zero]
  intro h0
  have hu := contDiff_sqrt_of_inClass h
  have hc : Continuous fun x => fderiv ℝ (fun y => √(ρ y)) x := hu.continuous_fderiv (by simp)
  have hm : Measurable fun x => ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) := by
    simp only [norm_gradient]
    exact (hc.norm.pow 2).measurable.ennreal_ofReal
  rw [gradE_eq h, lintegral_eq_zero_iff hm] at h0
  set U : Set (Pos d) := {x | fderiv ℝ (fun y => √(ρ y)) x ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne.preimage hc
  have h1 : volume (U ∩ g.cell d) = 0 := by
    have h2 := ae_iff.1 h0
    rw [Measure.restrict_apply' (measurableSet_cell g)] at h2
    refine measure_mono_null ?_ h2
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun h3 => hx1 ?_, hx2⟩
    have h4 : ENNReal.ofReal (‖gradient (fun y => √(ρ y)) x‖ ^ 2) = 0 := h3
    rw [ENNReal.ofReal_eq_zero, norm_gradient] at h4
    have h5 := le_antisymm h4 (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  have hUg : g.Invariant fun x => x ∈ U := by
    cases g with
    | whole => trivial
    | periodic Λ =>
      intro k x
      have h3 : fderiv ℝ (fun y => √(ρ y)) (x + latticeVec Λ k) =
          fderiv ℝ (fun y => √(ρ y)) x := by
        rw [← fderiv_comp_add_right]
        congr 1; funext y; rw [h.geom.2 k y]
      simp only [hU, mem_ofPred_eq, h3]
  have h6 : U = ∅ := hUo.measure_eq_zero_iff volume |>.1
    (volume_null_of_cell_null (fun Λ hΛ => by subst hΛ; exact h.geom.1) hUg h1)
  obtain ⟨x, y, hxy⟩ := hne
  refine hxy ?_
  have h7 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hu.differentiable (by simp)) (fun x => by
    by_contra hx
    have : x ∈ U := hx
    rw [h6] at this
    exact this) x y
  have h8 := congrArg (· ^ 2) h7
  simpa [Real.sq_sqrt (h.pos _).le] using h8

/-- `√ρ = √L₀ W^{d/4}`. -/
theorem sqrt_eq_potential (hd : 0 < d) (h : ∀ x, 0 < ρ x) (x : Pos d) :
    √(ρ x) = √(L0 d) * potential ρ x ^ ((d : ℝ) / 4) := by
  have hL := L0_pos d
  have h0 : 0 < ρ x / L0 d := div_pos (h x) hL
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [potential, ← Real.rpow_mul h0.le, show (2 / d : ℝ) * (d / 4) = 1 / 2 by field_simp; norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hL.le, mul_div_cancel₀ _ hL.ne']

/-- `|∇√ρ|² = (d²/16) L₀ W^{d/2-2} |∇W|²`. -/
theorem norm_gradient_sqrt_sq (hd : 0 < d) (h : InClass g ρ) (x : Pos d) :
    ‖gradient (fun y => √(ρ y)) x‖ ^ 2 =
      (d : ℝ) ^ 2 / 16 * L0 d * potential ρ x ^ ((d : ℝ) / 2 - 2) *
        ‖gradient (potential ρ) x‖ ^ 2 := by
  have hW := isPotential_of_inClass h
  have hWx := hW.pos x
  have h1 : (fun y => √(ρ y)) = fun y => √(L0 d) * potential ρ y ^ ((d : ℝ) / 4) :=
    funext fun y => sqrt_eq_potential hd h.pos y
  have h2 := ((((hW.contDiff_one.differentiable one_ne_zero) x).hasFDerivAt.rpow_const
    (p := (d : ℝ) / 4) (.inl hWx.ne')).const_mul (√(L0 d))).fderiv
  rw [norm_gradient, norm_gradient, h1, h2, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (L0_pos d).le, mul_pow,
    ← Real.rpow_natCast (potential ρ x ^ ((d : ℝ) / 4 - 1)) 2, ← Real.rpow_mul hWx.le,
    show ((d : ℝ) / 4 - 1) * (2 : ℕ) = (d : ℝ) / 2 - 2 by push_cast; ring]
  ring

end NextOrder.Dyn

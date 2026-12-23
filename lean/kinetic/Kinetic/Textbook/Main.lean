/-
Kinetic energy at prescribed density: proof of the textbook form of the theorem.
-/
module

public import Kinetic.Textbook.Spectral
public import Kinetic.TwoSided

/-!
# The textbook form of the kinetic energy theorem, proved

`Kinetic/Textbook/Statement.lean` states the theorem a second time, independently of
`Kinetic/Statement.lean`.  Here that statement is proved from the three headlines of the project,
with no further hypothesis.

* The two sets of definitions agree: `dirichlet_eq`, `Admissible.gradCost_eq`, `tfConst_eq`,
  `Admissible.bulk_eq`, `DensityMatrix.kinetic_eq`, `DensityMatrix.admissible_iff`.
* The two infima are equal: `T_eq_kineticInf`.
* The hypotheses are satisfied by many densities: `admissible_sq`.
* The theorem: `lower`, `upper`, `twoSided` and, for all of it together, `mainTheorem`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff

namespace Kinetic.Textbook

variable {d q : ℕ}

/-! ## Weak gradients, densities and energies: the two sets of definitions agree -/

/-- The two definitions of a weak gradient agree for `u ∈ L²`; the project puts the conditions
`u ∈ L²` and `G j ∈ L²` into the definition. -/
theorem isWeakGradient_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Rd d → F} {G : Fin d → Rd d → F} (hu : MemLp u 2 volume) :
    Kinetic.IsWeakGradient u G ↔ (∀ j, MemLp (G j) 2 volume) ∧ IsWeakGradient u G :=
  ⟨fun h => ⟨h.memLp_grad, h.integral_eq⟩, fun h => ⟨hu, h.1, h.2⟩⟩

/-- The two definitions of `∫ |∇u|²` agree on `L²`. -/
theorem dirichlet_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Rd d → F} (hu : MemLp u 2 volume) : dirichlet u = Kinetic.dirichlet u := by
  unfold dirichlet Kinetic.dirichlet
  refine iInf_congr fun G => ?_
  rw [iInf_congr_Prop (isWeakGradient_iff hu) fun _ => rfl, iInf_and]

/-- The densities of this statement are densities of the project (`ρ ≥ 0`, `√ρ ∈ H¹`). -/
theorem Admissible.isH1Density {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) :
    Kinetic.IsH1Density ρ :=
  ⟨Eventually.of_forall h.nonneg, G, h.sqrt_memLp, h.grad_memLp, h.isWeakGradient⟩

/-- The project's gradient term is the real number `∑_j ∫ G_j²`. -/
theorem Admissible.gradCost_eq {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) :
    (Kinetic.gradCost ρ).toReal = ∑ j, ∫ x, G j x ^ 2 := by
  have hG : Kinetic.IsWeakGradient (fun x => √(ρ x)) G :=
    ⟨h.sqrt_memLp, h.grad_memLp, h.isWeakGradient⟩
  rw [Kinetic.gradCost, Kinetic.dirichlet_eq hG,
    ENNReal.toReal_sum fun j _ => (Kinetic.lintegral_sq_lt_top (h.grad_memLp j)).ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    ((h.grad_memLp j).aestronglyMeasurable.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]

/-- The constant here is the constant of the project times `q^{-2/d}`. -/
theorem tfConst_eq : tfConst d q = Kinetic.tfConst d * (q : ℝ) ^ (-(2 / d) : ℝ) := by
  simp only [tfConst, Kinetic.tfConst, neg_div, Measure.real]

/-- The Thomas-Fermi constant is not negative. -/
theorem tfConst_nonneg : 0 ≤ tfConst d q := by unfold tfConst; positivity

/-- `ρ^{1+2/d}` computed in `[0,∞]` and in `ℝ`. -/
theorem Admissible.rpow_eq {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (x : Rd d) :
    ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) = ENNReal.ofReal (ρ x ^ (1 + (2 : ℝ) / d)) :=
  ENNReal.ofReal_rpow_of_nonneg (h.nonneg x) (by positivity)

/-- `ρ^{1+2/d}` is almost everywhere strongly measurable. -/
theorem Admissible.aesm {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) :
    AEStronglyMeasurable (fun x => ρ x ^ (1 + (2 : ℝ) / d)) volume :=
  (h.isH1Density.aemeasurable.pow_const _).aestronglyMeasurable

/-- The project's semiclassical term is `B(ρ)` as a real number.  (If `B(ρ)` were infinite, both
sides would be `0` by convention; `finite_of_project` excludes this for `d ≥ 2`.) -/
theorem Admissible.bulk_eq {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) :
    (Kinetic.bulk q ρ).toReal = B q ρ := by
  rw [Kinetic.bulk, ENNReal.toReal_mul, ← tfConst_eq, ENNReal.toReal_ofReal tfConst_nonneg, B]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (h.nonneg x) _) h.aesm]
  simp_rw [h.rpow_eq]

/-- The two definitions of `Tr (-Δ) γ` agree. -/
theorem DensityMatrix.kinetic_eq (γ : DensityMatrix d q) :
    Kinetic.kinetic γ.toOperator = γ.kinetic := by
  rw [toOperator, Kinetic.kinetic_orbitalOperator γ.occ_nonneg γ.summable_occ γ.orthonormal]
  exact tsum_congr fun i => by rw [dirichlet_eq (Lp.memLp (γ.ψ i))]

/-- The two definitions of "`γ` has density `ρ`" agree. -/
theorem DensityMatrix.admissible_iff (γ : DensityMatrix d q) {ρ : Rd d → ℝ}
    (hρ : Kinetic.IsH1Density ρ) :
    Kinetic.Admissible γ.toOperator ρ ↔ γ.HasDensity ρ :=
  Kinetic.admissible_orbitalOperator_iff γ.occ_nonneg γ.occ_le_one γ.summable_occ γ.orthonormal
    hρ.nonneg hρ.aemeasurable

/-- **The two definitions of the infimum agree**, for `d, q ≥ 1` and every density with
`√ρ ∈ H¹`. -/
theorem T_eq_kineticInf (hd : 1 ≤ d) (hq : 1 ≤ q) {ρ : Rd d → ℝ} (hρ : Kinetic.IsH1Density ρ) :
    T q ρ = Kinetic.kineticInf q ρ := by
  refine le_antisymm (le_iInf₂ fun γ hγ => ?_) (le_iInf₂ fun γ hγ => ?_)
  · obtain ⟨γ', rfl⟩ := exists_densityMatrix hd hq hγ.nonneg hγ.le_one hγ.traceClass
    rw [γ'.kinetic_eq]
    exact iInf₂_le γ' ((γ'.admissible_iff hρ).1 hγ)
  · rw [← γ.kinetic_eq]
    exact iInf₂_le γ.toOperator ((γ.admissible_iff hρ).2 hγ)

/-- The hypotheses are satisfied by `ρ = φ²` for every smooth compactly supported `φ ≥ 0`, with
`∇√ρ = ∇φ`; so the statements are not about an empty class. -/
theorem admissible_sq {φ : Rd d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x, 0 ≤ φ x) :
    Admissible (fun x => φ x ^ 2) fun j x => fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  have h := Kinetic.isWeakGradient_of_contDiff hφ hc
  have h1 : (fun x => √(φ x ^ 2)) = φ := funext fun x => Real.sqrt_sq (h0 x)
  exact ⟨fun x => sq_nonneg _, h1.symm ▸ h.memLp, h.memLp_grad, h1.symm ▸ h.integral_eq⟩

/-! ## The project's bounds imply the bounds of the textbook form -/

/-- The project's lower bound implies the lower bound of `Kinetic/Textbook/Statement.lean`. -/
theorem lower_of_project (H : Kinetic.LowerBound d) : LowerBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ G hρ γ hγ hfin => ?_⟩
  have hd := hρ.isH1Density
  have hP := hd.gradCost_lt_top.ne
  have h := hC q hq ρ hd γ.toOperator ((γ.admissible_iff hd).2 hγ)
  rw [γ.kinetic_eq] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_mul, ENNReal.coe_toReal,
    hρ.gradCost_eq, hρ.bulk_eq] at h'
  linarith

/-- The project's lower bound implies that `ρ^{1+2/d}` is integrable. -/
theorem finite_of_project (hd : 1 ≤ d) (H : Kinetic.LowerBound d) : SemiclassicalFinite d := by
  intro ρ G hρ
  have h := Kinetic.lintegral_ne_top_of_lowerBound hd H hρ.isH1Density
  refine ⟨hρ.aesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => Real.rpow_nonneg (hρ.nonneg x) _)]
  simp_rw [← hρ.rpow_eq]
  exact h.lt_top

/-- If `ρ^{1+2/d}` is integrable, the project's semiclassical term is finite. -/
theorem bulk_ne_top (hf : SemiclassicalFinite d) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) : Kinetic.bulk q ρ ≠ ⊤ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  simp_rw [h.rpow_eq]
  exact ((hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => Real.rpow_nonneg (h.nonneg x) _)).1 (hf ρ G h).2).ne

/-- The project's upper bound implies the upper bound of `Kinetic/Textbook/Statement.lean`.  The
integrability of `ρ^{1+2/d}` is used, since the project's upper bound does not assert it. -/
theorem upper_of_project (hd : 1 ≤ d) (hf : SemiclassicalFinite d) (H : Kinetic.UpperBound d) :
    UpperBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ G hρ => ?_⟩
  have hD := hρ.isH1Density
  have hP := hD.gradCost_lt_top.ne
  have hB : Kinetic.bulk q ρ ≠ ⊤ := bulk_ne_top hf hρ
  obtain ⟨γ, hγ, hle⟩ := hC q hq ρ hD
  obtain ⟨γ', rfl⟩ := exists_densityMatrix hd hq hγ.nonneg hγ.le_one hγ.traceClass
  rw [γ'.kinetic_eq] at hle
  refine ⟨γ', (γ'.admissible_iff hD).1 hγ, ne_top_of_le_ne_top (by finiteness) hle, ?_⟩
  have h' := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_add hB (by finiteness), ENNReal.toReal_mul, ENNReal.coe_toReal,
    hρ.gradCost_eq, hρ.bulk_eq] at h'

/-- The project's two-sided bound implies the two-sided bound of
`Kinetic/Textbook/Statement.lean`. -/
theorem twoSided_of_project (hd : 1 ≤ d) (H : Kinetic.TwoSidedBound d) : TwoSidedBound d := by
  have hf := finite_of_project hd H.lowerBound
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ G hρ => ?_⟩
  have hD := hρ.isH1Density
  obtain ⟨hT, -, -, hle⟩ := hC q hq ρ hD
  rw [← T_eq_kineticInf hd hq hD] at hT hle
  rw [hρ.gradCost_eq, hρ.bulk_eq] at hle
  exact ⟨hT, hf ρ G hρ, hle⟩

/-! ## The theorem -/

/-- **Lower bound**, for every `d ≥ 2`. -/
theorem lower (d : ℕ) (hd : 2 ≤ d) : LowerBound d := lower_of_project (Kinetic.lowerHeadline d hd)

/-- **Upper bound**, for every `d ≥ 2`. -/
theorem upper (d : ℕ) (hd : 2 ≤ d) : UpperBound d :=
  upper_of_project (by lia) (finite_of_project (by lia) (Kinetic.lowerHeadline d hd))
    (Kinetic.upperHeadline d hd)

/-- **Two-sided bound**, for every `d ≥ 2`. -/
theorem twoSided (d : ℕ) (hd : 2 ≤ d) : TwoSidedBound d :=
  twoSided_of_project (by lia) (Kinetic.twoSidedHeadline d hd)

/-- **The full statement of `Kinetic/Textbook/Statement.lean`, proved from the project's
headlines.** -/
theorem mainTheorem : MainTheorem := fun d hd =>
  ⟨finite_of_project (by lia) (Kinetic.lowerHeadline d hd), lower d hd, upper d hd,
    twoSided d hd⟩

end Kinetic.Textbook

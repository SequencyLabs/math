import Results.DiluteGas.Defs
import D69N.Foundations.CoulombSmooth
import D69N.Foundations.SmoothState

/-! The one-particle laws of a normalised test function and their Coulomb potential. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Replace

variable {N : ℕ} {χ : Pos N → ℂ}

/-- `|χ|²` is integrable. -/
theorem integrable_norm_sq (hχ : IsTestFunction χ) : Integrable fun y => ‖χ y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hχ.1.continuous.aestronglyMeasurable).1 hχ.memLp_two

/-- `|∂χ|²` is integrable. -/
theorem integrable_norm_sq_partial (hχ : IsTestFunction χ) (j : Fin N) (a : Fin 3) :
    Integrable fun y => ‖partialDeriv χ j a y‖ ^ 2 :=
  integrable_norm_sq (hχ.partialDeriv j a)

/-- The repulsion at `z` of particle `j` is integrable against `|χ|²`. -/
theorem integrable_inv_dist (hχ : IsTestFunction χ) (j : Fin N) (z : E3) :
    Integrable fun y => ‖χ y‖ ^ 2 / ‖y j - z‖ :=
  (D69N.coulomb_le_of_contDiff χ (hχ.1.of_le (by exact_mod_cast le_top)) j hχ.memLp_two
    (fun a => (hχ.partialDeriv j a).memLp_two) z).1

/-- Almost no configuration has particle `j` at `z`. -/
theorem ae_coord_ne (j : Fin N) (z : E3) : ∀ᵐ y : Pos N, y j ≠ z := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.pi_hyperplane (fun _ : Fin N => (volume : Measure E3)) j z

/-- The law of particle `j` in `|χ|²`. -/
def law (χ : Pos N → ℂ) (j : Fin N) : Measure E3 :=
  (volume.withDensity fun y => ENNReal.ofReal (‖χ y‖ ^ 2)).map fun y => y j

/-- The law is a probability measure. -/
theorem isProbabilityMeasure_law (hχ : IsTestFunction χ) (h1 : ∫ y, ‖χ y‖ ^ 2 = 1)
    (j : Fin N) : IsProbabilityMeasure (law χ j) := by
  have : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (‖χ y‖ ^ 2)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq hχ)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _), h1, ENNReal.ofReal_one]
  exact (inferInstance : IsProbabilityMeasure ((volume.withDensity fun y : Pos N =>
    ENNReal.ofReal (‖χ y‖ ^ 2)).map fun y => y j))

/-- The law is carried by a set that carries `χ`. -/
theorem law_eq_one (hχ : IsTestFunction χ) (h1 : ∫ y, ‖χ y‖ ^ 2 = 1) {j : Fin N} {K : Set E3}
    (hK : MeasurableSet K) (hs : ∀ y, χ y ≠ 0 → y j ∈ K) : law χ j K = 1 := by
  have := isProbabilityMeasure_law hχ h1 j
  have h0 : law χ j Kᶜ = 0 := by
    have hm : Measurable fun y : Pos N => y j := measurable_pi_apply j
    rw [law, Measure.map_apply hm hK.compl, withDensity_apply _ (hm hK.compl)]
    refine setLIntegral_eq_zero (hm hK.compl) fun y hy => ?_
    have : χ y = 0 := by_contra fun h => hy (hs y h)
    simp [this]
  exact (prob_compl_eq_zero_iff hK).1 h0

/-- The potential of a law as an integral over `|χ|²`. -/
theorem lintegral_law (hχ : IsTestFunction χ) (j : Fin N) (z : E3) :
    ∫⁻ u, ‖z - u‖ₑ⁻¹ ∂law χ j = ENNReal.ofReal (∫ y, ‖χ y‖ ^ 2 / ‖y j - z‖) := by
  have hf : Measurable fun u : E3 => ‖z - u‖ₑ⁻¹ := (measurable_const.sub measurable_id).eNorm.inv
  have hd : Measurable fun y : Pos N => ENNReal.ofReal (‖χ y‖ ^ 2) :=
    (hχ.1.continuous.norm.pow 2).measurable.ennreal_ofReal
  rw [law, lintegral_map hf (measurable_pi_apply j),
    lintegral_withDensity_eq_lintegral_mul _ hd (hf.fun_comp (measurable_pi_apply j)),
    ofReal_integral_eq_lintegral_ofReal (integrable_inv_dist hχ j z)
      (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_coord_ne j z] with y hy
  have h0 : 0 < ‖y j - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [Pi.mul_apply, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_inv_of_pos h0, ← ofReal_norm (z - y j), norm_sub_rev]

/-- The one-particle potential of the other particles and the background. -/
def pot (S : Set E3) (χ : Pos N → ℂ) (z : E3) : ℝ :=
  (∑ j, ∫ y, ‖χ y‖ ^ 2 / ‖y j - z‖) - bg S z

/-- The repulsion of the laws as an integral over `|χ|²`. -/
theorem rep_law (hχ : IsTestFunction χ) (z : E3) :
    rep (law χ) z = ENNReal.ofReal (∑ j, ∫ y, ‖χ y‖ ^ 2 / ‖y j - z‖) := by
  rw [ENNReal.ofReal_sum_of_nonneg
    fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun j _ => lintegral_law hχ j z

/-- The repulsion of the laws is finite everywhere. -/
theorem rep_law_ne_top (hχ : IsTestFunction χ) (z : E3) : rep (law χ) z ≠ ⊤ := by
  rw [rep_law hχ]
  exact ENNReal.ofReal_ne_top

/-- `rep - bg` of the laws is `pot`. -/
theorem rep_law_toReal_sub (hχ : IsTestFunction χ) (S : Set E3) (z : E3) :
    (rep (law χ) z).toReal - bg S z = pot S χ z := by
  rw [rep_law hχ, ENNReal.toReal_ofReal (Finset.sum_nonneg
    fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)), pot]

/-- Integrating the interaction with a particle at `t` against `|χ|²` gives `pot`. -/
theorem integral_inter (hχ : IsTestFunction χ) (h1 : ∫ y, ‖χ y‖ ^ 2 = 1) (S : Set E3) (t : E3) :
    Integrable (fun y => ((∑ j, 1 / ‖t - y j‖) - bg S t) * ‖χ y‖ ^ 2) ∧
      ∫ y, ((∑ j, 1 / ‖t - y j‖) - bg S t) * ‖χ y‖ ^ 2 = pot S χ t := by
  have e : (fun y => ((∑ j, 1 / ‖t - y j‖) - bg S t) * ‖χ y‖ ^ 2)
      = fun y => (∑ j, ‖χ y‖ ^ 2 / ‖y j - t‖) - bg S t * ‖χ y‖ ^ 2 := by
    funext y
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_rev]
    ring
  have hi : Integrable fun y => ∑ j, ‖χ y‖ ^ 2 / ‖y j - t‖ :=
    integrable_finsetSum _ fun j _ => integrable_inv_dist hχ j t
  have hj := (integrable_norm_sq hχ).const_mul (bg S t)
  rw [e]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_finsetSum _ fun j _ => integrable_inv_dist hχ j t,
    integral_const_mul, h1, mul_one, pot]

end Results.DiluteGas.Replace

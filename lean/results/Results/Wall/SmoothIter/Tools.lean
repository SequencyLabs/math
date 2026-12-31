import Results.Wall.Defs

/-! Helpers for package A59: the recursion and the monotonicity of the mass. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.SI

/-- Iteration of `M j ≤ q * M (j+1) + E`. -/
theorem iterate {M : ℕ → ℝ} {q E : ℝ} {I : ℕ} (hq : 0 ≤ q)
    (h : ∀ i < I, M i ≤ q * M (i + 1) + E) :
    ∀ j ≤ I, M 0 ≤ q ^ j * M j + E * ∑ l ∈ Finset.range j, q ^ l := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_left (h j (by omega)) (pow_nonneg hq j)
    refine h1.trans ?_
    rw [Finset.sum_range_succ, pow_succ, mul_add E, mul_assoc]
    have h3 : q ^ j * M j ≤ q ^ j * (q * M (j + 1)) + E * q ^ j := by
      rw [mul_comm E, ← mul_add]
      exact h2
    linarith

/-- The mass is monotone in the set and in the modulus, for `L²` amplitudes. -/
theorem mass_le {r n : ℕ} {u v : Lab r n → Pos (n + 2) → ℂ} (hv : ∀ l, MemLp (v l) 2 volume)
    {A B : Set (Pos (n + 2))} (hA : MeasurableSet A) (hAB : A ⊆ B)
    (huv : ∀ l, ∀ z ∈ A, ‖u l z‖ ≤ ‖v l z‖) : mass u A ≤ mass v B := by
  refine Finset.sum_le_sum fun l _ => ?_
  have hi : IntegrableOn (fun z => ‖v l z‖ ^ 2) B volume :=
    ((memLp_two_iff_integrable_sq_norm (hv l).aestronglyMeasurable).1 (hv l)).integrableOn
  calc ∫ z in A, ‖u l z‖ ^ 2 ≤ ∫ z in A, ‖v l z‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
          (hi.mono_set hAB) ?_
        refine (ae_restrict_mem hA).mono fun z hz => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (huv l z hz) 2
    _ ≤ ∫ z in B, ‖v l z‖ ^ 2 :=
        setIntegral_mono_set hi (Eventually.of_forall fun z => by positivity)
          (Eventually.of_forall hAB)

/-- A cut-off with values in `[0,1]` keeps an amplitude in `L²`. -/
theorem memLp_cut {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ} (hu : ∀ l, MemLp (u l) 2 volume)
    {F : Pos (n + 2) → ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z) (h1 : ∀ z, F z ≤ 1)
    (l : Lab r n) : MemLp (fun z => (F z : ℂ) * u l z) 2 volume := by
  refine (hu l).mono ?_ (Eventually.of_forall fun z => ?_)
  · exact (Complex.measurable_ofReal.comp hF).aestronglyMeasurable.mul
      (hu l).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 z)

/-- `ℓ` is measurable. -/
theorem meas_ell (ρ : ℝ) (n : ℕ) : Measurable (ell ρ : Pos (n + 2) → ℝ) := by
  have h1 : Continuous (ell ρ : Pos (n + 2) → ℝ) := by
    have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    unfold ell chi0 chi spec
    fun_prop
  exact h1.measurable

end Results.Wall.SI

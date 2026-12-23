module

public import NextOrder.Defs

/-!
# Orbit means have the same integral

The abstract form of "`∫ V̄ dσ = ∫ V dσ`" (Tonelli's theorem and the invariance of the measure).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

/-- orbit means have the same integral (Tonelli). `Per` is the class of (lattice) invariant
    functions. -/
theorem lintegral_orbitMean_abstract {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (Φ : ℝ → X → X) (hΦ : Measurable fun q : ℝ × X => Φ q.1 q.2) (Per : (X → ℝ≥0∞) → Prop)
    (hinv : ∀ t F, Measurable F → Per F → ∫⁻ z, F (Φ t z) ∂ν = ∫⁻ z, F z ∂ν)
    (τ : X → ℝ) (hτ : Measurable τ) (A : Set X) (hA : MeasurableSet A)
    (hτA : ∀ z ∈ A, 0 < τ z) (hAinv : ∀ t z, Φ t z ∈ A ↔ z ∈ A) (hτinv : ∀ t, ∀ z ∈ A, τ (Φ t z) = τ
        z)
    (f : X → ℝ≥0∞) (hf : Measurable f)
    (hper : ∀ t, Per fun z => A.indicator (fun z => (Ioc 0 (τ z)).indicator
        (fun _ => (ENNReal.ofReal (τ z))⁻¹ * f z) t) z) :
    ∫⁻ z in A, (ENNReal.ofReal (τ z))⁻¹ * (∫⁻ t in Ioc 0 (τ z), f (Φ t z)) ∂ν = ∫⁻ z in A, f z ∂ν :=
        by
  let G : ℝ → X → ℝ≥0∞ := fun t z =>
    A.indicator (fun z => (Ioc 0 (τ z)).indicator (fun _ => (ENNReal.ofReal (τ z))⁻¹ * f z) t) z
  have hG : Measurable (Function.uncurry G) := by
    have hS : MeasurableSet {q : ℝ × X | q.2 ∈ A ∧ 0 < q.1 ∧ q.1 ≤ τ q.2} := by
      refine (measurable_snd hA).inter ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hτ.comp measurable_snd)))
    have hm : Measurable fun q : ℝ × X => (ENNReal.ofReal (τ q.2))⁻¹ * f q.2 := by fun_prop
    convert hm.indicator hS using 1
    ext q
    by_cases h1 : q.2 ∈ A <;> by_cases h2 : 0 < q.1 ∧ q.1 ≤ τ q.2 <;> simp [Function.uncurry, G, h1,
        h2, indicator]
  have hcomp : ∀ t z, G t (Φ t z) = A.indicator (fun z => (Ioc 0 (τ z)).indicator
      (fun t => (ENNReal.ofReal (τ z))⁻¹ * f (Φ t z)) t) z := by
    intro t z
    by_cases h1 : z ∈ A
    · have h2 := (hAinv t z).2 h1
      simp only [G, indicator_of_mem h1, indicator_of_mem h2, hτinv t z h1]
      by_cases h3 : t ∈ Ioc 0 (τ z) <;> simp [h3]
    · have h2 : Φ t z ∉ A := fun h => h1 ((hAinv t z).1 h)
      simp [G, h1, h2]
  calc _ = ∫⁻ z, (∫⁻ t, G t (Φ t z)) ∂ν := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun z => ?_
        by_cases h1 : z ∈ A
        · simp only [hcomp, indicator_of_mem h1]
          rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul]
          exact hf.comp (hΦ.comp (by fun_prop : Measurable fun t : ℝ => (t, z)))
        · simp [hcomp, h1]
    _ = ∫⁻ t, ∫⁻ z, G t (Φ t z) ∂ν := by
        refine lintegral_lintegral_swap ?_
        have h5 : Measurable fun q : X × ℝ => (q.2, Φ q.2 q.1) :=
          measurable_snd.prodMk (hΦ.comp measurable_swap)
        exact (hG.comp h5).aemeasurable
    _ = ∫⁻ t, ∫⁻ z, G t z ∂ν := by
        refine lintegral_congr fun t => hinv t (G t) ?_ (hper t)
        exact hG.comp (by fun_prop : Measurable fun z : X => (t, z))
    _ = ∫⁻ z, (∫⁻ t, G t z) ∂ν := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun z => ?_
        by_cases h1 : z ∈ A
        · simp only [G, indicator_of_mem h1]
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero]
          have h2 : ENNReal.ofReal (τ z) ≠ 0 := by simpa using hτA z h1
          rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h2 ENNReal.ofReal_ne_top, one_mul]
        · simp [G, h1]

end NextOrder.Dyn

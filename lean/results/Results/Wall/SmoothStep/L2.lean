import Results.Wall.Defs
import D69N.Route.ScalarSpace

/-! Elementary `L²` facts and integration by parts between `L²` weak derivatives. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.SS

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The square of the norm of an `L²` function is integrable. -/
theorem sq_int {f : α → ℂ} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- The `L²` inner product of two representatives. -/
theorem inner_toLp {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (inner ℂ (hf.toLp f) (hg.toLp g) : ℂ) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The squared norm of the class of `f`. -/
theorem norm_toLp_sq {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := inner_toLp hf hf
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∫ x, conj (f x) * f x ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul']
    push_cast
    rfl
  rw [h2] at h
  have h3 : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h3

/-- `conj f * g` is integrable for `f, g ∈ L²`. -/
theorem int_conj_mul {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ :=
  MemLp.integrable_mul (p := 2) (q := 2) hf.star hg

/-- Cauchy–Schwarz for the norms. -/
theorem int_norm_mul_le {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- Cauchy–Schwarz for `∫ conj f * g`. -/
theorem norm_int_conj_mul_le {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, conj (f x) * g x ∂μ‖
      ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (int_norm_mul_le hf hg)
  simp

/-- The limit of `∫ conj f * g_k` when `g_k → g` in `L²`. -/
theorem tendsto_int_conj_mul {f g : α → ℂ} {gs : ℕ → α → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hgs : ∀ k, MemLp (gs k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (gs k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, conj (f x) * gs k x ∂μ) atTop (𝓝 (∫ x, conj (f x) * g x ∂μ)) := by
  have h1 : Tendsto (fun k => (hgs k).toLp (gs k)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).2 h
  have h2 := (tendsto_const_nhds (x := hf.toLp f)).inner (𝕜 := ℂ) h1
  simpa only [inner_toLp] using h2

variable {m : ℕ}

/-- The conjugate of a test function, and its derivative. -/
theorem partialDeriv_conj {φ : Pos m → ℂ} (hφ : IsTestFunction φ) (j : Fin m) (a : Fin 3)
    (x : Pos m) : partialDeriv (fun y => conj (φ y)) j a x = conj (partialDeriv φ j a x) := by
  have h : HasFDerivAt (fun y => conj (φ y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
      (hφ.1.differentiable (by simp) x).hasFDerivAt
  simp only [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- The conjugate of a test function is a test function. -/
theorem isTest_conj {φ : Pos m → ℂ} (hφ : IsTestFunction φ) :
    IsTestFunction fun y => conj (φ y) :=
  ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hφ.1,
    hφ.2.comp_left (g := fun t : ℂ => conj t) (map_zero _)⟩

/-- A classical derivative of a test function is in `L²`. -/
theorem memLp_partialDeriv {φ : Pos m → ℂ} (hφ : IsTestFunction φ) (j : Fin m) (a : Fin 3) :
    MemLp (partialDeriv φ j a) 2 volume := by
  have hc : Continuous (partialDeriv φ j a) := by
    unfold partialDeriv
    exact (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine hc.memLp_of_hasCompactSupport ?_
  exact hφ.2.fderiv_apply ℝ _

/-- Integration by parts: `f` has one weak derivative in `L²`, `u` has all of them. -/
theorem ibp {f f' u : Pos m → ℂ} {du : Fin m → Fin 3 → Pos m → ℂ} {j : Fin m} {a : Fin 3}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (hw : HasWeakPartial f f' j a)
    (hu : MemLp u 2 volume) (hdu : ∀ k b, MemLp (du k b) 2 volume)
    (hwu : ∀ k b, HasWeakPartial u (du k b) k b) :
    ∫ z, conj (f' z) * u z = -∫ z, conj (f z) * du j a z := by
  obtain ⟨φ, hφ, h0, h1⟩ := D69N.ScalarSpace.exists_testFunction_approx
    (N := m) ⟨u, du, hu, hdu, hwu⟩
  have hm : ∀ k, MemLp (φ k) 2 volume := fun k =>
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2
  have l1 := tendsto_int_conj_mul hf' hu hm h0
  have l2 := tendsto_int_conj_mul hf (hdu j a) (fun k => memLp_partialDeriv (hφ k) j a) (h1 j a)
  have e : ∀ k, ∫ z, conj (f' z) * φ k z = -∫ z, conj (f z) * partialDeriv (φ k) j a z := by
    intro k
    have h := hw _ (isTest_conj (hφ k))
    have h' := congrArg (fun t : ℂ => conj t) h
    simp only [map_neg, ← integral_conj, map_mul, partialDeriv_conj (hφ k),
      Complex.conj_conj] at h'
    rw [h', neg_neg]
  refine tendsto_nhds_unique l1 ?_
  simp only [e]
  exact l2.neg

end Results.Wall.SS

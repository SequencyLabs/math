import Results.Wall.Defs
import D69N.Foundations.Cutoff

/-! Package A37, helpers: product rule, limits of weak derivatives, `H²` times a smooth
function. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos IsTestFunction partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {m : ℕ}

/-! ### Derivatives of smooth bounded functions -/

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_pd {F : Pos m → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin m) (a : Fin 3) :
    ContDiff ℝ ∞ (pd F j a) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The norm of a basis vector. -/
theorem norm_basis (j : Fin m) (a : Fin 3) :
    ‖(Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos m)‖ = 1 := by
  rw [Pi.norm_single, PiLp.norm_single, norm_one]

/-- A partial derivative is bounded by the norm of the derivative. -/
theorem norm_pd_le (F : Pos m → ℝ) (j : Fin m) (a : Fin 3) (z : Pos m) :
    ‖pd F j a z‖ ≤ ‖fderiv ℝ F z‖ := by
  simpa [pd, norm_basis] using
    (fderiv ℝ F z).le_opNorm (Pi.single j (EuclideanSpace.single a (1 : ℝ)))

/-- A second partial derivative is bounded by the second iterated derivative. -/
theorem norm_pd_pd_le {F : Pos m → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin m) (a : Fin 3) (k : Fin m)
    (b : Fin 3) (z : Pos m) : ‖pd (pd F j a) k b z‖ ≤ ‖iteratedFDeriv ℝ 2 F z‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have e : pd (pd F j a) k b z = fderiv ℝ (fderiv ℝ F) z
      (Pi.single k (EuclideanSpace.single b 1)) (Pi.single j (EuclideanSpace.single a 1)) := by
    change fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j (EuclideanSpace.single a 1))) z _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [norm_basis, mul_one]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [norm_basis, mul_one]

/-- A `SmoothBdd` function is bounded. -/
theorem bdd_of_smoothBdd {F : Pos m → ℝ} (hF : SmoothBdd F) : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 0 (by norm_num)
  exact ⟨C, fun z => by simpa using hC z⟩

/-- The first partial derivatives of a `SmoothBdd` function are bounded. -/
theorem bdd_pd {F : Pos m → ℝ} (hF : SmoothBdd F) :
    ∃ C : ℝ, ∀ j a z, ‖pd F j a z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 1 (by norm_num)
  refine ⟨C, fun j a z => (norm_pd_le F j a z).trans ?_⟩
  simpa [norm_iteratedFDeriv_one] using hC z

/-- The second partial derivatives of a `SmoothBdd` function are bounded. -/
theorem bdd_pd_pd {F : Pos m → ℝ} (hF : SmoothBdd F) :
    ∃ C : ℝ, ∀ j a k b z, ‖pd (pd F j a) k b z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.2 2 (by norm_num)
  exact ⟨C, fun j a k b z => (norm_pd_pd_le hF.1 j a k b z).trans (hC z)⟩

/-! ### `L²` and weak derivatives -/

/-- A bounded measurable function times an `L²` function is in `L²`. -/
theorem memLp_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {c f : α → ℂ}
    (hc : AEStronglyMeasurable c μ) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C) (hf : MemLp f 2 μ) :
    MemLp (fun x => c x * f x) 2 μ := by
  refine MemLp.of_le_mul (c := C) hf (hc.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The same for a continuous bounded real factor. -/
theorem memLp_real_mul {F : Pos m → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    {f : Pos m → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => (F x : ℂ) * f x) 2 volume :=
  memLp_bdd_mul (Complex.continuous_ofReal.comp hF).aestronglyMeasurable
    (fun x => by simpa using hC x) hf

/-- The product rule for a smooth real factor. -/
theorem weak_mul {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3} {F : Pos m → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => (F x : ℂ) * f x)
      (fun x => (F x : ℂ) * g x + (pd F j a x : ℂ) * f x) j a := by
  have hχ : ContDiff ℝ ∞ (fun x => (F x : ℂ)) := Complex.ofRealCLM.contDiff.comp hF
  have h1 := D69N.HasWeakPartial.smooth_mul _ hχ (hf.locallyIntegrable one_le_two)
    (hg.locallyIntegrable one_le_two) h
  have e : ∀ x, partialDeriv (fun x => (F x : ℂ)) j a x = (pd F j a x : ℂ) := fun x =>
    D69N.partialDeriv_ofReal (hF.differentiable (by simp)) j a x
  simp only [e] at h1
  exact h1

/-- `∫ f ψ` is continuous in `f ∈ L²`. -/
theorem tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℂ}
    {f ψ : α → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ) (hψ : MemLp ψ 2 μ)
    (h : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  have hc : MemLp (fun x => conj (ψ x)) 2 μ := hψ.star
  have key : ∀ (u : α → ℂ) (hu : MemLp u 2 μ),
      ∫ x, u x * ψ x ∂μ = inner ℂ (hc.toLp _) (hu.toLp u) := by
    intro u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_conj]
  have hL : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h
  simp only [key _ (hF _), key _ hf]
  exact tendsto_const_nhds.inner hL

/-- Weak derivatives pass to limits in `L²`. -/
theorem weak_lim {F G : ℕ → Pos m → ℂ} {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3}
    (hF : ∀ n, MemLp (F n) 2 volume) (hG : ∀ n, MemLp (G n) 2 volume) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (h : ∀ n, HasWeakPartial (F n) (G n) j a)
    (h1 : Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (G n - g) 2 volume) atTop (𝓝 0)) :
    HasWeakPartial f g j a := by
  intro φ hφ
  have A := tendsto_integral_mul hF hf (hφ.partialDeriv j a).memLp_two h1
  have B := tendsto_integral_mul hG hg hφ.memLp_two h2
  exact tendsto_nhds_unique A (B.neg.congr fun n => (h n φ hφ).symm)

/-! ### `H²` times a smooth function -/

/-- The product of a `SmoothBdd` function and an `H²` function. -/
def mulH2 (W : H2Fun m) (F : Pos m → ℝ) (hF : SmoothBdd F) : H2Fun m where
  u z := (F z : ℂ) * W.u z
  d j a z := (F z : ℂ) * W.d j a z + (pd F j a z : ℂ) * W.u z
  dd j a k b z := (F z : ℂ) * W.dd j a k b z + (pd F k b z : ℂ) * W.d j a z
    + (pd F j a z : ℂ) * W.d k b z + (pd (pd F j a) k b z : ℂ) * W.u z
  u_memLp := by
    obtain ⟨C, hC⟩ := bdd_of_smoothBdd hF
    exact memLp_real_mul hF.1.continuous hC W.u_memLp
  d_memLp j a := by
    obtain ⟨C, hC⟩ := bdd_of_smoothBdd hF
    obtain ⟨C₁, hC₁⟩ := bdd_pd hF
    exact (memLp_real_mul hF.1.continuous hC (W.d_memLp j a)).add
      (memLp_real_mul (contDiff_pd hF.1 j a).continuous (hC₁ j a) W.u_memLp)
  weak j a := weak_mul hF.1 W.u_memLp (W.d_memLp j a) (W.weak j a)
  dd_memLp j a k b := by
    obtain ⟨C, hC⟩ := bdd_of_smoothBdd hF
    obtain ⟨C₁, hC₁⟩ := bdd_pd hF
    obtain ⟨C₂, hC₂⟩ := bdd_pd_pd hF
    exact (((memLp_real_mul hF.1.continuous hC (W.dd_memLp j a k b)).add
      (memLp_real_mul (contDiff_pd hF.1 k b).continuous (hC₁ k b) (W.d_memLp j a))).add
      (memLp_real_mul (contDiff_pd hF.1 j a).continuous (hC₁ j a) (W.d_memLp k b))).add
      (memLp_real_mul (contDiff_pd (contDiff_pd hF.1 j a) k b).continuous (hC₂ j a k b)
        W.u_memLp)
  weak2 j a k b := by
    obtain ⟨C, hC⟩ := bdd_of_smoothBdd hF
    obtain ⟨C₁, hC₁⟩ := bdd_pd hF
    obtain ⟨C₂, hC₂⟩ := bdd_pd_pd hF
    have hpd := contDiff_pd hF.1 j a
    have m1 := memLp_real_mul hF.1.continuous hC (W.d_memLp j a)
    have m2 := memLp_real_mul hpd.continuous (hC₁ j a) W.u_memLp
    have w1 := weak_mul (j := k) (a := b) hF.1 (W.d_memLp j a) (W.dd_memLp j a k b)
      (W.weak2 j a k b)
    have w2 := weak_mul (j := k) (a := b) hpd W.u_memLp (W.d_memLp k b) (W.weak k b)
    have m3 := (memLp_real_mul hF.1.continuous hC (W.dd_memLp j a k b)).add
      (memLp_real_mul (contDiff_pd hF.1 k b).continuous (hC₁ k b) (W.d_memLp j a))
    have m4 := (memLp_real_mul hpd.continuous (hC₁ j a) (W.d_memLp k b)).add
      (memLp_real_mul (contDiff_pd hpd k b).continuous (hC₂ j a k b) W.u_memLp)
    have w := D69N.HasWeakPartial.add (m1.locallyIntegrable one_le_two)
      (m3.locallyIntegrable one_le_two) (m2.locallyIntegrable one_le_two)
      (m4.locallyIntegrable one_le_two) w1 w2
    intro φ hφ
    have := w φ hφ
    simp only [Pi.add_apply] at this
    rw [this]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring

end Results.Wall.Reg

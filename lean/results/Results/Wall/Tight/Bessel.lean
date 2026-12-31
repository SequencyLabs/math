import Results.Wall.Imports

/-! Best approximation by `Σ_i e_i ⊗ d_i` for an orthonormal family of spin orbitals `e_i` and
functions with values in a Hilbert space. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Results.Wall.TightAux

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- `∫ ‖F‖²` is the square of the `L²` norm. -/
theorem integral_norm_sq_toLp {F : α → E} (hF : MemLp F 2 μ) :
    ∫ x, ‖F x‖ ^ 2 ∂μ = ‖hF.toLp F‖ ^ 2 := by
  have h : (inner ℂ (hF.toLp F) (hF.toLp F) : ℂ) = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h.symm

omit [CompleteSpace E] in
/-- The inner product of two `L²` functions as an integral. -/
theorem inner_toLp_toLp {F G : α → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (inner ℂ (hF.toLp F) (hG.toLp G) : ℂ) = ∫ x, (inner ℂ (F x) (G x) : ℂ) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [CompleteSpace E] in
/-- A scalar `L²` function times a fixed vector is `L²`. -/
theorem memLp_smul_vec {f : α → ℂ} (hf : MemLp f 2 μ) (d : E) :
    MemLp (fun x => f x • d) 2 μ := by
  have h := (ContinuousLinearMap.toSpanSingleton ℂ d).comp_memLp' hf
  exact h

variable {ι : Type*} [Fintype ι]

/-- The cross term. -/
theorem inner_cross (e : ι → Fin 2 → α → ℂ) (he : ∀ i σ, MemLp (e i σ) 2 μ)
    {F G : α → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (σ : Fin 2) (d : ι → E)
    (hGd : ∀ x, G x = ∑ i, e i σ x • d i) :
    (inner ℂ (hG.toLp G) (hF.toLp F) : ℂ)
      = ∑ i, inner ℂ (d i) (∫ x, conj (e i σ x) • F x ∂μ) := by
  have hint : ∀ i, Integrable (fun x => conj (e i σ x) • F x) μ := fun i => by
    have h0 : MemLp (fun x => conj (e i σ x)) 2 μ := (he i σ).star
    have h : MemLp ((fun x => conj (e i σ x)) • F) 1 μ :=
      MemLp.smul (p := 2) (q := 2) (r := 1) (f := F) (φ := fun x => conj (e i σ x)) h0 hF
    exact memLp_one_iff_integrable.1 h
  have h2 : ∀ x, (inner ℂ (G x) (F x) : ℂ) = ∑ i, inner ℂ (d i) (conj (e i σ x) • F x) := by
    intro x
    rw [hGd, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_right]
  have h3 : ∀ i, Integrable (fun x => (inner ℂ (d i) (conj (e i σ x) • F x) : ℂ)) μ :=
    fun i => (hint i).const_inner (d i)
  calc (inner ℂ (hG.toLp G) (hF.toLp F) : ℂ) = ∫ x, (inner ℂ (G x) (F x) : ℂ) ∂μ :=
        inner_toLp_toLp hG hF
    _ = ∫ x, ∑ i, (inner ℂ (d i) (conj (e i σ x) • F x) : ℂ) ∂μ :=
        integral_congr_ae (Eventually.of_forall h2)
    _ = ∑ i, ∫ x, (inner ℂ (d i) (conj (e i σ x) • F x) : ℂ) ∂μ :=
        integral_finsetSum _ fun i _ => h3 i
    _ = ∑ i, inner ℂ (d i) (∫ x, conj (e i σ x) • F x ∂μ) :=
        Finset.sum_congr rfl fun i _ => integral_inner (hint i) (d i)

omit [CompleteSpace E] in
/-- The norm of the approximant. -/
theorem inner_self_approx (e : ι → Fin 2 → α → ℂ) (he : ∀ i σ, MemLp (e i σ) 2 μ)
    {G : α → E} (hG : MemLp G 2 μ) (σ : Fin 2) (d : ι → E)
    (hGd : ∀ x, G x = ∑ i, e i σ x • d i) :
    (inner ℂ (hG.toLp G) (hG.toLp G) : ℂ)
      = ∑ i, ∑ j, (∫ x, conj (e i σ x) * e j σ x ∂μ) * inner ℂ (d i) (d j) := by
  have hint : ∀ i j, Integrable (fun x => conj (e i σ x) * e j σ x) μ := fun i j =>
    MemLp.integrable_mul (p := 2) (q := 2) (he i σ).star (he j σ)
  have h2 : ∀ x, (inner ℂ (G x) (G x) : ℂ)
      = ∑ i, ∑ j, (conj (e i σ x) * e j σ x) * inner ℂ (d i) (d j) := by
    intro x
    rw [hGd, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
  rw [inner_toLp_toLp, integral_congr_ae (Eventually.of_forall h2),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

omit [CompleteSpace E] in
/-- The elementary inequality behind Bessel. -/
theorem two_re_inner_sub_le (c d : E) : 2 * (inner ℂ d c : ℂ).re - ‖d‖ ^ 2 ≤ ‖c‖ ^ 2 := by
  have h1 := @norm_sub_sq ℂ E _ _ _ c d
  have h2 : RCLike.re (inner ℂ c d : ℂ) = (inner ℂ d c : ℂ).re := inner_re_symm (𝕜 := ℂ) c d
  rw [h2] at h1
  nlinarith [sq_nonneg ‖c - d‖]

/-- Squared distance to `Σ_i e_i ⊗ d_i` is at least the squared norm minus the squared norms of the
coefficients. -/
theorem bessel_dist [DecidableEq ι] (e : ι → Fin 2 → α → ℂ) (he : ∀ i σ, MemLp (e i σ) 2 μ)
    (orth : ∀ i j, ∑ σ, ∫ x, conj (e i σ x) * e j σ x ∂μ = if i = j then 1 else 0)
    (F : Fin 2 → α → E) (hF : ∀ σ, MemLp (F σ) 2 μ) (d : ι → E) :
    (∑ σ, ∫ x, ‖F σ x‖ ^ 2 ∂μ) - ∑ i, ‖∑ σ, ∫ x, conj (e i σ x) • F σ x ∂μ‖ ^ 2
      ≤ ∑ σ, ∫ x, ‖F σ x - ∑ i, e i σ x • d i‖ ^ 2 ∂μ := by
  obtain ⟨c, hcdef⟩ : ∃ c : ι → E, ∀ i, c i = ∑ σ, ∫ x, conj (e i σ x) • F σ x ∂μ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : Fin 2 → α → E, ∀ σ x, G σ x = ∑ i, e i σ x • d i :=
    ⟨_, fun _ _ => rfl⟩
  have hG : ∀ σ, MemLp (G σ) 2 μ := fun σ => by
    have h : MemLp (fun x => ∑ i, e i σ x • d i) 2 μ :=
      memLp_finsetSum _ fun i _ => memLp_smul_vec (he i σ) (d i)
    rwa [← funext (hGd σ)] at h
  have cross : ∑ σ, (inner ℂ ((hG σ).toLp (G σ)) ((hF σ).toLp (F σ)) : ℂ).re
      = ∑ i, (inner ℂ (d i) (c i) : ℂ).re := by
    rw [← Complex.re_sum, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_congr rfl fun σ _ => inner_cross e he (hF σ) (hG σ) σ d (hGd σ),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcdef, inner_sum]
  have self : ∑ σ, ‖(hG σ).toLp (G σ)‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
    have h3 : ∑ σ, (inner ℂ ((hG σ).toLp (G σ)) ((hG σ).toLp (G σ)) : ℂ)
        = ∑ i, inner ℂ (d i) (d i) := by
      rw [Finset.sum_congr rfl fun σ _ => inner_self_approx e he (hG σ) σ d (hGd σ),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, orth, ite_mul, one_mul, zero_mul]
      simp
    have h4 := congrArg Complex.re h3
    rw [Complex.re_sum, Complex.re_sum] at h4
    have h5 : ∀ σ, (inner ℂ ((hG σ).toLp (G σ)) ((hG σ).toLp (G σ)) : ℂ).re
        = ‖(hG σ).toLp (G σ)‖ ^ 2 := fun σ => inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h6 : ∀ i, (inner ℂ (d i) (d i) : ℂ).re = ‖d i‖ ^ 2 :=
      fun i => inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [Finset.sum_congr rfl fun σ _ => h5 σ, Finset.sum_congr rfl fun i _ => h6 i] at h4
    exact h4
  have expand : ∀ σ, ∫ x, ‖F σ x - ∑ i, e i σ x • d i‖ ^ 2 ∂μ
      = ‖(hF σ).toLp (F σ)‖ ^ 2
        - 2 * (inner ℂ ((hG σ).toLp (G σ)) ((hF σ).toLp (F σ)) : ℂ).re
        + ‖(hG σ).toLp (G σ)‖ ^ 2 := by
    intro σ
    have h0 : ∫ x, ‖F σ x - ∑ i, e i σ x • d i‖ ^ 2 ∂μ = ∫ x, ‖(F σ - G σ) x‖ ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, hGd]
    have h1 : (inner ℂ ((hF σ).toLp (F σ)) ((hG σ).toLp (G σ)) : ℂ).re
        = (inner ℂ ((hG σ).toLp (G σ)) ((hF σ).toLp (F σ)) : ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    have h2 := @norm_sub_sq ℂ (Lp E 2 μ) _ _ _ ((hF σ).toLp (F σ)) ((hG σ).toLp (G σ))
    rw [h0, integral_norm_sq_toLp ((hF σ).sub (hG σ)), MemLp.toLp_sub (hF σ) (hG σ), h2, ← h1]
    rfl
  have hF2 : ∀ σ, ∫ x, ‖F σ x‖ ^ 2 ∂μ = ‖(hF σ).toLp (F σ)‖ ^ 2 := fun σ =>
    integral_norm_sq_toLp (hF σ)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    two_re_inner_sub_le (c i) (d i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_congr rfl fun σ _ => hF2 σ, Finset.sum_congr rfl fun σ _ => expand σ,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross, self]
  simp only [← hcdef]
  linarith

end Results.Wall.TightAux

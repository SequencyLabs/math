/-
Kinetic energy at prescribed density: checks of the traces, of the density and of admissibility.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Trace
public import Kinetic.Sanity.WeakGradient

/-!
# Checks of `trace`, `massIn`, `kinetic` and `Admissible`

1. **Every basis gives the same value**: `trace_eq_tsum`, `massIn_eq_tsum`, `kinetic_eq_tsum`.
2. **The formulas of the papers**: in an eigenbasis `Tr (-Δ) γ = ∑ λ_i ∫ |∇b_i|²` and
   `Tr 1_A γ = ∑ λ_i ∫_A |b_i|²` (`kinetic_eq_tsum_eigenbasis`, `massIn_eq_tsum_eigenbasis`).
3. **Densities**: an `H¹` density is measurable and has finite mass; `Tr γ = ∫ ρ`; an operator has
   at most one density, given by the pointwise formula in every countable Hilbert basis.
4. **One orbital**: `|f⟩⟨f|` with `‖f‖ ≤ 1` is admissible for `|f|²` and has energy `∫ |∇f|²`.
5. **Finite sums** `∑_k |f_k⟩⟨f_k|` with `f_k ∈ H¹`, not necessarily orthogonal, have the energy
   `∑_k ∫ |∇f_k|²` (`kinetic_sum_rankOne`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic

section Operators

variable {d q : ℕ}

theorem enorm_sq_eq_lintegral {K : Type*} [NormedAddCommGroup K]
    (f : Lp K 2 (volume : Measure (Pos d))) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem setLIntegral_eq_enorm_sq (A : Set (Pos d)) (f : OneBody d q) :
    ∫⁻ x in A, ‖f x‖ₑ ^ 2 = ‖LpToLpRestrictCLM (Pos d) (EuclideanSpace ℂ (Fin q)) ℂ volume 2 A f‖ₑ
        ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
    inv_mul_cancel₀, ENNReal.rpow_one, ENNReal.rpow_ofNat]
  refine lintegral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ A f] with x hx
  rw [hx]

/-- `Tr γ = ∑_i ⟨b_i, γ b_i⟩` for every Hilbert basis `b`. -/
theorem trace_eq_tsum {γ : OneBody d q →L[ℂ] OneBody d q} (hγ : 0 ≤ γ) {ι : Type*}
    (b : HilbertBasis ι ℂ (OneBody d q)) : trace γ = ∑' i, ENNReal.ofReal (⟪b i, γ (b i)⟫_ℂ).re :=
        by
  refine (formTrace_eq_tsum γ (.id ℂ _) b).trans (tsum_congr fun i => ?_)
  rw [← norm_sqrt_sq hγ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- `Tr 1_A γ` can be computed in every Hilbert basis. -/
theorem massIn_eq_tsum (γ : OneBody d q →L[ℂ] OneBody d q) (A : Set (Pos d)) {ι : Type*}
    (b : HilbertBasis ι ℂ (OneBody d q)) : massIn γ A = ∑' i, ∫⁻ x in A, ‖(opSqrt γ (b i)) x‖ₑ ^ 2
        := by
  simp_rw [massIn, setLIntegral_eq_enorm_sq]
  exact formTrace_eq_tsum γ _ b

theorem massIn_univ (γ : OneBody d q →L[ℂ] OneBody d q) : massIn γ Set.univ = trace γ := by
  simp only [massIn, trace, Measure.restrict_univ, enorm_sq_eq_lintegral]

/-- The weak derivative can be tested in `L²`. -/
theorem isWeakGradient_iff_inner {f : OneBody d q} {G : Fin d → OneBody d q} :
    IsWeakGradient (f : Pos d → EuclideanSpace ℂ (Fin q)) (fun j => G j) ↔
      ∀ (j : Fin d) (φ : Pos d → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ) (c :
          EuclideanSpace ℂ (Fin q))
        (a a' : OneBody d q), a =ᵐ[volume] (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • c) →
          a' =ᵐ[volume] (fun x => φ x • c) → ⟪a, f⟫_ℂ = -⟪a', G j⟫_ℂ := by
  have test {ψ : Pos d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (c : EuclideanSpace ℂ
      (Fin q))
      (a g : OneBody d q) (ha : a =ᵐ[volume] fun x => ψ x • c) : ⟪a, g⟫_ℂ = ⟪c, ∫ x, ψ x • g x⟫_ℂ
          := by
    have hint : Integrable (fun x => ψ x • g x) := by
      have h2 : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hc
      have h1 : MemLp (ψ • (g : Pos d → EuclideanSpace ℂ (Fin q))) 1 volume := MemLp.smul h2
          (Lp.memLp g)
      exact memLp_one_iff_integrable.1 h1
    rw [L2.inner_def, ← integral_inner hint]
    refine integral_congr_ae ?_
    filter_upwards [ha] with x hx
    rw [hx, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
  constructor
  · intro h j φ hφ hc c a a' ha ha'
    rw [test ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _) c
        a f ha,
      test hφ.continuous hc c a' _ ha', h.integral_eq j φ hφ hc, inner_neg_right]
  · intro h
    refine ⟨Lp.memLp f, fun j => Lp.memLp _, fun j φ hφ hc => ext_inner_left ℂ fun c => ?_⟩
    have h1 : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) :=
        hc.fderiv_apply ℝ _
    have m1 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • c) 2 volume :=
      (h1.smul continuous_const).memLp_of_hasCompactSupport h2.smul_right
    have m2 : MemLp (fun x => φ x • c) 2 volume :=
      (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
    rw [inner_neg_right, ← test h1 h2 c _ f m1.coeFn_toLp, ← test hφ.continuous hc c _ (G j)
        m2.coeFn_toLp]
    exact h j φ hφ hc c _ _ m1.coeFn_toLp m2.coeFn_toLp

/-- `Tr (-Δ) γ = ∑_i ∫ |∇ γ^{1/2} b_i|²` for every Hilbert basis `b`, also when the value is `⊤`.
-/
theorem kinetic_eq_tsum (γ : OneBody d q →L[ℂ] OneBody d q) {ι : Type*} (b : HilbertBasis ι ℂ
    (OneBody d q)) :
    kinetic γ = ∑' i, dirichlet (opSqrt γ (b i)) := by
  refine le_antisymm ?_ (sum_le_formTrace γ (fun f => dirichlet f) b.orthonormal)
  by_cases htop : ∑' i, dirichlet (opSqrt γ (b i)) = ⊤
  · rw [htop]; exact le_top
  have hH (i : ι) : MemH1 (opSqrt γ (b i)) :=
    dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top htop i))
  choose G hG using hH
  let g (j : Fin d) (i : ι) : OneBody d q := ((hG i).memLp_grad j).toLp
  have hg (i : ι) : dirichlet (opSqrt γ (b i)) = ∑ j, ‖g j i‖ₑ ^ 2 := by
    rw [dirichlet_eq (hG i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [((hG i).memLp_grad j).coeFn_toLp] with x hx
    rw [hx]
  have hG' (i : ι) : IsWeakGradient (opSqrt γ (b i)) fun j => g j i := by
    refine ⟨(hG i).memLp, fun j => Lp.memLp _, fun j φ hφ hc => ?_⟩
    rw [(hG i).integral_eq j φ hφ hc]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [((hG i).memLp_grad j).coeFn_toLp] with x hx
    rw [hx]
  have hsum : ∑' i, dirichlet (opSqrt γ (b i)) = ∑ j, ∑' i, ‖g j i‖ₑ ^ 2 := by
    simp_rw [hg]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  have hfin (j : Fin d) : ∑' i, ‖g j i‖ₑ ^ 2 ≠ ⊤ :=
    fun h => htop (hsum.trans (ENNReal.sum_eq_top.2 ⟨j, Finset.mem_univ j, h⟩))
  choose M hM using fun j => exists_operator b (g j) (hfin j)
  -- `M j = ∂_j γ^{1/2}` on the whole space
  have hW (f : OneBody d q) : IsWeakGradient (opSqrt γ f) fun j => M j f := by
    refine isWeakGradient_iff_inner.2 fun j φ hφ hc c a a' ha ha' => ?_
    have : innerSL ℂ a ∘L opSqrt γ = -(innerSL ℂ a' ∘L M j) := by
      refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
      · rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
      · rintro _ ⟨i, rfl⟩
        simpa [hM] using isWeakGradient_iff_inner.1 (hG' i) j φ hφ hc c a a' ha ha'
    simpa using congr($this f)
  refine iSup_le fun N => iSup₂_le fun u hu => ?_
  calc ∑ n, dirichlet (opSqrt γ (u n)) = ∑ n, ∑ j, ‖M j (u n)‖ₑ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [dirichlet_eq (hW (u n))]
        simp_rw [enorm_sq_eq_lintegral]
    _ = ∑ j, ∑ n, ‖M j (u n)‖ₑ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ∑' i, ‖M j (b i)‖ₑ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← tsum_fintype (L := .unconditional _)]
        exact tsum_sq_le_basis (M j) hu b
    _ = ∑' i, dirichlet (opSqrt γ (b i)) := by simp_rw [hsum, hM]

theorem dirichlet_smul_coe (c : ℂ) (f : OneBody d q) : dirichlet (c • f : OneBody d q) = ‖c‖ₑ ^ 2 *
    dirichlet f := by
  rw [dirichlet_congr (Lp.coeFn_smul c f)]
  exact dirichlet_const_smul _ c

theorem setLIntegral_smul_coe (A : Set (Pos d)) (c : ℂ) (f : OneBody d q) :
    ∫⁻ x in A, ‖(c • f : OneBody d q) x‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ∫⁻ x in A, ‖f x‖ₑ ^ 2 := by
  rw [setLIntegral_eq_enorm_sq, setLIntegral_eq_enorm_sq, map_smul, eNorm_smul, mul_pow]

section Eigenbasis

variable {γ : OneBody d q →L[ℂ] OneBody d q} (hγ : 0 ≤ γ) {ι : Type*} (b : HilbertBasis ι ℂ
    (OneBody d q))
  {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hb : ∀ i, γ (b i) = (l i : ℂ) • b i)

include hγ hl hb

/-- **The formula of the papers.** If `γ = ∑ λ_i |b_i⟩⟨b_i|`, then `Tr (-Δ) γ = ∑ λ_i ∫ |∇ b_i|²`.
-/
theorem kinetic_eq_tsum_eigenbasis : kinetic γ = ∑' i, ENNReal.ofReal (l i) * dirichlet (b i) := by
  rw [kinetic_eq_tsum γ b]
  refine tsum_congr fun i => ?_
  rw [sqrt_apply_eigenvector hγ (hl i) (hb i), dirichlet_smul_coe, enorm_sqrt_sq (hl i)]

/-- If `γ = ∑ λ_i |b_i⟩⟨b_i|`, then `Tr 1_A γ = ∑ λ_i ∫_A |b_i|²`, that is, `ρ_γ = ∑ λ_i |b_i|²`.
-/
theorem massIn_eq_tsum_eigenbasis (A : Set (Pos d)) :
    massIn γ A = ∑' i, ENNReal.ofReal (l i) * ∫⁻ x in A, ‖(b i) x‖ₑ ^ 2 := by
  rw [massIn_eq_tsum γ A b]
  refine tsum_congr fun i => ?_
  rw [sqrt_apply_eigenvector hγ (hl i) (hb i), setLIntegral_smul_coe, enorm_sqrt_sq (hl i)]

end Eigenbasis

theorem IsH1Density.aemeasurable {ρ : Pos d → ℝ} (h : IsH1Density ρ) : AEMeasurable ρ := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  refine (hG.memLp.aestronglyMeasurable.aemeasurable.pow_const 2).congr ?_
  filter_upwards [h.nonneg] with x hx
  exact Real.sq_sqrt hx

/-- The mass of an `H¹` density is finite. -/
theorem IsH1Density.mass_lt_top {ρ : Pos d → ℝ} (h : IsH1Density ρ) : ∫⁻ x, ENNReal.ofReal (ρ x) <
    ⊤ := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (lintegral_sq_lt_top hG.memLp)
  filter_upwards [h.nonneg] with x hx
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, Real.sq_sqrt
      hx]

theorem IsH1Density.gradCost_lt_top {ρ : Pos d → ℝ} (h : IsH1Density ρ) : gradCost ρ < ⊤ :=
  dirichlet_lt_top_iff.2 h.sqrt_memH1

/-- `Tr γ = ∫ ρ`. For an `H¹` density the condition `trace γ < ⊤` therefore follows from the
others. -/
theorem Admissible.trace_eq {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ} (h : Admissible γ
    ρ) :
    trace γ = ∫⁻ x, ENNReal.ofReal (ρ x) := by
  rw [← massIn_univ, h.density _ .univ, Measure.restrict_univ]

/-- `γ` has at most one density. -/
theorem Admissible.density_unique {γ : OneBody d q →L[ℂ] OneBody d q} {ρ ρ' : Pos d → ℝ} (h :
    Admissible γ ρ)
    (h' : Admissible γ ρ') (hρ : IsH1Density ρ) (hρ' : IsH1Density ρ') : ρ =ᵐ[volume] ρ' := by
  have := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hρ.aemeasurable.ennreal_ofReal
    hρ'.aemeasurable.ennreal_ofReal fun A hA _ => (h.density A hA).symm.trans (h'.density A hA)
  filter_upwards [this, hρ.nonneg, hρ'.nonneg] with x hx h1 h2
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 hx

/-- `ρ(x) = ∑_i |(γ^{1/2} b_i)(x)|²` almost everywhere, for every Hilbert basis. For an eigenbasis
this is `∑ λ_i |b_i(x)|²`, the diagonal of the kernel summed over spin. -/
theorem Admissible.density_ae_eq {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ} (h :
    Admissible γ ρ)
    (hρ : IsH1Density ρ) {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (OneBody d q)) :
    ∀ᵐ x, ENNReal.ofReal (ρ x) = ∑' i, ‖(opSqrt γ (b i)) x‖ₑ ^ 2 := by
  have hm (i : ι) : AEMeasurable (fun x => ‖(opSqrt γ (b i)) x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hρ.aemeasurable.ennreal_ofReal
    (AEMeasurable.tsum hm) fun A hA _ => ?_
  rw [← h.density A hA, massIn_eq_tsum γ A b, lintegral_tsum fun i => (hm i).restrict]

open InnerProductSpace in
/-- **One orbital.** `|f⟩⟨f|` with `‖f‖ ≤ 1` is admissible for the density `|f|²`. -/
theorem admissible_rankOne {f : OneBody d q} (hf : ‖f‖ ≤ 1) :
    Admissible (rankOne ℂ f f) fun x => ‖f x‖ ^ 2 where
  nonneg := (ContinuousLinearMap.nonneg_iff_isPositive).2 (isPositive_rankOne_self f)
  le_one := rankOne_le_one hf
  traceClass := by
    rw [trace, formTrace_rankOne (fun c f => by rw [eNorm_smul, mul_pow])]
    exact ENNReal.pow_lt_top eNorm_lt_top
  density A _ := by
    rw [massIn, formTrace_rankOne (setLIntegral_smul_coe A)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

open InnerProductSpace in
/-- **One orbital.** Its kinetic energy is `∫ |∇f|²`, with the value `⊤` if `f ∉ H¹`. -/
theorem kinetic_rankOne (f : OneBody d q) : kinetic (rankOne ℂ f f) = dirichlet f :=
  formTrace_rankOne dirichlet_smul_coe f

/-- Elements of `L²` in `H¹` have a weak gradient made of elements of `L²`. -/
theorem MemH1.exists_grad {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : Lp K 2 (volume : Measure (Pos d))} (h : MemH1 (f : Pos d → K)) :
    ∃ G : Fin d → Lp K 2 (volume : Measure (Pos d)), IsWeakGradient f fun j => G j := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun j => (hG.memLp_grad j).toLp, hG.memLp, fun j => Lp.memLp _, fun j φ hφ hc => ?_⟩
  rw [hG.integral_eq j φ hφ hc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(hG.memLp_grad j).coeFn_toLp] with x hx
  rw [hx]

/-- The weak gradient of a finite linear combination of elements of `L²`. -/
theorem isWeakGradient_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) {f : ι → OneBody d q}
    {G : ι → Fin d → OneBody d q} (h : ∀ i ∈ s, IsWeakGradient (f i) fun j => G i j) :
    IsWeakGradient (∑ i ∈ s, c i • f i : OneBody d q)
      fun j => (∑ i ∈ s, c i • G i j : OneBody d q) := by
  refine isWeakGradient_iff_inner.2 fun j φ hφ hc v a a' ha ha' => ?_
  rw [inner_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_right, inner_smul_right,
    isWeakGradient_iff_inner.1 (h i hi) j φ hφ hc v a a' ha ha', mul_neg]

/-- On a finite dimensional subspace of `H¹` the weak gradient is given by bounded operators. -/
theorem exists_gradient_operator (E : Submodule ℂ (OneBody d q)) [FiniteDimensional ℂ E]
    (hE : ∀ f ∈ E, MemH1 (f : Pos d → EuclideanSpace ℂ (Fin q))) :
    ∃ K : Fin d → OneBody d q →L[ℂ] OneBody d q,
      ∀ f ∈ E, IsWeakGradient (f : Pos d → EuclideanSpace ℂ (Fin q)) fun j => K j f := by
  let b := stdOrthonormalBasis ℂ E
  choose G hG using fun i => (hE (b i) (b i).2).exists_grad
  refine ⟨fun j => ∑ i, InnerProductSpace.rankOne ℂ (G i j) (b i : OneBody d q), fun f hf => ?_⟩
  have h1 : f = ∑ i, ⟪(b i : OneBody d q), f⟫_ℂ • (b i : OneBody d q) := by
    have := congrArg (Subtype.val) (b.sum_repr' ⟨f, hf⟩)
    simpa using this.symm
  have h2 := isWeakGradient_sum_smul Finset.univ (fun i => ⟪(b i : OneBody d q), f⟫_ℂ)
    fun i _ => hG i
  rw [← h1] at h2
  simpa only [sum_apply, InnerProductSpace.rankOne_apply] using h2

open InnerProductSpace in
/-- `Tr 1_A ∑_k |f_k⟩⟨f_k| = ∑_k ∫_A |f_k|²`. The `f_k` need not be orthogonal. -/
theorem massIn_sum_rankOne {ι : Type*} (s : Finset ι) (f : ι → OneBody d q) (A : Set (Pos d)) :
    massIn (∑ k ∈ s, rankOne ℂ (f k) (f k)) A = ∑ k ∈ s, ∫⁻ x in A, ‖f k x‖ₑ ^ 2 := by
  simp_rw [massIn, setLIntegral_eq_enorm_sq]
  exact formTrace_sum_rankOne _ s f

open InnerProductSpace in
/-- `Tr (-Δ) ∑_k |f_k⟩⟨f_k| = ∑_k ∫ |∇f_k|²` for finitely many `f_k ∈ H¹`, which need not be
orthogonal. -/
theorem kinetic_sum_rankOne {ι : Type*} [Fintype ι] {f : ι → OneBody d q}
    (hf : ∀ k, MemH1 (f k : Pos d → EuclideanSpace ℂ (Fin q))) :
    kinetic (∑ k, rankOne ℂ (f k) (f k)) = ∑ k, dirichlet (f k) := by
  set E := Submodule.span ℂ (Set.range f) with hE
  have hfin : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  have hEH : ∀ g ∈ E, MemH1 (g : Pos d → EuclideanSpace ℂ (Fin q)) := by
    intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg
    choose G hG using fun k => (hf k).exists_grad
    exact ⟨_, isWeakGradient_sum_smul Finset.univ c fun k _ => hG k⟩
  obtain ⟨K, hK⟩ := exists_gradient_operator E hEH
  have hd {g : OneBody d q} (hg : g ∈ E) : dirichlet g = ∑ j, ‖K j g‖ₑ ^ 2 := by
    rw [dirichlet_eq (hK g hg)]
    simp_rw [enorm_sq_eq_lintegral]
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (OneBody d q)
  set γ := ∑ k, rankOne ℂ (f k) (f k) with hγ
  calc kinetic γ = ∑' i, ∑ j, ‖K j (opSqrt γ (b i))‖ₑ ^ 2 := by
        rw [kinetic_eq_tsum γ b]
        exact tsum_congr fun i => hd (opSqrt_sum_rankOne_mem_span f _)
    _ = ∑ j, ∑' i, ‖K j (opSqrt γ (b i))‖ₑ ^ 2 :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ j, ∑ k, ‖K j (f k)‖ₑ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← formTrace_eq_tsum γ (K j) b]
        exact formTrace_sum_rankOne (K j) Finset.univ f
    _ = ∑ k, dirichlet (f k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (hd (Submodule.subset_span ⟨k, rfl⟩)).symm

/-- Admissibility depends on the density only up to null sets. -/
theorem Admissible.congr {γ : OneBody d q →L[ℂ] OneBody d q} {ρ ρ' : Pos d → ℝ}
    (h : Admissible γ ρ) (hρ : ρ =ᵐ[volume] ρ') : Admissible γ ρ' := by
  refine ⟨h.nonneg, h.le_one, h.traceClass, fun A hA => (h.density A hA).trans ?_⟩
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hρ] with x hx
  rw [hx]

open InnerProductSpace in
/-- `∑_k |f_k⟩⟨f_k|` is admissible for the density `∑_k |f_k|²` as soon as it is at most `1`. -/
theorem admissible_sum_rankOne {ι : Type*} [Fintype ι] {f : ι → OneBody d q}
    (h : ∑ k, rankOne ℂ (f k) (f k) ≤ 1) :
    Admissible (∑ k, rankOne ℂ (f k) (f k)) fun x => ∑ k, ‖f k x‖ ^ 2 where
  nonneg := sum_rankOne_nonneg _ f
  le_one := h
  traceClass := by
    rw [← massIn_univ, massIn_sum_rankOne]
    refine ENNReal.sum_lt_top.2 fun k _ => ?_
    rw [Measure.restrict_univ]
    exact lintegral_sq_lt_top (Lp.memLp (f k))
  density A _ := by
    rw [massIn_sum_rankOne, ← lintegral_finsetSum' _ fun k _ =>
      ((Lp.aestronglyMeasurable (f k)).eNorm.pow_const 2).restrict]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Operators

end Kinetic

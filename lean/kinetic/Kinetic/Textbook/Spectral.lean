/-
Kinetic energy at prescribed density: every trace-class `0 ≤ γ ≤ 1` has eigenfunction form.
-/
module

public import Kinetic.Sanity.Factorization
public import Kinetic.Sanity.Orbitals
public import Kinetic.Textbook.Statement
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The spectral theorem for a positive trace-class operator

Every operator `0 ≤ γ ≤ 1` of finite trace on `L²(ℝ^d; ℂ^q)`, `d, q ≥ 1`, is
`∑ λ_i |ψ_i⟩⟨ψ_i|` with an orthonormal sequence `ψ_i` and numbers `0 ≤ λ_i ≤ 1` of finite sum
(`exists_densityMatrix`).  The steps:

1. `γ^{1/2}` is a Hilbert–Schmidt operator, hence compact
   (`isCompactOperator_of_hilbertSchmidt`), and so is `γ`;
2. a compact `0 ≤ γ ≤ 1` has a Hilbert basis of eigenvectors (`exists_eigenbasis`);
3. the space is separable and has infinite dimension (`not_finiteDimensional`), so the basis can be
   numbered by `ℕ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ComplexOrder

namespace Kinetic.Textbook

/-! ## Compact operators on a Hilbert space -/

section Abstract

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator with `∑ ‖S b_i‖² < ∞` in a Hilbert basis is compact. -/
theorem isCompactOperator_of_hilbertSchmidt {ι : Type*} (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : Summable fun i => ‖S (b i)‖ ^ 2) : IsCompactOperator S := by
  classical
  let F : Finset ι → H →L[ℂ] H := fun s =>
    ∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (S (b i))) ∘L (innerSL ℂ (b i))
  have hFapp (s : Finset ι) (x : H) : F s x = ∑ i ∈ s, ⟪b i, x⟫_ℂ • S (b i) := by
    simp [F]
  have hF (s : Finset ι) : IsCompactOperator (F s) := by
    have : F s ∈ compactOperator (RingHom.id ℂ) H H := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℂ (S (b i)))).comp_clm (innerSL ℂ (b i))
    exact this
  have hsum (x : H) : HasSum (fun i => ⟪b i, x⟫_ℂ • S (b i)) (S x) := by
    have h := (b.hasSum_repr x).mapL S
    simpa [b.repr_apply_apply] using h
  -- tail estimate
  have key (s : Finset ι) (x : H) :
      ‖S x - F s x‖ ≤ √(∑' i : {i // i ∉ s}, ‖S (b i)‖ ^ 2) * ‖x‖ := by
    have h1 : HasSum (fun i : {i // i ∉ s} => ⟪b i, x⟫_ℂ • S (b i)) (S x - F s x) := by
      rw [hFapp]
      exact (s.hasSum_compl_iff (f := fun i => ⟪b i, x⟫_ℂ • S (b i))).2 (by simpa using hsum x)
    refine le_of_tendsto h1.norm (Eventually.of_forall fun t => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt t _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact (hS.subtype _).sum_le_tsum t fun i _ => sq_nonneg _
    · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      exact (b.orthonormal.comp _ Subtype.val_injective).sum_inner_products_le x
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hF)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun s : Finset ι => √(∑' i : {i // i ∉ s}, ‖S (b i)‖ ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_tsum_compl_atTop_zero fun i => ‖S (b i)‖ ^ 2).sqrt
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hz
  rw [norm_sub_rev]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => by
    simpa using key s x

/-- A compact `0 ≤ γ ≤ 1` has a Hilbert basis of eigenvectors with eigenvalues in `[0,1]`. -/
theorem exists_eigenbasis {γ : H →L[ℂ] H} (hc : IsCompactOperator γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧ (∀ i, l i ≤ 1) ∧
      ∀ i, γ (b i) = (l i : ℂ) • b i := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.1 h0
  have hs : (γ : H →ₗ[ℂ] H).IsSymmetric := hp.isSymmetric
  let E : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace (γ : Module.End ℂ H) μ
  have hcl (μ : ℂ) : IsClosed (E μ : Set H) := by
    have : (E μ : Set H) = {x | γ x = μ • x} := by
      ext x; simp [E]
    rw [this]
    exact isClosed_eq γ.continuous (continuous_const_smul μ)
  have hcomp (μ : ℂ) : CompleteSpace (E μ) := (hcl μ).completeSpace_coe
  choose w b0 hb0 using fun μ : ℂ => exists_hilbertBasis ℂ (E μ)
  have hon := hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (v_family := fun μ => (b0 μ)) fun μ => (b0 μ).orthonormal
  let v : (Σ μ : ℂ, w μ) → H := fun a => ((b0 a.1 a.2 : E a.1) : H)
  have hv : Orthonormal ℂ v := hon
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
      ← Submodule.orthogonal_closure (Submodule.span ℂ (Set.range v))]
    refine Submodule.orthogonal_le (iSup_le fun μ x hx => ?_)
    have h2 := (b0 μ).hasSum_repr ⟨x, hx⟩
    have h3 := h2.mapL (E μ).subtypeL
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h3
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
    refine Submodule.le_topologicalClosure _ ?_
    simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hsp
  have hbv (a : Σ μ : ℂ, w μ) : b a = v a := by
    simp only [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have heig (a : Σ μ : ℂ, w μ) : γ (v a) = a.1 • v a :=
    Module.End.mem_eigenspace_iff.1 (b0 a.1 a.2).2
  have hin (a : Σ μ : ℂ, w μ) : ⟪v a, γ (v a)⟫_ℂ = a.1 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 a]; simp
  have hpos (a : Σ μ : ℂ, w μ) : 0 ≤ a.1 := by
    have := hp.inner_nonneg_right (v a)
    rwa [hin] at this
  have hre (a : Σ μ : ℂ, w μ) : ((a.1.re : ℝ) : ℂ) = a.1 := by
    obtain ⟨_, hi⟩ := Complex.nonneg_iff.1 (hpos a)
    exact Complex.ext (by simp) (by simpa using hi)
  refine ⟨Σ μ : ℂ, w μ, b, fun a => a.1.re, fun a => (Complex.nonneg_iff.1 (hpos a)).1, fun a => ?_,
    fun a => ?_⟩
  · have := (ContinuousLinearMap.nonneg_iff_isPositive.1 (sub_nonneg.2 h1)).inner_nonneg_right (v a)
    rw [sub_apply, inner_sub_right, hin, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, hv.1 a] at this
    have := (Complex.nonneg_iff.1 this).1
    simpa using this
  · rw [hbv, heig, hre]

end Abstract

/-! ## Operators on `L²(ℝ^d; ℂ^q)` -/

variable {d q : ℕ}

/-- The operator `∑ λ_i |ψ_i⟩⟨ψ_i|`. -/
def DensityMatrix.toOperator (γ : DensityMatrix d q) : OneBody d q →L[ℂ] OneBody d q :=
  Kinetic.orbitalOperator γ.occ γ.ψ

/-- `L²(ℝ^d; ℂ^q)` has infinite dimension for `d, q ≥ 1`. -/
theorem not_finiteDimensional (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ¬ FiniteDimensional ℂ (OneBody d q) := by
  intro hfin
  let c (n : ℕ) : Rd d := EuclideanSpace.single ⟨0, hd⟩ (3 * n : ℝ)
  let e : Cq q := EuclideanSpace.single ⟨0, hq⟩ 1
  have hμ (n : ℕ) : volume (Metric.ball (c n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let f (n : ℕ) : OneBody d q := indicatorConstLp 2 measurableSet_ball (hμ n) e
  have hdisj {m n : ℕ} (h : m ≠ n) : Disjoint (Metric.ball (c m) 1) (Metric.ball (c n) 1) := by
    refine Metric.ball_disjoint_ball ?_
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      have : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
      exact_mod_cast this
    have h2 : dist (c m) (c n) = |3 * (m : ℝ) - 3 * n| := by
      rw [EuclideanSpace.dist_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp [c, Real.dist_eq, Real.sqrt_sq_eq_abs]
      · intro b _ hb
        simp [c, hb]
      · simp
    rw [h2, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hli : LinearIndependent ℂ f := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n => ?_) fun m n h => ?_
    · rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
      have h1 : volume.real (Metric.ball (c n) 1) ≠ 0 :=
        (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' (hμ n)).ne'
      have h2 : ‖e‖ = 1 := by simp [e]
      rw [h2, one_mul]
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne measureReal_nonneg h1.symm) _).ne'
    · change ⟪f m, f n⟫_ℂ = 0
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_ball) (hμs := hμ n) (c := e)), ae_restrict_mem measurableSet_ball]
        with x hx hxm
      rw [hx, Set.indicator_of_notMem (Set.disjoint_left.1 (hdisj h) hxm)]
      simp
  exact not_finite_iff_infinite.2 inferInstance hli.finite

/-- **Every trace-class `0 ≤ γ ≤ 1` is of the form `∑ λ_i |ψ_i⟩⟨ψ_i|`.** -/
theorem exists_densityMatrix (hd : 1 ≤ d) (hq : 1 ≤ q) {γ : OneBody d q →L[ℂ] OneBody d q}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ht : Kinetic.trace γ < ⊤) :
    ∃ γ' : DensityMatrix d q, γ'.toOperator = γ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (OneBody d q) := Lp.SecondCountableTopology
  -- `γ` is compact
  have hc : IsCompactOperator γ := by
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (OneBody d q)
    rw [Kinetic.trace_eq_tsum h0 b] at ht
    have hs : IsCompactOperator (opSqrt γ) := by
      refine isCompactOperator_of_hilbertSchmidt b _ ?_
      refine (ENNReal.summable_toReal ht.ne).congr fun i => ?_
      rw [← Kinetic.norm_sqrt_sq h0, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [← Kinetic.opSqrt_mul_self γ h0]
    exact hs.comp_clm (opSqrt γ)
  obtain ⟨ι, b, l, hl0, hl1, hb⟩ := exists_eigenbasis hc h0 h1
  have hcount : Countable ι := Kinetic.countable_basis b
  have hinf : Infinite ι := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have := Fintype.ofFinite ι
    exact not_finiteDimensional hd hq b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  have hls : Summable l := by
    rw [Kinetic.trace_eq_tsum h0 b] at ht
    refine (ENNReal.summable_toReal ht.ne).congr fun i => ?_
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp [hl0 i]
  let γ' : DensityMatrix d q :=
    { ψ := b ∘ e
      occ := l ∘ e
      orthonormal := b.orthonormal.comp _ e.injective
      occ_nonneg := fun i => hl0 _
      occ_le_one := fun i => hl1 _
      summable_occ := e.summable_iff.2 hls }
  refine ⟨γ', ?_⟩
  ext1 x
  have h2 := Kinetic.hasSum_orbitalOperator_apply γ'.occ_nonneg γ'.summable_occ γ'.orthonormal x
  have h3 : HasSum (fun i => (l i : ℂ) • ⟪b i, x⟫_ℂ • b i) (γ x) := by
    have := (b.hasSum_repr x).mapL γ
    refine this.congr_fun fun i => ?_
    rw [map_smul, hb, b.repr_apply_apply, smul_comm]
  exact h2.unique (e.hasSum_iff.2 h3)

end Kinetic.Textbook

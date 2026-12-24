module

public import NextOrder.Fourth.OneVariable.Diagonal
public import Kinetic.Textbook.Spectral

/-!
# An eigenbasis of a diagonal operator plus a bounded one (part of node N3)

`H` is a Hilbert space with a Hilbert basis `b`, `m` a family of numbers with `m_n → ∞`, and `W`
bounded and self-adjoint.  `exists_basis`: the operator `diag(m) - W` has a complete orthonormal
sequence of eigenvectors, and the eigenvalues tend to infinity.

The operator is not bounded, and it is not defined here.  That `φ` is an eigenvector with the
eigenvalue `e` is said in terms of coefficients: `m_n⟨b_n, φ⟩ - ⟨b_n, Wφ⟩ = e⟨b_n, φ⟩` for all `n`.

Proof: for `m_n ≥ c ≥ 2‖W‖ + 1` let `S = diag(m_n^{-1/2})` (`exists_diag`).  `S` is compact
(`isCompactOperator_diag`), and the resolvent `R = S(1 - SWS)⁻¹S` (`Fourth.OV.resA`) is compact with
`0 ≤ R ≤ 1`.  The eigenvectors of `R` are the eigenvectors that are looked for, because of
`R = S² + S²WR`; the eigenvalues are inverse to each other.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Topology Complex
open scoped InnerProductSpace ComplexOrder

namespace NextOrder.OneTheorem.Upper.A2

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-! ## 1. Diagonal operators -/

/-- Two vectors with the same coefficients are equal. -/
theorem ext_basis (b : HilbertBasis ι ℂ H) {x y : H} (h : ∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) :
    x = y := by
  refine b.repr.injective (lp.ext (funext fun i => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, h i]

/-- A bounded family of numbers defines a diagonal operator. -/
theorem exists_diag (b : HilbertBasis ι ℂ H) {s : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, |s i| ≤ C) :
    ∃ S : H →L[ℂ] H, (∀ x i, ⟪b i, S x⟫_ℂ = s i * ⟪b i, x⟫_ℂ) ∧ ‖S‖ ≤ C := by
  have h1 (x : H) (i : ι) : ‖(s i : ℂ) * ⟪b i, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hs i
  have h2 (x : H) : Memℓp (fun i => (s i : ℂ) * ⟪b i, x⟫_ℂ) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) (h1 x)
      ((b.summable_norm_inner_sq x).mul_left _)
  let T : H → H := fun x => b.repr.symm ⟨_, h2 x⟩
  have h3 (x : H) (i : ι) : ⟪b i, T x⟫_ℂ = s i * ⟪b i, x⟫_ℂ := by
    rw [← b.repr_apply_apply]
    simp only [T, LinearIsometryEquiv.apply_symm_apply]
    rfl
  let L : H →ₗ[ℂ] H :=
    { toFun := T
      map_add' := fun x y => ext_basis b fun i => by
        rw [inner_add_right, h3, h3, h3, inner_add_right, mul_add]
      map_smul' := fun a x => ext_basis b fun i => by
        rw [RingHom.id_apply, inner_smul_right, h3, h3, inner_smul_right]; ring }
  refine ⟨L.mkContinuous C fun x => ?_, h3, LinearMap.mkContinuous_norm_le _ hC _⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg x))
  rw [mul_pow, ← b.tsum_norm_inner_sq x, ← b.tsum_norm_inner_sq (L x), ← tsum_mul_left]
  refine (b.summable_norm_inner_sq _).tsum_le_tsum (fun i => ?_)
    ((b.summable_norm_inner_sq x).mul_left _)
  change ‖⟪b i, T x⟫_ℂ‖ ^ 2 ≤ _
  rw [h3]
  exact h1 x i

variable [CompleteSpace H]

/-- A diagonal operator is self-adjoint. -/
theorem isSelfAdjoint_diag (b : HilbertBasis ι ℂ H) {s : ι → ℝ} {S : H →L[ℂ] H}
    (hS : ∀ x i, ⟪b i, S x⟫_ℂ = s i * ⟪b i, x⟫_ℂ) : IsSelfAdjoint S := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner]
  refine tsum_congr fun i => ?_
  rw [hS, ← inner_conj_symm (S x), hS, map_mul, conj_ofReal, inner_conj_symm]
  ring

/-- A diagonal operator whose entries tend to zero is compact. -/
theorem isCompactOperator_diag (b : HilbertBasis ι ℂ H) {s : ι → ℝ} {S : H →L[ℂ] H}
    (hS : ∀ x i, ⟪b i, S x⟫_ℂ = s i * ⟪b i, x⟫_ℂ) (h0 : Tendsto s cofinite (𝓝 0)) :
    IsCompactOperator S := by
  classical
  have hcl : IsClosed {A : H →L[ℂ] H | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hf : {i | ¬ |s i| < ε / 2}.Finite := by
    have := (tendsto_zero_iff_abs_tendsto_zero s).1 h0
    exact (this.eventually_lt_const (half_pos hε) : ∀ᶠ i in cofinite, |s i| < ε / 2)
  let F : H →L[ℂ] H := ∑ i ∈ hf.toFinset,
    (ContinuousLinearMap.toSpanSingleton ℂ ((s i : ℂ) • b i)) ∘L (innerSL ℂ (b i))
  have hF : IsCompactOperator F := by
    have : F ∈ compactOperator (RingHom.id ℂ) H H := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℂ ((s i : ℂ) • b i))).comp_clm (innerSL ℂ (b i))
    exact this
  have hFa (x : H) (i : ι) : ⟪b i, F x⟫_ℂ = if i ∈ hf.toFinset then s i * ⟪b i, x⟫_ℂ else 0 := by
    have h1 : F x = ∑ j ∈ hf.toFinset, ⟪b j, x⟫_ℂ • (s j : ℂ) • b j := by
      simp [F]
    rw [h1, inner_sum, ← Finset.sum_ite_eq hf.toFinset i fun j => (s j : ℂ) * ⟪b j, x⟫_ℂ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs with h
    · ring
    · ring
  refine ⟨F, hF, ?_⟩
  obtain ⟨D, hD, hD'⟩ := exists_diag b (s := fun i => if i ∈ hf.toFinset then 0 else s i)
    (half_pos hε).le fun i => by
      by_cases h : i ∈ hf.toFinset
      · rw [ite_eq_left h, abs_zero]; exact (half_pos hε).le
      · rw [ite_eq_right h]
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
        exact h.le
  have hE : S - F = D := by
    ext1 x
    refine ext_basis b fun i => ?_
    rw [sub_apply, inner_sub_right, hS, hFa, hD]
    split_ifs <;> simp
  rw [dist_eq_norm, hE]
  exact hD'.trans_lt (half_lt_self hε)

/-! ## 2. The eigenvalues of a compact operator tend to zero -/

omit [CompleteSpace H] in
/-- The eigenvalues of a compact operator for an orthonormal family of eigenvectors tend to zero. -/
theorem tendsto_eigenvalue {b : ι → H} (hb : Orthonormal ℂ b) {R : H →L[ℂ] H}
    (hc : IsCompactOperator R) {l : ι → ℝ} (hl : ∀ i, R (b i) = (l i : ℂ) • b i) :
    Tendsto l cofinite (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  change {i | ¬ dist (l i) 0 < ε}.Finite
  have hK := (hc.isCompact_closure_image_closedBall (f := (R : H →ₗ[ℂ] H)) 1).totallyBounded
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK (ε / 2) (half_pos hε)
  have h1 (i : ι) : ∃ y ∈ t, dist (R (b i)) y < ε / 2 := by
    have h2 : R (b i) ∈ closure ((R : H →ₗ[ℂ] H) '' Metric.closedBall 0 1) :=
      subset_closure ⟨b i, by simp [hb.1 i], rfl⟩
    simpa using hcov h2
  choose y hy hyd using h1
  refine Set.Finite.of_finite_image (f := y) (ht.subset ?_) fun i hi j hj hij => ?_
  · rintro _ ⟨i, -, rfl⟩; exact hy i
  by_contra hne
  have h2 : dist (R (b i)) (R (b j)) < ε := by
    have h3 := hyd i
    have h4 := hyd j
    change y i = y j at hij
    rw [← hij] at h4
    linarith [dist_triangle_right (R (b i)) (R (b j)) (y i)]
  have h3 : ε ≤ |l i| := by simpa using hi
  have h5 : ⟪b i, R (b i) - R (b j)⟫_ℂ = l i := by
    rw [hl, hl, inner_sub_right, inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.1 hb, orthonormal_iff_ite.1 hb, ite_eq_left rfl, ite_eq_right hne]
    simp
  have h6 : |l i| ≤ ‖R (b i) - R (b j)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (b i) (R (b i) - R (b j))
    rwa [h5, hb.1 i, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
  rw [dist_eq_norm] at h2
  linarith

/-! ## 3. The eigenbasis -/

/-- An operator with `0 ≤ ⟨w, Rw⟩` and `‖R‖ ≤ 1` lies between `0` and `1`. -/
theorem nonneg_le_one {R : H →L[ℂ] H} (hs : IsSelfAdjoint R) (h0 : ∀ w, 0 ≤ (⟪w, R w⟫_ℂ).re)
    (h1 : ‖R‖ ≤ 1) : 0 ≤ R ∧ R ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hs, fun w => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm]
    exact (h0 w).trans_eq (conj_re _).symm
  · refine hs.le_algebraMap_norm_self.trans ?_
    have h2 := algebraMap_mono (H →L[ℂ] H) h1
    rwa [map_one] at h2

/-- **An eigenbasis of `diag(m) - W`.** -/
theorem exists_basis [TopologicalSpace.SeparableSpace H] [Infinite ι] (b : HilbertBasis ι ℂ H)
    {m : ι → ℝ} {W : H →L[ℂ] H} (hW : IsSelfAdjoint W) (hm : ∀ i, 2 * ‖W‖ + 1 ≤ m i)
    (hmt : Tendsto m cofinite atTop) :
    ∃ (φ : HilbertBasis ℕ ℂ H) (e : ℕ → ℝ), Tendsto e atTop atTop ∧
      ∀ i n, m n * ⟪b n, φ i⟫_ℂ - ⟪b n, W (φ i)⟫_ℂ = e i * ⟪b n, φ i⟫_ℂ := by
  set c := 2 * ‖W‖ + 1 with hc
  have hW0 := norm_nonneg W
  have hc0 : 0 < c := by positivity
  have hm0 (i : ι) : 0 < m i := hc0.trans_le (hm i)
  have hs0 (i : ι) : 0 < (√(m i))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (hm0 i))
  have hs2 (i : ι) : (√(m i))⁻¹ * (√(m i))⁻¹ = (m i)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hm0 i).le]
  obtain ⟨S, hS, hSn⟩ := exists_diag b (s := fun i => (√(m i))⁻¹) (C := (√c)⁻¹) (by positivity)
    fun i => by
      rw [abs_of_pos (hs0 i)]
      exact inv_anti₀ (Real.sqrt_pos.2 hc0) (Real.sqrt_le_sqrt (hm i))
  have hSs := isSelfAdjoint_diag b hS
  have hSc : IsCompactOperator S := isCompactOperator_diag b hS
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmt))
  have hSS : ‖S‖ * ‖S‖ ≤ c⁻¹ := by
    refine (mul_le_mul hSn hSn (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_inv, Real.mul_self_sqrt hc0.le]
  have hK : ‖S * W * S‖ ≤ 1 / 2 := by
    calc ‖S * W * S‖ ≤ ‖S‖ * ‖W‖ * ‖S‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ = ‖S‖ * ‖S‖ * ‖W‖ := by ring
      _ ≤ c⁻¹ * ‖W‖ := by gcongr
      _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hc0]; linarith
  set R := Fourth.OV.resA S W with hR
  have hRs : IsSelfAdjoint R := Fourth.OV.isSelfAdjoint_resA hSs hW
  obtain ⟨hR0, hR1⟩ := Fourth.OV.resA_bounds hSs hK (c := c) (v := ‖W‖) (by linarith)
    (fun y => by
      have h1 := S.le_opNorm y
      calc c * ‖S y‖ ^ 2 ≤ c * (‖S‖ * ‖y‖) ^ 2 := by gcongr
        _ = c * (‖S‖ * ‖S‖) * ‖y‖ ^ 2 := by ring
        _ ≤ c * c⁻¹ * ‖y‖ ^ 2 := by gcongr
        _ = ‖y‖ ^ 2 := by rw [mul_inv_cancel₀ hc0.ne', one_mul])
    (fun y => by
      refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have h1 := W.le_opNorm y
      nlinarith [norm_nonneg y])
  have hR1' : ‖R‖ ≤ 1 := hR1.trans (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨h0, h1⟩ := nonneg_le_one hRs hR0 hR1'
  have hRc : IsCompactOperator R :=
    hSc.comp_clm (Ring.inverse (1 - S * W * S) * S) |> fun h => by
      rw [hR, Fourth.OV.resA, mul_assoc]; exact h
  obtain ⟨κ, φ, l, hl0, -, hl⟩ := Kinetic.Textbook.exists_eigenbasis hRc h0 h1
  -- the equation for the coefficients
  have hco (i : κ) (n : ι) : l i * (m n * ⟪b n, φ i⟫_ℂ - ⟪b n, W (φ i)⟫_ℂ) = ⟪b n, φ i⟫_ℂ := by
    have h2 : R (φ i) = S (S (φ i)) + S (S (W (R (φ i)))) :=
      congrArg (fun A : H →L[ℂ] H => A (φ i)) (Fourth.OV.resA_eq hK)
    have h3 := congrArg (fun x => ⟪b n, x⟫_ℂ) h2
    have h4 : (((√(m n))⁻¹ : ℝ) : ℂ) * (((√(m n))⁻¹ : ℝ) : ℂ) = (m n : ℂ)⁻¹ := by
      rw [← ofReal_mul, hs2, ofReal_inv]
    have h5 : (m n : ℂ) ≠ 0 := ofReal_ne_zero.2 (hm0 n).ne'
    simp only [hl, map_smul, inner_add_right, inner_smul_right, hS, ← mul_assoc, h4] at h3
    field_simp at h3
    linear_combination h3
  have hlp (i : κ) : 0 < l i := by
    refine lt_of_le_of_ne (hl0 i) fun h => ?_
    have h2 : φ i = 0 := ext_basis b fun n => by
      rw [← hco, ← h, inner_zero_right, ofReal_zero, zero_mul]
    have h3 := φ.orthonormal.1 i
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  -- numbering
  have hcount : Countable κ := Kinetic.countable_basis φ
  have hinf : Infinite κ := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have := Fintype.ofFinite κ
    have : FiniteDimensional ℂ H :=
      φ.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    exact not_finite_iff_infinite.2 inferInstance b.orthonormal.linearIndependent.finite
  obtain ⟨g⟩ : Nonempty (ℕ ≃ κ) := nonempty_equiv_of_countable
  refine ⟨φ.reindex g.symm, fun i => (l (g i))⁻¹, ?_, fun i n => ?_⟩
  · have h2 : Tendsto (fun i => l (g i)) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact (tendsto_eigenvalue φ.orthonormal hRc hl).comp g.injective.tendsto_cofinite
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun i => hlp (g i)⟩)
  · have h2 : (l (g i) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hlp _).ne'
    rw [HilbertBasis.reindex_apply, Equiv.symm_symm, ofReal_inv, eq_inv_mul_iff_mul_eq₀ h2]
    exact hco (g i) n

end NextOrder.OneTheorem.Upper.A2

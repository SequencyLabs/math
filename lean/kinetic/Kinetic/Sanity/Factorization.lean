/-
Kinetic energy at prescribed density: factorizations of an operator, and families of orbitals.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Fourier
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Traces do not depend on the square root, and operators as families of orbitals

The statement file computes `Tr Q γ` with the square root of `γ`.

1. **Every factorization `γ = A A*` gives the same value**, with any Hilbert basis `g` of the space
   on which `A` is defined: `Tr M γ M* = ∑_k ‖M A g_k‖²` (`formTrace_factor`) and
   `Tr (-Δ) γ = ∑_k ∫ |∇ A g_k|²` (`kinetic_factor`).
2. These traces are additive in `γ` (`formTrace_add`, `formTrace_dirichlet_add`).
3. **Admissible operators and families of orbitals.**  Every admissible `γ` has a countable family
   `ψ_n`, not necessarily orthogonal, with `∑ |⟨ψ_n, f⟩|² ≤ ‖f‖²`, `∑ |ψ_n|² = ρ` and
   `∑ ∫ |∇ψ_n|² = Tr (-Δ) γ` (`Admissible.exists_bessel`).  Conversely every such family comes from
   an admissible operator (`exists_admissible_of_bessel`).  No spectral theorem is used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic

/-! ## Factorizations -/

section Factor

variable {H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `Tr M γ M* = ∑_k ⟨M* e_k, γ M* e_k⟩`. -/
theorem formTrace_eq_dual {γ : H →L[ℂ] H} (hγ : 0 ≤ γ) (M : H →L[ℂ] K) {κ : Type*}
    (e : HilbertBasis κ ℂ K) :
    formTrace γ (fun f => ‖M f‖ₑ ^ 2) = ∑' k, ENNReal.ofReal
      (⟪ContinuousLinearMap.adjoint M (e k), γ (ContinuousLinearMap.adjoint M (e k))⟫_ℂ).re := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [formTrace_eq_tsum γ M b]
  refine (tsum_sq_eq_adjoint (M ∘L opSqrt γ) b e).trans (tsum_congr fun k => ?_)
  have : ContinuousLinearMap.adjoint (opSqrt γ) = opSqrt γ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 (opSqrt_nonneg γ)).isSelfAdjoint.adjoint_eq
  rw [ContinuousLinearMap.adjoint_comp, this, ContinuousLinearMap.comp_apply, ← norm_sqrt_sq hγ,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem factor_nonneg (A : G →L[ℂ] H) : 0 ≤ A ∘L ContinuousLinearMap.adjoint A :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_self_comp_adjoint A)

/-- Any factorization `γ = A A*` computes the trace. -/
theorem formTrace_factor (A : G →L[ℂ] H) (M : H →L[ℂ] K) {κ : Type*} (g : HilbertBasis κ ℂ G) :
    formTrace (A ∘L ContinuousLinearMap.adjoint A) (fun f => ‖M f‖ₑ ^ 2) =
      ∑' k, ‖M (A (g k))‖ₑ ^ 2 := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ K
  rw [formTrace_eq_dual (factor_nonneg A) M e]
  refine Eq.trans (tsum_congr fun k => ?_) (tsum_sq_eq_adjoint (M ∘L A) g e).symm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  norm_cast

/-- The trace is additive over a sum of quadratic forms, with any number of terms. -/
theorem formTrace_add {ι : Type*} {γ : H →L[ℂ] H} {γi : ι → H →L[ℂ] H} (hγ : 0 ≤ γ)
    (hi : ∀ i, 0 ≤ γi i)
    (hs : ∀ x, ENNReal.ofReal (⟪x, γ x⟫_ℂ).re = ∑' i, ENNReal.ofReal (⟪x, γi i x⟫_ℂ).re)
    (M : H →L[ℂ] K) :
    formTrace γ (fun f => ‖M f‖ₑ ^ 2) = ∑' i, formTrace (γi i) (fun f => ‖M f‖ₑ ^ 2) := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ K
  simp_rw [formTrace_eq_dual hγ M e, formTrace_eq_dual (hi _) M e, hs]
  rw [tsum_comm]

end Factor

/-! ## The kinetic energy -/

section Energy

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `Tr (-Δ) γ` as a limit of traces with bounded operators. -/
theorem formTrace_dirichlet_eq_iSup (γ : Lp K 2 (volume : Measure (Pos d)) →L[ℂ]
      Lp K 2 (volume : Measure (Pos d))) :
    formTrace γ (fun f => dirichlet (f : Pos d → K)) =
      ⨆ n : ℕ, formTrace γ (fun f => ‖cutGrad n f‖ₑ ^ 2) := by
  simp only [formTrace, dirichlet_eq_iSup]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone fun _ => cutGrad_mono _]
  rw [iSup_comm]
  refine iSup_congr fun N => ?_
  rw [iSup_comm]
  refine iSup_congr fun u => ?_
  rw [iSup_comm]

theorem tsum_iSup_mono {ι : Type*} (a : ι → ℕ → ℝ≥0∞) (h : ∀ i, Monotone (a i)) :
    ∑' i, ⨆ n, a i n = ⨆ n, ∑' i, a i n := by
  simp_rw [tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone h]
  exact iSup_comm

/-- `Tr (-Δ) A A* = ∑_k ∫ |∇ A g_k|²` for every `A` and every Hilbert basis `g`. -/
theorem formTrace_dirichlet_factor {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (A : G →L[ℂ] Lp K 2 (volume : Measure (Pos d))) {κ : Type*}
    (g : HilbertBasis κ ℂ G) :
    formTrace (A ∘L ContinuousLinearMap.adjoint A) (fun f => dirichlet (f : Pos d → K)) =
      ∑' k, dirichlet (A (g k) : Pos d → K) := by
  rw [formTrace_dirichlet_eq_iSup]
  simp_rw [formTrace_factor A _ g, dirichlet_eq_iSup]
  exact (tsum_iSup_mono _ fun _ => cutGrad_mono _).symm

/-- The kinetic energy is additive over a sum of quadratic forms. -/
theorem formTrace_dirichlet_add {ι : Type*} {γ : Lp K 2 (volume : Measure (Pos d)) →L[ℂ]
      Lp K 2 (volume : Measure (Pos d))} {γi : ι → Lp K 2 (volume : Measure (Pos d)) →L[ℂ]
      Lp K 2 (volume : Measure (Pos d))} (hγ : 0 ≤ γ) (hi : ∀ i, 0 ≤ γi i)
    (hs : ∀ x, ENNReal.ofReal (⟪x, γ x⟫_ℂ).re = ∑' i, ENNReal.ofReal (⟪x, γi i x⟫_ℂ).re) :
    formTrace γ (fun f => dirichlet (f : Pos d → K)) =
      ∑' i, formTrace (γi i) (fun f => dirichlet (f : Pos d → K)) := by
  simp_rw [formTrace_dirichlet_eq_iSup, formTrace_add hγ hi hs]
  refine (tsum_iSup_mono _ fun i m n hmn => ?_).symm
  exact iSup_mono fun N => iSup_mono fun u => iSup_mono fun _ =>
    Finset.sum_le_sum fun k _ => cutGrad_mono _ hmn

end Energy

/-! ## Admissible operators and Bessel families -/

section Bridge

variable {d q : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `Tr A A* = ∑_k ‖A g_k‖²`. -/
theorem trace_factor (A : G →L[ℂ] OneBody d q) {κ : Type*} (g : HilbertBasis κ ℂ G) :
    trace (A ∘L ContinuousLinearMap.adjoint A) = ∑' k, ‖A (g k)‖ₑ ^ 2 :=
  formTrace_factor A (.id ℂ _) g

/-- `Tr 1_E A A* = ∑_k ∫_E |A g_k|²`. -/
theorem massIn_factor (A : G →L[ℂ] OneBody d q) {κ : Type*} (g : HilbertBasis κ ℂ G)
    (E : Set (Pos d)) :
    massIn (A ∘L ContinuousLinearMap.adjoint A) E = ∑' k, ∫⁻ x in E, ‖A (g k) x‖ₑ ^ 2 := by
  simp_rw [massIn, setLIntegral_eq_enorm_sq]
  exact formTrace_factor A _ g

/-- `Tr (-Δ) A A* = ∑_k ∫ |∇ A g_k|²`. -/
theorem kinetic_factor (A : G →L[ℂ] OneBody d q) {κ : Type*} (g : HilbertBasis κ ℂ G) :
    kinetic (A ∘L ContinuousLinearMap.adjoint A) = ∑' k, dirichlet (A (g k)) :=
  formTrace_dirichlet_factor A g

/-- The density of `A A*` is `∑ |A g_k|²`, on every set, of finite or infinite measure. -/
theorem massIn_factor_eq_lintegral (A : G →L[ℂ] OneBody d q) {κ : Type*} [Countable κ]
    (g : HilbertBasis κ ℂ G) (E : Set (Pos d)) :
    massIn (A ∘L ContinuousLinearMap.adjoint A) E = ∫⁻ x in E, ∑' k, ‖A (g k) x‖ₑ ^ 2 := by
  rw [massIn_factor A g, lintegral_tsum fun k =>
    ((Lp.aestronglyMeasurable (A (g k))).eNorm.pow_const 2).restrict]

/-- A contraction `A` with `∑ |A g_k|² = ρ` gives an admissible operator `A A*`. -/
theorem admissible_factor (A : G →L[ℂ] OneBody d q) (hA : ‖A‖ ≤ 1) {κ : Type*} [Countable κ]
    (g : HilbertBasis κ ℂ G) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ)
    (h : ∀ᵐ x, ∑' k, ‖A (g k) x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) :
    Admissible (A ∘L ContinuousLinearMap.adjoint A) ρ := by
  have hd (E : Set (Pos d)) : massIn (A ∘L ContinuousLinearMap.adjoint A) E =
      ∫⁻ x in E, ENNReal.ofReal (ρ x) := by
    rw [massIn_factor_eq_lintegral A g]
    exact lintegral_congr_ae (ae_restrict_of_ae h)
  refine ⟨factor_nonneg A, ?_, ?_, fun E _ => hd E⟩
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have h1 : ⟪(1 - A ∘L ContinuousLinearMap.adjoint A) x, x⟫_ℂ =
        ((‖x‖ ^ 2 - ‖ContinuousLinearMap.adjoint A x‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_left, one_apply_eq_self, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ‖ContinuousLinearMap.adjoint A x‖ ≤ ‖x‖ := by
      refine (ContinuousLinearMap.le_opNorm _ x).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) hA
    rw [h1, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact ⟨rfl, sub_nonneg.2 (by gcongr)⟩
  · rw [← massIn_univ, hd, Measure.restrict_univ]
    exact hρ.mass_lt_top

/-- A Hilbert basis of a separable Hilbert space is countable. -/
theorem countable_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} (b : HilbertBasis ι ℂ H) : Countable ι := by
  classical
  have hd : ∀ i j, i ≠ j → 1 ≤ dist (b i) (b j) := fun i j hij => by
    have h : ‖b i - b j‖ * ‖b i - b j‖ = 2 := by
      rw [@norm_sub_mul_self ℂ, b.orthonormal.inner_eq_zero hij, b.orthonormal.norm_eq_one,
        b.orthonormal.norm_eq_one]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have hdisj : Pairwise (Function.onFun Disjoint fun i => Metric.ball (b i) (1 / 2)) :=
    fun i j hij => Metric.ball_disjoint_ball (by linarith [hd i j hij])
  exact hdisj.countable_of_isOpen_disjoint (fun i => Metric.isOpen_ball)
    fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩

/-- For a Hilbert basis `b_n` the orbitals `ψ_n = γ^{1/2} b_n` have `∑ |ψ_n|² = ρ` and
`∑ ∫ |∇ψ_n|² = Tr (-Δ) γ`. -/
theorem Admissible.columns {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ}
    (h : Admissible γ ρ) (hρ : IsH1Density ρ) :
    ∃ (w : Set (OneBody d q)) (b : HilbertBasis w ℂ (OneBody d q)), w.Countable ∧
      (∀ᵐ x, ∑' i, ‖(opSqrt γ (b i)) x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) ∧
      kinetic γ = ∑' i, dirichlet (opSqrt γ (b i)) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (OneBody d q)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (OneBody d q) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  exact ⟨w, b, hw, (h.density_ae_eq hρ b).mono fun x hx => hx.symm, kinetic_eq_tsum γ b⟩

/-- From a Bessel family with density `ρ` to an admissible operator with the expected energy. -/
theorem exists_admissible_of_bessel {ι : Type*} [Countable ι] {ψ : ι → OneBody d q}
    (hB : ∀ f : OneBody d q, ∑' n, ‖⟪ψ n, f⟫_ℂ‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2) {ρ : Pos d → ℝ}
    (hρ : IsH1Density ρ) (h : ∀ᵐ x, ∑' n, ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) :
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧ kinetic γ = ∑' n, dirichlet (ψ n) := by
  have hm (n : ι) : AEMeasurable (fun x => ‖ψ n x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable (ψ n)).eNorm.pow_const 2
  have hfin : ∑' n, ‖ψ n‖ₑ ^ 2 ≠ ⊤ := by
    simp_rw [enorm_sq_eq_lintegral]
    rw [← lintegral_tsum hm, lintegral_congr_ae h]
    exact hρ.mass_lt_top.ne
  let b : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨A, hA⟩ := exists_operator b ψ hfin
  have hadj (f : OneBody d q) : ‖ContinuousLinearMap.adjoint A f‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2 := by
    rw [← b.tsum_eNorm_inner_sq]
    simp_rw [ContinuousLinearMap.adjoint_inner_right, hA]
    exact hB f
  have h1 : ‖A‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    have h2 := hadj f
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  refine ⟨A ∘L ContinuousLinearMap.adjoint A, admissible_factor A h1 b hρ ?_, ?_⟩
  · simpa only [hA] using h
  · rw [kinetic_factor A b]
    simp_rw [hA]

/-- From an admissible operator to a countable Bessel family with the same density and energy. No
spectral theorem is used. -/
theorem Admissible.exists_bessel {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ}
    (h : Admissible γ ρ) (hρ : IsH1Density ρ) :
    ∃ (w : Set (OneBody d q)) (ψ : w → OneBody d q), w.Countable ∧
      (∀ f : OneBody d q, ∑' n, ‖⟪ψ n, f⟫_ℂ‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2) ∧
      (∀ᵐ x, ∑' n, ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) ∧ kinetic γ = ∑' n, dirichlet (ψ n) := by
  obtain ⟨w, b, hw, h1, h2⟩ := h.columns hρ
  refine ⟨w, fun n => opSqrt γ (b n), hw, fun f => ?_, h1, h2⟩
  simp_rw [sqrt_symm]
  rw [b.tsum_eNorm_inner_sq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    norm_sqrt_sq h.nonneg, ← ofReal_norm f, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := (ContinuousLinearMap.le_def.1 h.le_one).re_inner_nonneg_right f
  rw [sub_apply, inner_sub_right, one_apply_eq_self, inner_self_eq_norm_sq_to_K, map_sub] at h3
  have h4 : RCLike.re ((‖f‖ : ℂ) ^ 2) = ‖f‖ ^ 2 := by norm_cast
  have h5 : RCLike.re ⟪f, γ f⟫_ℂ = (⟪f, γ f⟫_ℂ).re := rfl
  have h6 := h4 ▸ h3
  linarith

end Bridge

end Kinetic

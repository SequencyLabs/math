/-
Kinetic energy at prescribed density: operators given by orbitals and occupation numbers.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Operators

/-!
# Orbitals with occupation numbers

A finite or countable orthonormal family `ψ_j ∈ L²(ℝ^d; ℂ^q)` with occupation numbers
`0 ≤ λ_j ≤ 1` and `∑ λ_j < ∞` defines the operator `γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|` (`orbitalOperator`).

1. It is admissible for the density `ρ = ∑_j λ_j |ψ_j|²` (`admissible_orbitalOperator`).  More
   precisely, it is admissible for `ρ` if and only if `∑_j λ_j |ψ_j(x)|² = ρ(x)` for almost every
   `x` (`admissible_orbitalOperator_iff`).
2. Its kinetic energy is `∑_j λ_j ∫ |∇ψ_j|²`, also when this is `∞` (`kinetic_orbitalOperator`).
3. With all occupation numbers equal to `1` and finitely many orbitals this is the setting of
   the Lieb–Thirring inequality for orthonormal functions (`orthonormal_family`).

So the definitions of `Kinetic/Statement.lean` give the usual formulas in terms of natural
orbitals.  For `d, q ≥ 1` every admissible operator has this form, by the spectral theorem for
compact operators.  This is not proved here but in `Kinetic/Textbook/Spectral.lean`
(`Kinetic.Textbook.exists_densityMatrix`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Kinetic

/-! ## On a general Hilbert space -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {l : ι → ℝ} {ψ : ι → H}

/-- The operator `∑_j λ_j |ψ_j⟩⟨ψ_j|`. The series converges in norm if `∑ λ_j < ∞` and the
`ψ_j` are orthonormal (`hasSum_orbitalOperator`). -/
noncomputable def orbitalOperator (l : ι → ℝ) (ψ : ι → H) : H →L[ℂ] H :=
  ∑' j, (l j : ℂ) • rankOne ℂ (ψ j) (ψ j)

theorem hasSum_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ) :
    HasSum (fun j => (l j : ℂ) • rankOne ℂ (ψ j) (ψ j)) (orbitalOperator l ψ) := by
  refine (Summable.of_norm (hs.congr fun j => ?_)).hasSum
  rw [norm_smul, norm_rankOne, hψ.1 j, Complex.norm_real, Real.norm_of_nonneg (h0 j)]
  simp

/-- `γ x = ∑_j λ_j ⟨ψ_j, x⟩ ψ_j`. -/
theorem hasSum_orbitalOperator_apply (h0 : ∀ j, 0 ≤ l j) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) (x : H) :
    HasSum (fun j => (l j : ℂ) • ⟪ψ j, x⟫_ℂ • ψ j) (orbitalOperator l ψ x) := by
  simpa using (hasSum_orbitalOperator h0 hs hψ).mapL (ContinuousLinearMap.apply ℂ H x)

/-- `⟨x, γ x⟩ = ∑_j λ_j |⟨ψ_j, x⟩|²`. -/
theorem hasSum_inner_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) (x : H) :
    HasSum (fun j => ((l j * ‖⟪ψ j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, orbitalOperator l ψ x⟫_ℂ := by
  have h := (hasSum_orbitalOperator_apply h0 hs hψ x).mapL (innerSL ℂ x)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  refine h.congr_fun fun j => ?_
  rw [← inner_conj_symm x (ψ j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem orbitalOperator_nonneg (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ) :
    0 ≤ orbitalOperator l ψ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := hasSum_inner_orbitalOperator h0 hs hψ x
  have h1 : ⟪orbitalOperator l ψ x, x⟫_ℂ =
      ((∑' j, l j * ‖⟪ψ j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← h.tsum_eq, ← Complex.ofReal_tsum, Complex.conj_ofReal]
  rw [h1, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact ⟨rfl, tsum_nonneg fun j => mul_nonneg (h0 j) (by positivity)⟩

theorem orbitalOperator_le_one (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) : orbitalOperator l ψ ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := hasSum_inner_orbitalOperator h0 hs hψ x
  have h2 : ⟪(1 - orbitalOperator l ψ) x, x⟫_ℂ =
      ((‖x‖ ^ 2 - ∑' j, l j * ‖⟪ψ j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, ← inner_conj_symm (orbitalOperator l ψ x) x,
      ← h.tsum_eq, ← Complex.ofReal_tsum, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2, RCLike.re_eq_complex_re, Complex.ofReal_re]
  refine ⟨rfl, sub_nonneg.2 ?_⟩
  refine Real.tsum_le_of_sum_le (fun j => mul_nonneg (h0 j) (by positivity)) fun s => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hψ.sum_inner_products_le (s := s) x)
  exact mul_le_of_le_one_left (by positivity) (h1 j)

/-- `∑_j λ_j |ψ_j⟩⟨ψ_j|` is diagonal in some Hilbert basis that contains the `ψ_j`. -/
theorem exists_eigenbasis (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (l' : w → ℝ), (∀ i, 0 ≤ l' i) ∧
      (∀ i, orbitalOperator l ψ (b i) = (l' i : ℂ) • b i) ∧
      ∀ Q : H → ℝ≥0∞,
        ∑' i, ENNReal.ofReal (l' i) * Q (b i) = ∑' j, ENNReal.ofReal (l j) * Q (ψ j) := by
  classical
  obtain ⟨w, b, hw, hb⟩ := hψ.toSubtypeRange.exists_hilbertBasis_extension
  let e (j : ι) : w := ⟨ψ j, hw ⟨j, rfl⟩⟩
  have he (j : ι) : b (e j) = ψ j := by rw [hb]
  have hinj : Function.Injective e := fun m n h =>
    hψ.linearIndependent.injective (congrArg Subtype.val h)
  have hin (j : ι) (i : w) : ⟪ψ j, b i⟫_ℂ = if e j = i then 1 else 0 := by
    rw [← he, orthonormal_iff_ite.1 b.orthonormal]
  have hl (j : ι) : Function.extend e l 0 (e j) = l j := hinj.extend_apply l 0 j
  have hl0 (i : w) (hi : i ∉ Set.range e) : Function.extend e l 0 i = 0 := by
    rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, hj⟩]
    rfl
  refine ⟨w, b, Function.extend e l 0, fun i => ?_, fun i => ?_, fun Q => ?_⟩
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [hl]
      exact h0 j
    · exact (hl0 i hi).ge
  · refine (hasSum_orbitalOperator_apply h0 hs hψ (b i)).unique ?_
    simp only [hin]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [hl, he]
      have := hasSum_single (f := fun k => (l k : ℂ) • (if e k = e j then (1 : ℂ) else 0) • ψ k) j
        fun k hk => by simp [hinj.ne hk]
      simpa using this
    · have hne (j : ι) : e j ≠ i := fun h => hi ⟨j, h⟩
      simp [hne, hasSum_zero]
  · rw [← hinj.tsum_eq (f := fun i => ENNReal.ofReal (Function.extend e l 0 i) * Q (b i))]
    · simp only [hl, he]
    · intro i hi
      by_contra hn
      exact hi (by simp [hl0 i hn])

end Abstract

/-! ## On `L²(ℝ^d; ℂ^q)` -/

section OneBody

variable {d q : ℕ} {ι : Type*} {l : ι → ℝ} {ψ : ι → OneBody d q}

/-- **Energy of a family of orbitals.** `Tr (-Δ) γ = ∑_j λ_j ∫ |∇ψ_j|²` for
`γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|`, also when the value is `∞`. -/
theorem kinetic_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ) :
    kinetic (orbitalOperator l ψ) = ∑' j, ENNReal.ofReal (l j) * dirichlet (ψ j) := by
  obtain ⟨w, b, l', hl, hb, hQ⟩ := exists_eigenbasis h0 hs hψ
  exact (kinetic_eq_tsum_eigenbasis (orbitalOperator_nonneg h0 hs hψ) b hl hb).trans
    (hQ fun f => dirichlet f)

/-- `Tr 1_A γ = ∑_j λ_j ∫_A |ψ_j|²` for `γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|`. -/
theorem massIn_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ)
    (A : Set (Pos d)) : massIn (orbitalOperator l ψ) A =
      ∑' j, ENNReal.ofReal (l j) * ∫⁻ x in A, ‖ψ j x‖ₑ ^ 2 := by
  obtain ⟨w, b, l', hl, hb, hQ⟩ := exists_eigenbasis h0 hs hψ
  exact (massIn_eq_tsum_eigenbasis (orbitalOperator_nonneg h0 hs hψ) b hl hb A).trans
    (hQ fun f => ∫⁻ x in A, ‖f x‖ₑ ^ 2)

/-- `Tr γ = ∑_j λ_j` for `γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|`. -/
theorem trace_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (hs : Summable l) (hψ : Orthonormal ℂ ψ) :
    trace (orbitalOperator l ψ) = ENNReal.ofReal (∑' j, l j) := by
  rw [← massIn_univ, massIn_orbitalOperator h0 hs hψ, ENNReal.ofReal_tsum_of_nonneg h0 hs]
  refine tsum_congr fun j => ?_
  rw [Measure.restrict_univ, ← enorm_sq_eq_lintegral, ← ofReal_norm, hψ.1 j]
  simp

theorem ofReal_orbital_term (h0 : ∀ j, 0 ≤ l j) (j : ι) (x : Pos d) :
    ENNReal.ofReal (l j * ‖ψ j x‖ ^ 2) = ENNReal.ofReal (l j) * ‖ψ j x‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_mul (h0 j), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [Countable ι]

theorem massIn_orbitalOperator_eq_lintegral (h0 : ∀ j, 0 ≤ l j) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) (A : Set (Pos d)) : massIn (orbitalOperator l ψ) A =
      ∫⁻ x in A, ∑' j, ENNReal.ofReal (l j) * ‖ψ j x‖ₑ ^ 2 := by
  have hm (j : ι) : AEMeasurable (fun x => ‖ψ j x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable (ψ j)).eNorm.pow_const 2
  rw [massIn_orbitalOperator h0 hs hψ, lintegral_tsum fun j => ((hm j).const_mul _).restrict]
  exact tsum_congr fun j => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- The series `∑_j λ_j |ψ_j(x)|²` converges for almost every `x`. -/
theorem ae_summable_orbital_density (h0 : ∀ j, 0 ≤ l j) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) : ∀ᵐ x, Summable fun j => l j * ‖ψ j x‖ ^ 2 := by
  have hm : AEMeasurable (fun x => ∑' j, ENNReal.ofReal (l j) * ‖ψ j x‖ₑ ^ 2) volume :=
    AEMeasurable.tsum fun j =>
      ((Lp.aestronglyMeasurable (ψ j)).eNorm.pow_const 2).const_mul _
  have hfin : ∫⁻ x, ∑' j, ENNReal.ofReal (l j) * ‖ψ j x‖ₑ ^ 2 ≠ ⊤ := by
    have h1 := massIn_orbitalOperator_eq_lintegral h0 hs hψ Set.univ
    rw [Measure.restrict_univ, massIn_univ, trace_orbitalOperator h0 hs hψ] at h1
    rw [← h1]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hm hfin] with x hx
  have h2 := ENNReal.summable_toReal hx.ne
  refine h2.congr fun j => ?_
  rw [← ofReal_orbital_term h0, ENNReal.toReal_ofReal (mul_nonneg (h0 j) (by positivity))]

/-- **Admissibility of a family of orbitals.** If `(ψ_j)` is a finite or countable orthonormal
family in `L²(ℝ^d; ℂ^q)`, `0 ≤ λ_j ≤ 1` and `∑ λ_j < ∞`, and if `ρ(x) = ∑_j λ_j
|ψ_j(x)|²` for almost every `x`, then `γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|` is admissible for `ρ`. -/
theorem admissible_of_orbitals (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) {ρ : Pos d → ℝ}
    (hρ : ∀ᵐ x, HasSum (fun j => l j * ‖ψ j x‖ ^ 2) (ρ x)) :
    Admissible (orbitalOperator l ψ) ρ where
  nonneg := orbitalOperator_nonneg h0 hs hψ
  le_one := orbitalOperator_le_one h0 h1 hs hψ
  traceClass := by
    rw [trace_orbitalOperator h0 hs hψ]
    exact ENNReal.ofReal_lt_top
  density A _ := by
    rw [massIn_orbitalOperator_eq_lintegral h0 hs hψ]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hρ] with x hx
    rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (h0 j) (by positivity)) hx.summable]
    exact tsum_congr fun j => (ofReal_orbital_term h0 j x).symm

/-- **Natural orbitals.** `γ = ∑_j λ_j |ψ_j⟩⟨ψ_j|` is admissible for `∑_j λ_j |ψ_j|²`. -/
theorem admissible_orbitalOperator (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) :
    Admissible (orbitalOperator l ψ) fun x => ∑' j, l j * ‖ψ j x‖ ^ 2 :=
  admissible_of_orbitals h0 h1 hs hψ
    ((ae_summable_orbital_density h0 hs hψ).mono fun _ hx => hx.hasSum)

/-- **The density of `Admissible` is the usual one.** For a measurable `ρ ≥ 0`, the operator `γ =
∑_j λ_j |ψ_j⟩⟨ψ_j|` is admissible for `ρ` if and only if `∑_j λ_j |ψ_j(x)|² = ρ(x)` for almost
every `x`. -/
theorem admissible_orbitalOperator_iff (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1)
    (hs : Summable l) (hψ : Orthonormal ℂ ψ) {ρ : Pos d → ℝ} (hρ : ∀ᵐ x, 0 ≤ ρ x)
    (hm : AEMeasurable ρ) :
    Admissible (orbitalOperator l ψ) ρ ↔
      ∀ᵐ x, HasSum (fun j => l j * ‖ψ j x‖ ^ 2) (ρ x) := by
  refine ⟨fun h => ?_, admissible_of_orbitals h0 h1 hs hψ⟩
  have hm' : AEMeasurable (fun x => ∑' j, ENNReal.ofReal (l j) * ‖ψ j x‖ₑ ^ 2) volume :=
    AEMeasurable.tsum fun j =>
      ((Lp.aestronglyMeasurable (ψ j)).eNorm.pow_const 2).const_mul _
  have h2 := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hm' hm.ennreal_ofReal
    fun A hA _ => (massIn_orbitalOperator_eq_lintegral h0 hs hψ A).symm.trans (h.density A hA)
  filter_upwards [h2, hρ, ae_summable_orbital_density h0 hs hψ] with x hx hx0 hxs
  have h3 := hxs.hasSum
  have h4 : ∑' j, l j * ‖ψ j x‖ ^ 2 = ρ x := by
    have h5 : 0 ≤ ∑' j, l j * ‖ψ j x‖ ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (h0 j) (by positivity)
    rw [← ENNReal.ofReal_eq_ofReal_iff h5 hx0, ← hx,
      ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (h0 j) (by positivity)) hxs]
    exact tsum_congr fun j => ofReal_orbital_term h0 j x
  rwa [h4] at h3

/-- **Upper bounds from orbitals**: `T(ρ) ≤ ∑_j λ_j ∫ |∇ψ_j|²`. -/
theorem kineticInf_le_of_orbitals (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1) (hs : Summable l)
    (hψ : Orthonormal ℂ ψ) {ρ : Pos d → ℝ}
    (hρ : ∀ᵐ x, HasSum (fun j => l j * ‖ψ j x‖ ^ 2) (ρ x)) :
    kineticInf q ρ ≤ ∑' j, ENNReal.ofReal (l j) * dirichlet (ψ j) :=
  (iInf₂_le (orbitalOperator l ψ) (admissible_of_orbitals h0 h1 hs hψ hρ)).trans
    (kinetic_orbitalOperator h0 hs hψ).le

end OneBody

/-- **Orthonormal families** (F, Theorem 1, p. 2). The projection onto the span of orthonormal
functions `u_1, …, u_N` is admissible for `∑ |u_n|²` and its kinetic energy is `∑ ∫ |∇u_n|²`. -/
theorem orthonormal_family {d q N : ℕ} {u : Fin N → OneBody d q} (hu : Orthonormal ℂ u) :
    Admissible (∑ n, rankOne ℂ (u n) (u n)) (fun x => ∑ n, ‖u n x‖ ^ 2) ∧
      kinetic (∑ n, rankOne ℂ (u n) (u n)) = ∑ n, dirichlet (u n) := by
  have h : orbitalOperator (fun _ : Fin N => (1 : ℝ)) u = ∑ n, rankOne ℂ (u n) (u n) := by
    simp [orbitalOperator, tsum_fintype]
  have h0 (_ : Fin N) : (0 : ℝ) ≤ 1 := zero_le_one
  rw [← h]
  refine ⟨?_, ?_⟩
  · simpa [tsum_fintype] using
      admissible_orbitalOperator h0 (fun _ => le_rfl) (Summable.of_finite) hu
  · simpa [tsum_fintype] using kinetic_orbitalOperator h0 (Summable.of_finite) hu

end Kinetic

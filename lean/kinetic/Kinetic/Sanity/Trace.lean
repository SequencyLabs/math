/-
Kinetic energy at prescribed density: checks of the square root and of the trace.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Statement
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Checks of `opSqrt` and `formTrace` on a general Hilbert space

1. `opSqrt γ` is the unique nonnegative square root of `γ ≥ 0`, and acts on an eigenvector as the
   square root of the eigenvalue.
2. For a form `Q = ‖M ·‖²` with a bounded operator `M`, every Hilbert basis computes `formTrace`
   (`formTrace_eq_tsum`).
3. `Tr Q |f⟩⟨f| = Q(f)` for every quadratic form `Q` (`formTrace_rankOne`), and
   `Tr Q ∑_k |f_k⟩⟨f_k| = ∑_k Q(f_k)` for `Q = ‖M ·‖²` and vectors `f_k` that need not be
   orthogonal (`formTrace_sum_rankOne`).
4. Conditions for `∑_k |f_k⟩⟨f_k| ≤ 1` in terms of the inner products `⟨f_k, f_l⟩`.
5. `formTrace` is unchanged by unitary maps.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Kinetic

section Trace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem bessel {ι : Type*} {u : ι → H} (hu : Orthonormal ℂ u) (x : H) : ∑' n, ‖⟪x, u n⟫_ℂ‖ₑ ^ 2 ≤
    ‖x‖ₑ ^ 2 := by
  refine tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)
  have h := hu.sum_inner_products_le (s := s) x
  have := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity] at this
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) this
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

theorem tsum_sq_le_adjoint (M : H →L[ℂ] K) {ι κ : Type*} {u : ι → H} (hu : Orthonormal ℂ u)
    (e : HilbertBasis κ ℂ K) :
    ∑' n, ‖M (u n)‖ₑ ^ 2 ≤ ∑' i, ‖(ContinuousLinearMap.adjoint M) (e i)‖ₑ ^ 2 := by
  simp_rw [← e.tsum_eNorm_inner_sq (M _), ← ContinuousLinearMap.adjoint_inner_left]
  rw [tsum_comm]
  exact tsum_le_tsum fun i => bessel hu _

/-- The Hilbert–Schmidt sum over an orthonormal family is at most the sum over a Hilbert basis. -/
theorem tsum_sq_le_basis (M : H →L[ℂ] K) {ι κ : Type*} {u : ι → H} (hu : Orthonormal ℂ u)
    (b : HilbertBasis κ ℂ H) : ∑' n, ‖M (u n)‖ₑ ^ 2 ≤ ∑' i, ‖M (b i)‖ₑ ^ 2 := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ K
  refine (tsum_sq_le_adjoint M hu e).trans ?_
  have := tsum_sq_le_adjoint (ContinuousLinearMap.adjoint M) e.orthonormal b
  rwa [ContinuousLinearMap.adjoint_adjoint] at this

theorem sum_le_formTrace (γ : H →L[ℂ] H) (Q : H → ℝ≥0∞) {ι : Type*} {u : ι → H} (hu : Orthonormal ℂ
    u) :
    ∑' i, Q (opSqrt γ (u i)) ≤ formTrace γ Q := by
  refine tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)
  rw [← s.sum_coe_sort, ← s.equivFin.symm.sum_comp]
  exact le_iSup_of_le s.card <| le_iSup_of_le (fun n => u (s.equivFin.symm n)) <|
    le_iSup_of_le (hu.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)) le_rfl

/-- For a form `Q = ‖M ·‖²` every Hilbert basis computes `formTrace`. -/
theorem formTrace_eq_tsum (γ : H →L[ℂ] H) (M : H →L[ℂ] K) {ι : Type*} (b : HilbertBasis ι ℂ H) :
    formTrace γ (fun f => ‖M f‖ₑ ^ 2) = ∑' i, ‖M (opSqrt γ (b i))‖ₑ ^ 2 := by
  refine le_antisymm (iSup_le fun N => iSup₂_le fun u hu => ?_)
    (sum_le_formTrace γ (fun f => ‖M f‖ₑ ^ 2) b.orthonormal)
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_sq_le_basis (M ∘L opSqrt γ) hu b

theorem opSqrt_nonneg (γ : H →L[ℂ] H) : 0 ≤ opSqrt γ := CFC.sqrt_nonneg γ

theorem opSqrt_mul_self (γ : H →L[ℂ] H) (hγ : 0 ≤ γ) : opSqrt γ * opSqrt γ = γ :=
    CFC.sqrt_mul_sqrt_self γ hγ

theorem opSqrt_unique {γ S : H →L[ℂ] H} (h : S * S = γ) (hS : 0 ≤ S) : opSqrt γ = S :=
    CFC.sqrt_unique h hS

theorem sqrt_symm (γ : H →L[ℂ] H) (x y : H) : ⟪opSqrt γ x, y⟫_ℂ = ⟪x, opSqrt γ y⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 (opSqrt_nonneg γ)).isSymmetric x y

theorem enorm_sqrt_sq {l : ℝ} (hl : 0 ≤ l) : ‖((√l : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal l := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hl]

theorem norm_sqrt_sq {γ : H →L[ℂ] H} (hγ : 0 ≤ γ) (x : H) : ‖opSqrt γ x‖ ^ 2 = (⟪x, γ x⟫_ℂ).re := by
  conv_rhs => rw [← opSqrt_mul_self γ hγ]
  rw [mul_apply_eq_comp, ← sqrt_symm, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `γ^{1/2}` acts on an eigenvector of `γ` as the square root of the eigenvalue. -/
theorem sqrt_apply_eigenvector {γ : H →L[ℂ] H} (hγ : 0 ≤ γ) {l : ℝ} (hl : 0 ≤ l) {x : H}
    (hx : γ x = (l : ℂ) • x) : opSqrt γ x = ((√l : ℝ) : ℂ) • x := by
  have h1 : ‖opSqrt γ x‖ ^ 2 = l * ‖x‖ ^ 2 := by
    rw [norm_sqrt_sq hγ, hx, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    congr 1
    norm_cast
  rcases hl.eq_or_lt with rfl | hl'
  · have : opSqrt γ x = 0 := by simpa using h1
    simp [this]
  -- `y = γ^{1/2} x - √l x` satisfies `γ^{1/2} y = - √l y`, and `γ^{1/2} ≥ 0`
  set y := opSqrt γ x - ((√l : ℝ) : ℂ) • x with hy
  have hss : opSqrt γ (opSqrt γ x) = (l : ℂ) • x := by
    rw [← mul_apply_eq_comp, opSqrt_mul_self γ hγ, hx]
  have hy2 : opSqrt γ y = -(((√l : ℝ) : ℂ) • y) := by
    rw [hy, map_sub, map_smul, hss, smul_sub, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt
        hl]
    abel
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.1 (opSqrt_nonneg
      γ)).re_inner_nonneg_right y
  rw [hy2, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hpos
  have h3 : √l * ‖y‖ ^ 2 ≤ 0 := by
    have : RCLike.re (-(((√l : ℝ) : ℂ) * ((‖y‖ : ℂ)) ^ 2)) = -(√l * ‖y‖ ^ 2) := by
      rw [map_neg]; norm_cast
    have h4 := this ▸ hpos
    linarith
  have h5 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h3 (Real.sqrt_pos.2 hl')
  have : y = 0 := by simpa using le_antisymm h5 (by positivity)
  exact sub_eq_zero.1 this

omit [CompleteSpace H] in
open InnerProductSpace in
/-- `|f⟩⟨f|` with `‖f‖ ≤ 1` lies between `0` and `1`. -/
theorem rankOne_le_one {f : H} (hf : ‖f‖ ≤ 1) : rankOne ℂ f f ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h1 : ⟪(1 - rankOne ℂ f f) x, x⟫_ℂ = ((‖x‖ ^ 2 - ‖⟪f, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_apply, one_apply_eq_self, rankOne_apply, inner_sub_left,
      inner_smul_left, inner_self_eq_norm_sq_to_K]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h2 : ‖⟪f, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have := norm_inner_le_norm (𝕜 := ℂ) f x
    have h3 : ‖f‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hf
    gcongr; exact this.trans h3
  rw [h1, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.2 h2⟩

open InnerProductSpace in
/-- **One orbital.** `Tr Q |f⟩⟨f| = Q(f)` for every quadratic form `Q`, also with the value `⊤`. -/
theorem formTrace_rankOne {Q : H → ℝ≥0∞} (hQ : ∀ (c : ℂ) (f : H), Q (c • f) = ‖c‖ₑ ^ 2 * Q f) (f :
    H) :
    formTrace (rankOne ℂ f f) Q = Q f := by
  rcases eq_or_ne f 0 with rfl | hf
  · have h0 : Q 0 = 0 := by simpa using hQ 0 0
    have h1 : opSqrt (0 : H →L[ℂ] H) = 0 := opSqrt_unique (by simp) le_rfl
    simp [formTrace, h0, h1]
  have hn : (‖f‖ : ℂ) ≠ 0 := by simpa using hf
  -- `u` is the normalized orbital
  set u : H := ((‖f‖ : ℂ)⁻¹) • f with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul]; simp [hf]
  have hfu : f = (‖f‖ : ℂ) • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsq : opSqrt (rankOne ℂ f f) = (‖f‖ : ℂ) • rankOne ℂ u u := by
    have h0 : 0 ≤ (‖f‖ : ℂ) • rankOne ℂ u u := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      refine (isPositive_rankOne_self u).smul_of_nonneg ?_
      exact_mod_cast norm_nonneg f
    refine opSqrt_unique ?_ h0
    ext x
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; simp
    conv_rhs => rw [hfu]
    simp only [mul_apply_eq_comp, smul_apply, rankOne_apply, inner_smul_right, huu,
        inner_smul_left, smul_smul,
      Complex.conj_ofReal, mul_one]
    congr 1
    ring
  have hval (x : H) : Q (opSqrt (rankOne ℂ f f) x) = ‖⟪x, u⟫_ℂ‖ₑ ^ 2 * Q f := by
    have : opSqrt (rankOne ℂ f f) x = ⟪u, x⟫_ℂ • f := by
      rw [hsq, smul_apply, rankOne_apply, smul_comm, ← hfu]
    rw [this, hQ, ← inner_conj_symm, RCLike.eNorm_conj]
  refine le_antisymm (iSup_le fun N => iSup₂_le fun v hv => ?_) ?_
  · simp_rw [hval, ← inner_conj_symm (v _) u, RCLike.eNorm_conj, ← Finset.sum_mul]
    refine mul_le_of_le_one_left bot_le ?_
    have := bessel hv u
    rwa [tsum_fintype, ← ofReal_norm u, hu1, ENNReal.ofReal_one, one_pow] at this
  · have hv : Orthonormal ℂ (fun _ : Unit => u) := ⟨fun _ => hu1, fun i j h => (h rfl).elim⟩
    refine le_trans (le_of_eq ?_) (sum_le_formTrace (rankOne ℂ f f) Q hv)
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, hval, inner_self_eq_norm_sq_to_K,
        hu1]
    simp

omit [CompleteSpace H] in
/-- A square summable family `g` is the image of a Hilbert basis under a bounded operator. -/
theorem exists_operator {ι : Type*} (b : HilbertBasis ι ℂ H) (g : ι → K) (hg : ∑' i, ‖g i‖ₑ ^ 2 ≠
    ⊤) :
    ∃ M : H →L[ℂ] K, ∀ i, M (b i) = g i := by
  classical
  have hs : Summable fun i => ‖g i‖ ^ 2 := by
    have := ENNReal.summable_toReal hg
    simpa using this
  have key (x : H) (s : Finset ι) : ∑ i ∈ s, ‖⟪b i, x⟫_ℂ • g i‖ ≤ ‖x‖ * √(∑' i, ‖g i‖ ^ 2) := by
    simp_rw [norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
    gcongr
    · exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, b.orthonormal.sum_inner_products_le x⟩
    · exact hs.sum_le_tsum s fun i _ => by positivity
  have hsum (x : H) : Summable fun i => ‖⟪b i, x⟫_ℂ • g i‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) (key x)
  let L : H →ₗ[ℂ] K :=
    { toFun := fun x => ∑' i, ⟪b i, x⟫_ℂ • g i
      map_add' := fun x y => by
        simp_rw [inner_add_right, add_smul]
        exact (hsum x).of_norm.tsum_add (hsum y).of_norm
      map_smul' := fun c x => by
        simp_rw [inner_smul_right, mul_smul]
        exact (hsum x).of_norm.tsum_const_smul c }
  refine ⟨L.mkContinuous (√(∑' i, ‖g i‖ ^ 2)) fun x => ?_, fun i => ?_⟩
  · rw [mul_comm]
    exact (norm_tsum_le_tsum_norm (hsum x)).trans ((hsum x).tsum_le_of_sum_le (key x))
  · change ∑' k, ⟪b k, b i⟫_ℂ • g k = g i
    rw [tsum_eq_single i fun k hk => by rw [b.orthonormal.2 hk, zero_smul],
        inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]
    simp

/-- The Hilbert–Schmidt sums of `M` and of its adjoint agree. -/
theorem tsum_sq_eq_adjoint (M : H →L[ℂ] K) {ι κ : Type*} (b : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ K) :
    ∑' i, ‖M (b i)‖ₑ ^ 2 = ∑' k, ‖(ContinuousLinearMap.adjoint M) (e k)‖ₑ ^ 2 := by
  refine le_antisymm (tsum_sq_le_adjoint M b.orthonormal e) ?_
  have := tsum_sq_le_adjoint (ContinuousLinearMap.adjoint M) e.orthonormal b
  rwa [ContinuousLinearMap.adjoint_adjoint] at this

open InnerProductSpace in
omit [CompleteSpace H] in
/-- The quadratic form of `∑_k |f_k⟩⟨f_k|`. -/
theorem inner_sum_rankOne {ι : Type*} (s : Finset ι) (f : ι → H) (x : H) :
    ⟪x, (∑ k ∈ s, rankOne ℂ (f k) (f k)) x⟫_ℂ = ((∑ k ∈ s, ‖⟪f k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [sum_apply, rankOne_apply, inner_sum, inner_smul_right]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inner_conj_symm x (f k), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

open InnerProductSpace in
omit [CompleteSpace H] in
theorem sum_rankOne_nonneg {ι : Type*} (s : Finset ι) (f : ι → H) :
    0 ≤ ∑ k ∈ s, rankOne ℂ (f k) (f k) :=
  Finset.sum_nonneg fun k _ =>
    ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_rankOne_self (f k))

open InnerProductSpace in
/-- `Tr Q ∑_k |f_k⟩⟨f_k| = ∑_k Q(f_k)` for `Q = ‖M ·‖²`. The `f_k` need not be orthogonal. -/
theorem formTrace_sum_rankOne (M : H →L[ℂ] K) {ι : Type*} (s : Finset ι) (f : ι → H) :
    formTrace (∑ k ∈ s, rankOne ℂ (f k) (f k)) (fun g => ‖M g‖ₑ ^ 2) =
      ∑ k ∈ s, ‖M (f k)‖ₑ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨w', e, -⟩ := exists_hilbertBasis ℂ K
  set γ := ∑ k ∈ s, rankOne ℂ (f k) (f k) with hγ
  have h0 : 0 ≤ γ := sum_rankOne_nonneg s f
  have hadj : ContinuousLinearMap.adjoint (M ∘L opSqrt γ) =
      opSqrt γ ∘L ContinuousLinearMap.adjoint M := by
    rw [ContinuousLinearMap.adjoint_comp]
    congr 1
    exact (ContinuousLinearMap.nonneg_iff_isPositive.1 (opSqrt_nonneg γ)).isSelfAdjoint.adjoint_eq
  rw [formTrace_eq_tsum γ M b]
  refine (tsum_sq_eq_adjoint (M ∘L opSqrt γ) b e).trans ?_
  have key (i : w') : ‖(ContinuousLinearMap.adjoint (M ∘L opSqrt γ)) (e i)‖ₑ ^ 2 =
      ∑ k ∈ s, ‖⟪M (f k), e i⟫_ℂ‖ₑ ^ 2 := by
    rw [hadj, ContinuousLinearMap.comp_apply, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_sqrt_sq h0, hγ, inner_sum_rankOne,
      Complex.ofReal_re, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ContinuousLinearMap.adjoint_inner_right]
  simp_rw [key]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e.tsum_eNorm_inner_sq (M (f k))]
  refine tsum_congr fun i => ?_
  rw [← inner_conj_symm, RCLike.eNorm_conj]

open InnerProductSpace in
/-- The range of the square root of `∑_k |f_k⟩⟨f_k|` is contained in the span of the `f_k`. -/
theorem opSqrt_sum_rankOne_mem_span {ι : Type*} [Fintype ι] (f : ι → H) (x : H) :
    opSqrt (∑ k, rankOne ℂ (f k) (f k)) x ∈ Submodule.span ℂ (Set.range f) := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ (Set.range f)),
    Submodule.mem_orthogonal']
  intro y hy
  have h1 : (∑ k, rankOne ℂ (f k) (f k)) y = 0 := by
    simp only [sum_apply, rankOne_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Submodule.mem_orthogonal] at hy
    rw [hy _ (Submodule.subset_span ⟨k, rfl⟩), zero_smul]
  have h2 := norm_sqrt_sq (sum_rankOne_nonneg Finset.univ f) y
  rw [h1, inner_zero_right, Complex.zero_re] at h2
  have h3 : opSqrt (∑ k, rankOne ℂ (f k) (f k)) y = 0 := by simpa using h2
  rw [sqrt_symm, h3, inner_zero_right]

open InnerProductSpace in
omit [CompleteSpace H] in
/-- `∑_k |f_k⟩⟨f_k| ≤ 1` if `‖∑ c_k f_k‖² ≤ ∑ |c_k|²` for all coefficients. -/
theorem sum_rankOne_le_one {ι : Type*} [Fintype ι] {f : ι → H}
    (h : ∀ c : ι → ℂ, ‖∑ k, c k • f k‖ ^ 2 ≤ ∑ k, ‖c k‖ ^ 2) :
    ∑ k, rankOne ℂ (f k) (f k) ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  set S : ℝ := ∑ k, ‖⟪f k, x⟫_ℂ‖ ^ 2 with hS
  have hγx : ⟪(∑ k, rankOne ℂ (f k) (f k)) x, x⟫_ℂ = (S : ℂ) := by
    rw [← inner_conj_symm, inner_sum_rankOne, Complex.conj_ofReal]
  have h1 : ⟪(1 - ∑ k, rankOne ℂ (f k) (f k)) x, x⟫_ℂ = ((‖x‖ ^ 2 - S : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, hγx, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : S ≤ ‖x‖ ^ 2 := by
    set y := ∑ k, ⟪f k, x⟫_ℂ • f k with hy
    have h3 : S ≤ ‖x‖ * ‖y‖ := by
      have h4 : ⟪x, y⟫_ℂ = (S : ℂ) := by
        rw [← inner_sum_rankOne Finset.univ f x]
        simp [hy, sum_apply]
      have h5 := norm_inner_le_norm (𝕜 := ℂ) x y
      rwa [h4, Complex.norm_real, Real.norm_of_nonneg hS0] at h5
    have h6 : ‖y‖ ^ 2 ≤ S := h _
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  rw [h1, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.2 h2⟩

omit [CompleteSpace H] in
/-- Schur's test: `‖∑ c_k f_k‖² ≤ ∑ |c_k|²` if `∑_l |⟨f_k, f_l⟩| ≤ 1` for every `k`. -/
theorem norm_sum_smul_sq_le {ι : Type*} [Fintype ι] {f : ι → H}
    (h : ∀ k, ∑ l, ‖⟪f k, f l⟫_ℂ‖ ≤ 1) (c : ι → ℂ) :
    ‖∑ k, c k • f k‖ ^ 2 ≤ ∑ k, ‖c k‖ ^ 2 := by
  have h1 : ‖∑ k, c k • f k‖ ^ 2 ≤ ∑ k, ∑ l, ‖c k‖ * ‖c l‖ * ‖⟪f k, f l⟫_ℂ‖ := by
    have h2 : ‖∑ k, c k • f k‖ ^ 2 = ‖⟪∑ k, c k • f k, ∑ l, c l • f l⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    rw [h2, sum_inner]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [inner_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
  have h3 : ∑ k, ∑ l, ‖c k‖ ^ 2 * ‖⟪f k, f l⟫_ℂ‖ ≤ ∑ k, ‖c k‖ ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (h k)
  have h4 : ∑ k, ∑ l, ‖c l‖ ^ 2 * ‖⟪f k, f l⟫_ℂ‖ = ∑ k, ∑ l, ‖c k‖ ^ 2 * ‖⟪f k, f l⟫_ℂ‖ := by
    rw [Finset.sum_comm]
    simp_rw [norm_inner_symm]
  have h5 : ∑ k, ∑ l, ‖c k‖ * ‖c l‖ * ‖⟪f k, f l⟫_ℂ‖ ≤
      ∑ k, ∑ l, (‖c k‖ ^ 2 * ‖⟪f k, f l⟫_ℂ‖ + ‖c l‖ ^ 2 * ‖⟪f k, f l⟫_ℂ‖) / 2 := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    nlinarith [norm_nonneg ⟪f k, f l⟫_ℂ, mul_nonneg (sq_nonneg (‖c k‖ - ‖c l‖))
      (norm_nonneg ⟪f k, f l⟫_ℂ)]
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib] at h5
  rw [h4] at h5
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- Unitary conjugation preserves `γ ≥ 0`. -/
theorem unitary_conj_nonneg (U : H ≃ₗᵢ[ℂ] K) {S : H →L[ℂ] H} (hS : 0 ≤ S) :
    0 ≤ (U : H →L[ℂ] K) ∘L S ∘L (U.symm : K →L[ℂ] H) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have := (ContinuousLinearMap.isPositive_iff_complex S).1
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hS) (U.symm x)
  have h2 : ⟪((U : H →L[ℂ] K) ∘L S ∘L (U.symm : K →L[ℂ] H)) x, x⟫_ℂ =
      ⟪S (U.symm x), U.symm x⟫_ℂ := by
    rw [← U.inner_map_map]
    simp
  rwa [h2]

omit [CompleteSpace H] [CompleteSpace K] in
/-- Unitary conjugation preserves `γ ≤ 1`. -/
theorem unitary_conj_le_one (U : H ≃ₗᵢ[ℂ] K) {S : H →L[ℂ] H} (hS : S ≤ 1) :
    (U : H →L[ℂ] K) ∘L S ∘L (U.symm : K →L[ℂ] H) ≤ 1 := by
  have h := unitary_conj_nonneg U (sub_nonneg.2 hS)
  rw [← sub_nonneg]
  convert h using 1
  ext x
  simp

/-- A unitary map transports `formTrace`. -/
theorem formTrace_unitary (U : H ≃ₗᵢ[ℂ] K) {γ : H →L[ℂ] H} (hγ : 0 ≤ γ) (Q : K → ℝ≥0∞) :
    formTrace ((U : H →L[ℂ] K) ∘L γ ∘L (U.symm : K →L[ℂ] H)) Q = formTrace γ fun f => Q (U f) := by
  have hsq : opSqrt ((U : H →L[ℂ] K) ∘L γ ∘L (U.symm : K →L[ℂ] H)) =
      (U : H →L[ℂ] K) ∘L opSqrt γ ∘L (U.symm : K →L[ℂ] H) := by
    refine opSqrt_unique ?_ (unitary_conj_nonneg U (opSqrt_nonneg γ))
    ext x
    have := congr($(opSqrt_mul_self γ hγ) (U.symm x))
    simpa using congrArg U this
  have happ (x : K) : opSqrt ((U : H →L[ℂ] K) ∘L γ ∘L (U.symm : K →L[ℂ] H)) x =
      U (opSqrt γ (U.symm x)) := by
    rw [hsq]
    simp
  refine le_antisymm (iSup_le fun N => iSup₂_le fun u hu => ?_)
    (iSup_le fun N => iSup₂_le fun u hu => ?_)
  · simp_rw [happ]
    exact le_iSup_of_le N <| le_iSup_of_le (fun n => U.symm (u n)) <|
      le_iSup_of_le (hu.comp_linearIsometryEquiv U.symm) le_rfl
  · refine le_iSup_of_le N <| le_iSup_of_le (fun n => U (u n)) <|
      le_iSup_of_le (hu.comp_linearIsometryEquiv U) (le_of_eq ?_)
    simp_rw [happ, U.symm_apply_apply]

/-- `formTrace` is linear in the quadratic form under multiplication by constants. -/
theorem formTrace_const_mul (γ : H →L[ℂ] H) (c : ℝ≥0∞) (Q : H → ℝ≥0∞) :
    formTrace γ (fun f => c * Q f) = c * formTrace γ Q := by
  simp only [formTrace, ENNReal.mul_iSup, Finset.mul_sum]

end Trace

end Kinetic

module

public import NextOrder.OneTheorem.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operators with bounded kernels on a real space `L²(μ)`, `μ` finite

`exists_kernelOp`: a bounded measurable kernel `N` on `B_R × B_R` belongs to a compact operator on
`L²(B_R; ℝ)`.  The operator is `(T g)(x) = ∫ N(x,y) g(y) dy` (`C5.kerOp`); by the inequality of
Bessel for the function `N(x,·)`,

    ∑_i ‖T b_i‖² = ∫ ∑_i ⟨b_i, N(x,·)⟩² dx ≤ ∫∫ N² ≤ A² μ(B_R)²

for an orthonormal basis `b_i`, and an operator with a finite Hilbert–Schmidt norm is compact
(`C5.isCompactOperator_of_hilbertSchmidt`, the proof of `Kinetic.Textbook` for real spaces).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace C5

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded operator on a real Hilbert space with `∑ ‖S b_i‖² < ∞` in a Hilbert basis is
compact. -/
theorem isCompactOperator_of_hilbertSchmidt {ι : Type*} (b : HilbertBasis ι ℝ H) (S : H →L[ℝ] H)
    (hS : Summable fun i => ‖S (b i)‖ ^ 2) : IsCompactOperator S := by
  classical
  let F : Finset ι → H →L[ℝ] H := fun s =>
    ∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℝ (S (b i))) ∘L (innerSL ℝ (b i))
  have hFapp (s : Finset ι) (x : H) : F s x = ∑ i ∈ s, ⟪b i, x⟫_ℝ • S (b i) := by
    simp [F]
  have hF (s : Finset ι) : IsCompactOperator (F s) := by
    have : F s ∈ compactOperator (RingHom.id ℝ) H H := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (S (b i)))).comp_clm (innerSL ℝ (b i))
    exact this
  have hsum (x : H) : HasSum (fun i => ⟪b i, x⟫_ℝ • S (b i)) (S x) := by
    have h := (b.hasSum_repr x).mapL S
    simpa [b.repr_apply_apply] using h
  have key (s : Finset ι) (x : H) :
      ‖S x - F s x‖ ≤ √(∑' i : {i // i ∉ s}, ‖S (b i)‖ ^ 2) * ‖x‖ := by
    have h1 : HasSum (fun i : {i // i ∉ s} => ⟪b i, x⟫_ℝ • S (b i)) (S x - F s x) := by
      rw [hFapp]
      exact (s.hasSum_compl_iff (f := fun i => ⟪b i, x⟫_ℝ • S (b i))).2 (by simpa using hsum x)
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
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  simpa using key s x

end Abstract

section Kernel

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {N : α → α → ℝ} {A : ℝ}

/-- A bounded measurable function belongs to `L²(μ)`. -/
theorem memLp_section (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A) (x : α) :
    MemLp (N x) 2 μ :=
  MemLp.of_bound (hN.comp measurable_prodMk_left).aestronglyMeasurable A
    (Eventually.of_forall fun y => hA x y)

/-- `∫ N(x,y) g(y) dy` is the scalar product of `g` with the function `N(x,·)`. -/
theorem integral_kernel_eq (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (g : Lp ℝ 2 μ) (x : α) :
    ∫ y, N x y * g y ∂μ = ⟪g, (memLp_section hN hA x).toLp (N x)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_section hN hA x).coeFn_toLp (μ := μ)] with y hy
  rw [hy]
  rfl

theorem norm_toLp_section_le (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (hA0 : 0 ≤ A) (x : α) :
    ‖(memLp_section hN hA x).toLp (N x) (μ := μ)‖ ≤ A * √(μ.real univ) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have h : ∀ᵐ y ∂μ, ‖⟪(memLp_section hN hA x).toLp (N x) (μ := μ) y,
      (memLp_section hN hA x).toLp (N x) (μ := μ) y⟫_ℝ‖ ≤ A ^ 2 := by
    filter_upwards [(memLp_section hN hA x).coeFn_toLp (μ := μ)] with y hy
    rw [hy, real_inner_self_eq_norm_sq, norm_pow, norm_norm, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA x y) 2
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const h)

theorem abs_integral_kernel_le (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (hA0 : 0 ≤ A) (g : Lp ℝ 2 μ) (x : α) :
    |∫ y, N x y * g y ∂μ| ≤ A * √(μ.real univ) * ‖g‖ := by
  rw [integral_kernel_eq hN hA, mul_comm _ ‖g‖]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_section_le hN hA hA0 x) (norm_nonneg _))

theorem memLp_integral_kernel (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (hA0 : 0 ≤ A) (g : Lp ℝ 2 μ) : MemLp (fun x => ∫ y, N x y * g y ∂μ) 2 μ := by
  refine MemLp.of_bound ?_ (A * √(μ.real univ) * ‖g‖)
    (Eventually.of_forall fun x => abs_integral_kernel_le hN hA hA0 g x)
  exact (hN.stronglyMeasurable.mul ((Lp.stronglyMeasurable g).comp_measurable
    measurable_snd)).integral_prod_right.aestronglyMeasurable

/-- The operator `(T g)(x) = ∫ N(x,y) g(y) dy` on `L²(μ; ℝ)`. -/
def kerOp (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A) (hA0 : 0 ≤ A) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_integral_kernel hN hA hA0 g).toLp _
      map_add' := fun g g' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, integral_kernel_eq hN hA, inner_add_left]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        simp only [Pi.smul_apply, integral_kernel_eq hN hA, real_inner_smul_left, smul_eq_mul] }
    ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * (A * √(μ.real univ))) fun g => by
      have h := Lp.norm_le_of_ae_bound (f := (memLp_integral_kernel hN hA hA0 g).toLp _)
        (C := A * √(μ.real univ) * ‖g‖) (by positivity) (by
          filter_upwards [(memLp_integral_kernel hN hA hA0 g).coeFn_toLp] with x hx
          rw [hx]
          exact abs_integral_kernel_le hN hA hA0 g x)
      rwa [← mul_assoc] at h

theorem kerOp_ae (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A) (hA0 : 0 ≤ A)
    (g : Lp ℝ 2 μ) : ∀ᵐ x ∂μ, kerOp hN hA hA0 g x = ∫ y, N x y * g y ∂μ :=
  (memLp_integral_kernel hN hA hA0 g).coeFn_toLp

theorem inner_kerOp (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A) (hA0 : 0 ≤ A)
    (f g : Lp ℝ 2 μ) :
    ⟪f, kerOp hN hA hA0 g⟫_ℝ = ∫ x, ∫ y, f x * g y * N x y ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kerOp_ae hN hA hA0 g] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem norm_kerOp_sq (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (hA0 : 0 ≤ A) (g : Lp ℝ 2 μ) :
    ‖kerOp hN hA hA0 g‖ ^ 2 = ∫ x, ⟪g, (memLp_section hN hA x).toLp (N x) (μ := μ)⟫_ℝ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kerOp_ae hN hA hA0 g] with x hx
  rw [hx, integral_kernel_eq hN hA, RCLike.inner_apply, conj_trivial, sq]

theorem isCompactOperator_kerOp (hN : Measurable (Function.uncurry N)) (hA : ∀ x y, |N x y| ≤ A)
    (hA0 : 0 ≤ A) : IsCompactOperator (kerOp hN hA hA0 (μ := μ)) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  refine isCompactOperator_of_hilbertSchmidt b _ ?_
  refine summable_of_sum_le (c := (A * √(μ.real univ)) ^ 2 * μ.real univ)
    (fun i => sq_nonneg _) fun s => ?_
  simp only [norm_kerOp_sq]
  have hi (i : w) : Integrable
      (fun x => ⟪b i, (memLp_section hN hA x).toLp (N x) (μ := μ)⟫_ℝ ^ 2) μ := by
    have := (memLp_integral_kernel hN hA hA0 (b i)).integrable_sq
    simpa only [integral_kernel_eq hN hA] using this
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine (Real.le_norm_self _).trans
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_))
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have h := b.orthonormal.sum_inner_products_le (s := s) ((memLp_section hN hA x).toLp (N x))
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_section_le hN hA hA0 x) 2)

end Kernel

end C5

/-- An operator on `L²(B_R; ℝ)` with a bounded measurable kernel exists and is compact. -/
theorem exists_kernelOp (R : ℝ) {N : Pos d → Pos d → ℝ} (hN : Measurable (Function.uncurry N))
    {A : ℝ} (hA : ∀ x y, |N x y| ≤ A) : ∃ T : LR d R →L[ℝ] LR d R, IsCompactOperator T ∧
      ∀ f g : LR d R, ⟪f, T g⟫_ℝ = ∫ x in BR d R, ∫ y in BR d R, f x * g y * N x y :=
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0)
  ⟨C5.kerOp hN hA hA0, C5.isCompactOperator_kerOp hN hA hA0, C5.inner_kerOp hN hA hA0⟩

end NextOrder.OneTheorem.Upper

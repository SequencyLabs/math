module

public import NextOrder.OneTheorem.Checks.PureLower
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `T_pure ≤ T_S`: Slater determinants

For orbitals `u_1, …, u_n` let `Ψ(x) = (n!)^{-1/2} det u_l(x_k)`.

* `slater φ x = ∑_σ sign(σ) ∏_k φ_{k,σ(k)}(x_k)`, for a matrix `φ` of functions.
* `lintegral_slater_row`: if in all rows except the row `i` the functions are `u_1, …, u_n`, and
  the row `i` is `ψ_1, …, ψ_n`, then `∫ |slater φ|² = ∑_σ ∫ |ψ_{σ(i)}|²`.  Only the orthogonality of
  `u_1, …, u_n` is used.  With `ψ_l = 1_A u_l` this gives the density of `Ψ`, with `ψ_l = ∂_j u_l`
  its energy.
* `isWaveGradient_slater`: the weak derivatives of `Ψ`, by Fubini's theorem.

Main results: `kineticPureE_le_det`, `pureBetween : PureBetween`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet IsWeakGradient)
open scoped ENNReal ContDiff ComplexConjugate

namespace NextOrder.OneTheorem

variable {d n : ℕ}

/-! ## Products of functions of one position -/

theorem memLp_prod {φ : Fin n → Pos d → ℂ} (h : ∀ k, MemLp (φ k) 2 volume) :
    MemLp (fun x : Fin n → Pos d => ∏ k, φ k (x k)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Fin n → Pos d => ∏ k, φ k (x k)) volume :=
    Finset.aestronglyMeasurable_fun_prod _ fun k _ =>
      (h k).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ k)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun k a => ‖φ k a‖ ^ 2) fun k =>
    (memLp_two_iff_integrable_sq_norm (h k).aestronglyMeasurable).1 (h k)

theorem integral_conj_prod_mul (φ ψ : Fin n → Pos d → ℂ) :
    ∫ x : Fin n → Pos d, conj (∏ k, φ k (x k)) * ∏ k, ψ k (x k) =
      ∏ k, ∫ a, conj (φ k a) * ψ k a := by
  rw [← integral_fintype_prod_volume_eq_prod]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_prod, Finset.prod_mul_distrib]

/-! ## Determinants of functions -/

/-- `∑_σ sign(σ) ∏_k φ_{k,σ(k)}(x_k)`. -/
noncomputable def slater (φ : Fin n → Fin n → Pos d → ℂ) (x : Fin n → Pos d) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, φ k (σ k) (x k)

theorem memLp_slater {φ : Fin n → Fin n → Pos d → ℂ} (h : ∀ k l, MemLp (φ k l) 2 volume) :
    MemLp (slater φ) 2 volume :=
  memLp_finsetSum _ fun σ _ => (memLp_prod fun k => h k (σ k)).const_mul _

theorem sign_sq (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The norm of `slater φ`, if the products for different permutations are orthogonal. -/
theorem lintegral_slater {φ : Fin n → Fin n → Pos d → ℂ} (h : ∀ k l, MemLp (φ k l) 2 volume)
    (h0 : ∀ σ τ : Equiv.Perm (Fin n), σ ≠ τ →
      ∃ k, ∫ a, conj (φ k (σ k) a) * φ k (τ k) a = 0) :
    ∫⁻ x, ‖slater φ x‖ₑ ^ 2 = ∑ σ : Equiv.Perm (Fin n), ∏ k, ∫⁻ a, ‖φ k (σ k) a‖ₑ ^ 2 := by
  have hs := memLp_slater h
  have hp : ∀ σ : Equiv.Perm (Fin n), MemLp (fun x : Fin n → Pos d => ∏ k, φ k (σ k) (x k)) 2
      volume := fun σ => memLp_prod fun k => h k (σ k)
  have key : ∫ x, conj (slater φ x) * slater φ x =
      ((∑ σ : Equiv.Perm (Fin n), ∏ k, ∫ a, ‖φ k (σ k) a‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ x, conj (slater φ x) * slater φ x = ∑ σ : Equiv.Perm (Fin n),
        ∑ τ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          (conj (∏ k, φ k (σ k) (x k)) * ∏ k, φ k (τ k) (x k)) := fun x => by
      rw [slater, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [map_mul, map_intCast (starRingEnd ℂ)]; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
      (integrable_conj_mul (hp σ) (hp τ)).const_mul _, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun τ _ => (integrable_conj_mul (hp σ) (hp τ)).const_mul _,
      Finset.sum_eq_single σ]
    · rw [integral_const_mul, sign_sq, one_mul, integral_conj_prod_mul, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun a => ?_)
      beta_reduce
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro τ _ hτ
      obtain ⟨k, hk⟩ := h0 σ τ hτ.symm
      rw [integral_const_mul, integral_conj_prod_mul, Finset.prod_eq_zero (Finset.mem_univ k) hk,
        mul_zero]
    · exact fun h => absurd (Finset.mem_univ σ) h
  have h1 : ∫ x, ‖slater φ x‖ ^ 2 = ∑ σ : Equiv.Perm (Fin n), ∏ k, ∫ a, ‖φ k (σ k) a‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [← key, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [lintegral_sq_eq hs, h1, ENNReal.ofReal_sum_of_nonneg fun σ _ =>
    Finset.prod_nonneg fun k _ => integral_nonneg fun a => sq_nonneg _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg fun a => sq_nonneg _]
  exact Finset.prod_congr rfl fun k _ => (lintegral_sq_eq (h k (σ k))).symm

section Orbitals

/-- The matrix with the rows `f`, except for the row `i`, which is `ψ`. -/
def row (f : Fin n → Pos d → ℂ) (i : Fin n) (ψ : Fin n → Pos d → ℂ) :
    Fin n → Fin n → Pos d → ℂ := Function.update (fun _ => f) i ψ

variable {f : Fin n → Pos d → ℂ}

theorem lintegral_orbital (hf : ∀ l, MemLp (f l) 2 volume)
    (ho : ∀ l l', ∫ a, conj (f l a) * f l' a = if l = l' then 1 else 0) (l : Fin n) :
    ∫⁻ a, ‖f l a‖ₑ ^ 2 = 1 := by
  have h3 : ((∫ a, ‖f l a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← (ho l l).trans (ite_eq_left rfl), ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun a => ?_)
    beta_reduce
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [lintegral_sq_eq (hf l), show ∫ a, ‖f l a‖ ^ 2 = 1 by exact_mod_cast h3, ENNReal.ofReal_one]

/-- One row is replaced: `∫ |slater|² = ∑_σ ∫ |ψ_{σ(i)}|²`. -/
theorem lintegral_slater_row (hf : ∀ l, MemLp (f l) 2 volume)
    (ho : ∀ l l', ∫ a, conj (f l a) * f l' a = if l = l' then 1 else 0) (i : Fin n)
    {ψ : Fin n → Pos d → ℂ} (hψ : ∀ l, MemLp (ψ l) 2 volume) :
    ∫⁻ x, ‖slater (row f i ψ) x‖ₑ ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), ∫⁻ a, ‖ψ (σ i) a‖ₑ ^ 2 := by
  have h1 : ∀ k, k ≠ i → row f i ψ k = f := fun k hk => Function.update_of_ne hk _ _
  have h2 : row f i ψ i = ψ := Function.update_self ..
  have hn := lintegral_orbital hf ho
  rw [lintegral_slater (fun k l => ?_) fun σ τ hne => ?_]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_eq_single i (fun k _ hk => by rw [h1 k hk, hn])
      fun h => absurd (Finset.mem_univ i) h, h2]
  · rcases eq_or_ne k i with rfl | hk
    · rw [h2]; exact hψ l
    · rw [h1 k hk]; exact hf l
  · -- two different permutations differ at two places
    obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ i ∧ σ k ≠ τ k := by
      by_contra! h
      refine hne (Equiv.ext fun k => ?_)
      rcases eq_or_ne k i with rfl | hk
      · -- `σ k` is a value of `τ`
        obtain ⟨l, hl⟩ := τ.surjective (σ k)
        rcases eq_or_ne l k with rfl | hlk
        · exact hl.symm
        · exact absurd (σ.injective ((h l hlk).trans hl)) hlk
      · exact h k hk
    exact ⟨k, by rw [h1 k hk, ho, ite_eq_right hk']⟩

/-- The sum over the position of the replaced row. -/
theorem sum_lintegral_slater_row (hf : ∀ l, MemLp (f l) 2 volume)
    (ho : ∀ l l', ∫ a, conj (f l a) * f l' a = if l = l' then 1 else 0)
    {ψ : Fin n → Pos d → ℂ} (hψ : ∀ l, MemLp (ψ l) 2 volume) :
    ∑ i, ∫⁻ x, ‖slater (row f i ψ) x‖ₑ ^ 2 =
      (n.factorial : ℝ≥0∞) * ∑ l, ∫⁻ a, ‖ψ l a‖ₑ ^ 2 := by
  simp_rw [fun i => lintegral_slater_row hf ho i hψ]
  rw [Finset.sum_comm]
  simp_rw [fun σ : Equiv.Perm (Fin n) => Equiv.sum_comp σ fun l => ∫⁻ a, ‖ψ l a‖ₑ ^ 2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The factor `(n!)^{-1/2}`. -/
noncomputable def slaterFactor (n : ℕ) : ℂ := ((√(n.factorial : ℝ))⁻¹ : ℝ)

theorem enorm_slaterFactor_sq (n : ℕ) :
    ‖slaterFactor n‖ₑ ^ 2 * (n.factorial : ℝ≥0∞) = 1 := by
  have h : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [← Kinetic.ofReal_norm_sq, slaterFactor, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt h.le,
    ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)

/-- **The Slater determinant** `(n!)^{-1/2} det u_l(x_k)`. -/
noncomputable def slaterDet (f : Fin n → Pos d → ℂ) (x : Fin n → Pos d) : ℂ :=
  slaterFactor n * slater (fun _ => f) x

theorem row_self (f : Fin n → Pos d → ℂ) (i : Fin n) : row f i f = fun _ => f :=
  Function.update_eq_self i _

theorem lintegral_factor_mul (S : (Fin n → Pos d) → ℂ) :
    ∫⁻ x, ‖slaterFactor n * S x‖ₑ ^ 2 = ‖slaterFactor n‖ₑ ^ 2 * ∫⁻ x, ‖S x‖ₑ ^ 2 := by
  simp_rw [eNorm_mul, mul_pow]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)

/-- **The Slater determinant is a pure state** with the density `∑ |u_l|²`. -/
theorem isPureState_slaterDet (hf : ∀ l, MemLp (f l) 2 volume)
    (ho : ∀ l l', ∫ a, conj (f l a) * f l' a = if l = l' then 1 else 0) {ρ : Pos d → ℝ}
    (hρ : ∀ᵐ a, ∑ l, ‖f l a‖ ^ 2 = ρ a) : IsPureState (slaterDet f) ρ := by
  have hS := memLp_slater (φ := fun _ : Fin n => f) fun _ l => hf l
  refine ⟨hS.const_mul _, fun π => .of_forall fun x => ?_, ?_, fun A hA => ?_⟩
  · -- the determinant is antisymmetric
    have e : ∀ x, slater (fun _ => f) x = (Matrix.of fun l k => f l (x k)).det := fun x => by
      rw [Matrix.det_apply']; rfl
    have h1 := Matrix.det_permute' π (Matrix.of fun l k => f l (x k))
    rw [slaterDet, slaterDet, e, e, mul_left_comm]
    congr 1
  · simp only [slaterDet]
    rw [lintegral_factor_mul]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Measure.volume_pi_eq_dirac]
      simp [slater, slaterFactor]
    · have h1 := lintegral_slater_row hf ho ⟨0, hn⟩ hf
      rw [row_self] at h1
      simp_rw [lintegral_orbital hf ho] at h1
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, enorm_slaterFactor_sq]
  · -- the density
    have a1 : ∀ i : Fin n, ∫⁻ x in {x : Fin n → Pos d | x i ∈ A}, ‖slaterDet f x‖ₑ ^ 2 =
        ‖slaterFactor n‖ₑ ^ 2 *
          ∫⁻ x, ‖slater (row f i fun l => A.indicator (f l)) x‖ₑ ^ 2 := fun i => by
      have h0 : MeasurableSet {x : Fin n → Pos d | x i ∈ A} := measurable_pi_apply i hA
      rw [← lintegral_factor_mul, ← lintegral_indicator h0]
      refine lintegral_congr fun x => ?_
      by_cases hx : x i ∈ A
      · rw [indicator_of_mem (show x ∈ {x : Fin n → Pos d | x i ∈ A} from hx), slaterDet]
        have h1 : slater (row f i fun l => A.indicator (f l)) x = slater (fun _ => f) x := by
          refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
          rcases eq_or_ne k i with rfl | hk
          · rw [row, Function.update_self, indicator_of_mem hx]
          · rw [row, Function.update_of_ne hk]
        rw [h1]
      · rw [indicator_of_notMem (show x ∉ {x : Fin n → Pos d | x i ∈ A} from hx)]
        have h0 : slater (row f i fun l => A.indicator (f l)) x = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
          rw [row, Function.update_self, indicator_of_notMem hx]
        rw [h0, mul_zero, eNorm_zero, zero_pow two_ne_zero]
    simp_rw [a1]
    rw [← Finset.mul_sum, sum_lintegral_slater_row hf ho fun l =>
      (hf l).indicator hA.nullMeasurableSet, ← mul_assoc, enorm_slaterFactor_sq, one_mul]
    have a2 : ∀ l, ∫⁻ a, ‖A.indicator (f l) a‖ₑ ^ 2 = ∫⁻ a in A, ‖f l a‖ₑ ^ 2 := fun l => by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha, indicator_of_mem ha]
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, eNorm_zero, zero_pow two_ne_zero]
    simp_rw [a2]
    rw [← lintegral_finsetSum' _ fun l _ =>
      ((hf l).aestronglyMeasurable.eNorm.pow_const 2).restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae (hρ.mono fun a ha => ?_))
    simp only [← ha]
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun l _ => (Kinetic.ofReal_norm_sq _).symm

/-! ## The weak derivatives -/

variable {D : Fin n → Fin d → Pos d → ℂ}

/-- The weak derivative of a product with respect to one position. -/
theorem integral_fderiv_prod {φ₀ : Fin n → Pos d → ℂ} {D₀ : Fin n → Fin d → Pos d → ℂ}
    (h : ∀ k, IsWeakGradient (φ₀ k) (D₀ k)) (i : Fin n) (j : Fin d)
    {φ : (Fin n → Pos d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)) : ℂ) * ∏ k, φ₀ k (x k) =
      -∫ x, (φ x : ℂ) * ∏ k, Function.update φ₀ i (D₀ i j) k (x k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hf : ∀ k, MemLp (φ₀ k) 2 volume := fun k => (h k).memLp
  have hu : ∀ k, MemLp (Function.update φ₀ i (D₀ i j) k) 2 volume := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self]; exact (h k).memLp_grad j
    · rw [Function.update_of_ne hk]; exact hf k
  have h1 : MemLp (fun x => (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)) : ℂ)) 2
      volume := memLp_ofReal ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ _)
  have h2 : MemLp (fun x => (φ x : ℂ)) 2 volume := memLp_ofReal hφ.continuous hc
  have i1 : Integrable fun x : Fin (m + 1) → Pos d => (fderiv ℝ φ x (Pi.single i
      (EuclideanSpace.single j 1)) : ℂ) * ∏ k, φ₀ k (x k) := h1.integrable_mul (memLp_prod hf)
  have i2 : Integrable fun x : Fin (m + 1) → Pos d => (φ x : ℂ) *
      ∏ k, Function.update φ₀ i (D₀ i j) k (x k) := h2.integrable_mul (memLp_prod hu)
  -- the product of the other factors
  let R : (Fin m → Pos d) → ℂ := fun y => ∏ k, φ₀ (i.succAbove k) (y k)
  have e1 : ∀ w : Pos d × (Fin m → Pos d),
      split (fun x : Fin (m + 1) → Pos d => ∏ k, φ₀ k (x k)) i w = φ₀ i w.1 * R w.2 := fun w => by
    rw [split, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, R]
  have e2 : ∀ w : Pos d × (Fin m → Pos d),
      split (fun x : Fin (m + 1) → Pos d => ∏ k, Function.update φ₀ i (D₀ i j) k (x k)) i w =
        D₀ i j w.1 * R w.2 := fun w => by
    rw [split, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, R, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne (Fin.succAbove_ne i k)]
  rw [← integral_split _ i, ← integral_split (fun x => (φ x : ℂ) * _) i,
    integral_prod_symm (split _ i) (integrable_split i1 i),
    integral_prod_symm (split _ i) (integrable_split i2 i), ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  have h3 := (h i).integral_eq j _ (contDiff_section hφ i y) (hasCompactSupport_section hc i y)
  simp only [fderiv_section hφ, Complex.real_smul] at h3
  calc _ = ∫ a, ((split (fun x => fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1))) i (a, y)
          : ℝ) : ℂ) * φ₀ i a * R y := by
        refine integral_congr_ae (.of_forall fun a => ?_)
        have := e1 (a, y)
        simp only [split] at this ⊢
        rw [this]; ring
    _ = -∫ a, ((split φ i (a, y) : ℝ) : ℂ) * D₀ i j a * R y := by
        rw [integral_mul_const, h3, integral_mul_const, neg_mul]
    _ = _ := by
        congr 1
        refine integral_congr_ae (.of_forall fun a => ?_)
        have := e2 (a, y)
        simp only [split] at this ⊢
        rw [this]; ring

/-- **The weak derivatives of a Slater determinant**: the derivative with respect to `x_i` acts on
the row `i`. -/
theorem isWaveGradient_slater (h : ∀ l, IsWeakGradient (f l) (D l)) :
    IsWaveGradient (slaterDet f)
      fun i j x => slaterFactor n * slater (row f i fun l => D l j) x := by
  have hf : ∀ l, MemLp (f l) 2 volume := fun l => (h l).memLp
  have hr : ∀ (i : Fin n) (j : Fin d) (k l : Fin n), MemLp (row f i (fun l => D l j) k l) 2
      volume := fun i j k l => by
    rcases eq_or_ne k i with rfl | hk
    · rw [row, Function.update_self]; exact (h l).memLp_grad j
    · rw [row, Function.update_of_ne hk]; exact hf l
  refine ⟨(memLp_slater fun _ l => hf l).const_mul _,
    fun i j => (memLp_slater (hr i j)).const_mul _, fun i j φ hφ hc => ?_⟩
  have h1 : MemLp (fun x => (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)) : ℂ)) 2
      volume := memLp_ofReal ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ _)
  have h2 : MemLp (fun x => (φ x : ℂ)) 2 volume := memLp_ofReal hφ.continuous hc
  -- both sides as sums over the permutations
  have key : ∀ (θ : (Fin n → Pos d) → ℂ) (M : Fin n → Fin n → Pos d → ℂ), MemLp θ 2 volume →
      (∀ k l, MemLp (M k l) 2 volume) → ∫ x, θ x * (slaterFactor n * slater M x) =
        slaterFactor n * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∫ x, θ x * ∏ k, M k (σ k) (x k) := fun θ M hθ hM => by
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ =>
      ((hθ.integrable_mul (memLp_prod fun k => hM k (σ k))).const_mul _).const_mul _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [slater, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [Complex.real_smul, slaterDet]
  rw [key _ _ h1 fun _ l => hf l, key _ _ h2 (hr i j), ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_fderiv_prod (φ₀ := fun k => f (σ k)) (D₀ := fun k => D (σ k)) (fun k => h (σ k)) i j
    hφ hc, mul_neg]
  have e : ∀ x : Fin n → Pos d, ∏ k, Function.update (fun k => f (σ k)) i (D (σ i) j) k (x k) =
      ∏ k, row f i (fun l => D l j) k (σ k) (x k) := fun x => by
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases eq_or_ne k i with rfl | hk
    · rw [row, Function.update_self, Function.update_self]
    · rw [row, Function.update_of_ne hk, Function.update_of_ne hk]
  simp_rw [e]

/-- **The energy of a Slater determinant** is `∑ ∫ |∇u_l|²`. -/
theorem waveEnergy_slaterDet_le (h : ∀ l, IsWeakGradient (f l) (D l))
    (ho : ∀ l l', ∫ a, conj (f l a) * f l' a = if l = l' then 1 else 0) :
    waveEnergy (slaterDet f) ≤ ∑ l, ∑ j, ∫⁻ a, ‖D l j a‖ₑ ^ 2 := by
  refine (iInf₂_le _ (isWaveGradient_slater h)).trans_eq ?_
  simp_rw [lintegral_factor_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => ∫⁻ a, ‖D l j a‖ₑ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, sum_lintegral_slater_row (fun l => (h l).memLp) ho
    (fun l => (h l).memLp_grad j), ← mul_assoc, enorm_slaterFactor_sq, one_mul]

end Orbitals

/-! ## The two inequalities -/

theorem norm_fin_one (v : EuclideanSpace ℂ (Fin 1)) : ‖v‖ = ‖v 0‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-- **`T_pure ≤ T_S`.** -/
theorem kineticPureE_le_det (d : ℕ) (ρ : Pos d → ℝ) : kineticPureE ρ ≤ kineticDetE .whole ρ := by
  refine le_iInf fun n => le_iInf₂ fun u hu => ?_
  by_cases ht : ∃ l, dirichlet (u l) = ⊤
  · obtain ⟨l, hl⟩ := ht
    rw [ENNReal.sum_eq_top.2 ⟨l, Finset.mem_univ l, hl⟩]; exact le_top
  push Not at ht
  have hH : ∀ l, Kinetic.MemH1 (u l : Pos d → EuclideanSpace ℂ (Fin 1)) := fun l => by
    by_contra h; exact ht l (Kinetic.dirichlet_eq_top h)
  choose G hG using hH
  -- the scalar orbitals and their gradients
  have h1 : ∀ l, IsWeakGradient (fun a => u l a 0) fun j a => G l j a 0 := fun l =>
    Kinetic.isWeakGradient_component_iff.1 (hG l) 0
  have ho : ∀ l l', ∫ a, conj (u l a 0) * u l' a 0 = if l = l' then 1 else 0 := fun l l' => by
    rw [← orthonormal_iff_ite.1 hu.1 l l', L2.inner_def]
    refine integral_congr_ae (.of_forall fun a => ?_)
    beta_reduce
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, mul_comm]
  have hρ : ∀ᵐ a, ∑ l, ‖u l a 0‖ ^ 2 = ρ a := hu.2.mono fun a ha => by
    rw [← ha]; exact Finset.sum_congr rfl fun l _ => by rw [norm_fin_one]
  refine (iInf_le_of_le n (iInf₂_le (slaterDet fun l a => u l a 0)
    (isPureState_slaterDet (fun l => (h1 l).memLp) ho hρ))).trans
      ((waveEnergy_slaterDet_le h1 ho).trans_eq ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Kinetic.dirichlet_eq (hG l)]
  refine Finset.sum_congr rfl fun j _ => lintegral_congr fun a => ?_
  rw [← Kinetic.ofReal_norm_sq, ← Kinetic.ofReal_norm_sq, norm_fin_one (G l j a)]

/-- **`T ≤ T_pure ≤ T_S`** in the whole space, for every function `ρ`. -/
theorem pureBetween : PureBetween := fun d ρ => ⟨kineticE_le_pure d ρ, kineticPureE_le_det d ρ⟩

end NextOrder.OneTheorem

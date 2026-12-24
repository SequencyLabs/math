/-
The leading order of the kinetic energy of Slater determinants for slowly varying densities.
-/
module

public import Determinant.Sanity.Definitions
public import Determinant.Tolerance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The leading order for slowly varying densities

`T_S = slaterInf q N` is the least kinetic energy of Slater determinants, `P = ∑ i, ∫ G_i²` with
`G = ∇√ρ` is the gradient term, and `B q ρ` contains the factor `q^(-2/d)`.

* `leadingOrder`: if `P / B → 0` along a sequence of densities of integer mass, then `T_S / B → 1`,
  for `d ≥ 2`.  All numbers `T_S` are finite and all numbers `B` are positive.
* `leadingOrder_dilate`: `T_S(ρ_λ) / λ → B q ρ` for one density `ρ` and `ρ_λ(x) = ρ(λ^(-1/d) x)`,
  as `λ → ∞` with `λ ∫ ρ` an integer.
* `rate_of_sharpBoundThree`: if the sharp bound `SharpBoundThree d` holds, then the error in the
  second statement is at most `C λ^(-2/d)`.  The sharp bound is a hypothesis of this theorem; it is
  not proved in this file.

The upper bound is `toleranceHeadline`.  The lower bound is `lower_bound`, which comes from the
bound for density matrices in `Kinetic/Textbook/Main.lean`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology
open Kinetic.Textbook

namespace Determinant

variable {d q : ℕ}

/-! ## Scaling -/

section Dilate

variable {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {lam : ℝ}

/-- The Jacobian of `x ↦ λ^(-1/d) x` is `λ⁻¹`. -/
theorem dilate_pow (hd : 1 ≤ d) (hl : 0 < lam) : (lam ^ (-(1 : ℝ) / d)) ^ d = lam⁻¹ := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, div_mul_cancel₀ _ h0, Real.rpow_neg_one]

/-- The square of the scaling factor is `λ^(-2/d)`. -/
theorem dilate_sq (d : ℕ) (hl : 0 < lam) :
    (lam ^ (-(1 : ℝ) / d)) ^ 2 = lam ^ (-(2 : ℝ) / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  ring

/-- `∫ f(λ^(-1/d) x) dx = λ ∫ f`, for every real function. -/
theorem integral_dilate (hd : 1 ≤ d) (hl : 0 < lam) (f : Rd d → ℝ) :
    ∫ x, f (lam ^ (-(1 : ℝ) / d) • x) = lam * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR := by positivity),
    finrank_euclideanSpace_fin, dilate_pow hd hl, inv_inv, smul_eq_mul]

/-- The density `ρ_λ(x) = ρ(λ^(-1/d) x)` is admissible with
`∇√ρ_λ(x) = λ^(-1/d) (∇√ρ)(λ^(-1/d) x)`. -/
theorem admissible_dilate (h : Admissible ρ G) (hl : 0 < lam) :
    Admissible (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x))
      (fun j x => lam ^ (-(1 : ℝ) / d) * G j (lam ^ (-(1 : ℝ) / d) • x)) := by
  have hw := ((isWeakGradient_iff h.sqrt_memLp).2 ⟨h.grad_memLp, h.isWeakGradient⟩).comp_dilation
    (s := lam ^ (-(1 : ℝ) / d)) (by positivity)
  exact ⟨fun x => h.nonneg _, hw.memLp, hw.memLp_grad, hw.integral_eq⟩

/-- `B q ρ_λ = λ B q ρ`. -/
theorem B_dilate (hd : 1 ≤ d) (q : ℕ) (ρ : Rd d → ℝ) (hl : 0 < lam) :
    B q (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x)) = lam * B q ρ := by
  unfold B
  rw [integral_dilate hd hl fun x => ρ x ^ (1 + (2 : ℝ) / d)]
  ring

/-- The gradient term of `ρ_λ` is `λ^(1-2/d) ∫ |∇√ρ|²`, written as a product. -/
theorem sum_integral_sq_dilate (hd : 1 ≤ d) (G : Fin d → Rd d → ℝ) (hl : 0 < lam) :
    ∑ j, ∫ x, (lam ^ (-(1 : ℝ) / d) * G j (lam ^ (-(1 : ℝ) / d) • x)) ^ 2 =
      lam * (lam ^ (-(2 : ℝ) / d) * ∑ j, ∫ x, G j x ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_pow, dilate_sq d hl]
  rw [integral_const_mul, integral_dilate hd hl fun x => G j x ^ 2]
  ring

/-- The mass of `ρ_λ` is the integer `N = λ ∫ ρ`, and `N ≥ 1`. -/
theorem mass_dilate (hd : 1 ≤ d) (hl : 0 < lam) (hρ : 0 < ∫ x, ρ x) {N : ℕ}
    (hN : lam * ∫ x, ρ x = N) :
    1 ≤ N ∧ ∫ x, ρ (lam ^ (-(1 : ℝ) / d) • x) = N := by
  refine ⟨?_, (integral_dilate hd hl ρ).trans hN⟩
  have h1 : (0 : ℝ) < N := hN ▸ mul_pos hl hρ
  exact_mod_cast h1

/-- `T_S(ρ_λ)` is finite. -/
theorem slaterInf_dilate_ne_top (hd : 1 ≤ d) (hq : 1 ≤ q) (h : Admissible ρ G)
    (hρ : 0 < ∫ x, ρ x) (hl : 0 < lam) {N : ℕ} (hN : lam * ∫ x, ρ x = N) :
    slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x)) ≠ ⊤ :=
  slaterInf_ne_top hd hq (mass_dilate hd hl hρ hN).1 (admissible_dilate h hl)
    (mass_dilate hd hl hρ hN).2

/-- `B q ρ > 0` for an admissible density of positive mass, which need not be an integer. -/
theorem B_pos_of_mass_pos (hd : 2 ≤ d) (hq : 1 ≤ q) (h : Admissible ρ G) (hρ : 0 < ∫ x, ρ x) :
    0 < B q ρ := by
  rw [← h.bulk_eq]
  refine Kinetic.Consequences.bulk_toReal_pos hd hq h.isH1Density fun h0 => hρ.ne' ?_
  rw [integral_congr_ae h0]
  simp

end Dilate

/-! ## The leading order -/

/-- The infimum is at most the energy of each determinant, as real numbers. -/
theorem toReal_slaterInf_le {N : ℕ} {ρ : Rd d → ℝ}
    {ψ : Fin N → Lp (Cq q) 2 (volume : Measure (Rd d))} (hψ : IsSlater ψ ρ)
    (hfin : slaterKinetic ψ ≠ ⊤) :
    (slaterInf q N ρ).toReal ≤ (slaterKinetic ψ).toReal :=
  ENNReal.toReal_mono hfin (iInf₂_le ψ hψ)

/-- **Leading order.**  Let `d ≥ 2` and let `ρ_j` be admissible densities of integer mass
`N_j ≥ 1` with gradients `G_j = ∇√ρ_j`.  If the gradient term divided by `B q ρ_j` tends to `0`,
then the least kinetic energy of Slater determinants with density `ρ_j`, divided by `B q ρ_j`, tends
to `1`.  For every `j` the least energy is finite and `B q ρ_j` is positive. -/
theorem leadingOrder (hd : 2 ≤ d) (hq : 1 ≤ q) {N : ℕ → ℕ} {ρ : ℕ → Rd d → ℝ}
    {G : ℕ → Fin d → Rd d → ℝ} (hN : ∀ j, 1 ≤ N j) (h : ∀ j, Admissible (ρ j) (G j))
    (hm : ∀ j, ∫ x, ρ j x = N j)
    (h0 : Tendsto (fun j => (∑ i, ∫ x, G j i x ^ 2) / B q (ρ j)) atTop (𝓝 0)) :
    Tendsto (fun j => (slaterInf q (N j) (ρ j)).toReal / B q (ρ j)) atTop (𝓝 1) ∧
      (∀ j, slaterInf q (N j) (ρ j) ≠ ⊤) ∧ ∀ j, 0 < B q (ρ j) := by
  have hB (j : ℕ) : 0 < B q (ρ j) := B_pos hd hq (hN j) (h j) (hm j)
  refine ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩,
    fun j => slaterInf_ne_top (by lia) hq (hN j) (h j) (hm j), hB⟩
  · obtain ⟨C, hC⟩ := lower_bound hd
    have h1 : Tendsto (fun j => 1 - C * ((∑ i, ∫ x, G j i x ^ 2) / B q (ρ j))) atTop (𝓝 1) := by
      simpa using (h0.const_mul C).const_sub 1
    filter_upwards [h1.eventually_const_lt ha] with j hj
    refine hj.trans_le ?_
    rw [le_div_iff₀ (hB j), sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (hB j).ne']
    exact hC q hq (N j) (hN j) (ρ j) (G j) (h j) (hm j)
  · obtain ⟨C, hC⟩ := toleranceHeadline d hd ((a - 1) / 2) (by linarith)
    have h1 : Tendsto (fun j => 1 + (a - 1) / 2 + C * ((∑ i, ∫ x, G j i x ^ 2) / B q (ρ j)))
        atTop (𝓝 (1 + (a - 1) / 2)) := by
      simpa using (h0.const_mul C).const_add (1 + (a - 1) / 2)
    filter_upwards [h1.eventually_lt_const (by linarith : 1 + (a - 1) / 2 < a)] with j hj
    refine lt_of_le_of_lt ?_ hj
    rw [div_le_iff₀ (hB j), add_mul, mul_assoc C, div_mul_cancel₀ _ (hB j).ne']
    obtain ⟨ψ, hψ, hfin, hle⟩ := hC q hq (N j) (hN j) (ρ j) (G j) (h j) (hm j)
    exact (toReal_slaterInf_le hψ hfin).trans hle

/-- **Leading order for a dilated density.**  Let `d ≥ 2`, let `ρ` be an admissible density with
`∫ ρ > 0`, and let `λ_j → ∞` be real numbers for which `λ_j ∫ ρ = N_j` is an integer.  Then the
least kinetic energy of Slater determinants with density `x ↦ ρ(λ_j^(-1/d) x)`, divided by `λ_j`,
tends to `B q ρ`. -/
theorem leadingOrder_dilate (hd : 2 ≤ d) (hq : 1 ≤ q) {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Admissible ρ G) (hρ : 0 < ∫ x, ρ x) {lam : ℕ → ℝ} {N : ℕ → ℕ}
    (hlam : Tendsto lam atTop atTop) (hN : ∀ j, lam j * ∫ x, ρ x = N j) :
    Tendsto (fun j => (slaterInf q (N j) (fun x => ρ (lam j ^ (-(1 : ℝ) / d) • x))).toReal / lam j)
      atTop (𝓝 (B q ρ)) := by
  have hd1 : 1 ≤ d := by lia
  have hB := B_pos_of_mass_pos hd hq h hρ
  -- only the terms with `λ_j > 0` matter
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hlam.eventually_gt_atTop 0)
  have hl (j : ℕ) : 0 < lam (j + k) := hk _ (by lia)
  rw [← tendsto_add_atTop_iff_nat k]
  have h2 : Tendsto (fun j => lam (j + k) ^ (-(2 : ℝ) / d)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by positivity)).comp
      (hlam.comp (tendsto_add_atTop_nat k))
  have key := (leadingOrder hd hq (N := fun j => N (j + k))
    (fun j => (mass_dilate hd1 (hl j) hρ (hN _)).1) (fun j => admissible_dilate h (hl j))
    (fun j => (mass_dilate hd1 (hl j) hρ (hN _)).2) ?_).1
  · refine (by simpa using key.mul_const (B q ρ) :
      Tendsto _ atTop (𝓝 (B q ρ))).congr fun j => ?_
    rw [B_dilate hd1 q ρ (hl j)]
    have := (hl j).ne'
    field_simp
  · have h3 := (h2.mul_const (∑ i, ∫ x, G i x ^ 2)).div_const (B q ρ)
    rw [zero_mul, zero_div] at h3
    refine h3.congr fun j => ?_
    rw [B_dilate hd1 q ρ (hl j), sum_integral_sq_dilate hd1 G (hl j),
      mul_div_mul_left _ _ (hl j).ne']

/-! ## The rate, if the sharp bound holds -/

/-- **Conditional.**  If the sharp bound `SharpBoundThree d` holds, then
`|T_S(ρ) - B q ρ| ≤ C ∫ |∇√ρ|²` for all admissible densities of integer mass `N ≥ 1`, with `C`
depending on `d` only. -/
theorem abs_sub_le_of_sharpBoundThree (H : SharpBoundThree d) (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
      ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
        |(slaterInf q N ρ).toReal - B q ρ| ≤ C * ∑ j, ∫ x, G j x ^ 2 := by
  obtain ⟨C₁, h1⟩ := lower_bound (d := d) (by lia)
  obtain ⟨C₂, h2⟩ := H
  refine ⟨max C₁ C₂, fun q hq N hN ρ G h hm => abs_le.2 ?_⟩
  have hP := sum_integral_sq_nonneg G
  have h3 := h1 q hq N hN ρ G h hm
  obtain ⟨ψ, hψ, hfin, h4⟩ := h2 q hq N hN ρ G h hm
  have h5 := toReal_slaterInf_le hψ hfin
  have h6 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hP
  have h7 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hP
  constructor <;> linarith

/-- **Rate, conditional on the sharp bound.**  The hypothesis `H : SharpBoundThree d` is a
statement of `Determinant/Statement.lean` that is not proved here.  If it holds, `d ≥ 3` and `ρ` is
an admissible density with `∫ ρ > 0`, then there is `C` such that for all real `λ > 0` with
`λ ∫ ρ = N` an integer the least kinetic energy of Slater determinants with density
`x ↦ ρ(λ^(-1/d) x)` is finite and, divided by `λ`, differs from `B q ρ` by at most
`C λ^(-2/d)`. -/
theorem rate_of_sharpBoundThree (H : SharpBoundThree d) (hd : 3 ≤ d) (hq : 1 ≤ q)
    {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} (h : Admissible ρ G) (hρ : 0 < ∫ x, ρ x) :
    ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, lam * ∫ x, ρ x = N →
      slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x)) ≠ ⊤ ∧
      |(slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x))).toReal / lam - B q ρ| ≤
        C * lam ^ (-(2 : ℝ) / d) := by
  have hd1 : 1 ≤ d := by lia
  obtain ⟨C, hC⟩ := abs_sub_le_of_sharpBoundThree H hd
  refine ⟨C * ∑ j, ∫ x, G j x ^ 2, fun lam hl N hN =>
    ⟨slaterInf_dilate_ne_top hd1 hq h hρ hl hN, ?_⟩⟩
  obtain ⟨hN1, hm⟩ := mass_dilate hd1 hl hρ hN
  have h1 := hC q hq N hN1 _ _ (admissible_dilate h hl) hm
  rw [B_dilate hd1 q ρ hl, sum_integral_sq_dilate hd1 G hl] at h1
  have h2 (t : ℝ) : t / lam - B q ρ = (t - lam * B q ρ) / lam := by
    have := hl.ne'
    field_simp
  rw [h2, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  refine h1.trans (le_of_eq ?_)
  ring

end Determinant

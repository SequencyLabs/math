import Results.Wall.Defs

/-! The expansion of `∏ (1 + P j) (1 - S j / 3)` in a commutative ring, and convexity of
`t ↦ ⟨w, exp (t A) w⟩`. -/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

noncomputable section

namespace Results.Wall.ListBoundAux

section Ring

variable {R : Type*} [CommRing R] [Algebra ℂ R] {m : ℕ}

/-- The part of the expansion that does not contain `P`. -/
def rest (S : Fin m → R) (I J : Finset (Fin m)) : R :=
  (∏ j ∈ I \ J, S j) * ∏ j ∈ Iᶜ, (1 - S j)

/-- `∏_I S ∏_{Iᶜ} (1 - S)`. -/
def cellProd (S : Fin m → R) (I : Finset (Fin m)) : R :=
  (∏ j ∈ I, S j) * ∏ j ∈ Iᶜ, (1 - S j)

omit [Algebra ℂ R] in
/-- The cells add up to one. -/
theorem sum_cellProd (S : Fin m → R) : ∑ I : Finset (Fin m), cellProd S I = 1 := by
  have h := Finset.prod_add S (fun j => 1 - S j) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  rw [h]
  rfl

omit [Algebra ℂ R] in
/-- A set of sites splits into `J` and the rest. -/
theorem prod_mul_rest (S : Fin m → R) {I J : Finset (Fin m)} (h : J ⊆ I) :
    (∏ j ∈ J, S j) * rest S I J = cellProd S I := by
  unfold rest cellProd
  rw [← mul_assoc, mul_comm (∏ j ∈ J, S j), Finset.prod_sdiff h]

/-- The expansion of the product of the site exponentials. -/
theorem expand (P S : Fin m → R) (h : ∀ j, P j * S j = P j) :
    ∏ j, ((1 + P j) * (1 - (1 / 3 : ℂ) • S j))
      = ∑ I : Finset (Fin m), ((2 / 3 : ℂ) ^ I.card) •
          ∑ J ∈ I.powerset, (∏ j ∈ J, P j) * rest S I J := by
  have h1 : ∀ j, (1 + P j) * (1 - (1 / 3 : ℂ) • S j)
      = (2 / 3 : ℂ) • (P j + S j) + (1 - S j) := by
    intro j
    have h3 : (2 / 3 : ℂ) = 1 - 1 / 3 := by norm_num
    rw [h3, sub_smul, one_smul, smul_add]
    have h4 : P j * ((1 / 3 : ℂ) • S j) = (1 / 3 : ℂ) • P j := by
      rw [mul_smul_comm, h]
    linear_combination (-1 : R) * h4
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h2 : ∏ j ∈ I, (2 / 3 : ℂ) • (P j + S j)
      = ((2 / 3 : ℂ) ^ I.card) • ∏ j ∈ I, (P j + S j) := by
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
  rw [h2, Finset.prod_add, smul_mul_assoc, Finset.sum_mul, ← Finset.compl_eq_univ_sdiff]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [rest, mul_assoc]

/-- `Σ_{J ⊆ I} 2^{-|J|} = (3/2)^{|I|}`. -/
theorem sum_half_pow (I : Finset (Fin m)) :
    ∑ J ∈ I.powerset, ((1 : ℝ) / 2) ^ J.card = (3 / 2) ^ I.card := by
  have h := Finset.sum_pow_mul_eq_add_pow ((1 : ℝ) / 2) 1 I
  simp only [one_pow, mul_one] at h
  rw [h]
  norm_num

end Ring

section Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open NormedSpace (exp)

/-- The derivative of `t ↦ Re ⟨w, exp (t A) y⟩`. -/
theorem hasDerivAt_inner_exp (A : H →L[ℂ] H) (w y : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (inner ℂ w (exp ((u : ℂ) • A) y) : ℂ).re)
      (inner ℂ w (exp ((t : ℂ) • A) (A y)) : ℂ).re t := by
  have h1 : HasDerivAt (fun z : ℂ => exp (z • A)) (exp ((t : ℂ) • A) * A) (t : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) A (t : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => exp (z • A) y) (exp ((t : ℂ) • A) (A y)) (t : ℂ) :=
    (ContinuousLinearMap.apply ℂ H y).hasFDerivAt.comp_hasDerivAt _ h1
  have h3 : HasDerivAt (fun z : ℂ => inner ℂ w (exp (z • A) y))
      (inner ℂ w (exp ((t : ℂ) • A) (A y))) (t : ℂ) :=
    (innerSL ℂ w).hasFDerivAt.comp_hasDerivAt _ h2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3.comp_ofReal

/-- `⟨x, exp (t A) x⟩ ≥ 0` for self-adjoint `A`. -/
theorem re_inner_exp_nonneg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x : H) (t : ℝ) :
    0 ≤ (inner ℂ x (exp ((t : ℂ) • A) x) : ℂ).re := by
  set B := exp (((t / 2 : ℝ) : ℂ) • A) with hB
  have hBsa : IsSelfAdjoint B :=
    (IsSelfAdjoint.smul (show IsSelfAdjoint ((t / 2 : ℝ) : ℂ) from Complex.conj_ofReal _) hA).exp
  have hBB : B * B = exp ((t : ℂ) • A) := by
    rw [hB]
    let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [← hBB, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hBsa.star_eq]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- `⟨w, exp (t A) w⟩` is below the chord between `t = 0` and `t = 1`. -/
theorem re_inner_exp_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (w : H) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) :
    (inner ℂ w (exp ((t : ℂ) • A) w) : ℂ).re
      ≤ (1 - t) * ‖w‖ ^ 2 + t * (inner ℂ w (exp ((1 : ℂ) • A) w) : ℂ).re := by
  set f : ℝ → ℝ := fun u => (inner ℂ w (exp ((u : ℂ) • A) w) : ℂ).re with hf
  have hd : ∀ u : ℝ, HasDerivAt f (inner ℂ w (exp ((u : ℂ) • A) (A w)) : ℂ).re u :=
    fun u => hasDerivAt_inner_exp A w w u
  have hd' : deriv f = fun u : ℝ => (inner ℂ w (exp ((u : ℂ) • A) (A w)) : ℂ).re :=
    funext fun u => (hd u).deriv
  have hmono : Monotone (deriv f) := by
    rw [hd']
    refine monotone_of_hasDerivAt_nonneg (fun u => hasDerivAt_inner_exp A w (A w) u) fun u => ?_
    have h : (inner ℂ w (exp ((u : ℂ) • A) (A (A w))) : ℂ)
        = inner ℂ (A w) (exp ((u : ℂ) • A) (A w)) := by
      have hc : Commute A (exp ((u : ℂ) • A)) := by
        let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
        exact ((Commute.refl A).smul_right _).exp_right
      have hc' : exp ((u : ℂ) • A) (A (A w)) = A (exp ((u : ℂ) • A) (A w)) := by
        have := congrArg (fun T : H →L[ℂ] H => T (A w)) hc.eq
        simpa only [mul_apply_eq_comp] using this.symm
      rw [hc', ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hA.star_eq]
    rw [Pi.zero_apply, h]
    exact re_inner_exp_nonneg hA _ _
  have hconv : ConvexOn ℝ Set.univ f :=
    hmono.convexOn_univ_of_deriv fun u => (hd u).differentiableAt
  have h := hconv.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 t1) t0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
  have h0 : f 0 = ‖w‖ ^ 2 := by
    simp only [hf, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) w
  have h1 : f 1 = (inner ℂ w (exp ((1 : ℂ) • A) w) : ℂ).re := by
    simp only [hf, Complex.ofReal_one]
  rwa [h0, h1] at h

end Convex

end Results.Wall.ListBoundAux

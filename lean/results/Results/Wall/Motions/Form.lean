import Results.Wall.Motions.Abstract

/-! Package A36, helper: Lemma 8.1 for one state, in terms of sesquilinear forms. -/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Results.Wall.Motions

section Coord

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator of the form `A` in the coordinates given by `Si`. -/
def coordL (Si : F →L[ℂ] F) : (F →L⋆[ℂ] F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] F) :=
  ((ContinuousLinearMap.compL ℂ F F F (ContinuousLinearMap.adjoint Si)).comp
    ((ContinuousLinearMap.compL ℂ F F F).flip Si)).comp opL

/-- The values of `coordL`. -/
theorem inner_coordL (Si : F →L[ℂ] F) (A : F →L⋆[ℂ] F →L[ℂ] ℂ) (x y : F) :
    ⟪x, coordL Si A y⟫_ℂ = A (Si x) (Si y) := by
  change ⟪x, ContinuousLinearMap.adjoint Si (opL A (Si y))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_opL]

/-- A holomorphic family of forms gives a holomorphic family of operators. -/
theorem differentiableOn_coordL (Si : F →L[ℂ] F) {A : ℂ → F →L⋆[ℂ] F →L[ℂ] ℂ} {U : Set ℂ}
    (hA : DifferentiableOn ℂ A U) : DifferentiableOn ℂ (fun t => coordL Si (A t)) U :=
  by fun_prop

end Coord

/-- Lemma 8.1 for one state: `Q` is the energy form, `B₁ + B₂ + R` the moved form, `G` the form
of the generator, `ψ t` the moved state and `e t` the moved error. -/
theorem abstract_motions (β C₂ r₁ : ℝ) (hβ : 0 ≤ β) (hC₂ : 0 ≤ C₂) (hr : 0 < r₁) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ι : F →L[ℂ] H) (Q : F →L⋆[ℂ] F →L[ℂ] ℂ) (B₁ B₂ : ℂ → F →L⋆[ℂ] F →L[ℂ] ℂ)
      (R : F →L⋆[ℂ] F →L[ℂ] ℂ) (G : ℂ → F →L⋆[ℂ] F →L[ℂ] ℂ),
      (∀ u v, Q u v = conj (Q v u)) →
      (∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ (Q u u).re) →
      (∀ u, ‖ι u‖ ^ 2 ≤ (Q u u).re) →
      DifferentiableOn ℂ B₁ (Metric.ball 0 r₁) → DifferentiableOn ℂ B₂ (Metric.ball 0 r₁) →
      DifferentiableOn ℂ G (Metric.ball 0 r₁) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ u v, ‖B₁ t u v + B₂ t u v + R u v - Q u v‖
        ≤ 1 / 2 * Real.sqrt (Q u u).re * Real.sqrt (Q v v).re) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ u v,
        ‖G t u v‖ ≤ β * Real.sqrt (Q u u).re * Real.sqrt (Q v v).re) →
      ∀ (ψ : ℝ → F) (e : ℝ → H) (ε : ℝ),
        (∀ t : ℝ, |t| < r₁ → ∀ u, B₁ t u (ψ t) + B₂ t u (ψ t) + R u (ψ t)
          = (C₂ : ℂ) * ⟪ι u, ι (ψ t)⟫_ℂ + ⟪ι u, e t⟫_ℂ) →
        (∀ t : ℝ, |t| < r₁ → ∃ d : H, HasDerivAt (fun t => ι (ψ t)) d t ∧
          ∀ u, ⟪ι u, d⟫_ℂ = G t u (ψ t)) →
        (∀ t : ℝ, |t| < r₁ → ‖e t‖ ≤ ε) →
        ∃ Φ : ℂ → H, DifferentiableOn ℂ Φ (Metric.ball 0 r₁) ∧
          (∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖Φ t‖ ≤ C * ‖ι (ψ 0)‖) ∧
          ∀ t : ℝ, |t| < r₁ → ‖ι (ψ t) - Φ t‖ ≤ C * ε := by
  obtain ⟨C, hC, hcore⟩ := core_motions β C₂ r₁ hβ hC₂ hr
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ H _ _ _ ι Q B₁ B₂ R G hh hc hι hB₁ hB₂ hG hBQ hGQ ψ e ε heq hd he
  obtain ⟨S, hS⟩ := exists_sqrt Q hh hc
  have hQS : ∀ u, Real.sqrt (Q u u).re = ‖S u‖ := fun u => by
    have : (Q u u).re = ‖S u‖ ^ 2 := by
      rw [hS]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (S u)
    rw [this, Real.sqrt_sq (norm_nonneg _)]
  -- the coordinates `x = S u`
  obtain ⟨Si, hSi⟩ : ∃ Si : F →L[ℂ] F, Si = (S.symm : F →L[ℂ] F) := ⟨_, rfl⟩
  have hSiS : ∀ u, Si (S u) = u := fun u => by rw [hSi]; exact S.symm_apply_apply u
  have hSSi : ∀ x, S (Si x) = x := fun x => by rw [hSi]; exact S.apply_symm_apply x
  obtain ⟨ι', hι'⟩ : ∃ ι' : F →L[ℂ] H, ι' = ι ∘L Si := ⟨_, rfl⟩
  have hι'a : ∀ x, ι' x = ι (Si x) := fun x => by rw [hι']; rfl
  have hι'S : ∀ u, ι' (S u) = ι u := fun u => by rw [hι'a, hSiS]
  have hι'1 : ∀ x, ‖ι' x‖ ≤ ‖x‖ := fun x => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have h2 : (Q (Si x) (Si x)).re = ‖x‖ ^ 2 := by
      rw [hS, hSSi]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [← h2, hι'a]
    exact hι (Si x)
  obtain ⟨J, hJ⟩ : ∃ J : H →L[ℂ] F, J = ContinuousLinearMap.adjoint ι' := ⟨_, rfl⟩
  have hJin : ∀ x f, ⟪x, J f⟫_ℂ = ⟪ι' x, f⟫_ℂ := fun x f => by
    rw [hJ]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have hJ1 : ∀ f, ‖J f‖ ≤ ‖f‖ := fun f => by
    have h1 : ‖J‖ ≤ 1 := by
      rw [hJ, LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact hι'1 x
    exact (J.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℂ → F →L[ℂ] F,
      Bm = fun t => coordL Si (B₁ t) + coordL Si (B₂ t) + coordL Si R := ⟨_, rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : ℂ → F →L[ℂ] F, Gm = fun t => coordL Si (G t) := ⟨_, rfl⟩
  have hBin : ∀ t x y, ⟪x, Bm t y⟫_ℂ
      = B₁ t (Si x) (Si y) + B₂ t (Si x) (Si y) + R (Si x) (Si y) := fun t x y => by
    simp only [hBm, add_apply, inner_add_right, inner_coordL]
  have hGin : ∀ t x y, ⟪x, Gm t y⟫_ℂ = G t (Si x) (Si y) := fun t x y => by
    rw [hGm]
    exact inner_coordL _ _ _ _
  have hBd : DifferentiableOn ℂ Bm (Metric.ball 0 r₁) := by
    rw [hBm]
    exact ((differentiableOn_coordL Si hB₁).fun_add (differentiableOn_coordL Si hB₂)).add_const _
  have hGd : DifferentiableOn ℂ Gm (Metric.ball 0 r₁) := by
    rw [hGm]
    exact differentiableOn_coordL Si hG
  have hnear : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ y, ‖Bm t y - y‖ ≤ 1 / 2 * ‖y‖ := by
    intro t ht y
    have := norm_sub_le_of_form (Bm t - 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun x y => by
      have h1 := hBQ t ht (Si x) (Si y)
      rw [hQS, hQS, hSSi, hSSi, ← hBin, hS, hSSi, hSSi] at h1
      rwa [sub_apply, one_apply_eq_self, inner_sub_right]) y
    rwa [sub_apply, one_apply_eq_self] at this
  have hGn : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ y, ‖Gm t y‖ ≤ β * ‖y‖ := by
    intro t ht y
    refine norm_sub_le_of_form (Gm t) hβ (fun x y => ?_) y
    have h1 := hGQ t ht (Si x) (Si y)
    rw [hQS, hQS, hSSi, hSSi] at h1
    rwa [hGin]
  obtain ⟨x, hx⟩ : ∃ x : ℝ → F, x = fun t => S (ψ t) := ⟨_, rfl⟩
  have hιx : ∀ t, ι' (x t) = ι (ψ t) := fun t => by rw [hx]; exact hι'S _
  have h := hcore F H ι' J hι'1 hJ1 Bm Gm hBd hGd hnear hGn x (fun t => J (ι (ψ t))) e ε
    (fun t => by rw [hιx]) (fun t ht => ?_) (fun t ht => ?_) he
  · simpa only [hιx] using h
  · refine ext_inner_left ℂ fun z => ?_
    have h1 : x t = S (ψ t) := by rw [hx]
    rw [h1, hBin, hSiS, heq t ht, inner_add_right, inner_smul_right, hJin, hJin, hι'a]
  · obtain ⟨d, hdd, hdG⟩ := hd t ht
    have h1 : HasDerivAt (fun t => J (ι (ψ t))) (J d) t :=
      (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdd
    have h2 : J d = Gm t (x t) := by
      refine ext_inner_left ℂ fun z => ?_
      have h3 : x t = S (ψ t) := by rw [hx]
      rw [hJin, hι'a, hdG, h3, hGin, hSiS]
    exact h2 ▸ h1

end Results.Wall.Motions

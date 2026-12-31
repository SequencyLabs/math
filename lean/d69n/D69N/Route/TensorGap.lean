/-
D69N formalization, the route to `WitnessHartree`: node F6, gap of a tensor sum.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.TensorGapAux

/-!
# Node F6: gap of a tensor sum

* `claim_one`: `e₁ + e₂ + g₁ (1 - P₁) + g₂ (1 - P₂) ≤ V₁ + V₂` on `H¹` of all variables: the
  fibre inequality of `TensorGapAux.lean` holds for test functions, and both sides are continuous
  on `H¹` (F3), in which test functions are dense.
* `claim_two`: `‖P₁f‖² + ‖P₂f‖² ≤ ‖f‖² + |⟨u₁ ⊗ u₂, f⟩|²`.
* `F6_TensorGap_holds`: the node.  `Fin.append x y` is `join finSumFinEquiv x y`
  (`join_finSumFinEquiv`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal

namespace D69N

variable {m k n : ℕ}

theorem integrable_labPot_sq (C : Fin m → Finset E3) (R : Finset (Fin m × Fin m)) (c : ℝ)
    (ι : Fin m → Fin n) (f : H1Fun n) :
    Integrable fun x : Pos n => labPot C R c (fun i => x (ι i)) * ‖f.ψ x‖ ^ 2 := by
  refine (integrable_labPot_comp C R c ι f f).re.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.conj_mul']
  norm_cast

/-! ## Density: from test functions to all of `H¹` -/

theorem claim_one (e : Fin m ⊕ Fin k ≃ Fin n) {u₁ : H1Fun m} {u₂ : H1Fun k}
    (hu₁ : u₁.nSq = 1) (hu₂ : u₂.nSq = 1) {e₁ e₂ g₁ g₂ : ℝ}
    (C₁ : Fin m → Finset E3) (R₁ : Finset (Fin m × Fin m)) (c₁ : ℝ)
    (C₂ : Fin k → Finset E3) (R₂ : Finset (Fin k × Fin k)) (c₂ : ℝ)
    (hyp₁ : ∀ f : H1Fun m, e₁ * f.nSq + g₁ * (f.nSq - ‖u₁.ovl f‖ ^ 2) ≤ sform (labPot C₁ R₁ c₁) f)
    (hyp₂ : ∀ f : H1Fun k, e₂ * f.nSq + g₂ * (f.nSq - ‖u₂.ovl f‖ ^ 2) ≤ sform (labPot C₂ R₂ c₂) f)
    (C : Fin n → Finset E3) (R : Finset (Fin n × Fin n)) (c : ℝ)
    (hC : ∀ x, labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x) = labPot C R c x)
    (f : H1Fun n) :
    (e₁ + e₂) * f.nSq
      + g₁ * (f.nSq - ∫ z, ‖pin e u₁.ψ f.ψ z‖ ^ 2)
      + g₂ * (f.nSq - ∫ x, ‖pin (swapB e) u₂.ψ f.ψ x‖ ^ 2)
      ≤ sform (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) f := by
  have hu₁1 : ∫ y, ‖u₁.ψ y‖ ^ 2 = 1 := hu₁
  have hu₂1 : ∫ y, ‖u₂.ψ y‖ ^ 2 = 1 := hu₂
  obtain ⟨-, -, -, hdense, -, hform⟩ := F3_ScalarSpace_holds n
  obtain ⟨a, -, -, -, hdiag⟩ := hform C R c
  set A₁ := ContinuousLinearMap.adjoint (Bt e u₁.ψ_memLp hu₁1).toContinuousLinearMap with hA₁
  set A₂ := ContinuousLinearMap.adjoint (Bt (swapB e) u₂.ψ_memLp hu₂1).toContinuousLinearMap
    with hA₂
  let L : ScalarSpace n → ℝ := fun s => (e₁ + e₂) * ‖scalarIncl n s‖ ^ 2
    + g₁ * (‖scalarIncl n s‖ ^ 2 - ‖A₁ (scalarIncl n s)‖ ^ 2)
    + g₂ * (‖scalarIncl n s‖ ^ 2 - ‖A₂ (scalarIncl n s)‖ ^ 2)
  let Rr : ScalarSpace n → ℝ := fun s => (a s s).re
  have hLc : Continuous L := by
    have h0 : Continuous fun s : ScalarSpace n => scalarIncl n s := (scalarIncl n).continuous
    have h1 : Continuous fun s : ScalarSpace n => ‖scalarIncl n s‖ ^ 2 := h0.norm.pow 2
    have h2 : Continuous fun s : ScalarSpace n => ‖A₁ (scalarIncl n s)‖ ^ 2 :=
      (A₁.continuous.comp h0).norm.pow 2
    have h3 : Continuous fun s : ScalarSpace n => ‖A₂ (scalarIncl n s)‖ ^ 2 :=
      (A₂.continuous.comp h0).norm.pow 2
    exact (((continuous_const.mul h1).add (continuous_const.mul (h1.sub h2))).add
      (continuous_const.mul (h1.sub h3)))
  have hRc : Continuous Rr :=
    Complex.continuous_re.comp (a.continuous.clm_apply continuous_id)
  have hL_eq : ∀ f : H1Fun n, L f.toS = (e₁ + e₂) * f.nSq
      + g₁ * (f.nSq - ∫ z, ‖pin e u₁.ψ f.ψ z‖ ^ 2)
      + g₂ * (f.nSq - ∫ x, ‖pin (swapB e) u₂.ψ f.ψ x‖ ^ 2) := by
    intro f
    simp only [L, ScalarSpace.incl_toS, hA₁, hA₂]
    rw [norm_toLp_sq, norm_sq_adjoint_Bt e u₁.ψ_memLp hu₁1 f.ψ_memLp,
      norm_sq_adjoint_Bt (swapB e) u₂.ψ_memLp hu₂1 f.ψ_memLp]
    rfl
  have hVt : (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x))
      = labPot C R c := funext hC
  have hR_eq : ∀ f : H1Fun n, Rr f.toS
      = sform (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) f := by
    intro f
    rw [hVt]
    simp only [Rr, hdiag f]
    exact Complex.ofReal_re _
  have hmain : ∀ s : ScalarSpace n, L s ≤ Rr s := by
    have hsub : {s : ScalarSpace n | ∃ f : H1Fun n, IsTestFunction f.ψ ∧
        (∀ j a, f.grad j a = partialDeriv f.ψ j a) ∧ f.toS = s} ⊆ {s | L s ≤ Rr s} := by
      rintro s ⟨φ, hφ, hg, rfl⟩
      show L φ.toS ≤ Rr φ.toS
      rw [hL_eq, hR_eq]
      have hV1 : Integrable fun x => labPot C₁ R₁ c₁ (resL e x) * ‖φ.ψ x‖ ^ 2 :=
        integrable_labPot_sq C₁ R₁ c₁ (fun i => e (Sum.inl i)) φ
      have hV2 : Integrable fun x => labPot C₂ R₂ c₂ (resR e x) * ‖φ.ψ x‖ ^ 2 :=
        integrable_labPot_sq C₂ R₂ c₂ (fun i => e (Sum.inr i)) φ
      have F1 := fiber_test e hu₁ hyp₁ hφ hV1
      have F2 := fiber_test (swapB e) hu₂ hyp₂ hφ hV2
      have hs : ∀ j, swapB e (Sum.inl j) = e (Sum.inr j) := fun _ => rfl
      have hr : ∀ x, resL (swapB e) x = resR e x := fun _ => rfl
      simp only [hs, hr] at F2
      have hsplit : ∑ j : Fin n, ∑ b : Fin 3, ∫ x, ‖φ.grad j b x‖ ^ 2
          = (∑ j : Fin m, ∑ b : Fin 3, ∫ x, ‖partialDeriv φ.ψ (e (Sum.inl j)) b x‖ ^ 2)
            + ∑ j : Fin k, ∑ b : Fin 3, ∫ x, ‖partialDeriv φ.ψ (e (Sum.inr j)) b x‖ ^ 2 := by
        simp only [hg]
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hint : ∫ x, (labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) * ‖φ.ψ x‖ ^ 2
          = (∫ x, labPot C₁ R₁ c₁ (resL e x) * ‖φ.ψ x‖ ^ 2)
            + ∫ x, labPot C₂ R₂ c₂ (resR e x) * ‖φ.ψ x‖ ^ 2 := by
        rw [← integral_add hV1 hV2]
        simp only [add_mul]
      have hsf : sform (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) φ
          = 1 / 2 * (∑ j : Fin n, ∑ b : Fin 3, ∫ x, ‖φ.grad j b x‖ ^ 2)
            + ∫ x, (labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) * ‖φ.ψ x‖ ^ 2 :=
        rfl
      rw [hsf, hint, hsplit]
      have hn : φ.nSq = ∫ x, ‖φ.ψ x‖ ^ 2 := rfl
      rw [hn]
      change _ ≤ _ at F1 F2
      linarith
    intro s
    exact closure_minimal hsub (isClosed_le hLc hRc) (hdense s)
  have h := hmain f.toS
  rwa [hL_eq, hR_eq] at h


/-! ## The two projections and their product -/

theorem claim_two (e : Fin m ⊕ Fin k ≃ Fin n) {u₁ : H1Fun m} {u₂ : H1Fun k}
    (hu₁ : u₁.nSq = 1) (hu₂ : u₂.nSq = 1) (f : H1Fun n) :
    (∫ z, ‖pin e u₁.ψ f.ψ z‖ ^ 2) + (∫ x, ‖pin (swapB e) u₂.ψ f.ψ x‖ ^ 2)
        ≤ f.nSq + ‖∫ x, conj (tens e u₁.ψ u₂.ψ x) * f.ψ x‖ ^ 2 ∧
      (∫ z, ‖pin e u₁.ψ f.ψ z‖ ^ 2) ≤ f.nSq ∧ (∫ x, ‖pin (swapB e) u₂.ψ f.ψ x‖ ^ 2) ≤ f.nSq := by
  have hu₁1 : ∫ y, ‖u₁.ψ y‖ ^ 2 = 1 := hu₁
  have hu₂1 : ∫ y, ‖u₂.ψ y‖ ^ 2 = 1 := hu₂
  have h := tensor_proj_ineq e u₁.ψ_memLp hu₁1 u₂.ψ_memLp hu₂1 (f.ψ_memLp.toLp f.ψ)
  rw [norm_sq_adjoint_Bt e u₁.ψ_memLp hu₁1 f.ψ_memLp,
    norm_sq_adjoint_Bt (swapB e) u₂.ψ_memLp hu₂1 f.ψ_memLp, norm_toLp_sq] at h
  have hinner : inner ℂ (Bt e u₁.ψ_memLp hu₁1 (u₂.ψ_memLp.toLp u₂.ψ)) (f.ψ_memLp.toLp f.ψ)
      = ∫ x, conj (tens e u₁.ψ u₂.ψ x) * f.ψ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_Bt e u₁.ψ_memLp hu₁1 (u₂.ψ_memLp.toLp u₂.ψ),
      (qmp_resR e).ae u₂.ψ_memLp.coeFn_toLp, f.ψ_memLp.coeFn_toLp] with x h1 h2 h3
    rw [RCLike.inner_apply', h1, h3]
    simp only [tens, h2]
  rw [hinner] at h
  refine ⟨h, ?_, ?_⟩
  · have h1 := norm_adjoint_apply_le (Bt e u₁.ψ_memLp hu₁1) (f.ψ_memLp.toLp f.ψ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [norm_sq_adjoint_Bt e u₁.ψ_memLp hu₁1 f.ψ_memLp, norm_toLp_sq] at h2
  · have h1 := norm_adjoint_apply_le (Bt (swapB e) u₂.ψ_memLp hu₂1) (f.ψ_memLp.toLp f.ψ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [norm_sq_adjoint_Bt (swapB e) u₂.ψ_memLp hu₂1 f.ψ_memLp, norm_toLp_sq] at h2

/-- **F6, gap of a tensor sum.**  For labelled Coulomb potentials `V₁`, `V₂` and unit vectors
`u₁`, `u₂`: if `V₁ ≥ e₁ + g₁ (1 - |u₁⟩⟨u₁|)` and `V₂ ≥ e₂ + g₂ (1 - |u₂⟩⟨u₂|)` as forms (kinetic
energy included), then on `H¹` of all variables
`V₁ + V₂ ≥ e₁ + e₂ + g₁ (1 - P₁) + g₂ (1 - P₂)`, and
`V₁ + V₂ ≥ e₁ + e₂ + min(g₁, g₂) (1 - |u₁ ⊗ u₂⟩⟨u₁ ⊗ u₂|)`.
The proof integrates the hypotheses over the fibres of a test function, extends by density of test
functions, and, for the second inequality, uses that `P₁` and `P₂` are commuting orthogonal
projections. -/
theorem F6_TensorGap_holds : F6_TensorGap := by
  intro N₁ N₂ V₁ V₂ u₁ u₂ e₁ e₂ g₁ g₂ hV₁ hV₂ hg₁ hg₂ hu₁ hu₂ hyp₁ hyp₂ f
  obtain ⟨C₁, R₁, c₁, rfl⟩ := hV₁
  obtain ⟨C₂, R₂, c₂, rfl⟩ := hV₂
  have hC : ∀ x : Pos (N₁ + N₂),
      labPot C₁ R₁ c₁ (resL finSumFinEquiv x) + labPot C₂ R₂ c₂ (resR finSumFinEquiv x)
        = labPot (Fin.append C₁ C₂)
          (R₁.image (Prod.map (Fin.castAdd N₂) (Fin.castAdd N₂))
            ∪ R₂.image (Prod.map (Fin.natAdd N₁) (Fin.natAdd N₁))) (c₁ + c₂) x :=
    fun x => (labPot_append C₁ R₁ c₁ C₂ R₂ c₂ x).symm
  have h1 := claim_one finSumFinEquiv hu₁ hu₂ C₁ R₁ c₁ C₂ R₂ c₂ hyp₁ hyp₂ _ _ _ hC f
  obtain ⟨h2, h3, h4⟩ := claim_two finSumFinEquiv hu₁ hu₂ f
  have hA₁ : ∫ y : Pos N₂, ‖∫ x : Pos N₁, conj (u₁.ψ x) * f.ψ (Fin.append x y)‖ ^ 2
      = ∫ z, ‖pin finSumFinEquiv u₁.ψ f.ψ z‖ ^ 2 := by
    simp only [pin, join_finSumFinEquiv]
  have hA₂ : ∫ x : Pos N₁, ‖∫ y : Pos N₂, conj (u₂.ψ y) * f.ψ (Fin.append x y)‖ ^ 2
      = ∫ x, ‖pin (swapB finSumFinEquiv) u₂.ψ f.ψ x‖ ^ 2 := by
    simp only [pin, join_swapB, join_finSumFinEquiv]
  have hB : ∫ x : Pos N₁, ∫ y : Pos N₂, conj (u₁.ψ x * u₂.ψ y) * f.ψ (Fin.append x y)
      = ∫ x, conj (tens finSumFinEquiv u₁.ψ u₂.ψ x) * f.ψ x := by
    have hG : Integrable fun x => conj (tens finSumFinEquiv u₁.ψ u₂.ψ x) * f.ψ x :=
      integrable_conj_mul (memLp_tens _ u₁.ψ_memLp u₂.ψ_memLp) f.ψ_memLp
    rw [integral_join_prod finSumFinEquiv, integral_prod _ ((integrable_join_iff _).2 hG)]
    simp only [tens_join]
    simp only [join_finSumFinEquiv]
  rw [hA₁, hA₂, hB]
  refine ⟨h1, ?_⟩
  have hm1 : min g₁ g₂ ≤ g₁ := min_le_left _ _
  have hm2 : min g₁ g₂ ≤ g₂ := min_le_right _ _
  have hm0 : 0 ≤ min g₁ g₂ := le_min hg₁ hg₂
  have k1 := mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 h3)
  have k2 := mul_nonneg (sub_nonneg.2 hm2) (sub_nonneg.2 h4)
  have k3 := mul_nonneg hm0 (sub_nonneg.2 h2)
  have hh1 : (fun x : Pos (N₁ + N₂) => labPot C₁ R₁ c₁ (resL finSumFinEquiv x)
      + labPot C₂ R₂ c₂ (resR finSumFinEquiv x))
      = fun x => labPot C₁ R₁ c₁ (fun i => x (Fin.castAdd N₂ i))
        + labPot C₂ R₂ c₂ fun i => x (Fin.natAdd N₁ i) := rfl
  rw [hh1] at h1
  nlinarith

end D69N

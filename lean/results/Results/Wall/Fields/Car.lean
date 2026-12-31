import Results.Wall.Fields.Ferm

/-! Package A1: smeared operators, the explicit creation operator, and the anticommutation
relations in pointwise form. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Results.Wall.FieldsAux

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-- The field as a function. -/
theorem coeFn_field (ψ : Ferm μ (n + 1)) : ffield ψ =ᵐ[μ] fieldFun ψ :=
  (memLp_fieldFun ψ).coeFn_toLp

/-- The defining property of the ffield, for any representative of `ψ`. -/
theorem ae_field {ψ : Ferm μ (n + 1)} {F : (Fin (n + 1) → X) → ℂ} (h : ψ =ᵐ[pw μ (n + 1)] F) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂pw μ n, (ffield ψ x : Lp ℂ 2 (pw μ n)) y = rt n * F (pcons (x, y)) := by
  filter_upwards [coeFn_field ψ, ae_fieldFun ψ, ae_cons (n := n) ((coeFn_eq_rep ψ).symm.trans h)]
    with x h1 h2 h3
  rw [h1]
  filter_upwards [h2, h3] with y h2 h3
  rw [h2, h3]

/-- The field is `√(n+1)` times an isometry. -/
theorem norm_field (ψ : Ferm μ (n + 1)) : ‖ffield ψ‖ = Real.sqrt (n + 1) * ‖ψ‖ :=
  norm_fieldAux ψ

section Ket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `h ↦ f ⊗ h`. -/
def fket (f : Lp ℂ 2 μ) : H →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun h => (ContinuousLinearMap.toSpanSingleton ℂ h).compLp f
      map_add' := fun h k => by
        refine Lp.ext ?_
        filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (h + k)).coeFn_compLp f,
          (ContinuousLinearMap.toSpanSingleton ℂ h).coeFn_compLp f,
          (ContinuousLinearMap.toSpanSingleton ℂ k).coeFn_compLp f,
          Lp.coeFn_add ((ContinuousLinearMap.toSpanSingleton ℂ h).compLp f)
            ((ContinuousLinearMap.toSpanSingleton ℂ k).compLp f)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]; simp
      map_smul' := fun c h => by
        refine Lp.ext ?_
        filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (c • h)).coeFn_compLp f,
          (ContinuousLinearMap.toSpanSingleton ℂ h).coeFn_compLp f,
          Lp.coeFn_smul c ((ContinuousLinearMap.toSpanSingleton ℂ h).compLp f)] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]; simp [smul_comm c] }
    ‖f‖ fun h => by
      refine ((ContinuousLinearMap.toSpanSingleton ℂ h).norm_compLp_le f).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm]

/-- `f ⊗ h` as a function. -/
theorem coeFn_ket (f : Lp ℂ 2 μ) (h : H) : fket f h =ᵐ[μ] fun x => f x • h := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ h).coeFn_compLp f] with x hx
  exact hx.trans (by simp)

end Ket

/-- `a*(f)`: creation of a particle in the state `f`. -/
def fcre (f : Lp ℂ 2 μ) : Ferm μ n →L[ℂ] Ferm μ (n + 1) :=
  (ContinuousLinearMap.adjoint ffield) ∘L fket f

/-- `a(f)`: annihilation, antilinear in `f`. -/
def fann (f : Lp ℂ 2 μ) : Ferm μ (n + 1) →L[ℂ] Ferm μ n :=
  (ContinuousLinearMap.adjoint (fket f)) ∘L ffield

/-- The adjoint of the annihilator is the creator. -/
theorem adjoint_ann (f : Lp ℂ 2 μ) :
    ContinuousLinearMap.adjoint (fann (n := n) f) = fcre f := by
  rw [fann, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, fcre]

/-- The creator is adjoint to the annihilator. -/
theorem inner_cre (f : Lp ℂ 2 μ) (ψ : Ferm μ (n + 1)) (φ : Ferm μ n) :
    inner ℂ ψ (fcre f φ) = inner ℂ (fann f ψ) φ := by
  rw [← adjoint_ann, ContinuousLinearMap.adjoint_inner_right]

/-! ### The explicit formula -/

/-- `(n+1)^{-1/2} Σ_p ± g(x_p) F(x without x_p)`. -/
def creFun (g : X → ℂ) (F : (Fin n → X) → ℂ) (x : Fin (n + 1) → X) : ℂ :=
  (rt n)⁻¹ * ∑ p : Fin (n + 1), sg (Equiv.swap 0 p) *
    (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))

/-- The explicit product is antisymmetric. -/
theorem anti_creFun (g : X → ℂ) {F : (Fin n → X) → ℂ} (hF : Anti F) : Anti (creFun g F) := by
  -- the sum over `p` is the full antisymmetrization of `g ⊗ F`
  have key : ∀ x : Fin (n + 1) → X, ∑ π : Equiv.Perm (Fin (n + 1)),
      sg π * (g (x (π 0)) * F (Fin.tail (x ∘ π)))
      = (n.factorial : ℂ) * ∑ p : Fin (n + 1), sg (Equiv.swap 0 p) *
        (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p))) := fun x => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : ∀ e : Equiv.Perm (Fin n), sg (Equiv.Perm.decomposeFin.symm (p, e)) *
        (g (x (Equiv.Perm.decomposeFin.symm (p, e) 0)) *
          F (Fin.tail (x ∘ Equiv.Perm.decomposeFin.symm (p, e))))
        = sg (Equiv.swap 0 p) * (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p))) := fun e => by
      have e1 : Fin.tail (x ∘ Equiv.Perm.decomposeFin.symm (p, e))
          = Fin.tail (x ∘ Equiv.swap 0 p) ∘ e := by
        funext i
        simp [Fin.tail, Equiv.Perm.decomposeFin_symm_apply_succ]
      have e2 : sg (Equiv.Perm.decomposeFin.symm (p, e)) = sg (Equiv.swap 0 p) * sg e := by
        rw [sg, Equiv.Perm.decomposeFin.symm_sign, sg, Equiv.Perm.sign_swap', sg]
        by_cases hp : p = 0
        · simp [hp]
        · simp [hp, Ne.symm hp]
      rw [e1, e2, hF, Equiv.Perm.decomposeFin_symm_apply_zero]
      linear_combination (sg (Equiv.swap 0 p) * g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p))) *
        sg_mul_self e
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have key' : ∀ x, creFun g F x = (rt n)⁻¹ * ((n.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (n + 1)), sg π * (g (x (π 0)) * F (Fin.tail (x ∘ π)))) := fun x => by
    rw [key, inv_mul_cancel_left₀ hn, creFun]
  intro σ x
  rw [key', key', mul_left_comm (sg σ), mul_left_comm (sg σ)]
  congr 2
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  refine Finset.sum_congr rfl fun π _ => ?_
  have e : (x ∘ σ) ∘ (Equiv.mulLeft σ⁻¹ π) = x ∘ π := by funext i; simp
  have e2 : sg (σ⁻¹ * π) = sg σ * sg π := by simp [sg]
  have e3 : (x ∘ σ) (Equiv.mulLeft σ⁻¹ π 0) = x (π 0) := by simp
  rw [e, e3, Equiv.coe_mulLeft, e2, mul_assoc]

/-- A tensor product is square integrable. -/
theorem memLp_tensor {g : X → ℂ} (hg : MemLp g 2 μ) {F : (Fin n → X) → ℂ}
    (hF : MemLp F 2 (pw μ n)) :
    MemLp (fun x : Fin (n + 1) → X => g (x 0) * F (Fin.tail x)) 2 (pw μ (n + 1)) := by
  have h : MemLp (fun p : X × (Fin n → X) => g p.1 * F p.2) 2 (μ.prod (pw μ n)) := by
    have hm : AEStronglyMeasurable (fun p : X × (Fin n → X) => g p.1 * F p.2)
        (μ.prod (pw μ n)) := hg.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq_norm hm]
    have := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).mul_prod
      ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF)
    simpa only [norm_mul, mul_pow] using this
  have e := h.comp_measurePreserving
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
  exact e

/-- The explicit product is square integrable. -/
theorem memLp_creFun {g : X → ℂ} (hg : MemLp g 2 μ) {F : (Fin n → X) → ℂ}
    (hF : MemLp F 2 (pw μ n)) : MemLp (creFun g F) 2 (pw μ (n + 1)) := by
  have h : ∀ p : Fin (n + 1), MemLp (fun x : Fin (n + 1) → X => sg (Equiv.swap 0 p) *
      (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))) 2 (pw μ (n + 1)) := fun p => by
    have h := (memLp_tensor hg hF).comp_measurePreserving (mp_perm μ (Equiv.swap 0 p))
    have h' : MemLp (fun x : Fin (n + 1) → X => g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p))) 2
      (pw μ (n + 1)) := by simpa [Function.comp_def] using h
    exact h'.const_mul _
  have h2 : MemLp (fun x : Fin (n + 1) → X => ∑ p, sg (Equiv.swap 0 p) *
      (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))) 2 (pw μ (n + 1)) :=
    memLp_finsetSum _ fun p _ => h p
  exact h2.const_mul _

/-- The inner product of the sector as an integral. -/
theorem inner_ferm (ψ φ : Ferm μ n) :
    inner ℂ ψ φ = ∫ x, starRingEnd ℂ ((ψ : Lp ℂ 2 (pw μ n)) x) * (φ : Lp ℂ 2 (pw μ n)) x
      ∂pw μ n := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-- `a*(g)` is given by the explicit antisymmetrized product. -/
theorem cre_mkF (g : Lp ℂ 2 μ) {F : (Fin n → X) → ℂ} (hF : MemLp F 2 (pw μ n)) (ha : Anti F) :
    fcre g (mkF F hF ha) =
      mkF (creFun g F) (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha) := by
  refine ext_inner_left ℂ fun ψ => ?_
  have hψ := memLp_rep ψ
  have hT := memLp_tensor (Lp.memLp g) hF
  have hint : ∀ p : Fin (n + 1), Integrable (fun x : Fin (n + 1) → X =>
      starRingEnd ℂ (rep ψ x) * (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))) (pw μ (n + 1)) :=
    fun p => by
      have h := hT.comp_measurePreserving (mp_perm μ (Equiv.swap 0 p))
      have h' : MemLp (fun x : Fin (n + 1) → X => g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p))) 2
        (pw μ (n + 1)) := by simpa [Function.comp_def] using h
      exact hψ.star.integrable_mul h'
  -- right side
  have R : inner ℂ ψ (mkF (creFun g F) (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha))
      = rt n * ∫ x, starRingEnd ℂ (rep ψ x) * (g (x 0) * F (Fin.tail x)) ∂pw μ (n + 1) := by
    rw [inner_ferm]
    have e1 : ∀ᵐ x ∂pw μ (n + 1), starRingEnd ℂ ((ψ : Lp ℂ 2 (pw μ (n + 1))) x) *
        ((mkF (creFun g F) (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha) :
          Ferm μ (n + 1)) : Lp ℂ 2 (pw μ (n + 1))) x
        = (rt n)⁻¹ * ∑ p : Fin (n + 1), sg (Equiv.swap 0 p) *
          (starRingEnd ℂ (rep ψ x) * (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))) := by
      filter_upwards [coeFn_eq_rep ψ, coeFn_mkF (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha)]
        with x h1 h2
      rw [h1, h2, creFun, mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [integral_congr_ae e1, integral_const_mul,
      integral_finsetSum _ fun p _ => (hint p).const_mul _]
    have e2 : ∀ p : Fin (n + 1), ∫ x, sg (Equiv.swap 0 p) *
        (starRingEnd ℂ (rep ψ x) * (g (x p) * F (Fin.tail (x ∘ Equiv.swap 0 p)))) ∂pw μ (n + 1)
        = ∫ x, starRingEnd ℂ (rep ψ x) * (g (x 0) * F (Fin.tail x)) ∂pw μ (n + 1) := fun p => by
      have hp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => X)
        (Equiv.swap 0 p)).symm (pw μ (n + 1)) (pw μ (n + 1)) :=
          (measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => μ) (Equiv.swap 0 p)).symm
      rw [← hp.integral_comp' (fun x => starRingEnd ℂ (rep ψ x) * (g (x 0) * F (Fin.tail x)))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show _ = starRingEnd ℂ (rep ψ (x ∘ Equiv.swap 0 p)) *
        (g ((x ∘ Equiv.swap 0 p) 0) * F (Fin.tail (x ∘ Equiv.swap 0 p)))
      rw [anti_rep ψ _ _, map_mul, star_sg]
      simp [mul_assoc]
    rw [Finset.sum_congr rfl fun p _ => e2 p, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have h := rt_mul_self n
    have h0 := rt_ne_zero n
    field_simp
    push_cast
    linear_combination -h
  rw [R]
  -- left side
  rw [fcre, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hi := hint 0
  have h1 := mp_cons (μ := μ) (n := n)
  have h2 : ∫ x, starRingEnd ℂ (rep ψ x) * (g (x 0) * F (Fin.tail x)) ∂pw μ (n + 1)
      = ∫ x, ∫ y, starRingEnd ℂ (rep ψ (pcons (x, y))) * (g x * F y) ∂pw μ n ∂μ := by
    have h3 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm).integral_comp'
      (fun x => starRingEnd ℂ (rep ψ x) * (g (x 0) * F (Fin.tail x)))
    have h4 : ∀ p : X × (Fin n → X),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p = pcons p :=
      fun p => Fin.insertNth_zero' p.1 p.2
    simp only [h4] at h3
    rw [← h3]
    refine integral_prod _ ?_
    have h5 := h1.integrable_comp_of_integrable hi
    simpa [pcons, Function.comp_def] using h5
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_field (coeFn_eq_rep ψ), coeFn_ket g (mkF F hF ha)] with x h3 h4
  rw [h4, inner_smul_right, inner_ferm, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h3, coeFn_mkF hF ha] with y h5 h6
  rw [h5, h6, map_mul, star_rt]
  ring

/-! ### Anticommutation relations -/

/-- The remaining particles after a transposition (first form). -/
theorem tail_swap (x : X) (y : Fin (n + 1) → X) (p : Fin (n + 1)) :
    pcons (x, Fin.tail (y ∘ Equiv.swap 0 p)) = Function.update y p x ∘ Equiv.swap 0 p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pcons]
  · simp only [pcons, Fin.cons_succ, Fin.tail, Function.comp_apply]
    rw [Function.update_of_ne]
    intro h
    have := (Equiv.swap (0 : Fin (n + 1)) p).injective (h.trans (Equiv.swap_apply_left 0 p).symm)
    exact Fin.succ_ne_zero _ this

/-- The remaining particles after a transposition (second form). -/
theorem tail_cons_swap (x : X) (y : Fin n → X) (i : Fin n) :
    Fin.tail (pcons (x, y) ∘ Equiv.swap 0 i.succ) = Function.update y i x := by
  funext j
  by_cases h : j = i
  · subst h; simp [Fin.tail, pcons]
  · simp [Fin.tail, pcons, Function.update_of_ne h,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) fun e => h (Fin.succ_injective _ e)]

/-- **Pull-through.** `a(x)a*(g)φ = g(x)φ − a*(g)a(x)φ` for almost every `x`. -/
theorem field_cre (g : Lp ℂ 2 μ) (φ : Ferm μ (n + 1)) :
    ∀ᵐ x ∂μ, ffield (fcre g φ) x = g x • φ - fcre g (ffield φ x) := by
  have hF := memLp_rep φ
  have ha := anti_rep φ
  have e0 : φ = mkF (rep φ) hF ha := Subtype.ext (Lp.ext
    ((coeFn_eq_rep φ).trans (coeFn_mkF hF ha).symm))
  have h1 : fcre g φ =ᵐ[pw μ (n + 2)] creFun g (rep φ) := by
    have : fcre g φ = mkF (creFun g (rep φ)) (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha) := by
      conv_lhs => rw [e0]
      exact cre_mkF g hF ha
    rw [this]
    exact coeFn_mkF _ _
  filter_upwards [ae_field h1, ae_field (coeFn_eq_rep φ), ae_memLp_sect (MemLp.pcons hF)]
    with x h2 h3 h4
  have h4' : MemLp (fun y => rt n * rep φ (pcons (x, y))) 2 (pw μ n) := h4.const_mul _
  have ha' : Anti fun y : Fin n → X => rt n * rep φ (pcons (x, y)) := fun π y => by
    have := ha.pcons x π y
    show rt n * rep φ (pcons (x, y ∘ π)) = sg π * (rt n * rep φ (pcons (x, y)))
    rw [show rep φ (pcons (x, y ∘ π)) = sg π * rep φ (pcons (x, y)) from this]; ring
  have e1 : ffield φ x = mkF _ h4' ha' := Subtype.ext (Lp.ext (by
    filter_upwards [h3, coeFn_mkF h4' ha'] with y a b
    rw [a, b]))
  rw [e1, cre_mkF]
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h2, coeFn_mkF (memLp_creFun (Lp.memLp g) h4') (anti_creFun g ha'),
    Lp.coeFn_sub ((g x • φ : Ferm μ (n + 1)) : Lp ℂ 2 (pw μ (n + 1)))
      (mkF _ (memLp_creFun (Lp.memLp g) h4') (anti_creFun g ha') : Ferm μ (n + 1)),
    ae_smul (c := g x) (coeFn_eq_rep φ)] with y h5 h6 h7 h8
  rw [h5, Submodule.coe_sub, h7, Pi.sub_apply, h6, Submodule.coe_smul, h8, creFun, creFun,
    mul_inv_cancel_left₀ (rt_ne_zero _), Fin.sum_univ_succ, sub_eq_add_neg]
  congr 1
  · simp [sg, pcons]
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tail_cons_swap, tail_swap, ha, sg, Equiv.Perm.sign_swap (Fin.succ_ne_zero p).symm]
    have h9 := sg_mul_self (Equiv.swap (0 : Fin (n + 1)) p)
    have h0 := rt_ne_zero n
    have h10 : (pcons (x, y) : Fin (n + 2) → X) p.succ = y p := by simp [pcons]
    rw [h10]
    field_simp
    push_cast
    linear_combination (g (y p) * rep φ (Function.update y p x)) * h9

/-- Pull-through on the vacuum sector. -/
theorem field_cre_zero (g : Lp ℂ 2 μ) (φ : Ferm μ 0) :
    ∀ᵐ x ∂μ, ffield (fcre g φ) x = g x • φ := by
  have hF := memLp_rep φ
  have ha := anti_rep φ
  have e0 : φ = mkF (rep φ) hF ha := Subtype.ext (Lp.ext
    ((coeFn_eq_rep φ).trans (coeFn_mkF hF ha).symm))
  have h1 : fcre g φ =ᵐ[pw μ 1] creFun g (rep φ) := by
    have : fcre g φ = mkF (creFun g (rep φ)) (memLp_creFun (Lp.memLp g) hF) (anti_creFun g ha) := by
      conv_lhs => rw [e0]
      exact cre_mkF g hF ha
    rw [this]
    exact coeFn_mkF _ _
  filter_upwards [ae_field h1] with x h2
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h2, ae_smul (c := g x) (coeFn_eq_rep φ)] with y h5 h8
  rw [h5, Submodule.coe_smul, h8, creFun, mul_inv_cancel_left₀ (rt_ne_zero _)]
  simp [sg, pcons]

end Results.Wall.FieldsAux

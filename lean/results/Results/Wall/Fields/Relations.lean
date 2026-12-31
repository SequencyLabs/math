import Results.Wall.Fields.Car

/-! Package A1: the anticommutation relations for the smeared operators. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Results.Wall.FieldsAux

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} [SigmaFinite μ] {n : ℕ}

section Bra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The inner product with a tensor product. -/
theorem inner_ket (f : Lp ℂ 2 μ) (h : H) (Φ : Lp H 2 μ) :
    inner ℂ (fket f h) Φ = ∫ x, starRingEnd ℂ (f x) * inner ℂ h (Φ x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ket f h] with x hx
  rw [hx, inner_smul_left]

/-- Contracting a tensor product. -/
theorem bra_ket (f g : Lp ℂ 2 μ) (h : H) :
    ContinuousLinearMap.adjoint (fket f) (fket g h) = (inner ℂ f g : ℂ) • h := by
  refine ext_inner_left ℂ fun k => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_ket, inner_smul_right, L2.inner_def,
    ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ket g h] with x hx
  rw [hx, inner_smul_right]
  simp only [RCLike.inner_apply]
  ring

/-- `⟨f|` commutes with operators that act on the values only. -/
theorem bra_compLp (f : Lp ℂ 2 μ) (L : H →L[ℂ] K) (Φ : Lp H 2 μ) :
    ContinuousLinearMap.adjoint (fket f) (L.compLpL 2 μ Φ)
      = L (ContinuousLinearMap.adjoint (fket f) Φ) := by
  refine ext_inner_left ℂ fun k => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_ket,
    ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, inner_ket]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_compLpL (p := 2) Φ] with x hx
  rw [hx, ContinuousLinearMap.adjoint_inner_left]

/-- Operators on the values commute with tensoring. -/
theorem ketL (f : Lp ℂ 2 μ) (L : H →L[ℂ] K) (h : H) : L.compLpL 2 μ (fket f h) = fket f (L h) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (fket f h), coeFn_ket f h, coeFn_ket f (L h)]
    with x h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- The vectors `f ⊗ h` are total. -/
theorem eq_zero_of_ket [SecondCountableTopology H] {Φ : Lp H 2 μ}
    (h : ∀ (f : Lp ℂ 2 μ) (k : H), inner ℂ (fket f k) Φ = 0) : Φ = 0 := by
  have h1 : ∀ k : H, (fun x => inner ℂ k (Φ x)) =ᵐ[μ] 0 := fun k => by
    have hm : MemLp (fun x => (inner ℂ k (Φ x) : ℂ)) 2 μ := (Lp.memLp Φ).const_inner k
    have h2 := h (hm.toLp _) k
    rw [inner_ket] at h2
    have h3 : inner ℂ (hm.toLp _) (hm.toLp _) = (0 : ℂ) := by
      rw [← h2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    have h4 := inner_self_eq_zero.1 h3
    have h5 := hm.coeFn_toLp
    rw [h4] at h5
    exact h5.symm.trans (Lp.coeFn_zero _ _ _)
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  exact ae_eq_zero_of_forall_inner (𝕜 := ℂ) h1

end Bra

/-- The annihilator through the field. -/
theorem ann_apply (f : Lp ℂ 2 μ) (ψ : Ferm μ (n + 1)) :
    fann f ψ = ContinuousLinearMap.adjoint (fket f) (ffield ψ) := rfl

/-- Two vectors with the same ffield are equal. -/
theorem field_injective : Function.Injective (ffield (μ := μ) (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun ψ h => ?_
  have h1 := norm_field ψ
  rw [h, norm_zero, zero_eq_mul] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (by positivity)
  · exact norm_eq_zero.1 h1

/-- `{a(f), a*(g)} = ⟨f,g⟩`. -/
theorem ann_cre (f g : Lp ℂ 2 μ) (φ : Ferm μ (n + 1)) :
    fann f (fcre g φ) = (inner ℂ f g : ℂ) • φ - fcre g (fann f φ) := by
  have h : ffield (fcre g φ) = fket g φ - (fcre g).compLpL 2 μ (ffield φ) := by
    refine Lp.ext ?_
    filter_upwards [field_cre g φ, coeFn_ket g φ, (fcre g).coeFn_compLpL (p := 2) (ffield φ),
      Lp.coeFn_sub (fket g φ) ((fcre g).compLpL 2 μ (ffield φ))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3]
  rw [ann_apply, h, map_sub, bra_ket, bra_compLp, ann_apply]

/-- The anticommutation relation on the empty sector. -/
theorem ann_cre_zero (f g : Lp ℂ 2 μ) (φ : Ferm μ 0) :
    fann f (fcre g φ) = (inner ℂ f g : ℂ) • φ := by
  have h : ffield (fcre g φ) = fket g φ := by
    refine Lp.ext ?_
    filter_upwards [field_cre_zero g φ, coeFn_ket g φ] with x h1 h2
    rw [h1, h2]
  rw [ann_apply, h, bra_ket]

/-- `a*(f)a*(g) = −a*(g)a*(f)`, by induction from the pull-through formula. -/
theorem cre_cre (f g : Lp ℂ 2 μ) : ∀ (n : ℕ) (φ : Ferm μ n),
    fcre f (fcre g φ) + fcre g (fcre f φ) = 0
  | 0, φ => by
    refine field_injective (Lp.ext ?_)
    rw [map_add, map_zero]
    filter_upwards [field_cre f (fcre g φ), field_cre g (fcre f φ), field_cre_zero g φ,
      field_cre_zero f φ, Lp.coeFn_add (ffield (fcre f (fcre g φ))) (ffield (fcre g (fcre f φ))),
      Lp.coeFn_zero (Ferm μ 1) 2 μ] with x h1 h2 h3 h4 h5 h6
    rw [h5, h6, Pi.add_apply, h1, h2, h3, h4, map_smul, map_smul]
    simp
  | n + 1, φ => by
    refine field_injective (Lp.ext ?_)
    rw [map_add, map_zero]
    filter_upwards [field_cre f (fcre g φ), field_cre g (fcre f φ), field_cre g φ,
      field_cre f φ, Lp.coeFn_add (ffield (fcre f (fcre g φ))) (ffield (fcre g (fcre f φ))),
      Lp.coeFn_zero (Ferm μ (n + 2)) 2 μ] with x h1 h2 h3 h4 h5 h6
    have h7 := cre_cre f g n (ffield φ x)
    rw [h5, h6, Pi.add_apply, h1, h2, h3, h4, map_sub, map_sub, map_smul, map_smul,
      eq_neg_of_add_eq_zero_left h7]
    simp only [Pi.zero_apply]
    abel

/-- `a(f)a(g) = −a(g)a(f)`. -/
theorem ann_ann (f g : Lp ℂ 2 μ) (ψ : Ferm μ (n + 2)) : fann f (fann g ψ) = -fann g (fann f ψ) := by
  refine ext_inner_right ℂ fun φ => ?_
  rw [← inner_cre, ← inner_cre, inner_neg_left, ← inner_cre, ← inner_cre,
    eq_neg_of_add_eq_zero_left (cre_cre g f n φ), inner_neg_right]

/-- The field against a tensor product. -/
theorem inner_field_ket (f : Lp ℂ 2 μ) (h : Ferm μ n) (ψ : Ferm μ (n + 1)) :
    inner ℂ (fket f h) (ffield ψ) = inner ℂ h (fann f ψ) := by
  rw [ann_apply, ContinuousLinearMap.adjoint_inner_right]

/-! ### Local operators -/


end Results.Wall.FieldsAux

import Results.Wall.Fields.Curry

/-! Package A1: antisymmetric sectors over a σ-finite one-particle space `X` and the field
`x ↦ a(x)ψ`.  For electrons `X = ℝ³ × {±1/2}`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Results.Wall.FieldsAux

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  (μ : Measure X) [SigmaFinite μ] {n : ℕ}

/-- `sign π` as a complex number. -/
def sg {n : ℕ} (π : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

/-- The sign is multiplicative. -/
theorem sg_mul (π σ : Equiv.Perm (Fin n)) : sg (π * σ) = sg π * sg σ := by simp [sg]
/-- The sign squares to one. -/
theorem sg_mul_self (π : Equiv.Perm (Fin n)) : sg π * sg π = 1 := by
  rw [← sg_mul]; simp [sg]
/-- The sign is real. -/
theorem star_sg (π : Equiv.Perm (Fin n)) : starRingEnd ℂ (sg π) = sg π := by simp [sg]

/-- Product measure on configurations of `n` particles. -/
abbrev pw (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ => μ

/-- Strict antisymmetry of a function. -/
def Anti (F : (Fin n → X) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → X), F (x ∘ π) = sg π * F x

/-- Permuting particles preserves the measure. -/
theorem mp_perm (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → X => x ∘ π) (pw μ n) (pw μ n) :=
  (measurePreserving_piCongrLeft (fun _ : Fin n => μ) π).symm

instance countablyGenerated_pi : ∀ n : ℕ, MeasurableSpace.CountablyGenerated (Fin n → X)
  | 0 => inferInstance
  | n + 1 => by
    have := countablyGenerated_pi n
    have e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have h := e.measurableEmbedding.comap_eq
    rw [← h]
    exact MeasurableSpace.CountablyGenerated.comap _

/-- The `n`-particle sector: antisymmetric elements of `L²(X^n)`. -/
def Ferm (n : ℕ) : Submodule ℂ (Lp ℂ 2 (pw μ n)) where
  carrier := {f | ∀ π : Equiv.Perm (Fin n), ∀ᵐ x ∂pw μ n, f (x ∘ π) = sg π * f x}
  zero_mem' := fun π => by
    filter_upwards [Lp.coeFn_zero ℂ 2 (pw μ n),
      (mp_perm μ π).quasiMeasurePreserving.ae (Lp.coeFn_zero ℂ 2 (pw μ n))] with x h1 h2
    rw [h1, h2]; simp
  add_mem' := fun {f g} hf hg π => by
    filter_upwards [hf π, hg π, Lp.coeFn_add f g,
      (mp_perm μ π).quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4
    rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
  smul_mem' := fun c f hf π => by
    filter_upwards [hf π, Lp.coeFn_smul c f,
      (mp_perm μ π).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x h1 h2 h3
    rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The sector is closed. -/
theorem isClosed_ferm (n : ℕ) : IsClosed (Ferm μ n : Set (Lp ℂ 2 (pw μ n))) := by
  have e : (Ferm μ n : Set (Lp ℂ 2 (pw μ n))) = ⋂ π : Equiv.Perm (Fin n),
      {f | Lp.compMeasurePreserving _ (mp_perm μ π) f = sg π • f} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    refine forall_congr' fun π => ?_
    have h1 := Lp.coeFn_compMeasurePreserving f (mp_perm μ π)
    have h2 := Lp.coeFn_smul (sg π) f
    constructor
    · intro h
      refine Lp.ext ?_
      filter_upwards [h, h1, h2] with x h h1 h2
      rw [h1, h2, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
    · intro h
      rw [h] at h1
      filter_upwards [h1, h2] with x h1 h2
      rw [h2, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
  rw [e]
  exact isClosed_iInter fun π => isClosed_eq
    (Lp.isometry_compMeasurePreserving (mp_perm μ π)).continuous (continuous_const_smul _)

instance (n : ℕ) : CompleteSpace (Ferm μ n) := (isClosed_ferm μ n).completeSpace_coe

variable {μ}

/-- The class of a strictly antisymmetric square integrable function. -/
def mkF (F : (Fin n → X) → ℂ) (hF : MemLp F 2 (pw μ n)) (ha : Anti F) : Ferm μ n :=
  ⟨hF.toLp F, fun π => by
    filter_upwards [hF.coeFn_toLp, (mp_perm μ π).quasiMeasurePreserving.ae hF.coeFn_toLp]
      with x h1 h2
    rw [h1, h2, ha π x]⟩

/-- `mkF` as a function. -/
theorem coeFn_mkF {F : (Fin n → X) → ℂ} (hF : MemLp F 2 (pw μ n)) (ha : Anti F) :
    ((mkF F hF ha : Ferm μ n) : Lp ℂ 2 (pw μ n)) =ᵐ[pw μ n] F := hF.coeFn_toLp

/-- Every vector of the sector has a strictly antisymmetric measurable representative. -/
theorem exists_rep (ψ : Ferm μ n) : ∃ F : (Fin n → X) → ℂ, StronglyMeasurable F ∧ Anti F ∧
    ((ψ : Lp ℂ 2 (pw μ n)) : (Fin n → X) → ℂ) =ᵐ[pw μ n] F := by
  have hg := Lp.stronglyMeasurable (ψ : Lp ℂ 2 (pw μ n))
  set g : (Fin n → X) → ℂ := ((ψ : Lp ℂ 2 (pw μ n)) : (Fin n → X) → ℂ) with hgdef
  refine ⟨fun x => (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), sg π * g (x ∘ π), ?_, ?_, ?_⟩
  · refine (Finset.stronglyMeasurable_fun_sum _ fun π _ => ?_).const_mul _
    exact (hg.comp_measurable (mp_perm μ π).measurable).const_mul _
  · intro σ x
    show _ * _ = _ * (_ * _)
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
    refine Finset.sum_congr rfl fun π _ => ?_
    have e : (x ∘ σ) ∘ (Equiv.mulLeft σ⁻¹ π) = x ∘ π := by funext i; simp
    have e2 : sg (σ⁻¹ * π) = sg σ * sg π := by simp [sg]
    rw [e, Equiv.coe_mulLeft, e2, mul_assoc]
  · have h : ∀ᵐ x ∂pw μ n, ∀ π : Equiv.Perm (Fin n), g (x ∘ π) = sg π * g x :=
      ae_all_iff.2 ψ.2
    filter_upwards [h] with x hx
    simp only [hx, ← mul_assoc, sg_mul_self, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_mul]

/-- A chosen strict representative. -/
def rep (ψ : Ferm μ n) : (Fin n → X) → ℂ := (exists_rep ψ).choose
/-- The representative is measurable. -/
theorem stronglyMeasurable_rep (ψ : Ferm μ n) : StronglyMeasurable (rep ψ) :=
  (exists_rep ψ).choose_spec.1
/-- The representative is antisymmetric. -/
theorem anti_rep (ψ : Ferm μ n) : Anti (rep ψ) := (exists_rep ψ).choose_spec.2.1
/-- The representative represents the vector. -/
theorem coeFn_eq_rep (ψ : Ferm μ n) :
    ((ψ : Lp ℂ 2 (pw μ n)) : (Fin n → X) → ℂ) =ᵐ[pw μ n] rep ψ :=
  (exists_rep ψ).choose_spec.2.2
/-- The representative is square integrable. -/
theorem memLp_rep (ψ : Ferm μ n) : MemLp (rep ψ) 2 (pw μ n) :=
  (Lp.memLp (ψ : Lp ℂ 2 (pw μ n))).ae_eq (coeFn_eq_rep ψ)

/-! ### One particle and the others -/

/-- `(x, y) ↦ (x, y₁, …, y_n)`. -/
def pcons (p : X × (Fin n → X)) : Fin (n + 1) → X := Fin.cons p.1 p.2

/-- Splitting off the first particle preserves the measure. -/
theorem mp_cons : MeasurePreserving (pcons (X := X) (n := n)) (μ.prod (pw μ n)) (pw μ (n + 1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  convert h using 1
  · funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm

/-- Permuting the other particles. -/
theorem cons_comp (x : X) (y : Fin n → X) (π : Equiv.Perm (Fin n)) :
    pcons (x, y ∘ π) = pcons (x, y) ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pcons]
  · simp [pcons, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- A section of an antisymmetric function is antisymmetric. -/
theorem Anti.pcons {F : (Fin (n + 1) → X) → ℂ} (hF : Anti F) (x : X) :
    Anti fun y : Fin n → X => F (pcons (x, y)) := fun π y => by
  have h : sg (Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), π)) = sg π := by
    simp [sg, Equiv.Perm.decomposeFin.symm_sign]
  simp only [cons_comp, hF _ _, h]

/-- Splitting off the first particle keeps `L²`. -/
theorem MemLp.pcons {F : (Fin (n + 1) → X) → ℂ} (hF : MemLp F 2 (pw μ (n + 1))) :
    MemLp (fun p => F (pcons p)) 2 (μ.prod (pw μ n)) := hF.comp_measurePreserving mp_cons

/-- The section lies in the sector. -/
theorem sect_mem {F : (Fin (n + 1) → X) → ℂ} (hF : Anti F) (x : X) :
    sect (pw μ n) (fun p => F (pcons p)) x ∈ Ferm μ n := by
  rw [sect]
  split_ifs with h
  · exact (mkF _ h (hF.pcons x)).2
  · exact Submodule.zero_mem _

/-- `√(n+1)` as a complex number. -/
def rt (n : ℕ) : ℂ := (Real.sqrt (n + 1) : ℝ)

/-- The norm of `√(n+1)`. -/
theorem norm_rt (n : ℕ) : ‖rt n‖ = Real.sqrt (n + 1) := by
  simp [rt, abs_of_nonneg (Real.sqrt_nonneg _)]
/-- `√(n+1)` is real. -/
theorem star_rt (n : ℕ) : starRingEnd ℂ (rt n) = rt n := by simp [rt]
/-- The square of `√(n+1)`. -/
theorem rt_mul_self (n : ℕ) : rt n * rt n = n + 1 := by
  rw [rt, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
/-- `√(n+1)` is not zero. -/
theorem rt_ne_zero (n : ℕ) : rt n ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_rt]; positivity

/-- `x ↦ a(x)ψ`, as a function. -/
def fieldFun (ψ : Ferm μ (n + 1)) (x : X) : Ferm μ n :=
  rt n • ⟨sect (pw μ n) (fun p => rep ψ (pcons p)) x, sect_mem (anti_rep ψ) x⟩

/-- The field is square integrable. -/
theorem memLp_fieldFun (ψ : Ferm μ (n + 1)) : MemLp (fieldFun ψ) 2 μ := by
  have h := (memLp_sect (MemLp.pcons (memLp_rep ψ))).1
  have h' : MemLp (fun x => (⟨sect (pw μ n) (fun p => rep ψ (pcons p)) x,
      sect_mem (anti_rep ψ) x⟩ : Ferm μ n)) 2 μ := by
    have hm : AEStronglyMeasurable (fun x => (⟨sect (pw μ n) (fun p => rep ψ (pcons p)) x,
        sect_mem (anti_rep ψ) x⟩ : Ferm μ n)) μ :=
      (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).1 h.aestronglyMeasurable
    exact h.of_le hm (Eventually.of_forall fun x => le_rfl)
  exact h'.const_smul (rt n)

/-- The value of the field. -/
theorem coe_fieldFun (ψ : Ferm μ (n + 1)) (x : X) : (fieldFun ψ x : Lp ℂ 2 (pw μ n)) =
    rt n • sect (pw μ n) (fun p => rep ψ (pcons p)) x := rfl

/-- Scalar multiples as functions. -/
theorem ae_smul {c : ℂ} {f : Lp ℂ 2 (pw μ n)} {g : (Fin n → X) → ℂ} (h : f =ᵐ[pw μ n] g) :
    ∀ᵐ y ∂pw μ n, (c • f) y = c * g y := by
  filter_upwards [h, Lp.coeFn_smul c f] with y h1 h2
  rw [h2, Pi.smul_apply, h1, smul_eq_mul]

/-- The field as a function of all variables. -/
theorem ae_fieldFun (ψ : Ferm μ (n + 1)) : ∀ᵐ x ∂μ, ∀ᵐ y ∂pw μ n,
    (fieldFun ψ x : Lp ℂ 2 (pw μ n)) y = rt n * rep ψ (pcons (x, y)) := by
  filter_upwards [ae_memLp_sect (MemLp.pcons (memLp_rep ψ))] with x hx
  rw [coe_fieldFun]
  exact ae_smul (coeFn_sect hx)

/-- Two product-measurable statements: `a.e.` on `X^{n+1}` gives `a.e. x, a.e. y`. -/
theorem ae_cons {p : (Fin (n + 1) → X) → Prop} (h : ∀ᵐ z ∂pw μ (n + 1), p z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂pw μ n, p (pcons (x, y)) :=
  Measure.ae_ae_of_ae_prod (mp_cons.quasiMeasurePreserving.ae h)

/-- The norm of the field. -/
theorem norm_toLp_fieldFun (ψ : Ferm μ (n + 1)) :
    ‖(memLp_fieldFun ψ).toLp _‖ = Real.sqrt (n + 1) * ‖ψ‖ := by
  have h := memLp_sect (MemLp.pcons (memLp_rep ψ))
  rw [Lp.norm_toLp]
  have e1 : eLpNorm (fieldFun ψ) 2 μ = ‖rt n‖ₑ *
      eLpNorm (sect (pw μ n) (fun p => rep ψ (pcons p))) 2 μ := by
    rw [← eLpNorm_const_smul]
    exact eLpNorm_congr_norm_ae (memLp_fieldFun ψ).aestronglyMeasurable
      (h.1.aestronglyMeasurable.const_smul _) (Eventually.of_forall fun x => rfl)
  have e2 : eLpNorm (fun p => rep ψ (pcons p)) 2 (μ.prod (pw μ n)) = ‖ψ‖ₑ := by
    rw [show ‖ψ‖ₑ = ‖(ψ : Lp ℂ 2 (pw μ (n + 1)))‖ₑ from rfl, Lp.eNorm_def,
      eLpNorm_congr_ae (coeFn_eq_rep ψ)]
    exact eLpNorm_comp_measurePreserving (memLp_rep ψ).aestronglyMeasurable mp_cons
  rw [e1, h.2, e2, ENNReal.toReal_mul]
  simp [norm_rt]

/-- The field: `ψ ↦ (x ↦ a(x)ψ)`, a bounded map from the sector `n+1` to `L²(X; sector n)`. -/
def ffield : Ferm μ (n + 1) →L[ℂ] Lp (Ferm μ n) 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_fieldFun ψ).toLp _
      map_add' := fun ψ φ => by
        refine Lp.ext ?_
        have h := ae_cons (n := n) (((coeFn_eq_rep (ψ + φ)).symm.trans
          (Lp.coeFn_add (ψ : Lp ℂ 2 (pw μ (n + 1))) φ)).and ((coeFn_eq_rep ψ).and (coeFn_eq_rep φ)))
        filter_upwards [(memLp_fieldFun (ψ + φ)).coeFn_toLp, (memLp_fieldFun ψ).coeFn_toLp,
          (memLp_fieldFun φ).coeFn_toLp, Lp.coeFn_add ((memLp_fieldFun ψ).toLp _)
            ((memLp_fieldFun φ).toLp _), ae_fieldFun ψ, ae_fieldFun φ, ae_fieldFun (ψ + φ), h]
          with x h1 h2 h3 h4 h5 h6 h7 h8
        rw [h1, h4, Pi.add_apply, h2, h3]
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [h5, h6, h7, h8, Lp.coeFn_add (fieldFun ψ x : Lp ℂ 2 (pw μ n))
          (fieldFun φ x)] with y a b c d e
        rw [Submodule.coe_add, e, Pi.add_apply, a, b, c, d.1, Pi.add_apply, d.2.1, d.2.2, mul_add]
      map_smul' := fun k ψ => by
        refine Lp.ext ?_
        have h := ae_cons (n := n) (((coeFn_eq_rep (k • ψ)).symm.trans
          (Lp.coeFn_smul k (ψ : Lp ℂ 2 (pw μ (n + 1))))).and (coeFn_eq_rep ψ))
        filter_upwards [(memLp_fieldFun (k • ψ)).coeFn_toLp, (memLp_fieldFun ψ).coeFn_toLp,
          Lp.coeFn_smul k ((memLp_fieldFun ψ).toLp _), ae_fieldFun ψ, ae_fieldFun (k • ψ), h]
          with x h1 h2 h4 h5 h7 h8
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [h5, h7, h8, Lp.coeFn_smul k (fieldFun ψ x : Lp ℂ 2 (pw μ n))]
          with y a c d e
        rw [Submodule.coe_smul, e, Pi.smul_apply, a, c, d.1, Pi.smul_apply, d.2, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    (Real.sqrt (n + 1)) fun ψ => (norm_toLp_fieldFun ψ).le

/-- The norm of the field map. -/
theorem norm_fieldAux (ψ : Ferm μ (n + 1)) : ‖ffield ψ‖ = Real.sqrt (n + 1) * ‖ψ‖ :=
  norm_toLp_fieldFun ψ

end Results.Wall.FieldsAux

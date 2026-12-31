import Results.Wall.Fields.Transport

/-! Package A1: the field `x ↦ a(x)Ψ` on `L²_a`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.FieldsAux

variable {n : ℕ}

/-- `ofSec` is a right inverse of `isoU`. -/
theorem isoU_ofSec (Ψ : Sec n) : isoU n (ofSec Ψ) = Ψ := Subtype.ext (toL2S_ofSec Ψ)

/-- The inverse of `isoU` is `ofSec`. -/
theorem isoU_symm_eq (Ψ : Sec n) : (isoU n).symm Ψ = ofSec Ψ := by
  conv_lhs => rw [← isoU_ofSec Ψ]
  exact (isoU n).symm_apply_apply _

/-- The field, obtained through the isometry. -/
def fldB (Ψ : Sec (n + 1)) (x : E3) (σ : Fin 2) : Sec n := isoU n (ffield (ofSec Ψ) (x, σ))

/-- The field on `L²_a` is square integrable. -/
theorem memLp_fldB (Ψ : Sec (n + 1)) (σ : Fin 2) : MemLp (fun x => fldB Ψ x σ) 2 volume := by
  have h : Measure.map (fun y : E3 => ((y, σ) : X1)) volume ≤ mu1 := by
    conv_rhs => rw [mu1_sum]
    exact Measure.le_sum (fun t : Fin 2 => Measure.map (fun y : E3 => ((y, t) : X1)) volume) σ
  have h1 : MemLp (fun x : E3 => ffield (ofSec Ψ) (x, σ)) 2 volume :=
    ((Lp.memLp (ffield (ofSec Ψ))).mono_measure h).comp_measurePreserving
      ⟨(measurableEmbedding_pt σ).measurable, rfl⟩
  exact ((isoU n).toContinuousLinearEquiv : Ferm mu1 n →L[ℂ] Sec n).comp_memLp' h1

/-- The annihilator is the integral of the field. -/
theorem annB_eq_integral (f : Orbital) (Ψ : Sec (n + 1)) :
    annB f n Ψ = ∑ σ, ∫ x, conj ((f x) σ) • fldB Ψ x σ := by
  set G := ffield (ofSec Ψ) with hG
  have hi : Integrable (fun z => conj ((orb f : X1 → ℂ) z) • G z) mu1 :=
    integrable_conj_smul (orb f) G
  rw [annB_apply, isoU_symm_eq]
  change isoU n (ContinuousLinearMap.adjoint (fket (orb f)) G) = _
  rw [adjoint_fket_apply]
  refine (congrArg (isoU n) (integral_mu1 hi)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e := ((isoU n).toContinuousLinearEquiv).integral_comp_comm (μ := (volume : Measure E3))
    (fun x => conj ((orb f : X1 → ℂ) (x, σ)) • G (x, σ))
  refine Eq.trans e.symm (integral_congr_ae ?_)
  filter_upwards [orb_ae_pt f σ] with x hx
  rw [hx]
  exact map_smul (isoU n) _ _

/-- `fldB` is a field. -/
theorem isFld_fldB (Ψ : Sec (n + 1)) : IsFld Ψ (fldB Ψ) where
  memLp := memLp_fldB Ψ
  ann_eq f := by
    rw [ann_eq]
    exact annB_eq_integral f Ψ

/-- Two fields agree almost everywhere. -/
theorem isFld_unique {Ψ : Sec (n + 1)} {F G : E3 → Fin 2 → Sec n} (hF : IsFld Ψ F)
    (hG : IsFld Ψ G) (σ : Fin 2) : ∀ᵐ x, F x σ = G x σ := by
  have hfin : ∀ (H : E3 → Fin 2 → Sec n), IsFld Ψ H → ∀ s : Set E3, volume s < ∞ →
      IntegrableOn (fun x => H x σ) s volume := fun H hH s hs => by
    have : Fact (volume s < ∞) := ⟨hs⟩
    exact ((hH.memLp σ).restrict s).integrable one_le_two
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => hfin F hF s hs)
    (fun s _ hs => hfin G hG s hs) fun s hs hμs => ?_
  set f : Orbital := indicatorConstLp 2 hs hμs.ne (EuclideanSpace.single σ (1 : ℂ)) with hf
  have key : ∀ H : E3 → Fin 2 → Sec n,
      ∑ τ, ∫ x, conj ((f x) τ) • H x τ = ∫ x in s, H x σ := fun H => by
    have h1 : ∀ τ : Fin 2, ∀ᵐ x : E3, conj ((f x) τ) • H x τ
        = if τ = σ then s.indicator (fun y => H y σ) x else 0 := fun τ => by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne)
        (c := EuclideanSpace.single σ (1 : ℂ))] with x hx
      rw [hf, hx]
      by_cases h : x ∈ s
      · by_cases ht : τ = σ
        · subst ht; simp [h]
        · simp [h, ht]
      · simp [h]
    have h2 : ∀ τ : Fin 2, ∫ x, conj ((f x) τ) • H x τ
        = if τ = σ then ∫ x in s, H x σ else 0 := fun τ => by
      rw [integral_congr_ae (h1 τ)]
      split_ifs
      · exact integral_indicator hs
      · exact integral_zero _ _
    rw [Finset.sum_congr rfl fun τ _ => h2 τ, Finset.sum_ite_eq' Finset.univ σ,
      ite_eq_left (Finset.mem_univ σ)]
  rw [← key F, ← key G, ← hF.ann_eq f, ← hG.ann_eq f]

/-- `fld` is a field. -/
theorem isFld_fld' (Ψ : Sec (n + 1)) : IsFld Ψ (fld Ψ) := by
  have hex : ∃ F : E3 → Fin 2 → Sec n, IsFld Ψ F := ⟨_, isFld_fldB Ψ⟩
  have h : fld Ψ = hex.choose := by
    unfold fld
    exact dite_eq_left hex
  rw [h]
  exact hex.choose_spec

/-- `fld` agrees with `fldB` almost everywhere. -/
theorem fld_eq_fldB (Ψ : Sec (n + 1)) (σ : Fin 2) : ∀ᵐ x, fld Ψ x σ = fldB Ψ x σ :=
  isFld_unique (isFld_fld' Ψ) (isFld_fldB Ψ) σ

/-- The field as a function. -/
theorem fld_ae' (Ψ : Sec (n + 1)) (σ : Fin 2) (s : Spin n) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (fld Ψ x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons x y) := by
  have h := ae_mu1_iff.1 (ae_field (ofSec_ae Ψ)) σ
  filter_upwards [h, fld_eq_fldB Ψ σ] with x hx he
  rw [he]
  filter_upwards [isoU_ae (ffield (ofSec Ψ) (x, σ)) s, (qmp_emb s).ae hx] with y h1 h2
  refine h1.trans (h2.trans ?_)
  have e1 : (fun j => ((pcons ((x, σ), emb s y) : Fin (n + 1) → X1) j).2)
      = (Fin.cons σ s : Spin (n + 1)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [pcons, emb]
  have e2 : (fun j => ((pcons ((x, σ), emb s y) : Fin (n + 1) → X1) j).1)
      = (Fin.cons x y : Pos (n + 1)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [pcons, emb]
  rw [glue, e1, e2]
  rfl

end Results.Wall.FieldsAux

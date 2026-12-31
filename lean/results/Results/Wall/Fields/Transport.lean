import Results.Wall.Fields.Dense

/-! Package A1: the operators on `L²_a` obtained through the isometry, determinants and their
density. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.FieldsAux

variable {n : ℕ}

/-- The determinant of orbitals, in the sector over `ℝ³ × {±1/2}`. -/
def slO (φ : Fin n → Orbital) : Ferm mu1 n := slD fun i => orb (φ i)

/-- `isoU` maps the determinant to `slater`. -/
theorem isoU_slO (φ : Fin n → Orbital) : isoU n (slO φ) = (slater φ : Sec n) := by
  refine Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  have h1 : ∀ᵐ x : Pos n, ∀ i j : Fin n,
      (orb (φ i) : X1 → ℂ) (x j, s j) = (φ i (x j)) (s j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure E3)) j).ae
      (orb_ae_pt (φ i) (s j))
  have h2 : ((slater φ : L2Spin n) s : Pos n → ℂ) =ᵐ[volume] slaterFun φ s :=
    (memLp_slaterFun φ s).coeFn_toLp
  filter_upwards [isoU_ae (slO φ) s, (qmp_emb s).ae (slD_ae fun i => orb (φ i)), h1, h2]
    with x a b c d
  rw [a, d]
  refine b.trans ?_
  rw [detF, fc, slaterFun]
  congr 2
  ext i j
  exact c i j

/-- The creator puts an orbital in front. -/
theorem fcre_slO (f : Orbital) (φ : Fin n → Orbital) :
    fcre (orb f) (slO φ) = slO (Fin.cons f φ : Fin (n + 1) → Orbital) := by
  have e : (fun i => orb ((Fin.cons f φ : Fin (n + 1) → Orbital) i))
      = (Fin.cons (orb f) fun i => orb (φ i) : Fin (n + 1) → Lp ℂ 2 mu1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [slO, slO, e, fcre_slD]

/-- `a*(f)`, defined through the isometry. -/
def creB (f : Orbital) (n : ℕ) : Sec n →L[ℂ] Sec (n + 1) :=
  ((isoU (n + 1)).toContinuousLinearEquiv : Ferm mu1 (n + 1) →L[ℂ] Sec (n + 1)) ∘L
    fcre (orb f) ∘L ((isoU n).symm.toContinuousLinearEquiv : Sec n →L[ℂ] Ferm mu1 n)

/-- `a(f)`, defined through the isometry. -/
def annB (f : Orbital) (n : ℕ) : Sec (n + 1) →L[ℂ] Sec n :=
  ((isoU n).toContinuousLinearEquiv : Ferm mu1 n →L[ℂ] Sec n) ∘L
    fann (orb f) ∘L ((isoU (n + 1)).symm.toContinuousLinearEquiv : Sec (n + 1) →L[ℂ] _)

/-- Unfolding `creB`. -/
theorem creB_apply (f : Orbital) (a : Sec n) :
    creB f n a = isoU (n + 1) (fcre (orb f) ((isoU n).symm a)) := rfl

/-- Unfolding `annB`. -/
theorem annB_apply (f : Orbital) (a : Sec (n + 1)) :
    annB f n a = isoU n (fann (orb f) ((isoU (n + 1)).symm a)) := rfl

/-- Moving `isoU` across the inner product (left). -/
theorem inner_isoU_left (a : Ferm mu1 n) (b : Sec n) :
    (inner ℂ (isoU n a) b : ℂ) = inner ℂ a ((isoU n).symm b) := by
  conv_lhs => rw [← (isoU n).apply_symm_apply b]
  exact (isoU n).inner_map_map _ _

/-- Moving `isoU` across the inner product (right). -/
theorem inner_isoU_right (a : Sec n) (b : Ferm mu1 n) :
    (inner ℂ a (isoU n b) : ℂ) = inner ℂ ((isoU n).symm a) b := by
  conv_lhs => rw [← (isoU n).apply_symm_apply a]
  exact (isoU n).inner_map_map _ _

/-- The adjoint of `annB` is `creB`. -/
theorem adjoint_annB (f : Orbital) (n : ℕ) :
    ContinuousLinearMap.adjoint (annB f n) = creB f n := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [creB_apply, annB_apply, inner_isoU_left, inner_isoU_right, ← inner_conj_symm, inner_cre,
    inner_conj_symm]

/-- `creB` on a determinant. -/
theorem creB_slater (f : Orbital) (φ : Fin n → Orbital) :
    creB f n (slater φ) = slater (Fin.cons f φ : Fin (n + 1) → Orbital) := by
  rw [creB_apply, ← isoU_slO, (isoU n).symm_apply_apply, ← isoU_slO, fcre_slO]

/-- `annB` is an annihilator. -/
theorem isAnn_annB (f : Orbital) (n : ℕ) : IsAnn f (annB f n) := fun φ => by
  rw [adjoint_annB]
  exact creB_slater f φ

/-- A vector orthogonal to all determinants is zero. -/
theorem eq_zero_of_inner_slO : ∀ (n : ℕ) (ψ : Ferm mu1 n),
    (∀ φ : Fin n → Orbital, (inner ℂ (slO φ) ψ : ℂ) = 0) → ψ = 0
  | 0, ψ, h => eq_zero_of_inner_slD_zero _ ψ (h fun i => i.elim0)
  | n + 1, ψ, h => by
    have h1 : ∀ f : Orbital, fann (orb f) ψ = 0 := fun f => by
      refine eq_zero_of_inner_slO n _ fun φ => ?_
      rw [← inner_conj_symm, ← inner_cre, inner_conj_symm, fcre_slO]
      exact h _
    have h2 : ffield ψ = 0 := by
      have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
      have : SecondCountableTopology (Lp ℂ 2 (pw mu1 n)) := MeasureTheory.Lp.SecondCountableTopology
      have : SecondCountableTopology (Ferm mu1 n) :=
        TopologicalSpace.Subtype.secondCountableTopology _
      refine eq_zero_of_ket fun g k => ?_
      obtain ⟨f, rfl⟩ := orb_surjective g
      rw [inner_field_ket, h1 f, inner_zero_right]
    exact field_injective (h2.trans (map_zero _).symm)

/-- A vector orthogonal to all determinants is zero. -/
theorem eq_zero_of_inner_slater (a : Sec n)
    (h : ∀ φ : Fin n → Orbital, (inner ℂ (slater φ : Sec n) a : ℂ) = 0) : a = 0 := by
  have h1 : (isoU n).symm a = 0 := by
    refine eq_zero_of_inner_slO n _ fun φ => ?_
    rw [← inner_isoU_left, isoU_slO]
    exact h φ
  have := congrArg (isoU n) h1
  rwa [(isoU n).apply_symm_apply, map_zero] at this

/-- Determinants are dense. -/
theorem topologicalClosure_slater (n : ℕ) :
    (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => (slater φ : Sec n))
      : Submodule ℂ (Sec n)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro a ha
  refine eq_zero_of_inner_slater a fun φ => ?_
  exact (Submodule.mem_orthogonal _ a).1 ha _ (Submodule.subset_span ⟨φ, rfl⟩)

/-- Two operators are equal if their adjoints agree on all determinants. -/
theorem eq_of_adjoint_slater {m : ℕ} (A B : Sec m →L[ℂ] Sec n)
    (h : ∀ φ : Fin n → Orbital, ContinuousLinearMap.adjoint A (slater φ)
      = ContinuousLinearMap.adjoint B (slater φ)) : A = B := by
  have h1 : ContinuousLinearMap.adjoint A = ContinuousLinearMap.adjoint B := by
    refine ContinuousLinearMap.ext_on (s := Set.range fun φ : Fin n → Orbital =>
      (slater φ : Sec n))
      ((Submodule.dense_iff_topologicalClosure_eq_top).2 (topologicalClosure_slater n)) ?_
    rintro _ ⟨φ, rfl⟩
    exact h φ
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h2

/-- `ann` is `annB`. -/
theorem ann_eq (f : Orbital) (n : ℕ) : (ann f : Sec (n + 1) →L[ℂ] Sec n) = annB f n := by
  have hex : ∃ A : Sec (n + 1) →L[ℂ] Sec n, IsAnn f A := ⟨_, isAnn_annB f n⟩
  have h1 : (ann f : Sec (n + 1) →L[ℂ] Sec n) = hex.choose := by
    unfold ann
    exact dite_eq_left hex
  rw [h1]
  refine eq_of_adjoint_slater _ _ fun φ => ?_
  rw [hex.choose_spec φ, isAnn_annB f n φ]

/-- `cre` is `creB`. -/
theorem cre_eq (f : Orbital) (n : ℕ) : (cre f : Sec n →L[ℂ] Sec (n + 1)) = creB f n := by
  unfold cre
  rw [ann_eq, adjoint_annB]

/-- `cre` on a determinant. -/
theorem cre_slater (f : Orbital) (φ : Fin n → Orbital) :
    (cre f : Sec n →L[ℂ] Sec (n + 1)) (slater φ)
      = slater (Fin.cons f φ : Fin (n + 1) → Orbital) := by
  rw [cre_eq]
  exact creB_slater f φ

/-- Permuting the orbitals of a determinant. -/
theorem slater_perm (φ : Fin n → Orbital) (σ : Equiv.Perm (Fin n)) :
    (slater (φ ∘ σ) : Sec n) = sg σ • (slater φ : Sec n) := by
  rw [← isoU_slO, ← isoU_slO, ← map_smul]
  exact congrArg (isoU n) (slD_perm (fun i => orb (φ i)) σ)

end Results.Wall.FieldsAux

import Results.Wall.Fields.Count
import Results.Wall.Fields.Mul

/-! Package A1: creation and annihilation operators, the field, multiplication operators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open FieldsAux

/-- `ann f` is an annihilation operator. -/
theorem isAnn_ann (f : Orbital) (n : ℕ) : IsAnn f (ann f : Sec (n + 1) →L[ℂ] Sec n) := by
  rw [ann_eq]
  exact isAnn_annB f n

/-- Slater determinants span a dense subspace. -/
theorem slater_dense (n : ℕ) :
    (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
      : Submodule ℂ (Sec n)).topologicalClosure = ⊤ :=
  topologicalClosure_slater n

/-- The inner product of two determinants. -/
theorem inner_slater {n : ℕ} (φ χ : Fin n → Orbital) :
    (inner ℂ (slater φ) (slater χ) : ℂ) = (Matrix.of fun i j => (inner ℂ (φ i) (χ j) : ℂ)).det := by
  have h : (inner ℂ (slater φ : Sec n) (slater χ : Sec n) : ℂ) = inner ℂ (slO φ) (slO χ) := by
    rw [← isoU_slO, ← isoU_slO]
    exact (isoU n).inner_map_map _ _
  refine h.trans ((inner_slD _ _).trans ?_)
  simp only [inner_orb]

/-- `a(f)` is antilinear in `f`. -/
theorem ann_add_smul (c : ℂ) (f g : Orbital) (n : ℕ) :
    (ann (c • f + g) : Sec (n + 1) →L[ℂ] Sec n)
      = (starRingEnd ℂ c) • (ann f : Sec (n + 1) →L[ℂ] Sec n)
        + (ann g : Sec (n + 1) →L[ℂ] Sec n) := by
  refine eq_of_adjoint_slater _ _ fun φ => ?_
  rw [map_add, map_smulₛₗ, ann_eq, ann_eq, ann_eq, adjoint_annB, adjoint_annB, adjoint_annB,
    starRingEnd_self_apply, add_apply, smul_apply,
    creB_apply, creB_apply, creB_apply, orb_add_smul]
  have h : ∀ x : FieldsAux.Ferm mu1 n, fcre (c • orb f + orb g) x
      = c • fcre (orb f) x + fcre (orb g) x := fun x => by
    have hk : fket (μ := mu1) (H := FieldsAux.Ferm mu1 n) (c • orb f + orb g) x
        = c • fket (orb f) x + fket (orb g) x := by
      refine Lp.ext ?_
      filter_upwards [coeFn_ket (c • orb f + orb g) x, coeFn_ket (orb f) x,
        coeFn_ket (orb g) x, Lp.coeFn_add (c • fket (orb f) x) (fket (orb g) x),
        Lp.coeFn_smul c (fket (μ := mu1) (orb f) x), Lp.coeFn_add (c • orb f) (orb g),
        Lp.coeFn_smul c (orb f)] with z h1 h2 h3 h4 h5 h6 h7
      rw [h1, h4, h6, Pi.add_apply, Pi.add_apply, h5, h7, Pi.smul_apply, Pi.smul_apply, h2, h3,
        add_smul, smul_eq_mul, mul_smul]
    unfold fcre
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hk, map_add, map_smul]
  rw [h, map_add, map_smul]

/-- `‖a(f) Ψ‖ ≤ ‖f‖ ‖Ψ‖`. -/
theorem norm_ann_apply_le (f : Orbital) {n : ℕ} (Ψ : Sec (n + 1)) : ‖ann f Ψ‖ ≤ ‖f‖ * ‖Ψ‖ := by
  have hcar : (ann f : Sec (n + 2) →L[ℂ] Sec (n + 1)) ((cre f : Sec (n + 1) →L[ℂ] Sec (n + 2)) Ψ)
      + (cre f : Sec n →L[ℂ] Sec (n + 1)) ((ann f : Sec (n + 1) →L[ℂ] Sec n) Ψ)
      = (inner ℂ f f : ℂ) • Ψ := by
    rw [ann_eq, ann_eq, cre_eq, cre_eq]
    simp only [annB_apply, creB_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← map_add, ann_cre, sub_add_cancel, map_smul, inner_orb,
      LinearIsometryEquiv.apply_symm_apply]
  have h1 : (inner ℂ Ψ ((ann f : Sec (n + 2) →L[ℂ] Sec (n + 1))
        ((cre f : Sec (n + 1) →L[ℂ] Sec (n + 2)) Ψ)) : ℂ)
      = ((‖(cre f : Sec (n + 1) →L[ℂ] Sec (n + 2)) Ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ ((cre f : Sec (n + 1) →L[ℂ] Sec (n + 2)) Ψ) (cre f Ψ) = _
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have h2 : (inner ℂ Ψ ((cre f : Sec n →L[ℂ] Sec (n + 1))
        ((ann f : Sec (n + 1) →L[ℂ] Sec n) Ψ)) : ℂ)
      = ((‖(ann f : Sec (n + 1) →L[ℂ] Sec n) Ψ‖ ^ 2 : ℝ) : ℂ) := by
    unfold cre
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have h3 := congrArg (fun v => (inner ℂ Ψ v : ℂ)) hcar
  simp only [inner_add_right, inner_smul_right, h1, h2] at h3
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖(cre f : Sec (n + 1) →L[ℂ] Sec (n + 2)) Ψ‖ ^ 2
      + ‖(ann f : Sec (n + 1) →L[ℂ] Sec n) Ψ‖ ^ 2 = ‖f‖ ^ 2 * ‖Ψ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow ‖f‖,
      Complex.ofReal_pow ‖Ψ‖]
    exact h3
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, ← h4]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `a(f) a(g) = -a(g) a(f)`. -/
theorem two_anti (u v : Orbital) (n : ℕ) :
    (two u v : Sec (n + 2) →L[ℂ] Sec n) = -two v u := by
  refine ContinuousLinearMap.ext fun a => ?_
  unfold two
  rw [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ann_eq, ann_eq, ann_eq, ann_eq]
  simp only [annB_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [ann_ann, map_neg]

/-- `a(f) a*(g) + a*(g) a(f) = ⟨f, g⟩`. -/
theorem car (f g : Orbital) (n : ℕ) :
    (ann f ∘L cre g + cre g ∘L ann f : Sec (n + 1) →L[ℂ] Sec (n + 1))
      = (inner ℂ f g : ℂ) • ContinuousLinearMap.id ℂ (Sec (n + 1)) := by
  refine ContinuousLinearMap.ext fun a => ?_
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ann_eq, ann_eq, cre_eq, cre_eq]
  simp only [annB_apply, creB_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← map_add, ann_cre, sub_add_cancel, map_smul, inner_orb,
    LinearIsometryEquiv.apply_symm_apply]

/-- The relation on the empty sector. -/
theorem car_zero (f g : Orbital) :
    (ann f ∘L cre g : Sec 0 →L[ℂ] Sec 0)
      = (inner ℂ f g : ℂ) • ContinuousLinearMap.id ℂ (Sec 0) := by
  refine ContinuousLinearMap.ext fun a => ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ann_eq, cre_eq]
  simp only [annB_apply, creB_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [ann_cre_zero, map_smul, inner_orb, LinearIsometryEquiv.apply_symm_apply]

/-- A determinant that contains the mode `w`, or is orthogonal to it, is an eigenvector of
`a*(w) a(w)`. -/
theorem num_slater {n : ℕ} {φ : Fin n → Orbital} (hφ : Orthonormal ℂ φ) (w : Orbital) :
    ((∃ i, φ i = w) → num w n (slater φ) = slater φ) ∧
      ((∀ i, inner ℂ w (φ i) = (0 : ℂ)) → num w n (slater φ) = 0) := by
  cases n with
  | zero => exact ⟨fun ⟨i, _⟩ => i.elim0, fun _ => rfl⟩
  | succ m =>
    have hnum : num w (m + 1) = (cre w : Sec m →L[ℂ] Sec (m + 1)) ∘L ann w := rfl
    rw [hnum, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      have hw : (inner ℂ w w : ℂ) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ← hi, hφ.1 i]
        simp
      have key : ∀ x : Sec m, (cre w : Sec m →L[ℂ] Sec (m + 1))
          ((ann w : Sec (m + 1) →L[ℂ] Sec m) ((cre w : Sec m →L[ℂ] Sec (m + 1)) x))
          = (cre w : Sec m →L[ℂ] Sec (m + 1)) x := by
        cases m with
        | zero =>
          intro x
          have h := congrArg (fun A : Sec 0 →L[ℂ] Sec 0 => A x) (car_zero w w)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hw,
            one_smul] at h
          rw [h]
        | succ k =>
          intro x
          have h := congrArg (fun A : Sec (k + 1) →L[ℂ] Sec (k + 1) => A x) (car w w k)
          simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hw,
            one_smul] at h
          have h0 : ∀ y : Sec k, (cre w : Sec (k + 1) →L[ℂ] Sec (k + 2))
              ((cre w : Sec k →L[ℂ] Sec (k + 1)) y) = 0 := fun y => by
            rw [cre_eq, cre_eq]
            simp only [creB_apply, LinearIsometryEquiv.symm_apply_apply]
            have h2 := cre_cre (orb w) (orb w) k ((isoU k).symm y)
            rw [← two_smul ℂ, smul_eq_zero] at h2
            rw [h2.resolve_left two_ne_zero, map_zero]
          rw [eq_sub_of_add_eq h, map_sub, h0, sub_zero]
      set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i with hσ
      set ψ : Fin (m + 1) → Orbital := φ ∘ σ with hψ
      have h1 : (slater φ : Sec (m + 1)) = sg σ • (slater ψ : Sec (m + 1)) := by
        have e : φ = ψ ∘ σ := funext fun k => by simp [hψ, hσ]
        conv_lhs => rw [e]
        exact slater_perm ψ σ
      have h2 : (slater ψ : Sec (m + 1))
          = (cre w : Sec m →L[ℂ] Sec (m + 1)) (slater (Fin.tail ψ)) := by
        have e : (Fin.cons w (Fin.tail ψ) : Fin (m + 1) → Orbital) = ψ := by
          have e0 : ψ 0 = w := by simp [hψ, hσ, hi]
          rw [← e0, Fin.cons_self_tail]
        rw [cre_slater, e]
      rw [h1, map_smul, map_smul, h2, key]
    · intro h
      have h0 : (ann w : Sec (m + 1) →L[ℂ] Sec m) (slater φ) = 0 := by
        refine eq_zero_of_inner_slater _ fun χ => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change inner ℂ ((cre w : Sec m →L[ℂ] Sec (m + 1)) (slater χ)) (slater φ) = 0
        rw [cre_slater, inner_slater]
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
        rw [Matrix.of_apply, Fin.cons_zero]
        exact h j
      rw [h0, map_zero]

/-- The field exists. -/
theorem isFld_fld {n : ℕ} (Ψ : Sec (n + 1)) : IsFld Ψ (fld Ψ) := isFld_fld' Ψ

/-- The field is unique. -/
theorem IsFld.ae_eq {n : ℕ} {Ψ : Sec (n + 1)} {F : E3 → Fin 2 → Sec n} (h : IsFld Ψ F) (σ : Fin 2) :
    ∀ᵐ x, F x σ = fld Ψ x σ :=
  isFld_unique h (isFld_fld Ψ) σ

/-- `a(x,σ) Ψ = √(n+1) Ψ((x,σ), ·)`. -/
theorem fld_ae {n : ℕ} (Ψ : Sec (n + 1)) (σ : Fin 2) (s : Spin n) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (fld Ψ x σ) s y
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons x y) :=
  fld_ae' Ψ σ s

/-- `Σ_σ ∫ χ(x) ‖a(x,σ)Ψ‖² dx = ⟨Σ_i χ(x_i)⟩_Ψ` for bounded `χ`. -/
theorem integral_fld_sq {n : ℕ} (Ψ : Sec (n + 1)) {χ : E3 → ℝ} (hm : Measurable χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C) :
    ∑ σ, ∫ x, χ x * ‖fld Ψ x σ‖ ^ 2 = avg (fun x => ∑ i, χ (x i)) (wf Ψ) :=
  sum_integral_fld_sq Ψ hm hC

/-- The average of `1` is the square of the norm. -/
theorem avg_one {n : ℕ} (Ψ : Sec n) : avg (fun _ => 1) (wf Ψ) = ‖Ψ‖ ^ 2 := by
  rw [norm_sq_sec]
  simp only [avg, one_mul]

/-- Bessel: `Σ_i ‖a(e_i)Ψ‖² ≤ ⟨n_U⟩_Ψ` for orthonormal `e_i` supported in `U`. -/
theorem sum_ann_sq_le {m n : ℕ} {e : Fin m → Orbital} (he : Orthonormal ℂ e) {U : Set E3}
    (hU : MeasurableSet U) (hs : ∀ i, SuppIn U (e i)) (Ψ : Sec (n + 1)) :
    ∑ i, ‖ann (e i) Ψ‖ ^ 2 ≤ avg (cnt U) (wf Ψ) := by
  simp only [ann_eq]
  exact sum_norm_annB_sq_le he hU hs Ψ

/-- Multiplication operators exist. -/
theorem isMul_mulOp {n : ℕ} {F : Pos n → ℂ} (hm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) :
    IsMul F (mulOp F) ∧ ‖(mulOp F : Sec n →L[ℂ] Sec n)‖ ≤ max C 0 := by
  rw [mulOp_eq hm hC hs]
  exact ⟨isMul_mulB hm hC hs, norm_mulB_le hm hC hs⟩

/-- Translation preserves inner products. -/
theorem inner_shiftOrb (p : E3) (φ χ : Orbital) :
    (inner ℂ (shiftOrb p φ) (shiftOrb p χ) : ℂ) = inner ℂ φ χ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E3 => x - p)
    (measurePreserving_sub_right volume p)).inner_map_map φ χ

/-- The translated orbital as a function. -/
theorem shiftOrb_ae (p : E3) (φ : Orbital) : ∀ᵐ x, shiftOrb p φ x = φ (x - p) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_sub_right volume p)

end Results.Wall

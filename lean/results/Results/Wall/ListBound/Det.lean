import Results.Wall.ListBound.Inputs

/-! Annihilators on Slater determinants, and permutations of the orbitals. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin)
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Results.Wall.ListBoundAux

/-- Vectors with the same inner products against all determinants are equal. -/
theorem eq_of_inner_slater {n : ℕ} {a b : Sec n}
    (h : ∀ χ : Fin n → Orbital, (inner ℂ (slater χ) a : ℂ) = inner ℂ (slater χ) b) : a = b := by
  have hK : (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
      : Submodule ℂ (Sec n))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.1 (slater_dense n)
  have hab : a - b ∈ (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
      : Submodule ℂ (Sec n))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [inner_sub_right, h χ, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [hK, Submodule.mem_bot, sub_eq_zero] at hab
  exact hab

/-- `a*(f) φ_1 ∧ ⋯ ∧ φ_n = f ∧ φ_1 ∧ ⋯ ∧ φ_n`. -/
theorem cre_slater {n : ℕ} (f : Orbital) (φ : Fin n → Orbital) :
    (cre f : Sec n →L[ℂ] Sec (n + 1)) (slater φ) = slater (Fin.cons f φ) :=
  isAnn_ann f n φ

/-- Permuting the orbitals multiplies the determinant by the sign. -/
theorem slater_perm {n : ℕ} (φ : Fin n → Orbital) (π : Equiv.Perm (Fin n)) :
    slater (φ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) • slater φ := by
  refine eq_of_inner_slater fun χ => ?_
  rw [inner_smul_right, inner_slater, inner_slater]
  exact Matrix.det_permute' π (Matrix.of fun i j => (inner ℂ (χ i) (φ j) : ℂ))

/-- `a(f)` kills a determinant whose orbitals are orthogonal to `f`. -/
theorem ann_slater_orth {n : ℕ} (f : Orbital) (φ : Fin (n + 1) → Orbital)
    (h : ∀ i, (inner ℂ f (φ i) : ℂ) = 0) :
    (ann f : Sec (n + 1) →L[ℂ] Sec n) (slater φ) = 0 := by
  refine eq_of_inner_slater fun χ => ?_
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
  change (inner ℂ ((cre f : Sec n →L[ℂ] Sec (n + 1)) (slater χ)) (slater φ) : ℂ) = 0
  rw [cre_slater, inner_slater]
  refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
  simpa using h j

/-- `a(φ_k)` removes `φ_k` from a determinant of orthonormal orbitals. -/
theorem ann_slater_mem {n : ℕ} {φ : Fin (n + 1) → Orbital} (hφ : Orthonormal ℂ φ)
    (k : Fin (n + 1)) :
    (ann (φ k) : Sec (n + 1) →L[ℂ] Sec n) (slater φ)
      = ((-1 : ℂ) ^ (k : ℕ)) • slater (φ ∘ k.succAbove) := by
  refine eq_of_inner_slater fun χ => ?_
  rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]
  change (inner ℂ ((cre (φ k) : Sec n →L[ℂ] Sec (n + 1)) (slater χ)) (slater φ) : ℂ) = _
  rw [cre_slater, inner_slater, inner_slater, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single k]
  · have h1 : (inner ℂ (φ k) (φ k) : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hφ.1 k]
      simp
    simp only [Matrix.of_apply, Fin.cons_zero, h1, mul_one]
    congr 2
  · intro j _ hj
    have h0 : (inner ℂ (φ k) (φ j) : ℂ) = 0 := hφ.2 (Ne.symm hj)
    simp only [Matrix.of_apply, Fin.cons_zero, h0, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-! ### Chains of lowering operators -/

/-- `n + 2q`, in the form that the recursion needs. -/
def deg (n : ℕ) : ℕ → ℕ
  | 0 => n
  | q + 1 => deg n q + 2

/-- `deg n q = 2q + n`. -/
theorem deg_eq (n q : ℕ) : deg n q = q + q + n := by
  induction q with
  | zero => simp [deg]
  | succ q ih => simp only [deg, ih]; omega

/-- A family of operators that remove two electrons. -/
abbrev Low : Type := ∀ M : ℕ, Sec (M + 2) →L[ℂ] Sec M

/-- `B_{q-1} ⋯ B_1 B_0`, from `n + 2q` electrons to `n`. -/
def lower (n : ℕ) : (q : ℕ) → (Fin q → Low) → (Sec (deg n q) →L[ℂ] Sec n)
  | 0, _ => ContinuousLinearMap.id ℂ (Sec n)
  | q + 1, B => lower n q (Fin.tail B) ∘L B 0 (deg n q)

/-- The orbitals `a_0, b_0, a_1, b_1, …` followed by `F`. -/
def raise {α : Type*} {n : ℕ} :
    (q : ℕ) → (Fin q → α) → (Fin q → α) → (Fin n → α) → Fin (deg n q) → α
  | 0, _, _, F => F
  | q + 1, a, b, F => Fin.cons (a 0) (Fin.cons (b 0) (raise q (Fin.tail a) (Fin.tail b) F))

/-- The chain of pairs of annihilators. -/
def lowerTwo (n q : ℕ) (a b : Fin q → Orbital) : Sec (deg n q) →L[ℂ] Sec n :=
  lower n q fun k _ => two (a k) (b k)

/-- The adjoint chain adds the orbitals. -/
theorem adjoint_lowerTwo (n q : ℕ) (a b : Fin q → Orbital) (F : Fin n → Orbital) :
    adjoint (lowerTwo n q a b) (slater F) = slater (raise q a b F) := by
  induction q with
  | zero =>
    change adjoint (ContinuousLinearMap.id ℂ (Sec n)) (slater F) = slater F
    rw [ContinuousLinearMap.adjoint_id]
    rfl
  | succ q ih =>
    change adjoint (lowerTwo n q (Fin.tail a) (Fin.tail b) ∘L
        ((ann (b 0) : Sec (deg n q + 1) →L[ℂ] Sec (deg n q)) ∘L
          (ann (a 0) : Sec (deg n q + 2) →L[ℂ] Sec (deg n q + 1)))) (slater F) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [ih (Fin.tail a) (Fin.tail b)]
    change (cre (a 0) : Sec (deg n q + 1) →L[ℂ] Sec (deg n q + 2))
      ((cre (b 0) : Sec (deg n q) →L[ℂ] Sec (deg n q + 1))
        (slater (raise q (Fin.tail a) (Fin.tail b) F))) = _
    rw [cre_slater, cre_slater]
    rfl

/-! ### The order of the orbitals in `raise` -/

/-- `raise` commutes with maps. -/
theorem comp_raise {α β : Type*} (h : α → β) {n : ℕ} (q : ℕ) (a b : Fin q → α)
    (F : Fin n → α) : h ∘ raise q a b F = raise q (h ∘ a) (h ∘ b) (h ∘ F) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change h ∘ Fin.cons (a 0) (Fin.cons (b 0) (raise q (Fin.tail a) (Fin.tail b) F)) = _
    rw [Fin.comp_cons, Fin.comp_cons, ih]
    rfl

/-- All the orbitals occur in `raise`. -/
theorem mem_range_raise {α : Type*} {n : ℕ} (q : ℕ) (a b : Fin q → α) (F : Fin n → α) :
    Set.range a ∪ Set.range b ∪ Set.range F ⊆ Set.range (raise q a b F) := by
  induction q with
  | zero =>
    rintro x ((⟨k, _⟩ | ⟨k, _⟩) | hx)
    · exact k.elim0
    · exact k.elim0
    · exact hx
  | succ q ih =>
    have hr : Set.range (raise (q + 1) a b F) = insert (a 0) (insert (b 0)
        (Set.range (raise q (Fin.tail a) (Fin.tail b) F))) := by
      change Set.range (Fin.cons (a 0) (Fin.cons (b 0) (raise q (Fin.tail a) (Fin.tail b) F))) = _
      exact (Fin.range_cons _ _).trans (congrArg _ (Fin.range_cons _ _))
    rw [hr]
    rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hx)
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (ih _ _ (Or.inl (Or.inl ⟨k, rfl⟩))))
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (ih _ _ (Or.inl (Or.inr ⟨k, rfl⟩))))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ih _ _ (Or.inr hx)))

/-- `raise` is `(a, b, F)` in another order, the same order for all `a`, `b`, `F`. -/
theorem exists_raise_order (n q : ℕ) : ∃ e : Fin (deg n q) ≃ Fin (q + q + n),
    ∀ (α : Type) (a b : Fin q → α) (F : Fin n → α),
      raise q a b F = Fin.append (Fin.append a b) F ∘ e := by
  let τ : Fin (deg n q) → (Fin q ⊕ Fin q) ⊕ Fin n :=
    raise q (fun k => Sum.inl (Sum.inl k)) (fun k => Sum.inl (Sum.inr k)) Sum.inr
  have hsurj : Function.Surjective τ := by
    intro x
    apply mem_range_raise q
    rcases x with (k | k) | k
    · exact Or.inl (Or.inl ⟨k, rfl⟩)
    · exact Or.inl (Or.inr ⟨k, rfl⟩)
    · exact Or.inr ⟨k, rfl⟩
  have hbij : Function.Bijective τ := by
    refine (Fintype.bijective_iff_surjective_and_card τ).2 ⟨hsurj, ?_⟩
    simp [deg_eq]
  let std : Fin (q + q + n) ≃ (Fin q ⊕ Fin q) ⊕ Fin n :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  refine ⟨(Equiv.ofBijective τ hbij).trans std.symm, fun α a b F => ?_⟩
  have h1 : raise q a b F = Sum.elim (Sum.elim a b) F ∘ τ := by
    rw [comp_raise]
    rfl
  have h2 : Fin.append (Fin.append a b) F = Sum.elim (Sum.elim a b) F ∘ std := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [std]
      · simp only [std, Fin.append_left, Fin.append_right, Function.comp_apply, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr]
    · simp [std]
  rw [h1, h2]
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.ofBijective_apply]

/-! ### The rank of the overlaps -/

/-- `list_rank` for the order of orbitals that `raise` produces. -/
theorem rank_raise {q n K r : ℕ} {A B : Fin q → Fin 8 → Orbital} {F : Fin n → Orbital}
    (ho : Orthonormal ℂ (Sum.elim (Sum.elim (fun x : Fin q × Fin 8 => A x.1 x.2)
      (fun x : Fin q × Fin 8 => B x.1 x.2)) F))
    (u : Fin K → Fin (deg n q) → Orbital) (hu : ∀ i, Orthonormal ℂ (u i)) (ρ : Fin K → ℕ)
    (hρ : ∀ i, ρ i ≤ r) {w : Sec (deg n q)} (hw : w ∈ listSpace u ρ) :
    (Matrix.of fun i l : Fin q → Fin 8 => (inner ℂ
        (slater (raise q (fun k => A k (i k)) (fun k => B k (l k)) F)) w : ℂ)).rank
      ≤ K * (∑ l ∈ Finset.range (min r (2 * q) + 1),
          (16 * q).choose l * (2 * q + r).choose (2 * q - l)) * 4 ^ q := by
  obtain ⟨e, he⟩ := exists_raise_order n q
  have key : ∀ (M : ℕ) (e : Fin M ≃ Fin (q + q + n)) (u : Fin K → Fin M → Orbital)
      (_ : ∀ i, Orthonormal ℂ (u i)) (w : Sec M) (_ : w ∈ listSpace u ρ),
      (Matrix.of fun i l : Fin q → Fin 8 => (inner ℂ (slater (Fin.append (Fin.append
          (fun k => A k (i k)) (fun k => B k (l k))) F ∘ e)) w : ℂ)).rank
        ≤ K * (∑ l ∈ Finset.range (min r (2 * q) + 1),
            (16 * q).choose l * (2 * q + r).choose (2 * q - l)) * 4 ^ q := by
    intro M e u hu w hw
    have hM : M = q + q + n := by simpa using Fintype.card_congr e
    subst hM
    refine le_trans ?_ (list_rank ho u hu ρ hρ hw)
    have h : (Matrix.of fun i l : Fin q → Fin 8 => (inner ℂ (slater (Fin.append (Fin.append
          (fun k => A k (i k)) (fun k => B k (l k))) F ∘ e)) w : ℂ))
        = (starRingEnd ℂ ((Equiv.Perm.sign e : ℤ) : ℂ)) •
          Matrix.of fun i l : Fin q → Fin 8 => (inner ℂ (slater (Fin.append (Fin.append
            (fun j => A j (i j)) (fun j => B j (l j))) F)) w : ℂ) := by
      ext i l
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [slater_perm, inner_smul_left]
    rw [h, Matrix.smul_eq_diagonal_mul]
    exact Matrix.rank_mul_le_right _ _
  simp only [he Orbital]
  exact key _ e u hu w hw

end Results.Wall.ListBoundAux

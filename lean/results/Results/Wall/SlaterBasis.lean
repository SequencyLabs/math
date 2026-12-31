import Results.Wall.Fields

/-! Package A2: for orthonormal modes `e`, the space `Sec n` has a Hilbert basis of
determinants whose factors are among the modes or orthogonal to all of them. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace SlaterBasisAux

/-- `a*(f)` is linear in `f`. -/
theorem cre_add_smul (c : ℂ) (f g : Orbital) (n : ℕ) :
    (cre (c • f + g) : Sec n →L[ℂ] Sec (n + 1))
      = c • (cre f : Sec n →L[ℂ] Sec (n + 1)) + (cre g : Sec n →L[ℂ] Sec (n + 1)) := by
  unfold cre
  rw [ann_add_smul, map_add, map_smulₛₗ, starRingEnd_self_apply]

/-- `‖a*(f) x‖ ≤ ‖x‖ ‖f‖`. -/
theorem norm_cre_apply_le (f : Orbital) {n : ℕ} (x : Sec n) :
    ‖(cre f : Sec n →L[ℂ] Sec (n + 1)) x‖ ≤ ‖x‖ * ‖f‖ := by
  have h : ‖(ann f : Sec (n + 1) →L[ℂ] Sec n)‖ ≤ ‖f‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun Ψ => norm_ann_apply_le f Ψ
  have h' : ‖(cre f : Sec n →L[ℂ] Sec (n + 1))‖ ≤ ‖f‖ := by
    unfold cre
    rw [LinearIsometryEquiv.norm_map]
    exact h
  rw [mul_comm]
  exact ContinuousLinearMap.le_of_opNorm_le _ h' x

/-- `f ↦ a*(f) x` as a bounded operator. -/
def creVec {n : ℕ} (x : Sec n) : Orbital →L[ℂ] Sec (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f => (cre f : Sec n →L[ℂ] Sec (n + 1)) x
      map_add' := fun f g => by
        have h := cre_add_smul 1 f g n
        rw [one_smul, one_smul] at h
        rw [h, add_apply]
      map_smul' := fun c f => by
        have h0 : (cre (0 : Orbital) : Sec n →L[ℂ] Sec (n + 1)) x = 0 := by
          have := norm_cre_apply_le (0 : Orbital) x
          rw [norm_zero, mul_zero] at this
          exact norm_le_zero_iff.1 this
        have h := cre_add_smul c f 0 n
        rw [add_zero] at h
        rw [h, add_apply, smul_apply, h0, add_zero, RingHom.id_apply] }
    ‖x‖ fun f => norm_cre_apply_le f x

/-- `creVec x f = a*(f) x`. -/
theorem creVec_apply {n : ℕ} (x : Sec n) (f : Orbital) :
    creVec x f = (cre f : Sec n →L[ℂ] Sec (n + 1)) x := rfl

/-- Determinants of vectors from a total family are total. -/
theorem slater_mem_closure {J : Type} {u : J → Orbital}
    (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    ∀ (n : ℕ) (ψ : Fin n → Orbital), (slater ψ : Sec n) ∈
      (Submodule.span ℂ (Set.range fun t : Fin n → J =>
        (slater (u ∘ t) : Sec n))).topologicalClosure
  | 0, ψ => by
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    have ht : IsEmpty (Fin 0) := inferInstance
    refine ⟨fun i => (ht.false i).elim, ?_⟩
    exact congrArg (fun χ : Fin 0 → Orbital => (slater χ : Sec 0))
      (funext fun i => (ht.false i).elim)
  | n + 1, ψ => by
    set K : Submodule ℂ (Sec (n + 1)) := (Submodule.span ℂ (Set.range fun t : Fin (n + 1) → J =>
      (slater (u ∘ t) : Sec (n + 1)))).topologicalClosure with hK
    have hKc : IsClosed (K : Set (Sec (n + 1))) := Submodule.isClosed_topologicalClosure _
    have hgen : ∀ (t : Fin n → J) (f : Orbital),
        (cre f : Sec n →L[ℂ] Sec (n + 1)) (slater (u ∘ t)) ∈ K := by
      intro t f
      have hle : (Submodule.span ℂ (Set.range u)).topologicalClosure
          ≤ K.comap (creVec (slater (u ∘ t) : Sec n)).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ ?_
          (hKc.preimage (creVec (slater (u ∘ t) : Sec n)).continuous)
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change (cre (u j) : Sec n →L[ℂ] Sec (n + 1)) (slater (u ∘ t)) ∈ K
        rw [FieldsAux.cre_slater]
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
        exact ⟨Fin.cons j t, congrArg (fun χ => (slater χ : Sec (n + 1))) (Fin.comp_cons u j t)⟩
      rw [hu] at hle
      exact hle (Submodule.mem_top (x := f))
    have hcre : (Submodule.span ℂ (Set.range fun t : Fin n → J =>
        (slater (u ∘ t) : Sec n))).topologicalClosure
          ≤ K.comap (cre (ψ 0) : Sec n →L[ℂ] Sec (n + 1)).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (hKc.preimage (cre (ψ 0) : Sec n →L[ℂ] Sec (n + 1)).continuous)
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hgen t (ψ 0)
    have h := hcre (slater_mem_closure hu n (Fin.tail ψ))
    change (cre (ψ 0) : Sec n →L[ℂ] Sec (n + 1)) (slater (Fin.tail ψ)) ∈ K at h
    rwa [FieldsAux.cre_slater, Fin.cons_self_tail] at h

/-- Two determinants of an orthonormal family, with increasing indices, are orthonormal. -/
theorem orthonormal_slater {J : Type} [LinearOrder J] {u : J → Orbital} (hu : Orthonormal ℂ u)
    (n : ℕ) : Orthonormal ℂ fun k : {t : Fin n → J // StrictMono t} =>
      (slater (u ∘ k.1) : Sec n) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  have hu' := orthonormal_iff_ite.1 hu
  rw [inner_slater]
  split_ifs with h
  · subst h
    have : (Matrix.of fun i j => (inner ℂ ((u ∘ k.1) i) ((u ∘ k.1) j) : ℂ)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Function.comp_apply, Function.comp_apply, hu', Matrix.one_apply]
      simp only [k.2.injective.eq_iff]
    rw [this, Matrix.det_one]
  · have hex : ∃ i, ∀ j, k.1 i ≠ l.1 j := by
      by_contra hc
      push Not at hc
      apply h
      have hsub : Finset.univ.image k.1 ⊆ Finset.univ.image l.1 := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj⟩ := hc i
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
      have heq : Finset.univ.image k.1 = Finset.univ.image l.1 := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_image_of_injective _ k.2.injective,
          Finset.card_image_of_injective _ l.2.injective]
      have hr : Set.range k.1 = Set.range l.1 := by
        have := congrArg (fun s : Finset J => (s : Set J)) heq
        simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using this
      exact Subtype.ext ((StrictMono.range_inj_of_wellFoundedLT k.2 l.2).1 hr)
    obtain ⟨i, hi⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    rw [Matrix.of_apply, Function.comp_apply, Function.comp_apply, hu', ite_eq_right (hi j)]

/-- A vector orthogonal to the increasing determinants is orthogonal to all determinants of
the family. -/
theorem inner_slater_eq_zero {J : Type} [LinearOrder J] (u : J → Orbital) {n : ℕ} (a : Sec n)
    (ha : ∀ t : Fin n → J, StrictMono t → (inner ℂ (slater (u ∘ t) : Sec n) a : ℂ) = 0)
    (t : Fin n → J) : (inner ℂ (slater (u ∘ t) : Sec n) a : ℂ) = 0 := by
  by_cases ht : Function.Injective t
  · have hm : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h := ha _ hm
    have hp := FieldsAux.slater_perm (u ∘ t) (Tuple.sort t)
    rw [Function.comp_assoc] at hp
    rw [hp] at h
    have hs : (FieldsAux.sg (Tuple.sort t) : ℂ) ≠ 0 := by
      simp [FieldsAux.sg]
    refine (mul_eq_zero.1 ((inner_smul_left (𝕜 := ℂ) (E := Sec n) _ _ _).symm.trans h)).resolve_left
      ?_
    simpa using hs
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ht
    have h0 : (slater (u ∘ t) : Sec n) = 0 := by
      have hp := FieldsAux.slater_perm (u ∘ t) (Equiv.swap i j)
      have hsw : (u ∘ t) ∘ Equiv.swap i j = u ∘ t := by
        funext x
        simp only [Function.comp_apply]
        rcases eq_or_ne x i with rfl | hxi
        · rw [Equiv.swap_apply_left, hij]
        rcases eq_or_ne x j with rfl | hxj
        · rw [Equiv.swap_apply_right, hij]
        rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [hsw] at hp
      have hs : FieldsAux.sg (Equiv.swap i j) = -1 := by
        simp [FieldsAux.sg, Equiv.Perm.sign_swap hne]
      rw [hs, neg_one_smul] at hp
      have h2 : (2 : ℂ) • (slater (u ∘ t) : Sec n) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [hp]
        exact add_neg_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [h0]
    exact inner_zero_left _

end SlaterBasisAux

open SlaterBasisAux in
/-- `Sec n` has a Hilbert basis of determinants; each factor is one of the given modes or is
orthogonal to all of them. -/
theorem exists_slater_basis {m : ℕ} {e : Fin m → Orbital} (he : Orthonormal ℂ e) (n : ℕ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Sec n)), ∀ k, ∃ φ : Fin n → Orbital,
      Orthonormal ℂ φ ∧ b k = slater φ ∧
        ∀ i, φ i ∈ Set.range e ∨ ∀ j, inner ℂ (e j) (φ i) = (0 : ℂ) := by
  classical
  obtain ⟨w, b0, hsub, hb0⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  let : LinearOrder w := linearOrderOfSTO WellOrderingRel
  set u : w → Orbital := fun x => (x : Orbital) with hudef
  have hu : Orthonormal ℂ u := by
    have := b0.orthonormal
    rwa [hb0] at this
  have htot : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ := by
    have := b0.dense_span
    rwa [hb0] at this
  have hon := orthonormal_slater hu n
  have hbot : (Submodule.span ℂ (Set.range fun k : {t : Fin n → w // StrictMono t} =>
      (slater (u ∘ k.1) : Sec n)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    have h1 : ∀ t : Fin n → w, (inner ℂ (slater (u ∘ t) : Sec n) a : ℂ) = 0 := by
      refine inner_slater_eq_zero u a fun t ht => ?_
      exact (Submodule.mem_orthogonal _ a).1 ha _ (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    have h2 : a ∈ (Submodule.span ℂ (Set.range fun t : Fin n → w =>
        (slater (u ∘ t) : Sec n))).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        exact h1 t
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    refine FieldsAux.eq_zero_of_inner_slater a fun ψ => ?_
    exact (Submodule.mem_orthogonal _ a).1 h2 _ (slater_mem_closure htot n ψ)
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun k => ⟨u ∘ k.1,
    hu.comp _ k.2.injective, ?_, fun i => ?_⟩⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  · by_cases hr : u (k.1 i) ∈ Set.range e
    · exact Or.inl hr
    · refine Or.inr fun j => ?_
      have hj : e j ∈ w := hsub ⟨j, rfl⟩
      refine hu.2 (i := ⟨e j, hj⟩) (j := k.1 i) fun h => hr ⟨j, ?_⟩
      exact congrArg Subtype.val h

end Results.Wall

import Results.Wall.Defs

/-! Package A20, general facts: rank of a matrix in a span, multilinear maps on spans. -/

set_option autoImplicit false

namespace Results.Wall.ListRankAux

open Module Matrix

/-- A matrix in the span of finitely many matrices has rank at most the sum of their ranks. -/
theorem rank_le_of_mem_span {ι m : Type*} [Finite m] [Fintype ι] [Fintype m]
    (C : ι → Matrix m m ℂ) {M : Matrix m m ℂ} (hM : M ∈ Submodule.span ℂ (Set.range C)) :
    M.rank ≤ ∑ ν, (C ν).rank := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hM
  have key : ∀ s : Finset ι, (∑ ν ∈ s, c ν • C ν).rank ≤ ∑ ν ∈ s, (C ν).rank := by
    intro s
    induction s using Finset.induction with
    | empty => simp [Matrix.rank_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : ∀ X Y : Matrix m m ℂ, (X + Y).rank ≤ X.rank + Y.rank := by
        intro X Y
        rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
          ← Matrix.finrank_range_mulVecLin]
        rw [Matrix.mulVecLin_add]
        refine le_trans (Submodule.finrank_mono ?_)
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
        rintro _ ⟨x, rfl⟩
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
      have hsmul : ∀ (z : ℂ) (X : Matrix m m ℂ), (z • X).rank ≤ X.rank := by
        intro z X
        have e : z • X = (z • (1 : Matrix m m ℂ)) * X := by simp
        rw [e]
        exact Matrix.rank_mul_le_right _ _
      exact le_trans (hadd _ _) (Nat.add_le_add (hsmul _ _) ih)
  exact key Finset.univ

/-- Expansion of a multilinear map whose arguments lie in spans of parts of a finite family. -/
theorem mem_span_of_multilinear {J κ V W : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : J => V) W) (x : κ → V)
    (K : J → Finset κ) (v : J → V)
    (hv : ∀ j, v j ∈ Submodule.span ℂ (x '' (K j : Set κ))) (S : Submodule ℂ W)
    (h : ∀ σ : J → κ, (∀ j, σ j ∈ K j) → f (fun j => x (σ j)) ∈ S) : f v ∈ S := by
  have hc : ∀ j, ∃ c : κ → ℂ, ∑ k ∈ K j, c k • x k = v j := fun j =>
    (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 (hv j)
  choose c hc using hc
  have e : v = fun j => ∑ k ∈ K j, c j k • x k := funext fun j => (hc j).symm
  rw [e, f.map_sum_finset]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [f.map_smul_univ]
  exact S.smul_mem _ (h σ (Fintype.mem_piFinset.1 hσ))

/-- The number of subsets of a disjoint union with `m` elements of which at most `r` are on the
right. -/
theorem card_le_sum {a b m r A B : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (T : Finset (Finset (Fin a ⊕ Fin b)))
    (hT : ∀ t ∈ T, t.card = m ∧ t.toRight.card ≤ r) :
    T.card ≤ ∑ l ∈ Finset.range (min r m + 1), B.choose l * A.choose (m - l) := by
  classical
  let U : ℕ → Finset (Finset (Fin a ⊕ Fin b)) := fun l =>
    ((Finset.univ.powersetCard (m - l)) ×ˢ (Finset.univ.powersetCard l)).image
      fun p => p.1.disjSum p.2
  have hsub : T ⊆ (Finset.range (min r m + 1)).biUnion U := by
    intro t ht
    obtain ⟨h1, h2⟩ := hT t ht
    have h3 := Finset.card_toLeft_add_card_toRight (u := t)
    rw [Finset.mem_biUnion]
    refine ⟨t.toRight.card, Finset.mem_range.2 (by omega), ?_⟩
    refine Finset.mem_image.2 ⟨(t.toLeft, t.toRight), ?_, Finset.toLeft_disjSum_toRight⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by simp only; omega⟩, Finset.subset_univ _, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum fun l _ => le_trans Finset.card_image_le ?_
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul (Nat.choose_le_choose _ hb) (Nat.choose_le_choose _ ha)

end Results.Wall.ListRankAux

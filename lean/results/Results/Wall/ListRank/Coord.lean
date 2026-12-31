import Results.Wall.TraceRank
import Results.Wall.ListRank.Algebra

/-! Package A20, the statement in coordinates.  A one-electron vector is replaced by its
coordinates on the `16q` modes `A`, `B` and on the `n` orbitals `F`. -/

set_option autoImplicit false

open Module Matrix

namespace Results.Wall.ListRankAux

/-- Index of the modes `A` and `B`. -/
abbrev Md (q : ℕ) : Type := (Fin q × Fin 8) ⊕ (Fin q × Fin 8)

/-- Index of the coordinates. -/
abbrev Co (q n : ℕ) : Type := Md q ⊕ Fin n

/-- A choice of one mode at each site, twice. -/
abbrev Ch (q : ℕ) : Type := (Fin q → Fin 8) × (Fin q → Fin 8)

/-- The modes in the first `2q` rows for the choice `p`. -/
def modeRow {q : ℕ} (p : Ch q) : Fin (q + q) → Md q :=
  Fin.append (fun j => Sum.inl (j, p.1 j)) (fun j => Sum.inr (j, p.2 j))

/-- The coordinates in the rows of the overlap determinant for the choice `p`. -/
def row {q n : ℕ} (p : Ch q) : Fin (q + q + n) → Co q n :=
  Fin.append (fun a => Sum.inl (modeRow p a)) (fun k => Sum.inr k)

/-- All the overlap determinants, as an alternating function of the columns. -/
noncomputable def ovl (q n : ℕ) : (Co q n → ℂ) [⋀^Fin (q + q + n)]→ₗ[ℂ] (Ch q → ℂ) :=
  AlternatingMap.pi fun p =>
    (Matrix.detRowAlternating).compLinearMap (LinearMap.funLeft ℂ ℂ (row p))

/-- The entry of `ovl` at the choice `p` is an overlap determinant. -/
theorem ovl_apply {q n : ℕ} (v : Fin (q + q + n) → Co q n → ℂ) (p : Ch q) :
    ovl q n v p = (Matrix.of fun a j => v j (row p a)).det := by
  rw [← Matrix.det_transpose]
  rfl

/-- Extension by zero of the coordinates on the modes. -/
def ext0 (q n : ℕ) : (Md q → ℂ) →ₗ[ℂ] (Co q n → ℂ) where
  toFun x := Sum.elim x 0
  map_add' x y := by ext (a | a) <;> simp
  map_smul' c x := by ext (a | a) <;> simp

/-- The vectors of an adapted basis of the coordinates: a basis of the modes, then the `F_k`. -/
def bvec {q n : ℕ} {ι : Type} (g : ι → Md q → ℂ) : ι ⊕ Fin n → Co q n → ℂ :=
  Sum.elim (fun x => ext0 q n (g x)) (fun k => Sum.elim 0 (Pi.single k 1))

/-- A spanning family of the modes gives a spanning family of the coordinates. -/
theorem span_bvec {q n : ℕ} {ι : Type} (g : ι → Md q → ℂ)
    (hg : Submodule.span ℂ (Set.range g) = ⊤) :
    Submodule.span ℂ (Set.range (bvec (n := n) g)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z = ext0 q n (z ∘ Sum.inl) + ∑ k, z (Sum.inr k) • bvec g (Sum.inr k) := by
    funext a
    rcases a with a | a
    · simp [ext0, bvec, Finset.sum_apply]
    · simp [ext0, bvec, Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine add_mem ?_ (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have h1 : z ∘ Sum.inl ∈ Submodule.span ℂ (Set.range g) := by rw [hg]; trivial
  have h2 := Submodule.mem_map_of_mem (f := ext0 q n) h1
  rw [Submodule.map_span, ← Set.range_comp] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨x, rfl⟩
  exact ⟨Sum.inl x, rfl⟩

/-- The columns that give the minor on the modes `T`, followed by all the `F_k`. -/
noncomputable def cols {q n : ℕ} {ι : Type} (T : Finset ι) (hT : T.card = q + q) :
    Fin (q + q + n) → ι ⊕ Fin n :=
  Fin.append (fun c => Sum.inl ((T.equivFinOfCardEq hT).symm c : ι)) (fun k => Sum.inr k)

/-- The determinant with columns `cols T` is a minor on the modes, so its rank is at most `4^q`. -/
theorem rank_ovl_cols {q n : ℕ} {ι : Type} (g : ι → Md q → ℂ) (T : Finset ι)
    (hT : T.card = q + q) :
    (Matrix.of fun i l : Fin q → Fin 8 =>
      ovl q n (fun j => bvec g (cols T hT j)) (i, l)).rank ≤ 4 ^ q := by
  let c : Fin (q + q) → ι := fun k => ((T.equivFinOfCardEq hT).symm k : ι)
  have key : ∀ p : Ch q, ovl q n (fun j => bvec g (cols T hT j)) p
      = (Matrix.of fun a k => g (c k) (modeRow p a)).det := by
    intro p
    rw [ovl_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have e : (Matrix.of fun a j => bvec g (cols T hT j) (row p a)).submatrix
          finSumFinEquiv finSumFinEquiv
        = Matrix.fromBlocks (Matrix.of fun a k => g (c k) (modeRow p a)) 0 0
            (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext (a | a) (b | b)
      · simp [cols, row, bvec, ext0, c]
      · simp [cols, row, bvec]
      · simp [cols, row, bvec, ext0]
      · simp [cols, row, bvec, Matrix.one_apply, Pi.single_apply]
    rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have h := rank_minor_le (q := q) (fun j i k => g (c k) (Sum.inl (j, i)))
    (fun j i k => g (c k) (Sum.inr (j, i)))
  refine le_of_eq_of_le (congrArg Matrix.rank ?_) h
  ext i l
  rw [Matrix.of_apply, Matrix.of_apply, key]
  congr 1
  ext a k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
    simp only [Matrix.of_apply, modeRow, Fin.append_left, Fin.append_right, c]

/-- A determinant of basis vectors with enough columns from the first part of the basis lies in the
span of the minors `T` of the allowed kind. -/
theorem ovl_bvec_mem {q n r t δ δ' : ℕ} (g : Fin δ ⊕ Fin δ' → Md q → ℂ) (ht : t ≤ n)
    (hδ : δ + t ≤ q + q + n) (τ : Fin (q + q + n) → (Fin δ ⊕ Fin δ') ⊕ Fin n)
    (hτ : q + q + n - r - t
      ≤ (Finset.univ.filter fun j => ∃ d, τ j = Sum.inl (Sum.inl d)).card)
    (S : Submodule ℂ (Ch q → ℂ))
    (hS : ∀ (T : Finset (Fin δ ⊕ Fin δ')) (hT : T.card = q + q), T.toRight.card ≤ r →
      δ ≤ q + q + r → ovl q n (fun j => bvec g (cols T hT j)) ∈ S) :
    ovl q n (fun j => bvec g (τ j)) ∈ S := by
  classical
  by_cases hinj : Function.Injective τ
  swap
  · rw [(ovl q n).map_eq_zero_of_not_injective (fun j => bvec g (τ j))
      fun h => hinj (Function.Injective.of_comp (f := bvec g) h)]
    exact S.zero_mem
  by_cases h0 : ovl q n (fun j => bvec g (τ j)) = 0
  · rw [h0]; exact S.zero_mem
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  rw [ovl_apply, Matrix.det_apply] at hp
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hne : ∀ j, bvec g (τ j) (row p (π j)) ≠ 0 := by
    intro j hj
    apply hπ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj), smul_zero]
  have hD : ∀ a : Fin (q + q), ∃ x, τ (π.symm (Fin.castAdd n a)) = Sum.inl x := by
    intro a
    have h := hne (π.symm (Fin.castAdd n a))
    rw [Equiv.apply_symm_apply] at h
    rcases hx : τ (π.symm (Fin.castAdd n a)) with x | k
    · exact ⟨x, rfl⟩
    · rw [hx] at h
      exact absurd (by simp [bvec, row]) h
  have hF : ∀ k : Fin n, τ (π.symm (Fin.natAdd (q + q) k)) = Sum.inr k := by
    intro k
    have h := hne (π.symm (Fin.natAdd (q + q) k))
    rw [Equiv.apply_symm_apply] at h
    rcases hx : τ (π.symm (Fin.natAdd (q + q) k)) with x | k'
    · rw [hx] at h
      exact absurd (by simp [bvec, row, ext0]) h
    · rw [hx] at h
      by_cases hk : k = k'
      · rw [hk]
      · exact absurd (by simp [bvec, row, hk]) h
  choose f hf using hD
  have finj : Function.Injective f := by
    intro a b hab
    have : τ (π.symm (Fin.castAdd n a)) = τ (π.symm (Fin.castAdd n b)) := by
      rw [hf, hf, hab]
    exact Fin.castAdd_injective _ _ (π.symm.injective (hinj this))
  let T : Finset (Fin δ ⊕ Fin δ') := Finset.univ.image f
  have hT : T.card = q + q := by
    rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]
  have hleft : (Finset.univ.filter fun j => ∃ d, τ j = Sum.inl (Sum.inl d)).card
      ≤ T.toLeft.card := by
    refine le_trans (Finset.card_le_card_of_injOn τ (t := T.toLeft.image
      fun d => (Sum.inl (Sum.inl d) : (Fin δ ⊕ Fin δ') ⊕ Fin n)) ?_ hinj.injOn)
      Finset.card_image_le
    intro j hj
    obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hj).2
    refine Finset.mem_image.2 ⟨d, Finset.mem_toLeft.2 ?_, hd.symm⟩
    have key : ∀ i, π j = i → Sum.inl d ∈ T := by
      intro i
      refine Fin.addCases (fun a hi => ?_) (fun k hi => ?_) i
      · have e : π.symm (Fin.castAdd n a) = j := by rw [← hi, Equiv.symm_apply_apply]
        have := hf a
        rw [e, hd] at this
        exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, (Sum.inl.inj this).symm⟩
      · have e : π.symm (Fin.natAdd (q + q) k) = j := by rw [← hi, Equiv.symm_apply_apply]
        have := hF k
        rw [e, hd] at this
        exact absurd this (by simp)
    exact key _ rfl
  have hsum := Finset.card_toLeft_add_card_toRight (u := T)
  have hle : T.toLeft.card ≤ δ := by
    simpa using Finset.card_le_univ T.toLeft
  have h1 : T.toRight.card ≤ r := by omega
  have h2 : δ ≤ q + q + r := by omega
  have hmem : ∀ a, f a ∈ T := fun a => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let ε : Equiv.Perm (Fin (q + q)) :=
    Equiv.ofBijective (fun a => T.equivFinOfCardEq hT ⟨f a, hmem a⟩)
      (Finite.injective_iff_bijective.1 fun a b h =>
        finj (Subtype.ext_iff.1 ((T.equivFinOfCardEq hT).injective h)))
  let ρ : Equiv.Perm (Fin (q + q + n)) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr ε (Equiv.refl (Fin n)))
  have hρ : ∀ i, cols T hT (ρ i) = τ (π.symm i) := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun k => ?_) i
    · have e : ρ (Fin.castAdd n a) = Fin.castAdd n (ε a) := by
        simp [ρ, Equiv.permCongr_apply]
      rw [e, hf a]
      simp [cols, ε]
    · have e : ρ (Fin.natAdd (q + q) k) = Fin.natAdd (q + q) k := by
        simp [ρ, Equiv.permCongr_apply]
      rw [e, hF k]
      simp [cols]
  have e : (fun j => bvec g (τ j)) = (fun j => bvec g (cols T hT j)) ∘ (π.trans ρ) := by
    funext j
    simp only [Function.comp_apply, Equiv.trans_apply, hρ, Equiv.symm_apply_apply]
  rw [e, (ovl q n).map_perm, Units.smul_def]
  exact zsmul_mem (hS T hT h1 h2) _

/-- **The statement in coordinates.**  If all but `r` of the columns lie in a space `U` of dimension
at most `2q + n`, the overlap determinants lie in a span of few matrices of rank `≤ 4^q` that
depends on `U` and `r` only. -/
theorem core (q n r : ℕ) (U : Submodule ℂ (Co q n → ℂ)) (hU : finrank ℂ U ≤ q + q + n) :
    ∃ (ν : Type) (_ : Fintype ν) (C : ν → Ch q → ℂ),
      Fintype.card ν ≤ (∑ l ∈ Finset.range (min r (2 * q) + 1),
        (16 * q).choose l * (2 * q + r).choose (2 * q - l)) ∧
      (∀ k, (Matrix.of fun i l : Fin q → Fin 8 => C k (i, l)).rank ≤ 4 ^ q) ∧
      ∀ v : Fin (q + q + n) → Co q n → ℂ, {j | v j ∉ U}.ncard ≤ r →
        ovl q n v ∈ Submodule.span ℂ (Set.range C) := by
  classical
  -- coordinates on `F` and on the modes
  let πF : (Co q n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inr
  let πD : (Co q n → ℂ) →ₗ[ℂ] (Md q → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl
  let φ : U →ₗ[ℂ] (Fin n → ℂ) := πF.domRestrict U
  let U0 : Submodule ℂ (Co q n → ℂ) := U ⊓ LinearMap.ker πF
  let t := finrank ℂ (LinearMap.range φ)
  have ht : t ≤ n := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have hker : finrank ℂ U0 = finrank ℂ (LinearMap.ker φ) := by
    have e : (LinearMap.ker φ).map U.subtype = U0 := by
      have : LinearMap.ker φ = (LinearMap.ker πF).comap U.subtype := rfl
      rw [this, Submodule.map_comap_subtype]
    rw [← e, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  let b := finBasis ℂ (LinearMap.range φ)
  have hlift : ∀ k, ∃ u : U, φ u = (b k : Fin n → ℂ) := fun k => (b k).2
  choose h hh using hlift
  -- the adapted basis of the modes
  let D0 : Submodule ℂ (Md q → ℂ) := U0.map πD
  obtain ⟨D1, hD1⟩ := Submodule.exists_isCompl D0
  let δ := finrank ℂ D0
  let δ' := finrank ℂ D1
  have hδU : δ ≤ finrank ℂ U0 := Submodule.finrank_map_le _ _
  have hδ : δ + t ≤ q + q + n := by omega
  have h16 : δ + δ' = 16 * q := by
    have := Submodule.finrank_add_eq_of_isCompl hD1
    rw [Module.finrank_fintype_fun_eq_card] at this
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    omega
  let b0 := finBasis ℂ D0
  let b1 := finBasis ℂ D1
  let g : Fin δ ⊕ Fin δ' → Md q → ℂ := Sum.elim (fun d => (b0 d : Md q → ℂ))
    (fun d => (b1 d : Md q → ℂ))
  have hsub : ∀ {E : Submodule ℂ (Md q → ℂ)} {m : ℕ} (c : Basis (Fin m) ℂ E),
      Submodule.span ℂ (Set.range fun d => (c d : Md q → ℂ)) = E := by
    intro E m c
    have : (Set.range fun d => (c d : Md q → ℂ)) = E.subtype '' Set.range c := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, c.span_eq, Submodule.map_subtype_top]
  have hg : Submodule.span ℂ (Set.range g) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hsub b0, hsub b1]
    exact hD1.sup_eq_top
  have he := span_bvec (n := n) g hg
  have hU0 : U0 ≤ Submodule.span ℂ (Set.range fun d => bvec (n := n) g (Sum.inl (Sum.inl d))) := by
    intro u hu
    have h1 : πD u ∈ Submodule.span ℂ (Set.range fun d => (b0 d : Md q → ℂ)) := by
      rw [hsub b0]; exact Submodule.mem_map_of_mem hu
    have h2 := Submodule.mem_map_of_mem (f := ext0 q n) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have e : ext0 q n (πD u) = u := by
      funext a
      rcases a with a | a
      · rfl
      · exact (congrFun (LinearMap.mem_ker.1 hu.2) a).symm
    rw [e] at h2
    exact h2
  -- the family of minors
  let 𝒯 : Finset (Finset (Fin δ ⊕ Fin δ')) := Finset.univ.filter fun T =>
    T.card = q + q ∧ T.toRight.card ≤ r ∧ δ ≤ q + q + r
  have h𝒯 : ∀ T ∈ 𝒯, T.card = q + q := fun T hT => (Finset.mem_filter.1 hT).2.1
  let C : 𝒯 → Ch q → ℂ := fun T => ovl q n fun j => bvec g (cols T.1 (h𝒯 T.1 T.2) j)
  refine ⟨𝒯, inferInstance, C, ?_, fun T => rank_ovl_cols g T.1 (h𝒯 T.1 T.2), ?_⟩
  · rw [Fintype.card_coe, two_mul q]
    by_cases hc : δ ≤ q + q + r
    · exact card_le_sum hc (by omega) 𝒯 fun T hT =>
        ⟨h𝒯 T hT, (Finset.mem_filter.1 hT).2.2.1⟩
    · have : 𝒯 = ∅ := Finset.filter_eq_empty_iff.2 fun T _ h => hc h.2.2
      simp [this]
  intro v hv
  let y : ((Fin δ ⊕ Fin δ') ⊕ Fin n) ⊕ Fin t → Co q n → ℂ :=
    Sum.elim (bvec g) (fun k => (h k : Co q n → ℂ))
  let K : Fin (q + q + n) → Finset (((Fin δ ⊕ Fin δ') ⊕ Fin n) ⊕ Fin t) := fun j =>
    if v j ∈ U then
      (Finset.univ.image fun d => Sum.inl (Sum.inl (Sum.inl d))) ∪ Finset.univ.image Sum.inr
    else Finset.univ.image Sum.inl
  refine mem_span_of_multilinear (ovl q n).toMultilinearMap y K v (fun j => ?_) _ fun σ hσ => ?_
  · by_cases hj : v j ∈ U
    · let c := b.repr ⟨φ ⟨v j, hj⟩, LinearMap.mem_range_self φ _⟩
      have hc : ∑ k, c k • (b k : Fin n → ℂ) = πF (v j) := by
        have := congrArg Subtype.val (b.sum_repr ⟨φ ⟨v j, hj⟩, LinearMap.mem_range_self φ _⟩)
        rw [Submodule.coe_sum] at this
        exact this
      have hu : v j - ∑ k, c k • (h k : Co q n → ℂ) ∈ U0 := by
        refine ⟨sub_mem hj (sum_mem fun k _ => U.smul_mem _ (h k).2), ?_⟩
        have e : ∀ k, πF (h k : Co q n → ℂ) = (b k : Fin n → ℂ) := hh
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum, map_smul, e, hc,
          sub_self]
      have hK : K j = (Finset.univ.image fun d => Sum.inl (Sum.inl (Sum.inl d)))
          ∪ Finset.univ.image Sum.inr := ite_eq_left hj
      rw [← sub_add_cancel (v j) (∑ k, c k • (h k : Co q n → ℂ)), hK]
      refine add_mem (Submodule.span_mono ?_ (hU0 hu))
        (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · rintro _ ⟨d, rfl⟩
        exact ⟨Sum.inl (Sum.inl (Sum.inl d)), by simp, rfl⟩
      · exact ⟨Sum.inr k, by simp, rfl⟩
    · have hK : K j = Finset.univ.image Sum.inl := ite_eq_right hj
      have : y '' (K j : Set _) = Set.range (bvec g) := by
        rw [hK, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
        rfl
      rw [this, he]
      trivial
  change ovl q n (fun j => y (σ j)) ∈ _
  by_cases hinj : Function.Injective σ
  swap
  · rw [(ovl q n).map_eq_zero_of_not_injective (fun j => y (σ j))
      fun h => hinj (Function.Injective.of_comp (f := y) h)]
    exact Submodule.zero_mem _
  -- enough columns come from the basis of `D0`
  let Sg := Finset.univ.filter fun j => v j ∈ U
  let Z := Finset.univ.filter fun j => ∃ d, σ j = Sum.inl (Sum.inl (Sum.inl d))
  have hSg : q + q + n ≤ Sg.card + r := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j => v j ∈ U
    have h2 : (Finset.univ.filter fun j => v j ∉ U).card ≤ r := by
      refine le_trans (le_of_eq ?_) hv
      rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change q + q + n ≤ (Finset.univ.filter fun j => v j ∈ U).card + r
    omega
  have hZ : Sg.card ≤ Z.card + t := by
    have h1 : (Sg \ Z).card ≤ t := by
      refine le_trans (Finset.card_le_card_of_injOn σ (t := Finset.univ.image
        fun k : Fin t => (Sum.inr k : ((Fin δ ⊕ Fin δ') ⊕ Fin n) ⊕ Fin t)) ?_ hinj.injOn)
        (le_trans Finset.card_image_le (by simp))
      intro j hj
      obtain ⟨hjS, hjZ⟩ := Finset.mem_sdiff.1 hj
      have hjU : v j ∈ U := (Finset.mem_filter.1 hjS).2
      have hσj : σ j ∈ (Finset.univ.image fun d => Sum.inl (Sum.inl (Sum.inl d)))
          ∪ Finset.univ.image Sum.inr := by
        simpa only [K, ite_eq_left hjU] using hσ j
      rcases Finset.mem_union.1 hσj with h | h
      · obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, d, hd.symm⟩) hjZ
      · exact h
    have h2 := Finset.card_le_card_sdiff_add_card (s := Sg) (t := Z)
    omega
  let K' : Fin (q + q + n) → Finset ((Fin δ ⊕ Fin δ') ⊕ Fin n) := fun j =>
    Finset.univ.filter fun κ => j ∈ Z → y (σ j) = bvec g κ ∧ ∃ d, κ = Sum.inl (Sum.inl d)
  refine mem_span_of_multilinear (ovl q n).toMultilinearMap (bvec g) K' (fun j => y (σ j))
    (fun j => ?_) _ fun τ hτ => ?_
  · by_cases hj : j ∈ Z
    · obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hj).2
      refine Submodule.subset_span ⟨Sum.inl (Sum.inl d), ?_, by rw [hd]; rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => ⟨by rw [hd]; rfl, d, rfl⟩⟩
    · have : (↑(K' j) : Set ((Fin δ ⊕ Fin δ') ⊕ Fin n)) = Set.univ := by
        ext κ
        simp [K', hj]
      rw [this, Set.image_univ, he]
      trivial
  refine ovl_bvec_mem (r := r) (t := t) g ht hδ τ ?_ _ fun T hT h1 h2 => ?_
  · have : Z.card ≤ (Finset.univ.filter fun j => ∃ d, τ j = Sum.inl (Sum.inl d)).card := by
      refine Finset.card_le_card fun j hj => ?_
      have h := (Finset.mem_filter.1 (hτ j)).2 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩
    omega
  · exact Submodule.subset_span ⟨⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT, h1, h2⟩⟩, rfl⟩

end Results.Wall.ListRankAux

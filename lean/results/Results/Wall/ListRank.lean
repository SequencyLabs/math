import Results.Wall.Fields
import Results.Wall.ListRank.Coord

/-! Package A20: a list of determinants has small Schmidt rank. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open ListRankAux

/-- The overlaps with the determinants of the chosen modes of a vector of a list space form a matrix
of small rank. -/
theorem list_rank {q n K r : ℕ} {A B : Fin q → Fin 8 → Orbital} {F : Fin n → Orbital}
    (ho : Orthonormal ℂ (Sum.elim (Sum.elim (fun x : Fin q × Fin 8 => A x.1 x.2)
      (fun x : Fin q × Fin 8 => B x.1 x.2)) F))
    (u : Fin K → Fin (q + q + n) → Orbital) (hu : ∀ i, Orthonormal ℂ (u i)) (ρ : Fin K → ℕ)
    (hρ : ∀ i, ρ i ≤ r) {w : Sec (q + q + n)} (hw : w ∈ listSpace u ρ) :
    (Matrix.of fun i l : Fin q → Fin 8 => (inner ℂ (slater (Fin.append (Fin.append
        (fun j => A j (i j)) (fun j => B j (l j))) F)) w : ℂ)).rank
      ≤ K * (∑ l ∈ Finset.range (min r (2 * q) + 1),
          (16 * q).choose l * (2 * q + r).choose (2 * q - l)) * 4 ^ q := by
  classical
  -- the coordinates of a one-electron vector
  let vec : Co q n → Orbital := Sum.elim (Sum.elim (fun x : Fin q × Fin 8 => A x.1 x.2)
      (fun x : Fin q × Fin 8 => B x.1 x.2)) F
  let col : Orbital →ₗ[ℂ] (Co q n → ℂ) := LinearMap.pi fun z => (innerSL ℂ (vec z)).toLinearMap
  let Φ : Ch q → Fin (q + q + n) → Orbital := fun p =>
    Fin.append (Fin.append (fun j => A j (p.1 j)) (fun j => B j (p.2 j))) F
  have hΦ : ∀ p a, Φ p a = vec (row p a) := by
    intro p a
    refine Fin.addCases (fun a => ?_) (fun k => ?_) a
    · simp only [Φ, row, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
        simp only [modeRow, Fin.append_left, Fin.append_right, vec, Sum.elim_inl, Sum.elim_inr]
    · simp only [Φ, row, Fin.append_right, vec, Sum.elim_inr]
  let L : Sec (q + q + n) →L[ℂ] (Ch q → ℂ) :=
    ContinuousLinearMap.pi fun p => innerSL ℂ (slater (Φ p) : Sec (q + q + n))
  have hL : ∀ φ : Fin (q + q + n) → Orbital,
      L (slater φ) = ovl q n (fun j => col (φ j)) := by
    intro φ
    funext p
    rw [ovl_apply]
    refine (inner_slater (Φ p) φ).trans (congrArg Matrix.det ?_)
    ext a j
    simp only [Matrix.of_apply, hΦ]
    rfl
  -- one space of the list
  have hdim : ∀ k, Module.finrank ℂ ((Submodule.span ℂ (Set.range (u k))).map col)
      ≤ q + q + n := by
    intro k
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range (u k))
    refine le_trans (Submodule.finrank_map_le _ _) (le_trans (finrank_range_le_card (u k)) ?_)
    rw [Fintype.card_fin]
  have hcore := fun k => core q n r ((Submodule.span ℂ (Set.range (u k))).map col) (hdim k)
  choose ν fν C hcard hrank hmem using hcore
  let Cs : (Σ k, ν k) → Ch q → ℂ := fun x => C x.1 x.2
  let W : Submodule ℂ (Ch q → ℂ) := Submodule.span ℂ (Set.range Cs)
  have hW : listSpace u ρ ≤ W.comap L.toLinearMap := by
    have (k : Fin K) := FiniteDimensional.span_of_finite ℂ (Set.finite_range (u k))
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun k => ?_)
      ((Submodule.isClosed_of_finiteDimensional W).preimage L.continuous)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have h1 : {j | col (φ j) ∉ (Submodule.span ℂ (Set.range (u k))).map col}.ncard ≤ r := by
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (le_trans hφ (hρ k))
      intro j hj hmemj
      exact hj (Submodule.mem_map_of_mem hmemj)
    have h2 := hmem k (fun j => col (φ j)) h1
    rw [← hL] at h2
    change L (slater φ) ∈ W
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨⟨k, x⟩, rfl⟩
  have hLw : L w ∈ W := hW hw
  -- the matrix
  let toM : (Ch q → ℂ) →ₗ[ℂ] Matrix (Fin q → Fin 8) (Fin q → Fin 8) ℂ :=
    (LinearEquiv.curry ℂ ℂ (Fin q → Fin 8) (Fin q → Fin 8)).toLinearMap
  have hM : toM (L w) ∈ Submodule.span ℂ (Set.range fun x => toM (Cs x)) := by
    have h := Submodule.mem_map_of_mem (f := toM) hLw
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  refine le_trans (rank_le_of_mem_span _ hM) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _ (4 ^ q)
    fun x _ => hrank x.1 x.2) ?_
  rw [smul_eq_mul, Finset.card_univ, Fintype.card_sigma]
  refine Nat.mul_le_mul_right _ (le_trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => hcard k) ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Results.Wall

/-
D69N formalization, the route to `WitnessHartree`: node C4, auxiliary file: the mass of the pieces
of a ground state.  Everything here is proved.
-/
module

public import D69N.Route.BranchH1
public import D69N.Route.LocalEquationAuxTail
public import D69N.Route.ProductUpper
public import D69N.Route.SliceTransfer
public import D69N.Route.UnionMargins
public import D69N.Route.Wedge

/-!
# Node C4: the mass of the pieces of a ground state

Part (i), non-neutral pieces.  By the first identity of A7, summed over the spins, the excess energy
of a piece `Φ_lab` is the gradient term `½ ∑ ∫ |∂X_lab|² |Φ|²`; M8 bounds it below by
`c₁ M_lab ‖Φ_lab‖²`, `M_lab` the misplaced charge, up to an error that M7 and the choice of the
radius make small (`C4.ramp_bound`, `C4.nonneutral_le`).

Part (iii), neutral pieces.  They are permutations of each other, so they have the same mass
(`C4.nSq_branch_eq`); there are `binom(Z, Z₁)` of them (`C4.card_neutralLab`) and all pieces
together have mass `1` (`C4.abs_choose_mul_sub_one_le`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N.C4

variable {n m k r : ℕ}

/-! ## Part (i): the mass on the ramps bounds the misplaced charge -/

/-- The excited mass of an `L²` function is nonnegative. -/
theorem excOn_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {S : Finset (Fin n)} (h : S.card = k)
    {J : Wavefn n} (hJ : L2 J) : 0 ≤ excOn u S h J :=
  Finset.sum_nonneg fun t' _ => integral_nonneg_of_ae (by
    filter_upwards [ae_l2_fibre S h hJ t'] with z hz
    exact C1.defect_nonneg hu hz)

/-- The pieces of an `L²` function are in `L²`. -/
theorem l2_branch {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}
    (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) {Ψ : Wavefn n} (hΨ : L2 Ψ) :
    L2 (branch χ lab Ψ) := fun s =>
  ResponseProps.memLp_bdd_mul (isMult_wt hχ lab).smooth.continuous (isMult_wt hχ lab).bdd (hΨ s)

/-- **M8, M7, A7, A8 give part (i) of C4** for a ground state of an array and any labelling: the
misplaced charge of a piece is bounded by the mass of the state on the ramps of the partition. -/
theorem ramp_bound (q : Quality) (hq : q.Ok) :
    ∃ C c₁ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ ∀ (A : Arr) (b η d row μ : ℝ) (w : E3 → ℝ)
      (χ : Option (Fin A.m) → E3 → ℝ), ArrayHyp q C A b η d row μ w χ →
      ∀ (n : ℕ), A.Ztot = n → ∀ (Φ : H1State n),
      energy (1 / 2) 1 (ofFinset A.tot) Φ = gsE n A.tot * Φ.normSq →
      ∀ lab : Fin n → Option (Fin A.m),
      (c₁ * A.misplaced lab - 2 * C * A.m * (b ^ 4 * row ^ 2 + η)) * nSq (branch χ lab Φ.ψ)
        ≤ 1 / 2 * ∑ s, ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
  obtain ⟨C, c₁, hC, hc, H⟩ := M8_BranchH1_holds q hq
  refine ⟨max C 16, c₁, le_max_of_le_left hC, hc, fun A b η d row μ w χ hA n hn Φ hΦ lab => ?_⟩
  subst hn
  have hb : 0 < b := by
    have := (le_max_right C 16).trans hA.b_ge
    linarith
  have hr := hA.ok.row_nonneg
  have hA' : ArrayHyp q C A b η d row μ w χ :=
    { hA with
      b_ge := (le_max_left _ _).trans hA.b_ge
      d_ge := (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le).trans hA.d_ge
      row_small := le_trans (by gcongr; exact le_max_left _ _) hA.row_small }
  have hd : 16 * b ≤ d := (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le).trans hA.d_ge
  obtain ⟨-, hup⟩ := M7_ProductUpper_of A5_Wedge_holds q A b η d row w hq hA.ok hb hd hA.kernel
  have hpot : coulOn A.tot (Finset.univ : Finset (Fin A.Ztot))
      = labPot (fun _ => A.tot) (allPairs A.Ztot) (nucRep A.tot) :=
    funext (A8.coulOn_univ_eq_labPot A.tot)
  have hm := isMult_wt hA.part lab
  have hdf := hm.smooth.differentiable (by simp)
  -- the energy of the components of the piece
  have key : ∀ s, sform (coulOn A.tot Finset.univ) (ResponseProps.mulR hm (A8.comp Φ s))
      = gsE A.Ztot A.tot * (ResponseProps.mulR hm (A8.comp Φ s)).nSq
        + 1 / 2 * ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
    intro s
    have e3 := A8.weakEq_comp A.tot Φ hΦ s
    rw [hpot] at e3 ⊢
    have h1 := A7_first e3 hm.smooth (g := ResponseProps.mulR hm (A8.comp Φ s))
      ⟨max hm.bdd.choose hm.bdd'.choose, fun x =>
        ⟨(hm.bdd.choose_spec x).trans (le_max_left _ _), fun l c => by
          rw [ResponseProps.partialDeriv_ofReal hdf, Complex.norm_real]
          exact (hm.bdd'.choose_spec l c x).trans (le_max_right _ _)⟩⟩ .rfl
    simp only [A4.partialDeriv_wt hA.part.smooth, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact sub_eq_iff_eq_add'.1 h1
  have h := H A b η d row μ w χ hA' A.Ztot lab Φ (fun s => ResponseProps.mulR hm (A8.comp Φ s))
    fun _ _ => rfl
  have hn : ∑ s, (ResponseProps.mulR hm (A8.comp Φ s)).nSq = nSq (branch χ lab Φ.ψ) := rfl
  have hdeb : 0 ≤ mean (branch χ lab Φ.ψ) (fun x => ∑ j, debit χ (x j)) := by
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun x => ?_
    refine mul_nonneg (Finset.sum_nonneg fun j _ => ?_) (sq_nonneg _)
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun o _ => sq_nonneg _)
  have hexc : 0 ≤ A.excBr lab (branch χ lab Φ.ψ) := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs with hk
    · exact excOn_nonneg (hA.ok.cell i).frame hk (l2_branch hA.part lab Φ.ψ_memLp)
    · exact le_rfl
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, hn, sub_self, mul_zero, zero_mul,
    add_zero] at h
  have hN : 0 ≤ nSq (branch χ lab Φ.ψ) := C1.nSq_nonneg _
  have hη := hA.η_nonneg
  set S := ∑ s, ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2 with hS
  set B := b ^ 4 * row ^ 2 + η with hB
  have hB0 : 0 ≤ B := by positivity
  have hBη : η ≤ B := le_add_of_nonneg_left (by positivity)
  have hC1 : C ≤ max C 16 := le_max_left _ _
  have hC2 : 1 ≤ max C 16 := hC.trans hC1
  have k1 : C * A.m * B ≤ max C 16 * A.m * B := by gcongr
  have k2 : A.m * η ≤ max C 16 * A.m * B := by
    calc (A.m : ℝ) * η ≤ 1 * A.m * B := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr
  have k3 : gsE A.Ztot A.tot * nSq (branch χ lab Φ.ψ)
      ≤ (A.W w + A.m * η) * nSq (branch χ lab Φ.ψ) := mul_le_mul_of_nonneg_right hup hN
  have k4 := mul_le_mul_of_nonneg_right k1 hN
  have k5 := mul_le_mul_of_nonneg_right k2 hN
  have k6 := mul_nonneg hc.le hexc
  nlinarith

/-- **The mass of a non-neutral piece.**  Let `A` be the array of two cells, `Φ` a ground state and
`T` a bound of its mass on `far (b/2) j`, for every electron `j`.  If the error terms of M8 are at
most `c₁/2`, then `c₁ ‖Φ_lab‖² ≤ 3 Z (A₀/b²) T` for every labelling that is not neutral. -/
theorem nonneutral_le {Y₁ Y₂ : Finset E3} {Z₁ Z₂ r₁ r₂ : ℕ} {û₁ : Fin (r₁ + 1) → Wavefn Z₁}
    {û₂ : Fin (r₂ + 1) → Wavefn Z₂} {e₁ e₂ R A₀ b c₁ E T : ℝ} {χ : Option (Fin 2) → E3 → ℝ}
    (hχ : IsPartition A₀ b (sites2 R) χ) {Φ : H1State (Z₁ + Z₂)}
    {lab : Fin (Z₁ + Z₂) → Option (Fin 2)} (hlab : ¬NeutralLab Z₁ Z₂ lab) (hc : 0 < c₁)
    (hE : E ≤ c₁ / 2)
    (h : (c₁ * (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).misplaced lab - E)
        * nSq (branch χ lab Φ.ψ)
      ≤ 1 / 2 * ∑ s, ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2)
    (hT : ∀ j, ∑ s, ∫ x in far (sites2 R) (b / 2) j, ‖Φ.ψ s x‖ ^ 2 ≤ T) :
    c₁ * nSq (branch χ lab Φ.ψ) ≤ 3 * (Z₁ + Z₂ : ℕ) * (A₀ / b ^ 2) * T := by
  have hM : 1 ≤ (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).misplaced lab := by
    have h1 : (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).misplaced lab
        = (grp lab none).card + (|((grp lab (some 0)).card : ℝ) - Z₁|
          + |((grp lab (some 1)).card : ℝ) - Z₂|) :=
      congrArg (((grp lab none).card : ℝ) + ·)
        (Fin.sum_univ_two fun i : Fin 2 => |((grp lab (some i)).card : ℝ)
          - (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).Z i|)
    rw [h1]
    have h0 : (0 : ℝ) ≤ (grp lab none).card := Nat.cast_nonneg _
    have h2 : ∀ a c : ℕ, a ≠ c → (1 : ℝ) ≤ |(a : ℝ) - c| := fun a c hac => by
      have h3 : ((a : ℤ) - c) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hac)
      exact_mod_cast Int.one_le_abs h3
    rcases not_and_or.1 hlab with h3 | h3
    · linarith [h2 _ _ h3, abs_nonneg (((grp lab (some 1)).card : ℝ) - Z₂)]
    · linarith [h2 _ _ h3, abs_nonneg (((grp lab (some 0)).card : ℝ) - Z₁)]
  have hN : 0 ≤ nSq (branch χ lab Φ.ψ) := C1.nSq_nonneg _
  have hB : 0 ≤ A₀ / b ^ 2 := const_nonneg hχ
  have h1 : ∑ s, ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2
      ≤ 3 * (Z₁ + Z₂ : ℕ) * (A₀ / b ^ 2) * T := by
    calc ∑ s, ∑ j, ∑ a, ∫ x, A4.dwt χ lab j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2
        ≤ ∑ s, ∑ j, ∑ _a : Fin 3, A₀ / b ^ 2 * ∫ x in far (sites2 R) (b / 2) j, ‖Φ.ψ s x‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
            integral_dwt_le hχ lab j a (Φ.ψ_memLp s)
      _ = 3 * (A₀ / b ^ 2) * ∑ j, ∑ s, ∫ x in far (sites2 R) (b / 2) j, ‖Φ.ψ s x‖ ^ 2 := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.mul_sum]
          push_cast
          simp only [mul_assoc]
      _ ≤ 3 * (A₀ / b ^ 2) * ∑ _j : Fin (Z₁ + Z₂), T := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hT j) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2 : c₁ / 2 * nSq (branch χ lab Φ.ψ)
      ≤ (c₁ * (pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ e₁ e₂ R).misplaced lab - E)
        * nSq (branch χ lab Φ.ψ) := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    linarith [mul_le_mul_of_nonneg_left hM hc.le]
  linarith

/-! ## Part (iii): the neutral pieces -/

/-- All neutral pieces of an antisymmetric function have the same mass. -/
theorem nSq_branch_eq {Z₁ Z₂ : ℕ} {lab lab' : Fin (Z₁ + Z₂) → Option (Fin 2)}
    (h : NeutralLab Z₁ Z₂ lab) (h' : NeutralLab Z₁ Z₂ lab') (χ : Option (Fin 2) → E3 → ℝ)
    {Φ : Wavefn (Z₁ + Z₂)} (hΦ : Antisymm Φ) :
    nSq (branch χ lab' Φ) = nSq (branch χ lab Φ) := by
  obtain ⟨π, rfl⟩ := h.exists_perm h'
  refine (Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) _ _ fun s => ?_).symm
  have h1 := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin (Z₁ + Z₂) => E3) π).symm.integral_comp'
    fun x : Pos (Z₁ + Z₂) => ‖branch χ (lab ∘ π) Φ (s ∘ π) x‖ ^ 2
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h1
  have h2 := branch_comp_perm χ lab hΦ π s x
  have h3 : ‖branch χ (lab ∘ π) Φ (s ∘ π) (x ∘ π)‖ = ‖branch χ lab Φ s x‖ := by
    rw [h2, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  exact congrArg (· ^ 2) h3.symm

/-- There are `binom(Z₁ + Z₂, Z₁)` neutral labellings. -/
theorem card_neutralLab (Z₁ Z₂ : ℕ) :
    (Finset.univ.filter (NeutralLab (n := Z₁ + Z₂) Z₁ Z₂)).card = (Z₁ + Z₂).choose Z₁ := by
  have h : (Finset.powersetCard Z₁ (Finset.univ : Finset (Fin (Z₁ + Z₂)))).card
      = (Z₁ + Z₂).choose Z₁ := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h]
  refine Finset.card_bij' (fun lab _ => grp lab (some 0))
    (fun S _ j => if j ∈ S then some 0 else some 1) ?_ ?_ ?_ ?_
  · intro lab hlab
    exact Finset.mem_powersetCard_univ.2 (Finset.mem_filter.1 hlab).2.1
  · intro S hS
    have hc := Finset.mem_powersetCard_univ.1 hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · have e : grp (fun j => if j ∈ S then some (0 : Fin 2) else some 1) (some 0) = S := by
        ext j
        by_cases hj : j ∈ S <;> simp [grp, hj]
      rw [e, hc]
    · have e : grp (fun j => if j ∈ S then some (0 : Fin 2) else some 1) (some 1) = Sᶜ := by
        ext j
        by_cases hj : j ∈ S <;> simp [grp, hj]
      rw [e, Finset.card_compl, hc, Fintype.card_fin, Nat.add_sub_cancel_left]
  · intro lab hlab
    have hn := (Finset.mem_filter.1 hlab).2
    funext j
    have h0 : j ∉ grp lab none := by rw [hn.grp_none]; exact Finset.notMem_empty j
    match e : lab j with
    | none => exact absurd (by simp [grp, e]) h0
    | some 0 => simp [grp, e]
    | some 1 => simp [grp, e]
  · intro S _
    ext j
    by_cases hj : j ∈ S <;> simp [grp, hj]

/-- **Mass of the neutral pieces.**  If the non-neutral pieces of a normalised state have total mass
at most `ε`, then `|binom(Z, Z₁) ‖Φ_lab‖² - 1| ≤ ε` for every neutral labelling. -/
theorem abs_choose_mul_sub_one_le {Z₁ Z₂ : ℕ} {A₀ b ε : ℝ} {y : Fin 2 → E3}
    {χ : Option (Fin 2) → E3 → ℝ} (hχ : IsPartition A₀ b y χ) {Φ : Wavefn (Z₁ + Z₂)}
    (hΦ : L2 Φ) (ha : Antisymm Φ) (h1 : nSq Φ = 1)
    (hε : ∑ lab with ¬NeutralLab Z₁ Z₂ lab, nSq (branch χ lab Φ) ≤ ε)
    {lab : Fin (Z₁ + Z₂) → Option (Fin 2)} (hlab : NeutralLab Z₁ Z₂ lab) :
    |((Z₁ + Z₂).choose Z₁ : ℝ) * nSq (branch χ lab Φ) - 1| ≤ ε := by
  have h2 := nSq_eq_sum_branch hχ (Ψ := Φ) fun s => integrable_sq (hΦ s)
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (NeutralLab Z₁ Z₂),
    Finset.sum_congr rfl (fun lab' h' => nSq_branch_eq hlab (Finset.mem_filter.1 h').2 χ ha),
    Finset.sum_const, card_neutralLab, nsmul_eq_mul] at h2
  have h3 : 0 ≤ ∑ lab with ¬NeutralLab Z₁ Z₂ lab, nSq (branch χ lab Φ) :=
    Finset.sum_nonneg fun _ _ => C1.nSq_nonneg _
  rw [abs_le]
  constructor <;> linarith

end D69N.C4

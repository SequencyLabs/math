/-
D69N formalization, the route to `WitnessHartree`: node C2 of `BLUEPRINT.md`, comparison of finite
rank for two distant units, from the nodes M2, M6, M7 (visible hypotheses).
-/
module

public import D69N.Route.UnionGroundAux
public import D69N.Route.UnionMargins
public import D69N.Route.Kernel
public import D69N.Route.Localisation

/-!
# Node C2: two distant units, a gap above finitely many states

`C2_of`: let `Y₁`, `Y₂` be good units with `Z₁`, `Z₂` electrons and `r₁ + 1`, `r₂ + 1` ground states
on the window `[lo, hi]`.  There are `γ > 0` and `b₁` such that for all natural `b ≥ b₁` there are
`K` and `(r₁ + 1)(r₂ + 1)` functions `ξ ∈ L²` with
`form_Y(Φ) ≥ (E_Y(Z) + γ) ‖Φ‖² - K ∑ |⟨ξ, Φ⟩|²` for all states `Φ` of `Z = Z₁ + Z₂` electrons,
`Y = Y₁ ∪ (Y₂ + b⁸ e₃)`.

## Proof

* `exists_pairCells`, `pairArr_hyp` (from the file of C1): the two units, cut off at radius `b`,
  form an array of two cells that satisfies the hypotheses of M6 and M7.
* `C2.nSq_branch_le`: in the branch `Ψ_lab` of a neutral labelling, with `Z₁` electrons `S` at the
  first and `Z₂` electrons `T` at the second cell, Bessel's inequality in both groups gives
  `‖Ψ_lab‖² ≤ exc_S + exc_T + ∑_{ij} |⟨û_i ⊗ ŵ_j, Ψ_lab⟩|²` (`C2.le_excOn_add_excOn`).  By the
  antisymmetry of `Ψ` the overlaps agree up to a sign with those for one fixed labelling `lab₀`
  (`C2.norm_ovl_branch_eq`), that is with `⟨ξ_{ij}, Ψ⟩`, `ξ_{ij} = χ_{lab₀} (û_i ⊗ ŵ_j)` (`C2.xi`).
  In a labelling that is not neutral the misplaced charge is at least `1`.
* Summed over the labellings: `‖Ψ‖² ≤ 𝒩(Ψ) + 𝓜(Ψ) + N ∑_{ij} |⟨ξ_{ij}, Ψ⟩|²`, `N` the number of
  labellings (`C2.nSq_le_exc_add_mis`).  M6 with `n = Z` bounds `form_Y(Ψ)` below by
  `(W - O(δ)) ‖Ψ‖² + c₁ (𝒩(Ψ) + 𝓜(Ψ))`, and M7 gives `E_Y(Z) ≤ W + O(δ)`.  For small `δ` this is
  the claim for `Ψ ∈ C_c^∞`, with `γ = c₁/2` and `K = c₁ N`.
* Both sides are continuous in the norm of `H¹`, and `C_c^∞` is dense (`C2.of_core`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {k l n p q : ℕ}

namespace C2

/-! ## One labelling suffices -/

/-- Exchange of electrons: for two divisions `e`, `e₀` into blocks and labellings that agree on the
blocks, the overlaps of `a ⊗ b` with the pieces of an antisymmetric function agree up to a sign. -/
theorem norm_ovl_branch_eq {m : ℕ} (χ : Option (Fin m) → E3 → ℝ) {lab lab₀ : Fin n → Option (Fin m)}
    (e e₀ : Fin k ⊕ Fin l ≃ Fin n) (h : ∀ c, lab (e c) = lab₀ (e₀ c)) {Ψ : Wavefn n}
    (hΨ : Antisymm Ψ) (a : Wavefn k) (b : Wavefn l) :
    ‖ovl (wt e a b) (branch χ lab Ψ)‖ = ‖ovl (wt e₀ a b) (branch χ lab₀ Ψ)‖ := by
  let π : Equiv.Perm (Fin n) := e₀.symm.trans e
  have hπ : ∀ c, π (e₀ c) = e c := fun c => congrArg e (e₀.symm_apply_apply c)
  have h0 : lab₀ = lab ∘ π := by
    funext j
    obtain ⟨c, rfl⟩ := e₀.surjective j
    rw [Function.comp_apply, hπ, h]
  have h1 : ∀ s x, wt e₀ a b (s ∘ π) (x ∘ π) = wt e a b s x := fun s x => by
    have e1 : spL e₀ (s ∘ π) = spL e s := funext fun i => congrArg s (hπ _)
    have e2 : spR e₀ (s ∘ π) = spR e s := funext fun i => congrArg s (hπ _)
    have e3 : resL e₀ (x ∘ π) = resL e x := funext fun i => congrArg x (hπ _)
    have e4 : resR e₀ (x ∘ π) = resR e x := funext fun i => congrArg x (hπ _)
    rw [wt, wt, tens, tens, e1, e2, e3, e4]
  have h2 : ovl (wt e₀ a b) (branch χ lab₀ Ψ)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * ovl (wt e a b) (branch χ lab Ψ) := by
    rw [ovl, ← (π.arrowCongr (Equiv.refl (Fin 2))).symm.sum_comp, ovl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_comp_perm π, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h3 : (π.arrowCongr (Equiv.refl (Fin 2))).symm s = s ∘ π := rfl
    simp only [h3, h1]
    rw [h0, branch_comp_perm χ lab hΨ]
    ring
  rw [h2, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h3 | h3 <;> simp [h3]

/-- The labelling of `k + l` electrons with the first `k` at the site `0`, the others at the site
`1`. -/
def lab₀ (k l : ℕ) (j : Fin (k + l)) : Option (Fin 2) :=
  Sum.elim (fun _ => some 0) (fun _ => some 1) (finSumFinEquiv.symm j)

/-- The function `ξ = ∏_j χ_{lab₀ j}(x_j) (a ⊗ b)`, `lab₀` the fixed neutral labelling. -/
noncomputable def xi (χ : Option (Fin 2) → E3 → ℝ) (a : Wavefn k) (b : Wavefn l) : Wavefn (k + l) :=
  branch χ (lab₀ k l) (wt finSumFinEquiv a b)

/-- A piece of an `L²` function is in `L²`: the partition of unity is bounded by `1`. -/
theorem L2_branch {m : ℕ} {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}
    (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) {f : Wavefn n} (hf : L2 f) :
    L2 (branch χ lab f) := fun s => by
  have h1 : Continuous fun x => ((A4.wt χ lab x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (A4.contDiff_wt hχ.smooth lab).continuous
  refine (hf s).of_le (h1.aestronglyMeasurable.mul (hf s).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  have h2 : ‖((A4.wt χ lab x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← A4.sum_wt_sq hχ x]
    exact Finset.single_le_sum (f := fun lab => A4.wt χ lab x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ lab)
  rw [A4.branch_eq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- `⟨ξ, Ψ⟩` is the overlap of `a ⊗ b` with the piece of `Ψ` for `lab₀`. -/
theorem ovl_xi (χ : Option (Fin 2) → E3 → ℝ) (a : Wavefn k) (b : Wavefn l) (Ψ : Wavefn (k + l)) :
    ovl (xi χ a b) Ψ = ovl (wt finSumFinEquiv a b) (branch χ (lab₀ k l) Ψ) := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
  simp only [xi, branch, map_mul, Complex.conj_ofReal]
  ring

/-! ## The lower bound for the excited mass and the misplaced charge -/

section Branch
variable {y : Fin 2 → E3} {Y : Fin 2 → Finset E3} {Z r : Fin 2 → ℕ}
  {u : ∀ i, Fin (r i + 1) → Wavefn (Z i)} {e : Fin 2 → ℝ} {A₀ b : ℝ}
  {χ : Option (Fin 2) → E3 → ℝ}

/-- **One branch.**  For every labelling
`‖Ψ_lab‖² ≤ exc(Ψ_lab) + M_lab ‖Ψ_lab‖² + ∑_{ij} |⟨ξ_{ij}, Ψ⟩|²`. -/
theorem nSq_branch_le (hu : ∀ i, Frame (u i)) {Ψ : Wavefn (Z 0 + Z 1)} (hΨ : Antisymm Ψ)
    {lab : Fin (Z 0 + Z 1) → Option (Fin 2)} (hs : Smooth (branch χ lab Ψ)) :
    nSq (branch χ lab Ψ) ≤ (⟨2, y, Y, Z, r, u, e⟩ : Arr).excBr lab (branch χ lab Ψ)
      + (⟨2, y, Y, Z, r, u, e⟩ : Arr).misplaced lab * nSq (branch χ lab Ψ)
      + ∑ i, ∑ j, ‖ovl (xi χ (u 0 i) (u 1 j)) Ψ‖ ^ 2 := by
  have hsum : 0 ≤ ∑ i, ∑ j, ‖ovl (xi χ (u 0 i) (u 1 j)) Ψ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ := C1.nSq_nonneg (branch χ lab Ψ)
  have hmis : (⟨2, y, Y, Z, r, u, e⟩ : Arr).misplaced lab = (grp lab none).card
      + (|((grp lab (some 0)).card : ℝ) - Z 0| + |((grp lab (some 1)).card : ℝ) - Z 1|) :=
    congrArg _ (Fin.sum_univ_two fun i : Fin 2 => |((grp lab (some i)).card : ℝ) - Z i|)
  by_cases h : NeutralLab (Z 0) (Z 1) lab
  · obtain ⟨h0, h1⟩ := h
    have hexc : (⟨2, y, Y, Z, r, u, e⟩ : Arr).excBr lab (branch χ lab Ψ)
        = excOn (u 0) (grp lab (some 0)) h0 (branch χ lab Ψ)
          + excOn (u 1) (grp lab (some 1)) h1 (branch χ lab Ψ) := by
      refine (Fin.sum_univ_two fun i : Fin 2 => if h : (grp lab (some i)).card = Z i then
        excOn (u i) (grp lab (some i)) h (branch χ lab Ψ) else 0).trans ?_
      rw [dite_eq_left h0, dite_eq_left h1]
    have hd : Disjoint (grp lab (some 0)) (grp lab (some 1)) := by
      refine Finset.disjoint_left.2 fun j hj hj' => ?_
      have h2 := (Finset.mem_filter.1 hj).2.symm.trans (Finset.mem_filter.1 hj').2
      exact absurd h2 (by decide)
    obtain ⟨E, e0, e1⟩ := exists_blocks h0 h1 rfl hd
    have hlab : ∀ c, lab (E c) = lab₀ (Z 0) (Z 1) (finSumFinEquiv c) := by
      intro c
      rw [lab₀, Equiv.symm_apply_apply]
      rcases c with i | i
      · rw [e0]
        exact (Finset.mem_filter.1 ((grp lab (some 0)).orderIsoOfFin h0 i).2).2
      · rw [e1]
        exact (Finset.mem_filter.1 ((grp lab (some 1)).orderIsoOfFin h1 i).2).2
    have h2 := le_excOn_add_excOn E h0 h1 e0 e1 (hu 0) (hu 1) hs.l2
    have hm0 : 0 ≤ (⟨2, y, Y, Z, r, u, e⟩ : Arr).misplaced lab := by
      rw [hmis]
      positivity
    simp only [norm_ovl_branch_eq χ E finSumFinEquiv hlab hΨ, ← ovl_xi] at h2
    rw [hexc]
    linarith [mul_nonneg hm0 hJ]
  · have hexc : 0 ≤ (⟨2, y, Y, Z, r, u, e⟩ : Arr).excBr lab (branch χ lab Ψ) := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with hk
      · exact C1.excOn_nonneg (hu i) hk hs
      · exact le_rfl
    have hz : ∀ i j : ℕ, i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := fun i j hij => by
      have h4 : ((i : ℤ) - j) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
      exact_mod_cast Int.one_le_abs h4
    have hm1 : 1 ≤ (⟨2, y, Y, Z, r, u, e⟩ : Arr).misplaced lab := by
      rw [hmis]
      have h5 : (0 : ℝ) ≤ (grp lab none).card := Nat.cast_nonneg _
      have h6 := abs_nonneg (((grp lab (some 0)).card : ℝ) - Z 0)
      have h7 := abs_nonneg (((grp lab (some 1)).card : ℝ) - Z 1)
      rcases not_and_or.1 h with h | h
      · linarith [hz _ _ h]
      · linarith [hz _ _ h]
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) hJ]

/-- **All branches:** `‖Ψ‖² ≤ 𝒩(Ψ) + 𝓜(Ψ) + N ∑_{ij} |⟨ξ_{ij}, Ψ⟩|²` for antisymmetric
`Ψ ∈ C_c^∞`, `N` the number of labellings. -/
theorem nSq_le_exc_add_mis (hχ : IsPartition A₀ b y χ)
    (hu : ∀ i, Frame (u i)) {Ψ : Wavefn (Z 0 + Z 1)} (hs : Smooth Ψ) (hΨ : Antisymm Ψ) :
    nSq Ψ ≤ (⟨2, y, Y, Z, r, u, e⟩ : Arr).exc χ Ψ + (⟨2, y, Y, Z, r, u, e⟩ : Arr).mis χ Ψ
      + Fintype.card (Fin (Z 0 + Z 1) → Option (Fin 2))
        * ∑ i, ∑ j, ‖ovl (xi χ (u 0 i) (u 1 j)) Ψ‖ ^ 2 := by
  obtain ⟨e1, -, e3⟩ := A4_Localisation_holds.2 2 A₀ b y χ hχ _ Ψ hs
  rw [e1]
  refine (Finset.sum_le_sum fun lab _ => nSq_branch_le (y := y) (Y := Y) (e := e) hu hΨ
    (e3 lab).1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rfl

end Branch

/-! ## From test functions to `H¹` -/

/-- `ξ ↦ ⟨ξ, ·⟩` is continuous in `L²`. -/
theorem tendsto_ovl {ξ : Wavefn n} (hξ : L2 ξ) {f : ℕ → Wavefn n} (hf : ∀ m, L2 (f m))
    {g : Wavefn n} (hg : L2 g)
    (h : ∀ s, Filter.Tendsto (fun m => eLpNorm (f m s - g s) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ovl ξ (f m)) Filter.atTop (nhds (ovl ξ g)) := by
  refine tendsto_finsetSum _ fun s _ => ?_
  have h1 : Filter.Tendsto (fun m => (hf m s).toLp (f m s)) Filter.atTop
      (nhds ((hg s).toLp (g s))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hf · s) _ (hg s)).2 (h s)
  have h2 := (tendsto_const_nhds (x := (hξ s).toLp (ξ s))).inner (𝕜 := ℂ) h1
  simpa only [inner_toLp] using h2

/-- **From the core to `H¹`.**  A lower bound for the form with finitely many overlaps, valid for
antisymmetric `Ψ ∈ C_c^∞`, holds for all states. -/
theorem of_core {ι : Type*} [Fintype ι] (Y : Finset E3) {c K : ℝ} {ξ : ι → Wavefn n}
    (hξ : ∀ i, L2 (ξ i))
    (h : ∀ Ψ : Wavefn n, Smooth Ψ → Antisymm Ψ →
      c * nSq Ψ - K * ∑ i, ‖ovl (ξ i) Ψ‖ ^ 2 ≤ formOn Y Finset.univ Ψ) (Φ : H1State n) :
    c * Φ.normSq - K * ∑ i, ‖ovl (ξ i) Φ.ψ‖ ^ 2 ≤ energy (1 / 2) 1 (ofFinset Y) Φ := by
  obtain ⟨ψ, hψ, ha, h1, h2⟩ := exists_core_approx_eLpNorm Φ
  let Ψ : ℕ → H1State n := fun m => H1State.ofTestFunction (ψ m) (hψ m) (ha m)
  have t1 : Filter.Tendsto (fun m => (Ψ m).normSq) Filter.atTop (nhds Φ.normSq) :=
    Core.tendsto_normSq (Ψ := Ψ) h1
  have t2 := Core.tendsto_energy (Ψ := Ψ) h1 h2 (1 / 2) 1 (ofFinset Y)
  have t3 := fun i => tendsto_ovl (hξ i) (f := ψ) (fun m s => (hψ m s).memLp_two) Φ.ψ_memLp h1
  refine le_of_tendsto_of_tendsto' ((t1.const_mul c).sub
    ((tendsto_finsetSum _ fun i _ => ((t3 i).norm.pow 2)).const_mul K)) t2 fun m => ?_
  rw [energy_ofTestFunction Y (ψ m) (hψ m) (ha m)]
  exact h (ψ m) (hψ m) (antisymm_iff_forall_perm.2 (ha m))

end C2

/-! ## The node -/

/-- **Node C2, two units: comparison of finite rank**, from M2, M6, M7.  Let `Y₁`, `Y₂` be
good units with `Z₁`, `Z₂` electrons and frames of `r₁ + 1`, `r₂ + 1` ground states on a common
window `[lo, hi]`, `0 < lo < hi`.  There are `γ > 0` and `b₁` such that for all natural `b ≥ b₁`
there are `K` and `(r₁ + 1)(r₂ + 1)` functions `ξ_i ∈ L²` with
`(E_Y(Z) + γ) ‖Φ‖² - K ∑_i |⟨ξ_i, Φ⟩|² ≤ form_Y(Φ)` for all states `Φ` of `Z = Z₁ + Z₂` electrons,
`Y = Y₁ ∪ (Y₂ + b⁸ e₃)`. -/
theorem C2_of (h2 : M2_CellOfUnit) (h6 : M6_ArrayLower) (h7 : M7_ProductUpper) :
    C2_UnionGround := by
  intro Y₁ Y₂ Z₁ Z₂ r₁ r₂ u₁ u₂ g₁ g₂ c₁ c₂ lo hi hU₁ hU₂ hlo hlt
  obtain ⟨c₀, hc₀, hK⟩ := K1_KernelExists_holds
  obtain ⟨A₀, ζ, hA₀, hcut⟩ := exists_isTwoCut A4_Localisation_holds
  obtain ⟨q, hq, rfl, rfl, rfl, rfl, D, hD, hcell⟩ :=
    exists_pairCells h2 hU₁ hU₂ hlo hlt.le hc₀ hA₀
  obtain ⟨C, γ, hC, hγ, h6⟩ := h6 q hq
  have hC0 : 0 < C := by linarith
  -- the smallness of the errors
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (q.hi - q.lo) / 2 ∧
      (2 * C + 3) * δ ≤ γ / 2 := by
    have h1 : 0 < q.hi - q.lo := sub_pos.2 hlt
    refine ⟨min ((q.hi - q.lo) / 2) (γ / 2 / (2 * C + 3)), by positivity, min_le_left _ _, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  obtain ⟨b₁, h⟩ := pairArr_hyp hq hD C hδ
  refine ⟨γ / 2, by positivity, b₁, fun b hb => ?_⟩
  obtain ⟨hDb, hb0, h16, herr, h⟩ := h b hb
  obtain ⟨û₁, û₂, d₁, d₂⟩ := hcell b hDb
  obtain ⟨w, hw⟩ := hK ((b : ℝ) ^ 8 / 4) (by positivity)
  obtain ⟨χ, hχ⟩ := hcut b ((b : ℝ) ^ 8) hb0 (by linarith)
  obtain ⟨hW, hyp⟩ := h Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ _ _ d₁ d₂ w χ hw hχ.part
  have hmid := hyp ((q.lo + q.hi) / 2) ⟨by linarith, by linarith⟩
  -- the upper bound M7
  have up := (h7 q _ b _ ((b : ℝ) ^ 8) _ w hq hmid.ok hb0 h16 hmid.kernel).2
  rw [pairArr_tot, pairArr_Ztot] at up
  -- the frames of the two cells
  have hu := fun i => (hmid.ok.cell i).frame
  set A := pairArr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ (gsE Z₁ Y₁) (gsE Z₂ Y₂) ((b : ℝ) ^ 8)
  set η := D * Real.exp (-(b : ℝ) / D)
  let N : ℝ := Fintype.card (Fin (Z₁ + Z₂) → Option (Fin 2))
  let v : Fin (r₂ + 1) → Wavefn Z₂ := fun i => tp (LinearIsometryEquiv.refl ℝ E3)
    (ax ((b : ℝ) ^ 8)) (û₂ i)
  let ξ : Fin (r₁ + 1) × Fin (r₂ + 1) → Wavefn (Z₁ + Z₂) := fun c => C2.xi χ (û₁ c.1) (v c.2)
  have hξ : ∀ c, L2 (ξ c) := fun c => C2.L2_branch hχ.part _ (C2.L2_wt _
    ((hu (0 : Fin 2)).1 c.1) ((hu (1 : Fin 2)).1 c.2))
  -- the bound for test functions
  have core : ∀ Ψ : Wavefn (Z₁ + Z₂), Smooth Ψ → Antisymm Ψ →
      (gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) + γ / 2) * nSq Ψ
        - γ * N * ∑ c, ‖ovl (ξ c) Ψ‖ ^ 2
        ≤ formOn (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) Finset.univ Ψ := by
    intro Ψ hs ha
    have low := h6 A b η _ _ _ w χ hmid (Z₁ + Z₂) Ψ hs ha
    have hm : nSq Ψ ≤ A.exc χ Ψ + A.mis χ Ψ + N * ∑ i, ∑ j, ‖ovl (ξ (i, j)) Ψ‖ ^ 2 :=
      C2.nSq_le_exc_add_mis hχ.part hu hs ha
    rw [← Fintype.sum_prod_type' fun i j => ‖ovl (ξ (i, j)) Ψ‖ ^ 2] at hm
    rw [pairArr_tot, pairArr_Ztot, sub_self, mul_zero, zero_mul, add_zero] at low
    have hc : gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) + γ / 2
        ≤ A.W w - C * A.m * ((b : ℝ) ^ 4 * (1 / ((b : ℝ) ^ 8) ^ 3) ^ 2 + η) + γ := by
      have hη0 : η ≤ δ := le_trans (le_add_of_nonneg_left (by positivity)) herr
      have h1 := mul_le_mul_of_nonneg_left herr hC0.le
      have h2 : (A.m : ℝ) = 2 := Nat.cast_ofNat
      rw [h2] at up ⊢
      linarith
    have h1 := mul_le_mul_of_nonneg_right hc (C1.nSq_nonneg Ψ)
    have h3 := mul_le_mul_of_nonneg_left hm hγ.le
    linarith
  refine ⟨γ * N, fun i => ξ (finProdFinEquiv.symm i), fun i => hξ _, fun Φ => ?_⟩
  have h := C2.of_core _ hξ core Φ
  rwa [← finProdFinEquiv.symm.sum_comp] at h

end D69N

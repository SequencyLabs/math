/-
D69N formalization, the route to `WitnessHartree`: node M3, pairs of neutral sites.  Proved here
from the nodes A9 (`A9_Deviation`), K3 (`K3_ChargeBounds`) and the lemmas of K10, which are proved.
-/
module

public import D69N.Route.BranchInequalityAuxCharge
public import D69N.Route.Deviation
public import D69N.Route.MeanField

/-!
# Node M3: interactions of the neutral sites of a branch

Let `i ≠ l` be neutral sites of a branch, `S_i`, `S_l` their electrons, `σ_i`, `σ_l` their charges,
`X = D_w(σ_i, σ_l)`, `r = |y_i - y_l|`.

* `meanOver_second`: the mean of `X` over `S_l` in the reference state is `X₁ = ∫ refPot_l dσ_i`.
* `meanOver_first`: the mean of `X₁` over `S_i` in the reference state is the number `v_{il}`.
* On the support of `J` and of the reference states `|X| ≤ ν`, hence `|X₁| ≤ ν`, where
  `ν = K b²/r³` (K3); so all second moments are at most `ν² ‖J‖²`.
* `pair_deviation`: A9 for `S_l` and `X`, then for `S_i` and `X₁`, give
  `|⟨X⟩_J - v_{il} ‖J‖²| ≤ θ (exc_i + exc_l) + (8/θ) ν² ‖J‖²` for every `θ > 0`.
* `sum_pairs_loss`: with `θ_{il} = (g/4) r⁻³/row` every site pays at most `(g/4) exc_i`, and the sum
  of `(8/θ_{il}) ν_{il}²` is at most `(32 K²/g) m b⁴ row²`.

No smallness of `b² row` is used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace M3

/-! ## Charges of groups under permutation and gluing -/

section Charges
variable {n k : ℕ}

/-- The charge of a group is symmetric in the electrons of every group that contains it or is
disjoint from it. -/
theorem chg_comp_perm (Y : Finset E3) {S : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ j, j ∈ S ↔ π j ∈ S) (x : Pos n) : chg Y S (x ∘ π) = chg Y S x := by
  rw [chg, chg]
  congr 1
  exact Finset.sum_equiv π hπ fun _ _ => rfl

/-- A permutation that moves only elements of `S` maps `S` to itself. -/
theorem mem_iff_of_fix {S : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (hπ : ∀ j ∉ S, π j = j)
    (j : Fin n) : j ∈ S ↔ π j ∈ S := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · by_contra hc
    exact hc (by rwa [π.injective (hπ _ hc)])
  · by_contra hc
    exact hc (by rwa [hπ j hc] at hj)

/-- A permutation that moves only elements of `S` maps a set disjoint from `S` to itself. -/
theorem mem_iff_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ j ∉ S, π j = j) (j : Fin n) : j ∈ T ↔ π j ∈ T := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rwa [hπ j (Finset.disjoint_right.1 hST hj)]
  · have h := π.injective (hπ _ (Finset.disjoint_right.1 hST hj))
    rwa [h] at hj

/-- The charge of the glued group. -/
theorem chg_glue_self (Y : Finset E3) {S : Finset (Fin n)} (h : S.card = k) (y : Pos k)
    (z : {j // j ∉ S} → E3) : chg Y S (glue S h y z) = chg Y Finset.univ y := by
  rw [chg, chg]
  congr 1
  rw [← Finset.sum_coe_sort, ← (S.orderIsoOfFin h).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Finsupp.single (glue S h y z (S.orderIsoOfFin h i : Fin n)) (1 : ℝ) = _
  rw [glue_of_mem h y z (S.orderIsoOfFin h i).2]
  congr 2
  exact (S.orderIsoOfFin h).symm_apply_apply i

/-- The charge of a group disjoint from the glued one does not change. -/
theorem chg_glue_disjoint (Y : Finset E3) {S T : Finset (Fin n)} (hST : Disjoint S T)
    (h : S.card = k) (y : Pos k) (x : Pos n) :
    chg Y T (glue S h y fun j => x j) = chg Y T x := by
  rw [chg, chg]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [glue_of_notMem h _ _ (Finset.disjoint_right.1 hST hj)]

/-- Different groups of a labelling are disjoint. -/
theorem disjoint_grp {m : ℕ} (lab : Fin n → Option (Fin m)) {o o' : Option (Fin m)} (h : o ≠ o') :
    Disjoint (grp lab o) (grp lab o') :=
  Finset.disjoint_left.2 fun _ h1 h2 =>
    h ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

end Charges

/-! ## Second moments -/

section Moments
variable {n k : ℕ}

/-- `⟨F²⟩_J ≤ ν² ‖J‖²` if `|F| ≤ ν` on the support of `J`. -/
theorem mean_sq_le {J : Wavefn n} (hJ : Smooth J) {F : Pos n → ℝ} (hF : M5.BM F) {ν : ℝ}
    (h : ∀ s x, J s x ≠ 0 → |F x| ≤ ν) : mean J (fun x => F x ^ 2) ≤ ν ^ 2 * nSq J := by
  have hF2 : M5.BM fun x => F x ^ 2 := by
    obtain ⟨hm, M, hM⟩ := hF
    exact ⟨hm.pow_const 2, M ^ 2, fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  rw [← M5.mean_const]
  refine M5.mean_mono (hF2.mInt hJ) (M5.mInt_const hJ _)
    (Filter.Eventually.of_forall fun x s hs => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h s x hs) 2

/-- `⟨(F²)‾⟩_J ≤ ν² ‖J‖²` for the mean over a group `S` in a normalised state `v`, if `|F| ≤ ν` at
all configurations with the electrons of `S` in the support of `v` and the others in that of
`J`. -/
theorem mean_meanOver_sq_le {J : Wavefn n} (hJ : Smooth J) {F : Pos n → ℝ} (hF : M5.BM F) {ν : ℝ}
    {v : Wavefn k} (hv : L2 v) (h1 : nSq v = 1) (S : Finset (Fin n)) (hS : S.card = k)
    (h : ∀ s x, J s x ≠ 0 → ∀ t y, v t y ≠ 0 → |F (glue S hS y fun j => x j)| ≤ ν) :
    mean J (meanOver v S hS fun x => F x ^ 2) ≤ ν ^ 2 * nSq J := by
  have hF2 : Measurable (fun x => F x ^ 2) ∧ ∃ M, ∀ x, |F x ^ 2| ≤ M := by
    obtain ⟨hm, M, hM⟩ := hF
    exact ⟨hm.pow_const 2, M ^ 2, fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hb : M5.BM (meanOver v S hS fun x => F x ^ 2) :=
    ⟨A9.measurable_meanOver hv S hS hF2.1, A9.bdd_meanOver hv S hS hF2.2⟩
  rw [← M5.mean_const]
  refine M5.mean_mono (hb.mInt hJ) (M5.mInt_const hJ _)
    (Filter.Eventually.of_forall fun x s hs => (le_abs_self _).trans ?_)
  refine K10.abs_mean_le (Ω := {y | ∃ t, v t y ≠ 0}) hv h1 (fun t y ht => ⟨t, ht⟩) fun y hy => ?_
  obtain ⟨t, ht⟩ := hy
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h s x hs t y ht) 2

end Moments

/-! ## One pair of neutral sites -/

section Pair
variable {n : ℕ} {q : Quality} {A : Arr} {b η d row c₀ s : ℝ} {w : E3 → ℝ}
  {lab : Fin n → Option (Fin A.m)} {J : Wavefn n} {i l : Fin A.m}

/-- The mean of `D_w(σ_i, σ_l)` over the electrons of `l` in the reference state is
`∫ refPot_l dσ_i`. -/
theorem meanOver_second (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (hil : i ≠ l)
    (hl : (grp lab (some l)).card = A.Z l) (x : Pos n) :
    meanOver (A.u l 0) (grp lab (some l)) hl
        (fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x)) x
      = (chg (A.Y i) (grp lab (some i)) x).sum fun a t => t * A.refPot w l a := by
  have hd : Disjoint (grp lab (some l)) (grp lab (some i)) :=
    disjoint_grp lab fun h => hil (Option.some.inj h).symm
  simp only [meanOver, chg_glue_self, chg_glue_disjoint _ hd]
  rw [K10.sum_refPot hA hw]
  simp only [Dw_comm hw.even (chg (A.Y i) (grp lab (some i)) x)]

/-- The mean of `∫ refPot_l dσ_i` over the electrons of `i` in the reference state is `v_{il}`. -/
theorem meanOver_first (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w)
    (hi : (grp lab (some i)).card = A.Z i) (x : Pos n) :
    meanOver (A.u i 0) (grp lab (some i)) hi
        (fun x => (chg (A.Y i) (grp lab (some i)) x).sum fun a t => t * A.refPot w l a) x
      = A.v w i l := by
  simp only [meanOver, chg_glue_self]
  rw [K10.v_eq hA hw]
  simp only [K10.sum_refPot hA hw]

/-- **One pair of neutral sites.**  For `i ≠ l` neutral, `X = D_w(σ_i, σ_l)`, and `ν` a bound for
the interaction of neutral charges in the two balls,
`|⟨X⟩_J - v_{il} ‖J‖²| ≤ θ (exc_i + exc_l) + (8/θ) ν² ‖J‖²`. -/
theorem pair_deviation (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (hb : 0 < b)
    (hJ : IsBranch A b lab J) (hil : i ≠ l) {ν : ℝ}
    (hν : ∀ σ ρ : Charge, NeutralIn (A.y i) b σ → NeutralIn (A.y l) b ρ →
      absCharge σ ≤ 2 * q.Z₀ → absCharge ρ ≤ 2 * q.Z₀ → |Dw w σ ρ| ≤ ν)
    (hi : (grp lab (some i)).card = A.Z i) (hl : (grp lab (some l)).card = A.Z l) {θ : ℝ}
    (hθ : 0 < θ) :
    |mean J (fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x))
        - A.v w i l * nSq J|
      ≤ θ * (excOn (A.u i) (grp lab (some i)) hi J + excOn (A.u l) (grp lab (some l)) hl J)
        + 8 / θ * ν ^ 2 * nSq J := by
  have ci := hA.cell i
  have cl := hA.cell l
  have hs := hJ.smooth
  have hL : L2 J := fun t => (hs t).memLp_two
  have hwb := M5.IsKernel_bm hw
  have ni := K10.nSq_eq_one ci.frame 0
  have nl := K10.nSq_eq_one cl.frame 0
  have dli : Disjoint (grp lab (some l)) (grp lab (some i)) :=
    disjoint_grp lab fun h => hil (Option.some.inj h).symm
  -- the electrons of a site are in its ball, on the support of `J`
  have hball : ∀ t x, J t x ≠ 0 → ∀ o, ∀ j ∈ grp lab (some o), ‖x j - A.y o‖ ≤ b :=
    fun t x h o j hj => mem_closedBall_iff_norm.1 (hJ.inside o t x h j hj)
  -- the interaction and its mean over the second site
  obtain ⟨X, hX⟩ : ∃ X : Pos n → ℝ, X = fun x =>
    Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x) := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : Pos n → ℝ, X₁ = fun x =>
    (chg (A.Y i) (grp lab (some i)) x).sum fun a t => t * A.refPot w l a := ⟨_, rfl⟩
  have bX : M5.BM X := by
    rw [hX]
    exact (M5.pc_chg _ _).bm_Dw (M5.pc_chg _ _) hwb
  have bX₁ : M5.BM X₁ := by
    rw [hX₁]
    exact (M5.pc_chg _ _).bm_sum (M5.bm_refPot A hwb l (cl.frame.1 0))
  have m1 : meanOver (A.u l 0) (grp lab (some l)) hl X = X₁ := by
    rw [hX, hX₁]
    exact funext fun x => meanOver_second hA hw hil hl x
  have m2 : meanOver (A.u i 0) (grp lab (some i)) hi X₁ = fun _ => A.v w i l := by
    rw [hX₁]
    exact funext fun x => meanOver_first hA hw hi x
  -- bounds on the supports
  have key : ∀ σ : Charge, NeutralIn (A.y i) b σ → absCharge σ ≤ 2 * q.Z₀ →
      |σ.sum fun a t => t * A.refPot w l a| ≤ ν := fun σ h1 h2 => by
    rw [K10.sum_refPot hA hw]
    refine K10.abs_mean_le (cl.frame.1 0) nl (K10.mem_ball_of_ne cl hb) fun c hc => ?_
    have h3 := K10.chg_cell cl hb (Finset.card_fin _) fun j _ => hc j
    rw [Dw_comm hw.even]
    exact hν _ _ h1 h3.1 h2 h3.2
  have b1 : ∀ t x, J t x ≠ 0 → |X x| ≤ ν := fun t x h => by
    have h1 := K10.chg_cell ci hb hi (hball t x h i)
    have h2 := K10.chg_cell cl hb hl (hball t x h l)
    rw [hX]
    exact hν _ _ h1.1 h2.1 h1.2 h2.2
  have b2 : ∀ t x, J t x ≠ 0 → ∀ t' y, A.u l 0 t' y ≠ 0 →
      |X (glue (grp lab (some l)) hl y fun j => x j)| ≤ ν := fun t x h t' y hy => by
    have h1 := K10.chg_cell ci hb hi (hball t x h i)
    have h2 := K10.chg_cell cl hb (Finset.card_fin _) fun j _ => K10.mem_ball_of_ne cl hb t' y hy j
    simp only [hX, chg_glue_self, chg_glue_disjoint _ dli]
    exact hν _ _ h1.1 h2.1 h1.2 h2.2
  have b3 : ∀ t x, J t x ≠ 0 → |X₁ x| ≤ ν := fun t x h => by
    have h1 := K10.chg_cell ci hb hi (hball t x h i)
    rw [hX₁]
    exact key _ h1.1 h1.2
  have b4 : ∀ t x, J t x ≠ 0 → ∀ t' y, A.u i 0 t' y ≠ 0 →
      |X₁ (glue (grp lab (some i)) hi y fun j => x j)| ≤ ν := fun t x _ t' y hy => by
    have h2 := K10.chg_cell ci hb (Finset.card_fin _) fun j _ => K10.mem_ball_of_ne ci hb t' y hy j
    simp only [hX₁, chg_glue_self]
    exact key _ h2.1 h2.2
  -- A9 for the electrons of `l`, then for those of `i`
  have d1 := A9_Deviation_holds n _ _ (grp lab (some l)) hl (A.u l) cl.frame cl.scalar X bX.1 bX.2
    (fun π hπ x => by
      simp only [hX, chg_comp_perm _ (mem_iff_of_fix hπ),
        chg_comp_perm _ (mem_iff_of_disjoint dli hπ)]) J hL θ hθ
  have d2 := A9_Deviation_holds n _ _ (grp lab (some i)) hi (A.u i) ci.frame ci.scalar X₁ bX₁.1
    bX₁.2 (fun π hπ x => by simp only [hX₁, chg_comp_perm _ (mem_iff_of_fix hπ)]) J hL θ hθ
  have e1 := mean_sq_le hs bX b1
  have e2 := mean_meanOver_sq_le hs bX (cl.frame.1 0) nl _ hl b2
  have e3 := mean_sq_le hs bX₁ b3
  have e4 := mean_meanOver_sq_le hs bX₁ (ci.frame.1 0) ni _ hi b4
  have h2θ : 0 ≤ 2 / θ := by positivity
  have f1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) h2θ
  have f2 := mul_le_mul_of_nonneg_left (add_le_add e3 e4) h2θ
  rw [m1] at d1
  rw [m2, M5.mean_const] at d2
  have e : 8 / θ * ν ^ 2 * nSq J = 2 / θ * (ν ^ 2 * nSq J + ν ^ 2 * nSq J)
      + 2 / θ * (ν ^ 2 * nSq J + ν ^ 2 * nSq J) := by ring
  rw [← hX, e]
  calc |mean J X - A.v w i l * nSq J|
      ≤ |mean J X - mean J X₁| + |mean J X₁ - A.v w i l * nSq J| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Pair

/-! ## The sum over the pairs -/

/-- **Loss of M3.**  Let `p_{il} > 0` be symmetric with row sums at most `row`, `E_i ≥ 0`, and
`D_{il} ≤ θ (E_i + E_l) + (8/θ) (K b² p_{il})² N` for all pairs of sites with property `P` and all
`θ > 0`.  Then the sum of `D_{il}` over the pairs is at most
`(g/4) ∑ E_i + (32 K²/g) m b⁴ row² N`. -/
theorem sum_pairs_loss {m : ℕ} (P : Fin m → Prop) [DecidablePred P] {p D : Fin m → Fin m → ℝ}
    {E : Fin m → ℝ} {g K b row N : ℝ} (hg : 0 < g) (hN : 0 ≤ N) (hE : ∀ i, 0 ≤ E i)
    (hp : ∀ i l, i ≠ l → 0 < p i l) (hs : ∀ i l, p i l = p l i)
    (hrow : ∀ i, ∑ l with l ≠ i, p i l ≤ row)
    (hD : ∀ i l, P i → P l → i < l → ∀ θ : ℝ, 0 < θ →
      D i l ≤ θ * (E i + E l) + 8 / θ * (K * b ^ 2 * p i l) ^ 2 * N) :
    ∑ i with P i, ∑ l with P l ∧ i < l, D i l
      ≤ g / 4 * ∑ i, E i + 32 * K ^ 2 / g * m * (b ^ 4 * row ^ 2) * N := by
  rcases le_or_gt row 0 with hr | hr
  · -- no pairs
    have h0 : ∀ i l : Fin m, i < l → False := fun i l hil => by
      have h1 : p i l ≤ ∑ l with l ≠ i, p i l :=
        Finset.single_le_sum (fun l' hl' => (hp i l' (Finset.mem_filter.1 hl').2.symm).le)
          (Finset.mem_filter.2 ⟨Finset.mem_univ l, hil.ne'⟩)
      linarith [hp i l hil.ne, hrow i]
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l hl =>
      (h0 i l (Finset.mem_filter.1 hl).2.2).elim]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hE i
    positivity
  -- the loss of a pair, split into the parts of the two sites
  obtain ⟨F, hF⟩ : ∃ F : Fin m → Fin m → ℝ, F = fun i l => g / 4 * p i l / row * E i
    + 16 * K ^ 2 / g * (b ^ 4 * row) * N * p i l := ⟨_, rfl⟩
  have hF0 : ∀ i l, i ≠ l → 0 ≤ F i l := fun i l h => by
    have := (hp i l h).le
    have := hE i
    rw [hF]
    positivity
  have h1 : ∀ i l, P i → P l → i < l → D i l ≤ F i l + F l i := fun i l hi hl hil => by
    have h := hp i l hil.ne
    refine (hD i l hi hl hil (g / 4 * p i l / row) (by positivity)).trans (le_of_eq ?_)
    simp only [hF, hs l i]
    field_simp
    ring
  have h2 : ∑ i with P i, ∑ l with P l ∧ i < l, D i l
      ≤ ∑ i, ∑ l, ((if i < l then F i l else 0) + if i < l then F l i else 0) := by
    have hnn : ∀ i l, 0 ≤ (if i < l then F i l else 0) + if i < l then F l i else 0 :=
      fun i l => by
        by_cases h : i < l
        · rw [ite_eq_left h, ite_eq_left h]
          exact add_nonneg (hF0 i l h.ne) (hF0 l i h.ne')
        · rw [ite_eq_right h, ite_eq_right h, add_zero]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun i _ _ => Finset.sum_nonneg fun l _ => hnn i l)
    refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun l _ _ => hnn i l)
    have hl' := (Finset.mem_filter.1 hl).2
    rw [ite_eq_left hl'.2, ite_eq_left hl'.2]
    exact h1 i l (Finset.mem_filter.1 hi).2 hl'.1 hl'.2
  have h3 : ∑ i, ∑ l, ((if i < l then F i l else 0) + if i < l then F l i else 0)
      = ∑ i, ∑ l with l ≠ i, F i l := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i l => if i < l then F l i else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy i l with hl | hl | hl
    · simp [hl, hl.ne', hl.not_gt]
    · simp [hl]
    · simp [hl, hl.ne, hl.not_gt]
  have h4 : ∀ i, ∑ l with l ≠ i, F i l
      ≤ g / 4 * E i + 32 * K ^ 2 / g * (b ^ 4 * row ^ 2) * N := fun i => by
    have e : ∑ l with l ≠ i, F i l = (g / 4 / row * E i + 16 * K ^ 2 / g * (b ^ 4 * row) * N)
        * ∑ l with l ≠ i, p i l := by
      rw [hF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have := hE i
    calc _ ≤ (g / 4 / row * E i + 16 * K ^ 2 / g * (b ^ 4 * row) * N) * row := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      _ = g / 4 * E i + 16 * K ^ 2 / g * (b ^ 4 * row ^ 2) * N := by field_simp
      _ ≤ _ := by
          have : 0 ≤ 16 * K ^ 2 / g * (b ^ 4 * row ^ 2) * N := by positivity
          have e' : 32 * K ^ 2 / g * (b ^ 4 * row ^ 2) * N
            = 2 * (16 * K ^ 2 / g * (b ^ 4 * row ^ 2) * N) := by ring
          linarith
  refine h2.trans (h3.le.trans ((Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end M3

/-- **M3, neutral pairs** (from A9, K3 and the lemmas of K10).  In a branch `J` of an array of `m`
cells, with a constant `C` depending on the `Quality` only,
`∑_{i<l neutral} ⟨D_w(σ_i,σ_l)⟩_J ≥ ∑_{i<l neutral} v_{il} ‖J‖² - (g/4) ∑_i exc_i
  - C m b⁴ row² ‖J‖²`. -/
theorem M3_NeutralPairs_holds : M3_NeutralPairs := by
  intro q hq
  obtain ⟨C₁, hC₁, hK⟩ := K3_ChargeBounds_holds
  have hg := hq.g
  obtain ⟨K, hK0⟩ : ∃ K : ℝ, K = C₁ * (2 * q.Z₀) ^ 2 := ⟨_, rfl⟩
  have hKn : 0 ≤ 32 * K ^ 2 / q.g := by positivity
  refine ⟨16 + 32 * K ^ 2 / q.g, by linarith, fun A b η d row μ w χ hyp n lab J hJ => ?_⟩
  have hA := hyp.ok
  have hw := hyp.kernel
  have hb : 0 < b := by linarith [hyp.b_ge]
  have hd : 16 * b ≤ d :=
    (mul_le_mul_of_nonneg_right (by linarith) hb.le).trans hyp.d_ge
  have hd0 : 0 < d := by linarith
  have hN := M5.nSq_nonneg J
  obtain ⟨-, hK2, -⟩ := hK q.c₀ (d / 4) b w hw (by positivity) hb
  have hr : ∀ i l, i ≠ l → 0 < ‖A.y i - A.y l‖ := fun i l h => hd0.trans_le (hA.sep i l h)
  obtain ⟨E, hE⟩ : ∃ E : Fin A.m → ℝ, E = fun i =>
    if h : (grp lab (some i)).card = A.Z i then excOn (A.u i) (grp lab (some i)) h J else 0 :=
    ⟨_, rfl⟩
  have hE0 : ∀ i, 0 ≤ E i := fun i => by
    rw [hE]
    by_cases h : (grp lab (some i)).card = A.Z i
    · simp only [dite_eq_left h]
      exact M5.excOn_nonneg (hA.cell i).frame h hJ.smooth
    · simp only [dite_eq_right h, le_refl]
  have h := M3.sum_pairs_loss (fun i => (grp lab (some i)).card = A.Z i)
    (p := fun i l => 1 / ‖A.y i - A.y l‖ ^ 3) (E := E) (g := q.g) (K := K) (b := b) (row := row)
    (N := nSq J)
    (D := fun i l => A.v w i l * nSq J - mean J fun x =>
      Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x))
    hg hN hE0 (fun i l h => by have := hr i l h; positivity) (fun i l => by rw [norm_sub_rev])
    hA.row_le (fun i l hi hl hil θ hθ => by
      have h1 := M3.pair_deviation hA hw hb hJ hil.ne (ν := K * b ^ 2 * (1 / ‖A.y i - A.y l‖ ^ 3))
        (fun σ ρ hσ hρ hσ' hρ' => by
          have hs := hA.sep i l hil.ne
          refine (hK2 _ _ σ ρ hσ hρ (by linarith) (by linarith)).trans ?_
          have := K10.absCharge_nonneg σ
          have := K10.absCharge_nonneg ρ
          rw [hK0, mul_one_div, sq (2 * (q.Z₀ : ℝ))]
          gcongr) hi hl hθ
      simp only [hE, dite_eq_left hi, dite_eq_left hl]
      linarith [neg_abs_le (mean J (fun x => Dw w (chg (A.Y i) (grp lab (some i)) x)
        (chg (A.Y l) (grp lab (some l)) x)) - A.v w i l * nSq J)])
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  have hexc : A.excBr lab J = ∑ i, E i := by rw [hE, Arr.excBr]
  have h16 : 0 ≤ 16 * (A.m : ℝ) * (b ^ 4 * row ^ 2) * nSq J := by positivity
  rw [hexc]
  linarith

end D69N

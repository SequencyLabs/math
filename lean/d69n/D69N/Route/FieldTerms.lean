/-
D69N formalization, the route to `WitnessHartree`: node M4, the field terms.  Proved here from the
nodes A9 (`A9_Deviation`) and K10 (`K10_MeanField`), which are proved.
-/
module

public import D69N.Route.BranchInequalityAuxCharge
public import D69N.Route.Deviation
public import D69N.Route.MeanField

/-!
# Node M4: the neutral sites in the field of the misplaced charge

An array of neutral cells, electrons labelled by the sites or by `none` (exterior), and a function
`J ∈ C_c^∞` whose electrons are where their labels say.  `σ_i` is the charge of site `i`, and
`ρ = defects` is the misplaced charge: the sites with a wrong electron number and the exterior
electrons.

* `M4.defects_congr`: `ρ` does not depend on the electrons of a neutral site.
* `M4.meanOver_Dw`: hence the means in A9 over the electrons of a neutral site `i`, for
  `X = D_w(σ_i, ρ)` and for `X²`, are the means over the reference state in M4 and in K10.
* `M4.site`: A9 for one neutral site.
* `M4_FieldTerms_holds`: the sum over the neutral sites with `θ = g/4`.  By K10 both second moments
  sum up to at most `K κ' ⟨D_w(ρ,ρ)⟩_J`, `κ' = 1/d + b² row ≤ 2/C`.  So the loss
  `(8/g) · 2 K κ'` is at most `1/8` for `C ≥ 256 K/g`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace M4

variable {n k : ℕ}

/-! ## The charges and the electrons of one site -/

/-- The charge of a group in the glued configuration. -/
theorem chg_glue (Y : Finset E3) (S : Finset (Fin n)) (h : S.card = k) (y : Pos k)
    (z : {j // j ∉ S} → E3) : chg Y S (glue S h y z) = chg Y Finset.univ y := by
  rw [chg, sum_glue S h (fun p : E3 => (Finsupp.single p 1 : Charge)), chg]

/-- The charge of a group is symmetric in the electrons of the group. -/
theorem chg_perm (Y : Finset E3) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ j ∉ S, π j = j) (x : Pos n) : chg Y S (x ∘ π) = chg Y S x := by
  unfold chg
  congr 1
  exact Equiv.Perm.sum_comp π S (fun j => (Finsupp.single (x j) 1 : Charge)) fun j hj => by
    by_contra hS
    exact hj (hπ j hS)

/-- The misplaced charge does not depend on the electrons of a neutral site. -/
theorem defects_congr {m : ℕ} (Y : Fin m → Finset E3) (Z : Fin m → ℕ)
    (lab : Fin n → Option (Fin m)) (i : Fin m) (h : (grp lab (some i)).card = Z i) {x x' : Pos n}
    (hx : ∀ j ∉ grp lab (some i), x j = x' j) : defects Y Z lab x = defects Y Z lab x' := by
  have hg : ∀ o, o ≠ some i → ∀ j ∈ grp lab o, x j = x' j := fun o ho j hj =>
    hx j fun hj' => ho ((Finset.mem_filter.1 hj).2.symm.trans (Finset.mem_filter.1 hj').2)
  unfold defects
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hli : some l ≠ some i := fun e =>
      (Finset.mem_filter.1 hl).2 (Option.some.inj e ▸ h)
    unfold chg
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hg _ hli j hj]
  · exact Finset.sum_congr rfl fun j hj => by rw [hg none (by simp) j hj]

/-- The mean of `F(D_w(σ_i, ρ))` over the electrons of a neutral site in the reference state. -/
theorem meanOver_Dw (A : Arr) (w : E3 → ℝ) (lab : Fin n → Option (Fin A.m)) (i : Fin A.m)
    (h : (grp lab (some i)).card = A.Z i) (F : ℝ → ℝ) :
    meanOver (A.u i 0) (grp lab (some i)) h
      (fun x => F (Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x)))
    = fun x => mean (A.u i 0) fun y =>
        F (Dw w (chg (A.Y i) Finset.univ y) (defects A.Y A.Z lab x)) := by
  funext x
  unfold meanOver
  congr 1
  funext y
  beta_reduce
  rw [chg_glue, defects_congr A.Y A.Z lab i h (x' := x) fun j hj => glue_of_notMem h _ _ hj]

/-! ## One neutral site -/

variable {q : Quality} {b η d row c₀ s : ℝ} {A : Arr} {w : E3 → ℝ}

/-- `D_w(σ_i, ρ)` is a bounded measurable function of the configuration. -/
theorem bm_Dw (hw : IsKernel c₀ s w) (lab : Fin n → Option (Fin A.m)) (i : Fin A.m) :
    M5.BM fun x : Pos n => Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) :=
  (M5.pc_chg _ _).bm_Dw (M5.pc_defects _ _ _) (M5.IsKernel_bm hw)

/-- `D_w(σ_i, ρ)²` is a bounded measurable function of the configuration. -/
theorem bm_Dw_sq (hw : IsKernel c₀ s w) (lab : Fin n → Option (Fin A.m)) (i : Fin A.m) :
    M5.BM fun x : Pos n =>
      Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) ^ 2 := by
  obtain ⟨hm, M, hM⟩ := bm_Dw (A := A) hw lab i
  exact ⟨hm.pow_const 2, M ^ 2, fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩

/-- The mean of `D_w(σ_i, ρ)²` over the reference state of a neutral site is bounded and
measurable. -/
theorem bm_mean_sq (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w)
    (lab : Fin n → Option (Fin A.m)) (i : Fin A.m) (h : (grp lab (some i)).card = A.Z i) :
    M5.BM fun x : Pos n => mean (A.u i 0) fun y =>
      Dw w (chg (A.Y i) Finset.univ y) (defects A.Y A.Z lab x) ^ 2 := by
  obtain ⟨hm, hM⟩ := bm_Dw_sq (A := A) hw lab i
  have hL := (hA.cell i).frame.1 0
  rw [← meanOver_Dw A w lab i h fun t => t ^ 2]
  exact ⟨A9.measurable_meanOver hL _ h hm, A9.bdd_meanOver hL _ h hM⟩

/-- **One neutral site.**  A9 for the electrons of a neutral site `i` and `X = D_w(σ_i, ρ)`:
`⟨∫ refPot_i dρ⟩_J - θ exc_i - (2/θ) (⟨D_w(σ_i,ρ)²⟩_J + ⟨mean of D_w(σ_i,ρ)² over u_i⟩_J)
  ≤ ⟨D_w(σ_i,ρ)⟩_J`. -/
theorem site (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (lab : Fin n → Option (Fin A.m))
    (i : Fin A.m) (h : (grp lab (some i)).card = A.Z i) {J : Wavefn n} (hJ : Smooth J) {θ : ℝ}
    (hθ : 0 < θ) :
    (mean J fun x => (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a)
      - θ * excOn (A.u i) (grp lab (some i)) h J
      - 2 / θ * ((mean J fun x =>
            Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) ^ 2)
          + mean J fun x => mean (A.u i 0) fun y =>
            Dw w (chg (A.Y i) Finset.univ y) (defects A.Y A.Z lab x) ^ 2)
    ≤ mean J fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) := by
  have hc := hA.cell i
  obtain ⟨hm, hM⟩ := bm_Dw (A := A) hw lab i
  have h9 := A9_Deviation_holds n (A.Z i) (A.r i) (grp lab (some i)) h (A.u i) hc.frame hc.scalar
    _ hm hM (fun π hπ x => by
      rw [chg_perm _ _ π hπ, defects_congr A.Y A.Z lab i h (x := x ∘ π) (x' := x) fun j hj =>
        congrArg x (hπ j hj)]) J (fun t => (hJ t).memLp_two) θ hθ
  rw [meanOver_Dw A w lab i h fun t => t, meanOver_Dw A w lab i h fun t => t ^ 2] at h9
  simp only [← K10.sum_refPot hA hw] at h9
  linarith [(abs_le.1 h9).1]

end M4

/-- **M4, field terms.**  For every admissible `Quality` there is a constant `C` such that under
`ArrayHyp`, in a branch `J`, with `σ_i` the charge of site `i` and `ρ = defects`:
`∑_{i neutral} ⟨D_w(σ_i,ρ)⟩_J
  ≥ ⟨∑_{i neutral} ∫ refPot_i dρ⟩_J - (g/4) ∑ exc_i - ⅛ ⟨D_w(ρ,ρ)⟩_J`. -/
theorem M4_FieldTerms_holds : M4_FieldTerms := by
  intro q hq
  obtain ⟨K, hK, h10⟩ := K10_MeanField_holds q hq
  have hg := hq.g
  refine ⟨16 + 256 * K / q.g, by linarith [show 0 < 256 * K / q.g by positivity],
    fun A b η d row μ w χ hH n lab J hJ => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 16 + 256 * K / q.g := ⟨_, rfl⟩
  rw [← hC] at hH
  have hC16 : 16 ≤ C := by rw [hC]; linarith [show 0 < 256 * K / q.g by positivity]
  have hCK : 256 * K ≤ C * q.g := by
    rw [hC, add_mul, div_mul_cancel₀ _ hg.ne']
    linarith
  have hb : 0 < b := by linarith [hH.b_ge]
  have hbd : 16 * b ≤ d := (mul_le_mul_of_nonneg_right hC16 hb.le).trans hH.d_ge
  have hd : 0 < d := by linarith
  have hA := hH.ok
  have hw := hH.kernel
  -- the smallness `κ' ≤ 2/C`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / d + b ^ 2 * row := ⟨_, rfl⟩
  have hκ1 : C * κ ≤ 2 := by
    have h1 : C * (1 / d) ≤ 1 := by
      rw [mul_one_div, div_le_one hd]
      nlinarith [hH.d_ge, hH.b_ge]
    rw [hκ, mul_add]
    linarith [hH.row_small]
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact add_nonneg (by positivity) (mul_nonneg (sq_nonneg b) hA.row_nonneg)
  have hKκ : 8 / q.g * (2 * (K * κ)) ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    nlinarith
  -- the second moments, summed over the neutral sites
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin A.m),
    N = Finset.univ.filter fun i => (grp lab (some i)).card = A.Z i := ⟨_, rfl⟩
  have hNi : ∀ i ∈ N, (grp lab (some i)).card = A.Z i := fun i hi => by
    rw [hN] at hi; exact (Finset.mem_filter.1 hi).2
  have hU := (M5.pc_defects (n := n) A.Y A.Z lab).bm_Dw (M5.pc_defects A.Y A.Z lab)
    (M5.IsKernel_bm hw)
  have hUI := (hU.mInt hJ.smooth).const_mul (K * κ)
  have hx : ∀ x s, J s x ≠ 0 → ∀ j i, lab j = some i → ‖x j - A.y i‖ ≤ b := fun x s h j i hl => by
    have := hJ.inside i s x h j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hl⟩)
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hsq := fun i (_ : i ∈ N) => (M4.bm_Dw_sq (A := A) hw lab i).mInt hJ.smooth
  have hsq' := fun i (hi : i ∈ N) => (M4.bm_mean_sq hA hw lab i (hNi i hi)).mInt hJ.smooth
  have h2 := M5.mean_mono (M5.MInt.sum N hsq) hUI (Filter.Eventually.of_forall fun x s h => by
    have h := ((h10 A b η d row w hA hb hbd hw).2 n lab x (hx x s h)).1
    rwa [← hN, ← hκ] at h)
  have h2' := M5.mean_mono (M5.MInt.sum N hsq') hUI (Filter.Eventually.of_forall fun x s h => by
    have h := ((h10 A b η d row w hA hb hbd hw).2 n lab x (hx x s h)).2.1
    rwa [← hN, ← hκ] at h)
  rw [M5.mean_sum N hsq, M5.mean_const_mul] at h2
  rw [M5.mean_sum N hsq', M5.mean_const_mul] at h2'
  have hU0 : 0 ≤ mean J fun x => Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) :=
    M5.mean_nonneg fun x => Dw_self_nonneg hw _
  -- the excited mass and the first moments
  have hexc : A.excBr lab J = ∑ i ∈ N, if h : (grp lab (some i)).card = A.Z i then
      excOn (A.u i) (grp lab (some i)) h J else 0 := by
    rw [Arr.excBr, hN, Finset.sum_filter_of_ne]
    intro i _ hi
    by_contra h
    exact hi (dite_eq_right h)
  have h1 : (mean J fun x => ∑ i ∈ N, (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a)
      = ∑ i ∈ N, mean J fun x => (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a :=
    M5.mean_sum N fun i _ => ((M5.pc_defects A.Y A.Z lab).bm_sum
      (M5.bm_refPot A (M5.IsKernel_bm hw) i ((hA.cell i).frame.1 0))).mInt hJ.smooth
  -- A9 at every neutral site, summed
  have hs := fun i (hi : i ∈ N) =>
    M4.site hA hw lab i (hNi i hi) hJ.smooth (show 0 < q.g / 4 by positivity)
  have hs' : ∀ i ∈ N, (mean J fun x => (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a)
      - q.g / 4 * (if h : (grp lab (some i)).card = A.Z i then
          excOn (A.u i) (grp lab (some i)) h J else 0)
      - 8 / q.g * ((mean J fun x =>
            Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) ^ 2)
          + mean J fun x => mean (A.u i 0) fun y =>
            Dw w (chg (A.Y i) Finset.univ y) (defects A.Y A.Z lab x) ^ 2)
      ≤ mean J fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x) :=
    fun i hi => by
      have h := hs i hi
      rw [show 2 / (q.g / 4) = 8 / q.g by field_simp; norm_num] at h
      rwa [dite_eq_left (hNi i hi)]
  have h3 := Finset.sum_le_sum hs'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hexc,
    ← h1, Finset.sum_add_distrib] at h3
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h2') (show 0 ≤ 8 / q.g by positivity)
  have h5 := mul_le_mul_of_nonneg_right hKκ hU0
  rw [← hN]
  linarith

end D69N

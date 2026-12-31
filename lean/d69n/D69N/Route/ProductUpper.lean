/-
D69N formalization, the route to `WitnessHartree`: node M7.
Everything in this file is proved; the node A5 is a visible hypothesis of the main theorem.
-/
module

public import D69N.Route.BranchInequalityAuxCharge
public import D69N.Route.CoreEnergy
public import D69N.Route.MeanFieldAux
public import D69N.Route.StatementsStage2

/-!
# Node M7: the upper bound for arrays of cells

For an array of `m` neutral cells at mutual distance `d ≥ 16 b` the total number of protons is the
neutral electron number `Z`, and `E_tot(Z) ≤ W + m η`.

Proof.  Let `f_i` be a trial state of the cell `i` with error `δ` (`IsCell.upper`).

* `cpot w Y f` is the potential of the protons `Y` and of the electron density of `f`, and
  `interE Y f P` is the energy of this charge in the potential `P`.  So `v_{il}` is
  `interE Y_i u_i (cpot w Y_l u_l)`.
* `wedge_pair`: for two states with protons, far from each other, the product of node A5 has the
  energy `form_{Y₁}(f₁) + form_{Y₂}(f₂) + interE Y₁ f₁ (cpot w Y₂ f₂)`.
* `exists_product`: by induction over the sites there is a state `Ψ` of `Z` electrons with
  `form_tot(Ψ) = ∑_i form_{Y_i}(f_i) + ∑_{i<l} interE Y_i f_i (cpot w Y_l f_l)`.
* `inter_le`: the density of `f_i` is `δ`-close to the density of the reference state `u_i`, so the
  pair energies are `v_{il} + O(δ)`.  Finally `δ → 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace M7

open M5

variable {n n₁ n₂ : ℕ} {w : E3 → ℝ}

/-! ## The interaction of two neutral clusters -/

/-- Only the values on the support of the state matter for a mean. -/
theorem mean_congr {f : Wavefn n} {F G : Pos n → ℝ} (h : ∀ s x, f s x ≠ 0 → F x = G x) :
    mean f F = mean f G := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h0 : f s x = 0
  · simp [h0]
  · simp only [h s x h0]

/-- Potential at `z` of the protons `Y` and of the electron density of `f`, for the kernel `w`. -/
noncomputable def cpot (w : E3 → ℝ) (Y : Finset E3) (f : Wavefn n) (z : E3) : ℝ :=
  ∑ a ∈ Y, w (z - a) - mean f fun x => ∑ j, w (z - x j)

/-- Energy of the protons `Y` and of the electron density of `f` in the potential `P`. -/
noncomputable def interE (Y : Finset E3) (f : Wavefn n) (P : E3 → ℝ) : ℝ :=
  ∑ a ∈ Y, P a - mean f fun x => ∑ j, P (x j)

theorem smooth_L2 {f : Wavefn n} (hf : Smooth f) : L2 f := fun s => (hf s).memLp_two

theorem bm_cpot (hw : BM w) (Y : Finset E3) {f : Wavefn n} (hf : L2 f) : BM (cpot w Y f) := by
  have h1 : BM fun z => ∑ a ∈ Y, w (z - a) :=
    BM.sum _ fun a _ => hw.comp (measurable_id.sub_const a)
  have h := h1.add ((bm_mean_pot hf hw).const_mul (-1))
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- One-electron functions, summed over the electrons, are bounded and measurable. -/
theorem bm_sum_el {F : E3 → ℝ} (hF : BM F) : BM fun x : Pos n => ∑ j, F (x j) :=
  BM.sum _ fun j _ => hF.comp (measurable_pi_apply j)

/-- Adding protons `Y'` far from the electrons of `f`. -/
theorem formOn_union (hw : BM w) {f : Wavefn n} (hf : Smooth f) (h1 : nSq f = 1) {K : Set E3}
    (hK : SuppIn K Finset.univ f) {Y Y' : Finset E3} (hY : Disjoint Y Y')
    (hc : ∀ x ∈ K, ∀ c ∈ Y', 1 / ‖x - c‖ = w (x - c)) :
    formOn (Y ∪ Y') Finset.univ f = formOn Y Finset.univ f
      - (mean f fun x => ∑ j, ∑ c ∈ Y', w (x j - c)) + (nucRep (Y ∪ Y') - nucRep Y) := by
  have hb : BM fun z => ∑ c ∈ Y', w (z - c) :=
    BM.sum _ fun a _ => hw.comp (measurable_id.sub_const a)
  have e : mean f (coulOn (Y ∪ Y') Finset.univ) = mean f fun x =>
      coulOn Y Finset.univ x - (∑ j, ∑ c ∈ Y', w (x j - c)) + (nucRep (Y ∪ Y') - nucRep Y) := by
    refine mean_congr fun s x hx => ?_
    have h2 : ∑ j, ∑ c ∈ Y', 1 / ‖x j - c‖ = ∑ j, ∑ c ∈ Y', w (x j - c) :=
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc' => hc _ (hK s x hx j hj) c hc'
    simp only [coulOn, Finset.sum_union hY, Finset.sum_add_distrib, h2]
    ring
  have i1 := mInt_coulOn hf Y Finset.univ
  have i2 := (bm_sum_el (n := n) hb).mInt hf
  rw [formOn, formOn, e, mean_add (i1.sub i2) (mInt_const hf _), mean_sub i1 i2, mean_const, h1]
  ring

/-- **Two clusters.**  Two normalised antisymmetric states `f₁`, `f₂` with protons `Y₁`, `Y₂` in
disjoint compact sets, between which `w` is the Coulomb kernel, have an antisymmetric product of
energy `form_{Y₁}(f₁) + form_{Y₂}(f₂)` plus the interaction of the two charges. -/
theorem wedge_pair (h5 : A5_Wedge) (hw : BM w) (he : ∀ x, w (-x) = w x) {f₁ : Wavefn n₁}
    {f₂ : Wavefn n₂} {K₁ K₂ : Set E3} (s₁ : Smooth f₁) (s₂ : Smooth f₂) (a₁ : Antisymm f₁)
    (a₂ : Antisymm f₂) (c₁ : IsCompact K₁) (c₂ : IsCompact K₂) (hK : Disjoint K₁ K₂)
    (k₁ : SuppIn K₁ Finset.univ f₁) (k₂ : SuppIn K₂ Finset.univ f₂) (e₁ : nSq f₁ = 1)
    (e₂ : nSq f₂ = 1) (hc : ∀ x ∈ K₁, ∀ y ∈ K₂, 1 / ‖x - y‖ = w (x - y)) {Y₁ Y₂ : Finset E3}
    (y₁ : ∀ a ∈ Y₁, a ∈ K₁) (y₂ : ∀ a ∈ Y₂, a ∈ K₂) :
    ∃ Ψ : Wavefn (n₁ + n₂), Smooth Ψ ∧ Antisymm Ψ ∧ nSq Ψ = 1 ∧
      SuppIn (K₁ ∪ K₂) Finset.univ Ψ ∧
      (∀ F : E3 → ℝ, BM F → (mean Ψ fun x => ∑ j, F (x j)) =
        (mean f₁ fun x => ∑ j, F (x j)) + mean f₂ fun x => ∑ j, F (x j)) ∧
      formOn (Y₁ ∪ Y₂) Finset.univ Ψ = formOn Y₁ Finset.univ f₁ + formOn Y₂ Finset.univ f₂
        + interE Y₁ f₁ (cpot w Y₂ f₂) := by
  obtain ⟨Ψ, g1, g2, g3, g4, g5, g6⟩ :=
    h5 n₁ n₂ f₁ f₂ K₁ K₂ s₁ s₂ a₁ a₂ c₁ c₂ hK k₁ k₂ e₁ e₂
  refine ⟨Ψ, g1, g2, g3, g4, fun F hF => g5 F hF.1 hF.2, ?_⟩
  have hY : Disjoint Y₁ Y₂ := Finset.disjoint_left.2 fun a h h' =>
    Set.disjoint_left.1 hK (y₁ a h) (y₂ a h')
  -- the kernel between electrons of `f₂` and protons of `Y₁`
  have hc' : ∀ x ∈ K₂, ∀ y ∈ K₁, 1 / ‖x - y‖ = w (x - y) := fun x hx y hy => by
    rw [norm_sub_rev, hc y hy x hx, ← he, neg_sub]
  have b1 : ∀ z, BM fun y : Pos n₂ => ∑ l, w (z - y l) := fun z =>
    BM.sum _ fun l _ => hw.comp (measurable_const.sub (measurable_pi_apply l))
  have b2 : BM fun z => ∑ c ∈ Y₂, w (z - c) :=
    BM.sum _ fun a _ => hw.comp (measurable_id.sub_const a)
  have b3 : BM fun z => mean f₂ fun y => ∑ l, w (z - y l) := bm_mean_pot (smooth_L2 s₂) hw
  have h1 := formOn_union hw s₁ e₁ k₁ hY fun x hx c hc1 => hc x hx c (y₂ c hc1)
  have h2 := formOn_union hw s₂ e₂ k₂ hY.symm fun x hx c hc1 => hc' x hx c (y₁ c hc1)
  rw [Finset.union_comm] at h2
  have h3 : nucRep (Y₁ ∪ Y₂) = nucRep Y₁ + nucRep Y₂ + ∑ a ∈ Y₁, ∑ c ∈ Y₂, w (a - c) := by
    rw [nucRep_union hY]
    exact congrArg _ (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc1 =>
      hc a (y₁ a ha) c (y₂ c hc1))
  have h4 : cross f₁ f₂ = mean f₁ fun x => ∑ j, mean f₂ fun y => ∑ l, w (x j - y l) := by
    refine mean_congr fun s x hx => ?_
    rw [← mean_sum _ fun j _ => (b1 (x j)).mInt s₂]
    exact mean_congr fun s' y hy => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl
      fun l hl => hc _ (k₁ s x hx j hj) _ (k₂ s' y hy l hl)
  have h6 : (mean f₂ fun x => ∑ j, ∑ c ∈ Y₁, w (x j - c))
      = ∑ a ∈ Y₁, mean f₂ fun y => ∑ l, w (a - y l) := by
    rw [← mean_sum _ fun a _ => (b1 a).mInt s₂]
    refine congrArg _ (funext fun x => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [← he, neg_sub]
  have h7 : interE Y₁ f₁ (cpot w Y₂ f₂) = (∑ a ∈ Y₁, ∑ c ∈ Y₂, w (a - c))
      - (∑ a ∈ Y₁, mean f₂ fun y => ∑ l, w (a - y l))
      - ((mean f₁ fun x => ∑ j, ∑ c ∈ Y₂, w (x j - c))
        - mean f₁ fun x => ∑ j, mean f₂ fun y => ∑ l, w (x j - y l)) := by
    rw [← mean_sub ((bm_sum_el b2).mInt s₁) ((bm_sum_el b3).mInt s₁)]
    simp only [interE, cpot, Finset.sum_sub_distrib]
  rw [g6, h1, h2, h4, h6, h7]
  linarith

/-! ## Replacing a state by a state with nearly the same density -/

/-- `|cpot w Y f z| ≤ M (|Y| + n)` if `|w| ≤ M`. -/
theorem abs_cpot_le {M : ℝ} (hM : ∀ x, |w x| ≤ M) (Y : Finset E3) {f : Wavefn n} (hf : L2 f)
    (h1 : nSq f = 1) (z : E3) : |cpot w Y f z| ≤ M * (Y.card + n) := by
  have g1 : |∑ a ∈ Y, w (z - a)| ≤ Y.card * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hM _).trans ?_)
    simp
  have g2 : |mean f fun x => ∑ j, w (z - x j)| ≤ n * M := by
    refine K10.abs_mean_le (Ω := Set.univ) hf h1 (fun _ _ _ => Set.mem_univ _) fun x _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hM _).trans ?_)
    simp
  rw [cpot]
  linarith [abs_sub (∑ a ∈ Y, w (z - a)) (mean f fun x => ∑ j, w (z - x j))]

/-- The density clause of `IsCell.upper`, for functions bounded by `M`. -/
theorem density_scale {f u : Wavefn n} {δ M : ℝ} (hM : 0 < M)
    (h : ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
      |(mean f fun x => ∑ j, F (x j)) - mean u fun x => ∑ j, F (x j)| ≤ δ)
    {F : E3 → ℝ} (hF : Measurable F) (hb : ∀ x, |F x| ≤ M) :
    |(mean f fun x => ∑ j, F (x j)) - mean u fun x => ∑ j, F (x j)| ≤ M * δ := by
  have h1 := h (fun z => M⁻¹ * F z) (hF.const_mul _) fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
    exact hb x
  simp only [← Finset.mul_sum, mean_const_mul, ← mul_sub] at h1
  rwa [abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM] at h1

/-- The interaction of two clusters changes by `O(δ)` if the densities change by `δ`. -/
theorem inter_le (hwm : Measurable w) {M δ : ℝ} (hM : 0 < M) (hb : ∀ x, |w x| ≤ M)
    {f₁ u₁ : Wavefn n₁} {f₂ u₂ : Wavefn n₂} (l₂ : L2 f₂) (l₁' : L2 u₁) (l₂' : L2 u₂)
    (e₂ : nSq f₂ = 1) (e₁' : nSq u₁ = 1) (Y₁ Y₂ : Finset E3)
    (d₁ : ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
      |(mean f₁ fun x => ∑ j, F (x j)) - mean u₁ fun x => ∑ j, F (x j)| ≤ δ)
    (d₂ : ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
      |(mean f₂ fun x => ∑ j, F (x j)) - mean u₂ fun x => ∑ j, F (x j)| ≤ δ) :
    interE Y₁ f₁ (cpot w Y₂ f₂) ≤ interE Y₁ u₁ (cpot w Y₂ u₂)
      + M * (Y₂.card + n₂ + 1 + Y₁.card + n₁) * δ := by
  have hw : BM w := ⟨hwm, M, hb⟩
  have B := bm_cpot hw Y₂ l₂
  have B' := bm_cpot hw Y₂ l₂'
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (d₁ (fun _ => 0) measurable_const (by simp))
  -- the density of the first state
  have h1 := density_scale (M := M * (Y₂.card + n₂ + 1)) (by positivity) d₁ B.1 fun x =>
    (abs_cpot_le hb Y₂ l₂ e₂ x).trans (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  -- the potential of the second state
  have h2 : ∀ z, |cpot w Y₂ f₂ z - cpot w Y₂ u₂ z| ≤ M * δ := fun z => by
    have := density_scale hM d₂ (F := fun y => w (z - y)) (hwm.comp (measurable_id.const_sub z))
      fun x => hb _
    rw [cpot, cpot, sub_sub_sub_cancel_left, abs_sub_comm]
    exact this
  have h3 : |∑ a ∈ Y₁, cpot w Y₂ f₂ a - ∑ a ∈ Y₁, cpot w Y₂ u₂ a| ≤ Y₁.card * (M * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h2 a).trans ?_)
    simp
  have h4 : |(mean u₁ fun x => ∑ j, cpot w Y₂ f₂ (x j)) - mean u₁ fun x => ∑ j, cpot w Y₂ u₂ (x j)|
      ≤ n₁ * (M * δ) := by
    have i1 := bm_sum_el (n := n₁) B
    have i2 := bm_sum_el (n := n₁) B'
    obtain ⟨m1, M1, q1⟩ := i1
    obtain ⟨m2, M2, q2⟩ := i2
    rw [← K10.mean_sub (K10.integrable_mean l₁' m1 q1) (K10.integrable_mean l₁' m2 q2)]
    refine K10.abs_mean_le (Ω := Set.univ) l₁' e₁' (fun _ _ _ => Set.mem_univ _) fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h2 _).trans ?_)
    simp
  rw [interE, interE]
  linarith [abs_le.1 h1, abs_le.1 h3, abs_le.1 h4]

/-! ## The product over the sites -/

/-- The sum over the pairs `i < l` of a finite set, when a new largest element is added. -/
theorem sum_pairs_insert {m : ℕ} (G : Fin m → Fin m → ℝ) {a : Fin m} {s : Finset (Fin m)}
    (ha : ∀ i ∈ s, i < a) : ∑ i ∈ insert a s, ∑ l ∈ insert a s with i < l, G i l
      = (∑ i ∈ s, ∑ l ∈ s with i < l, G i l) + ∑ i ∈ s, G i a := by
  have h0 : a ∉ s := fun h => lt_irrefl a (ha a h)
  have h1 : (insert a s).filter (fun l => a < l) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun l hl => ?_
    rcases Finset.mem_insert.1 hl with rfl | h
    · exact lt_irrefl _
    · exact (ha l h).not_gt
  rw [Finset.sum_insert h0, h1, Finset.sum_empty, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (ha i hi),
    Finset.sum_insert fun h => h0 (Finset.mem_filter.1 h).1, add_comm]

/-- **The product of the trial states.**  For states `f_i` of the sites in the balls of radius `b`
there is, for every set `s` of sites, an antisymmetric state `Ψ` of the electrons of these sites
whose density is the sum of the densities and whose energy is
`∑_i form_{Y_i}(f_i) + ∑_{i<l} interE Y_i f_i (cpot w Y_l f_l)`. -/
theorem exists_product (h5 : A5_Wedge) (hw : BM w) (he : ∀ x, w (-x) = w x) {A : Arr} {b : ℝ}
    (hc : ∀ i l, i ≠ l → ∀ x ∈ Metric.closedBall (A.y i) b, ∀ y ∈ Metric.closedBall (A.y l) b,
      x ≠ y ∧ 1 / ‖x - y‖ = w (x - y))
    (hY : ∀ i, ∀ a ∈ A.Y i, a ∈ Metric.closedBall (A.y i) b)
    (f : ∀ i, Wavefn (A.Z i)) (h1 : ∀ i, Smooth (f i)) (h2 : ∀ i, Antisymm (f i))
    (h3 : ∀ i, nSq (f i) = 1)
    (h4 : ∀ i, SuppIn (Metric.closedBall (A.y i) b) Finset.univ (f i)) (s : Finset (Fin A.m)) :
    ∃ n, n = ∑ i ∈ s, A.Z i ∧ ∃ Ψ : Wavefn n, Smooth Ψ ∧ Antisymm Ψ ∧ nSq Ψ = 1 ∧
      SuppIn (⋃ i ∈ s, Metric.closedBall (A.y i) b) Finset.univ Ψ ∧
      (∀ F : E3 → ℝ, BM F → (mean Ψ fun x => ∑ j, F (x j))
        = ∑ i ∈ s, mean (f i) fun x => ∑ j, F (x j)) ∧
      formOn (s.biUnion A.Y) Finset.univ Ψ = (∑ i ∈ s, formOn (A.Y i) Finset.univ (f i))
        + ∑ i ∈ s, ∑ l ∈ s with i < l, interE (A.Y i) (f i) (cpot w (A.Y l) (f l)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    obtain ⟨Ψ, g1, g2, g3, -⟩ := A1_CoreEnergy_holds.2.2 0 ∅ 1 one_pos
    refine ⟨0, rfl, Ψ, g1, g2, g3, fun _ _ _ j => j.elim0, fun F _ => by simp [mean], ?_⟩
    simp [formOn, kinOn, mean, coulOn, nucRep]
  | insert a s ha ih =>
    obtain ⟨n, hn, Ψ, g1, g2, g3, g4, g5, g6⟩ := ih
    have h0 : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hK : ∀ x ∈ ⋃ i ∈ s, Metric.closedBall (A.y i) b, ∀ y ∈ Metric.closedBall (A.y a) b,
        x ≠ y ∧ 1 / ‖x - y‖ = w (x - y) := fun x hx y hy => by
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
      exact hc i a (ha i hi).ne x hx y hy
    obtain ⟨Φ, k1, k2, k3, k4, k5, k6⟩ := wedge_pair h5 hw he g1 (h1 a) g2 (h2 a)
      (s.isCompact_biUnion fun i _ => isCompact_closedBall (A.y i) b)
      (isCompact_closedBall (A.y a) b)
      (Set.disjoint_left.2 fun x hx hx' => (hK x hx x hx').1 rfl) g4 (h4 a) g3 (h3 a)
      (fun x hx y hy => (hK x hx y hy).2) (Y₁ := s.biUnion A.Y) (Y₂ := A.Y a)
      (fun p hp => by
        obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.1 hp
        exact Set.mem_iUnion₂.2 ⟨i, hi, hY i p hp⟩) (hY a)
    have hI : interE (s.biUnion A.Y) Ψ (cpot w (A.Y a) (f a))
        = ∑ i ∈ s, interE (A.Y i) (f i) (cpot w (A.Y a) (f a)) := by
      simp only [interE]
      rw [Finset.sum_sub_distrib, g5 _ (bm_cpot hw _ (smooth_L2 (h1 a))), Finset.sum_biUnion]
      exact fun i _ l _ hil => Finset.disjoint_left.2 fun p hp hp' =>
        (hc i l hil p (hY i p hp) p (hY l p hp')).1 rfl
    refine ⟨n + A.Z a, by rw [Finset.sum_insert h0, hn, add_comm], Φ, k1, k2, k3, ?_, ?_, ?_⟩
    · rw [Finset.set_biUnion_insert, Set.union_comm]
      exact k4
    · intro F hF
      rw [k5 F hF, g5 F hF, Finset.sum_insert h0, add_comm]
    · rw [Finset.biUnion_insert, Finset.union_comm, k6, g6, hI, sum_pairs_insert _ ha,
        Finset.sum_insert h0]
      ring

/-! ## The geometry of the array -/

variable {q : Quality} {A : Arr} {b η d row : ℝ}

/-- Points of the balls of different sites have distance at least `d/4`, so the kernel is `1/|x|`
there. -/
theorem kernel_eq (hA : A.Ok q b η d row) (hb : 0 < b) (hd : 16 * b ≤ d) {c₀ : ℝ}
    (hw : IsKernel c₀ (d / 4) w) (i l : Fin A.m) (hil : i ≠ l) :
    ∀ x ∈ Metric.closedBall (A.y i) b, ∀ y ∈ Metric.closedBall (A.y l) b,
      x ≠ y ∧ 1 / ‖x - y‖ = w (x - y) := by
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
  have h1 := hA.sep i l hil
  have h2 : ‖A.y i - A.y l‖ ≤ ‖x - A.y i‖ + ‖x - y‖ + ‖y - A.y l‖ := by
    have e : A.y i - A.y l = -(x - A.y i) + (x - y) + (y - A.y l) := by abel
    rw [e]
    exact (norm_add₃_le).trans_eq (by rw [norm_neg])
  have h3 : d / 4 ≤ ‖x - y‖ := by linarith
  refine ⟨?_, (hw.eq_coulomb _ h3).symm⟩
  rintro rfl
  rw [sub_self, norm_zero] at h3
  linarith

end M7

open M7 in
/-- **Node M7, upper bound for arrays** (from node A5; A1 is proved).  For an array of `m` neutral
cells with cut-off error `η`, radius `b` and centres at mutual distance at least `d ≥ 16 b`, the
number of protons is the neutral electron number `Z = ∑_i Z_i`, and
`E_tot(Z) ≤ W + m η`, where `W = ∑_i e_i + ∑_{i<l} v_{il}` is the energy of the independent cells
with the interactions of their mean charges. -/
theorem M7_ProductUpper_of (h5 : A5_Wedge) : M7_ProductUpper := by
  intro q A b η d row w hq hA hb hd hw
  have hc := kernel_eq hA hb hd hw
  have hY : ∀ i, ∀ a ∈ A.Y i, a ∈ Metric.closedBall (A.y i) b := fun i a ha => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [(hA.cell i).near a ha]
  refine ⟨?_, ?_⟩
  · rw [Arr.tot, Finset.card_biUnion fun i _ l _ hil => Finset.disjoint_left.2 fun p hp hp' =>
      (hc i l hil p (hY i p hp) p (hY l p hp')).1 rfl, Arr.Ztot]
    exact Finset.sum_congr rfl fun i _ => (hA.cell i).card_eq
  have hM : 0 < q.c₀ / (d / 4) := div_pos hq.c₀ (by linarith)
  have hwb : ∀ x, |w x| ≤ q.c₀ / (d / 4) := fun x => by
    rw [abs_of_nonneg (hw.nonneg x)]
    exact hw.le_const x
  have hwB : M5.BM w := ⟨hw.meas, _, hwb⟩
  -- the constant in front of the error `δ`
  let c : Fin A.m → Fin A.m → ℝ := fun i l =>
    q.c₀ / (d / 4) * ((A.Y l).card + A.Z l + 1 + (A.Y i).card + A.Z i)
  have hc0 : 0 ≤ A.m + ∑ i, ∑ l with i < l, c i l :=
    add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg hM.le (by positivity))
  have key : ∀ δ : ℝ, 0 < δ → gsE A.Ztot A.tot
      ≤ A.W w + A.m * η + (A.m + ∑ i, ∑ l with i < l, c i l) * δ := by
    intro δ hδ
    choose f h1 h2 h3 h4 h6 h7 using fun i => (hA.cell i).upper δ hδ
    obtain ⟨n, hn, Ψ, g1, g2, g3, -, -, g6⟩ :=
      exists_product h5 hwB hw.even hc hY f h1 h2 h3 h4 Finset.univ
    obtain rfl : n = A.Ztot := hn
    have h8 := gsE_mul_nSq_le_formOn A.tot g1 g2
    rw [g3, mul_one, Arr.tot, g6] at h8
    have h9 : ∑ i, formOn (A.Y i) Finset.univ (f i) ≤ ∑ i, (A.e i + η + δ) :=
      Finset.sum_le_sum fun i _ => h6 i
    have h10 : ∑ i, ∑ l with i < l, interE (A.Y i) (f i) (cpot w (A.Y l) (f l))
        ≤ ∑ i, ∑ l with i < l, (A.v w i l + c i l * δ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
        inter_le hw.meas hM hwb (smooth_L2 (h1 l)) ((hA.cell i).frame.1 0)
          ((hA.cell l).frame.1 0) (h3 l) (K10.nSq_eq_one (hA.cell i).frame 0) _ _ (h7 i) (h7 l)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul] at h9 h10
    rw [Arr.W, Arr.tot]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := key (ε / (A.m + ∑ i, ∑ l with i < l, c i l + 1)) (by positivity)
  have h2 : (A.m + ∑ i, ∑ l with i < l, c i l) * (ε / (A.m + ∑ i, ∑ l with i < l, c i l + 1))
      ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end D69N

/-
D69N formalization, the route to `WitnessHartree`: general lemmas for the node C2 of `BLUEPRINT.md`
(`D69N/Route/UnionGround.lean`).  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Tensor
public import D69N.Route.SliceTransfer
public import D69N.Route.UnionMarginsAux

/-!
# Lemmas for node C2: two frames on two complementary groups of electrons

The `n` electrons are divided into two blocks of `k` and `l` electrons by a bijection
`e : Fin k ⊕ Fin l ≃ Fin n`, as in `D69N/Route/Tensor.lean`; here the functions depend on spins.

* `C2.wt e a b = a ⊗ b` is the product of a function of the first and a function of the second
  block, and `C2.con e a J = ⟨a, J⟩` is the partial inner product over the first block, a function
  of the second block.  `C2.ovl_wt`: `⟨a ⊗ b, J⟩ = ⟨b, ⟨a, J⟩⟩` (Fubini).
* `C2.sum_nSq_con_le`: for orthonormal frames `u` (first block) and `w` (second block) and `J ∈ L²`,
  `∑_i ‖⟨u_i, J⟩‖² + ∑_j ‖⟨w_j, J⟩‖² ≤ ‖J‖² + ∑_{ij} |⟨u_i ⊗ w_j, J⟩|²`.  This is
  `‖(1 - P₁)(1 - P₂) J‖² ≥ 0`, with the four vectors `J`, `P₁ J`, `P₂ J`, `P₁ P₂ J` written out.
* `C2.excOn_eq_con`: the excited mass of the first block is `‖J‖² - ∑_i ‖⟨u_i, J⟩‖²`.
* `C2.le_excOn_add_excOn`: for two complementary groups `S`, `T` of electrons
  `‖J‖² - ∑_{ij} |⟨u_i ⊗ w_j, J⟩|² ≤ excOn u S J + excOn w T J`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {k l n p q : ℕ}

namespace C2

/-! ## Spins of two blocks -/

/-- The spins of the first block. -/
def spL (e : Fin k ⊕ Fin l ≃ Fin n) (s : Spin n) : Spin k := fun i => s (e (Sum.inl i))

/-- The spins of the second block. -/
def spR (e : Fin k ⊕ Fin l ≃ Fin n) (s : Spin n) : Spin l := fun i => s (e (Sum.inr i))

/-- The spin configuration with the spins `t₁` in the first and `t₂` in the second block. -/
def spJ (e : Fin k ⊕ Fin l ≃ Fin n) (t₁ : Spin k) (t₂ : Spin l) : Spin n :=
  fun i => Sum.elim t₁ t₂ (e.symm i)

theorem spL_spJ (e : Fin k ⊕ Fin l ≃ Fin n) (t₁ : Spin k) (t₂ : Spin l) :
    spL e (spJ e t₁ t₂) = t₁ := by
  funext i
  simp [spL, spJ]

theorem spR_spJ (e : Fin k ⊕ Fin l ≃ Fin n) (t₁ : Spin k) (t₂ : Spin l) :
    spR e (spJ e t₁ t₂) = t₂ := by
  funext i
  simp [spR, spJ]

theorem spJ_res (e : Fin k ⊕ Fin l ≃ Fin n) (s : Spin n) : spJ e (spL e s) (spR e s) = s := by
  funext i
  obtain ⟨c, rfl⟩ := e.surjective i
  cases c <;> simp [spL, spR, spJ]

/-- A sum over all spins is a sum over the spins of the two blocks. -/
theorem sum_spin {M : Type*} [AddCommMonoid M] (e : Fin k ⊕ Fin l ≃ Fin n) (f : Spin n → M) :
    ∑ s, f s = ∑ t₂, ∑ t₁, f (spJ e t₁ t₂) := by
  let E : Spin k × Spin l ≃ Spin n :=
    ⟨fun c => spJ e c.1 c.2, fun s => (spL e s, spR e s),
      fun c => Prod.ext (spL_spJ e _ _) (spR_spJ e _ _), fun s => spJ_res e s⟩
  rw [← E.sum_comp f, Fintype.sum_prod_type_right]
  rfl

/-- Fubini with spins, for the division of the electrons into two blocks. -/
theorem sum_integral_join {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Fin k ⊕ Fin l ≃ Fin n) {G : Spin n → Pos n → F} (hG : ∀ s, Integrable (G s)) :
    (∀ t₂, Integrable fun z => ∑ t₁, ∫ y, G (spJ e t₁ t₂) (join e y z)) ∧
    ∑ s, ∫ x, G s x = ∑ t₂, ∫ z, ∑ t₁, ∫ y, G (spJ e t₁ t₂) (join e y z) := by
  have h1 : ∀ s, Integrable fun z => ∫ y, G s (join e y z) := fun s =>
    ((integrable_join_iff e).2 (hG s)).integral_prod_right
  refine ⟨fun t₂ => integrable_finsetSum _ fun t₁ _ => h1 _, ?_⟩
  rw [sum_spin e]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [integral_finsetSum _ fun t₁ _ => h1 _]
  exact Finset.sum_congr rfl fun t₁ _ => integral_join e (hG _)

/-! ## Products and partial inner products -/

/-- The product `a ⊗ b` of a function of the first and a function of the second block. -/
def wt (e : Fin k ⊕ Fin l ≃ Fin n) (a : Wavefn k) (b : Wavefn l) : Wavefn n :=
  fun s => tens e (a (spL e s)) (b (spR e s))

/-- The partial inner product `⟨a, J⟩` over the first block, a function of the second block. -/
noncomputable def con (e : Fin k ⊕ Fin l ≃ Fin n) (a : Wavefn k) (J : Wavefn n) : Wavefn l :=
  fun t₂ z => ovl a fun t₁ y => J (spJ e t₁ t₂) (join e y z)

/-- Products of `L²` functions are in `L²`. -/
theorem L2_wt (e : Fin k ⊕ Fin l ≃ Fin n) {a : Wavefn k} {b : Wavefn l} (ha : L2 a) (hb : L2 b) :
    L2 (wt e a b) := fun _ => memLp_tens e (ha _) (hb _)

/-- Exchanging the blocks exchanges the factors. -/
theorem wt_swapB (e : Fin k ⊕ Fin l ≃ Fin n) (a : Wavefn k) (b : Wavefn l) :
    wt (swapB e) b a = wt e a b :=
  funext fun s => tens_swapB e (a (spL e s)) (b (spR e s))

/-- `conj(f) g` is integrable for `f, g ∈ L²`. -/
theorem integrable_conj_mul {f g : Pos n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun x => conj (f x) * g x :=
  hf.star.integrable_mul hg

/-- **Fubini:** `⟨a ⊗ b, J⟩ = ⟨b, ⟨a, J⟩⟩`. -/
theorem ovl_wt (e : Fin k ⊕ Fin l ≃ Fin n) {a : Wavefn k} {b : Wavefn l} {J : Wavefn n}
    (ha : L2 a) (hb : L2 b) (hJ : L2 J) : ovl (wt e a b) J = ovl b (con e a J) := by
  rw [ovl, (sum_integral_join e fun s => integrable_conj_mul (L2_wt e ha hb s) (hJ s)).2, ovl]
  refine Finset.sum_congr rfl fun t₂ _ => integral_congr_ae (.of_forall fun z => ?_)
  simp only [wt, spL_spJ, spR_spJ, tens_join, con, ovl, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  ring

/-- `⟨w, J⟩` over the second block. -/
theorem ovl_wt_right (e : Fin k ⊕ Fin l ≃ Fin n) {a : Wavefn k} {b : Wavefn l} {J : Wavefn n}
    (ha : L2 a) (hb : L2 b) (hJ : L2 J) :
    ovl (wt e a b) J = ovl a (con (swapB e) b J) := by
  rw [← wt_swapB, ovl_wt (swapB e) hb ha hJ]

theorem conj_ovl (f g : Wavefn n) : conj (ovl f g) = ovl g f := by
  simp only [ovl, map_sum, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

/-- `⟨a ⊗ b, a' ⊗ b'⟩ = ⟨a, a'⟩ ⟨b, b'⟩`. -/
theorem ovl_wt_wt (e : Fin k ⊕ Fin l ≃ Fin n) {a a' : Wavefn k} {b b' : Wavefn l}
    (ha : L2 a) (hb : L2 b) (ha' : L2 a') (hb' : L2 b') :
    ovl (wt e a b) (wt e a' b') = ovl a a' * ovl b b' := by
  rw [ovl_wt e ha hb (L2_wt e ha' hb')]
  have h : con e a (wt e a' b') = fun t z => ovl a a' * b' t z := by
    funext t z
    simp only [con, ovl, wt, spL_spJ, spR_spJ, tens_join, ← mul_assoc, integral_mul_const,
      Finset.sum_mul]
  rw [h, ovl, show ovl b b' = ∑ t, ∫ z, conj (b t z) * b' t z from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  ring

/-- The partial inner product of `L²` functions is in `L²`: `|⟨a, J(·, z)⟩|² ≤ ‖a‖² ‖J(·, z)‖²`. -/
theorem L2_con (e : Fin k ⊕ Fin l ≃ Fin n) {a : Wavefn k} {J : Wavefn n} (ha : L2 a)
    (hJ : L2 J) : L2 (con e a J) := fun t₂ => by
  have hm : ∀ t₁, AEStronglyMeasurable
      (fun c : Pos k × Pos l => J (spJ e t₁ t₂) (join e c.1 c.2)) (volume.prod volume) := by
    intro t₁
    have h := (hJ (spJ e t₁ t₂)).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_joinEquiv e)
    simpa only [Function.comp_def, joinEquiv_apply, Measure.volume_eq_prod] using h
  have h1 : AEStronglyMeasurable (con e a J t₂) volume := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun t₁ _ => ?_
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      (ha t₁).aestronglyMeasurable.comp_fst).mul (hm t₁)).prod_swap.integral_prod_right'
  have h2 := fun s => ((memLp_two_iff (J s)).1 (hJ s)).2
  have h3 : ∀ᵐ z : Pos l, L2 fun t₁ (y : Pos k) => J (spJ e t₁ t₂) (join e y z) := by
    refine Filter.eventually_all.2 fun t₁ => ?_
    filter_upwards [(hm t₁).prodMk_right,
      ((integrable_join_iff e).2 (h2 (spJ e t₁ t₂))).prod_left_ae] with z h4 h5
    exact (memLp_two_iff _).2 ⟨h4, h5⟩
  refine (memLp_two_iff _).2 ⟨h1, ?_⟩
  refine (((sum_integral_join e h2).1 t₂).const_mul (nSq a)).mono' (h1.norm.pow 2) ?_
  filter_upwards [h3] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_ovl_sq_le ha hz

/-! ## The inequality `‖(1 - P₁)(1 - P₂) J‖² ≥ 0` -/

/-- Four vectors with the inner products of `J`, `P₁ J`, `P₂ J`, `P₁ P₂ J` for commuting orthogonal
projections `P₁`, `P₂`: `‖P₁ J‖² + ‖P₂ J‖² ≤ ‖J‖² + ‖P₁ P₂ J‖²`. -/
theorem add_le_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x g h m : H} {a b c : ℝ} (gx : inner ℂ g x = (a : ℂ)) (gg : inner ℂ g g = (a : ℂ))
    (hx : inner ℂ h x = (b : ℂ)) (hh : inner ℂ h h = (b : ℂ)) (mx : inner ℂ m x = (c : ℂ))
    (mm : inner ℂ m m = (c : ℂ)) (gh : inner ℂ g h = (c : ℂ)) (gm : inner ℂ g m = (c : ℂ))
    (hm : inner ℂ h m = (c : ℂ)) : a + b ≤ ‖x‖ ^ 2 + c := by
  have sy : ∀ {v w : H} {t : ℝ}, inner ℂ v w = (t : ℂ) → inner ℂ w v = (t : ℂ) := by
    intro v w t h
    rw [← inner_conj_symm, h, Complex.conj_ofReal]
  have nn : ∀ v : H, (inner ℂ v v : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : (inner ℂ (x - g - h + m) (x - g - h + m) : ℂ)
      = ((‖x‖ ^ 2 - a - b + c : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, gx, gg, hx, hh, mx,
      mm, gh, gm, hm, sy gx, sy hx, sy mx, sy gh, sy gm, sy hm, nn x]
    push_cast
    ring
  have h2 : ‖x - g - h + m‖ ^ 2 = ‖x‖ ^ 2 - a - b + c := by
    rw [nn] at h1
    exact Complex.ofReal_injective h1
  linarith [sq_nonneg ‖x - g - h + m‖]

/-- **Two frames.**  Let `u`, `w` be orthonormal frames of functions of the first and of the second
block, and `J ∈ L²`.  Then
`∑_i ‖⟨u_i, J⟩‖² + ∑_j ‖⟨w_j, J⟩‖² ≤ ‖J‖² + ∑_{ij} |⟨u_i ⊗ w_j, J⟩|²`. -/
theorem sum_nSq_con_le (e : Fin k ⊕ Fin l ≃ Fin n) {u : Fin p → Wavefn k} {w : Fin q → Wavefn l}
    (hu : Frame u) (hw : Frame w) {J : Wavefn n} (hJ : L2 J) :
    ∑ i, nSq (con e (u i) J) + ∑ j, nSq (con (swapB e) (w j) J)
      ≤ nSq J + ∑ i, ∑ j, ‖ovl (wt e (u i) (w j)) J‖ ^ 2 := by
  have lA := fun i => L2_con e (hu.1 i) hJ
  have lB := fun j => L2_con (swapB e) (hw.1 j) hJ
  -- the overlaps `c i j`, and their expressions by the partial inner products
  have cA : ∀ i j, ovl (w j) (con e (u i) J) = ovl (wt e (u i) (w j)) J := fun i j =>
    (ovl_wt e (hu.1 i) (hw.1 j) hJ).symm
  have cB : ∀ i j, ovl (u i) (con (swapB e) (w j) J) = ovl (wt e (u i) (w j)) J := fun i j =>
    (ovl_wt_right e (hu.1 i) (hw.1 j) hJ).symm
  have cA' : ∀ i j, ovl (con e (u i) J) (w j) = conj (ovl (wt e (u i) (w j)) J) := fun i j => by
    rw [← cA, conj_ovl]
  have cB' : ∀ i j, ovl (con (swapB e) (w j) J) (u i) = conj (ovl (wt e (u i) (w j)) J) :=
    fun i j => by rw [← cB, conj_ovl]
  -- the vectors `J`, `u_i ⊗ ⟨u_i, J⟩`, `⟨w_j, J⟩ ⊗ w_j`, `u_i ⊗ w_j`
  let x : L2Spin n := C1.toHilb J hJ
  let g : Fin p → L2Spin n := fun i => C1.toHilb _ (L2_wt e (hu.1 i) (lA i))
  let h : Fin q → L2Spin n := fun j => C1.toHilb _ (L2_wt e (lB j) (hw.1 j))
  let m : Fin p → Fin q → L2Spin n := fun i j => C1.toHilb _ (L2_wt e (hu.1 i) (hw.1 j))
  have key := add_le_of_inner (x := x) (g := ∑ i, g i) (h := ∑ j, h j)
    (m := ∑ i, ∑ j, ovl (wt e (u i) (w j)) J • m i j) (a := ∑ i, nSq (con e (u i) J))
    (b := ∑ j, nSq (con (swapB e) (w j) J)) (c := ∑ i, ∑ j, ‖ovl (wt e (u i) (w j)) J‖ ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [C1.norm_toHilb_sq hJ] at key
  all_goals simp only [g, h, m, x, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    C1.inner_toHilb]
  · simp only [ovl_wt e (hu.1 _) (lA _) hJ, ovl_self]
    push_cast
    rfl
  · simp only [ovl_wt_wt e (hu.1 _) (lA _) (hu.1 _) (lA _), hu.2]
    simp [ovl_self]
  · simp only [ovl_wt_right e (lB _) (hw.1 _) hJ, ovl_self]
    push_cast
    rfl
  · simp only [ovl_wt_wt e (lB _) (hw.1 _) (lB _) (hw.1 _), hw.2]
    simp [ovl_self]
  · simp only [Complex.conj_mul']
    push_cast
    rfl
  · simp only [ovl_wt_wt e (hu.1 _) (hw.1 _) (hu.1 _) (hw.1 _), hu.2, hw.2]
    simp [Complex.mul_conj']
  · simp only [ovl_wt_wt e (hu.1 _) (lA _) (lB _) (hw.1 _), cA', cB]
    rw [Finset.sum_comm]
    simp [Complex.mul_conj']
  · simp only [ovl_wt_wt e (hu.1 _) (lA _) (hu.1 _) (hw.1 _), cA', hu.2]
    simp [Complex.mul_conj']
  · simp only [ovl_wt_wt e (lB _) (hw.1 _) (hu.1 _) (hw.1 _), cB', hw.2]
    simp [Complex.mul_conj']

/-! ## The excited mass of a block -/

/-- `excOn u S J = ‖J‖² - ∑_i ‖⟨u_i, J⟩‖²`, if the first block of `e` is the group `S` in increasing
order. -/
theorem excOn_eq_con (e : Fin k ⊕ Fin l ≃ Fin n) (S : Finset (Fin n)) (hS : S.card = k)
    (he : ∀ i, e (Sum.inl i) = S.orderIsoOfFin hS i) {u : Fin p → Wavefn k}
    (hu : ∀ i, L2 (u i)) {J : Wavefn n} (hJ : L2 J) :
    excOn u S hS J = nSq J - ∑ i, nSq (con e (u i) J) := by
  have hr : ∀ i, e (Sum.inr i) ∉ S := fun i hi => by
    obtain ⟨c, hc⟩ := exists_orderIso hS hi
    rw [← he] at hc
    exact Sum.inl_ne_inr (e.injective hc)
  let E : Fin l ≃ {j // j ∉ S} := Equiv.ofBijective (fun i => ⟨e (Sum.inr i), hr i⟩)
    ⟨fun i j h => Sum.inr_injective (e.injective (congrArg Subtype.val h)), fun j => by
      obtain ⟨c, hc⟩ := e.surjective j.1
      rcases c with i | i
      · exact absurd (hc ▸ he i ▸ (S.orderIsoOfFin hS i).2) j.2
      · exact ⟨i, Subtype.ext hc⟩⟩
  have hE : ∀ i, E.symm ⟨e (Sum.inr i), hr i⟩ = i := fun i => E.symm_apply_apply i
  have hg : ∀ {α : Type} (y : Fin k → α) (z : Fin l → α),
      glue S hS y (fun j => z (E.symm j)) = fun i => Sum.elim y z (e.symm i) := by
    intro α y z
    funext j
    obtain ⟨c, rfl⟩ := e.surjective j
    rcases c with i | i
    · rw [he, glue_orderIso, ← he]
      simp
    · rw [glue_of_notMem hS _ _ (hr i), hE]
      simp
  rw [excOn_eq S hS hu hJ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nSq, ← (E.arrowCongr (Equiv.refl (Fin 2))).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => E3) E).integral_comp']
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h1 : MeasurableEquiv.piCongrLeft (fun _ => E3) E z = fun j => z (E.symm j) :=
    funext fun j => mPiCongrLeft_const E z j
  have h2 : fibre S hS J (E.arrowCongr (Equiv.refl (Fin 2)) t)
      (MeasurableEquiv.piCongrLeft (fun _ => E3) E z)
      = fun t₁ y => J (spJ e t₁ t) (join e y z) := by
    funext t₁ y
    rw [h1]
    exact congrArg₂ J (hg t₁ t) (hg y z)
  exact congrArg (fun f => ‖ovl (u i) f‖ ^ 2) h2

/-- Two complementary groups of `k` and `l` among `k + l` electrons, both in increasing order, as a
division into blocks. -/
theorem exists_blocks {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l)
    (hn : k + l = n) (hST : Disjoint S T) : ∃ e : Fin k ⊕ Fin l ≃ Fin n,
      (∀ i, e (Sum.inl i) = S.orderIsoOfFin hS i) ∧ ∀ i, e (Sum.inr i) = T.orderIsoOfFin hT i := by
  let f : Fin k ⊕ Fin l → Fin n :=
    Sum.elim (fun i => (S.orderIsoOfFin hS i : Fin n)) fun i => (T.orderIsoOfFin hT i : Fin n)
  have hf : Function.Injective f := by
    refine Function.Injective.sumElim
      (Subtype.val_injective.comp (S.orderIsoOfFin hS).injective)
      (Subtype.val_injective.comp (T.orderIsoOfFin hT).injective) fun i j h => ?_
    exact Finset.disjoint_left.1 hST (S.orderIsoOfFin hS i).2 (h ▸ (T.orderIsoOfFin hT j).2)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simp [hn]⟩), fun _ => rfl, fun _ => rfl⟩

/-- **The excited masses of two complementary groups.**
`‖J‖² - ∑_{ij} |⟨u_i ⊗ w_j, J⟩|² ≤ excOn u S J + excOn w T J` for orthonormal frames `u` of
functions of the electrons in `S` and `w` of functions of the electrons in `T`. -/
theorem le_excOn_add_excOn (e : Fin k ⊕ Fin l ≃ Fin n) {S T : Finset (Fin n)} (hS : S.card = k)
    (hT : T.card = l) (heS : ∀ i, e (Sum.inl i) = S.orderIsoOfFin hS i)
    (heT : ∀ i, e (Sum.inr i) = T.orderIsoOfFin hT i) {u : Fin p → Wavefn k}
    {w : Fin q → Wavefn l} (hu : Frame u) (hw : Frame w) {J : Wavefn n} (hJ : L2 J) :
    nSq J ≤ excOn u S hS J + excOn w T hT J + ∑ i, ∑ j, ‖ovl (wt e (u i) (w j)) J‖ ^ 2 := by
  rw [excOn_eq_con e S hS heS hu.1 hJ, excOn_eq_con (swapB e) T hT heT hw.1 hJ]
  linarith [sum_nSq_con_le e hu hw hJ]

end C2

end D69N

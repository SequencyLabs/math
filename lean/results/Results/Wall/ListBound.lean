import Results.Wall.ListBound.Algebra
import Results.Wall.ListBound.Claim

/-! Package A21: Lemma 15.1 (`list_bound`).  The exponential of `Σ_j 𝖬_j` is the product of the
site exponentials `(1 + T_j)(1 - S_j / 3)`; the product is expanded, and in each term the filters
`T` are bounded by the filters `S` (`ListBoundAux.claim`).  `t < 1` follows by convexity. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

open scoped IsMulCommutative

noncomputable section

namespace Results.Wall

namespace ListBoundAux

section Sub

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝒜 : Subalgebra ℂ (H →L[ℂ] H)} [IsMulCommutative 𝒜] {ι : Type*}

omit [CompleteSpace H] in
/-- A product in the subalgebra is the product of the operators in a list. -/
theorem val_prod_toList (I : Finset ι) (f : ι → 𝒜) :
    (∏ j ∈ I, f j : 𝒜).1 = (I.toList.map fun j => (f j).1).prod := by
  have h := map_list_prod 𝒜.val (I.toList.map f)
  rw [Finset.prod_map_toList, List.map_map] at h
  exact h

omit [CompleteSpace H] in
/-- The same, in the order of the sites. -/
theorem val_prod_ofFn {β : Type*} [LinearOrder β] (J : Finset β) (f : β → 𝒜) :
    (∏ j ∈ J, f j : 𝒜).1 = (List.ofFn fun k => (f (J.orderEmbOfFin rfl k)).1).prod := by
  have h1 : ∏ j ∈ J, f j = (List.ofFn fun k => f (J.orderEmbOfFin rfl k)).prod := by
    rw [List.prod_ofFn]
    conv_lhs => rw [← J.image_orderEmbOfFin_univ rfl]
    exact Finset.prod_image fun a _ b _ h => (J.orderEmbOfFin rfl).injective h
  have h2 := map_list_prod 𝒜.val (List.ofFn fun k => f (J.orderEmbOfFin rfl k))
  rw [List.map_ofFn] at h2
  rw [h1]
  exact h2

/-- A product of projections in a commutative subalgebra is a projection. -/
theorem star_prod (I : Finset ι) (f : ι → 𝒜) (h : ∀ j ∈ I, IsStarProjection (f j).1) :
    IsStarProjection (∏ j ∈ I, f j : 𝒜).1 := by
  refine Finset.prod_induction f (fun X : 𝒜 => IsStarProjection X.1) (fun a b ha hb => ?_)
    (IsStarProjection.one _) h
  exact ha.mul hb ((Commute.all a b).map 𝒜.val)

end Sub

variable {ρ : ℝ} {m : ℕ} {T : Fin m → Test ρ} {p : Fin m → E3}

/-- The estimate of one term of the expansion. -/
theorem term_le (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {N K r : ℕ}
    (u : Fin K → Fin N → Orbital) (hu : ∀ i, Orthonormal ℂ (u i)) (rs : Fin K → ℕ)
    (hrs : ∀ i, rs i ≤ r) {x : ℝ} (hr : 1 ≤ r) (hm : (m : ℝ) ≤ x) (hx : (r : ℝ) ≤ x) {w : Sec N}
    (hw : w ∈ listSpace u rs) {𝒜 : Subalgebra ℂ (Sec N →L[ℂ] Sec N)} [IsMulCommutative 𝒜]
    (P' S' : Fin m → 𝒜) (hP : ∀ j, (P' j).1 = (T j).T (p j) N)
    (hS : ∀ j, (S' j).1 = (T j).S (p j) N) {I J : Finset (Fin m)} (hJ : J ⊆ I) :
    (inner ℂ w (((∏ j ∈ J, P' j) * rest S' I J : 𝒜).1 w) : ℂ).re
      ≤ K * rk r x * (1 / 2) ^ J.card * (inner ℂ w ((cellProd S' I).1 w) : ℂ).re := by
  have hSS : ∀ (n : ℕ) (i j : Fin m), Commute ((T i).S (p i) n) ((T j).S (p j) n) := by
    intro n i j
    by_cases h : i = j
    · rw [h]
    exact LocalIn.commute measurableSet_ball measurableSet_ball (win_disjoint (T := T) hp h)
      ((T i).S_local (p i)) ((T j).S_local (p j)) n
  have hstarS : ∀ (n : ℕ) (j : Fin m), IsStarProjection ((T j).S (p j) n) := fun n j =>
    ⟨((T j).S_proj (p j) n).2, ((T j).S_proj (p j) n).1⟩
  set s : Fin J.card → Fin m := ⇑(J.orderEmbOfFin rfl) with hs
  have hsinj : Function.Injective s := (J.orderEmbOfFin rfl).injective
  have hsmem : ∀ k, s k ∈ J := fun k => J.orderEmbOfFin_mem rfl k
  have hprodP : (∏ j ∈ J, P' j : 𝒜).1 = prodOp (fun k => (T (s k)).T (p (s k))) N := by
    rw [val_prod_ofFn]
    unfold prodOp
    simp only [hP, hs]
  have hprodS : (∏ j ∈ J, S' j : 𝒜).1 = prodOp (fun k => (T (s k)).S (p (s k))) N := by
    rw [val_prod_ofFn]
    unfold prodOp
    simp only [hS, hs]
  set Ys : List Op := ((I \ J).toList.map fun j => (T j).S (p j)) ++
    (Iᶜ.toList.map fun j n => 1 - (T j).S (p j) n) with hYs
  have hout : ∀ Y ∈ Ys, ∃ j, j ∉ J ∧
      (Y = (T j).S (p j) ∨ Y = fun n => 1 - (T j).S (p j) n) := by
    intro Y hY
    rcases List.mem_append.1 hY with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact ⟨j, (Finset.mem_sdiff.1 (Finset.mem_toList.1 hj)).2, Or.inl rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact ⟨j, fun h' => Finset.mem_compl.1 (Finset.mem_toList.1 hj) (hJ h'), Or.inr rfl⟩
  have hpass : ∀ Y ∈ Ys, ∀ (k : Fin J.card) (a : Idx T (s k)), Pass (mode T p (s k) a) Y := by
    intro Y hY k a
    obtain ⟨j, hj, h⟩ := hout Y hY
    have hne : j ≠ s k := fun e => hj (e ▸ hsmem k)
    have h1 := pass_S (T := T) hp hne a
    rcases h with rfl | rfl
    · exact h1
    · intro n
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, h1 n]
      exact congrArg (· - _) ((ContinuousLinearMap.comp_id _).trans
        (ContinuousLinearMap.id_comp _).symm)
  have hYc : ∀ (n : ℕ), ∀ Y ∈ Ys, ∀ Z ∈ Ys, Commute (Y n) (Z n) := by
    intro n Y hY Z hZ
    obtain ⟨i, _, hi⟩ := hout Y hY
    obtain ⟨j, _, hj⟩ := hout Z hZ
    have h := hSS n i j
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h
    · exact Commute.sub_right (Commute.one_right _) h
    · exact Commute.sub_left (Commute.one_left _) h
    · exact Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) h)
  have hYs' : ∀ (n : ℕ), ∀ Y ∈ Ys, IsStarProjection (Y n) := by
    intro n Y hY
    obtain ⟨i, _, hi⟩ := hout Y hY
    rcases hi with rfl | rfl
    · exact hstarS n i
    · exact (hstarS n i).one_sub
  have hYstar : ∀ n : ℕ, IsStarProjection (Ys.map fun Y => Y n).prod := by
    intro n
    refine list_star (fun A hA B hB => ?_) (fun A hA => ?_)
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hA
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hB
      exact hYc n Y hY Z hZ
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hA
      exact hYs' n Y hY
  have hYeig : ∀ Y ∈ Ys, ∀ (n : ℕ) (ψ : Fin n → Orbital), Adapted T p ψ →
      Eig (Y n) (slater ψ) := by
    intro Y hY n ψ hψ
    obtain ⟨j, _, h⟩ := hout Y hY
    rcases h with rfl | rfl
    · exact hψ.eig_S j
    · exact (hψ.eig_S j).one_sub
  have hq : (J.card : ℝ) ≤ x :=
    le_trans (Nat.cast_le.2 (le_trans (Finset.card_le_univ J) (by simp))) hm
  have hc := claim (T := T) hp u hu rs hrs hr hx hw s hsinj hq Ys hpass hYstar hYeig
  set Q' : 𝒜 := rest S' I J with hQ'
  have hQ : (Ys.map fun Y => Y N).prod = Q'.1 := by
    have h1 : Q'.1 = (∏ j ∈ I \ J, S' j : 𝒜).1 * (∏ j ∈ Iᶜ, (1 - S' j) : 𝒜).1 := rfl
    have h2 : ∀ j, (1 - S' j : 𝒜).1 = 1 - (T j).S (p j) N := fun j => by
      rw [← hS j]
      rfl
    rw [h1, val_prod_toList, val_prod_toList, hYs, List.map_append, List.prod_append,
      List.map_map, List.map_map]
    simp only [hS, h2]
    rfl
  have hQstar : IsStarProjection Q'.1 := hQ ▸ hYstar N
  -- move one factor `Q` to the left side of the inner product
  have hmove : ∀ Y : 𝒜, (inner ℂ w ((Y * Q' : 𝒜).1 w) : ℂ).re
      = (inner ℂ (Q'.1 w) (Y.1 (Q'.1 w)) : ℂ).re := by
    intro Y
    have hQQ : Q' * Q' = Q' := Subtype.ext hQstar.isIdempotentElem.eq
    have h : Y * Q' = Q' * (Y * Q') := by
      rw [mul_left_comm, hQQ]
    have h' : (Y * Q' : 𝒜).1 w = Q'.1 (Y.1 (Q'.1 w)) := by
      conv_lhs => rw [h]
      rfl
    rw [h', ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hQstar.isSelfAdjoint.star_eq]
  rw [← prod_mul_rest S' hJ, ← hQ', hmove, hmove, hprodP, hprodS, ← hQ]
  exact hc

/-- The bound at `t = 1`. -/
theorem list_bound_one (T : Fin m → Test ρ) {p : Fin m → E3}
    (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {N K r : ℕ}
    (u : Fin K → Fin N → Orbital) (hu : ∀ i, Orthonormal ℂ (u i)) (rs : Fin K → ℕ)
    (hrs : ∀ i, rs i ≤ r) {x : ℝ} (hr : 1 ≤ r) (hm : (m : ℝ) ≤ x) (hx : (r : ℝ) ≤ x) {w : Sec N}
    (hw : w ∈ listSpace u rs) :
    (inner ℂ w (NormedSpace.exp ((1 : ℂ) • ∑ j, (T j).op (p j) N) w) : ℂ).re
      ≤ K * rk r x * ‖w‖ ^ 2 := by
  classical
  set P : Fin m → (Sec N →L[ℂ] Sec N) := fun j => (T j).T (p j) N with hP
  set S : Fin m → (Sec N →L[ℂ] Sec N) := fun j => (T j).S (p j) N with hS
  -- the site operators commute
  have hcross : ∀ (n : ℕ) (i j : Fin m), i ≠ j → ∀ M M' : Op, LocalIn (win ρ (p i)) M →
      LocalIn (win ρ (p j)) M' → Commute (M n) (M' n) := fun n i j h M M' hM hM' =>
    LocalIn.commute measurableSet_ball measurableSet_ball (win_disjoint (T := T) hp h) hM hM' n
  have hSS : ∀ (n : ℕ) (i j : Fin m), Commute ((T i).S (p i) n) ((T j).S (p j) n) := by
    intro n i j
    by_cases h : i = j
    · rw [h]
    exact hcross n i j h _ _ ((T i).S_local (p i)) ((T j).S_local (p j))
  have hPP : ∀ i j, Commute (P i) (P j) := by
    intro i j
    by_cases h : i = j
    · rw [h]
    exact hcross N i j h _ _ ((T i).T_local (p i)) ((T j).T_local (p j))
  have hPS : ∀ i j, Commute (P i) (S j) := by
    intro i j
    by_cases h : i = j
    · subst h
      have h1 := (T i).T_proj (p i) N
      exact h1.2.2.2.trans h1.2.2.1.symm
    exact hcross N i j h _ _ ((T i).T_local (p i)) ((T j).S_local (p j))
  -- the commutative algebra generated by them
  set 𝒜 : Subalgebra ℂ (Sec N →L[ℂ] Sec N) := Algebra.adjoin ℂ (Set.range P ∪ Set.range S) with h𝒜
  have hcomm : ∀ a ∈ Set.range P ∪ Set.range S, ∀ b ∈ Set.range P ∪ Set.range S,
      a * b = b * a := by
    rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (hPP i j).eq
    · exact (hPS i j).eq
    · exact (hPS j i).symm.eq
    · exact (hSS N i j).eq
  have : IsMulCommutative 𝒜 :=
    Algebra.isMulCommutative_adjoin ℂ fun a ha b hb _ => hcomm a ha b hb
  set P' : Fin m → 𝒜 := fun j => ⟨P j, Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)⟩ with hP'
  set S' : Fin m → 𝒜 := fun j => ⟨S j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩ with hS'
  have hPS' : ∀ j, P' j * S' j = P' j := fun j => Subtype.ext ((T j).T_proj (p j) N).2.2.2
  -- the exponential is the product of the site exponentials
  set M' : Fin m → 𝒜 := fun j =>
    ((Real.log 2 : ℝ) : ℂ) • P' j - ((Real.log (3 / 2) : ℝ) : ℂ) • S' j with hM'
  have hM : ∀ j, (M' j).1 = (T j).op (p j) N := fun j => rfl
  have hsite : ∀ j, NormedSpace.exp ((T j).op (p j) N)
      = ((1 + P' j) * (1 - (1 / 3 : ℂ) • S' j) : 𝒜).1 := by
    intro j
    have h := (T j).exp_op (p j) N
    unfold expOp at h
    rw [Complex.ofReal_one, one_smul] at h
    exact h
  have hexp : ∀ I : Finset (Fin m), NormedSpace.exp (∑ j ∈ I, (T j).op (p j) N)
      = (∏ j ∈ I, ((1 + P' j) * (1 - (1 / 3 : ℂ) • S' j)) : 𝒜).1 := by
    intro I
    induction I using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.prod_empty, NormedSpace.exp_zero]
      rfl
    | insert j I hj ih =>
      have hsum : ∑ i ∈ I, (T i).op (p i) N = (∑ i ∈ I, M' i).1 :=
        (map_sum 𝒜.val M' I).symm
      have hc : Commute ((T j).op (p j) N) (∑ i ∈ I, (T i).op (p i) N) := by
        rw [hsum, ← hM j]
        exact (Commute.all (M' j) (∑ i ∈ I, M' i)).map 𝒜.val
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      let _ : NormedAlgebra ℚ (Sec N →L[ℂ] Sec N) :=
        NormedAlgebra.restrictScalars ℚ ℂ (Sec N →L[ℂ] Sec N)
      rw [NormedSpace.exp_add_of_commute hc, hsite j, ih]
      rfl
  -- the functional `⟨w, · w⟩`
  set φ : 𝒜 → ℝ := fun X => (inner ℂ w (X.1 w) : ℂ).re with hφ
  have hφsum : ∀ {ι : Type} (I : Finset ι) (f : ι → 𝒜), φ (∑ i ∈ I, f i) = ∑ i ∈ I, φ (f i) := by
    intro ι I f
    have h : (∑ i ∈ I, f i).1 = ∑ i ∈ I, (f i).1 := map_sum 𝒜.val f I
    simp only [hφ, h, sum_apply, inner_sum, Complex.re_sum]
  have hφsmul : ∀ (c : ℝ) (X : 𝒜), φ (((c : ℂ)) • X) = c * φ X := by
    intro c X
    have h : ((c : ℂ) • X).1 = (c : ℂ) • X.1 := rfl
    simp only [hφ, h, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  -- the cells are projections
  have hstarS : ∀ j : Fin m, IsStarProjection (S' j).1 := fun j =>
    ⟨((T j).S_proj (p j) N).2, ((T j).S_proj (p j) N).1⟩
  have hφone : φ 1 = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  have hterm : ∀ I J : Finset (Fin m), J ⊆ I →
      φ ((∏ j ∈ J, P' j) * rest S' I J) ≤ K * rk r x * (1 / 2) ^ J.card * φ (cellProd S' I) :=
    fun I J hJ => term_le hp u hu rs hrs hr hm hx hw P' S' (fun _ => rfl) (fun _ => rfl) hJ
  -- sum over the terms
  have hA : NormedSpace.exp ((1 : ℂ) • ∑ j, (T j).op (p j) N)
      = (∑ I : Finset (Fin m), (((2 / 3 : ℝ) ^ I.card : ℝ) : ℂ) •
          ∑ J ∈ I.powerset, (∏ j ∈ J, P' j) * rest S' I J : 𝒜).1 := by
    rw [one_smul, hexp, expand P' S' hPS']
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hA]
  change φ _ ≤ _
  rw [hφsum]
  calc _ ≤ ∑ I : Finset (Fin m), K * rk r x * φ (cellProd S' I) := by
        refine Finset.sum_le_sum fun I _ => ?_
        rw [hφsmul, hφsum]
        have h := Finset.sum_le_sum fun J (hJ : J ∈ I.powerset) =>
          hterm I J (Finset.mem_powerset.1 hJ)
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_half_pow] at h
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
        have h23 : (2 / 3 : ℝ) ^ I.card * (3 / 2) ^ I.card = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (K * rk r x * φ (cellProd S' I)) * h23
    _ = K * rk r x * ‖w‖ ^ 2 := by
        rw [← Finset.mul_sum, ← hφsum, sum_cellProd, hφone]

end ListBoundAux

open ListBoundAux in
/-- Lemma 15.1. The test may differ from site to site. -/
theorem list_bound {ρ : ℝ} {m : ℕ} (T : Fin m → Test ρ) {p : Fin m → E3}
    (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {N K r : ℕ}
    (u : Fin K → Fin N → Orbital) (hu : ∀ i, Orthonormal ℂ (u i)) (rs : Fin K → ℕ)
    (hrs : ∀ i, rs i ≤ r) {x : ℝ} (hr : 1 ≤ r) (hm : (m : ℝ) ≤ x) (hx : (r : ℝ) ≤ x) {w : Sec N}
    (hw : w ∈ listSpace u rs) :
    (inner ℂ w (expOp t (fun n => ∑ j, (T j).op (p j) n) N w) : ℂ).re 
      ≤ K * rk r x * ‖w‖ ^ 2 := by
  have h1 := list_bound_one T hp u hu rs hrs hr hm hx hw
  have hsa : IsSelfAdjoint (∑ j, (T j).op (p j) N) :=
    isSelfAdjoint_sum _ fun j _ => (T j).op_sa (p j) N
  have h := re_inner_exp_le hsa w t0 t1
  refine h.trans ?_
  by_cases hw0 : w = 0
  · simp [hw0]
  have hK : K ≠ 0 := by
    rintro rfl
    apply hw0
    have h0 : listSpace u rs = ⊥ := by
      unfold listSpace
      rw [iSup_of_empty]
      exact IsClosed.submodule_topologicalClosure_eq (by simp)
    rwa [h0, Submodule.mem_bot] at hw
  have hB : 1 ≤ (K : ℝ) * rk r x :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hK))
      (one_le_rk hr hx)
  have h2 : (1 - t) * ‖w‖ ^ 2 ≤ (1 - t) * (K * rk r x * ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hB) (sub_nonneg.2 t1)
  have h3 := mul_le_mul_of_nonneg_left h1 t0
  linear_combination h2 + h3

end Results.Wall

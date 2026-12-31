import Results.Wall.Lift.Curry

/-! Package A38: a bounded operator `T` on `L²(dy)` with spins, applied to every fibre `(x, c)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal
open D69N (E3 Pos Spin L2Spin AntisymL2)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n : ℕ}

/-! ### Labels -/

/-- The label with memory `k.1`, pair spins `k.2` and spectator spins `s`. -/
def lab (k : Fin r × Fin 2 × Fin 2) (s : Spin n) : Lab r n :=
  (k.1, Fin.cons k.2.1 (Fin.cons k.2.2 s))

/-- Labels are the triples `k` with the spectator spins. -/
def labE (r n : ℕ) : (Fin r × Fin 2 × Fin 2) × Spin n ≃ Lab r n where
  toFun q := lab q.1 q.2
  invFun l := ((l.1, l.2 0, l.2 1), Fin.tail (Fin.tail l.2))
  left_inv q := by
    obtain ⟨⟨i, a, b⟩, s⟩ := q
    have h1 : (Fin.cons a (Fin.cons b s) : Spin (n + 2)) 1 = b := by
      rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
    simp only [lab, Fin.cons_zero, Fin.tail_cons, h1]
  right_inv l := by
    obtain ⟨i, s⟩ := l
    have h1 : s 1 = Fin.tail s 0 := by rw [Fin.tail, Fin.succ_zero_eq_one]
    simp only [lab, h1, Fin.cons_self_tail]

/-! ### Sections -/

/-- The section of `a` at `p = (x, c)`, a function of the spectators. -/
def secL (a : ZL r n) (k : Fin r × Fin 2 × Fin 2) (p : E3 × E3) : L2Spin n :=
  WithLp.toLp 2 fun s => (curryZ n (a (lab k s)) : E3 × E3 → Lp ℂ 2 (volume : Measure (Pos n))) p

/-- `α` is the section at `p` of the family of functions `f`. -/
def Rep (f : Lab r n → Pos (n + 2) → ℂ) (k : Fin r × Fin 2 × Fin 2) (p : E3 × E3)
    (α : L2Spin n) : Prop :=
  ∀ s, ∀ᵐ y : Pos n, (α s : Pos n → ℂ) y = f (lab k s) (splitE n (p, y))

/-- Almost every section represents the function. -/
theorem ae_rep (a : ZL r n) (k : Fin r × Fin 2 × Fin 2) :
    ∀ᵐ p : E3 × E3, Rep (fun l => (a l : Pos (n + 2) → ℂ)) k p (secL a k p) := by
  unfold Rep
  rw [ae_all_iff]
  intro s
  exact ae_curryZ (a (lab k s))

/-- A section is determined by what it represents. -/
theorem Rep.unique {f : Lab r n → Pos (n + 2) → ℂ} {k : Fin r × Fin 2 × Fin 2} {p : E3 × E3}
    {α β : L2Spin n} (hα : Rep f k p α) (hβ : Rep f k p β) : α = β := by
  refine PiLp.ext fun s => Lp.ext ?_
  filter_upwards [hα s, hβ s] with y a b
  rw [a, b]

/-- Two measurable families with the same sections agree. -/
theorem ae_eq_of_rep {f g : Lab r n → Pos (n + 2) → ℂ}
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) (hg : ∀ l, AEStronglyMeasurable (g l) volume)
    (h : ∀ k, ∀ᵐ p : E3 × E3, ∃ α : L2Spin n, Rep f k p α ∧ Rep g k p α) (l : Lab r n) :
    f l =ᵐ[volume] g l := by
  obtain ⟨⟨k, s⟩, rfl⟩ := (labE r n).surjective l
  refine ae_eq_of_split (hf _) (hg _) ?_
  filter_upwards [h k] with p ⟨α, h1, h2⟩
  filter_upwards [h1 s, h2 s] with y a b
  exact a.symm.trans b

/-- The permutation of the spectators on the split variables. -/
theorem splitE_comp_liftP (π : Equiv.Perm (Fin n)) (p : E3 × E3) (y : Pos n) :
    splitE n (p, y) ∘ liftP π = splitE n (p, y ∘ π) := by
  rw [splitE_apply, splitE_apply]
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · rfl
  · rfl
  · rfl

/-- The same on the labels. -/
theorem lab_comp_liftP (π : Equiv.Perm (Fin n)) (k : Fin r × Fin 2 × Fin 2) (s : Spin n) :
    ((lab k s).1, (lab k s).2 ∘ liftP π) = lab k (s ∘ π) := by
  refine Prod.ext rfl ?_
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · rfl
  · rfl
  · rfl

/-- The sections of a function that is antisymmetric in the spectators are antisymmetric. -/
theorem ae_secL_mem (a : ZL r n) (ha : TailAnti (fun l => (a l : Pos (n + 2) → ℂ)))
    (k : Fin r × Fin 2 × Fin 2) : ∀ᵐ p : E3 × E3, secL a k p ∈ AntisymL2 n := by
  have h : ∀ᵐ p : E3 × E3, ∀ (π : Equiv.Perm (Fin n)) (s : Spin n), ∀ᵐ y : Pos n,
      (a (lab k (s ∘ π)) : Pos (n + 2) → ℂ) (splitE n (p, y ∘ π))
        = ((Equiv.Perm.sign π : ℤ) : ℂ) * a (lab k s) (splitE n (p, y)) := by
    rw [ae_all_iff]
    intro π
    rw [ae_all_iff]
    intro s
    filter_upwards [ae_split (P := fun z =>
      (a (k.1, (lab k s).2 ∘ liftP π) : Pos (n + 2) → ℂ) (z ∘ liftP π)
        = ((Equiv.Perm.sign π : ℤ) : ℂ) * (a (k.1, (lab k s).2) : Pos (n + 2) → ℂ) z)
      (ha π k.1 (lab k s).2)] with p hp
    filter_upwards [hp] with y hy
    rw [splitE_comp_liftP] at hy
    rw [← lab_comp_liftP π k s]
    exact hy
  filter_upwards [h, ae_rep a k] with p hp hr π s
  filter_upwards [hp π s,
    (D69N.measurePreserving_comp_perm π).quasiMeasurePreserving.ae (hr (s ∘ π)), hr s]
    with y h1 h2 h3
  rw [h2, h1, h3]

/-! ### The fibrewise operator -/

/-- The matrix entry `s s'` of `T`. -/
def entry (T : L2Spin n →L[ℂ] L2Spin n) (s s' : Spin n) :
    Lp ℂ 2 (volume : Measure (Pos n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos n)) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s) ∘L T ∘L
    ((PiLp.continuousLinearEquiv 2 ℂ
        fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s')

/-- `T` through its matrix entries. -/
theorem sum_entry (T : L2Spin n →L[ℂ] L2Spin n) (v : L2Spin n) (s : Spin n) :
    ∑ s', entry T s s' (v s') = T v s := by
  have e : v = ∑ s', (PiLp.continuousLinearEquiv 2 ℂ
      fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))).symm (Pi.single s' (v s')) := by
    rw [← map_sum, Finset.univ_sum_single (fun s' => v s')]
    rfl
  have h : (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s) (T v)
      = ∑ s', entry T s s' (v s') := by
    conv_lhs => rw [e]
    rw [map_sum, map_sum]
    rfl
  exact h.symm

/-- One component of the fibrewise operator. -/
def ampC (T : L2Spin n →L[ℂ] L2Spin n) (k : Fin r × Fin 2 × Fin 2) (s : Spin n) :
    ZL r n →L[ℂ] Lp ℂ 2 (volume : Measure (Pos (n + 2))) :=
  (curryZ n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ∑ s' : Spin n, (entry T s s').compLpL 2 (volume : Measure (E3 × E3)) ∘L
      (curryZ n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      PiLp.proj (𝕜 := ℂ) 2 (fun _ : Lab r n => Lp ℂ 2 (volume : Measure (Pos (n + 2)))) (lab k s')

/-- `T` applied to every fibre. -/
def amp (T : L2Spin n →L[ℂ] L2Spin n) : ZL r n →L[ℂ] ZL r n :=
  (PiLp.continuousLinearEquiv 2 ℂ
      fun _ : Lab r n => Lp ℂ 2 (volume : Measure (Pos (n + 2)))).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun l => ampC T ((labE r n).symm l).1 ((labE r n).symm l).2

/-- The components of `amp T a`. -/
theorem amp_apply (T : L2Spin n →L[ℂ] L2Spin n) (a : ZL r n) (k : Fin r × Fin 2 × Fin 2)
    (s : Spin n) : amp T a (lab k s) = ampC T k s a := by
  have e : (labE r n).symm (lab k s) = (k, s) := (labE r n).symm_apply_apply (k, s)
  change ampC T ((labE r n).symm (lab k s)).1 ((labE r n).symm (lab k s)).2 a = _
  rw [e]

/-- The section of `amp T a` is `T` applied to the section of `a`. -/
theorem ae_secL_amp (T : L2Spin n →L[ℂ] L2Spin n) (a : ZL r n) (k : Fin r × Fin 2 × Fin 2) :
    ∀ᵐ p : E3 × E3, secL (amp T a) k p = T (secL a k p) := by
  have h : ∀ s : Spin n, ∀ᵐ p : E3 × E3, (secL (amp T a) k p) s = T (secL a k p) s := by
    intro s
    set F : Spin n → Lp (Lp ℂ 2 (volume : Measure (Pos n))) 2 (volume : Measure (E3 × E3)) :=
      fun s' => (entry T s s').compLpL 2 (volume : Measure (E3 × E3))
        (curryZ n (a (lab k s'))) with hF
    have e : curryZ n (amp T a (lab k s)) = ∑ s', F s' := by
      rw [amp_apply]
      have : ampC T k s a = (curryZ n).symm (∑ s', F s') := by
        simp only [ampC, ContinuousLinearMap.comp_apply, sum_apply]
        rfl
      rw [this, LinearIsometryEquiv.apply_symm_apply]
    have h1 : ∀ᵐ p : E3 × E3, ∀ s', (F s' : E3 × E3 → Lp ℂ 2 (volume : Measure (Pos n))) p
        = entry T s s' ((secL a k p) s') := by
      rw [ae_all_iff]
      intro s'
      exact (entry T s s').coeFn_compLpL (curryZ n (a (lab k s')))
    filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ F] with p hp hs
    change (curryZ n (amp T a (lab k s)) : E3 × E3 → Lp ℂ 2 (volume : Measure (Pos n))) p = _
    rw [e, hs, Finset.sum_apply, ← sum_entry T (secL a k p) s]
    exact Finset.sum_congr rfl fun s' _ => hp s'
  rw [← ae_all_iff] at h
  filter_upwards [h] with p hp
  exact PiLp.ext hp

/-- `amp T b` is `h` if `T` maps the sections of `b` to those of `h`. -/
theorem amp_ae_eq (T : L2Spin n →L[ℂ] L2Spin n) (b : ZL r n) {h : Lab r n → Pos (n + 2) → ℂ}
    (hm : ∀ l, AEStronglyMeasurable (h l) volume)
    (H : ∀ k, ∀ᵐ p : E3 × E3, Rep h k p (T (secL b k p))) (l : Lab r n) :
    (amp T b l : Pos (n + 2) → ℂ) =ᵐ[volume] h l := by
  refine ae_eq_of_rep (f := fun l => (amp T b l : Pos (n + 2) → ℂ))
    (fun l => Lp.aestronglyMeasurable _) hm (fun k => ?_) l
  filter_upwards [H k, ae_rep (amp T b) k, ae_secL_amp T b k] with p h1 h2 h3
  exact ⟨_, h2, h3.symm ▸ h1⟩

/-! ### Self-adjointness -/

/-- The inner product through the sections. -/
theorem inner_eq_integral (a b : ZL r n) :
    (inner ℂ a b : ℂ) = ∑ k, ∫ p : E3 × E3, inner ℂ (secL a k p) (secL b k p) := by
  rw [PiLp.inner_apply, ← (labE r n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ s : Spin n, (inner ℂ (a (labE r n (k, s))) (b (labE r n (k, s))) : ℂ)
      = ∫ p : E3 × E3, inner ℂ (secL a k p s) (secL b k p s) := fun s => by
    change inner ℂ (a (lab k s)) (b (lab k s)) = _
    rw [← (curryZ n).inner_map_map, L2.inner_def]
    rfl
  simp only [e]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [PiLp.inner_apply]
  · intro s _
    exact L2.integrable_inner (curryZ n (a (lab k s))) (curryZ n (b (lab k s)))

/-- `amp T` is self-adjoint if `T` is. -/
theorem isSelfAdjoint_amp (T : L2Spin n →L[ℂ] L2Spin n) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (amp (r := r) T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro a b
  change (inner ℂ (amp T a) b : ℂ) = inner ℂ a (amp T b)
  rw [inner_eq_integral, inner_eq_integral]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  filter_upwards [ae_secL_amp T a k, ae_secL_amp T b k] with p h1 h2
  rw [h1, h2]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) _ _

end Results.Wall.LiftAux

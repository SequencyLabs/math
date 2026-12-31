import Results.Wall.Fields

/-! Algebra of annihilators: an annihilator `a(g)` passes through the filters built from modes
orthogonal to `g`, and the projection onto "none of the modes is occupied". -/

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.ConjFieldAux

section Gen

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The adjoint of a negative. -/
theorem adjoint_neg' (A : E →L[ℂ] F) :
    ContinuousLinearMap.adjoint (-A) = -ContinuousLinearMap.adjoint A :=
  map_neg _ A

/-- The adjoint of a finite sum. -/
theorem adjoint_sum' {ι : Type*} (s : Finset ι) (A : ι → E →L[ℂ] F) :
    ContinuousLinearMap.adjoint (∑ i ∈ s, A i) = ∑ i ∈ s, ContinuousLinearMap.adjoint (A i) :=
  map_sum _ A s

omit [CompleteSpace E] in
/-- A self-adjoint idempotent splits the norm. -/
theorem norm_sq_split (N : E →L[ℂ] E) (hs : ∀ x y, inner ℂ (N x) y = inner ℂ x (N y))
    (hi : ∀ x, N (N x) = N x) (x y : E) :
    ‖N x + (y - N y)‖ ^ 2 = ‖N x‖ ^ 2 + ‖y - N y‖ ^ 2 := by
  have h : inner ℂ (N x) (y - N y) = (0 : ℂ) := by
    rw [hs, map_sub, hi, sub_self, inner_zero_right]
  rw [sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

end Gen

/-- `a(f) a(g) = -a(g) a(f)`. -/
theorem ann_anti (f g : Orbital) (n : ℕ) :
    (ann f : Sec (n + 1) →L[ℂ] Sec n) ∘L (ann g : Sec (n + 2) →L[ℂ] Sec (n + 1))
      = -((ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L (ann f : Sec (n + 2) →L[ℂ] Sec (n + 1))) :=
  two_anti g f n

/-- `a*(u) a*(v) = -a*(v) a*(u)`. -/
theorem cre_anti (u v : Orbital) (n : ℕ) :
    (cre u : Sec (n + 1) →L[ℂ] Sec (n + 2)) ∘L (cre v : Sec n →L[ℂ] Sec (n + 1))
      = -((cre v : Sec (n + 1) →L[ℂ] Sec (n + 2)) ∘L (cre u : Sec n →L[ℂ] Sec (n + 1))) := by
  have h := congrArg ContinuousLinearMap.adjoint (ann_anti v u n)
  rwa [adjoint_neg', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h

/-- `a(g) a*(u) = -a*(u) a(g)` for orthogonal modes. -/
theorem ann_cre_of_orth {g u : Orbital} (h : inner ℂ g u = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 2) →L[ℂ] Sec (n + 1)) ∘L (cre u : Sec (n + 1) →L[ℂ] Sec (n + 2))
      = -((cre u : Sec n →L[ℂ] Sec (n + 1)) ∘L (ann g : Sec (n + 1) →L[ℂ] Sec n)) := by
  have h1 := car g u n
  rw [h, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- `a(g) a*(u) = 0` on the empty sector for orthogonal modes. -/
theorem ann_cre_zero {g u : Orbital} (h : inner ℂ g u = (0 : ℂ)) :
    (ann g : Sec 1 →L[ℂ] Sec 0) ∘L (cre u : Sec 0 →L[ℂ] Sec 1) = 0 := by
  rw [car_zero g u, h, zero_smul]

/-- `a(g) num(u) = num(u) a(g)` for orthogonal modes. -/
theorem ann_num {g u : Orbital} (h : inner ℂ g u = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L num u (n + 1) = num u n ∘L ann g := by
  cases n with
  | zero =>
    change (ann g : Sec 1 →L[ℂ] Sec 0) ∘L (cre u ∘L ann u)
      = (0 : Sec 0 →L[ℂ] Sec 0) ∘L (ann g : Sec 1 →L[ℂ] Sec 0)
    rw [← ContinuousLinearMap.comp_assoc, ann_cre_zero h, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.zero_comp]
  | succ m =>
    change (ann g : Sec (m + 2) →L[ℂ] Sec (m + 1)) ∘L (cre u ∘L ann u)
      = (cre u ∘L ann u) ∘L (ann g : Sec (m + 2) →L[ℂ] Sec (m + 1))
    rw [← ContinuousLinearMap.comp_assoc, ann_cre_of_orth h, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_assoc, ann_anti g u, ContinuousLinearMap.comp_neg, neg_neg,
      ContinuousLinearMap.comp_assoc]

/-- `empt` of a longer list. -/
theorem empt_cons (w : Orbital) (ws : List Orbital) (n : ℕ) :
    empt (w :: ws) n = (1 - num w n) ∘L empt ws n := by
  simp only [empt, List.map_cons, List.prod_cons]
  rfl

/-- `empt` of the empty list. -/
theorem empt_nil (n : ℕ) : empt [] n = 1 := rfl

/-- `a(g)` passes through `1 - num u` for orthogonal modes. -/
theorem ann_one_sub_num {g u : Orbital} (h : inner ℂ g u = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L (1 - num u (n + 1)) = (1 - num u n) ∘L ann g := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ann_num h]
  rfl

/-- `a(g)` passes through `empt ws` when `g` is orthogonal to all of `ws`. -/
theorem ann_empt {g : Orbital} (ws : List Orbital) (h : ∀ w ∈ ws, inner ℂ g w = (0 : ℂ))
    (n : ℕ) : (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L empt ws (n + 1) = empt ws n ∘L ann g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [empt_cons, empt_cons, ← ContinuousLinearMap.comp_assoc,
      ann_one_sub_num (h w List.mem_cons_self), ContinuousLinearMap.comp_assoc,
      ih fun v hv => h v (List.mem_cons_of_mem _ hv), ContinuousLinearMap.comp_assoc]

/-- `a(g)` commutes with `a(v) a(u)`. -/
theorem ann_two (g u v : Orbital) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L (two u v : Sec (n + 3) →L[ℂ] Sec (n + 1))
      = (two u v : Sec (n + 2) →L[ℂ] Sec n) ∘L (ann g : Sec (n + 3) →L[ℂ] Sec (n + 2)) := by
  rw [two, two, ← ContinuousLinearMap.comp_assoc, ann_anti g v, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_assoc, ann_anti g u, ContinuousLinearMap.comp_neg, neg_neg,
    ContinuousLinearMap.comp_assoc]

/-- `(a(v) a(u))* = a*(u) a*(v)`. -/
theorem adjoint_two (u v : Orbital) (n : ℕ) :
    ContinuousLinearMap.adjoint (two u v : Sec (n + 2) →L[ℂ] Sec n)
      = (cre u : Sec (n + 1) →L[ℂ] Sec (n + 2)) ∘L (cre v : Sec n →L[ℂ] Sec (n + 1)) := by
  rw [two, ContinuousLinearMap.adjoint_comp]
  rfl

/-- `a(g)` commutes with `a*(u) a*(v)` for `u`, `v` orthogonal to `g`. -/
theorem ann_adjoint_two {g u v : Orbital} (hu : inner ℂ g u = (0 : ℂ))
    (hv : inner ℂ g v = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 3) →L[ℂ] Sec (n + 2))
        ∘L ContinuousLinearMap.adjoint (two u v : Sec (n + 3) →L[ℂ] Sec (n + 1))
      = ContinuousLinearMap.adjoint (two u v : Sec (n + 2) →L[ℂ] Sec n)
        ∘L (ann g : Sec (n + 1) →L[ℂ] Sec n) := by
  rw [adjoint_two, adjoint_two, ← ContinuousLinearMap.comp_assoc, ann_cre_of_orth hu,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, ann_cre_of_orth hv,
    ContinuousLinearMap.comp_neg, neg_neg, ContinuousLinearMap.comp_assoc]

/-- `a(g) a*(u) a*(v) = 0` on the empty sector for `u`, `v` orthogonal to `g`. -/
theorem ann_adjoint_two_zero {g u v : Orbital} (hu : inner ℂ g u = (0 : ℂ))
    (hv : inner ℂ g v = (0 : ℂ)) :
    (ann g : Sec 2 →L[ℂ] Sec 1)
        ∘L ContinuousLinearMap.adjoint (two u v : Sec 2 →L[ℂ] Sec 0) = 0 := by
  rw [adjoint_two, ← ContinuousLinearMap.comp_assoc, ann_cre_of_orth hu,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, ann_cre_zero hv,
    ContinuousLinearMap.comp_zero, neg_zero]

/-- The term `a*a* Γ a a` of `S` and `T`. -/
def sand (Γ : Op) (u v u' v' : Orbital) (n : ℕ) : Sec (n + 2) →L[ℂ] Sec (n + 2) :=
  ContinuousLinearMap.adjoint (two u v) ∘L Γ n ∘L two u' v'

/-- `a(g)` passes through one term of `S` or `T`. -/
theorem ann_sand {g u v u' v' : Orbital} (hu : inner ℂ g u = (0 : ℂ))
    (hv : inner ℂ g v = (0 : ℂ)) (Γ : Op)
    (hΓ : ∀ n, (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L Γ (n + 1) = Γ n ∘L ann g) (n : ℕ) :
    (ann g : Sec (n + 3) →L[ℂ] Sec (n + 2)) ∘L sand Γ u v u' v' (n + 1)
      = sand Γ u v u' v' n ∘L (ann g : Sec (n + 3) →L[ℂ] Sec (n + 2)) := by
  rw [sand, sand, ← ContinuousLinearMap.comp_assoc, ann_adjoint_two hu hv,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (ann g), hΓ,
    ContinuousLinearMap.comp_assoc, ann_two]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The same term on two electrons is killed by `a(g)`. -/
theorem ann_sand_zero {g u v u' v' : Orbital} (hu : inner ℂ g u = (0 : ℂ))
    (hv : inner ℂ g v = (0 : ℂ)) (Γ : Op) :
    (ann g : Sec 2 →L[ℂ] Sec 1) ∘L sand Γ u v u' v' 0 = 0 := by
  rw [sand, ← ContinuousLinearMap.comp_assoc, ann_adjoint_two_zero hu hv,
    ContinuousLinearMap.zero_comp]

/-- `S` as a sum of the terms. -/
theorem filtS_eq (f g : Fin 8 → Orbital) (Γ : Op) (n : ℕ) :
    filtS f g Γ (n + 2) = ∑ i, ∑ l, sand Γ (f i) (g l) (f i) (g l) n := rfl

/-- `T` as a sum of the terms. -/
theorem filtT_eq (f g : Fin 8 → Orbital) (Γ : Op) (n : ℕ) :
    filtT f g Γ (n + 2)
      = (1 / 8 : ℂ) • ∑ i, ∑ l, sand Γ (f i) (g i) (f l) (g l) n := by
  change (1 / 8 : ℂ) • (ContinuousLinearMap.adjoint (∑ i, two (f i) (g i)) ∘L Γ n ∘L
      ∑ i, two (f i) (g i)) = _
  congr 1
  rw [adjoint_sum', ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_finsetSum]
  rfl

/-- `a(g)` passes through a sum of terms. -/
theorem ann_sum_sand {g : Orbital} {f f' : Fin 8 → Fin 8 → Orbital × Orbital} (Γ : Op)
    (hu : ∀ i l, inner ℂ g (f i l).1 = (0 : ℂ)) (hv : ∀ i l, inner ℂ g (f i l).2 = (0 : ℂ))
    (hΓ : ∀ n, (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L Γ (n + 1) = Γ n ∘L ann g) :
    (∀ n, (ann g : Sec (n + 3) →L[ℂ] Sec (n + 2))
        ∘L (∑ i, ∑ l, sand Γ (f i l).1 (f i l).2 (f' i l).1 (f' i l).2 (n + 1))
      = (∑ i, ∑ l, sand Γ (f i l).1 (f i l).2 (f' i l).1 (f' i l).2 n) ∘L ann g) ∧
    (ann g : Sec 2 →L[ℂ] Sec 1)
      ∘L (∑ i, ∑ l, sand Γ (f i l).1 (f i l).2 (f' i l).1 (f' i l).2 0) = 0 := by
  constructor
  · intro n
    simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      ann_sand (hu i l) (hv i l) Γ hΓ n
  · simp only [ContinuousLinearMap.comp_finsetSum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
      ann_sand_zero (hu i l) (hv i l) Γ

/-- `a(g)` passes through `S`. -/
theorem ann_filtS {g : Orbital} {f f' : Fin 8 → Orbital} (hf : ∀ i, inner ℂ g (f i) = (0 : ℂ))
    (hf' : ∀ i, inner ℂ g (f' i) = (0 : ℂ)) (Γ : Op)
    (hΓ : ∀ n, (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L Γ (n + 1) = Γ n ∘L ann g) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L filtS f f' Γ (n + 1)
      = filtS f f' Γ n ∘L ann g := by
  have h := ann_sum_sand (g := g) (f := fun i l => (f i, f' l)) (f' := fun i l => (f i, f' l)) Γ
    (fun i _ => hf i) (fun _ l => hf' l) hΓ
  match n with
  | 0 =>
    change (ann g : Sec 1 →L[ℂ] Sec 0) ∘L (0 : Sec 1 →L[ℂ] Sec 1)
      = (0 : Sec 0 →L[ℂ] Sec 0) ∘L (ann g : Sec 1 →L[ℂ] Sec 0)
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  | 1 =>
    change (ann g : Sec 2 →L[ℂ] Sec 1) ∘L filtS f f' Γ 2
      = (0 : Sec 1 →L[ℂ] Sec 1) ∘L (ann g : Sec 2 →L[ℂ] Sec 1)
    rw [filtS_eq, ContinuousLinearMap.zero_comp]
    exact h.2
  | n + 2 =>
    rw [filtS_eq, filtS_eq]
    exact h.1 n

/-- `a(g)` passes through `T`. -/
theorem ann_filtT {g : Orbital} {f f' : Fin 8 → Orbital} (hf : ∀ i, inner ℂ g (f i) = (0 : ℂ))
    (hf' : ∀ i, inner ℂ g (f' i) = (0 : ℂ)) (Γ : Op)
    (hΓ : ∀ n, (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L Γ (n + 1) = Γ n ∘L ann g) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L filtT f f' Γ (n + 1)
      = filtT f f' Γ n ∘L ann g := by
  have h := ann_sum_sand (g := g) (f := fun i _ => (f i, f' i)) (f' := fun _ l => (f l, f' l)) Γ
    (fun i _ => hf i) (fun i _ => hf' i) hΓ
  match n with
  | 0 =>
    change (ann g : Sec 1 →L[ℂ] Sec 0) ∘L (0 : Sec 1 →L[ℂ] Sec 1)
      = (0 : Sec 0 →L[ℂ] Sec 0) ∘L (ann g : Sec 1 →L[ℂ] Sec 0)
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  | 1 =>
    change (ann g : Sec 2 →L[ℂ] Sec 1) ∘L filtT f f' Γ 2
      = (0 : Sec 1 →L[ℂ] Sec 1) ∘L (ann g : Sec 2 →L[ℂ] Sec 1)
    rw [filtT_eq, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_smul, h.2]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [smul_apply, zero_apply]
    exact smul_zero (1 / 8 : ℂ)
  | n + 2 =>
    rw [filtT_eq, filtT_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    exact congrArg _ (h.1 n)

/-! ### Operators that kill the range of `P` -/

/-- If `a(f_i)` kills the range of `P` then so does `S`. -/
theorem filtS_comp_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f f' : Fin 8 → Orbital)
    (Γ : Op) (n : ℕ) (P : G →L[ℂ] Sec (n + 1))
    (h : ∀ i, (ann (f i) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0) : filtS f f' Γ (n + 1) ∘L P = 0 := by
  cases n with
  | zero =>
    change (0 : Sec 1 →L[ℂ] Sec 1) ∘L P = 0
    rw [ContinuousLinearMap.zero_comp]
  | succ m =>
    rw [filtS_eq]
    simp only [ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
    rw [sand, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, two,
      ContinuousLinearMap.comp_assoc (ann (f' l)), h i, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- If `a(f_i)` kills the range of `P` then so does `T`. -/
theorem filtT_comp_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f f' : Fin 8 → Orbital)
    (Γ : Op) (n : ℕ) (P : G →L[ℂ] Sec (n + 1))
    (h : ∀ i, (ann (f i) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0) : filtT f f' Γ (n + 1) ∘L P = 0 := by
  cases n with
  | zero =>
    change (0 : Sec 1 →L[ℂ] Sec 1) ∘L P = 0
    rw [ContinuousLinearMap.zero_comp]
  | succ m =>
    rw [filtT_eq, ContinuousLinearMap.smul_comp]
    simp only [ContinuousLinearMap.finsetSum_comp]
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_, smul_zero]
    have h2 : (two (f l) (f' l) : Sec (m + 2) →L[ℂ] Sec m) ∘L P = 0 := by
      rw [two, ContinuousLinearMap.comp_assoc, h l, ContinuousLinearMap.comp_zero]
    rw [sand, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h2,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-! ### The projection "none of the modes is occupied" -/

/-- `⟨num w x, y⟩ = ⟨x, num w y⟩`. -/
theorem inner_num (w : Orbital) (n : ℕ) (x y : Sec n) :
    inner ℂ (num w n x) y = inner ℂ x (num w n y) := by
  cases n with
  | zero =>
    change inner ℂ (0 : Sec 0) y = inner ℂ x (0 : Sec 0)
    rw [inner_zero_left, inner_zero_right]
  | succ m =>
    change inner ℂ (cre w (ann w x)) y = inner ℂ x (cre w (ann w y))
    rw [cre, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- `a(w) a(w) = 0`. -/
theorem ann_ann_self (w : Orbital) (n : ℕ) (x : Sec (n + 2)) :
    (ann w : Sec (n + 1) →L[ℂ] Sec n) (ann w x) = 0 := by
  have h := DFunLike.congr_fun (ann_anti w w n) x
  have h' : (ann w : Sec (n + 1) →L[ℂ] Sec n) (ann w x)
      = -(ann w : Sec (n + 1) →L[ℂ] Sec n) (ann w x) := by simpa using h
  have h2 : (2 : ℂ) • (ann w : Sec (n + 1) →L[ℂ] Sec n) (ann w x) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h']
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `a(w) num(w) = a(w)` for a unit mode. -/
theorem ann_num_self {w : Orbital} (hw : ‖w‖ = 1) (n : ℕ) (x : Sec (n + 1)) :
    (ann w : Sec (n + 1) →L[ℂ] Sec n) (num w (n + 1) x) = ann w x := by
  have h1 : inner ℂ w w = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hw]
    simp
  change (ann w : Sec (n + 1) →L[ℂ] Sec n) (cre w (ann w x)) = ann w x
  cases n with
  | zero =>
    have h := car_zero w w
    rw [h1, one_smul] at h
    exact DFunLike.congr_fun h (ann w x)
  | succ m =>
    have h := car w w m
    rw [h1, one_smul] at h
    have := DFunLike.congr_fun h (ann w x)
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ann_ann_self, map_zero, add_zero] at this
    exact this

/-- `num w` is idempotent for a unit mode. -/
theorem num_idem {w : Orbital} (hw : ‖w‖ = 1) (n : ℕ) (x : Sec n) :
    num w n (num w n x) = num w n x := by
  cases n with
  | zero => rfl
  | succ m => exact congrArg (cre w) (ann_num_self hw m x)

/-- `a(w) (1 - num w) = 0`. -/
theorem ann_one_sub_num_self {w : Orbital} (hw : ‖w‖ = 1) (n : ℕ) :
    (ann w : Sec (n + 1) →L[ℂ] Sec n) ∘L (1 - num w (n + 1)) = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub, ann_num_self hw]
  exact sub_self _

/-- `‖num w x‖² = ‖a(w) x‖²`. -/
theorem norm_num_sq {w : Orbital} (hw : ‖w‖ = 1) (n : ℕ) (x : Sec (n + 1)) :
    ‖num w (n + 1) x‖ ^ 2 = ‖(ann w : Sec (n + 1) →L[ℂ] Sec n) x‖ ^ 2 := by
  have h : inner ℂ (num w (n + 1) x) (num w (n + 1) x)
      = inner ℂ ((ann w : Sec (n + 1) →L[ℂ] Sec n) x) (ann w x) := by
    rw [inner_num, num_idem hw]
    change inner ℂ x (cre w (ann w x)) = _
    rw [cre, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Each mode of an orthonormal list is annihilated on the range of `empt`. -/
theorem ann_comp_empt (ws : List Orbital) (h1 : ∀ w ∈ ws, ‖w‖ = 1)
    (h2 : ws.Pairwise fun u v => inner ℂ u v = (0 : ℂ)) (n : ℕ) :
    ∀ w ∈ ws, (ann w : Sec (n + 1) →L[ℂ] Sec n) ∘L empt ws (n + 1) = 0 := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons v ws ih =>
    intro w hw
    obtain ⟨hv, h2'⟩ := List.pairwise_cons.1 h2
    rw [empt_cons, ← ContinuousLinearMap.comp_assoc]
    rcases List.mem_cons.1 hw with rfl | hw'
    · rw [ann_one_sub_num_self (h1 _ List.mem_cons_self), ContinuousLinearMap.zero_comp]
    · have horth : inner ℂ w v = (0 : ℂ) := inner_eq_zero_symm.1 (hv w hw')
      rw [ann_one_sub_num horth, ContinuousLinearMap.comp_assoc,
        ih (fun u hu => h1 u (List.mem_cons_of_mem _ hu)) h2' w hw',
        ContinuousLinearMap.comp_zero]

/-- The part of `x` outside the range of `empt` is bounded by the occupation numbers. -/
theorem norm_sub_empt_sq (ws : List Orbital) (h1 : ∀ w ∈ ws, ‖w‖ = 1) (n : ℕ)
    (x : Sec (n + 1)) :
    ‖x - empt ws (n + 1) x‖ ^ 2
      ≤ (ws.map fun w => ‖(ann w : Sec (n + 1) →L[ℂ] Sec n) x‖ ^ 2).sum := by
  induction ws with
  | nil => simp [empt_nil]
  | cons w ws ih =>
    have hw := h1 w List.mem_cons_self
    set y := empt ws (n + 1) x with hy
    have e : x - empt (w :: ws) (n + 1) x
        = num w (n + 1) x + ((x - y) - num w (n + 1) (x - y)) := by
      rw [empt_cons, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ← hy, map_sub]
      abel
    have hP : ‖(x - y) - num w (n + 1) (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have := norm_sq_split (num w (n + 1)) (inner_num w (n + 1)) (num_idem hw (n + 1))
        (x - y) (x - y)
      rw [add_sub_cancel] at this
      rw [this]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [e, norm_sq_split (num w (n + 1)) (inner_num w (n + 1)) (num_idem hw (n + 1)),
      norm_num_sq hw, List.map_cons, List.sum_cons]
    exact add_le_add le_rfl (hP.trans (ih fun u hu => h1 u (List.mem_cons_of_mem _ hu)))

end Results.Wall.ConjFieldAux

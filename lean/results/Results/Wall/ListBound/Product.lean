import Results.Wall.ListBound.Det

/-! A product of filters `Σ_c B_c† Γ B_c` at different sites is `Σ_c D_c† (∏ Γ) D_c`, where `D_c`
is the chain of the lowering operators. -/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Results.Wall.ListBoundAux

/-- The product of finitely many operators, the first one outermost. -/
def prodOp {q : ℕ} (X : Fin q → Op) : Op := fun N => (List.ofFn fun k => X k N).prod

/-- The empty product. -/
theorem prodOp_zero (X : Fin 0 → Op) (N : ℕ) :
    prodOp X N = ContinuousLinearMap.id ℂ (Sec N) := by
  unfold prodOp
  rw [List.ofFn_zero]
  rfl

/-- The first factor split off. -/
theorem prodOp_succ {q : ℕ} (X : Fin (q + 1) → Op) (N : ℕ) :
    prodOp X N = X 0 N ∘L prodOp (Fin.tail X) N := by
  unfold prodOp
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- A lowering operator that passes every factor passes the product. -/
theorem comp_prodOp {q : ℕ} (B : Low) (Y : Fin q → Op)
    (h : ∀ k M, B M ∘L Y k (M + 2) = Y k M ∘L B M) (M : ℕ) :
    B M ∘L prodOp Y (M + 2) = prodOp Y M ∘L B M := by
  induction q with
  | zero =>
    rw [prodOp_zero, prodOp_zero, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  | succ q ih =>
    rw [prodOp_succ, prodOp_succ, ← ContinuousLinearMap.comp_assoc, h 0 M,
      ContinuousLinearMap.comp_assoc, ih (Fin.tail Y) fun k M => h k.succ M,
      ContinuousLinearMap.comp_assoc]

/-- The chain of lowering operators passes an operator that each of them passes. -/
theorem lower_comp (n q : ℕ) (B : Fin q → Low) (G : Op)
    (h : ∀ k M, B k M ∘L G (M + 2) = G M ∘L B k M) :
    lower n q B ∘L G (deg n q) = G n ∘L lower n q B := by
  induction q with
  | zero =>
    change ContinuousLinearMap.id ℂ (Sec n) ∘L G n = G n ∘L ContinuousLinearMap.id ℂ (Sec n)
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  | succ q ih =>
    change (lower n q (Fin.tail B) ∘L B 0 (deg n q)) ∘L G (deg n q + 2)
      = G n ∘L (lower n q (Fin.tail B) ∘L B 0 (deg n q))
    rw [ContinuousLinearMap.comp_assoc, h 0 (deg n q), ← ContinuousLinearMap.comp_assoc,
      ih (Fin.tail B) fun k M => h k.succ M, ContinuousLinearMap.comp_assoc]

/-- A chain of sums is the sum of the chains. -/
theorem lower_sum {C : Type} [Fintype C] (n q : ℕ) (B : Fin q → C → Low) :
    lower n q (fun k M => ∑ c, B k c M) = ∑ c : Fin q → C, lower n q (fun k => B k (c k)) := by
  induction q with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ q ih =>
    change lower n q (fun k M => ∑ c, B k.succ c M) ∘L (∑ c, B 0 c (deg n q)) = _
    rw [ih fun k => B k.succ, ContinuousLinearMap.comp_finsetSum, ← Equiv.sum_comp
      (Fin.consEquiv fun _ : Fin (q + 1) => C), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ContinuousLinearMap.finsetSum_comp]
    rfl

/-- Moving `g` through `D†`, in general Hilbert spaces. -/
theorem sandwich {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℂ] E₂) (D : E₂ →L[ℂ] E₃) (g : E₂ →L[ℂ] E₂) (g₀ g' : E₃ →L[ℂ] E₃)
    (h : g ∘L adjoint D = adjoint D ∘L g₀) :
    adjoint B ∘L g ∘L (adjoint D ∘L g' ∘L D) ∘L B
      = adjoint (D ∘L B) ∘L (g₀ ∘L g') ∘L D ∘L B := by
  rw [ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc g (adjoint D), h, ContinuousLinearMap.comp_assoc]

/-- The filters at the sites `0, …, q - 1`: `X k = Σ_c (B k c)† (Γ k) (B k c)`. -/
structure Filt (q : ℕ) (C : Type) [Fintype C] where
  X : Fin q → Op
  Γ : Fin q → Op
  B : Fin q → C → Low
  zero : ∀ k, X k 0 = 0
  one : ∀ k, X k 1 = 0
  two' : ∀ k M, X k (M + 2) = ∑ c, adjoint (B k c M) ∘L Γ k M ∘L B k c M
  passX : ∀ k k', k ≠ k' → ∀ c M, B k c M ∘L X k' (M + 2) = X k' M ∘L B k c M
  passΓ : ∀ k k', k ≠ k' → ∀ c M, B k c M ∘L Γ k' (M + 2) = Γ k' M ∘L B k c M
  sa : ∀ k M, IsSelfAdjoint (Γ k M)

/-- The filters at all sites but the first. -/
def Filt.tail {q : ℕ} {C : Type} [Fintype C] (F : Filt (q + 1) C) : Filt q C where
  X := Fin.tail F.X
  Γ := Fin.tail F.Γ
  B k := F.B k.succ
  zero k := F.zero k.succ
  one k := F.one k.succ
  two' k := F.two' k.succ
  passX k k' h := F.passX k.succ k'.succ (by simpa using h)
  passΓ k k' h := F.passΓ k.succ k'.succ (by simpa using h)
  sa k := F.sa k.succ

/-- One step: the first filter in front of the product of the others. -/
theorem Filt.step {q : ℕ} {C : Type} [Fintype C] (F : Filt (q + 1) C) (M : ℕ) :
    prodOp F.X (M + 2)
      = ∑ c, adjoint (F.B 0 c M) ∘L F.Γ 0 M ∘L prodOp F.tail.X M ∘L F.B 0 c M := by
  rw [prodOp_succ, F.two', ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := comp_prodOp (F.B 0 c) F.tail.X
    (fun k M => F.passX 0 k.succ (Fin.succ_ne_zero k).symm c M) M
  change (adjoint (F.B 0 c M) ∘L F.Γ 0 M ∘L F.B 0 c M) ∘L prodOp F.tail.X (M + 2) = _
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h]

/-- With fewer than `2q` electrons the product vanishes. -/
theorem Filt.prod_eq_zero {q : ℕ} {C : Type} [Fintype C] (F : Filt q C) {N : ℕ}
    (h : N < 2 * q) : prodOp F.X N = 0 := by
  induction q generalizing N with
  | zero => omega
  | succ q ih =>
    match N, h with
    | 0, _ => rw [prodOp_succ, F.zero, ContinuousLinearMap.zero_comp]
    | 1, _ => rw [prodOp_succ, F.one, ContinuousLinearMap.zero_comp]
    | M + 2, h =>
      rw [F.step, ih F.tail (by omega : M < 2 * q)]
      simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
        Finset.sum_const_zero]

/-- With `n + 2q` electrons the product is a sum over the chains. -/
theorem Filt.prod_eq {q : ℕ} {C : Type} [Fintype C] (F : Filt q C) (n : ℕ) :
    prodOp F.X (deg n q) = ∑ c : Fin q → C,
      adjoint (lower n q fun k => F.B k (c k)) ∘L prodOp F.Γ n
        ∘L lower n q fun k => F.B k (c k) := by
  induction q with
  | zero =>
    rw [Fintype.sum_unique, prodOp_zero, prodOp_zero]
    change ContinuousLinearMap.id ℂ (Sec n)
      = adjoint (ContinuousLinearMap.id ℂ (Sec n)) ∘L ContinuousLinearMap.id ℂ (Sec n)
        ∘L ContinuousLinearMap.id ℂ (Sec n)
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_id]
  | succ q ih =>
    change prodOp F.X (deg n q + 2) = _
    rw [F.step, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (q + 1) => C),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih F.tail]
    simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun c' _ => ?_
    set D := lower n q fun k => F.tail.B k (c' k) with hD
    have hL : lower n (q + 1) (fun k => F.B k (Fin.consEquiv (fun _ => C) (c, c') k))
        = D ∘L F.B 0 c (deg n q) := rfl
    have hG : D ∘L F.Γ 0 (deg n q) = F.Γ 0 n ∘L D :=
      lower_comp n q _ (F.Γ 0) fun k M => F.passΓ k.succ 0 (Fin.succ_ne_zero k) (c' k) M
    have hG' : F.Γ 0 (deg n q) ∘L adjoint D = adjoint D ∘L F.Γ 0 n := by
      have h := congrArg adjoint hG
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        (F.sa 0 _).adjoint_eq, (F.sa 0 _).adjoint_eq] at h
    rw [hL, prodOp_succ F.Γ]
    exact sandwich (F.B 0 c (deg n q)) D _ _ _ hG'

end Results.Wall.ListBoundAux

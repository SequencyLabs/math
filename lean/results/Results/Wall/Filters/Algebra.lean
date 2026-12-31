import Results.Wall.Defs

/-! Package A4: the facts on projections in a Hilbert space behind the filters `S`, `T`, `M`. -/

set_option autoImplicit false

open ContinuousLinearMap

noncomputable section

namespace Results.Wall.FiltersAux

section Exp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The exponential of a multiple of an idempotent. -/
theorem exp_smul_idem {E : A} (hE : IsIdempotentElem E) (c : ℂ) :
    NormedSpace.exp (c • E) = 1 + (Complex.exp c - 1) • E := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const E
  have h2 := h1.add (hasSum_ite_eq (0 : ℕ) (1 - E))
  have h3 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • E)
  have e : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • c ^ n) • E + if n = 0 then 1 - E else 0)
      = fun n : ℕ => (n.factorial : ℂ)⁻¹ • (c • E) ^ n := by
    funext n
    cases n with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), add_zero, smul_pow, hE.pow_succ_eq, smul_assoc]
  rw [e] at h2
  rw [h3.unique h2, ← Complex.exp_eq_exp_ℂ, sub_smul, one_smul]
  abel

end Exp

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `(Σ A_i)* Γ (Σ B_j) = Σ Σ A_i* Γ B_j`. -/
theorem adjoint_sum_comp {ι : Type*} (s : Finset ι) (A B : ι → H →L[ℂ] K) (Γ : K →L[ℂ] K) :
    adjoint (∑ i ∈ s, A i) ∘L Γ ∘L ∑ j ∈ s, B j
      = ∑ i ∈ s, ∑ j ∈ s, adjoint (A i) ∘L Γ ∘L B j := by
  have h : ∀ y, adjoint (∑ i ∈ s, A i) y = ∑ i ∈ s, adjoint (A i) y := fun y => by
    refine ext_inner_right ℂ fun z => ?_
    rw [adjoint_inner_left, sum_apply, inner_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => (adjoint_inner_left _ _ _).symm
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [comp_apply, sum_apply, map_sum]
  rw [Finset.sum_comm]

/-- `exp (a T + b (P - T)) = (1 + T)(1 - P/3)` for `e^a = 4/3`, `e^b = 2/3`. -/
theorem exp_filters {P T : H →L[ℂ] H} (hP : IsStarProjection P) (hT : IsStarProjection T)
    (hPT : P * T = T) (hTP : T * P = T) {a b : ℂ} (ha : Complex.exp a = 4 / 3)
    (hb : Complex.exp b = 2 / 3) :
    NormedSpace.exp (a • T + b • (P - T)) = (1 + T) * (1 - (1 / 3 : ℂ) • P) := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hQ : IsStarProjection (P - T) := hT.sub_of_mul_eq_left hP hTP
  have h1 : T * (P - T) = 0 := by rw [mul_sub, hTP, hT.isIdempotentElem.eq, sub_self]
  have h2 : (P - T) * T = 0 := by rw [sub_mul, hPT, hT.isIdempotentElem.eq, sub_self]
  have hc : Commute (a • T) (b • (P - T)) :=
    ((show Commute T (P - T) from h1.trans h2.symm).smul_left a).smul_right b
  rw [NormedSpace.exp_add_of_commute hc, exp_smul_idem hT.isIdempotentElem,
    exp_smul_idem hQ.isIdempotentElem, ha, hb,
    show (4 / 3 - 1 : ℂ) = 1 / 3 by norm_num, show (2 / 3 - 1 : ℂ) = -(1 / 3) by norm_num]
  have e1 : (1 + (1 / 3 : ℂ) • T) * (1 + (-(1 / 3 : ℂ)) • (P - T))
      = 1 + (1 / 3 : ℂ) • T + (-(1 / 3 : ℂ)) • (P - T) := by
    rw [mul_add, mul_one, add_mul 1, one_mul, smul_mul_smul_comm, h1, smul_zero, add_zero]
  have e2 : (1 + T) * (1 - (1 / 3 : ℂ) • P) = 1 + T - ((1 / 3 : ℂ) • P + (1 / 3 : ℂ) • T) := by
    rw [mul_sub, mul_one, add_mul 1, one_mul, mul_smul_comm, hTP]
  rw [e1, e2]
  module

/-- `‖a T + b (P - T)‖ ≤ 1` for star projections with `T ≤ P` and `|a|, |b| ≤ 1`. -/
theorem norm_filters {P T : H →L[ℂ] H} (hP : IsStarProjection P) (hT : IsStarProjection T)
    (hTP : T * P = T) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a • T + b • (P - T)‖ ≤ 1 := by
  have hQ : IsStarProjection (P - T) := hT.sub_of_mul_eq_left hP hTP
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  have h0 : inner ℂ (T x) ((P - T) x) = (0 : ℂ) := by
    have h1 : T ((P - T) x) = 0 := by
      have h2 : T * (P - T) = 0 := by rw [mul_sub, hTP, hT.isIdempotentElem.eq, sub_self]
      exact DFunLike.congr_fun h2 x
    rw [← adjoint_inner_right, hT.isSelfAdjoint.adjoint_eq, h1, inner_zero_right]
  have hsum : T x + (P - T) x = P x := by
    rw [sub_apply, add_sub_cancel]
  have hPx : ‖P x‖ ≤ ‖x‖ := by
    refine (P.le_opNorm x).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hP.norm_le
  have h3 : ‖a • T x + b • (P - T) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h4 : inner ℂ (a • T x) (b • (P - T) x) = (0 : ℂ) := by
      rw [inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero]
    calc ‖a • T x + b • (P - T) x‖ ^ 2 = ‖a • T x‖ ^ 2 + ‖b • (P - T) x‖ ^ 2 := by
          rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h4]
      _ ≤ ‖T x‖ ^ 2 + ‖(P - T) x‖ ^ 2 := by
          gcongr
          · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
          · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hb
      _ = ‖P x‖ ^ 2 := by
          rw [← hsum, sq (‖T x + (P - T) x‖),
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, ← sq, ← sq]
      _ ≤ ‖x‖ ^ 2 := by gcongr
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The two projections built from operators `A a` with `Γ A_a A_b* Γ = δ_{ab} Γ`. -/
theorem filt_proj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : ι → H →L[ℂ] K) (d : κ → ι) (hd : Function.Injective d) (hκ : Fintype.card κ = 8)
    (Γ : K →L[ℂ] K) (hΓ : IsStarProjection Γ)
    (h : ∀ a b (y : K), Γ y = y → Γ (A a (adjoint (A b) y)) = if a = b then y else 0)
    (P T : H →L[ℂ] H) (hP : P = ∑ a, adjoint (A a) ∘L Γ ∘L A a)
    (hT : T = (1 / 8 : ℂ) • (adjoint (∑ i, A (d i)) ∘L Γ ∘L ∑ i, A (d i))) :
    IsStarProjection P ∧ IsStarProjection T ∧ P * T = T ∧ T * P = T := by
  have hΓΓ : ∀ y, Γ (Γ y) = Γ y := fun y => DFunLike.congr_fun hΓ.isIdempotentElem.eq y
  set V : ι → H →L[ℂ] K := fun a => Γ ∘L A a with hV
  have hVa : ∀ a, adjoint (V a) = adjoint (A a) ∘L Γ := fun a => by
    rw [hV]
    simp only [adjoint_comp, hΓ.isSelfAdjoint.adjoint_eq]
  have hΓV : ∀ a x, Γ (V a x) = V a x := fun a x => hΓΓ _
  have hVV : ∀ a b y, V a (adjoint (V b) y) = if a = b then Γ y else 0 := fun a b y => by
    rw [hVa]
    exact h a b (Γ y) (hΓΓ y)
  have hPx : ∀ x, P x = ∑ a, adjoint (V a) (V a x) := fun x => by
    rw [hP, sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hVa]
    simp only [hV, comp_apply, hΓΓ]
  set W : H →L[ℂ] K := ∑ i, V (d i) with hW
  have hWa : ∀ z, adjoint W z = ∑ i, adjoint (V (d i)) z := fun z => by
    rw [hW, map_sum, sum_apply]
  have hWx : ∀ x, W x = Γ ((∑ i, A (d i)) x) := fun x => by
    rw [hW, sum_apply, sum_apply, map_sum]
    rfl
  have hΓW : ∀ x, Γ (W x) = W x := fun x => by rw [hWx, hΓΓ]
  have hTx : ∀ x, T x = (1 / 8 : ℂ) • adjoint W (W x) := fun x => by
    have e : adjoint W = adjoint (∑ i, A (d i)) ∘L Γ := by
      have e' : W = Γ ∘L ∑ i, A (d i) := ContinuousLinearMap.ext hWx
      rw [e', adjoint_comp, hΓ.isSelfAdjoint.adjoint_eq]
    rw [hT, smul_apply, e, hWx]
    simp only [comp_apply, hΓΓ]
  have hWW : ∀ z, W (adjoint W z) = (8 : ℂ) • Γ z := fun z => by
    have e1 : ∀ i, W (adjoint (V (d i)) z) = Γ z := fun i => by
      rw [hW, sum_apply]
      simp only [hVV, hd.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hWa, map_sum]
    simp only [e1, Finset.sum_const, Finset.card_univ, hκ]
    exact (Nat.cast_smul_eq_nsmul ℂ 8 (Γ z)).symm
  have hPs : IsSelfAdjoint P := by
    rw [hP]
    exact isSelfAdjoint_sum _ fun a _ => hΓ.isSelfAdjoint.adjoint_conj _
  have hTs : IsSelfAdjoint T := by
    rw [hT]
    refine IsSelfAdjoint.smul ?_ (hΓ.isSelfAdjoint.adjoint_conj _)
    change star (1 / 8 : ℂ) = 1 / 8
    simp
  have hPP : P * P = P := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P (P x) = P x
    rw [hPx (P x), hPx x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    simp only [hVV, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hΓV]
  have hTT : T * T = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change T (T x) = T x
    rw [hTx (T x), hTx x, map_smul, hWW, hΓW, map_smul, map_smul, smul_smul, smul_smul]
    norm_num
  have hPT : P * T = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P (T x) = T x
    have e : ∀ a, V a (adjoint W (W x)) = ∑ i, if a = d i then W x else 0 := fun a => by
      rw [hWa, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hVV, hΓW]
    have e2 : ∑ a, adjoint (V a) (V a (adjoint W (W x))) = adjoint W (W x) := by
      simp only [e, map_sum, apply_ite, map_zero]
      rw [Finset.sum_comm, hWa]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hPx, hTx]
    simp only [map_smul, ← Finset.smul_sum]
    rw [e2]
  refine ⟨⟨hPP, hPs⟩, ⟨hTT, hTs⟩, hPT, ?_⟩
  have h1 := congrArg star hPT
  rwa [star_mul, hPs.star_eq, hTs.star_eq] at h1

end Results.Wall.FiltersAux

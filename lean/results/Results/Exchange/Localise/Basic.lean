import Results.Exchange.Defs
import D69N.Route.Transport

/-! Package B4, general tools: translations of `H¹` functions, and the gap of two and of three
hydrogen atoms with centres at arbitrary points. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Loc

variable {n : ℕ}

/-! ## Translations -/

/-- The function `x ↦ f (x + v)` as an element of `H¹`. -/
def shift (f : H1Fun n) (v : Pos n) : H1Fun n :=
  f.pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun i => -v i) 1

/-- The translation as a case of `D69N.pull`. -/
theorem pull_refl_eq (v x : Pos n) :
    D69N.pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun i => -v i) 1 x = x + v := by
  funext i
  change x ((1 : Equiv.Perm (Fin n)) i) - -v i = x i + v i
  simp [sub_neg_eq_add]

/-- The values of a translate. -/
@[simp] theorem shift_psi (f : H1Fun n) (v x : Pos n) : (shift f v).ψ x = f.ψ (x + v) := by
  change f.ψ _ = _
  rw [pull_refl_eq]

/-- The gradient of a translate. -/
@[simp] theorem shift_grad (f : H1Fun n) (v : Pos n) (j : Fin n) (a : Fin 3) (x : Pos n) :
    (shift f v).grad j a x = f.grad j a (x + v) := by
  have h : ∀ c, isoMat (LinearIsometryEquiv.refl ℝ E3) a c = if c = a then 1 else 0 := by
    intro c
    simp [isoMat, PiLp.single_apply, eq_comm]
  change ∑ c, (isoMat (LinearIsometryEquiv.refl ℝ E3) a c : ℂ) * f.grad j c _ = _
  simp [h, pull_refl_eq, apply_ite (fun r : ℝ => (r : ℂ)), ite_mul]

/-- Translations keep the norm. -/
theorem shift_nSq (f : H1Fun n) (v : Pos n) : (shift f v).nSq = f.nSq := by
  simp only [H1Fun.nSq, shift_psi]
  exact integral_add_right_eq_self (fun x => ‖f.ψ x‖ ^ 2) v

/-- The form is invariant under translating the function and the potential. -/
theorem sform_shift (V : Pos n → ℝ) (f : H1Fun n) (v : Pos n) :
    sform (fun x => V (x + v)) (shift f v) = sform V f := by
  simp only [sform, shift_psi, shift_grad]
  rw [integral_add_right_eq_self (fun x => V x * ‖f.ψ x‖ ^ 2) v]
  congr 2
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    integral_add_right_eq_self (fun x => ‖f.grad j a x‖ ^ 2) v

/-- Translates of test functions are test functions. -/
theorem isTest_shift {φ : Pos n → ℂ} (hφ : IsTestFunction φ) (v : Pos n) :
    IsTestFunction fun x => φ (x + v) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight v)⟩

/-- Partial derivatives commute with translations. -/
theorem partialDeriv_shift (φ : Pos n → ℂ) (v : Pos n) (j : Fin n) (a : Fin 3) (x : Pos n) :
    partialDeriv (fun x => φ (x + v)) j a x = partialDeriv φ j a (x + v) := by
  simp only [partialDeriv, fderiv_comp_add_right]

/-- The weak equation `(-½Δ + V) f = 0` is invariant under translations. -/
theorem weakEq_shift {V : Pos n → ℝ} {f : H1Fun n} (h : WeakEq V f fun _ => 0) (v : Pos n) :
    WeakEq (fun x => V (x + v)) (shift f v) fun _ => 0 := by
  intro φ hφ
  have h1 := h (fun x => φ (x + -v)) (isTest_shift hφ (-v))
  have e1 : ∀ j a, ∫ x, conj (partialDeriv φ j a x) * (shift f v).grad j a x
      = ∫ x, conj (partialDeriv (fun x => φ (x + -v)) j a x) * f.grad j a x := by
    intro j a
    have h2 := integral_add_right_eq_self
      (fun x : Pos n => conj (partialDeriv φ j a (x + -v)) * f.grad j a x) v (μ := volume)
    simp only [add_neg_cancel_right] at h2
    simp only [partialDeriv_shift, shift_grad]
    exact h2
  have e2 : ∫ x, (V (x + v) : ℂ) * (conj (φ x) * (shift f v).ψ x)
      = ∫ x, (V x : ℂ) * (conj (φ (x + -v)) * f.ψ x) := by
    have h2 := integral_add_right_eq_self
      (fun x : Pos n => (V x : ℂ) * (conj (φ (x + -v)) * f.ψ x)) v (μ := volume)
    simp only [add_neg_cancel_right] at h2
    simp only [shift_psi]
    exact h2
  simp only [e1, e2, mul_zero, integral_zero] at h1 ⊢
  exact h1

/-! ## The gap of a product of hydrogen atoms -/

/-- The product of two functions with gap `3/8` has gap `3/8`. -/
theorem tens_gap {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin n) {u₁ : H1Fun m} {u₂ : H1Fun k}
    (hu₁ : u₁.nSq = 1) (hu₂ : u₂.nSq = 1)
    (C₁ : Fin m → Finset E3) (R₁ : Finset (Fin m × Fin m)) (c₁ : ℝ)
    (C₂ : Fin k → Finset E3) (R₂ : Finset (Fin k × Fin k)) (c₂ : ℝ)
    (hyp₁ : ∀ f : H1Fun m, 0 * f.nSq + 3 / 8 * (f.nSq - ‖u₁.ovl f‖ ^ 2) ≤ sform (labPot C₁ R₁ c₁) f)
    (hyp₂ : ∀ f : H1Fun k, 0 * f.nSq + 3 / 8 * (f.nSq - ‖u₂.ovl f‖ ^ 2) ≤ sform (labPot C₂ R₂ c₂) f)
    (C : Fin n → Finset E3) (R : Finset (Fin n × Fin n)) (c : ℝ)
    (hC : ∀ x, labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x) = labPot C R c x)
    (f : H1Fun n) :
    3 / 8 * (f.nSq - ‖∫ x, conj (tens e u₁.ψ u₂.ψ x) * f.ψ x‖ ^ 2) ≤ sform (labPot C R c) f := by
  have h1 := claim_one e hu₁ hu₂ C₁ R₁ c₁ C₂ R₂ c₂ hyp₁ hyp₂ C R c hC f
  have h2 := (claim_two e hu₁ hu₂ f).1
  have h3 : (fun x => labPot C₁ R₁ c₁ (resL e x) + labPot C₂ R₂ c₂ (resR e x)) = labPot C R c :=
    funext hC
  rw [h3] at h1
  linarith

/-- The potential `n/2 - ∑_i 1/|x_i - C i|` of `n` separate hydrogen atoms. -/
def atomsPot (C : Fin n → E3) : Pos n → ℝ := labPot (fun i => {C i}) ∅ (n / 2)

/-- The explicit form of `atomsPot`. -/
theorem atomsPot_eq (C : Fin n → E3) (x : Pos n) :
    atomsPot C x = -(∑ i, 1 / ‖x i - C i‖) + n / 2 := by
  simp [atomsPot, labPot]

/-- The atoms at `0`: ground state, its equation and the gap, for two and three electrons. -/
theorem atoms_zero (hn : n = 2 ∨ n = 3) : ∃ u : H1Fun n, (∀ x, u.ψ x = ((∏ i, hyd (x i) : ℝ) : ℂ)) ∧
    u.nSq = 1 ∧ WeakEq (atomsPot 0) u (fun _ => 0) ∧
    ∀ f : H1Fun n, 3 / 8 * (f.nSq - ‖u.ovl f‖ ^ 2) ≤ sform (atomsPot 0) f := by
  have hV2 : (atomsPot (0 : Fin 2 → E3)) = labPot (fun _ => {0}) ∅ 1 := by
    rw [atomsPot]
    norm_num
  have h2ψ : ∀ x, PairGap.pairFun.ψ x = ((∏ i, hyd (x i) : ℝ) : ℂ) := fun x => by
    rw [PairGap.pairFun_ψ, pairGs, Fin.prod_univ_two]
  have h2w : WeakEq (labPot (fun _ => {0}) ∅ 1) PairGap.pairFun fun _ => 0 := by
    rw [← pairPot_eq_labPot]
    exact PairGap.weakEq_pairFun
  have h2g : ∀ f : H1Fun 2, 3 / 8 * (f.nSq - ‖PairGap.pairFun.ovl f‖ ^ 2)
      ≤ sform (labPot (fun _ => {0}) ∅ 1) f := fun f => by
    have h1 : PairGap.pairFun.ovl f = ovlGs f.ψ := by
      simp only [H1Fun.ovl, PairGap.pairFun_ψ, Complex.conj_ofReal, ovlGs]
    rw [← pairPot_eq_labPot, h1]
    exact PairGap.pair_gap f
  rcases hn with rfl | rfl
  · rw [hV2]
    exact ⟨PairGap.pairFun, h2ψ, PairGap.pairFun_nSq, h2w, h2g⟩
  · have h1u : HydrogenGap.hydFun.nSq = 1 := HydrogenGap.hydFun_nSq
    have hV3 : (atomsPot (0 : Fin 3 → E3)) = labPot (fun _ => {0}) ∅ (3 / 2) := by
      rw [atomsPot]
      norm_num
    have hsum : ∀ x : Pos 3, labPot (fun _ => {0}) ∅ 1 (resL (finSumFinEquiv (m := 2) (n := 1)) x)
        + labPot (fun _ => {0}) ∅ (1 / 2) (resR (finSumFinEquiv (m := 2) (n := 1)) x)
        = labPot (fun _ => {0}) ∅ (3 / 2) x := fun x => by
      simp only [labPot, Finset.sum_singleton, Finset.sum_empty, resL, resR,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one]
      have e0 : finSumFinEquiv (m := 2) (n := 1) (Sum.inl 0) = 0 := rfl
      have e1 : finSumFinEquiv (m := 2) (n := 1) (Sum.inl 1) = 1 := rfl
      have e2 : finSumFinEquiv (m := 2) (n := 1) (Sum.inr 0) = 2 := rfl
      rw [e0, e1, e2]
      ring
    let u := H1Fun.tens finSumFinEquiv PairGap.pairFun HydrogenGap.hydFun
    have huψ : ∀ x, u.ψ x = ((∏ i, hyd (x i) : ℝ) : ℂ) := fun x => by
      change PairGap.pairFun.ψ _ * HydrogenGap.hydFun.ψ _ = _
      rw [h2ψ, HydrogenGap.hydFun_ψ, ← Complex.ofReal_mul, Fin.prod_univ_two, Fin.prod_univ_three]
      rfl
    have hun : u.nSq = 1 := by
      have h := integral_norm_sq_tens (finSumFinEquiv (m := 2) (n := 1)) PairGap.pairFun.ψ
        HydrogenGap.hydFun.ψ
      have h1 : ∫ y, ‖PairGap.pairFun.ψ y‖ ^ 2 = 1 := PairGap.pairFun_nSq
      have h2 : ∫ y, ‖HydrogenGap.hydFun.ψ y‖ ^ 2 = 1 := h1u
      rw [h1, h2, one_mul] at h
      exact h
    have huw : WeakEq (labPot (fun _ => {0}) ∅ (3 / 2)) u fun _ => 0 := by
      have h := weakEq_tens (finSumFinEquiv (m := 2) (n := 1)) (MemLp.zero' (p := 2))
        (MemLp.zero' (p := 2)) h2w PairGap.weakEq_hydFun
      simp only [hsum, tens, zero_mul, mul_zero, add_zero] at h
      exact h
    rw [hV3]
    refine ⟨u, huψ, hun, huw, fun f => ?_⟩
    exact tens_gap finSumFinEquiv PairGap.pairFun_nSq h1u _ _ _ _ _ _
      (fun g => by rw [zero_mul, zero_add]; exact h2g g) PairGap.hydrogen_gap _ _ _ hsum f

/-- `atomsPot C` is a translate of the potential with all centres at `0`. -/
theorem atomsPot_shift (C : Fin n → E3) (x : Pos n) : atomsPot 0 (x + -C) = atomsPot C x := by
  simp only [atomsPot_eq, Pi.zero_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, neg_zero,
    add_zero]

/-- The product `U = ∏_i hyd (x_i - C i)` in `H¹`: equation and gap. -/
theorem atoms (hn : n = 2 ∨ n = 3) (C : Fin n → E3) :
    ∃ u : H1Fun n, (∀ x, u.ψ x = (Uprod C x : ℂ)) ∧ u.nSq = 1 ∧
      WeakEq (atomsPot C) u (fun _ => 0) ∧
      ∀ f : H1Fun n, 3 / 8 * (f.nSq - ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2)
        ≤ sform (atomsPot C) f := by
  obtain ⟨u, huψ, hun, huw, hgap⟩ := atoms_zero hn
  have hψ : ∀ x, (shift u (-C)).ψ x = (Uprod C x : ℂ) := fun x => by
    rw [shift_psi, huψ]
    simp only [Uprod, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  refine ⟨shift u (-C), hψ, by rw [shift_nSq, hun], ?_, fun f => ?_⟩
  · have h := weakEq_shift huw (-C)
    simpa only [atomsPot_shift] using h
  · have h := hgap (shift f C)
    have h1 : sform (atomsPot 0) (shift f C) = sform (atomsPot C) f := by
      rw [← sform_shift (atomsPot C) f C]
      congr 1
      funext x
      simp only [atomsPot_eq, Pi.zero_apply, sub_zero, Pi.add_apply, add_sub_cancel_right]
    have h2 : u.ovl (shift f C) = ∫ x, (Uprod C x : ℂ) * f.ψ x := by
      simp only [H1Fun.ovl, shift_psi, huψ, Complex.conj_ofReal]
      rw [← integral_add_right_eq_self (fun x => (Uprod C x : ℂ) * f.ψ x) C]
      simp only [Uprod, Pi.add_apply, add_sub_cancel_right]
    rwa [h1, h2, shift_nSq] at h

end Results.Exchange.Loc

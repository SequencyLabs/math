import Results.Exchange.Cluster.Ground

/-! Package B18, the symmetry types: which coefficient vectors belong to the trivial, the sign and
the standard type. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter D69N
open scoped ComplexConjugate

namespace Results.Exchange.Cluster

variable {n : ℕ} {a : ℝ} {C : Fin n → E3}

/-- The sign of a permutation as a complex number. -/
def sg (π : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

/-- The sign is multiplicative. -/
theorem sg_mul (π ρ : Equiv.Perm (Fin n)) : sg (π * ρ) = sg π * sg ρ := by
  simp [sg]

/-- The sign squares to one. -/
theorem sg_sq (π : Equiv.Perm (Fin n)) : sg π * sg π = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [sg, h]

/-- The coefficients of the trivial type. -/
def Ttr (c : Equiv.Perm (Fin n) → ℂ) : Prop := ∀ r π, c (r * π) = c r

/-- The coefficients of the sign type. -/
def Tsg (c : Equiv.Perm (Fin n) → ℂ) : Prop := ∀ r π, c (r * π) = sg π * c r

/-- The coefficients of the standard type. -/
def Tst (c : Equiv.Perm (Fin n) → ℂ) : Prop :=
  ∀ r, ∑ π, c (r * π) = 0 ∧ ∑ π, sg π * c (r * π) = 0

/-- A combination of the copies at a relabelled point. -/
theorem lin_perm (G : Ground C a) (c : Equiv.Perm (Fin n) → ℂ) (π : Equiv.Perm (Fin n))
    (x : Pos n) : (lin c (gq G)).ψ (x ∘ π) = ∑ s, c (s * π) * (gq G s).ψ x := by
  change ∑ s, c s * (gq G s).ψ (x ∘ π) = _
  refine (Equiv.sum_comp (Equiv.mulRight π) fun s => c s * (gq G s).ψ (x ∘ π)).symm.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  change c (s * π) * (gq G (s * π)).ψ (x ∘ π) = _
  have e : (x ∘ ⇑π) ∘ ⇑(s * π)⁻¹ = x ∘ ⇑s⁻¹ := by
    funext i
    simp [mul_inv_rev]
  rw [gq_psi, gq_psi, e]

/-- Trivial coefficients give a symmetric function. -/
theorem isTriv_lin (G : Ground C a) {c : Equiv.Perm (Fin n) → ℂ} (h : Ttr c) :
    IsTriv (lin c (gq G)).ψ := fun π x => by
  rw [lin_perm]
  simp only [h _ π]
  rfl

/-- Sign coefficients give an antisymmetric function. -/
theorem isSgn_lin (G : Ground C a) {c : Equiv.Perm (Fin n) → ℂ} (h : Tsg c) :
    IsSgn (lin c (gq G)).ψ := fun π x => by
  rw [lin_perm]
  simp only [h _ π, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Standard coefficients give a function of the standard type. -/
theorem isStd_lin (G : Ground C a) {c : Equiv.Perm (Fin n) → ℂ} (h : Tst c) :
    IsStd (lin c (gq G)).ψ := by
  constructor
  · intro x
    simp only [lin_perm]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (h _).1, zero_mul, Finset.sum_const_zero]
  · intro x
    change ∑ π, sg π * (lin c (gq G)).ψ (x ∘ π) = 0
    simp only [lin_perm, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (h _).2, zero_mul, Finset.sum_const_zero]

/-- The overlaps of `f` with the copies, relabelled. -/
theorem ovl_gq_mul (G : Ground C a) (r π : Equiv.Perm (Fin n)) (f : H1Fun n) :
    H1Fun.ovl (gq G (r * π)) f = H1Fun.ovl (gq G r) (perm f π) := by
  unfold H1Fun.ovl
  rw [← integral_perm π fun x => conj ((gq G (r * π)).ψ x) * f.ψ x]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : (x ∘ ⇑π) ∘ ⇑(r * π)⁻¹ = x ∘ ⇑r⁻¹ := by
    funext i
    simp [mul_inv_rev]
  change conj ((gq G (r * π)).ψ (x ∘ π)) * f.ψ (x ∘ π) = conj ((gq G r).ψ x) * f.ψ (x ∘ π)
  rw [gq_psi, gq_psi, e]

/-- The Gram matrix commutes with right multiplication. -/
theorem gram_shift (G : Ground C a) (c : Equiv.Perm (Fin n) → ℂ) (π r : Equiv.Perm (Fin n)) :
    H1Fun.ovl (gq G r) (lin (fun s => c (s * π)) (gq G))
      = H1Fun.ovl (gq G (r * π)) (lin c (gq G)) := by
  rw [ovl_gq_mul]
  unfold H1Fun.ovl
  refine integral_congr_ae (.of_forall fun x => ?_)
  change conj ((gq G r).ψ x) * (∑ s, c (s * π) * (gq G s).ψ x)
    = conj ((gq G r).ψ x) * (lin c (gq G)).ψ (x ∘ π)
  rw [lin_perm]

/-- The overlap is linear in the coefficients. -/
theorem ovl_lin_sum (G : Ground C a) (r : Equiv.Perm (Fin n)) (c : Equiv.Perm (Fin n) → ℂ) :
    H1Fun.ovl (gq G r) (lin c (gq G)) = ∑ s, c s * H1Fun.ovl (gq G r) (gq G s) :=
  ovl_lin_right _ _ _

variable {ε : ℝ} (G : Ground C a) (hε : 0 ≤ ε)
  (hG : ∀ r s : Equiv.Perm (Fin n),
    ‖H1Fun.ovl (gq G r) (gq G s) - if r = s then 1 else 0‖ ≤ ε)
  (hN : Fintype.card (Equiv.Perm (Fin n)) * ε ≤ 1 / 2)

include hε hG hN

/-- A function with `f ∘ π = χ(π) f` has coefficients with the same rule. -/
theorem coeff_character (f : H1Fun n) (χ : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ (π : Equiv.Perm (Fin n)) x, f.ψ (x ∘ π) = χ π * f.ψ x) (c : Equiv.Perm (Fin n) → ℂ)
    (hc : ∀ r, H1Fun.ovl (gq G r) (lin c (gq G)) = H1Fun.ovl (gq G r) f)
    (r π : Equiv.Perm (Fin n)) : c (r * π) = χ π * c r := by
  have h0 : (fun s => c (s * π) - χ π * c s) = 0 := by
    refine gram_inj hε hG hN _ fun r => ?_
    have h1 : H1Fun.ovl (gq G r) (perm f π) = χ π * H1Fun.ovl (gq G r) f := by
      unfold H1Fun.ovl
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change conj ((gq G r).ψ x) * f.ψ (x ∘ π) = χ π * (conj ((gq G r).ψ x) * f.ψ x)
      rw [hf]
      ring
    have h2 : H1Fun.ovl (gq G r) (lin (fun s => c (s * π)) (gq G))
        = χ π * H1Fun.ovl (gq G r) (lin c (gq G)) := by
      rw [gram_shift, hc, ovl_gq_mul, h1, hc]
    rw [ovl_lin_sum]
    rw [ovl_lin_sum, ovl_lin_sum, Finset.mul_sum] at h2
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib]
    rw [h2, sub_self]
  exact sub_eq_zero.1 (congrFun h0 r)

/-- A symmetric function has trivial coefficients. -/
theorem coeff_triv (f : H1Fun n) (hf : IsTriv f.ψ) (c : Equiv.Perm (Fin n) → ℂ)
    (hc : ∀ r, H1Fun.ovl (gq G r) (lin c (gq G)) = H1Fun.ovl (gq G r) f) : Ttr c := by
  intro r π
  have := coeff_character G hε hG hN f (fun _ => 1) (fun π x => by rw [one_mul]; exact hf π x)
    c hc r π
  rwa [one_mul] at this

/-- An antisymmetric function has sign coefficients. -/
theorem coeff_sgn (f : H1Fun n) (hf : IsSgn f.ψ) (c : Equiv.Perm (Fin n) → ℂ)
    (hc : ∀ r, H1Fun.ovl (gq G r) (lin c (gq G)) = H1Fun.ovl (gq G r) f) : Tsg c :=
  coeff_character G hε hG hN f sg hf c hc

/-- A function of the standard type has standard coefficients. -/
theorem coeff_std (f : H1Fun n) (hf : IsStd f.ψ) (c : Equiv.Perm (Fin n) → ℂ)
    (hc : ∀ r, H1Fun.ovl (gq G r) (lin c (gq G)) = H1Fun.ovl (gq G r) f) : Tst c := by
  have key : ∀ χ : Equiv.Perm (Fin n) → ℂ, (∀ x, ∑ π, χ π * f.ψ (x ∘ π) = 0) →
      (fun r => ∑ π, χ π * c (r * π)) = 0 := by
    intro χ hχ
    refine gram_inj hε hG hN _ fun r => ?_
    have h1 : ∑ π, χ π * H1Fun.ovl (gq G r) (perm f π) = 0 := by
      unfold H1Fun.ovl
      have hi : ∀ π : Equiv.Perm (Fin n),
          Integrable fun x => χ π * (conj ((gq G r).ψ x) * (perm f π).ψ x) := fun π =>
        (integrable_conj_mul (gq G r).ψ_memLp (perm f π).ψ_memLp).const_mul _
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun π _ => hi π]
      refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
      have e : ∑ π, χ π * (conj ((gq G r).ψ x) * (perm f π).ψ x)
          = conj ((gq G r).ψ x) * ∑ π, χ π * f.ψ (x ∘ π) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        change χ π * (conj ((gq G r).ψ x) * f.ψ (x ∘ π)) = _
        ring
      change ∑ π, χ π * (conj ((gq G r).ψ x) * (perm f π).ψ x) = 0
      rw [e, hχ, mul_zero]
    have h2 : ∀ π, ∑ s, c (s * π) * H1Fun.ovl (gq G r) (gq G s)
        = H1Fun.ovl (gq G r) (perm f π) := by
      intro π
      rw [← ovl_lin_sum, gram_shift, hc, ovl_gq_mul]
    rw [ovl_lin_sum]
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h2]
    exact h1
  have h1 := key (fun _ => 1) fun x => by
    simp only [one_mul]
    exact hf.1 x
  have h2 := key sg fun x => hf.2 x
  intro r
  refine ⟨?_, congrFun h2 r⟩
  have := congrFun h1 r
  simpa only [one_mul, Pi.zero_apply] using this

end Results.Exchange.Cluster

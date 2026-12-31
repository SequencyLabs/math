import Results.Exchange.Spin.Basic

/-! Package B1: the doublet.  The antisymmetrisations of `f ⊗ χ`, for three spin functions `χ`
of the standard type, have together `54 ‖f‖²` as squared norm and `54` times the form of `f`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.SpinSpace

/-- The configuration in which only electron `k` has the second spin value. -/
def one (k : Fin 3) : Spin 3 := Pi.single k 1

/-- Three spin functions of the standard type: differences of two such configurations. -/
def chi (i : Fin 3) (s : Spin 3) : ℤ :=
  (if s = one i then 1 else 0) - (if s = one (i + 1) then 1 else 0)

/-- The coefficient of `f (x ∘ π)` in the component `s` of the `i`-th antisymmetrisation. -/
def coef (i : Fin 3) (s : Spin 3) (π : Equiv.Perm (Fin 3)) : ℤ :=
  (Equiv.Perm.sign π : ℤ) * chi i (s ∘ π)

/-- The sum of `χ` over the three exchanges vanishes. -/
theorem chi_swaps (i : Fin 3) (s : Spin 3) (π : Equiv.Perm (Fin 3)) :
    chi i ((s ∘ Equiv.swap 0 1) ∘ π) + chi i ((s ∘ Equiv.swap 0 2) ∘ π)
      + chi i ((s ∘ Equiv.swap 1 2) ∘ π) = 0 := by
  revert i s π
  decide

/-- The Gram matrix of the coefficients. -/
theorem coef_gram (π ρ : Equiv.Perm (Fin 3)) :
    ∑ p : Fin 3 × Spin 3, coef p.1 p.2 π * coef p.1 p.2 ρ
      = (if π = ρ then 9 else 0)
        - (if Equiv.Perm.sign π = Equiv.Perm.sign ρ then 3 else 0) := by
  revert π ρ
  decide

/-- The pointwise identity: for values without symmetric and antisymmetric part the three
antisymmetrisations have nine times the sum of squares. -/
theorem gram (h : Equiv.Perm (Fin 3) → ℂ)
    (hrel : ∀ e : ℤˣ, ∑ ρ, (if Equiv.Perm.sign ρ = e then 1 else 0) * h ρ = 0) :
    ∑ p : Fin 3 × Spin 3, ‖∑ π, (coef p.1 p.2 π : ℂ) * h π‖ ^ 2
      = 9 * ∑ π, ‖h π‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul', map_sum, map_mul, map_intCast, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ ρ, ∑ p : Fin 3 × Spin 3, (coef p.1 p.2 π : ℂ) * conj (h π)
        * ((coef p.1 p.2 ρ : ℂ) * h ρ)
      = (if π = ρ then 9 * (conj (h π) * h ρ) else 0)
        - 3 * conj (h π) * ((if Equiv.Perm.sign ρ = Equiv.Perm.sign π then 1 else 0) * h ρ) := by
    intro ρ
    have hg := congrArg (fun z : ℤ => (z : ℂ)) (coef_gram π ρ)
    push_cast at hg
    have : ∑ p : Fin 3 × Spin 3, (coef p.1 p.2 π : ℂ) * conj (h π) * ((coef p.1 p.2 ρ : ℂ) * h ρ)
        = (∑ p : Fin 3 × Spin 3, (coef p.1 p.2 π : ℂ) * (coef p.1 p.2 ρ : ℂ))
          * (conj (h π) * h ρ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this, hg]
    simp only [eq_comm (a := Equiv.Perm.sign ρ)]
    split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hrel, mul_zero, sub_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The six permutations of three points. -/
theorem sum_perm3 {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin 3) → M) :
    ∑ π, F π = F 1 + F (Equiv.swap 0 1) + F (Equiv.swap 0 2) + F (Equiv.swap 1 2)
      + F (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
      + F (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3)))
      = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- The components of a doublet state of three electrons are of standard type. -/
theorem doublet_comp (Φ : H1State 3) (h : HasSpin (1 / 2) Φ) (s : Spin 3) : IsStd (Φ.ψ s) := by
  have key : ∀ x : Pos 3, ∑ π : Equiv.Perm (Fin 3), Φ.ψ (s ∘ π) x = 0
      ∧ ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.ψ (s ∘ π) x = 0 := by
    intro x
    have hT : ∀ t : Spin 3, Φ.ψ (t ∘ Equiv.swap 0 1) x + Φ.ψ (t ∘ Equiv.swap 0 2) x
        + Φ.ψ (t ∘ Equiv.swap 1 2) x = 0 := by
      intro t
      have := h t x
      simp [spinSq, Finset.sum_filter, Fin.sum_univ_three] at this
      norm_num at this
      linear_combination this
    obtain ⟨c, hc⟩ : ∃ c : Equiv.Perm (Fin 3), c = Equiv.swap 0 1 * Equiv.swap 1 2 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : Equiv.Perm (Fin 3), d = Equiv.swap 0 1 * Equiv.swap 0 2 := ⟨_, rfl⟩
    set E : Spin 3 → ℂ := fun t => Φ.ψ t x + Φ.ψ (t ∘ c) x + Φ.ψ (t ∘ d) x with hE
    have h0 : ∀ t : Spin 3, E (t ∘ Equiv.swap 0 1) = 0 := by
      intro t
      have c1 : (t ∘ Equiv.swap (0 : Fin 3) 1) ∘ c = t ∘ Equiv.swap (1 : Fin 3) 2 := by
        have : Equiv.swap (0 : Fin 3) 1 * c = Equiv.swap 1 2 := by
          rw [hc]
          decide
        exact congrArg (fun p : Equiv.Perm (Fin 3) => t ∘ ⇑p) this
      have c2 : (t ∘ Equiv.swap (0 : Fin 3) 1) ∘ d = t ∘ Equiv.swap (0 : Fin 3) 2 := by
        have : Equiv.swap (0 : Fin 3) 1 * d = Equiv.swap 0 2 := by
          rw [hd]
          decide
        exact congrArg (fun p : Equiv.Perm (Fin 3) => t ∘ ⇑p) this
      simp only [hE, c1, c2]
      linear_combination hT t
    have hEs : E s = 0 := by
      have : (s ∘ Equiv.swap (0 : Fin 3) 1) ∘ Equiv.swap (0 : Fin 3) 1 = s := by
        funext i
        simp
      rw [← this]
      exact h0 _
    simp only [hE] at hEs
    constructor
    · rw [sum_perm3, ← hc, ← hd]
      simp only [Equiv.Perm.coe_one, Function.comp_id]
      linear_combination hEs + hT s
    · rw [sum_perm3, ← hc, ← hd]
      have s4 : Equiv.Perm.sign c = 1 := by
        rw [hc]
        decide
      have s5 : Equiv.Perm.sign d = 1 := by
        rw [hd]
        decide
      have s1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
      have s2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
      have s3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
      simp only [map_one, s1, s2, s3, s4, s5, Equiv.Perm.coe_one, Function.comp_id]
      push_cast
      linear_combination hEs - hT s
  have inv : ∀ (π : Equiv.Perm (Fin 3)) (x : Pos 3),
      Φ.ψ s (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.ψ (s ∘ π.symm) x := by
    intro π x
    have e : (s ∘ π.symm) ∘ π = s := by
      funext i
      simp
    have := Φ.antisymm π (s ∘ π.symm) x
    rwa [e] at this
  have reindex : ∀ F : Equiv.Perm (Fin 3) → ℂ,
      ∑ π : Equiv.Perm (Fin 3), F π.symm = ∑ π, F π := fun F =>
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3))) F
  have sq : ∀ π : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := fun π => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have e : ∀ π : Equiv.Perm (Fin 3), Φ.ψ s (x ∘ π)
        = ((Equiv.Perm.sign π.symm : ℤ) : ℂ) * Φ.ψ (s ∘ π.symm) x := fun π => by
      rw [inv, Equiv.Perm.sign_symm]
    simp only [e]
    rw [reindex fun π => ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.ψ (s ∘ π) x]
    exact (key x).2
  · have e : ∀ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.ψ s (x ∘ π)
        = Φ.ψ (s ∘ π.symm) x := fun π => by
      rw [inv, ← mul_assoc, sq, one_mul]
    simp only [e]
    rw [reindex fun π => Φ.ψ (s ∘ π) x]
    exact (key x).1

/-- The functions of standard type bound `spinEnergy` of the doublet. -/
theorem std_le {mol : Molecule} {V : Pos 3 → ℝ} (hmol : ∀ x, coulomb mol 3 x = V x)
    (hint : ∀ g : H1Fun 3, Integrable fun x => V x * ‖g.ψ x‖ ^ 2)
    (hV : ∀ (π : Equiv.Perm (Fin 3)) x, V (x ∘ π) = V x)
    (f : H1Fun 3) (hP : IsStd f.ψ) (hf : f.nSq = 1) :
    spinEnergy (1 / 2) 3 mol ≤ sform V f := by
  set U : Fin 3 × Spin 3 → H1Fun 3 := fun p =>
    lin (fun π => (coef p.1 p.2 π : ℂ)) (perm f) with hU
  have hanti : ∀ (i : Fin 3) (σ : Equiv.Perm (Fin 3)) (s : Spin 3) (x : Pos 3),
      (U (i, s ∘ σ)).ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (U (i, s)).ψ x := by
    intro i σ s x
    change ∑ π, (coef i (s ∘ σ) π : ℂ) * f.ψ ((x ∘ σ) ∘ π)
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ π, (coef i s π : ℂ) * f.ψ (x ∘ π)
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine Finset.sum_congr rfl fun π _ => ?_
    have e1 : (x ∘ σ) ∘ π = x ∘ ⇑(σ * π) := rfl
    have e2 : (s ∘ σ) ∘ π = s ∘ ⇑(σ * π) := rfl
    have e3 : (coef i (s ∘ σ) π : ℂ)
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (coef i s (σ * π) : ℂ) := by
      simp only [coef, e2, map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [e1, e3, mul_assoc]
    rfl
  set Φ : Fin 3 → H1State 3 := fun i =>
    ofComp (fun s => U (i, s)) (hanti i) with hΦ
  have hS : ∀ i, HasSpin (1 / 2) (Φ i) := by
    intro i s x
    have hψ : ∀ t, (Φ i).ψ t x = ∑ π, (coef i t π : ℂ) * f.ψ (x ∘ π) := fun _ => rfl
    have h3 : (Φ i).ψ (s ∘ Equiv.swap 0 1) x + (Φ i).ψ (s ∘ Equiv.swap 0 2) x
        + (Φ i).ψ (s ∘ Equiv.swap 1 2) x = 0 := by
      simp only [hψ, ← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_eq_zero fun π _ => ?_
      have : coef i (s ∘ Equiv.swap 0 1) π + coef i (s ∘ Equiv.swap 0 2) π
          + coef i (s ∘ Equiv.swap 1 2) π = 0 := by
        simp only [coef, ← mul_add, chi_swaps, mul_zero]
      have := congrArg (fun z : ℤ => (z : ℂ)) this
      push_cast at this
      rw [this, zero_mul]
    simp [spinSq, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
    linear_combination h3
  have hrel : ∀ (e : ℤˣ) (x : Pos 3),
      ∑ π, (if Equiv.Perm.sign π = e then 1 else 0) * (perm f π).ψ x = 0 := by
    intro e x
    have h1 := hP.1 x
    have h2 := hP.2 x
    have : ∀ π : Equiv.Perm (Fin 3), (if Equiv.Perm.sign π = e then 1 else 0) * (perm f π).ψ x
        = (1 / 2) * (f.ψ (x ∘ π)
          + ((e : ℤ) : ℂ) * (((Equiv.Perm.sign π : ℤ) : ℂ) * f.ψ (x ∘ π))) := by
      intro π
      change _ * f.ψ (x ∘ π) = _
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
        rcases Int.units_eq_one_or e with h' | h' <;>
        simp [h, h', show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide] <;> ring
    simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, mul_zero, add_zero]
  have h0 : ∀ᵐ x : Pos 3, ∑ p, ‖(U p).ψ x‖ ^ 2 = 9 * ∑ π, ‖(perm f π).ψ x‖ ^ 2 :=
    Filter.Eventually.of_forall fun x => gram (fun π => (perm f π).ψ x) fun e => hrel e x
  have h1 : ∀ j a, ∀ᵐ x : Pos 3,
      ∑ p, ‖(U p).grad j a x‖ ^ 2 = 9 * ∑ π, ‖(perm f π).grad j a x‖ ^ 2 := by
    intro j a
    have : ∀ᵐ x : Pos 3, ∀ e : ℤˣ,
        ∑ π, (if Equiv.Perm.sign π = e then 1 else 0) * (perm f π).grad j a x = 0 :=
      ae_all_iff.2 fun e => grad_rel _ (perm f) (hrel e) j a
    filter_upwards [this] with x hx
    exact gram (fun π => (perm f π).grad j a x) hx
  obtain ⟨hn, he⟩ := sum_form V hint U (perm f) 9 h0 h1
  have hsix : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have hn' : ∑ p, (U p).nSq = 54 := by
    simp only [hn, nSq_perm, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsix]
    norm_num
  have he' : ∑ p, sform V (U p) = 54 * sform V f := by
    simp only [he, sform_perm V hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsix]
    ring
  have hle : spinEnergy (1 / 2) 3 mol * ∑ p, (U p).nSq ≤ ∑ p, sform V (U p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := lower (mol := mol) (Φ i) (hS i)
    rw [energy_eq hmol] at h
    exact h
  rw [hn', he'] at hle
  linarith

end Results.Exchange.SpinSpace

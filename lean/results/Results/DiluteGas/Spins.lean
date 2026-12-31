import Results.DiluteGas.Spins.Alt

/-! Package C6: antisymmetric products for `q` spin states. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

namespace Spins

/-- A state of particles in disjoint closed sets gives a state with `q` spins. -/
theorem qstate {q N : ℕ} (hq : 1 ≤ q) {ψ : Pos N → ℂ} (hψ : Unit1 ψ) {K : Fin N → Set E3}
    (hK : ∀ i, IsClosed (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hs : ∀ x, ψ x ≠ 0 → ∀ j, x j ∈ K j) :
    ∃ Ψ : (Fin N → Fin q) → Pos N → ℂ, QState Ψ ∧ InSet (⋃ i, K i) Ψ ∧
      ∀ (h : ℝ) (W : Pos N → ℝ), (∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x) →
        Integrable (fun x => W x * ‖ψ x‖ ^ 2) → enS h W Ψ = en h W Finset.univ ψ := by
  classical
  set s₀ : Fin N → Fin q := fun _ => ⟨0, hq⟩ with hs₀
  set Φ : (Fin N → Fin q) → Pos N → ℂ := fun s => if s = s₀ then ψ else 0 with hΦdef
  have hΦ0 : ∀ s x, Φ s x ≠ 0 → ψ x ≠ 0 := fun s x h => by
    by_cases e : s = s₀
    · simpa [hΦdef, e] using h
    · exact absurd (by simp [hΦdef, e]) h
  have htest : ∀ s, IsTestFunction (Φ s) := fun s => by
    by_cases e : s = s₀
    · simpa [hΦdef, e] using hψ.test
    · simp only [hΦdef, ite_eq_right e]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
  have hc : Coset ({1} : Finset (Equiv.Perm (Fin N))) {x | ∀ j, x j ∈ K j} Φ := by
    refine ⟨fun h hh s x => ?_, ?_, fun s x h => hs x (hΦ0 s x h), fun π σ x h1 h2 => ?_⟩
    · rw [Finset.mem_singleton] at hh
      subst hh
      simp [D69N.A5.sg]
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => (hK j).preimage (continuous_apply j)
    · have h3 : σ = π := Equiv.ext fun j => by
        have a : x (σ j) ∈ K j := h2 j
        have b : x (σ j) ∈ K (π⁻¹ (σ j)) := by
          have := h1 (π⁻¹ (σ j))
          rwa [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
        by_contra hne
        have e : j = π⁻¹ (σ j) := by
          by_contra e
          exact Set.disjoint_left.1 (hd _ _ e) a b
        exact hne (by
          conv_rhs => rw [e]
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
      simp [h3]
  have hsum : ∀ F : (Pos N → ℂ) → ℝ, F 0 = 0 → ∑ s, F (Φ s) = F ψ := fun F hF => by
    have : ∀ s, F (Φ s) = if s = s₀ then F ψ else 0 := fun s => by
      by_cases e : s = s₀ <;> simp [hΦdef, e, hF]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm : ∑ s, ∫ x, ‖Φ s x‖ ^ 2 = 1 :=
    (hsum (fun f => ∫ x, ‖f x‖ ^ 2) (by simp)).trans hψ.mass
  obtain ⟨Ψ, hQ, hin, hen⟩ := exists_alt hc (Finset.singleton_nonempty _) htest hm
  refine ⟨Ψ, hQ, hin _ fun x hx j => ?_, fun h W hW hi => ?_⟩
  · have := hx j
    exact Set.mem_iUnion.2 ⟨j, this⟩
  · have hi' : ∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2 := fun s => by
      by_cases e : s = s₀
      · simpa [hΦdef, e] using hi
      · simp [hΦdef, e]
    have k0 : kinS (Finset.univ : Finset (Fin N)) (0 : Pos N → ℂ) = 0 := by
      have : ∀ j a x, partialDeriv (0 : Pos N → ℂ) j a x = 0 := fun j a x => by
        simp [partialDeriv]
      simp [kinS, this]
    rw [hen h W hW hi', hsum (kinS Finset.univ) k0,
      hsum (fun f => ∫ x, W x * ‖f x‖ ^ 2) (by simp), en]

/-- The antisymmetrised product of two states in disjoint compact sets. -/
theorem wedge {q n m : ℕ} {Ψ₁ : (Fin n → Fin q) → Pos n → ℂ}
    {Ψ₂ : (Fin m → Fin q) → Pos m → ℂ} (h₁ : QState Ψ₁) (h₂ : QState Ψ₂) {T₁ T₂ : Set E3}
    (c₁ : IsCompact T₁) (c₂ : IsCompact T₂) (hd : Disjoint T₁ T₂) (s₁ : InSet T₁ Ψ₁)
    (s₂ : InSet T₂ Ψ₂) :
    ∃ Ψ : (Fin (n + m) → Fin q) → Pos (n + m) → ℂ, QState Ψ ∧ InSet (T₁ ∪ T₂) Ψ ∧
      ∀ (h : ℝ) (W : Pos (n + m) → ℝ),
        (∀ (π : Equiv.Perm (Fin (n + m))) x, W (x ∘ π) = W x) →
        (∀ s t, Integrable (fun p : Pos n × Pos m =>
          W (Fin.append p.1 p.2) * (‖Ψ₁ s p.1‖ ^ 2 * ‖Ψ₂ t p.2‖ ^ 2)) (volume.prod volume)) →
        enS h W Ψ = h ^ 2 * (∑ s, kinS Finset.univ (Ψ₁ s) + ∑ t, kinS Finset.univ (Ψ₂ t))
          + ∑ s, ∑ t, ∫ p : Pos n × Pos m,
            W (Fin.append p.1 p.2) * (‖Ψ₁ s p.1‖ ^ 2 * ‖Ψ₂ t p.2‖ ^ 2)
              ∂(volume.prod volume) := by
  set Φ : (Fin (n + m) → Fin q) → Pos (n + m) → ℂ := fun s =>
    D69N.tens finSumFinEquiv (Ψ₁ fun i => s (Fin.castAdd m i)) (Ψ₂ fun i => s (Fin.natAdd n i))
    with hΦdef
  have htest : ∀ s, IsTestFunction (Φ s) := fun s =>
    D69N.A5.isTestFunction_tens _ (h₁.smooth _) (h₂.smooth _)
  have hc : Coset (D69N.A5.blockPerms n m) (D69N.A5.blockSet n m T₁ T₂) Φ := by
    refine ⟨fun π hπ s x => ?_, ?_, fun s x h => ?_, fun π σ x a b => ?_⟩
    · obtain ⟨π₁, π₂, e1, e2, e3⟩ := D69N.A5.exists_blocks hπ
      have a1 := h₁.antisymm π₁ (fun i => s (Fin.castAdd m i)) fun i => x (Fin.castAdd m i)
      have a2 := h₂.antisymm π₂ (fun i => s (Fin.natAdd n i)) fun i => x (Fin.natAdd n i)
      change Ψ₁ (fun i => s (π (Fin.castAdd m i))) (fun i => x (π (Fin.castAdd m i)))
          * Ψ₂ (fun i => s (π (Fin.natAdd n i))) (fun i => x (π (Fin.natAdd n i)))
        = D69N.A5.sg π * (Ψ₁ (fun i => s (Fin.castAdd m i)) (fun i => x (Fin.castAdd m i))
          * Ψ₂ (fun i => s (Fin.natAdd n i)) (fun i => x (Fin.natAdd n i)))
      simp only [e1, e2, e3]
      refine (congrArg₂ (· * ·) a1 a2).trans ?_
      rw [D69N.A5.sg, D69N.A5.sg]
      ring
    · simp only [D69N.A5.blockSet, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => c₁.isClosed.preimage (continuous_apply (Fin.castAdd
        m i))).inter
        (isClosed_iInter fun i => c₂.isClosed.preimage (continuous_apply (Fin.natAdd n i)))
    · exact ⟨fun i => s₁ _ _ (left_ne_zero_of_mul h) i, fun i => s₂ _ _ (right_ne_zero_of_mul h) i⟩
    · refine D69N.A5.mem_blockPerms.2 fun i => ?_
      have h3 := D69N.A5.mem_iff_of_mem_blockSet hd a i
      have h4 := D69N.A5.mem_iff_of_mem_blockSet hd b ((σ⁻¹ * π) i)
      rw [← h3, ← h4, Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have happ : ∀ (y : Pos n) (z : Pos m), D69N.join finSumFinEquiv y z = Fin.append y z :=
    fun y z => by
      funext i
      induction i using Fin.addCases with
      | left i => simp [D69N.join]
      | right i => simp [D69N.join]
  have hsplit : ∀ F : (Fin (n + m) → Fin q) → ℝ,
      ∑ s, F s = ∑ t₁ : Fin n → Fin q, ∑ t₂ : Fin m → Fin q, F (Fin.append t₁ t₂) := fun F => by
    rw [← (Fin.appendEquiv n m).sum_comp F, Fintype.sum_prod_type]
    rfl
  have hΦ : ∀ t₁ t₂, Φ (Fin.append t₁ t₂) = D69N.tens finSumFinEquiv (Ψ₁ t₁) (Ψ₂ t₂) :=
    fun t₁ t₂ => by simp [hΦdef]
  have hm : ∑ s, ∫ x, ‖Φ s x‖ ^ 2 = 1 := by
    rw [hsplit]
    simp only [hΦ, D69N.integral_norm_sq_tens]
    rw [← Finset.sum_mul_sum, h₁.mass, h₂.mass, one_mul]
  have hne : (D69N.A5.blockPerms n m).Nonempty :=
    ⟨1, D69N.A5.mem_blockPerms.2 fun i => by simp⟩
  obtain ⟨Ψ, hQ, hin, hen⟩ := exists_alt hc hne htest hm
  refine ⟨Ψ, hQ, hin _ fun x hx j => ?_, fun h W hW hi => ?_⟩
  · induction j using Fin.addCases with
    | left j => exact Or.inl (hx.1 j)
    | right j => exact Or.inr (hx.2 j)
  · have hval : ∀ t₁ t₂ (p : Pos n × Pos m),
        W (D69N.join finSumFinEquiv p.1 p.2)
            * ‖Φ (Fin.append t₁ t₂) (D69N.join finSumFinEquiv p.1 p.2)‖ ^ 2
          = W (Fin.append p.1 p.2) * (‖Ψ₁ t₁ p.1‖ ^ 2 * ‖Ψ₂ t₂ p.2‖ ^ 2) := fun t₁ t₂ p => by
      rw [hΦ, D69N.tens_join, happ, norm_mul, mul_pow]
    have hi' : ∀ s, Integrable fun x => W x * ‖Φ s x‖ ^ 2 := fun s => by
      obtain ⟨⟨t₁, t₂⟩, rfl⟩ := (Fin.appendEquiv n m).surjective s
      refine (D69N.integrable_join_iff finSumFinEquiv).1 ?_
      exact (hi t₁ t₂).congr (Filter.Eventually.of_forall fun p => (hval t₁ t₂ p).symm)
    have hpot : ∑ s, ∫ x, W x * ‖Φ s x‖ ^ 2
        = ∑ t₁, ∑ t₂, ∫ p : Pos n × Pos m,
          W (Fin.append p.1 p.2) * (‖Ψ₁ t₁ p.1‖ ^ 2 * ‖Ψ₂ t₂ p.2‖ ^ 2)
            ∂(volume.prod volume) := by
      rw [hsplit]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      rw [D69N.integral_join_prod finSumFinEquiv]
      simp only [hval]
    have hkin : ∑ s, kinS Finset.univ (Φ s)
        = ∑ s, kinS Finset.univ (Ψ₁ s) + ∑ t, kinS Finset.univ (Ψ₂ t) := by
      have dl : ∀ t₁ t₂ j a x,
          partialDeriv (D69N.tens finSumFinEquiv (Ψ₁ t₁) (Ψ₂ t₂)) (Fin.castAdd m j) a x
            = D69N.tens finSumFinEquiv (partialDeriv (Ψ₁ t₁) j a) (Ψ₂ t₂) x := fun t₁ t₂ j a x =>
        congrFun (D69N.A5.partialDeriv_tens_left finSumFinEquiv (h₁.smooth t₁) (h₂.smooth t₂) j a) x
      have dr : ∀ t₁ t₂ j a x,
          partialDeriv (D69N.tens finSumFinEquiv (Ψ₁ t₁) (Ψ₂ t₂)) (Fin.natAdd n j) a x
            = D69N.tens finSumFinEquiv (Ψ₁ t₁) (partialDeriv (Ψ₂ t₂) j a) x := fun t₁ t₂ j a x =>
        congrFun (D69N.A5.partialDeriv_tens_right finSumFinEquiv (h₁.smooth t₁)
          (h₂.smooth t₂) j a) x
      have split : ∀ t₁ t₂, kinS Finset.univ (Φ (Fin.append t₁ t₂))
          = kinS Finset.univ (Ψ₁ t₁) * (∫ z, ‖Ψ₂ t₂ z‖ ^ 2)
            + (∫ y, ‖Ψ₁ t₁ y‖ ^ 2) * kinS Finset.univ (Ψ₂ t₂) := fun t₁ t₂ => by
        simp only [kinS, hΦ, Fin.sum_univ_add, dl, dr, D69N.integral_norm_sq_tens, Finset.sum_mul,
          Finset.mul_sum]
      rw [hsplit]
      simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [h₁.mass, h₂.mass, mul_one, one_mul]
    rw [hen h W hW hi', hkin, hpot]

end Spins

theorem exists_qstate {q N : ℕ} (hq : 1 ≤ q) {ψ : Pos N → ℂ} (hψ : Unit1 ψ) {K : Fin N → Set E3}
    (hK : ∀ i, IsClosed (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hs : ∀ x, ψ x ≠ 0 → ∀ j, x j ∈ K j) :
    ∃ Ψ : (Fin N → Fin q) → Pos N → ℂ, QState Ψ ∧ InSet (⋃ i, K i) Ψ ∧
      ∀ (h : ℝ) (W : Pos N → ℝ), (∀ (π : Equiv.Perm (Fin N)) x, W (x ∘ π) = W x) →
        Integrable (fun x => W x * ‖ψ x‖ ^ 2) → enS h W Ψ = en h W Finset.univ ψ :=
  Spins.qstate hq hψ hK hd hs

theorem exists_wedge {q n m : ℕ} {Ψ₁ : (Fin n → Fin q) → Pos n → ℂ}
    {Ψ₂ : (Fin m → Fin q) → Pos m → ℂ} (h₁ : QState Ψ₁) (h₂ : QState Ψ₂) {T₁ T₂ : Set E3}
    (c₁ : IsCompact T₁) (c₂ : IsCompact T₂) (hd : Disjoint T₁ T₂) (s₁ : InSet T₁ Ψ₁)
    (s₂ : InSet T₂ Ψ₂) :
    ∃ Ψ : (Fin (n + m) → Fin q) → Pos (n + m) → ℂ, QState Ψ ∧ InSet (T₁ ∪ T₂) Ψ ∧
      ∀ (h : ℝ) (W : Pos (n + m) → ℝ),
        (∀ (π : Equiv.Perm (Fin (n + m))) x, W (x ∘ π) = W x) →
        (∀ s t, Integrable (fun p : Pos n × Pos m =>
          W (Fin.append p.1 p.2) * (‖Ψ₁ s p.1‖ ^ 2 * ‖Ψ₂ t p.2‖ ^ 2)) (volume.prod volume)) →
        enS h W Ψ = h ^ 2 * (∑ s, kinS Finset.univ (Ψ₁ s) + ∑ t, kinS Finset.univ (Ψ₂ t))
          + ∑ s, ∑ t, ∫ p : Pos n × Pos m,
            W (Fin.append p.1 p.2) * (‖Ψ₁ s p.1‖ ^ 2 * ‖Ψ₂ t p.2‖ ^ 2)
              ∂(volume.prod volume) :=
  Spins.wedge h₁ h₂ c₁ c₂ hd s₁ s₂

end Results.DiluteGas

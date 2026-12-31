import Results.Exchange.Spin.Basic

/-! Package B1: singlet, triplet and quartet states are products of a spin function and a
function of the positions. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.SpinSpace

variable {N : ℕ} {V : Pos N → ℝ}

/-- A product state shows that the form of its position factor is at least `spinEnergy`. -/
theorem product_le {S : ℝ} {mol : Molecule} (hmol : ∀ x, coulomb mol N x = V x)
    (χ : Spin N → ℂ) (s₀ : Spin N) (h₀ : χ s₀ ≠ 0)
    (hspin : ∀ s, spinSq χ s = ((S * (S + 1) : ℝ) : ℂ) * χ s)
    (f : H1Fun N)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      χ (s ∘ π) * f.ψ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (χ s * f.ψ x))
    (hf : f.nSq = 1) : spinEnergy S N mol ≤ sform V f := by
  set Φ : H1State N := ofComp (fun s => scale (χ s) f) (fun π s x => by
    simp only [scale_ψ]
    exact hanti π s x) with hΦ
  have hψ : ∀ s x, Φ.ψ s x = χ s * f.ψ x := fun s x => scale_ψ _ _ _
  have hS : HasSpin S Φ := by
    intro s x
    have h := hspin s
    simp only [spinSq, hψ, ← Finset.sum_mul] at h ⊢
    linear_combination f.ψ x * h
  have hnorm : Φ.normSq = ∑ s, ‖χ s‖ ^ 2 := by
    rw [normSq_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (comp Φ s).nSq = (scale (χ s) f).nSq := rfl
    rw [this, nSq_scale, hf, mul_one]
  have henergy : energy (1 / 2) 1 mol Φ = (∑ s, ‖χ s‖ ^ 2) * sform V f := by
    rw [energy_eq hmol, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : sform V (comp Φ s) = sform V (scale (χ s) f) := rfl
    rw [this, sform_scale]
  have hK : 0 < ∑ s, ‖χ s‖ ^ 2 :=
    Finset.sum_pos' (fun s _ => sq_nonneg _)
      ⟨s₀, Finset.mem_univ _, pow_pos (norm_pos_iff.2 h₀) 2⟩
  have h := lower (mol := mol) Φ hS
  rw [hnorm, henergy, mul_comm] at h
  exact le_of_mul_le_mul_left h hK

/-- The antisymmetric functions of the positions bound `spinEnergy` of the maximal spin. -/
theorem sgn_le {S : ℝ} {mol : Molecule} (hmol : ∀ x, coulomb mol N x = V x)
    (hS : (N : ℂ) * (4 - N) / 4 + ∑ j : Fin N, ∑ _k : Fin N with j < _k, (1 : ℂ)
      = ((S * (S + 1) : ℝ) : ℂ))
    (f : H1Fun N) (hP : IsSgn f.ψ) (hf : f.nSq = 1) : spinEnergy S N mol ≤ sform V f := by
  have hz : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N), s ∘ π = 0 ↔ s = 0 := by
    intro π s
    constructor
    · intro h
      funext i
      simpa using congrFun h (π.symm i)
    · rintro rfl
      rfl
  refine product_le hmol (fun s => if s = 0 then 1 else 0) 0 (by simp) (fun s => ?_) f
    (fun π s x => ?_) hf
  · rw [← hS, spinSq]
    simp only [hz, add_mul, Finset.sum_mul, one_mul]
  · simp only [hz, hP π x]
    ring

/-- If all exchanges of spins leave the components unchanged, they are antisymmetric in the
positions. -/
theorem isSgn_of_swap (Φ : H1State N)
    (h : ∀ j k : Fin N, j ≠ k → ∀ (t : Spin N) x, Φ.ψ (t ∘ Equiv.swap j k) x = Φ.ψ t x)
    (s : Spin N) : IsSgn (Φ.ψ s) := by
  have hperm : ∀ (π : Equiv.Perm (Fin N)) (t : Spin N) x, Φ.ψ (t ∘ π) x = Φ.ψ t x := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => intro t x; rfl
    | swap_mul f j k hjk ih =>
      intro t x
      have e : t ∘ ⇑(Equiv.swap j k * f) = (t ∘ Equiv.swap j k) ∘ f := rfl
      rw [e, ih, h j k hjk]
  intro π x
  rw [← hperm π s (x ∘ π)]
  exact Φ.antisymm π s x

/-- The components of a singlet state of two electrons are symmetric. -/
theorem singlet_comp (Φ : H1State 2) (h : HasSpin 0 Φ) (s : Spin 2) : IsTriv (Φ.ψ s) := by
  intro π x
  have hπ : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  rcases hπ π with rfl | rfl
  · rfl
  · exact h.position_symm s x

/-- The components of a triplet state of two electrons are antisymmetric. -/
theorem triplet_comp (Φ : H1State 2) (h : HasSpin 1 Φ) (s : Spin 2) : IsSgn (Φ.ψ s) := by
  refine isSgn_of_swap Φ (fun j k hjk t x => ?_) s
  have e : Equiv.swap j k = Equiv.swap (0 : Fin 2) 1 := by
    revert hjk
    revert j k
    decide
  rw [e]
  exact (hasSpin_one_iff Φ).1 h t x

/-- The components of a quartet state of three electrons are antisymmetric. -/
theorem quartet_comp (Φ : H1State 3) (h : HasSpin (3 / 2) Φ) (s : Spin 3) : IsSgn (Φ.ψ s) := by
  refine isSgn_of_swap Φ (fun j k hjk t x => ?_) s
  have h3 : ∀ t : Spin 3, Φ.ψ (t ∘ Equiv.swap 0 1) x + Φ.ψ (t ∘ Equiv.swap 0 2) x
      + Φ.ψ (t ∘ Equiv.swap 1 2) x = 3 * Φ.ψ t x := by
    intro t
    have := h t x
    simp [spinSq, Finset.sum_filter, Fin.sum_univ_three] at this
    norm_num at this
    linear_combination this
  have v : ∀ a b c : Fin 2, ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c]
      ∧ ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 2 = ![c, b, a]
      ∧ ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by decide
  have key : ∀ a b c : Fin 2, Φ.ψ ![b, a, c] x + Φ.ψ ![c, b, a] x + Φ.ψ ![a, c, b] x
      = 3 * Φ.ψ ![a, b, c] x := fun a b c => by
    have := h3 ![a, b, c]
    rwa [(v a b c).1, (v a b c).2.1, (v a b c).2.2] at this
  have sec : ∀ a b : Fin 2, Φ.ψ ![b, a, a] x = Φ.ψ ![a, b, a] x
      ∧ Φ.ψ ![a, a, b] x = Φ.ψ ![a, b, a] x := by
    intro a b
    have k1 := key b a a
    have k2 := key a b a
    have k3 := key a a b
    constructor
    · linear_combination (1 / 3 : ℂ) * k2 - (1 / 3 : ℂ) * k1
    · linear_combination (1 / 3 : ℂ) * k2 - (1 / 3 : ℂ) * k3
  have hsw : ∀ a b c : Fin 2, Φ.ψ ![b, a, c] x = Φ.ψ ![a, b, c] x
      ∧ Φ.ψ ![c, b, a] x = Φ.ψ ![a, b, c] x ∧ Φ.ψ ![a, c, b] x = Φ.ψ ![a, b, c] x := by
    intro a b c
    have h1 : a = b ∨ a = c ∨ b = c := by revert a b c; decide
    rcases h1 with rfl | rfl | rfl
    · have := sec a c
      simp [this.1, this.2]
    · have := sec a b
      simp [this.1, this.2]
    · have := sec b a
      simp [this.1, this.2]
  have ht : t = ![t 0, t 1, t 2] := by
    funext i
    fin_cases i <;> rfl
  have hall : Φ.ψ (t ∘ Equiv.swap 0 1) x = Φ.ψ t x ∧ Φ.ψ (t ∘ Equiv.swap 0 2) x = Φ.ψ t x
      ∧ Φ.ψ (t ∘ Equiv.swap 1 2) x = Φ.ψ t x := by
    rw [ht, (v _ _ _).1, (v _ _ _).2.1, (v _ _ _).2.2]
    exact hsw _ _ _
  have e : ∀ j k : Fin 3, j ≠ k → Equiv.swap j k = Equiv.swap 0 1
      ∨ Equiv.swap j k = Equiv.swap 0 2 ∨ Equiv.swap j k = Equiv.swap 1 2 := by decide
  rcases e j k hjk with e | e | e <;> rw [e]
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2

end Results.Exchange.SpinSpace

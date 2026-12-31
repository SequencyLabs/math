import Results.Exchange.Defs

/-! Package B1: the Coulomb potential of the molecule is the potential `pot`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Two protons. -/
def pairC (a : ℝ) : Fin 2 → E3 := ![0, EuclideanSpace.single 0 a]
/-- Three protons. -/
def triC (a : ℝ) : Fin 3 → E3 := fun i => EuclideanSpace.single i (a / √2)

/-- The two protons have mutual distance `a`. -/
theorem equi_pairC {a : ℝ} (ha : 0 < a) : Equi a (pairC a) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [pairC, abs_of_pos ha]

/-- The three protons have mutual distance `a`. -/
theorem equi_triC {a : ℝ} (ha : 0 < a) : Equi a (triC a) := fun _ _ h =>
  norm_protonTriangle ha.le h

namespace SpinSpace

/-- The number of pairs `j < l` among `n` points. -/
theorem two_mul_card_pairs (n : ℕ) :
    2 * ∑ j : Fin n, ∑ k : Fin n with j < k, (1 : ℝ) = n * (n - 1) := by
  have key : ∀ j k : Fin n, ((if j < k then 1 else 0) + if k < j then 1 else 0 : ℝ)
      = 1 - if j = k then 1 else 0 := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hc : ∑ j : Fin n, ∑ k : Fin n, (if k < j then 1 else 0 : ℝ)
      = ∑ j : Fin n, ∑ k : Fin n, (if j < k then 1 else 0 : ℝ) := Finset.sum_comm
  have h := congrArg (fun F : Fin n → Fin n → ℝ => ∑ j, ∑ k, F j k)
    (funext fun j => funext (key j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc] at h
  simp only [Finset.sum_filter]
  rw [two_mul, h]
  simp
  ring

/-- The Coulomb potential of `n` unit charges at mutual distance `a` is `pot`. -/
theorem coulomb_eq_pot {a : ℝ} (ha : 0 < a) (C : Fin n → E3) (hC : Equi a C) (x : Pos n) :
    coulomb ⟨n, C, fun _ => 1⟩ n x = pot C a x := by
  have hinj : Function.Injective C := fun i j h => by
    by_contra hne
    have := hC i j hne
    rw [h, sub_self, norm_zero] at this
    exact ha.ne this
  have hrep : nuclearRepulsion ⟨n, C, fun _ => 1⟩ = n * (n - 1) / (2 * a) := by
    have h : nuclearRepulsion ⟨n, C, fun _ => 1⟩
        = (∑ j : Fin n, ∑ k : Fin n with j < k, (1 : ℝ)) * a⁻¹ := by
      simp only [nuclearRepulsion, Finset.sum_mul, one_mul, Nat.cast_one, mul_one]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m hm => ?_
      rw [hC l m (ne_of_lt (Finset.mem_filter.1 hm).2), one_div]
    rw [h, ← two_mul_card_pairs n]
    field_simp
  have hpairs : ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖
      = ∑ j : Fin n, ∑ k : Fin n with j < k, 1 / ‖x j - x k‖ := by
    simp only [allPairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [coulomb, hrep, pot, labPot, hpairs]
  simp only [Nat.cast_one, Finset.sum_image hinj.injOn]

/-- Twice a sum over the pairs `j < k` of a symmetric function is the sum over `j ≠ k`. -/
theorem two_mul_sum_pairs (g : Fin n → Fin n → ℝ) (hg : ∀ j k, g j k = g k j) :
    2 * ∑ j, ∑ k, (if j < k then g j k else 0) = ∑ j, ∑ k, if j = k then 0 else g j k := by
  have key : ∀ j k : Fin n, (if j = k then 0 else g j k)
      = (if j < k then g j k else 0) + if k < j then g k j else 0 := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hg j k]
  simp only [key, Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  exact Finset.sum_comm

/-- `pot` is symmetric in the electrons. -/
theorem pot_perm (C : Fin n → E3) (a : ℝ) (π : Equiv.Perm (Fin n)) (x : Pos n) :
    pot C a (x ∘ π) = pot C a x := by
  have hpairs : ∀ y : Pos n, ∑ p ∈ allPairs n, 1 / ‖y p.1 - y p.2‖
      = ∑ j : Fin n, ∑ k : Fin n, if j < k then 1 / ‖y j - y k‖ else 0 := fun y => by
    simp only [allPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hsym : ∀ y : Pos n, ∀ j k, 1 / ‖y j - y k‖ = 1 / ‖y k - y j‖ := fun y j k => by
    rw [norm_sub_rev]
  have h2 : ∑ p ∈ allPairs n, 1 / ‖(x ∘ π) p.1 - (x ∘ π) p.2‖
      = ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ := by
    have key : (2 : ℝ) * ∑ p ∈ allPairs n, 1 / ‖(x ∘ π) p.1 - (x ∘ π) p.2‖
        = 2 * ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ := by
      rw [hpairs (x ∘ π), hpairs x, two_mul_sum_pairs _ (hsym (x ∘ π)),
        two_mul_sum_pairs _ (hsym x)]
      conv_rhs => rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← Equiv.sum_comp π]
      simp only [Function.comp_apply, π.injective.eq_iff]
    exact mul_left_cancel₀ two_ne_zero key
  have h1 : ∑ j, ∑ b ∈ Finset.univ.image C, 1 / ‖(x ∘ π) j - b‖
      = ∑ j, ∑ b ∈ Finset.univ.image C, 1 / ‖x j - b‖ :=
    Equiv.sum_comp π fun j => ∑ b ∈ Finset.univ.image C, 1 / ‖x j - b‖
  simp only [pot, labPot]
  rw [h1, h2]

end SpinSpace

/-- The potential of the two protons. -/
theorem coulomb_pair {a : ℝ} (ha : 0 < a) (x : Pos 2) :
    coulomb (protonPair a) 2 x = pot (pairC a) a x :=
  SpinSpace.coulomb_eq_pot ha (pairC a) (equi_pairC ha) x

/-- The potential of the three protons. -/
theorem coulomb_triangle {a : ℝ} (ha : 0 < a) (x : Pos 3) :
    coulomb (protonTriangle a) 3 x = pot (triC a) a x :=
  SpinSpace.coulomb_eq_pot ha (triC a) (equi_triC ha) x

end Results.Exchange

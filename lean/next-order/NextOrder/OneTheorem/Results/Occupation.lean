module

public import NextOrder.OneTheorem.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The occupation numbers in Lemma 13

`exists_round`: numbers `θ_i ∈ [0,1]` with an integer sum `n` can be changed, without changing the
sum and `m` further linear forms, such that at most `m + 1` of them are fractional; and there is a
set `T` of `n` indices that contains all `i` with `θ'_i = 1` and none with `θ'_i = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace NextOrder.OneTheorem.Upper

section Occupation

open Finset

variable {ι : Type*} [Fintype ι]

/-- The fractional indices. -/
def frac (θ : ι → ℝ) : Finset ι := univ.filter fun i => 0 < θ i ∧ θ i < 1

theorem mem_frac {θ : ι → ℝ} {i : ι} : i ∈ frac θ ↔ 0 < θ i ∧ θ i < 1 := by simp [frac]

variable [DecidableEq ι]

/-- Move in the direction `y` until one more component is `0` or `1`. -/
theorem exists_smaller {θ y : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hy : y ≠ 0)
    (hs : ∀ i ∉ frac θ, y i = 0) : ∃ t : ℝ, (∀ i, 0 ≤ θ i + t * y i ∧ θ i + t * y i ≤ 1) ∧
      (frac fun i => θ i + t * y i).card < (frac θ).card := by
  -- the time at which the component `i` leaves `(0,1)`
  let τ : ι → ℝ := fun i => if 0 < y i then (1 - θ i) / y i else θ i / -(y i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 hy
  obtain ⟨a, ha, hmin⟩ := (univ.filter fun i => y i ≠ 0).exists_min_image τ ⟨i₀, by simp [hi₀]⟩
  have ha' : y a ≠ 0 := by simpa using ha
  have haf : 0 < θ a ∧ θ a < 1 := mem_frac.1 (by by_contra h; exact ha' (hs a h))
  have hτ : 0 < τ a := by
    simp only [τ]
    split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos haf.1 (by linarith [lt_of_le_of_ne (not_lt.1 h) ha'])
  have hin : ∀ i, 0 ≤ θ i + τ a * y i ∧ θ i + τ a * y i ≤ 1 := fun i => by
    rcases eq_or_ne (y i) 0 with h0 | h0
    · simpa [h0] using hθ i
    have h1 := hmin i (by simp [h0])
    by_cases h2 : 0 < y i
    · have h3 : τ a * y i ≤ 1 - θ i := by
        rw [← le_div_iff₀ h2]; simpa [τ, h2] using h1
      have := mul_pos hτ h2
      constructor <;> linarith [(hθ i).1]
    · have h4 : 0 < -(y i) := by linarith [lt_of_le_of_ne (not_lt.1 h2) h0]
      have h3 : τ a * -(y i) ≤ θ i := by
        rw [← le_div_iff₀ h4]; simpa only [τ, h2, ite_false] using h1
      have := mul_pos hτ h4
      constructor <;> linarith [(hθ i).2]
  refine ⟨τ a, hin, card_lt_card ((ssubset_iff_of_subset fun i hi => ?_).2
    ⟨a, mem_frac.2 haf, fun h => ?_⟩)⟩
  · by_contra h
    rw [mem_frac] at hi h
    rw [hs i (by rwa [mem_frac]), mul_zero, add_zero] at hi
    exact h hi
  · have h1 := mem_frac.1 h
    simp only [τ] at h1
    split_ifs at h1 with h2
    · rw [div_mul_cancel₀ _ h2.ne'] at h1; linarith [h1.2]
    · have : θ a / -(y a) * y a = -θ a := by field_simp
      rw [this] at h1; linarith [h1.1]

/-- **The rounding of Lemma 13.** -/
theorem exists_round {m : ℕ} (θ : ι → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (L : (ι → ℝ) →ₗ[ℝ] Fin m → ℝ) (n : ℕ) (hn : ∑ i, θ i = n) :
    ∃ (θ' : ι → ℝ) (T : Finset ι), (∀ i, 0 ≤ θ' i ∧ θ' i ≤ 1) ∧ L θ' = L θ ∧ ∑ i, θ' i = n ∧
      (frac θ').card ≤ m + 1 ∧ T.card = n ∧ ∀ i, (θ' i = 1 → i ∈ T) ∧ (θ' i = 0 → i ∉ T) := by
  classical
  let P : ℕ → Prop := fun k => ∃ θ' : ι → ℝ, (∀ i, 0 ≤ θ' i ∧ θ' i ≤ 1) ∧ L θ' = L θ ∧
    ∑ i, θ' i = n ∧ (frac θ').card = k
  have hP : ∃ k, P k := ⟨_, θ, hθ, rfl, hn, rfl⟩
  obtain ⟨θ', h1, h2, h3, h4⟩ := Nat.find_spec hP
  have hle : (frac θ').card ≤ m + 1 := by
    by_contra hlt
    -- a vector in the kernel of the `m + 1` linear forms, supported on the fractional indices
    let E : (frac θ' → ℝ) →ₗ[ℝ] ι → ℝ :=
      { toFun := fun u i => if h : i ∈ frac θ' then u ⟨i, h⟩ else 0
        map_add' := fun u v => by ext i; by_cases h : i ∈ frac θ' <;> simp [h]
        map_smul' := fun c u => by ext i; by_cases h : i ∈ frac θ' <;> simp [h] }
    let S : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hS : ∀ u, S u = ∑ i, u i := fun u => by simp [S]
    let Q : (frac θ' → ℝ) →ₗ[ℝ] (Fin m → ℝ) × ℝ := (L.comp E).prod (S.comp E)
    have hker : LinearMap.ker Q ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      simp only [Module.finrank_prod, Module.finrank_self, Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hQ : L (E u) = 0 ∧ S (E u) = 0 := by
      simpa [Q, Prod.ext_iff] using LinearMap.mem_ker.1 hu
    have hE0 : E u ≠ 0 := fun h => hu0 (by
      ext ⟨i, hi⟩
      have := congrFun h i
      simpa [E, hi] using this)
    obtain ⟨t, ht1, ht2⟩ := exists_smaller h1 hE0 fun i hi => by simp [E, hi]
    refine Nat.find_min hP (h4 ▸ ht2) ⟨fun i => θ' i + t * E u i, ht1, ?_, ?_, rfl⟩
    · have : (fun i => θ' i + t * E u i) = θ' + t • E u := by ext i; simp
      rw [this, map_add, map_smul, hQ.1, smul_zero, add_zero, h2]
    · rw [sum_add_distrib, ← mul_sum, ← hS (E u), hQ.2, mul_zero, add_zero, h3]
  -- the ones, and the number of fractional orbitals that are kept
  set O := univ.filter fun i => θ' i = 1 with hO
  have hdis : Disjoint O (frac θ') := disjoint_left.2 fun i hi hi' => by
    have a1 : θ' i = 1 := by simpa [hO] using hi
    linarith [(mem_frac.1 hi').2]
  have hsum : ∑ i, θ' i = O.card + ∑ i ∈ frac θ', θ' i := by
    rw [← sum_subset (subset_univ (O ∪ frac θ')) fun i _ hi => ?_, sum_union hdis]
    · congr 1
      rw [sum_congr rfl fun i hi => (by simpa [hO] using hi : θ' i = 1)]; simp
    · simp only [mem_union, not_or, hO, mem_filter, mem_univ, true_and, mem_frac, not_and, not_lt]
        at hi
      by_contra h0
      have a1 := hi.2 (lt_of_le_of_ne (h1 i).1 (Ne.symm h0))
      exact hi.1 (le_antisymm (h1 i).2 a1)
  have s0 : 0 ≤ ∑ i ∈ frac θ', θ' i := sum_nonneg fun i _ => (h1 i).1
  have s1 : ∑ i ∈ frac θ', θ' i ≤ (frac θ').card := by
    simpa using sum_le_sum fun i (_ : i ∈ frac θ') => (h1 i).2
  rw [h3] at hsum
  have c1 : O.card ≤ n := by exact_mod_cast (by linarith : (O.card : ℝ) ≤ n)
  have c2 : n - O.card ≤ (frac θ').card := by
    have : (n : ℝ) ≤ O.card + (frac θ').card := by linarith
    have : n ≤ O.card + (frac θ').card := by exact_mod_cast this
    omega
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq c2
  refine ⟨θ', O ∪ K, h1, h2, h3, hle, ?_, fun i => ⟨fun h => ?_, fun h hi => ?_⟩⟩
  · rw [card_union_of_disjoint (hdis.mono_right hK), hKc]; omega
  · exact mem_union_left _ (by simp [hO, h])
  · rcases mem_union.1 hi with hi | hi
    · have : θ' i = 1 := by simpa [hO] using hi
      linarith
    · linarith [(mem_frac.1 (hK hi)).1]


end Occupation

end NextOrder.OneTheorem.Upper

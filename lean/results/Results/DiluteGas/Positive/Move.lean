import Results.DiluteGas.OneBody
import Results.DiluteGas.Background

/-! The extended potential is nowhere below the classical energy (helpers of package C18). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Positive

variable {N : ℕ}

/-- The pair sum is half of the sum over all ordered pairs, since `1/0 = 0`. -/
theorem two_mul_coul (x : Pos N) : 2 * coul x = ∑ a, ∑ b, 1 / ‖x a - x b‖ := by
  have h : ∀ a b : Fin N, 1 / ‖x a - x b‖
      = (if a < b then 1 / ‖x a - x b‖ else 0) + (if b < a then 1 / ‖x b - x a‖ else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · subst h; simp
    · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, norm_sub_rev]
  have e : coul x = ∑ a, ∑ b, if a < b then 1 / ‖x a - x b‖ else 0 := by
    simp only [coul, Finset.sum_filter]
  have e' : coul x = ∑ a, ∑ b, if b < a then 1 / ‖x b - x a‖ else 0 := by
    rw [e, Finset.sum_comm]
  calc 2 * coul x = coul x + coul x := two_mul _
    _ = _ := by
        conv_lhs => arg 1; rw [e]
        conv_lhs => arg 2; rw [e']
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h a b).symm

/-- The change of the repulsion when one particle moves. -/
theorem coul_update (x : Pos N) (i : Fin N) (y : E3) :
    coul (Function.update x i y) - coul x
      = ∑ j ∈ Finset.univ.erase i, (1 / ‖y - x j‖ - 1 / ‖x i - x j‖) := by
  have split : ∀ z : Pos N, 2 * coul z
      = 2 * (∑ j ∈ Finset.univ.erase i, 1 / ‖z i - z j‖)
        + ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, 1 / ‖z a - z b‖ := by
    intro z
    have hi := Finset.mem_univ i
    rw [two_mul_coul, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    have e : ∀ a ∈ Finset.univ.erase i, ∑ b, 1 / ‖z a - z b‖
        = 1 / ‖z i - z a‖ + ∑ b ∈ Finset.univ.erase i, 1 / ‖z a - z b‖ := by
      intro a _
      rw [← Finset.add_sum_erase _ _ hi, norm_sub_rev]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    simp only [sub_self, norm_zero, div_zero, zero_add]
    ring
  have hne : ∀ j ∈ Finset.univ.erase i, Function.update x i y j = x j := fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have h1 : ∑ j ∈ Finset.univ.erase i,
      1 / ‖Function.update x i y i - Function.update x i y j‖
      = ∑ j ∈ Finset.univ.erase i, 1 / ‖y - x j‖ :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_self, hne j hj]
  have h2 : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
      1 / ‖Function.update x i y a - Function.update x i y b‖
      = ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, 1 / ‖x a - x b‖ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [hne a ha, hne b hb]
  have hu := split (Function.update x i y)
  rw [h1, h2] at hu
  rw [Finset.sum_sub_distrib]
  linarith [split x]

/-- The change of `U_S` when one particle moves. -/
theorem jell_update (S : Set E3) (x : Pos N) (i : Fin N) (y : E3) :
    jell S (Function.update x i y) - jell S x
      = (∑ j ∈ Finset.univ.erase i, 1 / ‖y - x j‖ - bg S y)
        - (∑ j ∈ Finset.univ.erase i, 1 / ‖x i - x j‖ - bg S (x i)) := by
  have hbg : ∑ k, bg S (Function.update x i y k) - ∑ k, bg S (x k) = bg S y - bg S (x i) := by
    have hi := Finset.mem_univ i
    have e : ∑ k ∈ Finset.univ.erase i, bg S (Function.update x i y k)
        = ∑ k ∈ Finset.univ.erase i, bg S (x k) :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, Function.update_self, e]
    ring
  have hc := coul_update x i y
  rw [Finset.sum_sub_distrib] at hc
  simp only [jell]
  linarith

/-- The repulsion of point charges. -/
theorem rep_dirac {ι : Type} [Fintype ι] (p : ι → E3) (y : E3) :
    rep (fun j => Measure.dirac (p j)) y = ∑ j, ‖y - p j‖ₑ⁻¹ := by
  simp [rep]

/-- At a point different from the charges the repulsion is the finite sum `∑ 1/|y - p_j|`. -/
theorem rep_dirac_of_ne {ι : Type} [Fintype ι] (p : ι → E3) (y : E3) (h : ∀ j, y ≠ p j) :
    rep (fun j => Measure.dirac (p j)) y ≠ ⊤
      ∧ (rep (fun j => Measure.dirac (p j)) y).toReal = ∑ j, 1 / ‖y - p j‖ := by
  have hn : ∀ j, ‖y - p j‖ₑ⁻¹ ≠ ⊤ := fun j => by
    rw [ENNReal.inv_ne_top, eNorm_ne_zero]
    exact sub_ne_zero.2 (h j)
  rw [rep_dirac]
  refine ⟨ENNReal.sum_ne_top.2 fun j _ => hn j, ?_⟩
  rw [ENNReal.toReal_sum fun j _ => hn j]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_inv, toReal_eNorm, one_div]

/-- One particle can be moved into the closed ball without raising the energy. -/
theorem move_one {x : Pos N} (hx : Function.Injective x) (i : Fin N) :
    ∃ y : E3, ‖y‖ ≤ radius N 1 ∧ Function.Injective (Function.update x i y)
      ∧ jell (droplet N 1) (Function.update x i y) ≤ jell (droplet N 1) x := by
  have hN : 1 ≤ N := Fin.pos i
  have hR : Region (droplet N 1) N :=
    { meas := measurableSet_ball
      bdd := Metric.isBounded_ball
      vol := by
        have h : volume (droplet N 1) ≠ ⊤ := measure_ball_lt_top.ne
        have e := volume_droplet N one_pos
        rw [div_one, Measure.real] at e
        rw [← ENNReal.ofReal_toReal h, e, ENNReal.ofReal_natCast] }
  set p : {j : Fin N // j ≠ i} → E3 := fun j => x j with hp
  have hcard : Fintype.card {j : Fin N // j ≠ i} + 1 ≤ N := by
    have : Fintype.card {j : Fin N // j ≠ i} = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  obtain ⟨y, hy, hmin, -⟩ :=
    exists_isMinPt (μ := fun j => Measure.dirac (p j)) hR hcard
  have hsum : ∀ f : Fin N → ℝ, ∑ j ∈ Finset.univ.erase i, f j
      = ∑ j : {j : Fin N // j ≠ i}, f j := fun f =>
    Finset.sum_subtype _ (by simp) f
  have hxi : ∀ j : {j : Fin N // j ≠ i}, x i ≠ p j := fun j h => j.2 (hx h).symm
  have hyj : ∀ j : {j : Fin N // j ≠ i}, y ≠ p j := by
    intro j h
    refine hmin.1 ?_
    rw [rep_dirac, ENNReal.sum_eq_top]
    exact ⟨j, Finset.mem_univ j, by simp [h]⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · have hr : radius N 1 ≠ 0 := (radius_pos hN one_pos).ne'
    rw [droplet, closure_ball _ hr] at hy
    simpa using hy
  · intro a b h
    by_cases ha : a = i
    · by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at h
        exact absurd h (hyj ⟨b, hb⟩)
    · by_cases hb : b = i
      · rw [hb, Function.update_self, Function.update_of_ne ha] at h
        exact absurd h.symm (hyj ⟨a, ha⟩)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at h
        exact hx h
  · have h1 := rep_dirac_of_ne p y hyj
    have h2 := rep_dirac_of_ne p (x i) hxi
    have h := hmin.2 (x i) h2.1
    rw [h1.2, h2.2] at h
    have hu := jell_update (droplet N 1) x i y
    rw [hsum, hsum] at hu
    simp only [hp] at h
    linarith

/-- All particles can be moved into the closed ball without raising the energy. -/
theorem move_all {x : Pos N} (hx : Function.Injective x) (s : Finset (Fin N)) :
    ∃ z : Pos N, Function.Injective z ∧ jell (droplet N 1) z ≤ jell (droplet N 1) x
      ∧ ∀ i ∈ s, ‖z i‖ ≤ radius N 1 := by
  induction s using Finset.induction with
  | empty => exact ⟨x, hx, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨z, hz, hle, hs⟩ := ih
    obtain ⟨y, hy, hinj, h⟩ := move_one hz i
    refine ⟨Function.update z i y, hinj, h.trans hle, fun j hj => ?_⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self]; exact hy
    · rw [Function.update_of_ne hji]
      exact hs j ((Finset.mem_insert.1 hj).resolve_left hji)

/-- The classical energy is at most `U` at every configuration of distinct points. -/
theorem classicalEnergy_le_potential {x : Pos N} (hx : Function.Injective x) :
    classicalEnergy N ≤ potential N 1 x := by
  obtain ⟨z, hz, hle, hs⟩ := move_all hx Finset.univ
  have h : classicalEnergy N ≤ potential N 1 z :=
    (isGLB_classicalEnergy N).1 ⟨z, ⟨hz, fun i => hs i (Finset.mem_univ i)⟩, rfl⟩
  rw [potential_eq_jell] at h ⊢
  exact h.trans hle

end Results.DiluteGas.Positive

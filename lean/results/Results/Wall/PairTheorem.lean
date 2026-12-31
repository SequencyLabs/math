import Results.Wall.Defs
import Results.Wall.Fields
import Results.Wall.Stability
import Results.Wall.Near
import Results.Wall.Cells
import Results.Wall.LowBand
import Results.Wall.Minimax
import Results.Wall.Extract
import Results.Wall.Filters
import Results.Wall.Dense
import Results.Wall.Forms
import Results.Wall.Contradiction
import Results.Wall.Smear
import Results.Wall.Counts

/-! Package A61 "PairTheorem" of `notes/A/PLAN.md`: assembled from the packages it imports. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

theorem pair_operator (c : Cls) : ∃ (ρ C₀ : ℝ) (k : ℕ) (T : Fin k → Test ρ) (γ a : ℝ) (N₀ : ℕ),
    0 < C₀ ∧ 1 ≤ C₀ ∧ 0 < γ ∧ 0 < a ∧ ∀ (N : ℕ) (mol : Molecule), N₀ ≤ N → c.Mem N mol →
      ∃ (m : ℕ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ), (m : ℝ) ≤ C₀ * N ∧
        (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) ∧ (∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖) ∧
        IsWeight w ∧ PairBound T p w γ a N mol := by
  obtain ⟨X⟩ := exists_cellData c
  obtain ⟨σ, hσ⟩ := exists_smear (η := min (X.ρ / 16) (c.δ / 16))
    (lt_min (by have := X.ρ0; positivity) (by have := c.δ0; positivity))
    ((min_le_right _ _).trans (by have := c.δ1; linarith))
  have h1 : σ.η ≤ X.ρ / 16 := hσ ▸ min_le_left _ _
  have h2 : σ.η ≤ c.δ / 16 := hσ ▸ min_le_right _ _
  obtain ⟨T, hT⟩ := exists_dense X.ρ0
  by_contra hcon
  -- a situation for every `k`
  have main : ∀ k : ℕ, ∃ (q : E3) (hq : q ∈ X.qs) (S : Sit (X.par σ h1 h2 q hq)),
      S.γ = 1 / (k + 4 : ℕ) ∧ S.ξ ≤ 1 / (k + 4 : ℕ) ∧
        2 ≤ S.mean (cnt (X.par σ h1 h2 q hq).K) ∧
          ∀ α < k + 4, S.test (T α) ≤ 4 / (X.c₁ * (k + 4 : ℕ)) := by
    intro k
    by_contra hno
    refine hcon ⟨X.ρ, X.C₀, k + 4, fun α => T α, 1 / (k + 4 : ℕ), 1 / (k + 4 : ℕ),
      max X.N₁ ((k + 4) ^ 2), one_pos.trans_le X.C₀1, X.C₀1, by positivity, by positivity,
      fun N mol hN hmol => ?_⟩
    rcases extract X σ h1 h2 T (k := k + 4) (by omega) ((le_max_left _ _).trans hN)
      ((le_max_right _ _).trans hN) hmol with h | ⟨q, hq, S, h⟩
    · obtain ⟨m, p, w, a1, a2, a3, a4, a5⟩ := h
      exact ⟨m, p, w, a1, a2, a3, a4, a5⟩
    · exact absurd ⟨q, hq, S, h⟩ hno
  choose q hq S hγ hξ hK ht using main
  -- infinitely many of them have the same corner
  obtain ⟨⟨q₀, hq₀⟩, hinf⟩ := Finite.exists_infinite_fiber fun k => (⟨q k, hq k⟩ : X.qs)
  have hset : ({k | q k = q₀} : Set ℕ).Infinite := by
    have h := Set.infinite_coe_iff.1 hinf
    refine h.mono fun k hk => ?_
    exact congrArg Subtype.val hk
  obtain ⟨e, he, hq'⟩ : ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ j, q (e j) = q₀ :=
    ⟨Nat.nth (fun k => q k = q₀), Nat.nth_strictMono hset, fun j => Nat.nth_mem_of_infinite hset j⟩
  have key : ∀ j, ∃ S' : Sit (X.par σ h1 h2 q₀ hq₀), S'.γ = 1 / (e j + 4 : ℕ) ∧
      S'.ξ ≤ 1 / (e j + 4 : ℕ) ∧ 2 ≤ S'.mean (cnt (X.par σ h1 h2 q₀ hq₀).K) ∧
        ∀ α < e j + 4, S'.test (T α) ≤ 4 / (X.c₁ * (e j + 4 : ℕ)) := by
    intro j
    obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = S (e j) := ⟨_, rfl⟩
    have a1 := hγ (e j)
    have a2 := hξ (e j)
    have a3 := hK (e j)
    have a4 := ht (e j)
    rw [← hS₁] at a1 a2 a3 a4
    clear hS₁
    have hj := hq' j
    generalize hq (e j) = hqj at S₁ a1 a2 a3 a4
    generalize q (e j) = qj at hqj S₁ a1 a2 a3 a4 hj
    subst hj
    exact ⟨S₁, a1, a2, a3, a4⟩
  choose S' b1 b2 b3 b4 using key
  have lim : Tendsto (fun j => 1 / ((e j + 4 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun j => e j + 4) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_right _ 4) he.tendsto_atTop
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
  refine no_seq (T := T) S' (by simpa only [b1] using lim)
    (squeeze_zero (fun j => (S' j).ξ0) b2 lim) b3 hT fun α ε hε => ?_
  have lim2 : Tendsto (fun j => 4 / (X.c₁ * ((e j + 4 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := lim.const_mul (4 / X.c₁)
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    rw [div_mul_div_comm, mul_one]
  filter_upwards [lim2.eventually_le_const hε, eventually_gt_atTop α] with j c1 c2
  exact (b4 j α (by have := he.id_le j; simp only [id] at this; omega)).trans c1

end Results.Wall

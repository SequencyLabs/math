/-
The first state: almost optimal, with many fractional occupation numbers.
-/
module

public import Determinant.Few.Scale
public import Determinant.Join
public import Determinant.Source
public import Determinant.StartState.Mean
public import Determinant.StartState.Numbers
public import Determinant.State
public import Determinant.Tolerance

/-!
# The first state

The mean of two almost optimal states with the densities `(1 ± a) ρ`, `a = N^(-1/3)`, has the
density `ρ`, almost the semiclassical energy, and `∑ lam i (1 - lam i) ≥ a N / 2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- An almost optimal field for the density `c ρ`, with Gram form at most one. -/
theorem exists_field_mul {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∀ t : ℝ, 0 < t → t < 1 → ∀ c : ℝ, 0 ≤ c → ∃ (n : ℕ) (Y : Rd d → Vec n), Measurable Y ∧
        MemLp Y 2 volume ∧ (∀ x, ‖Y x‖ ^ 2 = c * ρ x) ∧
        (∀ a : Vec n, ∫ x, ⟪a, Y x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2) ∧
        energy Y ≤ ENNReal.ofReal ((1 - t) ^ (-(2 : ℝ) / d) * (c ^ (1 + (2 : ℝ) / d) * B 1 ρ) +
          C * (c * ∑ j, ∫ x, G j x ^ 2)) := by
  obtain ⟨C, hC, h⟩ := source hd
  refine ⟨C, hC, fun ρ G hρm hρ t ht ht1 c hc => ?_⟩
  have hρc := admissible_const_mul hρ hc
  obtain ⟨n, Y, lam, hY, hYn, hYg, hlam, hE⟩ := h (1 - t) (by linarith) (by linarith) _ _
    (hρm.const_mul c) hρc t ht
  have hYL := memLp_of_norm_eq_sqrt hρc.sqrt_memLp hY hYn
  refine ⟨n, Y, hY, hYL, fun x => by rw [hYn, Real.sq_sqrt (hρc.nonneg x)], fun a => ?_, ?_⟩
  · have h1 := quadratic_le_of_diagonal hYL hYg (η := 1) (fun i => by linarith [(hlam i).2]) a
    rwa [one_mul] at h1
  · rwa [B_const_mul 1 hρ.nonneg hc, sum_integral_sq_const_mul G hc] at hE

/-- **The first state.** -/
theorem exists_start_state {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ), 3 ≤ N → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Measurable ρ → Admissible ρ G →
      ∫ x, ρ x = N → ∃ (n : ℕ) (W : Rd d → Vec n) (lam : Fin n → ℝ), IsState ρ W lam ∧
        energy W ≤ ENNReal.ofReal (B 1 ρ +
          C * ((∑ j, ∫ x, G j x ^ 2) + (N : ℝ) ^ (-(2 : ℝ) / 3) * B 1 ρ)) ∧
        (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ ∑ i, lam i * (1 - lam i) := by
  obtain ⟨C, hC, hfield⟩ := exists_field_mul hd
  refine ⟨C + 4, by linarith, fun N hN ρ G hρm hρ hmass => ?_⟩
  obtain ⟨a, ha0, ha1, ha2, ha3, ha4⟩ := cbrt_facts hN
  obtain ⟨n, Y₁, hY₁, hL₁, hn₁, hG₁, hE₁⟩ := hfield ρ G hρm hρ (a ^ 2) (by positivity)
    (by linarith) (1 + a) (by linarith)
  obtain ⟨m, Y₂, hY₂, hL₂, hn₂, hG₂, hE₂⟩ := hfield ρ G hρm hρ (a ^ 2) (by positivity)
    (by linarith) (1 - a) (by linarith)
  have hnorm (x : Rd d) : ‖meanF Y₁ Y₂ x‖ = √(ρ x) := by
    refine ((Real.sqrt_eq_iff_eq_sq (hρ.nonneg x) (norm_nonneg _)).2 ?_).symm
    rw [norm_meanF_sq, hn₁, hn₂]
    ring
  obtain ⟨O, lam, hstate, hEO, -, hslack, -⟩ := exists_rotation_isState (measurable_meanF hY₁ hY₂)
    (memLp_meanF hL₁ hL₂) hnorm (gram_meanF hL₁ hL₂ hG₁ hG₂)
  refine ⟨n + m, _, lam, hstate, ?_, ?_⟩
  · -- the energy
    rw [hEO, energy_meanF hL₁ hL₂, ← ha3]
    have hb := B_nonneg 1 hρ.nonneg
    have hp := sum_integral_sq_nonneg G
    set b := B 1 ρ
    set P := ∑ j, ∫ x, G j x ^ 2
    set T := (1 - a ^ 2) ^ (-(2 : ℝ) / d)
    set p : ℝ := 1 + (2 : ℝ) / d with hpdef
    have hT0 : 0 ≤ T := Real.rpow_nonneg (by linarith) _
    have hT : T ≤ 1 + 2 * a ^ 2 := one_sub_rpow_neg_le hd (sq_nonneg a) ha2
    have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hp2 : (2 : ℝ) / d ≤ 1 := (div_le_one (by linarith)).2 hd0
    have hp0 : 0 ≤ (2 : ℝ) / d := by positivity
    have hsum := one_add_rpow_add_one_sub_rpow_le ha0.le ha1.le (p := p) (by linarith)
      (by linarith)
    have hc₁ : 0 ≤ (1 + a) ^ p := Real.rpow_nonneg (by linarith) _
    have hc₂ : 0 ≤ (1 - a) ^ p := Real.rpow_nonneg (by linarith) _
    have ha' : 0 ≤ 1 - a := by linarith
    calc _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (T * ((1 + a) ^ p * b) + C * ((1 + a) * P)) +
          ENNReal.ofReal (T * ((1 - a) ^ p * b) + C * ((1 - a) * P))) := by gcongr
      _ = ENNReal.ofReal (T * (((1 + a) ^ p + (1 - a) ^ p) / 2) * b + C * P) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : T * (((1 + a) ^ p + (1 - a) ^ p) / 2) ≤ 1 + 4 * a ^ 2 := by
            calc _ ≤ (1 + 2 * a ^ 2) * (1 + a ^ 2) := by
                  gcongr
                  linarith
              _ ≤ _ := by nlinarith [sq_nonneg a]
          have h2 := mul_le_mul_of_nonneg_right h1 hb
          have h3 : 0 ≤ C * (a ^ 2 * b) := by positivity
          linarith
  · -- the slack
    rw [← hslack, ← ha4]
    refine le_trans (le_of_eq ?_) (le_slackMass_meanF hL₁ hL₂ hG₁ hG₂)
    simp_rw [hn₁, hn₂, integral_const_mul, hmass]
    ring

end Determinant

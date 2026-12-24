module

public import NextOrder.Fourth.DefsRods

/-!
# A potential that is constant away from a point

`local_pot`: near a point `q` the potential `W` may be replaced by a potential `W'` which is equal
to `W` on the ball `|x-q| ≤ 2r` and differs from the constant `W(q)` by at most `cr` everywhere,
`W' = W(q) + θ((x-q)/r)(W - W(q))`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Fourth.R5

variable {d : ℕ}

/-- Products of functions in bounded sets of `C_b^∞`. -/
theorem CbB_mul {B B' : ℕ → ℝ} {F G : Pos d → ℝ} (hF : CbB 1 B F) (hG : CbB 1 B' G) :
    CbB 1 (fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i * B' (n - i))
      fun x => F x * G x := by
  refine ⟨hF.smooth.mul hG.smooth, fun n x => ?_⟩
  rw [one_pow, one_mul]
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hF.smooth hG.smooth x
    (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hF.norm_iteratedFDeriv_le i x
  have h2 := hG.norm_iteratedFDeriv_le (n - i) x
  have h3 := hF.nonneg zero_le_one i
  gcongr

/-- A smooth function with compact support is in a bounded set of `C_b^∞`. -/
theorem exists_CbB_of_hasCompactSupport {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) : ∃ B : ℕ → ℝ, CbB 1 B F := by
  have h : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C := fun n =>
    (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose B hB using h
  exact ⟨B, hF, fun n x => by simpa using hB n x⟩

/-- F1.  A potential that is equal to `W` near `q` and close to the constant `W(q)` everywhere. -/
theorem local_pot (B : ℕ → ℝ) : ∃ c, 0 ≤ c ∧ ∀ r, 0 < r → r ≤ 1 → ∃ B' : ℕ → ℝ,
    ∀ W : Pos d → ℝ, CbB 1 B W → ∀ q, ∃ W' : Pos d → ℝ, CbB 1 B' W' ∧
      (∀ x, ‖x - q‖ ≤ 2 * r → W' x = W x) ∧ ∀ x, |W' x - W q| ≤ c * r := by
  let θ : ContDiffBump (0 : Pos d) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨Bθ, hθ⟩ := exists_CbB_of_hasCompactSupport (F := θ) θ.contDiff θ.hasCompactSupport
  refine ⟨3 * |B 1|, by positivity, fun r hr _ => ?_⟩
  refine ⟨fun n => (if n = 0 then |B 0| else 0) + ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * ((1 * r⁻¹) ^ i * Bθ i) * (B (n - i) + if n - i = 0 then |B 0| else 0),
    fun W hW q => ?_⟩
  have hWq : |W q| ≤ |B 0| := (hW.abs_le q).trans (le_abs_self _)
  have h1 : CbB 1 (fun n => (1 * r⁻¹) ^ n * Bθ n) fun x => θ (r⁻¹ • (x + -q)) :=
    (hθ.dil' zero_le_one (inv_pos.2 hr).le).comp_add (-q)
  have h2 : CbB 1 (fun n => B n + if n = 0 then |B 0| else 0) fun x => W x - W q :=
    (hW.sub_const zero_le_one (W q)).mono fun n => by gcongr; split_ifs <;> [exact hWq; rfl]
  have h3 : CbB 1 (fun n => if n = 0 then |B 0| else 0) fun _ : Pos d => W q :=
    (CbB.const 1 (W q)).mono fun n => by split_ifs <;> [exact hWq; rfl]
  refine ⟨fun x => W q + θ (r⁻¹ • (x + -q)) * (W x - W q),
    h3.add zero_le_one (CbB_mul h1 h2), fun x hx => ?_, fun x => ?_⟩
  · have : θ (r⁻¹ • (x + -q)) = 1 := θ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, ← sub_eq_add_neg, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr, inv_mul_le_iff₀ hr, mul_comm]
      exact hx)
    simp only [this]; ring
  · simp only
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg θ.nonneg]
    by_cases hx : ‖x - q‖ ≤ 3 * r
    · calc _ ≤ 1 * (|B 1| * (3 * r)) := by
            gcongr
            · exact θ.le_one
            · exact (hW.norm_sub_le x q).trans (by gcongr; exact le_abs_self _)
        _ = _ := by ring
    · have : θ (r⁻¹ • (x + -q)) = 0 := θ.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, ← sub_eq_add_neg, norm_inv, Real.norm_eq_abs,
          abs_of_pos hr, le_inv_mul_iff₀ hr, mul_comm]
        exact (not_le.1 hx).le)
      rw [this, zero_mul]
      positivity

end NextOrder.Fourth.R5

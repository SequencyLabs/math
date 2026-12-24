module

public import NextOrder.Fourth.DefsRods

/-!
# Radial cut-offs in momentum (package R1)

`exists_cut_radial`: for every `B ≥ 0` there is a pair of cut-offs `C : Cut d B` that are functions
of `|p|`.  With `x = |p|² - (B+4)` and a smooth step function `σ` (`Real.smoothTransition`: `0` on
`(-∞,0]`, `1` on `[1,∞)`): `m = (B+4) + x (1-σ(x))` and `χ = 1 - σ(x-1)`.  Then
`|p|² - m = x σ(x)`, and this is at least `σ(x-1)²`, because `σ(x-1) = 0` for `x ≤ 1` and
`x σ(x) = x ≥ 1` for `x ≥ 1`.  Both functions are written with the cut-offs `ψ_0` of
`Assembly/Cutoffs.lean`.
-/

set_option autoImplicit false

@[expose] public section

open Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

/-- `ψ_0` for the radius `√(c+1)` is `σ(|p|²-c)`. -/
theorem R1.psiCut_sqrt {c : ℝ} (hc : 0 ≤ c) (p : Pos d) :
    Asm.psiCut √(c + 1) 0 p = Real.smoothTransition (‖p‖ ^ 2 - c) := by
  rw [Asm.psiCut, Real.sq_sqrt (by linarith)]
  congr 1
  push_cast
  ring

/-- The derivatives of `f + c` are bounded, if `f` is smooth with compact support. -/
theorem R1.exists_bound_add_const {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (c : ℝ) (n : ℕ) :
    ∃ C, ∀ p, ‖iteratedFDeriv ℝ n (fun p => f p + c) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := n)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv n)
  refine ⟨C + |c|, fun p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p => f p + c) p =
      iteratedFDeriv ℝ n f p + iteratedFDeriv ℝ n (fun _ => c) p :=
    iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      contDiff_const.contDiffAt
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (hC p) ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
    exact abs_nonneg c

/-- `σ(x-1)² ≤ x σ(x)`. -/
theorem R1.sq_step_le (x : ℝ) :
    Real.smoothTransition (x - 1) ^ 2 ≤ x * Real.smoothTransition x := by
  rcases le_total x 1 with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases le_total x 0 with h0 | h0
    · rw [Real.smoothTransition.zero_of_nonpos h0]; simp
    · simpa using mul_nonneg h0 (Real.smoothTransition.nonneg x)
  · rw [Real.smoothTransition.one_of_one_le hx, mul_one]
    exact (pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans hx

/-- Cut-offs that are functions of `|p|`. -/
theorem exists_cut_radial (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C : Cut d B, IsRad C := by
  have hK : √(B + 4) ^ 2 = B + 4 := Real.sq_sqrt (by linarith)
  have hsq : ∀ {p : Pos d}, ‖p‖ ≤ √(B + 4) → ‖p‖ ^ 2 ≤ B + 4 := fun hp => by
    rw [← hK]; gcongr
  have hsq' : ∀ {p : Pos d}, √(B + 4) ≤ ‖p‖ → B + 4 ≤ ‖p‖ ^ 2 := fun hp => by
    rw [← hK]; gcongr
  have e0 : ∀ p : Pos d, Asm.psiCut √(B + 4 + 1) 0 p = Real.smoothTransition (‖p‖ ^ 2 - (B + 4)) :=
    R1.psiCut_sqrt (by linarith)
  have e1 : ∀ p : Pos d, Asm.psiCut √(B + 5 + 1) 0 p =
      Real.smoothTransition (‖p‖ ^ 2 - (B + 4) - 1) := fun p => by
    rw [R1.psiCut_sqrt (by linarith)]; congr 1; ring
  -- the function `m - K²` has compact support
  set n : Pos d → ℝ := fun p => (‖p‖ ^ 2 - (B + 4)) * (1 - Asm.psiCut √(B + 4 + 1) 0 p) with hn
  have hns : ContDiff ℝ ∞ n := ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (Asm.contDiff_one_sub_psiCut _ 0)
  have hnc : HasCompactSupport n := (Asm.hasCompactSupport_one_sub_psiCut _ 0).mul_left
  have hsub : ∀ p, n p + (B + 4) = ‖p‖ ^ 2 - (‖p‖ ^ 2 - (B + 4)) *
      Real.smoothTransition (‖p‖ ^ 2 - (B + 4)) := fun p => by
    simp only [hn, e0]; ring
  refine ⟨{
    m := fun p => n p + (B + 4)
    χ := fun p => 1 - Asm.psiCut √(B + 5 + 1) 0 p
    K := √(B + 4)
    c₀ := 1
    c₀_pos := one_pos
    K_pos := Real.sqrt_pos.2 (by linarith)
    gap := hK.ge
    m_smooth := hns.add contDiff_const
    m_bounded := R1.exists_bound_add_const hns hnc _
    m_eq := fun p hp => by
      rw [hsub, Real.smoothTransition.zero_of_nonpos (by linarith [hsq hp]), mul_zero, sub_zero]
    m_ge := fun p hp => by
      rw [hK]
      have h3 : 0 ≤ n p := mul_nonneg (by linarith [hsq' hp])
        (by linarith [Asm.psiCut_le_one √(B + 4 + 1) 0 p])
      linarith
    χ_smooth := Asm.contDiff_one_sub_psiCut _ 0
    χ_compact := Asm.hasCompactSupport_one_sub_psiCut _ 0
    χ_mem := fun p => ⟨by linarith [Asm.psiCut_le_one √(B + 5 + 1) 0 p],
      by linarith [Asm.psiCut_nonneg √(B + 5 + 1) 0 p]⟩
    χ_eq := fun p hp => by
      rw [e1, Real.smoothTransition.zero_of_nonpos (by linarith [hsq hp]), sub_zero]
    absorb := fun p => by
      rw [hsub, e1, sub_sub_cancel, one_mul]
      linarith [R1.sq_step_le (‖p‖ ^ 2 - (B + 4))] }, fun p q hpq => ?_⟩
  constructor
  · change n p + (B + 4) = n q + (B + 4)
    rw [hsub, hsub, hpq]
  · change 1 - Asm.psiCut √(B + 5 + 1) 0 p = 1 - Asm.psiCut √(B + 5 + 1) 0 q
    rw [e1, e1, hpq]

end NextOrder.Fourth.Rods

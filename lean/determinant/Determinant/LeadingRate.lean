/-
The rate in the leading order for slowly varying densities, from the sharp bound.
-/
module

public import Determinant.Leading
public import Determinant.Sharp

/-!
# The leading order with a rate, for `d ≥ 3`

`Determinant/Leading.lean` derives these two statements from the hypothesis `SharpBoundThree d`.
Here the hypothesis is removed with `sharpHeadline`.

* `abs_slaterInf_sub_le`: `|T_S(ρ) - B q ρ| ≤ C ∫ |∇√ρ|²` with `C` depending on `d` only.
* `leadingOrder_rate`: for `ρ_λ(x) = ρ(λ^(-1/d) x)` the difference `T_S(ρ_λ) / λ - B q ρ` is at
  most `C λ^(-2/d) ∫ |∇√ρ|²` in absolute value, with `C` depending on `d` only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-- **Two-sided bound** for `d ≥ 3`: the least kinetic energy of Slater determinants with density
`ρ` differs from `B q ρ` by at most `C ∫ |∇√ρ|²`, with `C` depending on `d` only. -/
theorem abs_slaterInf_sub_le (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
      ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G → ∫ x, ρ x = N →
        |(slaterInf q N ρ).toReal - B q ρ| ≤ C * ∑ j, ∫ x, G j x ^ 2 :=
  abs_sub_le_of_sharpBoundThree (sharpHeadline.2 d hd) hd

/-- **Leading order with a rate.**  Let `d ≥ 3`.  There is `C`, depending on `d` only, such that for
all `q ≥ 1`, all admissible densities `ρ` with `∫ ρ > 0` and all real `λ > 0` with `λ ∫ ρ = N` an
integer the least kinetic energy of Slater determinants with density `x ↦ ρ(λ^(-1/d) x)` is finite
and, divided by `λ`, differs from `B q ρ` by at most `C λ^(-2/d) ∫ |∇√ρ|²`. -/
theorem leadingOrder_rate (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ (ρ : Rd d → ℝ) (G : Fin d → Rd d → ℝ), Admissible ρ G →
      0 < ∫ x, ρ x → ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, lam * ∫ x, ρ x = N →
        slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x)) ≠ ⊤ ∧
        |(slaterInf q N (fun x => ρ (lam ^ (-(1 : ℝ) / d) • x))).toReal / lam - B q ρ| ≤
          C * (lam ^ (-(2 : ℝ) / d) * ∑ j, ∫ x, G j x ^ 2) := by
  have hd1 : 1 ≤ d := by lia
  obtain ⟨C, hC⟩ := abs_slaterInf_sub_le hd
  refine ⟨C, fun q hq ρ G h hρ lam hl N hN => ⟨slaterInf_dilate_ne_top hd1 hq h hρ hl hN, ?_⟩⟩
  obtain ⟨hN1, hm⟩ := mass_dilate hd1 hl hρ hN
  have h1 := hC q hq N hN1 _ _ (admissible_dilate h hl) hm
  rw [B_dilate hd1 q ρ hl, sum_integral_sq_dilate hd1 G hl] at h1
  have h2 (t : ℝ) : t / lam - B q ρ = (t - lam * B q ρ) / lam := by
    have := hl.ne'
    field_simp
  rw [h2, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  refine h1.trans (le_of_eq ?_)
  ring

end Determinant

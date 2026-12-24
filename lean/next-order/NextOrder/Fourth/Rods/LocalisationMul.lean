module

public import NextOrder.Fourth.DefsRods

/-!
# Low energy means low momentum, uniformly for the potentials `aW` (node D1, package R1)

* `R1.localisation_of_bound`: `‖ψ_0(hD) Θ(H)‖ ≤ ℓ h²` for `H = m(hD) - U` and **every** `h > 0`,
  with one constant for all `C²` potentials `0 ≤ U ≤ B + 1/2` with `|D^n U| ≤ M`, `n ≤ 2`;
* `R1.exists_mul_bounds`: the potentials `aW`, `|a-1| ≤ a₀`, have these properties;
* `localisation_mul`: the two statements together.

The proof is the one of `Asm.localisation_of_pots`; the commutator bound
`Asm.exists_commutator_psiCut_of_bound` is uniform in the potential.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

/-- `‖ψ_0(hD) Θ(H)‖ ≤ ℓ h²`, uniformly in the potential. -/
theorem R1.localisation_of_bound {B : ℝ} (hB : 0 ≤ B) (C : Cut d B) (M : ℝ) : ∃ ℓ, 0 ≤ ℓ ∧
    ∀ U : Pos d → ℝ, ContDiff ℝ 2 U → (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ M) →
    (∀ x, 0 ≤ U x) → (∀ x, U x ≤ B + 1 / 2) → ∀ h, 0 < h →
      ‖opP h (Asm.psiCut C.K 0) *
        fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U)‖ ≤ ℓ * h ^ 2 := by
  obtain ⟨A, hA, hcom⟩ := Asm.exists_commutator_psiCut_of_bound d C.K M 2
  refine ⟨4 * (4 * A ^ 2 + A), by positivity, fun U hU hUb hU0 hu h hh => ?_⟩
  set G := fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m U) with hGdef
  have hG1 : ‖G‖ ≤ 1 := Asm.norm_fcal_thetaCut_le h _
  have hgap : ∀ {j : ℕ}, j ≤ 2 → 1 / 4 * ‖opP h (Asm.psiCut C.K j) * G‖ ≤
      ‖(opX U * opP h (Asm.psiCut C.K j) - opP h (Asm.psiCut C.K j) * opX U) * G‖ := fun hj =>
    Asm.norm_psiCut_mul_thetaCut_le C hB hU.continuous hU0 hu hh hj
  have hc := hcom U hU hUb h hh
  -- `j = 2`
  have h2 : ‖opP h (Asm.psiCut C.K 2) * G‖ ≤ 4 * A * h := by
    have h3 := (hgap le_rfl).trans ((norm_mul_le _ _).trans
      (mul_le_mul (hc 2 le_rfl).1 hG1 (norm_nonneg _) (by positivity)))
    linarith
  -- `j = 1`
  have h1 : ‖opP h (Asm.psiCut C.K 1) * G‖ ≤ 4 * (4 * A ^ 2 + A) * h ^ 2 := by
    set D := opX U * opP h (Asm.psiCut C.K 1) - opP h (Asm.psiCut C.K 1) * opX U with hD
    have e1 : D * (opP h fun p : Pos d => 1 - Asm.psiCut C.K 2 p) =
        -(opP h (Asm.psiCut C.K 1) * opX U * (opP h fun p : Pos d => 1 - Asm.psiCut C.K 2 p)) := by
      rw [hD, sub_mul, mul_assoc (opX U), Asm.opP_psiCut_mul_one_sub_succ, mul_zero, zero_sub]
    have e2 : D * G = D * (opP h (Asm.psiCut C.K 2) * G) +
        D * (opP h fun p : Pos d => 1 - Asm.psiCut C.K 2 p) * G := by
      rw [Asm.opP_one_sub_psiCut, ← mul_assoc, ← add_mul, ← mul_add, add_sub_cancel, mul_one]
    have h3 : ‖D * (opP h (Asm.psiCut C.K 2) * G)‖ ≤ A * h * (4 * A * h) :=
      (norm_mul_le _ _).trans (mul_le_mul (hc 1 (by norm_num)).1 h2 (norm_nonneg _)
        (by positivity))
    have h4 : ‖D * (opP h fun p : Pos d => 1 - Asm.psiCut C.K 2 p) * G‖ ≤ A * h ^ 2 * 1 := by
      rw [e1]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hG1 (norm_nonneg _) (by positivity))
      rw [norm_neg]
      exact (hc 1 (by norm_num)).2.1
    have h5 := hgap (j := 1) (by norm_num)
    rw [← hD, e2] at h5
    have h6 := h5.trans ((norm_add_le _ _).trans (add_le_add h3 h4))
    nlinarith
  -- `j = 0`
  rw [← Asm.opP_psiCut_mul_succ, mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (Asm.norm_opP_psiCut_le h C.K 0)
    (norm_nonneg _)).trans ?_)
  rw [one_mul]
  exact h1

/-- The potentials `aW` with `|a-1| ≤ a₀` lie between `0` and `B + 1/2`, and their derivatives up
to the order `2` have a common bound. -/
theorem R1.exists_mul_bounds {Λ B : ℝ} {W : Pos d → ℝ} (hW : Adm (.periodic Λ) W)
    (hB : ∀ x, W x + 1 ≤ B) : ∃ M a₀ : ℝ, 0 < a₀ ∧ ∀ a, |a - 1| ≤ a₀ → 0 ≤ a ∧
      ContDiff ℝ 2 (fun x => a * W x) ∧
      (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (fun x => a * W x) x‖ ≤ M) ∧
      (∀ x, 0 ≤ a * W x) ∧ ∀ x, a * W x ≤ B + 1 / 2 := by
  choose c hc using exists_bound_iteratedFDeriv hW.proper hW.smooth hW.invariant
  have hc0 : ∀ n, 0 ≤ c n := fun n => (norm_nonneg _).trans (hc n 0)
  have hB1 : 1 < B := by linarith [hW.pos 0, hB 0]
  have hS : ContDiff ℝ 2 W := contDiff_infty.1 hW.smooth 2
  refine ⟨2 * (c 0 + c 1 + c 2), 1 / B, by positivity, fun a ha => ?_⟩
  have hb1 : 1 / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB1.le
  have ha' := abs_le.1 ha
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a ≤ 2 := by linarith
  refine ⟨ha0, contDiff_const.mul hS, fun n hn x => ?_, fun x => mul_nonneg ha0 (hW.pos x).le,
    fun x => ?_⟩
  · have h1 : iteratedFDeriv ℝ n (fun x => a * W x) x = a • iteratedFDeriv ℝ n W x :=
      iteratedFDeriv_const_smul_apply' (a := a) (hS.of_le (by exact_mod_cast hn)).contDiffAt
    rw [h1, norm_smul, Real.norm_of_nonneg ha0]
    refine mul_le_mul ha2 ((hc n x).trans ?_) (norm_nonneg _) zero_le_two
    interval_cases n <;> linarith [hc0 0, hc0 1, hc0 2]
  · have h1 : (a - 1) * W x ≤ 1 / B * B :=
      mul_le_mul ha'.2 (by linarith [hB x]) (hW.pos x).le (by positivity)
    rw [one_div_mul_cancel (by linarith)] at h1
    linarith [hB x]

/-- **D1.**  Localisation in momentum, uniform for the potentials `aW`:
`‖ψ_0(hD) Θ(H_a)‖ ≤ ℓ h²`, `H_a = m(hD) - aW`. -/
theorem localisation_mul {Λ B : ℝ} {W : Pos d → ℝ} (hW : Adm (.periodic Λ) W)
    (hB : ∀ x, W x + 1 ≤ B) (C : Cut d B) : ∃ ℓ h₀ a₀ : ℝ, 0 ≤ ℓ ∧ 0 < h₀ ∧ 0 < a₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ a, |a - 1| ≤ a₀ → ‖opP h (Asm.psiCut C.K 0) *
      fcal (fun ε => Asm.thetaCut (h * ε)) (hamh h C.m fun x => a * W x)‖ ≤ ℓ * h ^ 2 := by
  obtain ⟨M, a₀, ha₀, H⟩ := R1.exists_mul_bounds hW hB
  obtain ⟨ℓ, hℓ, h1⟩ := R1.localisation_of_bound (by linarith [hW.pos 0, hB 0]) C M
  refine ⟨ℓ, 1, a₀, hℓ, one_pos, ha₀, fun h hh _ a ha => ?_⟩
  obtain ⟨-, h2, h3, h4, h5⟩ := H a ha
  exact h1 _ h2 h3 h4 h5 h hh

end NextOrder.Fourth.Rods

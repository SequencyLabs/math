module

public import NextOrder.Stub.A1
public import NextOrder.Stub.A2
public import NextOrder.Stub.C1
public import NextOrder.Stub.O1

/-!
# Low energy means low momentum (node A10)

`C : Cut d B` is a pair of cut-offs in momentum, `U = W + hV` with `0 < v₀ ≤ W ≤ B`, and
`H = m(hD) - U(x)`.  The operator `ψ_j(hD)` is a cut-off to momenta outside the well
(`|p|² ≥ K² - j - 1`), and `Θ(H)` is a cut-off to energies `≤ 1/4`.

* `Asm.localisation_of_pots`: `‖ψ_j(hD) Θ(H)‖ ≤ ℓ h²` for `j = 0, 1` and small `h`;
* `Asm.localisation`: the same statement for smooth periodic `W`, `V`.

**Proof.**  Let `U ≤ u = B + 1/2` and `b = B + 1`.  On the range of `ψ_j(hD)`, `j ≤ 2`, the operator
`H + b` is at least `B + 1 - u + b = b + 1/2`.  On the range of `Θ(H)` it is at most `b + 1/4`.  So
`¼ ‖ψ_j Θ‖ ≤ ‖[U,ψ_j] Θ‖` (`Asm.norm_mul_le_of_gap`).  For `j = 2` the right side is `O(h)`, because
the commutator is `O(h)`.  For `j = 1` insert `1 = ψ_2 + (1-ψ_2)`: the first part is `O(h)·O(h)`,
and the second part is `O(h²)`, since `[U,ψ_1](1-ψ_2) = -ψ_1U(1-ψ_2)`.  Finally `ψ_0 = ψ_0ψ_1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

namespace Asm

/-! ## The potential `W + hV` for small `h` -/

/-- For small `h` the potential `U = W + hV` satisfies `0 ≤ U ≤ B + 1/2`. -/
theorem exists_potential_bounds {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x, 0 ≤ W x + h * V x ∧
      W x + h * V x ≤ B + 1 / 2 := by
  obtain ⟨M, hM⟩ := hP.V_bdd 0
  have hM' : ∀ x, |V x| ≤ M := fun x => by simpa using hM x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have h0 := hP.v₀_pos
  have hm : 0 < min v₀ (1 / 2) := lt_min h0 (by norm_num)
  refine ⟨min 1 (min v₀ (1 / 2) / (M + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    fun h hh hle x => ?_⟩
  have h1 : h * (M + 1) ≤ min v₀ (1 / 2) :=
    (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  have h2 : |h * V x| ≤ min v₀ (1 / 2) := by
    rw [abs_mul, abs_of_pos hh]
    refine le_trans ?_ h1
    gcongr
    linarith [hM' x]
  have h3 := abs_le.1 (h2.trans (min_le_left _ _))
  have h4 := abs_le.1 (h2.trans (min_le_right _ _))
  exact ⟨by linarith [hP.lower x], by linarith [hP.upper x]⟩

/-! ## The cut-off in energy -/

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On the range of `Θ(H)` the operator `H + b` acts like an operator `w` with `‖w‖ ≤ b + 1/4`, if
`H + b ≥ 0`.  Here `H = hA`. -/
theorem exists_mul_thetaCut {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {h b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ e ∈ spectrum ℝ A, 0 ≤ h * e + b) : ∃ w : E →L[ℂ] E, ‖w‖ ≤ b + 1 / 4 ∧
      ((h : ℂ) • A + (b : ℂ) • 1) * fcal (fun ε => thetaCut (h * ε)) A =
        fcal (fun ε => thetaCut (h * ε)) A * w := by
  have hc : Continuous fun ε : ℝ => thetaCut (h * ε) :=
    continuous_thetaCut.comp (continuous_const.mul continuous_id)
  have hc1 : Continuous fun ε : ℝ => h * ε + b := by fun_prop
  have hc2 : Continuous fun ε : ℝ => max (min (h * ε + b) (b + 1 / 4)) 0 := by fun_prop
  refine ⟨fcal (fun ε => max (min (h * ε + b) (b + 1 / 4)) 0) A, ?_, ?_⟩
  · refine norm_fcal_le (by linarith) (fun x => ?_) A
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) (by linarith)
  · have h1 : (h : ℂ) • A + (b : ℂ) • 1 = fcal (fun ε => h * ε + b) A := by
      rw [fcal_add (f := fun ε => h * ε) (by fun_prop) continuous_const, fcal_const b hA]
      congr 1
      ext1 u
      rw [fcal_const_mul_apply (f := fun x => x) continuous_id h hA, fcal_id hA]
      rfl
    rw [h1, ← fcal_mul hc1 hc, ← fcal_mul hc hc2]
    refine fcal_congr_on fun e he => ?_
    rcases le_total (1 / 4) (h * e) with h2 | h2
    · rw [thetaCut_eq_zero h2, mul_zero, zero_mul]
    · rw [min_eq_left (by linarith), max_eq_left (hs e he), mul_comm]

theorem norm_fcal_thetaCut_le (h : ℝ) (A : E →L[ℂ] E) :
    ‖fcal (fun ε => thetaCut (h * ε)) A‖ ≤ 1 :=
  norm_fcal_le zero_le_one (fun x => abs_le.2
    ⟨by linarith [(thetaCut_mem (h * x)).1], (thetaCut_mem (h * x)).2⟩) A

end Abstract

/-! ## The gap -/

section Gap
variable {B : ℝ} (C : Cut d B) {U : Pos d → ℝ} {h : ℝ}

theorem ham_eq_smul_hamh (hh : 0 < h) (m U : Pos d → ℝ) :
    (h : ℂ) • hamh h m U = ham h m U := by
  rw [hamh, smul_smul, ← ofReal_mul, mul_inv_cancel₀ hh.ne', ofReal_one, one_smul]

/-- `¼ ‖ψ_j(hD) Θ(H)‖ ≤ ‖[U,ψ_j(hD)] Θ(H)‖`, `j ≤ 2`, if `0 ≤ U ≤ B + 1/2`. -/
theorem norm_psiCut_mul_thetaCut_le (hB : 0 ≤ B) (hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x)
    (hu : ∀ x, U x ≤ B + 1 / 2) (hh : 0 < h) {j : ℕ} (hj : j ≤ 2) :
    1 / 4 * ‖opP h (psiCut C.K j) * fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U)‖ ≤
      ‖(opX U * opP h (psiCut C.K j) - opP h (psiCut C.K j) * opX U) *
        fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U)‖ := by
  have hs : ∀ e ∈ spectrum ℝ (hamh h C.m U), 0 ≤ h * e + (B + 1) := fun e he => by
    have h1 := le_of_mem_spectrum_hamh C hU0 hu hh e he
    rw [← neg_div, div_le_iff₀ hh] at h1
    linarith
  obtain ⟨w, hw, hG⟩ := exists_mul_thetaCut (Op.isSelfAdjoint_hamh h C.m U)
    (by linarith : 0 ≤ B + 1) hs
  rw [ham_eq_smul_hamh hh] at hG
  have h1 := norm_mul_le_of_gap (s := B + 1 + 1 / 2) (ψ := opP h (psiCut C.K j))
    (C := -(opX U * opP h (psiCut C.K j) - opP h (psiCut C.K j) * opX U)) (fun y => ?_) ?_ hG hw
  · rw [neg_mul, norm_neg] at h1
    linarith
  · have h2 := le_re_inner_ham_psiCut C hj h hU
      (fun x => by rw [abs_of_nonneg (hU0 x)]; exact hu x) hu y
    set g := opP h (psiCut C.K j) y with hg
    have h3 : (⟪g, (ham h C.m U + ((B + 1 : ℝ) : ℂ) • 1) g⟫_ℂ).re =
        (⟪g, ham h C.m U g⟫_ℂ).re + (B + 1) * ‖g‖ ^ 2 := by
      change (⟪g, ham h C.m U g + ((B + 1 : ℝ) : ℂ) • g⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, add_re, re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h3]
    linarith
  · rw [add_mul, ham_mul_opP_psiCut, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel

end Gap

/-! ## The iteration -/

/-- **A10.**  `‖ψ_j(hD) Θ(H)‖ ≤ ℓ h²` for `j = 0, 1`, `H = m(hD) - W - hV`. -/
theorem localisation_of_pots {W V : Pos d → ℝ} {v₀ B : ℝ} (hP : Pots W V v₀ B) (C : Cut d B) :
    ∃ ℓ h₀ : ℝ, 0 ≤ ℓ ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ j ≤ 1, ‖opP h (psiCut C.K j) *
      fcal (fun ε => thetaCut (h * ε)) (hamh h C.m fun x => W x + h * V x)‖ ≤ ℓ * h ^ 2 := by
  obtain ⟨h₀, hh0, hh1, hU⟩ := exists_potential_bounds hP
  obtain ⟨A, hA, hcom⟩ := exists_commutator_psiCut hP C.K 2
  have hB : 0 ≤ B := hP.v₀_pos.le.trans ((hP.lower 0).trans (hP.upper 0))
  refine ⟨4 * (4 * A ^ 2 + A), h₀, by positivity, hh0, fun h hh hle => ?_⟩
  set U : Pos d → ℝ := fun x => W x + h * V x with hUdef
  set G := fcal (fun ε => thetaCut (h * ε)) (hamh h C.m U) with hGdef
  have hUc : Continuous U :=
    hP.W_smooth.continuous.add (continuous_const.mul hP.V_smooth.continuous)
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hU h hh hle x).1
  have hu : ∀ x, U x ≤ B + 1 / 2 := fun x => (hU h hh hle x).2
  have hG1 : ‖G‖ ≤ 1 := norm_fcal_thetaCut_le h _
  have hgap : ∀ {j : ℕ}, j ≤ 2 → 1 / 4 * ‖opP h (psiCut C.K j) * G‖ ≤
      ‖(opX U * opP h (psiCut C.K j) - opP h (psiCut C.K j) * opX U) * G‖ := fun hj =>
    norm_psiCut_mul_thetaCut_le C hB hUc hU0 hu hh hj
  have hc := hcom h hh (hle.trans hh1)
  -- `j = 2`
  have h2 : ‖opP h (psiCut C.K 2) * G‖ ≤ 4 * A * h := by
    have h3 := (hgap le_rfl).trans ((norm_mul_le _ _).trans
      (mul_le_mul (hc 2 le_rfl).1 hG1 (norm_nonneg _) (by positivity)))
    linarith
  -- `j = 1`
  have h1 : ‖opP h (psiCut C.K 1) * G‖ ≤ 4 * (4 * A ^ 2 + A) * h ^ 2 := by
    set D := opX U * opP h (psiCut C.K 1) - opP h (psiCut C.K 1) * opX U with hD
    have e1 : D * (opP h fun p : Pos d => 1 - psiCut C.K 2 p) =
        -(opP h (psiCut C.K 1) * opX U * (opP h fun p : Pos d => 1 - psiCut C.K 2 p)) := by
      rw [hD, sub_mul, mul_assoc (opX U), opP_psiCut_mul_one_sub_succ, mul_zero, zero_sub]
    have e2 : D * G = D * (opP h (psiCut C.K 2) * G) +
        D * (opP h fun p : Pos d => 1 - psiCut C.K 2 p) * G := by
      rw [opP_one_sub_psiCut, ← mul_assoc, ← add_mul, ← mul_add, add_sub_cancel, mul_one]
    have h3 : ‖D * (opP h (psiCut C.K 2) * G)‖ ≤ A * h * (4 * A * h) :=
      (norm_mul_le _ _).trans (mul_le_mul (hc 1 (by norm_num)).1 h2 (norm_nonneg _)
        (by positivity))
    have h4 : ‖D * (opP h fun p : Pos d => 1 - psiCut C.K 2 p) * G‖ ≤ A * h ^ 2 * 1 := by
      rw [e1]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hG1 (norm_nonneg _) (by positivity))
      rw [norm_neg]
      exact (hc 1 (by norm_num)).2.1
    have h5 := hgap (j := 1) (by norm_num)
    rw [← hD, e2] at h5
    have h6 := h5.trans ((norm_add_le _ _).trans (add_le_add h3 h4))
    nlinarith
  intro j hj
  interval_cases j
  · rw [← opP_psiCut_mul_succ, mul_assoc]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_opP_psiCut_le h C.K 0)
      (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact h1
  · exact h1

/-- A10.  Low energy means low momentum: `‖ψ_j(hD) Θ(H)‖ ≤ ℓ h²` for `j = 0, 1`. -/
theorem localisation {Λ B : ℝ} {W V : Pos d → ℝ} (hW : Adm (.periodic Λ) W)
    (hV : SmoothPer (latt Λ) V) (hB : ∀ x, W x ≤ B) (C : Cut d B) : ∃ ℓ h₀ : ℝ, 0 ≤ ℓ ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ j ≤ 1, ‖opP h (psiCut C.K j) *
      fcal (fun ε => thetaCut (h * ε)) (hamh h C.m fun x => W x + h * V x)‖ ≤ ℓ * h ^ 2 := by
  obtain ⟨v₀, hP⟩ := exists_pots hW hB hV
  exact localisation_of_pots hP C

end Asm

end NextOrder

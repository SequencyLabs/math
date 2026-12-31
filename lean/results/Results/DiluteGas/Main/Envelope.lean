import Results.DiluteGas.Defs
import Mathlib.Analysis.Matrix.Order

/-! Elementary facts about the classical energy, the zero-point energy and the harmonic
envelope (package C20). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

open scoped MatrixOrder in
/-- The zero-point energy is nonnegative. -/
theorem zeroPoint_nonneg (N : ℕ) (x : Pos N) : 0 ≤ zeroPoint N x := by
  have h : (0 : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
      ≤ cfc (fun t : ℝ => √(max t 0 / 2)) (hessian N x) :=
    cfc_nonneg fun t _ => Real.sqrt_nonneg _
  exact (Matrix.nonneg_iff_posSemidef.1 h).trace_nonneg

/-- The classical energy is at most the energy of any configuration. -/
theorem classicalEnergy_le_of_mem {N : ℕ} {x : Pos N} (hx : x ∈ configurations N) :
    classicalEnergy N ≤ potential N 1 x :=
  (isGLB_classicalEnergy N).1 ⟨x, hx, rfl⟩

/-- The values in the envelope are at least the classical energy. -/
theorem classicalEnergy_le_value {a h : ℝ} (hh : 0 ≤ h) {N : ℕ} {x : Pos N}
    (hx : x ∈ sepConf a N) : classicalEnergy N ≤ potential N 1 x + h * zeroPoint N x :=
  (classicalEnergy_le_of_mem hx.1).trans
    (le_add_of_nonneg_right (mul_nonneg hh (zeroPoint_nonneg N x)))

/-- The envelope is at most the value at any separated configuration. -/
theorem envelope_le_value {a h : ℝ} (hh : 0 ≤ h) {N : ℕ} {x : Pos N} (hx : x ∈ sepConf a N) :
    envelope a N h ≤ potential N 1 x + h * zeroPoint N x := by
  refine csInf_le ⟨classicalEnergy N, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact classicalEnergy_le_value hh hy

/-- A lower bound for all values is a lower bound for the envelope. -/
theorem le_envelope {a h c : ℝ} {N : ℕ} (hne : (sepConf a N).Nonempty)
    (H : ∀ x ∈ sepConf a N, c ≤ potential N 1 x + h * zeroPoint N x) : c ≤ envelope a N h := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact H x hx

/-- The envelope is at least the classical energy. -/
theorem classicalEnergy_le_envelope {a h : ℝ} (hh : 0 ≤ h) {N : ℕ}
    (hne : (sepConf a N).Nonempty) : classicalEnergy N ≤ envelope a N h :=
  le_envelope hne fun _ hx => classicalEnergy_le_value hh hx

/-- Concavity of the envelope in `h`, against its value `classicalEnergy` at `h = 0`. -/
theorem envelope_concave {a h h' : ℝ} (h'0 : 0 < h') (hle : h' ≤ h) {N : ℕ}
    (hne : (sepConf a N).Nonempty) :
    (1 - h' / h) * classicalEnergy N + h' / h * envelope a N h ≤ envelope a N h' := by
  have h0 : 0 < h := h'0.trans_le hle
  refine le_envelope hne fun x hx => ?_
  have l0 : 0 ≤ h' / h := by positivity
  have l1 : 0 ≤ 1 - h' / h := sub_nonneg.2 ((div_le_one h0).2 hle)
  have e1 := mul_le_mul_of_nonneg_left (classicalEnergy_le_of_mem hx.1) l1
  have e2 := mul_le_mul_of_nonneg_left (envelope_le_value h0.le hx) l0
  have e3 : (1 - h' / h) * potential N 1 x + h' / h * (potential N 1 x + h * zeroPoint N x)
      = potential N 1 x + h' * zeroPoint N x := by
    field_simp
    ring
  linarith

/-- A configuration whose value is close to the envelope. -/
theorem exists_near_envelope {a h δ : ℝ} {N : ℕ} (hne : (sepConf a N).Nonempty) (hδ : 0 < δ) :
    ∃ x ∈ sepConf a N, potential N 1 x + h * zeroPoint N x ≤ envelope a N h + δ := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image
    (fun x => potential N 1 x + h * zeroPoint N x)) (lt_add_of_pos_right _ hδ)
  exact ⟨x, hx, hlt.le⟩

end Results.DiluteGas

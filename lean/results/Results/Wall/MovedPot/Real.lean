import Results.Wall.Moved
import Results.Wall.MovedPot.Geometry
import Results.Wall.MovedPot.Polar

/-! Package A35, helper: the identity on the real axis. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.MovedPot

variable {N : ℕ}

/-- Averages in a state may be computed with its class in `L²`. -/
theorem avg_wf (Φ : H1State N) (F : Pos N → ℝ) : avg F Φ.ψ = avg F (wf Φ.toL2) := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toL2 s] with x hx
  rw [wf, hx]

/-- On the real axis the family is the potential form of the states moved back. -/
theorem Afam_real {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} (hpush : IsPush U mol w e)
    {t : ℝ} (ht4 : |t| ≤ 1 / 4) (Φ Ψ Φ' Ψ' : H1State N)
    (hΦ : Φ'.toL2 = moved (push w e t) Φ.toL2) (hΨ : Ψ'.toL2 = moved (push w e t) Ψ.toL2) :
    Afam (disp_of_push hpush) N (t : ℂ) Φ'.toForm Ψ'.toForm
      = ∑ s, ∫ x, (coulomb mol N x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
  have hD : Disp mol w e := disp_of_push hpush
  have hm : IsMotion U (push w e t) := push_motion hpush (by linarith)
  set R := energyForm 0 1 N mol with hR
  have hRv : ∀ Φ Ψ : H1State N, R Φ.toForm Ψ.toForm
      = ∑ s, ∫ x, (coulomb mol N x : ℂ)
        * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := fun Φ Ψ => by
    rw [hR, D69N.energyForm_toForm_eq]
    simp
  have hdiag : ∀ χ χ' : H1State N, χ'.toL2 = moved (push w e t) χ.toL2 →
      Afam hD N (t : ℂ) χ'.toForm χ'.toForm = R χ.toForm χ.toForm := by
    intro χ χ' h
    have hV : avg (pot mol w (t • e)) χ'.ψ = avg (coulomb mol N) χ.ψ := by
      have hmeas : Measurable (coulomb mol N) := by
        have := measurable_pot (mol := mol) (N := N) hD.meas 0
        simpa only [pot_zero] using this
      have h1 := avg_moved hm χ.toL2 hmeas
      rw [← h, ← avg_wf, ← avg_wf] at h1
      refine Eq.trans (congrArg (fun F => avg F χ'.ψ) (funext fun x => ?_)) h1
      refine congrArg (coulomb mol N) (funext fun i => ?_)
      rw [push, smul_smul, mul_comm]
    rw [Afam_diag hD ht4, hV, hRv, avg, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [D69N.conj_mul_self_eq, ← Complex.ofReal_mul]
  rw [← hRv]
  have hpol : ∀ z : ℂ, Afam hD N (t : ℂ) (Φ'.toForm + z • Ψ'.toForm)
        (Φ'.toForm + z • Ψ'.toForm)
      = R (Φ.toForm + z • Ψ.toForm) (Φ.toForm + z • Ψ.toForm) := by
    intro z
    obtain ⟨χ, hχ⟩ := D69N.FormSpace.exists_state (Φ.toForm + z • Ψ.toForm)
    obtain ⟨χ', hχ'⟩ := D69N.FormSpace.exists_state (Φ'.toForm + z • Ψ'.toForm)
    rw [← hχ, ← hχ']
    refine hdiag χ χ' ?_
    have e1 : χ.toL2 = z • Ψ.toL2 + Φ.toL2 := by
      rw [← χ.formIncl_toForm, hχ, map_add, map_smul, Φ.formIncl_toForm,
        Ψ.formIncl_toForm, add_comm]
    have e2 : χ'.toL2 = z • Ψ'.toL2 + Φ'.toL2 := by
      rw [← χ'.formIncl_toForm, hχ', map_add, map_smul, Φ'.formIncl_toForm,
        Ψ'.formIncl_toForm, add_comm]
    rw [e1, e2, moved_add_smul hm, hΦ, hΨ]
  have h1 := polarise (Afam hD N (t : ℂ)) Φ'.toForm Ψ'.toForm
  have h2 := polarise R Φ.toForm Ψ.toForm
  rw [hpol, hpol, hpol, hpol, ← h2] at h1
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h1

end Results.Wall.MovedPot

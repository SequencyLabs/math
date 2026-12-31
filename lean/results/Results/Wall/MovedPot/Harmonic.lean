import Results.Wall.Harnack
import Results.Wall.MovedPot.Geometry

/-! Package A35, helper: harmonicity in the displacement vector. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.MovedPot

variable {N : ℕ} {mol : Molecule} {w : E3 → ℝ} {e : E3}

/-- Each term of the potential is harmonic in the displacement vector. -/
theorem harmonic_term (hD : Disp mol w e) (i : Idx N mol.M) (x : Pos N) :
    InnerProductSpace.HarmonicOnNhd (fun τ : E3 => cou (av mol i x + bt mol w i x • τ))
      (Metric.ball 0 (1 / 2)) := by
  have hab := abs_bt_le hD i x
  by_cases h0 : av mol i x = 0
  · have hb : bt mol w i x = 0 := abs_nonpos_iff.1 (by simpa [h0] using hab)
    simp only [h0, hb, zero_smul, add_zero]
    exact fun τ _ => InnerProductSpace.harmonicAt_const _
  · refine (harmonic_cou (av mol i x) (bt mol w i x)).mono fun τ hτ => ?_
    rw [mem_ball_zero_iff] at hτ
    intro hz
    have h1 : ‖av mol i x‖ = ‖bt mol w i x • τ‖ := by
      rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : |bt mol w i x| * ‖τ‖ ≤ ‖av mol i x‖ * (1 / 2) :=
      mul_le_mul hab hτ.le (norm_nonneg _) (norm_nonneg _)
    have h3 : 0 < ‖av mol i x‖ := norm_pos_iff.2 h0
    linarith

/-- A finite sum of harmonic functions is harmonic. -/
theorem harmonic_finsum {ι : Type*} (t : Finset ι) {f : ι → E3 → ℝ} {U : Set E3}
    (hf : ∀ i ∈ t, InnerProductSpace.HarmonicOnNhd (f i) U) :
    InnerProductSpace.HarmonicOnNhd (fun τ => ∑ i ∈ t, f i τ) U := by
  induction t using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun τ _ => InnerProductSpace.harmonicAt_const _
  | cons i t hi ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

/-- The integrand is harmonic in the displacement vector. -/
theorem harmonic_integrand (hD : Disp mol w e) (x : Pos N) (c : ℝ) :
    InnerProductSpace.HarmonicOnNhd
      (fun τ : E3 => (pot mol w τ x - coulomb mol N x) * c) (Metric.ball 0 (1 / 2)) := by
  have hsum := harmonic_finsum (Finset.univ : Finset (Idx N mol.M))
    (f := fun i (τ : E3) => coef mol i * cou (av mol i x + bt mol w i x • τ))
    (U := Metric.ball 0 (1 / 2))
    fun i _ => (harmonic_term hD i x).const_smul (c := coef mol i)
  have hconst : InnerProductSpace.HarmonicOnNhd
      (fun _ : E3 => nuclearRepulsion mol - coulomb mol N x) (Metric.ball 0 (1 / 2)) :=
    fun τ _ => InnerProductSpace.harmonicAt_const _
  have e1 : (fun τ : E3 => (pot mol w τ x - coulomb mol N x) * c)
      = c • ((fun _ : E3 => nuclearRepulsion mol - coulomb mol N x)
        + fun τ : E3 => ∑ i : Idx N mol.M,
          coef mol i * cou (av mol i x + bt mol w i x • τ)) := by
    funext τ
    rw [Pi.smul_apply, Pi.add_apply, pot_eq, smul_eq_mul]
    ring
  rw [e1]
  exact (hconst.add hsum).const_smul

/-- The change of the potential energy is harmonic in the displacement vector. -/
theorem harmonic_change (hD : Disp mol w e) (v : H1State N) :
    InnerProductSpace.HarmonicOnNhd (fun τ : E3 => ∑ s, ∫ x,
      (pot mol w τ x - coulomb mol N x) * ‖v.ψ s x‖ ^ 2) (Metric.ball 0 (1 / 2)) := by
  refine harmonic_finsum _ fun s _ => ?_
  refine harmonic_integral volume (G := fun x => 4 * (Wt mol N x * ‖v.ψ s x‖ ^ 2))
    (Filter.Eventually.of_forall fun x => harmonic_integrand hD x _) (fun τ _ => ?_)
    (((isFormWeight_Wt mol N).integrable v s).const_mul 4)
    (Filter.Eventually.of_forall fun x τ hτ => ?_)
  · have hV : Measurable (coulomb mol N) := by
      have := measurable_pot (mol := mol) (N := N) hD.meas 0
      simpa only [pot_zero] using this
    exact (((measurable_pot hD.meas τ).sub hV).aestronglyMeasurable.mul
      ((v.ψ_memLp s).aestronglyMeasurable.norm.pow 2))
  · rw [mem_ball_zero_iff] at hτ
    have h1 := abs_pot_le hD hτ.le x
    have h2 := abs_pot_le hD (τ := 0) (by simp) x
    rw [pot_zero] at h2
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v.ψ s x‖), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (abs_sub _ _).trans ?_
    linarith

end Results.Wall.MovedPot

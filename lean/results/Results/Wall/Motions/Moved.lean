import Results.Wall.MovedPot
import Results.Wall.Moved
import Results.Wall.MovedKin
import Results.Wall.Forms

/-! Package A36, helper: facts on the moved states and the forms of a situation. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.Motions

/-- The pullback by a motion as a linear map. -/
def movedLin {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) (n : ℕ) : Sec n →ₗ[ℂ] Sec n :=
  have hadd : ∀ a b : Sec n, moved m (a + b) = moved m a + moved m b := fun a b => by
    have h := moved_add_smul hm (1 : ℂ) a b
    rwa [one_smul, one_smul] at h
  have h0 : moved m (0 : Sec n) = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  { toFun := moved m
    map_add' := hadd
    map_smul' := fun c a => by
      have h := moved_add_smul hm c a 0
      rwa [add_zero, h0, add_zero] at h }

/-- The values of `movedLin`. -/
theorem movedLin_apply {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (a : Sec n) :
    movedLin hm n a = moved m a := rfl

/-- A motion preserves the norm. -/
theorem norm_moved {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (a : Sec n) :
    ‖moved m a‖ = ‖a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_moved hm]

/-- The displacement at time `0` does nothing. -/
theorem moved_push_zero {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3}
    (h : IsPush U mol w e) {n : ℕ} (a : Sec n) : moved (push w e 0) a = a := by
  have hm : IsMotion U (push w e 0) := push_motion h (by norm_num)
  have h0 : ∀ x, push w e 0 x = x := fun x => by simp [push]
  have h1 : push w e 0 = id := funext h0
  refine Subtype.ext (PiLp.ext fun σ => Lp.ext ?_)
  filter_upwards [moved_spec hm a σ] with x hx
  have hj : ∀ i : Fin n, jac (push w e 0) (x i) = 1 := fun i => by
    rw [h1]
    simp [jac, ContinuousLinearMap.det]
  simp only [wf, hj, Finset.prod_const_one, Complex.ofReal_one, one_mul, h0] at hx
  exact hx

/-- The sum over all windows is the own window plus the remote ones. -/
theorem tot_eq {P : Par} (S : Sit P) (n : ℕ) (a : Sec n) :
    S.W.tot n a = S.W.M S.j n a + S.W.rem S.j n a := by
  have h : S.W.tot n = S.W.M S.j n + S.W.rem S.j n := by
    rw [Wins.tot, Wins.rem, Finset.filter_ne']
    exact (Finset.add_sum_erase _ (fun i => S.W.M i n) (Finset.mem_univ S.j)).symm
  rw [h]
  rfl

/-- The remote windows commute with motions of the cell. -/
theorem rem_moved {P : Par} (S : Sit P) {m : E3 → E3} (hm : IsMotion P.K m) {n : ℕ}
    (a : Sec n) : S.W.rem S.j n (moved m a) = moved m (S.W.rem S.j n a) := by
  rw [← movedLin_apply hm (S.W.rem S.j n a), Wins.rem, _root_.sum_apply, _root_.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd : Disjoint P.K (win P.ρ (S.W.p i)) := (S.far i (Finset.mem_filter.1 hi).2).symm
  exact local_moved (MovedPot.measurableSet_K P)
    (show MeasurableSet (win P.ρ (S.W.p i)) from measurableSet_ball) hd hm (S.W.loc i) a

/-- The form of `H′` of a molecule, split into its three parts. -/
theorem sit_form {P : Par} (S : Sit P) {m : ℕ} (Φ Ψ : H1State m) :
    (molHam S.mol m ((S.γ : ℂ) • S.W.tot m)).form Φ Ψ
      = (1 / 2 : ℂ) * (∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x)
        + (∑ s, ∫ x, (coulomb S.mol m x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x))
        + (S.γ : ℂ) * ⟪Φ.toL2, S.W.tot m Ψ.toL2⟫_ℂ := by
  simp only [Ham.form, molHam, smul_apply, inner_smul_right]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]
  congr 1
  norm_num

end Results.Wall.Motions

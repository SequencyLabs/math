import Results.Wall.Moved.Ann
import Results.Wall.Moved.Push
import Results.Wall.Moved.Weak

/-! Package A33 "Moved": the unitary pullback of all electrons by a smooth motion of `ℝ³`.

* `Moved/Basic.lean`: motions, their inverses, the change of variables, `jac = 1` off `U`.
* `Moved/Pullback.lean`: `moved` exists, is linear and unitary; expectations.
* `Moved/Ann.lean`: annihilation operators, "no electron in `U`", local operators.
* `Moved/Weak.lean`: the chain rule for weak derivatives.
* `Moved/Push.lean`: `y ↦ y + t w(y) e` is a motion. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The pulled back state as a function. -/
theorem moved_spec {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (a : Sec n) (s : Spin n) :
    ∀ᵐ x, wf (moved m a) s x = ((∏ i, jac m (x i) : ℝ) : ℂ) * wf a s (fun i => m (x i)) :=
  MovedAux.moved_ae hm a s

/-- The pullback is linear. -/
theorem moved_add_smul {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (c : ℂ)
    (a b : Sec n) : moved m (c • a + b) = c • moved m a + moved m b :=
  MovedAux.moved_lin hm c a b

/-- The pullback preserves inner products. -/
theorem inner_moved {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (a b : Sec n) :
    (inner ℂ (moved m a) (moved m b) : ℂ) = inner ℂ a b :=
  MovedAux.moved_inner hm a b

/-- `y ↦ y + t w(y) e` is a motion for `|t| ≤ 1/2`. -/
theorem push_motion {U : Set E3} {mol : Molecule} {w : E3 → ℝ} {e : E3} (h : IsPush U mol w e)
    {t : ℝ} (ht : |t| ≤ 1 / 2) : IsMotion U (push w e t) :=
  MovedAux.push_motion' h ht

/-- The pullback keeps the form domain. -/
theorem moved_h1 {U : Set E3} (hU : Bornology.IsBounded U) {m : E3 → E3} (hm : IsMotion U m)
    {n : ℕ} (Φ : H1State n) : ∃ Φ' : H1State n, Φ'.toL2 = moved m Φ.toL2 :=
  MovedAux.moved_h1' hU hm Φ

/-- Expectations move with the state. -/
theorem avg_moved {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {n : ℕ} (a : Sec n)
    {F : Pos n → ℝ} (hF : Measurable F) :
    avg (fun x => F fun i => m (x i)) (wf (moved m a)) = avg F (wf a) :=
  MovedAux.avg_moved' hm a hF

/-- The annihilation operator and the pullback. -/
theorem ann_moved {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) {f f' : Orbital}
    (hf : ∀ᵐ x, f x = ((jac m x : ℝ) : ℂ) • f' (m x)) {n : ℕ} (Ψ : Sec (n + 1)) :
    ann f (moved m Ψ) = moved m (ann f' Ψ) :=
  MovedAux.ann_moved' hm hf Ψ

/-- On "no electron in `U`" the pullback does nothing. -/
theorem out_moved {U : Set E3} (hU : MeasurableSet U) {m : E3 → E3} (hm : IsMotion U m) {n : ℕ}
    (a : Sec n) : out U n (moved m a) = out U n a :=
  MovedAux.out_moved' hU hm a

/-- Operators in a disjoint region commute with the pullback. -/
theorem local_moved {U V : Set E3} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hd : Disjoint U V) {m : E3 → E3} (hm : IsMotion U m) {M : Op} (hM : LocalIn V M) {n : ℕ}
    (a : Sec n) : M n (moved m a) = moved m (M n a) :=
  MovedAux.local_moved' hU hV hd hm hM a

/-- The inverse of a motion is a motion. -/
theorem IsMotion.inv {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) :
    ∃ g : E3 → E3, IsMotion U g ∧ (∀ x, g (m x) = x) ∧ ∀ x, m (g x) = x :=
  MovedAux.motion_inv hm

/-- Pulling back by `m` and then by its inverse changes nothing. -/
theorem moved_inv {U : Set E3} {m g : E3 → E3} (hm : IsMotion U m) (hg : IsMotion U g)
    (h : ∀ x, m (g x) = x) {n : ℕ} (a : Sec n) : moved g (moved m a) = a :=
  MovedAux.moved_inv' hm hg h a

end Results.Wall

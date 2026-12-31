import Results.Wall.Virial.Pot

/-! Package A42: the commutator identities `2 Re ⟨S w, (2 X·∇ + div X) w⟩` for the kinetic part, a
smooth potential and a Coulomb potential. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Vir

variable {m : ℕ}

/-- `X·∇u` as one sum over the coordinates. -/
theorem drift_eq (X : Pos m → Pos m) (w : H1Fun m) (z : Pos m) :
    drift X w z = ∑ l : Ix m, (comps X l z : ℂ) * w.d l.1 l.2 z := by
  rw [Fintype.sum_prod_type]
  rfl

end Vir

/-- The commutator identity for the kinetic part `-div(G ∇)`. -/
theorem virial_kin {m : ℕ} (W : H2Fun m) {G : Fin m → Pos m → ℝ} {X : Pos m → Pos m}
    (hG : ∀ j, SmoothBdd (G j)) (hX : SmoothBdd X) :
    2 * (∫ z, ((-(∑ j, ∑ a, ((pd (G j) j a z : ℂ) * W.d j a z + (G j z : ℂ) * W.dd j a j a z)))
        * starRingEnd ℂ (2 * drift X W.toH1Fun z + (dvg X z : ℂ) * W.u z)).re)
      = ∫ z, (4 * (∑ j, ∑ a, ∑ k, ∑ b, G j z * pd (fun z => X z k b) j a z
            * (starRingEnd ℂ (W.d j a z) * W.d k b z).re)
          - 2 * (∑ j, ∑ a, fderiv ℝ (G j) z (X z) * ‖W.d j a z‖ ^ 2)
          - (∑ j, ∑ a, pd (fun z => G j z * pd (dvg X) j a z) j a z) * ‖W.u z‖ ^ 2) := by
  have h := Vir.lc_rc (G := fun i : Vir.Ix m => G i.1) (X := Vir.comps X)
    (fun i => Vir.bd_of_smoothBdd (hG i.1)) (fun l => Vir.bd_comps hX l) W
  have ed : dvg X = Vir.dvc (Vir.comps X) := funext fun z => Vir.dvg_eq hX z
  have eL : ∀ z, ((-(∑ j, ∑ a, ((pd (G j) j a z : ℂ) * W.d j a z
          + (G j z : ℂ) * W.dd j a j a z)))
        * starRingEnd ℂ (2 * drift X W.toH1Fun z + (dvg X z : ℂ) * W.u z))
      = Vir.lc (fun i : Vir.Ix m => G i.1) (Vir.comps X) W.u (fun i => W.d i.1 i.2)
          (fun i => W.dd i.1 i.2 i.1 i.2) z := by
    intro z
    have a : -(∑ j, ∑ a, ((pd (G j) j a z : ℂ) * W.d j a z + (G j z : ℂ) * W.dd j a j a z))
        = ∑ i : Vir.Ix m, (((-Vir.Dv (Vir.ev i) (G i.1) z : ℝ) : ℂ) * W.d i.1 i.2 z
            + ((-G i.1 z : ℝ) : ℂ) * W.dd i.1 i.2 i.1 i.2 z) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : pd (G j) j a z = Vir.Dv (Vir.ev (j, a)) (G j) z := rfl
      rw [e]
      push_cast
      ring
    have c : 2 * drift X W.toH1Fun z
        = ∑ l : Vir.Ix m, ((2 * Vir.comps X l z : ℝ) : ℂ) * W.d l.1 l.2 z := by
      rw [Vir.drift_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
    rw [a, c, ed]
    rfl
  have eR : ∀ z, (4 * (∑ j, ∑ a, ∑ k, ∑ b, G j z * pd (fun z => X z k b) j a z
            * (starRingEnd ℂ (W.d j a z) * W.d k b z).re)
          - 2 * (∑ j, ∑ a, fderiv ℝ (G j) z (X z) * ‖W.d j a z‖ ^ 2)
          - (∑ j, ∑ a, pd (fun z => G j z * pd (dvg X) j a z) j a z) * ‖W.u z‖ ^ 2)
      = (Vir.rc (fun i : Vir.Ix m => G i.1) (Vir.comps X) W.u (fun i => W.d i.1 i.2) z).re := by
    intro z
    have t1 : (∑ j, ∑ a, ∑ k, ∑ b, G j z * pd (fun z => X z k b) j a z
          * (starRingEnd ℂ (W.d j a z) * W.d k b z).re)
        = ∑ i : Vir.Ix m, ∑ l : Vir.Ix m, G i.1 z * Vir.Dv (Vir.ev i) (Vir.comps X l) z
            * (starRingEnd ℂ (W.d i.1 i.2 z) * W.d l.1 l.2 z).re := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      rfl
    have t2 : (∑ j, ∑ a, fderiv ℝ (G j) z (X z) * ‖W.d j a z‖ ^ 2)
        = ∑ i : Vir.Ix m, (∑ l : Vir.Ix m, Vir.comps X l z * Vir.Dv (Vir.ev l) (G i.1) z)
            * ‖W.d i.1 i.2 z‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Vir.fderiv_eq_sum]
      rfl
    have t3 : (∑ j, ∑ a, pd (fun z => G j z * pd (dvg X) j a z) j a z)
        = ∑ i : Vir.Ix m, Vir.Dv (Vir.ev i)
            (fun y => G i.1 y * Vir.Dv (Vir.ev i) (Vir.dvc (Vir.comps X)) y) z := by
      rw [Fintype.sum_prod_type, ed]
      rfl
    have s1 : (∑ i : Vir.Ix m, ∑ l : Vir.Ix m,
          ((4 * (G i.1 z * Vir.Dv (Vir.ev i) (Vir.comps X l) z) : ℝ) : ℂ)
            * (starRingEnd ℂ (W.d i.1 i.2 z) * W.d l.1 l.2 z)).re
        = 4 * ∑ i : Vir.Ix m, ∑ l : Vir.Ix m, G i.1 z * Vir.Dv (Vir.ev i) (Vir.comps X l) z
            * (starRingEnd ℂ (W.d i.1 i.2 z) * W.d l.1 l.2 z).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.re_ofReal_mul]
      ring
    have s2 : (∑ i : Vir.Ix m,
          ((-(2 * ∑ l : Vir.Ix m, Vir.comps X l z * Vir.Dv (Vir.ev l) (G i.1) z) : ℝ) : ℂ)
            * (W.d i.1 i.2 z * starRingEnd ℂ (W.d i.1 i.2 z))).re
        = -(2 * ∑ i : Vir.Ix m,
            (∑ l : Vir.Ix m, Vir.comps X l z * Vir.Dv (Vir.ev l) (G i.1) z)
              * ‖W.d i.1 i.2 z‖ ^ 2) := by
      rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_ofReal_mul, Vir.re_mul_conj_self]
      ring
    unfold Vir.rc
    rw [t1, t2, t3, Complex.add_re, Complex.add_re, s1, s2, Complex.re_ofReal_mul,
      Vir.re_mul_conj_self]
    ring
  simp only [eL, eR]
  exact h

/-- The commutator identity for a smooth potential. -/
theorem virial_smooth {m : ℕ} (W : H2Fun m) {B : Pos m → ℝ} {X : Pos m → Pos m}
    (hB : SmoothBdd B) (hX : SmoothBdd X) :
    2 * (∫ z, (((B z : ℝ) : ℂ) * W.u z
        * starRingEnd ℂ (2 * drift X W.toH1Fun z + (dvg X z : ℂ) * W.u z)).re)
      = -(2 * ∫ z, fderiv ℝ B z (X z) * ‖W.u z‖ ^ 2) := by
  have h := Vir.smooth_core W (B := B) (X := Vir.comps X) (Vir.bd_of_smoothBdd hB)
    (fun l => Vir.bd_comps hX l)
  have e : ∀ z, fderiv ℝ B z (X z)
      = ∑ l : Vir.Ix m, Vir.comps X l z * Vir.Dv (Vir.ev l) B z := by
    intro z
    rw [Vir.fderiv_eq_sum]
    rfl
  simp only [Vir.drift_eq, Vir.dvg_eq hX, e]
  exact h

/-- The commutator identity for a smooth coefficient times a Coulomb potential. -/
theorem virial_pot {m : ℕ} (W : H2Fun m) {B : Pos m → ℝ} {X : Pos m → Pos m} (hB : SmoothBdd B)
    (hX : SmoothBdd X) (L : Pos m →L[ℝ] E3) (hL : Function.Surjective L) (b : E3) :
    2 * (∫ z, (((B z * cou (L z + b) : ℝ) : ℂ) * W.u z
        * starRingEnd ℂ (2 * drift X W.toH1Fun z + (dvg X z : ℂ) * W.u z)).re)
      = -(2 * ∫ z, fderiv ℝ (fun z => B z * cou (L z + b)) z (X z) * ‖W.u z‖ ^ 2) := by
  have h := Vir.pot_core L b W (B := B) (X := Vir.comps X) (Vir.bd_of_smoothBdd hB)
    (fun l => Vir.bd_comps hX l) hL
  have e : ∀ z, fderiv ℝ (fun z => B z * cou (L z + b)) z (X z)
      = ∑ l : Vir.Ix m, Vir.comps X l z
          * Vir.Dv (Vir.ev l) (fun y => B y * cou (L y + b)) z := by
    intro z
    rw [Vir.fderiv_eq_sum]
    rfl
  simp only [Vir.drift_eq, Vir.dvg_eq hX, e]
  exact h

end Results.Wall

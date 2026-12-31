import Results.Exchange.RealSobolev
import D69N.Route.GroundSpace
import D69N.Route.TwoElectron
import D69N.Route.TwoElectronAux

/-! Package B5: the form of `H₁` on the Hilbert space `H¹`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ScalarSpace
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ} (C : Fin n → E3) (a : ℝ)

/-- The penalty is nonnegative. -/
theorem pen_nonneg (x : Pos n) : 0 ≤ pen C a x := by
  unfold pen
  split_ifs <;> norm_num

/-- The penalty is at most `1/4`. -/
theorem pen_le (x : Pos n) : pen C a x ≤ 1 / 4 := by
  unfold pen
  split_ifs <;> norm_num

/-- The penalty is measurable. -/
theorem measurable_pen : Measurable (pen C a) := by
  unfold pen
  refine Measurable.ite (IsOpen.measurableSet ?_) measurable_const measurable_const
  have e : {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x}
      = ⋃ (q : Equiv.Perm (Fin n)) (_ : q ≠ 1), ⋂ i, {x | ‖x i - C (q i)‖ < a / 8} := by
    ext x
    simp [InN]
  rw [e]
  refine isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i => ?_
  exact isOpen_lt (by fun_prop) continuous_const

/-- `|f|²` is integrable. -/
theorem integrable_norm_sq (f : H1Fun n) : Integrable fun x => ‖f.ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp

/-- The penalty term is finite. -/
theorem integrable_pen (f : H1Fun n) : Integrable fun x => pen C a x * ‖f.ψ x‖ ^ 2 := by
  refine (integrable_norm_sq f).bdd_mul (c := 1 / 4) (measurable_pen C a).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (pen_nonneg C a x)]
  exact pen_le C a x

/-- The penalty is a form bounded weight. -/
theorem isWeight_pen : IsWeight (pen C a) where
  measurable := measurable_pen C a
  nonneg := pen_nonneg C a
  integrable := integrable_pen C a
  bound := by
    refine ⟨1 / 4, fun f => ?_⟩
    have h : ∫ x, pen C a x * ‖f.ψ x‖ ^ 2 ≤ 1 / 4 * f.nSq := by
      rw [H1Fun.nSq, ← integral_const_mul]
      exact integral_mono (integrable_pen C a f) ((integrable_norm_sq f).const_mul _)
        fun x => mul_le_mul_of_nonneg_right (pen_le C a x) (sq_nonneg _)
    have h2 := kin_nonneg f
    linarith

/-- The potential term of `H` is finite. -/
theorem integrable_pot (f : H1Fun n) : Integrable fun x => pot C a x * ‖f.ψ x‖ ^ 2 := by
  classical
  exact F5.integrable_labPot _ _ _ f

/-- The potential term of `H₁` is finite. -/
theorem integrable_pot1 (f : H1Fun n) : Integrable fun x => pot1 C a x * ‖f.ψ x‖ ^ 2 := by
  simp only [pot1, add_mul]
  exact (integrable_pot C a f).add (integrable_pen C a f)

/-- The form of `-½Δ + pot1` on `H¹`. -/
def h1Form : ScalarSpace n →L⋆[ℂ] ScalarSpace n →L[ℂ] ℂ := by
  classical
  exact labForm (fun _ => Finset.univ.image C) (allPairs n) (n * (n - 1) / (2 * a))
    + gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a))

/-- The form is Hermitian. -/
theorem h1Form_conj (u v : ScalarSpace n) : h1Form C a u v = conj (h1Form C a v u) := by
  classical
  have h : ∀ u v : ScalarSpace n, gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a)) u v
      = inner ℂ (mulSqrt (isWeight_pen C a) u) (mulSqrt (isWeight_pen C a) v) := fun _ _ => rfl
  simp only [h1Form, add_apply, map_add, h, inner_conj_symm]
  rw [labForm_hermitian]

/-- `conj f * g * pot` is integrable. -/
theorem integrable_pot_cross (f g : H1Fun n) :
    Integrable fun x => (pot C a x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  classical
  have h3 := ((isWeight_repul (allPairs n)).integrable_conj_mul f g).sub
    ((isWeight_attr fun _ : Fin n => Finset.univ.image C).integrable_conj_mul f g)
  have h4 := h3.add ((integrable_conj_mul f.ψ_memLp g.ψ_memLp).const_mul
    ((n * (n - 1) / (2 * a) : ℝ) : ℂ))
  refine h4.congr (.of_forall fun x => ?_)
  simp only [pot, labPot, repul, attr, Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

/-- The mixed penalty term is integrable. -/
theorem integrable_pen_cross (f g : H1Fun n) :
    Integrable fun x => (pen C a x : ℂ) * (conj (f.ψ x) * g.ψ x) :=
  (isWeight_pen C a).integrable_conj_mul f g

/-- The mixed potential term of `H₁` is integrable. -/
theorem integrable_pot1_cross (f g : H1Fun n) :
    Integrable fun x => (pot1 C a x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  simp only [pot1, Complex.ofReal_add, add_mul]
  exact (integrable_pot_cross C a f g).add (integrable_pen_cross C a f g)

/-- The form on functions is `bform`. -/
theorem h1Form_toS (f g : H1Fun n) : h1Form C a f.toS g.toS = bform (pot1 C a) f g := by
  classical
  have h : gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a)) f.toS g.toS
      = ∫ x, (pen C a x : ℂ) * (conj (f.ψ x) * g.ψ x) :=
    inner_mulSqrt_toS (isWeight_pen C a) f g
  have e : ∫ x, (pot1 C a x : ℂ) * (conj (f.ψ x) * g.ψ x)
      = (∫ x, (pot C a x : ℂ) * (conj (f.ψ x) * g.ψ x))
        + ∫ x, (pen C a x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
    simp only [pot1, Complex.ofReal_add, add_mul]
    exact integral_add (integrable_pot_cross C a f g) (integrable_pen_cross C a f g)
  simp only [h1Form, add_apply]
  rw [h, labForm_toS, bform, e, add_assoc]
  rfl

/-- The diagonal of `bform` is `sform`. -/
theorem bform_self (V : Pos n → ℝ) (f : H1Fun n) : bform V f f = (sform V f : ℂ) := by
  simp only [bform, sform, conj_mul_self_eq, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sum]
  push_cast
  ring

/-- The diagonal of the form is `sform`. -/
theorem h1Form_self (f : H1Fun n) : (h1Form C a f.toS f.toS).re = sform (pot1 C a) f := by
  rw [h1Form_toS, bform_self, Complex.ofReal_re]

/-- The `L²` norm of `f.toS`. -/
theorem norm_incl_sq (f : H1Fun n) : ‖scalarIncl n f.toS‖ ^ 2 = f.nSq := norm_incl_toS_sq f

/-- The penalty only raises the form. -/
theorem sform_pot_le_pot1 (f : H1Fun n) : sform (pot C a) f ≤ sform (pot1 C a) f := by
  rw [sform_pot1]
  exact le_add_of_nonneg_right
    (integral_nonneg fun x => mul_nonneg (pen_nonneg C a x) (sq_nonneg _))

/-- Gårding's inequality. -/
theorem h1Form_garding : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ u : ScalarSpace n,
    c * ‖u‖ ^ 2 ≤ (h1Form C a u u).re + K * ‖scalarIncl n u‖ ^ 2 := by
  classical
  refine ⟨1 / 4, by norm_num, (1 / 4 + (∑ _j : Fin n, ((Finset.univ.image C).card : ℝ) ^ 2
    + |(n : ℝ) * (n - 1) / (2 * a)|)), fun u => ?_⟩
  have h1 := labForm_garding (fun _ => Finset.univ.image C) (allPairs n)
    (n * (n - 1) / (2 * a)) u
  have h2 : 0 ≤ (gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a)) u u).re := by
    have e : gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a)) u u
        = inner ℂ (mulSqrt (isWeight_pen C a) u) (mulSqrt (isWeight_pen C a) u) := rfl
    rw [e]
    exact inner_self_nonneg (𝕜 := ℂ)
  have e : (h1Form C a u u).re = (labForm (fun _ => Finset.univ.image C) (allPairs n)
      (n * (n - 1) / (2 * a)) u u).re
      + (gramForm (V := ScalarSpace n) (mulSqrt (isWeight_pen C a)) u u).re := by
    rw [← Complex.add_re]
    rfl
  rw [e]
  linarith

attribute [irreducible] h1Form

end Results.Exchange.GS

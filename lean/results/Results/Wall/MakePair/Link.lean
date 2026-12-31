import Results.Wall.MakePair.Geom

/-! Package A39: an operator that does not see the pair passes to the slice at `(x₁, x₂)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn L2Spin AntisymL2)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n : ℕ}

/-- Almost every first position and almost every rest. -/
theorem ae_cons1 {m : ℕ} {Q : Pos (m + 1) → Prop} (h : ∀ᵐ z, Q z) :
    ∀ᵐ x : E3, ∀ᵐ y : Pos m, Q (Fin.cons x y) :=
  Measure.ae_ae_of_ae_prod ((mp_cons m).quasiMeasurePreserving.ae h)

/-- The inverse of the shear. -/
def unshear (q : E3 × E3) : E3 × E3 := (q.1 - q.2, (1 / 2 : ℝ) • (q.1 + q.2))

/-- A property of `(x, c)` in the coordinates `(x₁, x₂)`. -/
theorem ae_unshear {Q : E3 × E3 → Prop} (h : ∀ᵐ p, Q p) : ∀ᵐ q : E3 × E3, Q (unshear q) := by
  have e : ∀ p, unshear (shear p) = p := by
    intro p
    simp only [unshear, shear, Prod.ext_iff]
    constructor <;> module
  have inj : Function.Injective shear := Function.LeftInverse.injective e
  have me : MeasurableEmbedding shear := by
    refine Continuous.measurableEmbedding ?_ inj
    unfold shear
    fun_prop
  have mp : MeasurePreserving shear (volume : Measure (E3 × E3)) volume := mp_shear
  rw [← mp.map_eq, me.ae_map_iff]
  simpa only [e] using h

/-- `ofPair` of `(x₁, x₂, y)`. -/
theorem ofPair_cons (x₁ x₂ : E3) (y : Pos n) :
    ofPair (Fin.cons x₁ (Fin.cons x₂ y) : Pos (n + 2))
      = Fin.cons (x₁ - x₂) (Fin.cons ((1 / 2 : ℝ) • (x₁ + x₂)) y) := rfl

/-- The remote operator on `L²(x, c, y)` acts on the amplitude, for `x₁, x₂` away from its
region, as the operator itself. -/
theorem link (Ψ : Sec (n + 2)) (R : Op) (γ : ℝ) {U J : Set E3} (hJ : MeasurableSet J)
    (hJU : ∀ x ∈ J, x ∉ U)
    (hfld : ∀ (m : ℕ) (Φ : Sec (m + 1)) (σ : Fin 2) (s : Spin m), ∀ᵐ x : E3, ∀ᵐ y : Pos m,
      wf (fld Φ x σ) s y = (Real.sqrt ((m : ℝ) + 1) : ℂ) * wf Φ (Fin.cons σ s) (Fin.cons x y))
    (hloc : ∀ (m : ℕ) (Φ : Sec (m + 1)) (σ : Fin 2), ∀ᵐ x : E3, x ∉ U →
      fld (R (m + 1) Φ) x σ = R m (fld Φ x σ))
    (σ₁ σ₂ : Fin 2) (g h : Spin n → Pos (n + 2) → ℂ) (hh : ∀ s, StronglyMeasurable (h s))
    (hg : ∀ s, ∀ᵐ z, g s z = (Real.sqrt ((n : ℝ) + 1) : ℂ)
      * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ)
      * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ s)) (toPair z))
    (hlift : ∀ᵐ p : E3 × E3, ∃ b : Sec n,
      (∀ s, ∀ᵐ y, wf b s y = g s (Fin.cons p.1 (Fin.cons p.2 y))) ∧
      ∀ s, ∀ᵐ y, h s (Fin.cons p.1 (Fin.cons p.2 y)) = (γ : ℂ) * wf (R n b) s y)
    (s : Spin n) :
    ∀ᵐ z : Pos (n + 2), toPair z 0 ∈ J → toPair z 1 ∈ J →
      h s z = (γ : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℂ)
        * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ))
        * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ s)) (toPair z) := by
  set k1 : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ) with hk1
  set k2 : ℂ := (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) with hk2
  set Q : Pos (n + 2) → Prop := fun x => x 0 ∈ J → x 1 ∈ J →
    h s (ofPair x) = (γ : ℂ) * (k1 * k2) * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ s)) x
    with hQ
  have hofm : Measurable (ofPair (n := n)) := (pairL n).symm.continuous.measurable
  have hQm : MeasurableSet {x | Q x} := by
    have m0 : MeasurableSet {x : Pos (n + 2) | x 0 ∈ J} := measurable_pi_apply 0 hJ
    have m1 : MeasurableSet {x : Pos (n + 2) | x 1 ∈ J} := measurable_pi_apply 1 hJ
    have m2 : MeasurableSet {x : Pos (n + 2) | h s (ofPair x)
        = (γ : ℂ) * (k1 * k2) * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ s)) x} :=
      measurableSet_eq_fun ((hh s).measurable.comp hofm)
        ((stronglyMeasurable_wf _ _).measurable.const_mul _)
    have e : {x | Q x} = {x : Pos (n + 2) | x 0 ∈ J}ᶜ ∪ ({x : Pos (n + 2) | x 1 ∈ J}ᶜ
        ∪ {x | h s (ofPair x)
          = (γ : ℂ) * (k1 * k2) * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ s)) x}) := by
      ext x
      simp only [hQ, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact m0.compl.union (m1.compl.union m2)
  -- the hypotheses in the coordinates `(x₁, x₂, y)`
  have hg' : ∀ᵐ x : Pos (n + 2), ∀ s, g s (ofPair x)
      = k1 * k2 * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ s)) x := by
    have h1 : ∀ᵐ z : Pos (n + 2), ∀ s, g s z
        = k1 * k2 * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ s)) (toPair z) := ae_all_iff.2 hg
    have mp := (mp_pairL n).symm (pairL n).toHomeomorph.toMeasurableEquiv
    refine (mp.quasiMeasurePreserving.ae h1).mono fun x hx t => ?_
    have e : toPair ((pairL n).toHomeomorph.toMeasurableEquiv.symm x) = x :=
      (pairL n).apply_symm_apply x
    have := hx t
    rw [e] at this
    exact this
  have hG := Measure.ae_ae_of_ae_prod (ae_cons2 hg')
  have hL := Measure.ae_ae_of_ae_prod (ae_unshear hlift)
  have main : ∀ᵐ x₁ : E3, ∀ᵐ x₂ : E3, ∀ᵐ y : Pos n, Q (Fin.cons x₁ (Fin.cons x₂ y)) := by
    have A : ∀ᵐ x₁ : E3, ∀ t : Spin (n + 1), ∀ᵐ y' : Pos (n + 1), wf (fld Ψ x₁ σ₁) t y'
        = k2 * wf Ψ (Fin.cons σ₁ t) (Fin.cons x₁ y') :=
      ae_all_iff.2 fun t => hfld (n + 1) Ψ σ₁ t
    have C : ∀ᵐ x₁ : E3, ∀ t : Spin (n + 1), ∀ᵐ y' : Pos (n + 1),
        wf (fld (R (n + 2) Ψ) x₁ σ₁) t y'
          = k2 * wf (R (n + 2) Ψ) (Fin.cons σ₁ t) (Fin.cons x₁ y') :=
      ae_all_iff.2 fun t => hfld (n + 1) (R (n + 2) Ψ) σ₁ t
    filter_upwards [A, hloc (n + 1) Ψ σ₁, C, hG, hL] with x₁ hA hB hC hG1 hL1
    have D : ∀ᵐ x₂ : E3, ∀ t : Spin n, ∀ᵐ y : Pos n, wf (fld (fld Ψ x₁ σ₁) x₂ σ₂) t y
        = k1 * wf (fld Ψ x₁ σ₁) (Fin.cons σ₂ t) (Fin.cons x₂ y) :=
      ae_all_iff.2 fun t => hfld n (fld Ψ x₁ σ₁) σ₂ t
    have F : ∀ᵐ x₂ : E3, ∀ t : Spin n, ∀ᵐ y : Pos n,
        wf (fld (R (n + 1) (fld Ψ x₁ σ₁)) x₂ σ₂) t y
          = k1 * wf (R (n + 1) (fld Ψ x₁ σ₁)) (Fin.cons σ₂ t) (Fin.cons x₂ y) :=
      ae_all_iff.2 fun t => hfld n (R (n + 1) (fld Ψ x₁ σ₁)) σ₂ t
    have A' : ∀ᵐ x₂ : E3, ∀ t : Spin n, ∀ᵐ y : Pos n,
        wf (fld Ψ x₁ σ₁) (Fin.cons σ₂ t) (Fin.cons x₂ y)
          = k2 * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ t)) (Fin.cons x₁ (Fin.cons x₂ y)) :=
      ae_all_iff.2 fun t => ae_cons1 (m := n) (Q := fun z => wf (fld Ψ x₁ σ₁) (Fin.cons σ₂ t) z
        = k2 * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ t)) (Fin.cons x₁ z)) (hA (Fin.cons σ₂ t))
    have C' : ∀ᵐ x₂ : E3, ∀ t : Spin n, ∀ᵐ y : Pos n,
        wf (fld (R (n + 2) Ψ) x₁ σ₁) (Fin.cons σ₂ t) (Fin.cons x₂ y)
          = k2 * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ t)) (Fin.cons x₁ (Fin.cons x₂ y)) :=
      ae_all_iff.2 fun t => ae_cons1 (m := n)
        (Q := fun z => wf (fld (R (n + 2) Ψ) x₁ σ₁) (Fin.cons σ₂ t) z
          = k2 * wf (R (n + 2) Ψ) (Fin.cons σ₁ (Fin.cons σ₂ t)) (Fin.cons x₁ z))
        (hC (Fin.cons σ₂ t))
    filter_upwards [D, hloc n (fld Ψ x₁ σ₁) σ₂, F, A', C', hG1, hL1] with
      x₂ hD hE hF hA' hC' hG2 hL2
    obtain ⟨b, hb1, hb2⟩ := hL2
    have eb : b = fld (fld Ψ x₁ σ₁) x₂ σ₂ := by
      refine sec_ext_wf fun t => ?_
      filter_upwards [hb1 t, hD t, hA' t, hG2] with y h1 h2 h3 h4
      have h5 : g t (Fin.cons (unshear (x₁, x₂)).1 (Fin.cons (unshear (x₁, x₂)).2 y))
          = k1 * k2 * wf Ψ (Fin.cons σ₁ (Fin.cons σ₂ t)) (Fin.cons x₁ (Fin.cons x₂ y)) := h4 t
      rw [h1, h5, h2, h3, mul_assoc]
    filter_upwards [hb2 s, hF s, hC' s] with y h1 h2 h3
    intro m0 m1
    have m0' : x₁ ∈ J := m0
    have m1' : x₂ ∈ J := m1
    have h4 : h s (ofPair (Fin.cons x₁ (Fin.cons x₂ y))) = (γ : ℂ) * wf (R n b) s y := h1
    have e1 : R n b = fld (R (n + 1) (fld Ψ x₁ σ₁)) x₂ σ₂ := by
      rw [eb, hE (hJU _ m1')]
    rw [h4, e1, h2, ← hB (hJU _ m0'), h3]
    ring
  have hfin := ae_of_ae3 hQm main
  refine ((mp_pairL n).quasiMeasurePreserving.ae hfin).mono fun z hz m0 m1 => ?_
  have e : ofPair (pairL n z) = z := (pairL n).symm_apply_apply z
  have := hz m0 m1
  rw [e] at this
  exact this

end Results.Wall.MakePairAux

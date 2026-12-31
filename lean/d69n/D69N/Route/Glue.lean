/-
D69N formalization, the route to `WitnessHartree`: node A2, gluing.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Node A2: gluing

For a group `S` of `k` among `n` electrons, `glue S h y z` is the configuration equal to `y` on `S`
(in increasing order) and to `z` outside.  This file proves `A2_Glue`:

* the gluing map on spins, `(Fin k → Fin 2) × ({j // j ∉ S} → Fin 2) → (Fin n → Fin 2)`, is a
  bijection (`glueEquiv`);
* gluing positions, `(Pos k × ({j // j ∉ S} → E3)) → Pos n`, is a measure preserving measurable
  equivalence (`gluePos`, `measurePreserving_gluePos`);
* hence for integrable spinful `F`,
  `∑_s ∫ F_s = ∑_{t'} ∫ dz ∑_t ∫ dy F_{glue t t'}(glue y z)` (`glue_integral`, Fubini).

The measurable equivalence is built from the sum decomposition `Fin k ⊕ {j // j ∉ S} ≃ Fin n`
(`glueSumEquiv`), which keeps the index sets `Fin k` and `{j // j ∉ S}`; this avoids the two
competing `Fintype` instances on `↥S`.  The bijection on spins reuses `glueEquiv`, the same
gluing as an ordinary equivalence.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n k : ℕ}

/-! ## The gluing as an ordinary equivalence (for the spin bijection) -/

/-- `Equiv.piCongrLeft` on a constant family is just reindexing: no transport of the fibre. -/
theorem piCongrLeft_const {α ι ι' : Type*} (e : ι ≃ ι') (f : ι → α) (b : ι') :
    Equiv.piCongrLeft (fun _ => α) e f b = f (e.symm b) := by
  rw [Equiv.piCongrLeft_apply_eq_cast]; exact eq_of_heq (cast_heq _ _)

/-- The gluing `(inside, outside) ↦ configuration` on an arbitrary type, as an equivalence. -/
def glueEquiv (S : Finset (Fin n)) (h : S.card = k) (α : Type) :
    ((Fin k → α) × ({j // j ∉ S} → α)) ≃ (Fin n → α) :=
  (Equiv.prodCongr (Equiv.piCongrLeft (fun _ : {x // x ∈ S} => α) (S.orderIsoOfFin h).toEquiv)
      (Equiv.refl _)).trans
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => α).symm

theorem glueEquiv_apply (S : Finset (Fin n)) (h : S.card = k) {α : Type}
    (p : (Fin k → α) × ({j // j ∉ S} → α)) :
    glueEquiv S h α p = glue S h p.1 p.2 := by
  funext j
  simp only [glueEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Equiv.piEquivPiSubtypeProd_symm_apply, Prod.map_fst, Prod.map_snd, id_eq, glue]
  split
  · exact piCongrLeft_const _ _ _
  · rfl

/-! ## The gluing on positions as a measure preserving measurable equivalence -/

/-- `MeasurableEquiv.piCongrLeft` on a constant family is reindexing. -/
theorem mPiCongrLeft_const {ι ι' : Type*} (e : ι ≃ ι') (f : ι → E3) (b : ι') :
    MeasurableEquiv.piCongrLeft (fun _ => E3) e f b = f (e.symm b) := by
  rw [MeasurableEquiv.coe_piCongrLeft]; exact piCongrLeft_const e f b

/-- The reindexing `Fin k ⊕ {j // j ∉ S} ≃ Fin n`: the first `k` coordinates are the elements of
`S` in increasing order, the rest are the complement. -/
def glueSumEquiv (S : Finset (Fin n)) (h : S.card = k) : (Fin k ⊕ {j // j ∉ S}) ≃ Fin n :=
  (Equiv.sumCongr (S.orderIsoOfFin h).toEquiv (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))

/-- The gluing on positions as a measurable equivalence.  Built from the sum decomposition, which
keeps the index sets `Fin k` and `{j // j ∉ S}` and so avoids the two competing `Fintype`
instances on `↥S`. -/
noncomputable def gluePos (S : Finset (Fin n)) (h : S.card = k) :
    (Pos k × ({j // j ∉ S} → E3)) ≃ᵐ Pos n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ {j // j ∉ S} => E3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) (glueSumEquiv S h))

theorem gluePos_apply (S : Finset (Fin n)) (h : S.card = k)
    (p : Pos k × ({j // j ∉ S} → E3)) : gluePos S h p = glue S h p.1 p.2 := by
  funext j
  show MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) (glueSumEquiv S h)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ {j // j ∉ S} => E3)).symm p) j
    = glue S h p.1 p.2 j
  rw [mPiCongrLeft_const, MeasurableEquiv.coe_sumPiEquivProdPi_symm, glue]
  simp only [glueSumEquiv, Equiv.symm_trans_apply]
  split
  · rename_i hj
    rw [Equiv.sumCompl_symm_apply_of_pos hj]
    rfl
  · rename_i hj
    rw [Equiv.sumCompl_symm_apply_of_neg hj]
    rfl

theorem measurePreserving_gluePos (S : Finset (Fin n)) (h : S.card = k) :
    MeasurePreserving (gluePos S h) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) (glueSumEquiv S h)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ {j // j ∉ S} => E3))

/-! ## Fubini along the gluing -/

/-- Gluing carries an integrable function to an integrable function of the two blocks. -/
theorem glue_integrable_prod (S : Finset (Fin n)) (h : S.card = k) {G : Pos n → ℂ}
    (hG : Integrable G) :
    Integrable (fun p : Pos k × ({j // j ∉ S} → E3) => G (glue S h p.1 p.2)) := by
  have h0 := ((measurePreserving_gluePos S h).integrable_comp_emb
    (gluePos S h).measurableEmbedding).mpr hG
  simpa only [Function.comp_def, gluePos_apply] using h0

/-- Fubini along the gluing: `∫ x, G x = ∫ dz ∫ dy G(glue y z)` for integrable `G`. -/
theorem glue_integral (S : Finset (Fin n)) (h : S.card = k) {G : Pos n → ℂ}
    (hG : Integrable G) : ∫ x, G x = ∫ z, ∫ y, G (glue S h y z) := by
  rw [← (measurePreserving_gluePos S h).integral_comp' G]
  simp only [gluePos_apply]
  rw [Measure.volume_eq_prod]
  exact integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact glue_integrable_prod S h hG)

/-- The inner integral `z ↦ ∫ dy G(glue y z)` is itself integrable. -/
theorem glue_integrable_outer (S : Finset (Fin n)) (h : S.card = k) {G : Pos n → ℂ}
    (hG : Integrable G) :
    Integrable (fun z : {j // j ∉ S} → E3 => ∫ y : Pos k, G (glue S h y z)) := by
  have hGp : Integrable (fun p : Pos k × ({j // j ∉ S} → E3) => G (glue S h p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact glue_integrable_prod S h hG
  exact hGp.swap.integral_prod_left

/-- **A2, gluing.**  For a group `S` of `k` among `n` electrons the map `(inside, outside) ↦`
configuration is a bijection on spins and a measure preserving measurable equivalence on
positions, and `∑_s ∫ F_s = ∑_{t'} ∫ dz ∑_t ∫ dy F_{glue t t'}(glue y z)` for integrable `F`. -/
theorem A2_Glue_holds : A2_Glue := by
  intro n k S h
  refine ⟨?_, ⟨gluePos S h, gluePos_apply S h, measurePreserving_gluePos S h⟩, ?_⟩
  · have he : (fun p : (Fin k → Fin 2) × ({j // j ∉ S} → Fin 2) => glue S h p.1 p.2)
        = ⇑(glueEquiv S h (Fin 2)) := funext fun p => (glueEquiv_apply S h p).symm
    rw [he]; exact (glueEquiv S h (Fin 2)).bijective
  · intro F hF
    calc ∑ s, ∫ x, F s x
        = ∑ p : (Fin k → Fin 2) × ({j // j ∉ S} → Fin 2),
            ∫ x, F (glueEquiv S h (Fin 2) p) x :=
          (Equiv.sum_comp (glueEquiv S h (Fin 2)) fun s => ∫ x, F s x).symm
      _ = ∑ t', ∑ t, ∫ x, F (glue S h t t') x := by
          rw [Fintype.sum_prod_type_right]; simp only [glueEquiv_apply]
      _ = ∑ t', ∑ t, ∫ z, ∫ y, F (glue S h t t') (glue S h y z) :=
          Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ =>
            glue_integral S h (hF (glue S h t t'))
      _ = ∑ t', ∫ z, ∑ t, ∫ y, F (glue S h t t') (glue S h y z) :=
          Finset.sum_congr rfl fun t' _ => (integral_finsetSum Finset.univ
            fun t _ => glue_integrable_outer S h (hF (glue S h t t'))).symm

end D69N

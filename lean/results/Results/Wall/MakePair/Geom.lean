import Results.Wall.Defs

/-! Package A39: the pair coordinates, Fubini in `(x, c, y)` and the permutation of the
spectators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn L2Spin AntisymL2)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n : ℕ}

/-- Two vectors with the same function are equal. -/
theorem sec_ext_wf {m : ℕ} {a b : Sec m} (h : ∀ s, ∀ᵐ x, wf a s x = wf b s x) : a = b :=
  Subtype.ext (PiLp.ext fun s => Lp.ext (h s))

/-- The function of a vector is strongly measurable. -/
theorem stronglyMeasurable_wf {m : ℕ} (a : Sec m) (s : Spin m) : StronglyMeasurable (wf a s) :=
  Lp.stronglyMeasurable _

/-- The function of a vector is in `L²`. -/
theorem memLp_wf {m : ℕ} (a : Sec m) (s : Spin m) : MemLp (wf a s) 2 volume :=
  Lp.memLp _

/-! ### `(x, c, y)` as a product -/

/-- `((x, c), y) ↦ (x, c, y)`. -/
def e2 (n : ℕ) : ((E3 × E3) × Pos n) ≃L[ℝ] Pos (n + 2) :=
  ((ContinuousLinearEquiv.prodAssoc ℝ E3 E3 (Pos n)).trans
    ((ContinuousLinearEquiv.refl ℝ E3).prodCongr
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3))).trans
        (Fin.consEquivL ℝ fun _ : Fin (n + 2) => E3)

/-- `e2` is `Fin.cons` twice. -/
theorem e2_apply (p : E3 × E3) (y : Pos n) : e2 n (p, y) = Fin.cons p.1 (Fin.cons p.2 y) := rfl

/-- `Fin.consEquivL` preserves the measure. -/
theorem mp_cons (m : ℕ) :
    MeasurePreserving (Fin.consEquivL ℝ fun _ : Fin (m + 1) => E3)
      (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0).symm
  have e : ⇑(Fin.consEquivL ℝ fun _ : Fin (m + 1) => E3)
      = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0).symm := by
    funext p
    change Fin.cons p.1 p.2 = Fin.insertNth (α := fun _ : Fin (m + 1) => E3) 0 p.1 p.2
    rw [Fin.insertNth_zero']
  rw [e]
  exact h

/-- `e2` preserves the measure. -/
theorem mp_e2 (n : ℕ) : MeasurePreserving (e2 n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (E3 × E3) × Pos n ≃ᵐ E3 × E3 × Pos n)
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have h2 : MeasurePreserving
      (Prod.map (id : E3 → E3) (Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3))
      (volume.prod (volume.prod volume)) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (mp_cons n)
  exact (mp_cons (n + 1)).comp (h2.comp h1)

/-- Almost every `(x, c)` and almost every `y`. -/
theorem ae_cons2 {Q : Pos (n + 2) → Prop} (h : ∀ᵐ z, Q z) :
    ∀ᵐ p : E3 × E3, ∀ᵐ y : Pos n, Q (Fin.cons p.1 (Fin.cons p.2 y)) :=
  Measure.ae_ae_of_ae_prod ((mp_e2 n).quasiMeasurePreserving.ae h)

/-- Fubini in `(x, c)` and `y`. -/
theorem fubini2 {G : Pos (n + 2) → ℝ} (hG : Integrable G) :
    (∀ᵐ p : E3 × E3, Integrable fun y : Pos n => G (Fin.cons p.1 (Fin.cons p.2 y))) ∧
      Integrable (fun p : E3 × E3 => ∫ y : Pos n, G (Fin.cons p.1 (Fin.cons p.2 y))) ∧
      ∫ p : E3 × E3, ∫ y : Pos n, G (Fin.cons p.1 (Fin.cons p.2 y)) = ∫ z, G z := by
  have h : Integrable (fun q => G (e2 n q)) (volume.prod volume) :=
    (mp_e2 n).integrable_comp_of_integrable hG
  refine ⟨h.prod_right_ae, h.integral_prod_left, ?_⟩
  rw [← (mp_e2 n).integral_comp (e2 n).toHomeomorph.measurableEmbedding G]
  exact (integral_prod _ h).symm

/-- A measurable property that holds for a.e. `x₁`, a.e. `x₂` and a.e. `y` holds a.e. -/
theorem ae_of_ae3 {Q : Pos (n + 2) → Prop} (hm : MeasurableSet {x | Q x})
    (h : ∀ᵐ x₁ : E3, ∀ᵐ x₂ : E3, ∀ᵐ y : Pos n, Q (Fin.cons x₁ (Fin.cons x₂ y))) :
    ∀ᵐ x, Q x := by
  have hm1 : MeasurableSet {q : E3 × Pos (n + 1) | Q (Fin.cons q.1 q.2)} :=
    (Fin.consEquivL ℝ fun _ : Fin (n + 2) => E3).continuous.measurable hm
  have h1 : ∀ᵐ q : E3 × Pos (n + 1) ∂volume.prod volume, Q (Fin.cons q.1 q.2) := by
    refine (Measure.ae_prod_iff_ae_ae hm1).2 ?_
    filter_upwards [h] with x₁ hx
    have hm2 : MeasurableSet {q : E3 × Pos n | Q (Fin.cons x₁ (Fin.cons q.1 q.2))} :=
      ((continuous_const.finCons
        (Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3).continuous).measurable
          (f := fun q : E3 × Pos n => (Fin.cons x₁ (Fin.cons q.1 q.2) : Pos (n + 2)))) hm
    have h2 : ∀ᵐ q : E3 × Pos n ∂volume.prod volume, Q (Fin.cons x₁ (Fin.cons q.1 q.2)) :=
      (Measure.ae_prod_iff_ae_ae hm2).2 hx
    have h3 := (mp_cons n).symm
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => E3).toHomeomorph.toMeasurableEquiv
    refine (h3.quasiMeasurePreserving.ae h2).mono fun y hy => ?_
    have e : (Fin.cons (y 0) (Fin.tail y) : Pos (n + 1)) = y := Fin.cons_self_tail y
    change Q (Fin.cons x₁ (Fin.cons (y 0) (Fin.tail y))) at hy
    rwa [e] at hy
  have h4 := (mp_cons (n + 1)).symm
    (Fin.consEquivL ℝ fun _ : Fin (n + 2) => E3).toHomeomorph.toMeasurableEquiv
  refine (h4.quasiMeasurePreserving.ae h1).mono fun x hx => ?_
  change Q (Fin.cons (x 0) (Fin.tail x)) at hx
  rwa [Fin.cons_self_tail] at hx

/-! ### The pair coordinates -/

/-- `(x, c) ↦ (c + x/2, c - x/2)`. -/
def shear (p : E3 × E3) : E3 × E3 := (p.2 + (1 / 2 : ℝ) • p.1, p.2 - (1 / 2 : ℝ) • p.1)

/-- The shear preserves the measure. -/
theorem mp_shear : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (fun p : E3 × E3 => (p.1, p.2 - (1 / 2 : ℝ) • p.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun x c => c - (1 / 2 : ℝ) • x)
      (MeasurePreserving.id volume) (by fun_prop) (Eventually.of_forall fun x => ?_)
    exact (measurePreserving_sub_right volume ((1 / 2 : ℝ) • x)).map_eq
  have h2 : MeasurePreserving (fun p : E3 × E3 => (p.1, p.2 + p.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun c x => x + c)
      (MeasurePreserving.id volume) (by fun_prop) (Eventually.of_forall fun c => ?_)
    exact (measurePreserving_add_right volume c).map_eq
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure E3))
    (ν := (volume : Measure E3))
  have h := h3.comp (h2.comp (h3.comp h1))
  have e : shear = Prod.swap ∘ (fun p : E3 × E3 => (p.1, p.2 + p.1)) ∘ Prod.swap ∘
      (fun p : E3 × E3 => (p.1, p.2 - (1 / 2 : ℝ) • p.1)) := by
    funext p
    simp only [shear, Function.comp_apply, Prod.swap_prod_mk, Prod.mk.injEq, and_true]
    module
  rw [e]
  exact h

/-- The inverse of `toPair`. -/
def ofPair (x : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons (x 0 - x 1) (Fin.cons ((1 / 2 : ℝ) • (x 0 + x 1)) fun a => x a.succ.succ)

/-- `toPair` as a linear equivalence. -/
def pairL (n : ℕ) : Pos (n + 2) ≃L[ℝ] Pos (n + 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toPair
      invFun := ofPair
      map_add' := fun z w => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, Fin.cons_zero, Pi.add_apply]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, Fin.cons_succ, Fin.cons_zero, Pi.add_apply]
          module
        · simp only [toPair, Fin.cons_succ, Pi.add_apply]
      map_smul' := fun c z => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, Fin.cons_zero, Pi.smul_apply, RingHom.id_apply]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, Fin.cons_succ, Fin.cons_zero, Pi.smul_apply, RingHom.id_apply]
          module
        · simp only [toPair, Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]
      left_inv := fun z => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, ofPair, Fin.cons_zero, Fin.cons_one]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, ofPair, Fin.cons_succ, Fin.cons_zero, Fin.cons_one]
          rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl]
          module
        · simp only [toPair, ofPair, Fin.cons_succ]
      right_inv := fun x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, ofPair, Fin.cons_zero, Fin.cons_one]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, ofPair, Fin.cons_succ, Fin.cons_zero, Fin.cons_one]
          rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl]
          module
        · simp only [toPair, ofPair, Fin.cons_succ] }

/-- `pairL` is `toPair`. -/
theorem pairL_apply (z : Pos (n + 2)) : pairL n z = toPair z := rfl

/-- The inverse of `pairL` is `ofPair`. -/
theorem pairL_symm_apply (x : Pos (n + 2)) : (pairL n).symm x = ofPair x := rfl

/-- `toPair` in the product coordinates. -/
theorem toPair_e2 (p : E3 × E3) (y : Pos n) : toPair (e2 n (p, y)) = e2 n (shear p, y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

/-- `toPair` preserves the measure. -/
theorem mp_pairL (n : ℕ) : MeasurePreserving (pairL n) volume volume := by
  have h1 : MeasurePreserving (Prod.map shear (id : Pos n → Pos n)) volume volume :=
    mp_shear.prod (MeasurePreserving.id volume)
  have h2 := (mp_e2 n).symm (e2 n).toHomeomorph.toMeasurableEquiv
  have h := (mp_e2 n).comp (h1.comp h2)
  have e : ⇑(pairL n) = ⇑(e2 n) ∘ Prod.map shear id ∘
      ⇑(e2 n).toHomeomorph.toMeasurableEquiv.symm := by
    funext z
    rw [pairL_apply]
    have hz : e2 n ((e2 n).symm z) = z := (e2 n).apply_symm_apply z
    conv_lhs => rw [← hz]
    exact toPair_e2 _ _
  rw [e]
  exact h

/-! ### Permutations of the spectators -/

/-- `liftP π` as a permutation. -/
def liftE (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, π))

/-- `liftE` is `liftP`. -/
theorem coe_liftE (π : Equiv.Perm (Fin n)) : ⇑(liftE π) = liftP π := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftE, liftP]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [liftE, liftP]
  · simp [liftE, liftP]

/-- The sign does not change. -/
theorem sign_liftE (π : Equiv.Perm (Fin n)) : Equiv.Perm.sign (liftE π) = Equiv.Perm.sign π := by
  simp [liftE, Equiv.Perm.decomposeFin.symm_sign]

/-- `toPair` commutes with permutations of the spectators. -/
theorem toPair_liftP (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) :
    toPair (z ∘ liftP π) = toPair z ∘ liftP π := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [toPair, liftP]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [toPair, liftP]
  · simp [toPair, liftP]

/-! ### Integrability -/

/-- A bounded measurable function times `|ψ|²` is integrable. -/
theorem integrable_bdd_sq {m : ℕ} {F : Pos m → ℝ} {ψ : Pos m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (hψ : MemLp ψ 2 volume) :
    Integrable fun x => F x * ‖ψ x‖ ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  refine h.bdd_mul (c := C) hF.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC x

/-- `|ψ|²` is integrable. -/
theorem integrable_sq {m : ℕ} {ψ : Pos m → ℂ} (hψ : MemLp ψ 2 volume) :
    Integrable fun x => ‖ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ

/-- The number of electrons in `U` is measurable. -/
theorem measurable_cnt {m : ℕ} {U : Set E3} (hU : MeasurableSet U) :
    Measurable fun x : Pos m => cnt U x := by
  unfold cnt
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_pi_apply i)

/-- The number of electrons in `U` is between `0` and `m`. -/
theorem cnt_nonneg {m : ℕ} (U : Set E3) (x : Pos m) : 0 ≤ cnt U x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The number of electrons in `U` is at most `m`. -/
theorem cnt_le {m : ℕ} (U : Set E3) (x : Pos m) : cnt U x ≤ m := by
  have h : cnt U x ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  simpa using h

/-- A larger region has more electrons. -/
theorem cnt_mono {m : ℕ} {U V : Set E3} (h : U ⊆ V) (x : Pos m) : cnt U x ≤ cnt V x :=
  Finset.sum_le_sum fun _ _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

/-- `cnt² |ψ|²` is integrable. -/
theorem integrable_cnt_sq {m : ℕ} {U : Set E3} (hU : MeasurableSet U) {ψ : Pos m → ℂ}
    (hψ : MemLp ψ 2 volume) : Integrable fun x => cnt U x ^ 2 * ‖ψ x‖ ^ 2 :=
  integrable_bdd_sq ((measurable_cnt hU).pow_const 2) (C := (m : ℝ) ^ 2)
    (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (cnt_nonneg U x) (cnt_le U x) 2) hψ

end Results.Wall.MakePairAux

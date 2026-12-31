import Results.Wall.Lift.Jacobian
import Results.Wall.Lift.Remote
import Results.Wall.Lift.Approx

/-! Package A38: the flow `z ↦ z + t V(z)` and its unitary action on `L²(x, c, y)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
open D69N (E3 Pos Spin partialDeriv IsTestFunction)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n : ℕ} {ρ : ℝ} {v : E3 → E3} {w : E3 × E3}

/-- The vector field: `w` in `(x, c)` and `v` on every spectator. -/
def vf (w : E3 × E3) (v : E3 → E3) (z : Pos (n + 2)) : Pos (n + 2) :=
  splitE n (w, fun a => v (spec z a))

/-- The flow. -/
def flow (w : E3 × E3) (v : E3 → E3) (t : ℝ) : Pos (n + 2) → Pos (n + 2) :=
  zmap (fun p => p + t • w) (mot v t)

/-- The Jacobian factor. -/
def jacv (v : E3 → E3) (t : ℝ) (z : Pos (n + 2)) : ℝ := ∏ a : Fin n, jac (mot v t) (spec z a)

/-- Half the divergence. -/
def hdiv (v : E3 → E3) (z : Pos (n + 2)) : ℝ := ∑ a : Fin n, tr3 (fderiv ℝ v (spec z a)) / 2

/-- The spectators of the split variables. -/
theorem spec_splitE (p : E3 × E3) (y : Pos n) : spec (splitE n (p, y)) = y := by
  rw [splitE_apply]
  rfl

/-- The flow is `z + t V(z)`. -/
theorem flow_eq (t : ℝ) (z : Pos (n + 2)) : flow w v t z = z + t • vf w v z := by
  obtain ⟨⟨p, y⟩, rfl⟩ := (splitE n).surjective z
  rw [flow, zmap_splitE, vf, spec_splitE, splitE_apply, splitE_apply, splitE_apply]
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · rfl
  · rfl
  · rfl

/-- The derivative of the flow is block diagonal and its determinant is that of the motions. -/
theorem hasFDerivAt_flow {R : ℝ} (h : Field3 R v) (t : ℝ) (z : Pos (n + 2)) :
    ∃ D : Pos (n + 2) →L[ℝ] Pos (n + 2), HasFDerivAt (flow w v t) D z ∧
      |D.det| = jacv v t z ^ 2 := by
  set L : Fin (n + 2) → E3 →L[ℝ] E3 := Fin.cons (ContinuousLinearMap.id ℝ E3)
    (Fin.cons (ContinuousLinearMap.id ℝ E3) fun a => fderiv ℝ (mot v t) (spec z a)) with hL
  set D : Pos (n + 2) →L[ℝ] Pos (n + 2) :=
    ContinuousLinearMap.pi fun i => L i ∘L ContinuousLinearMap.proj i with hD
  refine ⟨D, ?_, ?_⟩
  · refine hasFDerivAt_pi.2 fun i => ?_
    set mm : Fin (n + 2) → E3 → E3 := Fin.cons (fun x => x + t • w.1)
      (Fin.cons (fun c => c + t • w.2) fun _ => mot v t) with hmm
    have e : (fun z => flow w v t z i) = fun z => mm i (z i) := by
      funext z'
      rw [flow_eq]
      obtain ⟨⟨p, y⟩, rfl⟩ := (splitE n).surjective z'
      rw [vf, spec_splitE, splitE_apply, splitE_apply]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
      · rfl
      · rfl
      · rfl
    have hm : HasFDerivAt (mm i) (L i) (z i) := by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
      · exact (hasFDerivAt_id (z 0)).add_const _
      · exact (hasFDerivAt_id (z (Fin.succ 0))).add_const _
      · exact (hasFDerivAt_mot h t (z a.succ.succ)).differentiableAt.hasFDerivAt
    rw [e]
    exact hm.comp z (hasFDerivAt_apply i z)
  · have e : D.det = ∏ i, (L i).det := by
      change LinearMap.det (LinearMap.pi fun i => (L i : E3 →ₗ[ℝ] E3).comp (LinearMap.proj i)) = _
      exact LinearMap.det_pi _
    rw [e, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 : (L 0).det = 1 := by simp [hL, ContinuousLinearMap.det]
    have h1 : (L (Fin.succ 0)).det = 1 := by simp [hL, ContinuousLinearMap.det]
    rw [h0, h1, one_mul, one_mul, Finset.abs_prod, jacv, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [jac, Real.sq_sqrt (abs_nonneg _)]
    rfl

/-- The properties of the flow for one small time. -/
structure Good (R : ℝ) (v : E3 → E3) (t : ℝ) : Prop where
  field : Field3 R v
  motion : IsMotion (Metric.ball 0 R) (mot v t)

/-- Small times are good. -/
theorem exists_good {R : ℝ} (h : Field3 R v) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| ≤ t₀ → Good R v t := by
  obtain ⟨L, hL0, -, hL⟩ := h.bounds
  refine ⟨(2 * L + 1)⁻¹, inv_pos.2 (by linarith), fun t ht => ⟨h, isMotion_mot h hL ?_⟩⟩
  refine (mul_le_mul_of_nonneg_right ht hL0).trans ?_
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

/-- The flow is a bijection. -/
theorem bijective_flow {R : ℝ} {t : ℝ} (h : Good R v t) :
    Function.Bijective (flow (n := n) w v t) := by
  have e : flow (n := n) w v t = splitE n ∘
      Prod.map (fun p => p + t • w) (Pi.map fun _ : Fin n => mot v t) ∘ (splitE n).symm := rfl
  rw [e]
  exact (splitE n).bijective.comp
    (((AddGroup.addRight_bijective (t • w)).prodMap
      (Function.Bijective.piMap fun _ => h.motion.bij)).comp (splitE n).symm.bijective)

/-- Translations of `(x, c)` preserve the volume. -/
theorem measurePreserving_shift (a : E3 × E3) :
    MeasurePreserving (fun p : E3 × E3 => p + a) volume volume :=
  (measurePreserving_add_right (volume : Measure E3) a.1).prod
    (measurePreserving_add_right (volume : Measure E3) a.2)

/-- The flow preserves null sets. -/
theorem qmp_flow {R : ℝ} {t : ℝ} (h : Good R v t) :
    QuasiMeasurePreserving (flow (n := n) w v t) volume volume :=
  qmp_zmap (measurePreserving_shift (t • w)).quasiMeasurePreserving h.motion

/-- The Jacobian factor is positive. -/
theorem jacv_pos {R : ℝ} {t : ℝ} (h : Good R v t) (z : Pos (n + 2)) : 0 < jacv v t z :=
  Finset.prod_pos fun _ _ => jac_pos h.motion _

/-- The Jacobian factor is continuous. -/
theorem continuous_jacv {R : ℝ} {t : ℝ} (h : Good R v t) :
    Continuous (jacv (n := n) v t) :=
  continuous_finsetProd _ fun a _ =>
    (continuous_jac h.motion).comp (continuous_apply a.succ.succ)

/-- **Change of variables** along the flow. -/
theorem integral_flow {R : ℝ} {t : ℝ} (h : Good R v t) (g : Pos (n + 2) → ℂ) :
    ∫ z, jacv v t z ^ 2 • g (flow w v t z) = ∫ z, g z := by
  choose D hD hdet using fun z => hasFDerivAt_flow (w := w) h.field t z
  have H := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Pos (n + 2)))
    MeasurableSet.univ (fun z _ => (hD z).hasFDerivWithinAt) (bijective_flow h).1.injOn g
  rw [Set.image_univ_of_surjective (bijective_flow h).2, setIntegral_univ, setIntegral_univ] at H
  rw [H]
  simp only [hdet]

/-- The same for integrability. -/
theorem integrable_flow {R : ℝ} {t : ℝ} (h : Good R v t) {g : Pos (n + 2) → ℝ}
    (hg : Integrable g) : Integrable fun z => jacv v t z ^ 2 * g (flow w v t z) := by
  choose D hD hdet using fun z => hasFDerivAt_flow (w := w) h.field t z
  have H := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (Pos (n + 2)))
    MeasurableSet.univ (fun z _ => (hD z).hasFDerivWithinAt) (bijective_flow h).1.injOn g
  rw [Set.image_univ_of_surjective (bijective_flow h).2, integrableOn_univ, integrableOn_univ] at H
  have := H.1 hg
  simpa only [hdet, smul_eq_mul] using this

/-- The unitary action on functions. -/
def act (w : E3 × E3) (v : E3 → E3) (t : ℝ) (g : Pos (n + 2) → ℂ) : Pos (n + 2) → ℂ := fun z =>
  (jacv v t z : ℂ) * g (flow w v t z)

/-- The action keeps `L²`. -/
theorem memLp_act {R : ℝ} {t : ℝ} (h : Good R v t) {g : Pos (n + 2) → ℂ}
    (hg : MemLp g 2 volume) : MemLp (act w v t g) 2 volume := by
  have hm : AEStronglyMeasurable (act w v t g) volume :=
    (Complex.continuous_ofReal.comp (continuous_jacv h)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_flow h))
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have := integrable_flow (w := w) h
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)
  refine this.congr (Eventually.of_forall fun z => ?_)
  change jacv v t z ^ 2 * ‖g (flow w v t z)‖ ^ 2 = ‖act w v t g z‖ ^ 2
  rw [act, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jacv_pos h z).le, mul_pow]

/-- The action is unitary. -/
theorem integral_act {R : ℝ} {t : ℝ} (h : Good R v t) (g g' : Pos (n + 2) → ℂ) :
    ∫ z, inner ℂ (act w v t g z) (act w v t g' z) = ∫ z, inner ℂ (g z) (g' z) := by
  rw [← integral_flow (w := w) h fun z => inner ℂ (g z) (g' z)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [act, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_pow]
  ring

/-- The action on the Hilbert space. -/
def actL {R : ℝ} {t : ℝ} (h : Good R v t) (w : E3 × E3) (a : ZL r n) : ZL r n :=
  WithLp.toLp 2 fun l => (memLp_act (w := w) h (Lp.memLp (a l))).toLp _

/-- The values of `actL`. -/
theorem coe_actL {R : ℝ} {t : ℝ} (h : Good R v t) (a : ZL r n) (l : Lab r n) :
    (actL h w a l : Pos (n + 2) → ℂ) =ᵐ[volume] act w v t (a l) :=
  (memLp_act (w := w) h (Lp.memLp (a l))).coeFn_toLp

/-- `actL` keeps inner products. -/
theorem inner_actL {R : ℝ} {t : ℝ} (h : Good R v t) (a b : ZL r n) :
    (inner ℂ (actL h w a) (actL h w b) : ℂ) = inner ℂ a b := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L2.inner_def, L2.inner_def, ← integral_act (w := w) h (a l) (b l)]
  refine integral_congr_ae ?_
  filter_upwards [coe_actL (w := w) h a l, coe_actL (w := w) h b l] with z h1 h2
  rw [h1, h2]

/-- The action of the flow commutes with the fibrewise operator. -/
theorem comm_actL (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M) {t : ℝ}
    (h : Good (6 * ρ) v t) (a : ZL r n) (ha : TailAnti (fun l => (a l : Pos (n + 2) → ℂ))) :
    amp (fibT γ M) (actL h w a) = actL h w (amp (fibT γ M) a) := by
  have h6 : 0 < 6 * ρ := by positivity
  have hJ : Continuous (jacv (n := n) v t) := continuous_jacv h
  -- bounds of the Jacobian factor
  have hjc : Continuous (jac (mot v t)) := continuous_jac h.motion
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (6 * ρ)).exists_bound_of_continuousOn
    hjc.continuousOn
  have hC' : ∀ y, jac (mot v t) y ≤ max C 1 := fun y => by
    by_cases hy : y ∈ Metric.closedBall (0 : E3) (6 * ρ)
    · exact ((Real.le_norm_self _).trans (hC y hy)).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hy
      rw [jac_eq_one h6 h.motion hy.le]
      exact le_max_right _ _
  obtain ⟨C₂, hC₂1, hC₂⟩ := jac_inv_bdd h6 h.motion
  have hup : ∀ z : Pos (n + 2), jacv v t z ≤ max C 1 ^ n := fun z => by
    refine (Finset.prod_le_prod₀ (g := fun _ => max C 1) (fun _ _ => (jac_pos h.motion _).le)
      fun a _ => hC' _).trans (by simp)
  have hinv : ∀ z : Pos (n + 2), (jacv v t z)⁻¹ ≤ C₂ ^ n := fun z => by
    rw [jacv, ← Finset.prod_inv_distrib]
    refine (Finset.prod_le_prod₀ (g := fun _ => C₂)
      (fun _ _ => inv_nonneg.2 (jac_pos h.motion _).le) fun a _ => hC₂ _).trans (by simp)
  -- the composition without the Jacobian
  have hmem : ∀ l, MemLp (fun z => a l (flow w v t z)) 2 volume := fun l => by
    have h1 : MemLp (fun z : Pos (n + 2) => (((jacv v t z)⁻¹ : ℝ) : ℂ)) ∞ volume := by
      refine memLp_top_of_bound (Complex.continuous_ofReal.comp
        (hJ.inv₀ fun z => (jacv_pos h z).ne')).aestronglyMeasurable (C₂ ^ n)
        (Eventually.of_forall fun z => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (jacv_pos h z).le)]
      exact hinv z
    refine (h1.mul (memLp_act (w := w) h (Lp.memLp (a l)))).ae_eq (Eventually.of_forall fun z => ?_)
    change (((jacv v t z)⁻¹ : ℝ) : ℂ) * ((jacv v t z : ℂ) * a l (flow w v t z)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (jacv_pos h z).ne', Complex.ofReal_one,
      one_mul]
  set a' : ZL r n := WithLp.toLp 2 fun l => (hmem l).toLp _ with ha'
  have hcoe : ∀ l, (a' l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => a l (flow w v t z) :=
    fun l => (hmem l).coeFn_toLp
  have hq := qmp_flow (n := n) (w := w) h
  have h1 := comm_zmap hρ γ hM
    (measurePreserving_shift (t • w)).quasiMeasurePreserving h.motion a a' ha hcoe
  -- the composed function is antisymmetric
  have ha'anti : TailAnti (fun l => (a' l : Pos (n + 2) → ℂ)) := by
    intro π i s
    have hp := (D69N.measurePreserving_comp_perm (liftE π)).quasiMeasurePreserving
    filter_upwards [hp.ae (hcoe (i, s ∘ liftP π)), hcoe (i, s), hq.ae (ha π i s)] with z u1 u2 u3
    have e : flow w v t (z ∘ liftP π) = flow w v t z ∘ liftP π := by
      obtain ⟨⟨p, y⟩, rfl⟩ := (splitE n).surjective z
      rw [splitE_comp_liftP, flow, zmap_splitE, zmap_splitE, splitE_comp_liftP]
      rfl
    change (a' (i, s ∘ liftP π) : Pos (n + 2) → ℂ) (z ∘ liftP π) = _
    rw [show (a' (i, s ∘ liftP π) : Pos (n + 2) → ℂ) (z ∘ liftP π)
      = a (i, s ∘ liftP π) (flow w v t (z ∘ liftP π)) from u1, e, u2]
    exact u3
  -- multiply by the Jacobian
  set F : Pos (n + 2) → ℂ := fun z => (jacv v t z : ℂ) with hF
  have hFm : Measurable F := (Complex.continuous_ofReal.comp hJ).measurable
  have hFb : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C := ⟨max C 1 ^ n, fun z => by
    rw [hF, Complex.norm_real, Real.norm_of_nonneg (jacv_pos h z).le]
    exact hup z⟩
  have hFB : Blind ρ F := by
    refine ⟨fun π z => ?_, fun z z' hz => ?_⟩
    · have e : spec (z ∘ liftP π) = spec z ∘ π := rfl
      simp only [hF, jacv, e, Function.comp_apply]
      exact congrArg _ (Equiv.prod_comp π fun a => jac (mot v t) (spec z a))
    · change ((jacv v t z : ℝ) : ℂ) = (jacv v t z' : ℂ)
      refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
      by_cases hi : ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ
      · rw [hz.2.2 a hi]
      · rw [not_or, not_lt, not_lt] at hi
        rw [jac_eq_one h6 h.motion hi.1, jac_eq_one h6 h.motion hi.2]
  have hb : ∀ l, (actL h w a l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => F z * a' l z := by
    intro l
    filter_upwards [coe_actL (w := w) h a l, hcoe l] with z u1 u2
    rw [u1, u2]
    rfl
  have h2 := comm_mul_blind γ hM F hFm hFb hFB a' (actL h w a) ha'anti hb
  refine PiLp.ext fun l => Lp.ext ?_
  filter_upwards [h2 l, h1 l, coe_actL (w := w) h (amp (fibT γ M) a) l] with z u1 u2 u3
  rw [u1, u2, u3]
  rfl

end Results.Wall.LiftAux

/-
D69N formalization, the route to `WitnessHartree`: node H5, commutation of the projections.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.AtomProjectionsAux
public import D69N.Foundations.HydrogenTrial

/-!
# Node H5: the atomic projections `p_e`, `p_{e'}` commute

The kernel `K_e F (x) = φ(x_e) ∫ φ(z) F(x with e ↦ z) dz` only depends on the class of `F`
(`kerFun_congr`).  For a bounded measurable `F` the two iterated integrals defining
`p_e p_{e'} F` and `p_{e'} p_e F` are integrals of the same integrable function of `(w, z)`,
so they agree (`pe_comm_bdd`).  Bounded indicators span a dense subspace of `L²`, whence
`pe_commute`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n : ℕ}

theorem integrable_hyd : Integrable hyd (volume : Measure E3) := by
  have h : ∀ z : E3, hyd z = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 * ‖z - 0‖)) := fun z => by
    rw [hyd, sub_zero, one_mul, div_eq_inv_mul]
  rw [show hyd = fun z : E3 => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 * ‖z - 0‖)) from funext h]
  exact (integrable_exp_neg_mul_norm_sub (by norm_num : (0 : ℝ) < 1) 0).const_mul _

/-- The kernel of `p_e`, as a function of an arbitrary function `F`. -/
noncomputable def kerFun (e : Fin (n+1)) (F : Pos (n+1) → ℂ) (x : Pos (n+1)) : ℂ :=
  (hyd (x e) : ℂ) * ∫ z : E3, (hyd z : ℂ) * F (Function.update x e z)

/-- Almost everywhere equal functions have almost everywhere equal sections. -/
theorem update_ae (e : Fin (n+1)) {f g : Pos (n+1) → ℂ} (h : f =ᵐ[volume] g) :
    ∀ᵐ x : Pos (n+1), ∀ᵐ w : E3, f (Function.update x e w) = g (Function.update x e w) := by
  have h1 := (insert_mp e).quasiMeasurePreserving.ae h
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Pos n)))
    (ν := (volume : Measure E3))).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have h4 := (removeNth_qmp e).ae h3
  filter_upwards [h4] with x hx
  filter_upwards [hx] with w hw
  simpa only [Prod.swap, Fin.insertNth_removeNth] using hw

theorem kerFun_congr (e : Fin (n+1)) {f g : Pos (n+1) → ℂ} (h : f =ᵐ[volume] g) :
    kerFun e f =ᵐ[volume] kerFun e g := by
  filter_upwards [update_ae e h] with x hx
  simp only [kerFun]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hx] with w hw
  rw [hw]

/-- The symmetric double kernel. -/
noncomputable def kerFun2 (e e' : Fin (n+1)) (g : Pos (n+1) → ℂ) (x : Pos (n+1)) : ℂ :=
  (hyd (x e) : ℂ) * (hyd (x e') : ℂ) * ∫ w : E3, ∫ z : E3,
    (hyd w : ℂ) * (hyd z : ℂ) * g (Function.update (Function.update x e w) e' z)

theorem kerFun_kerFun {e e' : Fin (n+1)} (hne : e ≠ e') (g : Pos (n+1) → ℂ) (x : Pos (n+1)) :
    kerFun e (kerFun e' g) x = kerFun2 e e' g x := by
  simp only [kerFun, kerFun2, Function.update_of_ne hne.symm]
  have h1 : ∀ w : E3, (hyd w : ℂ) * ((hyd (x e') : ℂ) * ∫ z : E3, (hyd z : ℂ) *
      g (Function.update (Function.update x e w) e' z)) = (hyd (x e') : ℂ) *
      ∫ z : E3, (hyd w : ℂ) * (hyd z : ℂ) *
        g (Function.update (Function.update x e w) e' z) := fun w => by
    rw [← mul_assoc, mul_comm (hyd w : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  ring

theorem measurable_update2 (e e' : Fin (n+1)) (x : Pos (n+1)) :
    Measurable (fun p : E3 × E3 => Function.update (Function.update x e p.1) e' p.2) :=
  measurable_update'.comp
    ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

theorem integrable_pair {e e' : Fin (n+1)} {g : Pos (n+1) → ℂ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) (x : Pos (n+1)) :
    Integrable (fun p : E3 × E3 => (hyd p.1 : ℂ) * (hyd p.2 : ℂ) *
      g (Function.update (Function.update x e p.1) e' p.2)) (volume.prod volume) := by
  have h0 : Integrable (fun p : E3 × E3 => hyd p.1 * hyd p.2) (volume.prod volume) :=
    integrable_hyd.mul_prod integrable_hyd
  refine (h0.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((Complex.measurable_ofReal.comp (continuous_hyd.measurable.comp measurable_fst)).mul
      (Complex.measurable_ofReal.comp (continuous_hyd.measurable.comp measurable_snd))).mul
      (hg.comp (measurable_update2 e e' x))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hyd_nonneg _), Real.norm_of_nonneg (hyd_nonneg _)]
    calc hyd p.1 * hyd p.2 * ‖g _‖ ≤ hyd p.1 * hyd p.2 * C :=
          mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (hyd_nonneg _) (hyd_nonneg _))
      _ = C * (hyd p.1 * hyd p.2) := mul_comm _ _

theorem kerFun2_comm {e e' : Fin (n+1)} (hne : e ≠ e') {g : Pos (n+1) → ℂ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (x : Pos (n+1)) :
    kerFun2 e e' g x = kerFun2 e' e g x := by
  simp only [kerFun2]
  rw [mul_comm (hyd (x e) : ℂ)]
  congr 1
  have := integral_integral_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
    (f := fun w z : E3 => (hyd w : ℂ) * (hyd z : ℂ) *
      g (Function.update (Function.update x e w) e' z)) (integrable_pair hg C hC x)
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [Function.update_comm hne, mul_comm (hyd w : ℂ)]

theorem pe_ae_kerFun2 {e e' : Fin (n+1)} (hne : e ≠ e') (F : Lp ℂ 2 (volume : Measure (Pos (n+1))))
    {g : Pos (n+1) → ℂ} (hFg : ⇑F =ᵐ[volume] g) :
    ⇑(pe e (pe e' F)) =ᵐ[volume] kerFun2 e e' g := by
  have hG : ⇑(pe e' F) =ᵐ[volume] kerFun e' g := (pe_apply_ae e' F).trans (kerFun_congr e' hFg)
  have hH := pe_apply_ae e (pe e' F)
  have hH' := kerFun_congr e hG
  filter_upwards [hH, hH'] with x hx hx'
  exact hx.trans (hx'.trans (kerFun_kerFun hne g x))

theorem pe_comm_bdd {e e' : Fin (n+1)} (hne : e ≠ e')
    (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) {g : Pos (n+1) → ℂ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) (hFg : ⇑F =ᵐ[volume] g) : pe e (pe e' F) = pe e' (pe e F) := by
  refine Lp.ext ?_
  have h1 := pe_ae_kerFun2 hne F hFg
  have h2 := pe_ae_kerFun2 hne.symm F hFg
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, kerFun2_comm hne hg C hC x]

theorem pe_commute (e e' : Fin (n+1)) : Commute (pe e) (pe e') := by
  by_cases hne : e = e'
  · rw [hne]
  have key : ∀ F : Lp ℂ 2 (volume : Measure (Pos (n+1))), pe e (pe e' F) = pe e' (pe e F) := by
    refine Lp.induction (p := 2) (by norm_num) _ ?_ ?_ ?_
    · intro c s hs hμs
      refine pe_comm_bdd hne _ (g := s.indicator fun _ => c) (measurable_const.indicator hs)
        ‖c‖ (fun x => ?_) ?_
      · by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
      · rw [Lp.simpleFunc.coe_indicatorConst]
        exact indicatorConstLp_coeFn
    · intro f g hf hg _ h1 h2
      rw [map_add, map_add, map_add, map_add, h1, h2]
    · exact isClosed_eq ((pe e).continuous.comp (pe e').continuous)
        ((pe e').continuous.comp (pe e).continuous)
  exact ContinuousLinearMap.ext key

end D69N

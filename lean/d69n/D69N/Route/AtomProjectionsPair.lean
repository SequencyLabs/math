/-
D69N formalization, the route to `WitnessHartree`: node H5, second moments on the range of `p_e`.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.AtomProjectionsComm
public import D69N.Route.AtomProjectionsHilbert
public import D69N.Route.Moments
public import D69N.Foundations.CoulombWeak

/-!
# Node H5: the pair bound

For `u = p_e G`: `∫ h(x_e) |u|² = (∫ h φ²) ‖u‖²` (`weighted_pe`), and `|u|` is even in `x_e`
(`pe_abs_even`).  Hence for `u = p_e p_{e'} F` with `e ≠ e'`
`∫ |x_e - x_{e'}|² |u|² = 6 ‖u‖²` (`weighted_pair`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace D69N

variable {n : ℕ}

theorem integrable_hyd_sq : Integrable (fun y : E3 => hyd y ^ 2) := by
  have hsqeq : ∀ z : E3, hyd z ^ 2 = Real.pi⁻¹ * Real.exp (-(2 * ‖z - 0‖)) := fun z => by
    rw [hyd, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul, sub_zero]
    push_cast; rw [mul_neg, div_eq_inv_mul]
  simp_rw [hsqeq]
  exact (integrable_exp_neg_mul_norm_sub (by norm_num : (0:ℝ) < 2) 0).const_mul _

theorem weighted_embFun (e : Fin (n+1)) {g : Pos n → ℂ} (hg : MemLp g 2 volume) {h : E3 → ℝ}
    (hint : Integrable (fun y => h y * hyd y ^ 2)) :
    Integrable (fun x : Pos (n+1) => h (x e) * ‖embFun e g x‖ ^ 2) ∧
      ∫ x : Pos (n+1), h (x e) * ‖embFun e g x‖ ^ 2
        = (∫ y : E3, h y * hyd y ^ 2) * ∫ z : Pos n, ‖g z‖ ^ 2 := by
  have hgint : Integrable (fun z : Pos n => ‖g z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  set Ψ : E3 × Pos n → ℝ := fun p => h p.1 * hyd p.1 ^ 2 * ‖g p.2‖ ^ 2 with hΨ
  have hkey : ∀ x : Pos (n+1), h (x e) * ‖embFun e g x‖ ^ 2 = Ψ (msplit e x) := fun x => by
    simp only [hΨ, embFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hyd_nonneg _),
      msplit_snd]
    rw [show (msplit e x).1 = x e from by simp [msplit]]
    ring
  have hΨint : Integrable Ψ (volume.prod volume) := hint.mul_prod hgint
  simp_rw [hkey]
  refine ⟨((hsplit e).integrable_comp_emb (msplit e).measurableEmbedding).2 hΨint, ?_⟩
  rw [(hsplit e).integral_comp' Ψ, hΨ]
  exact integral_prod_mul (fun y : E3 => h y * hyd y ^ 2) (fun z : Pos n => ‖g z‖ ^ 2)

theorem norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : (∫ x, inner ℂ (u x) (u x) ∂μ) = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2] at h
  exact Complex.ofReal_injective (by simpa using h)

theorem weighted_pe (e : Fin (n+1)) (G : Lp ℂ 2 (volume : Measure (Pos (n+1)))) {h : E3 → ℝ}
    (hint : Integrable (fun y => h y * hyd y ^ 2)) :
    Integrable (fun x : Pos (n+1) => h (x e) * ‖pe e G x‖ ^ 2) ∧
      ∫ x : Pos (n+1), h (x e) * ‖pe e G x‖ ^ 2 = (∫ y : E3, h y * hyd y ^ 2) * ‖pe e G‖ ^ 2 := by
  set g := ⇑(ContinuousLinearMap.adjoint (Be e).toContinuousLinearMap G) with hgdef
  have hg : MemLp g 2 volume := Lp.memLp _
  have hae : ⇑(pe e G) =ᵐ[volume] embFun e g := coeFn_Be e _
  obtain ⟨h1, h2⟩ := weighted_embFun e hg hint
  obtain ⟨h3, h4⟩ := weighted_embFun e hg (h := fun _ => 1)
    (by simpa using integrable_hyd_sq)
  have hnorm : ‖pe e G‖ ^ 2 = ∫ z : Pos n, ‖g z‖ ^ 2 := by
    rw [norm_sq_Lp]
    have : ∫ x, ‖pe e G x‖ ^ 2 = ∫ x : Pos (n+1), 1 * ‖embFun e g x‖ ^ 2 :=
      integral_congr_ae (hae.mono fun x hx => by simp only [hx, one_mul])
    rw [this, h4]
    simp [integral_hyd_sq]
  refine ⟨h1.congr (hae.mono fun x hx => by simp only [hx]), ?_⟩
  have e1 : ∫ x : Pos (n+1), h (x e) * ‖pe e G x‖ ^ 2
      = ∫ x : Pos (n+1), h (x e) * ‖embFun e g x‖ ^ 2 :=
    integral_congr_ae (hae.mono fun x hx => by simp only [hx])
  rw [e1, h2, hnorm]

/-- The reflection `x_e ↦ -x_e` of one electron. -/
noncomputable def reflE (e : Fin (n+1)) : Pos (n+1) ≃ᵐ Pos (n+1) :=
  (msplit e).trans (((MeasurableEquiv.neg E3).prodCongr (MeasurableEquiv.refl (Pos n))).trans
    (msplit e).symm)

theorem reflE_apply (e : Fin (n+1)) (x : Pos (n+1)) :
    reflE e x = Function.update x e (-x e) := by
  have h : (msplit e).symm (-(msplit e x).1, (msplit e x).2) = Function.update x e (-x e) := by
    simp [msplit]
  exact h

theorem reflE_mp (e : Fin (n+1)) :
    MeasurePreserving (reflE e) (volume : Measure (Pos (n+1))) volume := by
  have h2 : MeasurePreserving (fun p : E3 × Pos n => (-p.1, p.2))
      (volume.prod volume : Measure (E3 × Pos n)) (volume.prod volume) :=
    (Measure.measurePreserving_neg (volume : Measure E3)).prod (MeasurePreserving.id _)
  exact (hsplit e).symm.comp (h2.comp (hsplit e))

theorem pe_abs_even (e : Fin (n+1)) (G : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    ∀ᵐ x : Pos (n+1), ‖pe e G (reflE e x)‖ = ‖pe e G x‖ := by
  have h1 := pe_apply_ae e G
  have h2 := (reflE_mp e).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  rw [hx2]
  simp only [reflE_apply, Function.update_self, Function.update_idem, hyd, norm_neg]

theorem moment_two : Integrable (fun y : E3 => ‖y‖ ^ 2 * hyd y ^ 2) ∧
    ∫ y : E3, ‖y‖ ^ 2 * hyd y ^ 2 = 3 := by
  obtain ⟨h1, h2⟩ := H7_Moments_holds.1 2
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num [Nat.factorial]

/-- `∫ |x_e - x_{e'}|² |p_e p_{e'} F|² = 6 ‖p_e p_{e'} F‖²`. -/
theorem weighted_pair {e e' : Fin (n+1)} (hne : e ≠ e')
    (F : Lp ℂ 2 (volume : Measure (Pos (n+1)))) :
    Integrable (fun x : Pos (n+1) => ‖x e - x e'‖ ^ 2 * ‖pe e (pe e' F) x‖ ^ 2) ∧
      ∫ x : Pos (n+1), ‖x e - x e'‖ ^ 2 * ‖pe e (pe e' F) x‖ ^ 2 = 6 * ‖pe e (pe e' F)‖ ^ 2 := by
  set u := pe e (pe e' F) with hu
  have hu' : u = pe e' (pe e F) := congrArg (fun T => T F) (pe_commute e e').eq
  obtain ⟨hm1, hm3⟩ := moment_two
  obtain ⟨W1i, W1⟩ := weighted_pe e (pe e' F) hm1
  obtain ⟨W2i, W2⟩ := weighted_pe e' (pe e F) hm1
  rw [← hu] at W1i W1
  rw [← hu'] at W2i W2
  rw [hm3] at W1 W2
  have hu2 : Integrable (fun x => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hCm : AEStronglyMeasurable (fun x : Pos (n+1) => inner ℝ (x e) (x e') * ‖u x‖ ^ 2)
      volume :=
    ((continuous_apply e).inner (continuous_apply e')).aestronglyMeasurable.mul
      hu2.aestronglyMeasurable
  have hCi : Integrable (fun x : Pos (n+1) => inner ℝ (x e) (x e') * ‖u x‖ ^ 2) volume := by
    refine (W1i.add W2i).mono' hCm (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_pow, norm_norm]
    have h1 : ‖inner ℝ (x e) (x e')‖ ≤ ‖x e‖ * ‖x e'‖ := norm_inner_le_norm _ _
    have h2 : ‖x e‖ * ‖x e'‖ ≤ ‖x e‖ ^ 2 + ‖x e'‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x e‖ - ‖x e'‖), norm_nonneg (x e), norm_nonneg (x e')]
    show _ ≤ ‖x e‖ ^ 2 * ‖u x‖ ^ 2 + ‖x e'‖ ^ 2 * ‖u x‖ ^ 2
    nlinarith [sq_nonneg ‖u x‖, mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖u x‖)]
  -- the cross term vanishes
  have hC0 : ∫ x : Pos (n+1), inner ℝ (x e) (x e') * ‖u x‖ ^ 2 = 0 := by
    have hmp := (reflE_mp e).integral_comp' (fun x : Pos (n+1) => inner ℝ (x e) (x e') * ‖u x‖ ^ 2)
    have hneg : ∀ᵐ x : Pos (n+1), inner ℝ (reflE e x e) (reflE e x e') * ‖u (reflE e x)‖ ^ 2
        = -(inner ℝ (x e) (x e') * ‖u x‖ ^ 2) := by
      filter_upwards [pe_abs_even e (pe e' F)] with x hx
      rw [reflE_apply, Function.update_self, Function.update_of_ne hne.symm, inner_neg_left]
      have : ‖u (Function.update x e (-x e))‖ = ‖u x‖ := by rw [← reflE_apply]; exact hx
      rw [this]; ring
    rw [integral_congr_ae hneg, integral_neg] at hmp
    linarith
  have hpt : ∀ x : Pos (n+1), ‖x e - x e'‖ ^ 2 * ‖u x‖ ^ 2 = ‖x e‖ ^ 2 * ‖u x‖ ^ 2
      + ‖x e'‖ ^ 2 * ‖u x‖ ^ 2 - 2 * (inner ℝ (x e) (x e') * ‖u x‖ ^ 2) := fun x => by
    rw [norm_sub_sq_real]; ring
  simp_rw [hpt]
  refine ⟨(W1i.add W2i).sub (hCi.const_mul 2), ?_⟩
  have hB : ∫ x : Pos (n+1), (‖x e‖ ^ 2 * ‖u x‖ ^ 2 + ‖x e'‖ ^ 2 * ‖u x‖ ^ 2
      - 2 * (inner ℝ (x e) (x e') * ‖u x‖ ^ 2))
      = (∫ x : Pos (n+1), (‖x e‖ ^ 2 * ‖u x‖ ^ 2 + ‖x e'‖ ^ 2 * ‖u x‖ ^ 2))
        - ∫ x : Pos (n+1), 2 * (inner ℝ (x e) (x e') * ‖u x‖ ^ 2) :=
    integral_sub (W1i.add W2i) (hCi.const_mul 2)
  rw [hB, integral_add W1i W2i, integral_const_mul, hC0, W1, W2]
  ring

end D69N

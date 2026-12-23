module

public import NextOrder.Locality.IMS
public import NextOrder.Locality.Glue
public import NextOrder.Locality.Periodize

/-!
# Splitting: the lower bound for the energy
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Split

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)} {φ : Pos d → ℝ} {r : ℝ}

/-- The inner parts of one orbital: the energies of the pieces `sin φ(x + v a) f` add up to at most
the energy of `sin V f`. -/
theorem tsum_dirichlet_sin_le (hQ : IsTiling v Q) (h : IsHole v φ r) {c : ℝ}
    (hc : ∀ j x, |pd φ j x| ≤ c) {f : L2 d} (hf : MemH1 (f : Pos d → ℂ)) :
    ∑' a, dirichlet (mulR (fun x => Real.sin (φ (x + v a))) f) ≤
      dirichlet (mulR (fun x => Real.sin (periodize v φ x)) f) := by
  have := hQ.countable
  obtain ⟨G, hG⟩ := hf
  have ps : ∀ {U : Pos d → ℝ}, ContDiff ℝ ∞ U → ∀ j x,
      pd (fun x => Real.sin (U x)) j x = Real.cos (U x) * pd U j x := fun {U} hU j x => by
    simp only [pd]; rw [((hU.differentiable (by simp) x).hasFDerivAt).sin.fderiv]; simp
  have key : ∀ {U : Pos d → ℝ}, ContDiff ℝ ∞ U → (∀ j x, |pd U j x| ≤ c) →
      dirichlet (mulR (fun x => Real.sin (U x)) f) = ∑ j, ∫⁻ x, ‖(Real.sin (U x) : ℂ) * G j x +
        ((Real.cos (U x) * pd U j x : ℝ) : ℂ) * f x‖ₑ ^ 2 := fun {U} hU hb => by
    have e := isWeakGradient_mulR hU.sin (c := 1) (c' := c) (fun x => Real.abs_sin_le_one _)
      (fun j x => by
        rw [ps hU, abs_mul]
        nlinarith [Real.abs_cos_le_one (U x), abs_nonneg (pd U j x), hb j x]) hG
    simp_rw [ps hU] at e
    exact dirichlet_eq e
  have hs : ∀ a, ContDiff ℝ ∞ fun x => φ (x + v a) := fun a =>
    h.smooth.comp (contDiff_id.add contDiff_const)
  have hb : ∀ a j x, |pd (fun x => φ (x + v a)) j x| ≤ c := fun a j x => by
    rw [pd_comp_add]; exact hc _ _
  rw [key (h.contDiff_periodize hQ) (h.pd_bound hc)]
  simp_rw [fun a => key (hs a) (hb a)]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_le_sum fun j _ => (tsum_lintegral_le _).trans (lintegral_mono fun x => ?_)
  by_cases hx : ∃ a, φ (x + v a) ≠ 0
  · obtain ⟨a, ha⟩ := hx
    have ha' := h.norm_lt ha
    rw [tsum_eq_single a fun b hb => ?_, h.pd_periodize_eq ha', h.periodize_eq ha', pd_comp_add]
    have h0 := h.eq_zero ha' hb
    rw [h0, pd_comp_add, pd_eq_zero_of_min h.nonneg h0]; simp
  · push Not at hx
    simp only [pd_comp_add, hx, pd_eq_zero_of_min h.nonneg (hx _)]; simp

theorem dirichlet_shift (a : Pos d) (f : L2 d) :
    dirichlet (shift a f : Pos d → ℂ) = dirichlet (f : Pos d → ℂ) := by
  rw [dirichlet_eq_fourier, dirichlet_eq_fourier]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_shift_ae a f] with ξ h
  rw [h, eNorm_smul, ← ofReal_norm]
  simp

theorem innerInf_le {ι : Type} [Countable ι] {χ ρ : Pos d → ℝ} {g : ι → L2 d} (hg : IsBessel g)
    (hρ : ∀ᵐ x, χ x ≠ 0 → ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) :
    innerInf χ ρ ≤ ∑' j, dirichlet (mulR χ (g j)) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have h0 : dirichlet (mulR χ ((0 : L2 d) : Pos d → ℂ)) = 0 := by
    refine (dirichlet_congr ?_).trans dirichlet_zero
    exact .of_forall fun x => by simp [mulR]
  rw [← tsum_comp_extend he g (fun f => dirichlet (mulR χ (f : Pos d → ℂ))) h0, innerInf]
  refine iInf_le_of_le (Function.extend e g 0) (iInf_le_of_le (hg.extend he)
    (iInf_le_of_le ?_ le_rfl))
  filter_upwards [hρ] with x hx h1
  rw [tsum_comp_extend he g (fun f => ‖f x‖ₑ ^ 2) (by simp), hx h1]

theorem gradSq_periodize_add (a : A) (x : Pos d) :
    gradSq (periodize v φ) (x + v a) = gradSq (periodize v φ) x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pd_comp_add]
  simp_rw [periodize_add]

/-- **Splitting.**  The inner plus the outer energy is at most the lowest energy plus the
localisation error `∫_Q |∇φ|² ρ`. -/
theorem inner_add_outer_le (hQ : IsTiling v Q) (h : IsHole v φ r) (hb : Metric.ball 0 r ⊆ Q)
    {c : ℝ} (hc : ∀ j x, |pd φ j x| ≤ c) (ρ : Pos d → ℝ) :
    innerInf (fun x => Real.sin (φ x)) ρ + outerInf v (fun x => Real.cos (periodize v φ x)) ρ ≤
      latInf v ρ + ∫⁻ x in Q, ENNReal.ofReal (gradSq φ x) * ENNReal.ofReal (ρ x) := by
  have := hQ.countable
  conv_rhs => rw [latInf]
  simp only [ENNReal.iInf_add]
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
  rcases eq_or_ne (∑' n, dirichlet (g n : Pos d → ℂ)) ⊤ with htop | hfin
  · rw [htop, top_add]; exact le_top
  set V := periodize v φ with hV
  have hVs : ContDiff ℝ ∞ V := h.contDiff_periodize hQ
  have hH : ∀ n, MemH1 (g n : Pos d → ℂ) := fun n =>
    dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top hfin n))
  have i1 : innerInf (fun x => Real.sin (φ x)) ρ ≤
      ∑' n, dirichlet (mulR (fun x => Real.sin (V x)) (g n)) := by
    refine (innerInf_le hg (hd.mono fun x hx _ => hx)).trans ?_
    rw [tsum_prod', tsum_comm]
    refine tsum_le_tsum fun n => le_trans (le_of_eq (tsum_congr fun a => ?_))
      (tsum_dirichlet_sin_le hQ h hc (hH n))
    have m1 : Measurable fun x => Real.sin (φ x) := h.smooth.sin.continuous.measurable
    have m2 : Measurable fun x => Real.sin (φ (x + v a)) := m1.comp (measurable_add_const _)
    have b1 : ∀ x, |Real.sin (φ x)| ≤ 1 := fun x => Real.abs_sin_le_one _
    have b2 : ∀ x, |Real.sin (φ (x + v a))| ≤ 1 := fun x => Real.abs_sin_le_one _
    have e1 := shift_mulL m2 b2 (v a) (g n)
    simp only [sub_add_cancel] at e1
    rw [← dirichlet_congr (mulL_ae m1 b1 (orbit v g (a, n))), orbit, ← e1, dirichlet_shift,
      dirichlet_congr (mulL_ae m2 b2 (g n))]
  have i2 : outerInf v (fun x => Real.cos (V x)) ρ ≤
      ∑' n, dirichlet (mulR (fun x => Real.cos (V x)) (g n)) :=
    iInf_le_of_le g (iInf_le_of_le hg (iInf_le_of_le (hd.mono fun x hx _ => hx) le_rfl))
  have hm : ∀ n, AEMeasurable fun x => ENNReal.ofReal (gradSq V x) * ‖g n x‖ₑ ^ 2 := fun n =>
    aemeasurable_gradSq_mul hVs _
  have i3 : ∑' n, ∫⁻ x, ENNReal.ofReal (gradSq V x) * ‖g n x‖ₑ ^ 2 =
      ∫⁻ x in Q, ENNReal.ofReal (gradSq φ x) * ENNReal.ofReal (ρ x) := by
    have e1 : ∀ n, ∫⁻ x, ENNReal.ofReal (gradSq V x) * ‖g n x‖ₑ ^ 2 =
        ∑' a, ∫⁻ x in Q, ENNReal.ofReal (gradSq V x) * ‖orbit v g (a, n) x‖ₑ ^ 2 := fun n => by
      rw [hQ.lintegral_eq, ← (Equiv.neg A).tsum_eq]
      refine tsum_congr fun a => lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [shift_ae (v a) (g n)] with x hx
      rw [Equiv.neg_apply, gradSq_periodize_add, orbit, hx, map_neg, sub_eq_add_neg]
    have m1 : ∀ p, AEMeasurable (fun x => ENNReal.ofReal (gradSq V x) * ‖orbit v g p x‖ₑ ^ 2)
        (volume.restrict Q) := fun p => (aemeasurable_gradSq_mul hVs _).restrict
    simp_rw [e1]
    rw [tsum_comm, ← tsum_prod' (f := fun p : A × ℕ =>
      ∫⁻ x in Q, ENNReal.ofReal (gradSq V x) * ‖orbit v g p x‖ₑ ^ 2), ← lintegral_tsum m1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem hQ.measurableSet] with x hx hxQ
    rw [ENNReal.tsum_mul_left, hx, (h.eq_on_cell hQ hb hxQ).2]
  rw [← i3, ← tsum_add]
  refine (add_le_add i1 i2).trans ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun n => ?_
  rw [add_comm]
  exact dirichlet_cos_add_sin_le hVs (h.pd_bound hc) (g n)

end Split

end NextOrder.Loc

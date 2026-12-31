import Results.Wall.TwoCharge.Newton

/-! The Coulomb energy of vector-valued charges and the cut-off energy identity. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution RealInnerProductSpace
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoCharge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Coulomb potential of a charge. -/
def pot (f : E3 → H) : E3 → H := cou ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The Coulomb energy of two charges. -/
def en (f g : E3 → H) : ℝ := ∫ x, ⟪f x, pot g x⟫

/-- Continuous and compactly supported. -/
def Charge (f : E3 → H) : Prop := Continuous f ∧ HasCompactSupport f

omit [CompleteSpace H] in
/-- The potential as an integral against the translated kernel. -/
theorem pot_eq (f : E3 → H) (x : E3) : pot f x = ∫ y, cou (x - y) • f y := by
  have h := integral_sub_left_eq_self (fun t => cou t • f (x - t)) volume x
  simp only [sub_sub_cancel] at h
  rw [h]
  rfl

omit [CompleteSpace H] in
/-- The kernel integrand of the potential is integrable. -/
theorem convEx {f : E3 → H} (hf : Charge f) (x : E3) :
    ConvolutionExistsAt cou f x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  hf.2.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_cou hf.1 x

omit [CompleteSpace H] in
/-- The potential of a charge is continuous. -/
theorem continuous_pot {f : E3 → H} (hf : Charge f) : Continuous (pot f) :=
  hf.2.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_cou hf.1

omit [CompleteSpace H] in
/-- The integrand of the energy is integrable. -/
theorem integrable_en {f g : E3 → H} (hf : Charge f) (hg : Charge g) :
    Integrable (fun x => ⟪f x, pot g x⟫) :=
  (hf.1.inner (continuous_pot hg)).integrable_of_hasCompactSupport
    (hf.2.mono fun x hx h => hx (by simp [h]))

omit [CompleteSpace H] in
theorem Charge.add {f g : E3 → H} (hf : Charge f) (hg : Charge g) : Charge (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

omit [CompleteSpace H] in
theorem Charge.smul {f : E3 → H} (hf : Charge f) (c : ℝ) : Charge (c • f) :=
  ⟨hf.1.const_smul c, hf.2.mono fun x hx h => hx (by simp [h])⟩

omit [CompleteSpace H] in
theorem Charge.sum {m : ℕ} {f : Fin m → E3 → H} (hf : ∀ j, Charge (f j)) :
    Charge (∑ j, f j) := by
  refine Finset.sum_induction f Charge (fun _ _ => Charge.add) ?_ (fun j _ => hf j)
  exact ⟨continuous_const, HasCompactSupport.zero⟩

/-- The potential is additive. -/
theorem pot_add {f g : E3 → H} (hf : Charge f) (hg : Charge g) : pot (f + g) = pot f + pot g := by
  funext x
  exact (convEx hf x).distrib_add (convEx hg x)

omit [CompleteSpace H] in
/-- The potential commutes with scalars. -/
theorem pot_smul (c : ℝ) (f : E3 → H) : pot (c • f) = c • pot f :=
  convolution_smul

theorem en_add_right {f g h : E3 → H} (hf : Charge f) (hg : Charge g) (hh : Charge h) :
    en f (g + h) = en f g + en f h := by
  unfold en
  rw [← integral_add (integrable_en hf hg) (integrable_en hf hh), pot_add hg hh]
  simp [inner_add_right]

theorem en_add_left {f g h : E3 → H} (hf : Charge f) (hg : Charge g) (hh : Charge h) :
    en (f + g) h = en f h + en g h := by
  unfold en
  rw [← integral_add (integrable_en hf hh) (integrable_en hg hh)]
  simp [inner_add_left]

omit [CompleteSpace H] in
theorem en_smul_left (c : ℝ) (f g : E3 → H) : en (c • f) g = c * en f g := by
  unfold en
  rw [← integral_const_mul]
  simp [real_inner_smul_left]

omit [CompleteSpace H] in
theorem en_smul_right (c : ℝ) (f g : E3 → H) : en f (c • g) = c * en f g := by
  unfold en
  rw [← integral_const_mul, pot_smul]
  simp [real_inner_smul_right]

/-- The energy is symmetric. -/
theorem en_symm {f g : E3 → H} (hf : Charge f) (hg : Charge g) : en f g = en g f := by
  obtain ⟨M, hM⟩ := hf.1.bounded_above_of_compact_support hf.2
  obtain ⟨N, hN⟩ := hg.1.bounded_above_of_compact_support hg.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨S, hS⟩ := hg.2.isCompact.isBounded.subset_closedBall (0 : E3)
  have hfz : ∀ x, f x ≠ 0 → ‖x‖ ≤ R := fun x hx => by
    simpa using hR (subset_tsupport _ hx)
  have hb : Integrable ((closedBall (0 : E3) (R + S)).indicator cou) :=
    (locallyIntegrable_cou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hgn : Integrable (fun y => ‖g y‖) :=
    (hg.1.integrable_of_hasCompactSupport hg.2).norm
  -- integrability on the product
  have hint : Integrable (Function.uncurry fun x y : E3 => cou (x - y) * ⟪f x, g y⟫)
      (volume.prod volume) := by
    have hdom := (hgn.mul_prod (hb.const_mul M))
    have hsh := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hdom
    have hsw := hsh.swap
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x y : E3 => cou (x - y) * ⟪f x, g y⟫) (volume.prod volume) := by
      refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
      · exact measurable_const.div (measurable_fst.sub measurable_snd).norm
      · exact ((hf.1.comp continuous_fst).inner (hg.1.comp continuous_snd)).measurable
    refine hsw.mono' hmeas (ae_of_all _ fun p => ?_)
    change ‖cou (p.1 - p.2) * ⟪f p.1, g p.2⟫‖
      ≤ ‖g p.2‖ * (M * (closedBall (0 : E3) (R + S)).indicator cou (p.1 - p.2))
    have hcou : 0 ≤ cou (p.1 - p.2) := by unfold cou; positivity
    rcases eq_or_ne (f p.1) 0 with h0 | h0
    · simp only [h0, inner_zero_left, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg hM0
        (indicator_nonneg (fun _ _ => by unfold cou; positivity) _))
    rcases eq_or_ne (g p.2) 0 with h1 | h1
    · simp [h1]
    have hp1 : ‖p.1‖ ≤ R := hfz _ h0
    have hp2 : ‖p.2‖ ≤ S := by simpa using hS (subset_tsupport _ h1)
    have hmem : p.1 - p.2 ∈ closedBall (0 : E3) (R + S) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add hp1 hp2)
    rw [indicator_of_mem hmem, norm_mul, Real.norm_of_nonneg hcou]
    calc cou (p.1 - p.2) * ‖⟪f p.1, g p.2⟫‖
        ≤ cou (p.1 - p.2) * (M * ‖g p.2‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) hcou
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      _ = ‖g p.2‖ * (M * cou (p.1 - p.2)) := by ring
  have key := integral_integral_swap hint
  have h1 : en f g = ∫ x, ∫ y, cou (x - y) * ⟪f x, g y⟫ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hi : Integrable (fun y => cou (x - y) • g y) := by
      have := (convEx hg x).integrable_swap
      simpa using this
    dsimp only
    rw [pot_eq, ← integral_inner hi]
    simp [real_inner_smul_right]
  have h2 : en g f = ∫ y, ∫ x, cou (x - y) * ⟪f x, g y⟫ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hi : Integrable (fun x => cou (y - x) • f x) := by
      have := (convEx hf y).integrable_swap
      simpa using this
    dsimp only
    rw [pot_eq, ← integral_inner hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm]
    simp only [cou, norm_sub_rev]
  rw [h1, h2, key]

/-! ### Smooth charges -/

/-- A smooth charge. -/
def Smooth (f : E3 → H) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

omit [CompleteSpace H] in
theorem Smooth.charge {f : E3 → H} (hf : Smooth f) : Charge f := ⟨hf.1.continuous, hf.2⟩

omit [CompleteSpace H] in
theorem Smooth.pdv {f : E3 → H} (hf : Smooth f) (a : Fin 3) : Smooth (pdv a f) :=
  ⟨contDiff_pdv hf.1 a, compact_pdv hf.2 a⟩

omit [CompleteSpace H] in
/-- The potential of a smooth charge is smooth. -/
theorem contDiff_pot {f : E3 → H} (hf : Smooth f) : ContDiff ℝ ∞ (pot f) :=
  hf.2.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_cou hf.1

/-- Derivatives pass to the charge. -/
theorem pdv_pot {f : E3 → H} (hf : Smooth f) (a : Fin 3) : pdv a (pot f) = pot (pdv a f) := by
  funext x
  have h := hf.2.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_cou (hf.1.of_le (by simp)) x
  change fderiv ℝ (cou ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x (bv a) = _
  rw [h.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_cou
    (hf.2.fderiv ℝ) (hf.1.continuous_fderiv (by simp)) x (bv a)

/-- `Δ (pot f) = -4π f`. -/
theorem lap_pot {f : E3 → H} (hf : Smooth f) (x : E3) :
    lap (pot f) x = -(4 * Real.pi) • f x := by
  have h1 : lap (pot f) x = pot (lap f) x := by
    have e : lap f = ∑ a, pdv a (pdv a f) := by
      funext y; simp [lap, Finset.sum_apply]
    have hc : ∀ a, Charge (pdv a (pdv a f)) := fun a => ((hf.pdv a).pdv a).charge
    have e2 : pot (lap f) = ∑ a, pot (pdv a (pdv a f)) := by
      rw [e, Fin.sum_univ_three, Fin.sum_univ_three, pot_add ((hc 0).add (hc 1)) (hc 2),
        pot_add (hc 0) (hc 1)]
    rw [e2]
    simp only [lap, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pdv_pot hf, pdv_pot (hf.pdv a)]
  rw [h1]
  refine ext_inner_left ℝ fun v => ?_
  set L : H →L[ℝ] ℝ := innerSL ℝ v with hL
  have hlapc : Charge (lap f) := ⟨(contDiff_lap hf.1).continuous, compact_lap hf.2⟩
  have hψ : ContDiff ℝ ∞ (fun y => L (f (x - y))) :=
    L.contDiff.comp (hf.1.comp (contDiff_const.sub contDiff_id))
  have hψc : HasCompactSupport (fun y => L (f (x - y))) :=
    (hf.2.comp_homeomorph (Homeomorph.subLeft x)).comp_left (map_zero L)
  -- derivatives of the reflected component
  have hd : ∀ (g : E3 → H), ContDiff ℝ ∞ g → ∀ a,
      pdv a (fun y => L (g (x - y))) = fun y => -L (pdv a g (x - y)) := by
    intro g hg a
    funext y
    have hr : HasFDerivAt (fun y => x - y) (-ContinuousLinearMap.id ℝ E3) y :=
      (hasFDerivAt_id y).const_sub x
    have hg' : HasFDerivAt g (fderiv ℝ g (x - y)) (x - y) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    have hc := L.hasFDerivAt.comp y (hg'.comp y hr)
    change fderiv ℝ (L ∘ g ∘ fun y => x - y) y (bv a) = _
    rw [hc.fderiv]
    simp [pdv]
  have hlap : ∀ y, lap (fun y => L (f (x - y))) y = L (lap f (x - y)) := by
    intro y
    have h2 : ∀ a, pdv a (pdv a (fun y => L (f (x - y)))) y = L (pdv a (pdv a f) (x - y)) := by
      intro a
      have e1 : pdv a (fun y => L (f (x - y))) = -fun y => L (pdv a f (x - y)) := by
        rw [hd f hf.1 a]; rfl
      have e2 : pdv a (-fun y => L (pdv a f (x - y))) y
          = -pdv a (fun y => L (pdv a f (x - y))) y := by
        simp only [pdv]
        rw [fderiv_neg]
        rfl
      rw [e1, e2, hd _ (contDiff_pdv hf.1 a) a]
      simp
    simp only [lap, map_sum]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have g := green_zero hψ hψc
  have hi : Integrable (fun t => cou t • lap f (x - t)) := by
    exact convEx hlapc x
  have h3 : ⟪v, pot (lap f) x⟫ = ∫ u, cou u * lap (fun y => L (f (x - y))) u := by
    change ⟪v, ∫ t, cou t • lap f (x - t)⟫ = _
    rw [← integral_inner hi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [real_inner_smul_right, hlap]
    rfl
  rw [h3, g, real_inner_smul_right, sub_zero]
  rfl

end Results.Wall.TwoCharge

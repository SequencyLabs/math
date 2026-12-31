import Results.Wall.TwoCharge.Charges

/-! `⟨a, 𝔻 b⟩ = D(q a, q b)` for functions supported in a bounded set of configurations. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ContDiff Convolution RealInnerProductSpace
open D69N (E3 Pos Spin Molecule AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoCharge

variable (σ : Smear) (mol : Molecule) {n : ℕ}

/-- `𝔻` is a bounded symmetric function. -/
theorem good_dd : Good (dd σ mol : Pos n → ℝ) := by
  have hgc : Continuous σ.g := (Smear.g_smooth σ).continuous
  have hgb : ∀ y, |σ.g y| ≤ σ.g 0 := fun y => by
    rw [abs_of_nonneg (Smear.g_bounds σ y).1]
    exact (Smear.g_bounds σ y).2
  have hg0 : 0 ≤ σ.g 0 := (Smear.g_bounds σ 0).1
  have h1 : Good (fun x : Pos n => ∑ i, ∑ j, σ.g (x i - x j)) := by
    refine ⟨Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hgc.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)),
      ⟨∑ _i : Fin n, ∑ _j : Fin n, σ.g 0, fun x => ?_⟩, fun π x => ?_⟩
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hgb _))
    · simp only [Function.comp_apply]
      rw [← Equiv.sum_comp π (fun i => ∑ j, σ.g (x i - x j))]
      exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp π fun j => σ.g (x (π i) - x j)
  have h2 : Good (fun x : Pos n => ∑ i, npot σ.g mol (x i)) := by
    refine good_sum_one (f := npot σ.g mol)
      (C := ∑ l, (mol.charge l : ℝ) * σ.g 0) ?_ fun y => ?_
    · exact Finset.measurable_sum _ fun l _ =>
        (hgc.measurable.comp (measurable_id.sub measurable_const)).const_mul _
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hgb _) (Nat.cast_nonneg _)
  exact (h1.sub ((Good.const 2).mul h2)).add (Good.const _)

theorem dd_nonneg (x : Pos n) : 0 ≤ dd σ mol x := by
  -- positive definiteness with the electrons and the nuclei as points
  have h := Smear.g_posDef σ (m := n + mol.M)
    (Fin.append (fun _ => (1 : ℝ)) (fun l => -(mol.charge l : ℝ))) (Fin.append x mol.pos)
  refine h.trans_eq ?_
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul, mul_one, neg_mul,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have e : ∑ l, ∑ i, (mol.charge l : ℝ) * σ.g (mol.pos l - x i)
      = ∑ i, npot σ.g mol (x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Smear.g_neg, neg_sub]
  have e2 : ∑ i, ∑ l, (mol.charge l : ℝ) * σ.g (x i - mol.pos l) = ∑ i, npot σ.g mol (x i) := rfl
  have e3 : ∑ l, ∑ m, (mol.charge l : ℝ) * (mol.charge m : ℝ) * σ.g (mol.pos l - mol.pos m)
      = ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [npot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, e2, e3, dd]
  ring

/-- The smeared total charge of one configuration has Coulomb energy `𝔻`. -/
theorem charge_energy (x : Pos n) :
    ∫ z, ∫ z', cou (z - z') * (qf σ mol z x * qf σ mol z' x) = dd σ mol x := by
  set y : Fin (n + mol.M) → E3 := Fin.append x mol.pos with hy
  set c : Fin (n + mol.M) → ℝ :=
    Fin.append (fun _ => (1 : ℝ)) (fun l => -(mol.charge l : ℝ)) with hc
  have hq : ∀ z, qf σ mol z x = ∑ k, c k * σ.ς (z - y k) := by
    intro z
    simp only [hy, hc, Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul, neg_mul,
      Finset.sum_neg_distrib, qf, nu, sub_eq_add_neg]
  have inner_eq : ∀ z, ∫ z', cou (z - z') * (qf σ mol z x * qf σ mol z' x)
      = ∑ k, ∑ l, c k * c l * (σ.ς (z - y k) * ∫ z', cou (z - z') * σ.ς (z' - y l)) := by
    intro z
    have e : (fun z' => cou (z - z') * (qf σ mol z x * qf σ mol z' x))
        = fun z' => ∑ k, ∑ l, c k * c l * (σ.ς (z - y k) * (cou (z - z') * σ.ς (z' - y l))) := by
      funext z'
      rw [hq, hq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have i : ∀ k l, Integrable
        (fun z' => c k * c l * (σ.ς (z - y k) * (cou (z - z') * σ.ς (z' - y l)))) :=
      fun k l => ((integrable_cou_sm σ z (y l)).const_mul _).const_mul _
    rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => i k l]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, integral_const_mul]
  have hcont : ∀ v, Continuous fun z => ∫ z', cou (z - z') * σ.ς (z' - v) := by
    intro v
    have h : Charge (fun z => σ.ς (z - v)) :=
      ⟨σ.smooth.continuous.comp (continuous_id.sub continuous_const),
        (sm_compact σ).comp_homeomorph (Homeomorph.subRight v)⟩
    have e : (fun z => ∫ z', cou (z - z') * σ.ς (z' - v)) = pot fun z => σ.ς (z - v) := by
      funext z
      rw [pot_eq]
      rfl
    rw [e]
    exact continuous_pot h
  have i : ∀ k l, Integrable (fun z => c k * c l *
      (σ.ς (z - y k) * ∫ z', cou (z - z') * σ.ς (z' - y l))) := by
    intro k l
    refine Integrable.const_mul ?_ _
    refine ((σ.smooth.continuous.comp (continuous_id.sub continuous_const)).mul
      (hcont _)).integrable_of_hasCompactSupport ?_
    exact ((sm_compact σ).comp_homeomorph (Homeomorph.subRight (y k))).mul_right
  simp only [inner_eq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i k l]
  have e : ∀ k ∈ (Finset.univ : Finset (Fin (n + mol.M))),
      ∫ z, ∑ l, c k * c l * (σ.ς (z - y k) * ∫ z', cou (z - z') * σ.ς (z' - y l))
        = ∑ l, c k * c l * σ.g (y k - y l) := by
    intro k _
    rw [integral_finsetSum _ fun l _ => i k l]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, two_points]
  rw [Finset.sum_congr rfl e]
  simp only [hy, hc, Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul, mul_one,
    neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have e1 : ∑ l, ∑ i, (mol.charge l : ℝ) * σ.g (mol.pos l - x i)
      = ∑ i, npot σ.g mol (x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Smear.g_neg, neg_sub]
  have e2 : ∑ i, ∑ l, (mol.charge l : ℝ) * σ.g (x i - mol.pos l) = ∑ i, npot σ.g mol (x i) := rfl
  have e3 : ∑ l, ∑ m, (mol.charge l : ℝ) * (mol.charge m : ℝ) * σ.g (mol.pos l - mol.pos m)
      = ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [npot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e1, e2, e3, dd]
  ring

/-- Functions supported in the box have their components supported in the box. -/
theorem cf_box {R : ℝ} {a : Sec n} (ha : mo (box R) a = a) (s : Spin n) :
    ∀ᵐ x, cf a s x = (box R x : ℂ) * cf a s x := by
  have h := cf_mo (good_box R) a s
  rw [ha] at h
  exact h

/-- Integrability of the triple integral behind the Coulomb energy of the charges. -/
theorem integrable_triple {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (q : E3 → X → ℝ) (hqm : Measurable fun p : E3 × X => q p.1 p.2) {C : ℝ} (hC0 : 0 ≤ C)
    (hqC : ∀ z x, |q z x| ≤ C) {w : X → ℝ} (hwi : Integrable w) {r : ℝ}
    (hsupp : ∀ z x, q z x ≠ 0 → w x ≠ 0 → ‖z‖ ≤ r) :
    Integrable (fun p : (E3 × E3) × X => cou (p.1.1 - p.1.2) * (q p.1.1 p.2 * q p.1.2 p.2 * w p.2))
      ((volume.prod volume).prod volume) := by
  have hcou : ∀ y : E3, 0 ≤ cou y := fun y => by unfold cou; positivity
  have h1 : Integrable ((closedBall (0 : E3) r).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hki : Integrable ((closedBall (0 : E3) (r + r)).indicator cou) :=
    (locallyIntegrable_cou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  -- the kernel on the product of two balls
  have hkp : Integrable (fun p : E3 × E3 =>
      (closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) p.1
        * (closedBall (0 : E3) (r + r)).indicator cou (p.1 - p.2)) (volume.prod volume) := by
    have h5 := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (h1.mul_prod hki)
    refine h5.swap.swap.congr (ae_of_all _ fun p => ?_)
    change (closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) p.1
        * (closedBall (0 : E3) (r + r)).indicator cou (p.2 - p.1) = _
    have e : ∀ y : E3, (closedBall (0 : E3) (r + r)).indicator cou (-y)
        = (closedBall (0 : E3) (r + r)).indicator cou y := fun y => by
      simp only [indicator, mem_closedBall_zero_iff, norm_neg, cou]
    rw [← e, neg_sub]
  have hdom := hkp.mul_prod (hwi.norm.const_mul (C * C))
  refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
  · refine Measurable.aestronglyMeasurable ?_
      |>.mul (AEStronglyMeasurable.mul ?_ hwi.aestronglyMeasurable.comp_snd)
    · exact measurable_const.div
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).norm
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
      · exact hqm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact hqm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  · by_cases h0 : q p.1.1 p.2 * q p.1.2 p.2 * w p.2 = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => hcou _) _))
        (mul_nonneg (mul_nonneg hC0 hC0) (norm_nonneg _))
    have hw0 : w p.2 ≠ 0 := right_ne_zero_of_mul h0
    have hq := left_ne_zero_of_mul h0
    have m1 : p.1.1 ∈ closedBall (0 : E3) r :=
      mem_closedBall_zero_iff.2 (hsupp _ _ (left_ne_zero_of_mul hq) hw0)
    have m2 : p.1.2 ∈ closedBall (0 : E3) r :=
      mem_closedBall_zero_iff.2 (hsupp _ _ (right_ne_zero_of_mul hq) hw0)
    have m3 : p.1.1 - p.1.2 ∈ closedBall (0 : E3) (r + r) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 m1)
        (mem_closedBall_zero_iff.1 m2))
    rw [indicator_of_mem m1, indicator_of_mem m3, one_mul, norm_mul,
      Real.norm_of_nonneg (hcou _), norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hcou _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (hqC _ _) (hqC _ _) (norm_nonneg _) hC0

/-- The Coulomb energy of the charges of `a` and `b` is `⟨a, 𝔻 b⟩`. -/
theorem en_Qc {R : ℝ} {a b : Sec n} (ha : mo (box R) a = a) (hb : mo (box R) b = b) :
    en (Qc σ mol a) (Qc σ mol b) = (inner ℂ a (mo (dd σ mol) b)).re := by
  obtain ⟨w, hw⟩ : ∃ w : Spin n → Pos n → ℝ,
      w = fun s x => box R x * (conj (cf a s x) * cf b s x).re := ⟨_, rfl⟩
  have hwi : ∀ s, Integrable (w s) := by
    intro s
    obtain ⟨C, hC⟩ := (good_box (n := n) R).bdd
    rw [hw]
    refine (integrable_conj_mul a b s).re.bdd_mul (c := C)
      (good_box R).meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hC x
  -- the inner products of the charges
  have hin : ∀ z z', ⟪Qc σ mol a z, Qc σ mol b z'⟫
      = ∑ s, ∫ x, qf σ mol z x * qf σ mol z' x * w s x := by
    intro z z'
    change (inner ℂ (mo (qf σ mol z) a) (mo (qf σ mol z') b)).re = _
    rw [inner_sec, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hi := integrable_conj_mul (mo (qf σ mol z) a) (mo (qf σ mol z') b) s
    refine (integral_re hi).symm.trans (integral_congr_ae ?_)
    filter_upwards [cf_mo (good_qf σ mol z) a s, cf_mo (good_qf σ mol z') b s, cf_box ha s]
      with x h1 h2 h3
    have e : conj (cf a s x) = (box R x : ℂ) * conj (cf a s x) := by
      conv_lhs => rw [h3]
      rw [map_mul, Complex.conj_ofReal]
    have e2 : conj (cf (mo (qf σ mol z) a) s x) * cf (mo (qf σ mol z') b) s x
        = ((qf σ mol z x * qf σ mol z' x * box R x : ℝ) : ℂ) * (conj (cf a s x) * cf b s x) := by
      rw [h1, h2, map_mul, Complex.conj_ofReal]
      conv_lhs => rw [e]
      push_cast
      ring
    rw [e2, RCLike.re_to_complex, Complex.re_ofReal_mul, hw]
    ring
  -- the triple integral
  have hcou : ∀ y : E3, 0 ≤ cou y := fun y => by unfold cou; positivity
  obtain ⟨S, hS0, hS⟩ := sm_bdd σ
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ _i : Fin n, S + ∑ l, (mol.charge l : ℝ) * S := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hqC : ∀ z (x : Pos n), |qf σ mol z x| ≤ C := by
    intro z x
    rw [hCdef]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hS _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hS _) (Nat.cast_nonneg _)
  have hqm : Measurable fun p : E3 × Pos n => qf σ mol p.1 p.2 := by
    have hsm := σ.smooth.continuous
    refine Continuous.measurable ?_
    unfold qf nu
    fun_prop
  have hF : ∀ s, Integrable (fun p : (E3 × E3) × Pos n =>
      cou (p.1.1 - p.1.2) * (qf σ mol p.1.1 p.2 * qf σ mol p.1.2 p.2 * w s p.2))
      ((volume.prod volume).prod volume) := by
    intro s
    refine integrable_triple (qf σ mol) hqm (C := C) hC0 hqC (hwi s) (r := qrad mol R) ?_
    intro z x h1 h2
    by_contra h
    have h3 := qf_box σ mol (not_le.1 h) x
    refine h2 ?_
    rw [hw]
    dsimp only
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 h1
    · rw [h4, zero_mul]
  -- assemble
  have hFs : Integrable (fun p : E3 × E3 =>
      cou (p.1 - p.2) * ⟪Qc σ mol a p.1, Qc σ mol b p.2⟫) (volume.prod volume) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Spin n))
      fun s _ => (hF s).integral_prod_left
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [hin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  have h1 : en (Qc σ mol a) (Qc σ mol b)
      = ∫ p : E3 × E3, cou (p.1 - p.2) * ⟪Qc σ mol a p.1, Qc σ mol b p.2⟫
          ∂(volume.prod volume) := by
    rw [integral_prod _ hFs]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hi : Integrable (fun z' => cou (z - z') • Qc σ mol b z') :=
      (convEx (charge_Qc σ mol hb) z).integrable_swap
    dsimp only
    rw [pot_eq]
    refine (integral_inner (𝕜 := ℝ) hi (Qc σ mol a z)).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun z' => real_inner_smul_right _ _ _)
  have h2 : ∀ s, ∫ p : E3 × E3, (∫ x, cou (p.1 - p.2) *
        (qf σ mol p.1 x * qf σ mol p.2 x * w s x)) ∂(volume.prod volume)
      = ∫ x, dd σ mol x * w s x := by
    intro s
    rw [integral_integral_swap (hF s)]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x, Integrable (fun p : E3 × E3 =>
        cou (p.1 - p.2) * (qf σ mol p.1 x * qf σ mol p.2 x * w s x)) (volume.prod volume) :=
      (hF s).prod_left_ae
    filter_upwards [hae] with x hx
    rcases eq_or_ne (w s x) 0 with h0 | h0
    · simp [h0]
    have hx' : Integrable (fun p : E3 × E3 =>
        cou (p.1 - p.2) * (qf σ mol p.1 x * qf σ mol p.2 x)) (volume.prod volume) := by
      refine (hx.mul_const (w s x)⁻¹).congr (ae_of_all _ fun p => ?_)
      dsimp only
      field_simp
    have e : (fun p : E3 × E3 => cou (p.1 - p.2) * (qf σ mol p.1 x * qf σ mol p.2 x * w s x))
        = fun p => cou (p.1 - p.2) * (qf σ mol p.1 x * qf σ mol p.2 x) * w s x := by
      funext p; ring
    rw [e, integral_mul_const, integral_prod _ hx', charge_energy]
  rw [h1, inner_mo (good_dd σ mol), Complex.re_sum]
  have e : ∫ p : E3 × E3, cou (p.1 - p.2) * ⟪Qc σ mol a p.1, Qc σ mol b p.2⟫
        ∂(volume.prod volume)
      = ∑ s, ∫ p : E3 × E3, (∫ x, cou (p.1 - p.2) *
          (qf σ mol p.1 x * qf σ mol p.2 x * w s x)) ∂(volume.prod volume) := by
    rw [← integral_finsetSum _ fun s _ => (hF s).integral_prod_left]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [hin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm
  rw [e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h2]
  have hi := integrable_mul_conj (good_dd σ mol) a b s
  refine Eq.trans (integral_congr_ae ?_) (integral_re hi)
  filter_upwards [cf_box ha s] with x h3
  have e3 : conj (cf a s x) = (box R x : ℂ) * conj (cf a s x) := by
    conv_lhs => rw [h3]
    rw [map_mul, Complex.conj_ofReal]
  have e4 : (conj (cf a s x) * cf b s x).re = w s x := by
    conv_lhs => rw [e3]
    rw [mul_assoc, Complex.re_ofReal_mul, hw]
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul, e4]

end Results.Wall.TwoCharge

import Results.Wall.TwoCharge.Mult
import Results.Wall.TwoCharge.Key

/-! The smeared charge of a configuration and the identity `⟨a, 𝔻 b⟩ = D(q a, q b)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ContDiff Convolution RealInnerProductSpace
open D69N (E3 Pos Spin Molecule AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoCharge

variable (σ : Smear) (mol : Molecule) {n : ℕ}

/-- The real inner product on `Sec n`, the real part of the complex one. -/
scoped instance instRealInnerSec (n : ℕ) : InnerProductSpace ℝ (Sec n) :=
  InnerProductSpace.complexToReal

/-! ### The smearing function -/

theorem sm_nonneg (x : E3) : 0 ≤ σ.ς x := by
  rcases lt_or_ge ‖x‖ (σ.η / 2) with h | h
  · exact (σ.pos x h).le
  · exact (σ.zero x h).ge

theorem sm_compact : HasCompactSupport σ.ς :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (σ.η / 2))
    (fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hx (σ.zero x (le_of_lt (not_le.1 h))))

theorem sm_integrable : Integrable σ.ς :=
  σ.smooth.continuous.integrable_of_hasCompactSupport (sm_compact σ)

theorem sm_bdd : ∃ S, 0 ≤ S ∧ ∀ x, |σ.ς x| ≤ S := by
  obtain ⟨S, hS⟩ := σ.smooth.continuous.bounded_above_of_compact_support (sm_compact σ)
  exact ⟨S, (norm_nonneg _).trans (hS 0), fun x => by simpa using hS x⟩

theorem sm_lip : ∃ L, LipschitzWith L σ.ς :=
  ContDiff.lipschitzWith_of_hasCompactSupport (sm_compact σ) σ.smooth (by simp)

theorem sm_far {x : E3} (hx : 1 ≤ ‖x‖) : σ.ς x = 0 :=
  σ.zero x (by linarith [σ.η1])

theorem sm_even (x : E3) : σ.ς (-x) = σ.ς x := σ.radial _ _ (norm_neg x)

/-! ### The charges -/

/-- The smeared nuclear charge. -/
def nu (z : E3) : ℝ := ∑ l, (mol.charge l : ℝ) * σ.ς (z - mol.pos l)

/-- The smeared total charge at `z` of the configuration `x`. -/
def qf (z : E3) (x : Pos n) : ℝ := (∑ i, σ.ς (z - x i)) - nu σ mol z

/-- The smeared charge of the electrons in `U`. -/
def fw (U : Set E3) (z : E3) (x : Pos n) : ℝ := ∑ i, U.indicator (fun y => σ.ς (z - y)) (x i)

theorem good_sum_one {f : E3 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Good (fun x : Pos n => ∑ i, f (x i)) := by
  refine ⟨Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i),
    ⟨∑ _i : Fin n, C, fun x => ?_⟩, fun π x => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC _)
  · exact Equiv.sum_comp π fun i => f (x i)

theorem good_sm_sum (z : E3) : Good (fun x : Pos n => ∑ i, σ.ς (z - x i)) := by
  obtain ⟨S, -, hS⟩ := sm_bdd σ
  exact good_sum_one (f := fun y => σ.ς (z - y))
    (σ.smooth.continuous.measurable.comp (measurable_const.sub measurable_id)) fun y => hS _

theorem good_qf (z : E3) : Good (qf σ mol z : Pos n → ℝ) :=
  (good_sm_sum σ z).sub (Good.const _)

theorem good_fw {U : Set E3} (hU : MeasurableSet U) (z : E3) :
    Good (fw σ U z : Pos n → ℝ) := by
  obtain ⟨S, hS0, hS⟩ := sm_bdd σ
  refine good_sum_one (f := U.indicator fun y => σ.ς (z - y)) (C := S) ?_ fun y => ?_
  · exact (σ.smooth.continuous.measurable.comp (measurable_const.sub measurable_id)).indicator hU
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_eq_abs]; exact hS _)

theorem good_cnt {U : Set E3} (hU : MeasurableSet U) : Good (fun x : Pos n => cnt U x) := by
  refine good_sum_one (f := U.indicator fun _ => (1 : ℝ)) (C := 1) ?_ fun y => ?_
  · exact measurable_const.indicator hU
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)

/-- The configurations inside the ball of radius `R`. -/
def box (R : ℝ) : Pos n → ℝ := {x : Pos n | ∀ i, ‖x i‖ ≤ R}.indicator fun _ => 1

theorem good_box (R : ℝ) : Good (box R : Pos n → ℝ) := by
  have hm : MeasurableSet {x : Pos n | ∀ i, ‖x i‖ ≤ R} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const
  refine ⟨measurable_const.indicator hm, ⟨1, fun x => ?_⟩, fun π x => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  · have h : (x ∘ π) ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R} ↔ x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R} := by
      constructor
      · intro h i
        simpa using h (π.symm i)
      · intro h i
        exact h (π i)
    unfold box
    by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
    · rw [indicator_of_mem hx, indicator_of_mem (h.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.1 hx)]

/-- The charge of `a`. -/
def Qc (a : Sec n) (z : E3) : Sec n := mo (qf σ mol z) a

theorem continuous_mo_lip {F : E3 → Pos n → ℝ} (hF : ∀ z, Good (F z)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z z' x, |F z x - F z' x| ≤ K * ‖z - z'‖) (a : Sec n) :
    Continuous fun z => mo (F z) a := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K * ‖a‖, by positivity⟩) fun z z' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← mo_sub (hF z) (hF z')]
  refine (norm_mo_le ((hF z).sub (hF z')) (h z z') (by positivity) a).trans (le_of_eq ?_)
  change K * ‖z - z'‖ * ‖a‖ = K * ‖a‖ * ‖z - z'‖
  ring

theorem sm_sub_le {L : NNReal} (hL : LipschitzWith L σ.ς) (z z' y : E3) :
    |σ.ς (z - y) - σ.ς (z' - y)| ≤ L * ‖z - z'‖ := by
  have := hL.dist_le_mul (z - y) (z' - y)
  rwa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at this

theorem continuous_Qc (a : Sec n) : Continuous (Qc σ mol a) := by
  obtain ⟨L, hL⟩ := sm_lip σ
  refine continuous_mo_lip (good_qf σ mol) (K := (∑ _i : Fin n, (L : ℝ))
    + ∑ l, (mol.charge l : ℝ) * L) (by positivity) (fun z z' x => ?_) a
  have e : qf σ mol z x - qf σ mol z' x
      = (∑ i, (σ.ς (z - x i) - σ.ς (z' - x i)))
        - ∑ l, (mol.charge l : ℝ) * (σ.ς (z - mol.pos l) - σ.ς (z' - mol.pos l)) := by
    simp only [qf, nu, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => sm_sub_le σ hL _ _ _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sm_sub_le σ hL _ _ _) (Nat.cast_nonneg _)

theorem continuous_fw {U : Set E3} (hU : MeasurableSet U) (a : Sec n) :
    Continuous fun z => mo (fw σ U z) a := by
  obtain ⟨L, hL⟩ := sm_lip σ
  refine continuous_mo_lip (fun z => good_fw σ hU z) (K := ∑ _i : Fin n, (L : ℝ))
    (by positivity) (fun z z' x => ?_) a
  rw [Finset.sum_mul]
  unfold fw
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : x i ∈ U
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact sm_sub_le σ hL _ _ _
  · rw [indicator_of_notMem h, indicator_of_notMem h, sub_zero, abs_zero]
    positivity

/-- Radius outside which the charge of a configuration in the box vanishes. -/
def qrad (R : ℝ) : ℝ := |R| + 1 + ∑ l, ‖mol.pos l‖

theorem qf_box {R : ℝ} {z : E3} (hz : qrad mol R < ‖z‖) (x : Pos n) :
    qf σ mol z x * box R x = 0 := by
  by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
  · have hs : (0 : ℝ) ≤ ∑ l, ‖mol.pos l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : ∀ i, σ.ς (z - x i) = 0 := fun i => by
      refine sm_far σ ?_
      have := norm_sub_norm_le z (x i)
      have h2 := hx i
      unfold qrad at hz
      linarith [le_abs_self R]
    have h3 : ∀ l, σ.ς (z - mol.pos l) = 0 := fun l => by
      refine sm_far σ ?_
      have := norm_sub_norm_le z (mol.pos l)
      have h2 : ‖mol.pos l‖ ≤ ∑ l, ‖mol.pos l‖ :=
        Finset.single_le_sum (f := fun l => ‖mol.pos l‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ l)
      unfold qrad at hz
      linarith [abs_nonneg R]
    simp [qf, nu, h1, h3]
  · rw [box, indicator_of_notMem hx, mul_zero]

theorem Qc_support {R : ℝ} {a : Sec n} (ha : mo (box R) a = a) {z : E3}
    (hz : Qc σ mol a z ≠ 0) : z ∈ closedBall (0 : E3) (qrad mol R) := by
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine hz ?_
  unfold Qc
  conv_lhs => rw [← ha]
  rw [mo_mo (good_qf σ mol z) (good_box R),
    show (fun x : Pos n => qf σ mol z x * box R x) = fun _ => 0 from
      funext fun x => qf_box σ mol (not_le.1 h) x, mo_zero]

theorem charge_Qc {R : ℝ} {a : Sec n} (ha : mo (box R) a = a) : Charge (Qc σ mol a) :=
  ⟨continuous_Qc σ mol a, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) fun _ hz => Qc_support σ mol ha hz⟩

/-! ### The Coulomb energy of two smeared points -/

theorem integrable_cou_sm (c v : E3) : Integrable (fun z => cou (c - z) * σ.ς (z - v)) := by
  obtain ⟨S, hS0, hS⟩ := sm_bdd σ
  have h : ConvolutionExistsAt cou (fun w => σ.ς (w - v)) c (ContinuousLinearMap.lsmul ℝ ℝ)
      volume := by
    refine HasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) ?_
      locallyIntegrable_cou (σ.smooth.continuous.comp (continuous_id.sub continuous_const)) c
    exact (sm_compact σ).comp_homeomorph (Homeomorph.subRight v)
  have h2 := h.integrable_swap
  simpa using h2

/-- `∫∫ ς(z-u) |z-z'|⁻¹ ς(z'-v) = g(u-v)`. -/
theorem two_points (u v : E3) :
    ∫ z, σ.ς (z - u) * (∫ z', cou (z - z') * σ.ς (z' - v)) = σ.g (u - v) := by
  set c := u - v with hc
  have h1 : ∀ z, ∫ z', cou (z - z') * σ.ς (z' - v) = ∫ w, cou (z - v - w) * σ.ς w := by
    intro z
    rw [← integral_add_right_eq_self (fun z' => cou (z - z') * σ.ς (z' - v)) v]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [add_sub_cancel_right, show z - (w + v) = z - v - w by abel]
  have h2 : ∫ z, σ.ς (z - u) * (∫ z', cou (z - z') * σ.ς (z' - v))
      = ∫ t, σ.ς t * ∫ w, cou (c - w) * σ.ς (w + t) := by
    rw [← integral_add_right_eq_self
      (fun z => σ.ς (z - u) * (∫ z', cou (z - z') * σ.ς (z' - v))) u]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [add_sub_cancel_right, h1]
    congr 1
    rw [← integral_add_right_eq_self (fun w => cou (t + u - v - w) * σ.ς w) t]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [show t + u - v - (w + t) = c - w by rw [hc]; abel]
  -- integrability on the product
  obtain ⟨S, hS0, hS⟩ := sm_bdd σ
  have hint : Integrable (Function.uncurry fun t w : E3 => σ.ς t * (cou (c - w) * σ.ς (w + t)))
      (volume.prod volume) := by
    have hk : Integrable ((closedBall (0 : E3) (‖c‖ + 2)).indicator cou) :=
      (locallyIntegrable_cou.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have hk' : Integrable (fun w => S * (closedBall (0 : E3) (‖c‖ + 2)).indicator cou (c - w)) :=
      (hk.comp_sub_left c).const_mul S
    refine ((sm_integrable σ).mul_prod hk').mono' ?_ (ae_of_all _ fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine (σ.smooth.continuous.measurable.comp measurable_fst).mul (Measurable.mul ?_
        (σ.smooth.continuous.measurable.comp (measurable_snd.add measurable_fst)))
      exact measurable_const.div (measurable_const.sub measurable_snd).norm
    have hcou : 0 ≤ cou (c - p.2) := by unfold cou; positivity
    change ‖σ.ς p.1 * (cou (c - p.2) * σ.ς (p.2 + p.1))‖
      ≤ σ.ς p.1 * (S * (closedBall (0 : E3) (‖c‖ + 2)).indicator cou (c - p.2))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sm_nonneg σ _), Real.norm_of_nonneg hcou,
      Real.norm_of_nonneg (sm_nonneg σ _)]
    rcases eq_or_ne (σ.ς p.1) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (σ.ς (p.2 + p.1)) 0 with h3 | h3
    · rw [h3, mul_zero, mul_zero]
      refine mul_nonneg (sm_nonneg σ _) (mul_nonneg hS0 (indicator_nonneg (fun _ _ => ?_) _))
      unfold cou; positivity
    have b1 : ‖p.1‖ < 1 := not_le.1 fun h => h0 (sm_far σ h)
    have b2 : ‖p.2 + p.1‖ < 1 := not_le.1 fun h => h3 (sm_far σ h)
    have hmem : c - p.2 ∈ closedBall (0 : E3) (‖c‖ + 2) := by
      rw [mem_closedBall_zero_iff]
      have b3 : ‖p.2‖ ≤ 2 := by
        have := norm_sub_le (p.2 + p.1) p.1
        rw [add_sub_cancel_right] at this
        linarith
      exact (norm_sub_le _ _).trans (by linarith)
    rw [indicator_of_mem hmem, mul_comm S]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hcou) (sm_nonneg σ _)
    exact (le_abs_self _).trans (hS _)
  have h3 : ∫ t, σ.ς t * ∫ w, cou (c - w) * σ.ς (w + t)
      = ∫ w, ∫ t, σ.ς t * (cou (c - w) * σ.ς (w + t)) := by
    rw [← integral_integral_swap hint]
    exact integral_congr_ae (ae_of_all _ fun t => (integral_const_mul _ _).symm)
  have hs : ∀ w, σ.s w = ∫ t, σ.ς t * σ.ς (w + t) := by
    intro w
    rw [Smear.s, ← integral_neg_eq_self (fun y => σ.ς y * σ.ς (w - y))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [sm_even, sub_neg_eq_add]
  rw [h2, h3, Smear.g]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  have e : (fun t => σ.ς t * (cou (c - w) * σ.ς (w + t)))
      = fun t => cou (c - w) * (σ.ς t * σ.ς (w + t)) := by
    funext t; ring
  rw [e, integral_const_mul, ← hs, mul_comm, cou]

end Results.Wall.TwoCharge

module

public import NextOrder.Fourth.Rods.NearLimit
public import NextOrder.Fourth.Stub.R3
public import NextOrder.Fourth.Stub.R4
public import NextOrder.Fourth.Stub.R9

/-!
# One Fourier coefficient of the energy (T9)

`W = bumpW d` is the crystal, `K_s = H/h - 2sW`, `S = circS r₀`, `T = circT r₀`, `Q` is the cell.

* `R11.smooth_osc`: the smooth terms `(1+2hs)^p` contribute `O(h⁴)`, since the Fourier transform of
  the kernel vanishes near `-S` (Taylor's formula of order `4`).
* `R11.filter_window`: `fourier_filter` for the window `|s| ≤ h^{-1/2}`; the right-hand side is a
  matrix element of the operator `R11.opD`.  The signs: `κ e^{iSs}`, `e^{itK_s}` on one side,
  `κ e^{-iSs}`, `e^{-itK_s}` on the other side, so there is a complex conjugation.
* `R11.trace_avgD`: the trace per cell of this operator with packets (`trace_cell_packets`).
* `R11.dens_osc`: the Fourier coefficient of the densities is
  `-(2π)⁻¹ (2πh)^{-d} ‖v‖⁻² conj ∫ avgR dz + O(h⁴)`, `v = gau0 0`.
* `R11.trace_lower`: `|∫ avgR dz| ≥ c h^{(d+2)/2}`, by `near_part_limit` and twice `far_part`.
* `fourier_osc`: the theorem; `h^{d+1} h^{-d} h^{(d+2)/2} = h^{2+d/2}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods.R11

variable {d : ℕ}

/-! ### The smooth part -/

/-- The moments of a kernel at the frequencies outside its band vanish. -/
theorem hatR_moment {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (n : ℕ) :
    Band (fun s => s ^ n * κ s) ∧ ∀ t, δ < |t| → hatR (fun s => s ^ n * κ s) t = 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨hκ.band, fun t ht => hκ.support t ht.le⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (fun s => s ^ (n + 1) * κ s) = fun s => s * (s ^ n * κ s) := by
      funext s; ring
    rw [e]
    refine ⟨h1.id_mul, fun t ht => ?_⟩
    have h3 : hatR (fun s => s ^ n * κ s) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with t' ht'
      exact h2 t' ht'
    have h4 := ((h1.hasDerivAt_hatR t).congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const t 0)
    simpa using h4

theorem integral_moment_eq_zero {κ : ℝ → ℝ} {δ S : ℝ} (hκ : IsKernel κ δ) (hS : δ < S) (n : ℕ) :
    ∫ s, (κ s : ℂ) * cexp (I * S * s) * ((s ^ n : ℝ) : ℂ) = 0 := by
  have h := (hatR_moment hκ n).2 (-S) (by rw [abs_neg]; exact hS.trans_le (le_abs_self S))
  rw [← h, hatR]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have e : -(I * ((-S : ℝ) : ℂ) * s) = I * S * s := by push_cast; ring
  simp only [e]
  push_cast; ring

/-- The tails of all moments. -/
theorem moment_tail_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (n N : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ h, 0 < h → ∫ s in (win h)ᶜ, κ s * |s| ^ n ≤ A * h ^ N := by
  have hm : ∀ k : ℕ, Integrable fun s => κ s * |s| ^ k := fun k =>
    (hκ.band.moments k).congr (.of_forall fun s => by
      simp only [abs_of_nonneg (hκ.nonneg s)]; ring)
  have h0 : ∀ (k : ℕ) (s : ℝ), 0 ≤ κ s * |s| ^ k := fun k s =>
    mul_nonneg (hκ.nonneg s) (by positivity)
  refine ⟨∫ s, κ s * |s| ^ (n + 2 * N), integral_nonneg (h0 _), fun h hh => ?_⟩
  rw [← integral_mul_const]
  refine (setIntegral_mono_on (hm n).integrableOn ((hm _).mul_const _).integrableOn
    (measurableSet_win h).compl fun s hs => ?_).trans
      (setIntegral_le_integral ((hm _).mul_const _) (.of_forall fun s =>
        mul_nonneg (h0 _ s) (by positivity)))
  have h1 : 1 ≤ |s| * √h := by
    by_contra hc
    exact hs (mem_win_of_le hh (not_le.1 hc).le)
  have h2 : 1 ≤ |s| ^ (2 * N) * h ^ N := by
    have e : |s| ^ (2 * N) * h ^ N = (|s| * √h) ^ (2 * N) := by
      rw [mul_pow, pow_mul √h, Real.sq_sqrt hh.le]
    rw [e]; exact one_le_pow₀ h1
  calc κ s * |s| ^ n ≤ κ s * |s| ^ n * (|s| ^ (2 * N) * h ^ N) :=
        le_mul_of_one_le_right (h0 _ s) h2
    _ = _ := by rw [pow_add]; ring

/-- Taylor's formula of order `4` for `(1+x)^p`. -/
theorem taylor_rpow (p : ℝ) : ∃ (c : ℕ → ℝ) (K r : ℝ), 0 < K ∧ 0 < r ∧ ∀ x : ℝ, |x| ≤ r →
    |(1 + x) ^ p - ∑ k ∈ Finset.range 4, c k * x ^ k| ≤ K * |x| ^ 4 := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ p) 0 := by
    have h2 : AnalyticAt ℝ (fun x : ℝ => 1 + x) 0 := analyticAt_const.add analyticAt_id
    have h3 : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log (1 + x) * p)) 0 :=
      ((h2.log (by simp)).mul analyticAt_const).rexp'
    refine h3.congr ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    rw [Real.rpow_def_of_pos (by linarith [mem_Ioi.1 hx])]
  obtain ⟨q, hq⟩ := h1
  have h2 := hq.isBigO_sub_partialSum_pow 4
  obtain ⟨K, hK, h3⟩ := h2.exists_pos
  obtain ⟨r, hr, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3.bound
  refine ⟨q.coeff, K, r, hK, hr, fun x hx => ?_⟩
  have h5 := @h4 x (by simpa using hx)
  simp only [zero_add, Real.norm_eq_abs, abs_pow, abs_abs, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at h5
  simpa only [mul_comm] using h5

/-- **The smooth part** does not contribute: `∫ κ(s) e^{iSs} (1+2hs)^p ds = O(h⁴)`. -/
theorem smooth_osc {κ : ℝ → ℝ} {δ S : ℝ} (hκ : IsKernel κ δ) (hS : δ < S) (p : ℝ) :
    ∃ A h₁ : ℝ, 0 ≤ A ∧ 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ →
      IntegrableOn (fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) * (((1 + 2 * h * s) ^ p : ℝ) : ℂ))
        (win h) ∧
      ‖∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * (((1 + 2 * h * s) ^ p : ℝ) : ℂ)‖ ≤
        A * h ^ 4 := by
  obtain ⟨c, K, r, hK, hr, hT⟩ := taylor_rpow p
  choose A hA htail using fun n => moment_tail_le hκ n 4
  have hκc := hκ.continuous
  have hm : ∀ k : ℕ, Integrable fun s => κ s * |s| ^ k := fun k =>
    (hκ.band.moments k).congr (.of_forall fun s => by
      simp only [abs_of_nonneg (hκ.nonneg s)]; ring)
  have hnorm : ∀ s : ℝ, ‖(κ s : ℂ) * cexp (I * S * s)‖ = κ s := fun s => by
    have e : I * S * s = I * ((S * s : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, e, norm_cexp_I, mul_one, norm_real, Real.norm_of_nonneg (hκ.nonneg s)]
  set r' := min r (1 / 2) with hr'
  have hr0 : 0 < r' := by positivity
  refine ⟨K * 16 * (∫ s, κ s * |s| ^ 4) + ∑ k ∈ Finset.range 4, |c k| * 2 ^ k * A k,
    min 1 ((r' / 2) ^ 2), add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun s =>
      mul_nonneg (hκ.nonneg s) (by positivity))) (Finset.sum_nonneg fun k _ => by
        have := hA k; positivity), by positivity, fun h hh hle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans (min_le_left _ _)
  have hsq : √h ≤ r' / 2 := Real.sqrt_le_iff.2 ⟨by positivity, hle.trans (min_le_right _ _)⟩
  have hx : ∀ s ∈ win h, |2 * h * s| ≤ r' := fun s hs => by
    have := abs_mul_win hh hs
    rw [mul_assoc, abs_mul, abs_two]; linarith
  have hpos : ∀ s ∈ win h, 0 < 1 + 2 * h * s := fun s hs => by
    have := (abs_le.1 ((hx s hs).trans (min_le_right _ _))).1
    linarith
  have ci : ContinuousOn (fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) *
      (((1 + 2 * h * s) ^ p : ℝ) : ℂ)) (win h) := by
    have h1 : ContinuousOn (fun s : ℝ => (1 + 2 * h * s) ^ p) (win h) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs => .inl (hpos s hs).ne'
    exact ContinuousOn.mul (by fun_prop) (continuous_ofReal.comp_continuousOn h1)
  have hint : IntegrableOn (fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) *
      (((1 + 2 * h * s) ^ p : ℝ) : ℂ)) (win h) := ci.integrableOn_compact (isCompact_win h)
  refine ⟨hint, ?_⟩
  have im : ∀ k : ℕ, Integrable fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) * ((s ^ k : ℝ) : ℂ) :=
    fun k => (hm k).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun s => by
      rw [norm_mul, hnorm, norm_real, norm_pow, Real.norm_eq_abs])
  -- the polynomial
  have hpoly : ∀ k, ‖∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * ((s ^ k : ℝ) : ℂ)‖ ≤
      A k * h ^ 4 := fun k => by
    have h1 := integral_add_compl (measurableSet_win h) (im k)
    rw [integral_moment_eq_zero hκ hS k] at h1
    rw [eq_neg_of_add_eq_zero_left h1, norm_neg]
    refine (norm_integral_le_of_norm_le (hm k).integrableOn (.of_forall fun s => ?_)).trans
      (htail k h hh)
    rw [norm_mul, hnorm, norm_real, norm_pow, Real.norm_eq_abs]
  set P : ℝ → ℝ := fun s => ∑ k ∈ Finset.range 4, c k * (2 * h * s) ^ k with hP
  have e1 : ∀ s : ℝ, (κ s : ℂ) * cexp (I * S * s) * ((P s : ℝ) : ℂ) =
      ∑ k ∈ Finset.range 4, ((c k * (2 * h) ^ k : ℝ) : ℂ) *
        ((κ s : ℂ) * cexp (I * S * s) * ((s ^ k : ℝ) : ℂ)) := fun s => by
    simp only [hP]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have i2 : IntegrableOn (fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) * ((P s : ℝ) : ℂ)) (win h) := by
    simp only [e1]
    exact integrable_finsetSum _ fun k _ => ((im k).const_mul _).integrableOn
  have h2 : ‖∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * ((P s : ℝ) : ℂ)‖ ≤
      (∑ k ∈ Finset.range 4, |c k| * 2 ^ k * A k) * h ^ 4 := by
    simp only [e1]
    rw [integral_finsetSum _ fun k _ => ((im k).const_mul _).integrableOn, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [integral_const_mul, norm_mul, norm_real, norm_mul, Real.norm_eq_abs, norm_pow,
      Real.norm_of_nonneg (by positivity), mul_pow]
    calc |c k| * (2 ^ k * h ^ k) * _ ≤ |c k| * (2 ^ k * 1) * (A k * h ^ 4) := by
          gcongr
          · exact pow_le_one₀ hh.le hh1
          · exact hpoly k
      _ = _ := by ring
  have h3 : ‖∫ s in win h, ((κ s : ℂ) * cexp (I * S * s) * (((1 + 2 * h * s) ^ p : ℝ) : ℂ) -
      (κ s : ℂ) * cexp (I * S * s) * ((P s : ℝ) : ℂ))‖ ≤ K * 16 * (∫ s, κ s * |s| ^ 4) * h ^ 4 := by
    have i3 : Integrable fun s => K * 16 * h ^ 4 * (κ s * |s| ^ 4) := (hm 4).const_mul _
    refine (norm_integral_le_of_norm_le i3.integrableOn
      ((ae_restrict_iff' (measurableSet_win h)).2 (.of_forall fun s hs => ?_))).trans
      ((setIntegral_le_integral i3 (.of_forall fun s => mul_nonneg (by positivity)
        (mul_nonneg (hκ.nonneg s) (by positivity)))).trans (le_of_eq ?_))
    · rw [← mul_sub, norm_mul, hnorm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      calc _ ≤ κ s * (K * |2 * h * s| ^ 4) := by
            have := hT _ ((hx s hs).trans (min_le_left _ _))
            have h4 := hκ.nonneg s
            gcongr
        _ = _ := by rw [abs_mul, abs_mul, abs_two, abs_of_pos hh]; ring
    · rw [integral_const_mul]; ring
  rw [integral_sub hint i2] at h3
  have h5 := norm_le_norm_sub_add
    (∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * (((1 + 2 * h * s) ^ p : ℝ) : ℂ))
    (∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * ((P s : ℝ) : ℂ))
  linarith

/-! ### The average as an operator -/

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `∫ w(t) e^{-it(K-2sG)} dt`. -/
def opT (K G : H →L[ℂ] H) (w : ℝ → ℂ) (s : ℝ) : H →L[ℂ] H :=
  ∫ t, w t • prop (K - ((2 * s : ℝ) : ℂ) • G) (-t)

/-- `∫_A κ(s) e^{-iSs} ∫ w(t) e^{-it(K-2sG)} dt ds`. -/
def opD (K G : H →L[ℂ] H) (κ : ℝ → ℝ) (S : ℝ) (A : Set ℝ) (w : ℝ → ℂ) : H →L[ℂ] H :=
  ∫ s in A, ((κ s : ℂ) * cexp (-(I * S * s))) • opT K G w s

variable {K G : H →L[ℂ] H} {w : ℝ → ℂ} {κ : ℝ → ℝ} {S : ℝ} {A : Set ℝ}

theorem continuous_pencil (K G : H →L[ℂ] H) :
    Continuous fun q : ℝ × ℝ => prop (K - ((2 * q.1 : ℝ) : ℂ) • G) q.2 :=
  continuous_prop_joint (by fun_prop) continuous_snd

theorem integrable_opT (K G : H →L[ℂ] H) (hw : Continuous w) (hwc : HasCompactSupport w) (s : ℝ) :
    Integrable fun t => w t • prop (K - ((2 * s : ℝ) : ℂ) • G) (-t) :=
  (hw.smul ((continuous_pencil K G).comp (f := fun t : ℝ => (s, -t))
    (by fun_prop))).integrable_of_hasCompactSupport hwc.smul_right

theorem continuous_opT (K G : H →L[ℂ] H) (hw : Continuous w) (hwc : HasCompactSupport w) :
    Continuous (opT K G w) := by
  have e : opT K G w = fun s => ∫ t in tsupport w, w t • prop (K - ((2 * s : ℝ) : ℂ) • G) (-t) :=
    funext fun s => (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]).symm
  rw [e]
  refine continuous_parametric_integral_of_continuous
    (f := fun (s : ℝ) t => w t • prop (K - ((2 * s : ℝ) : ℂ) • G) (-t)) ?_ hwc
  exact (hw.comp continuous_snd).smul ((continuous_pencil K G).comp
    (f := fun q : ℝ × ℝ => (q.1, -q.2)) (by fun_prop))

theorem integrableOn_opD (K G : H →L[ℂ] H) (hκ : Continuous κ) (S : ℝ) (hA : IsCompact A)
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    IntegrableOn (fun s => ((κ s : ℂ) * cexp (-(I * S * s))) • opT K G w s) A := by
  have h := continuous_opT K G hw hwc
  have h1 : Continuous fun s : ℝ => ((κ s : ℂ) * cexp (-(I * S * s))) • opT K G w s := by fun_prop
  exact h1.continuousOn.integrableOn_compact hA

theorem inner_opT (K G : H →L[ℂ] H) (hw : Continuous w) (hwc : HasCompactSupport w) (s : ℝ)
    (u : H) : ⟪u, opT K G w s u⟫_ℂ = ∫ t, w t * ⟪u, prop (K - ((2 * s : ℝ) : ℂ) • G) (-t) u⟫_ℂ := by
  have hi := integrable_opT K G hw hwc s
  rw [opT, ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap u)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [_root_.smul_apply, inner_smul_right]

theorem inner_opD (K G : H →L[ℂ] H) (hκ : Continuous κ) (S : ℝ) (hA : IsCompact A)
    (hw : Continuous w) (hwc : HasCompactSupport w) (u : H) :
    ⟪u, opD K G κ S A w u⟫_ℂ =
      ∫ s in A, (κ s : ℂ) * cexp (-(I * S * s)) * ⟪u, opT K G w s u⟫_ℂ := by
  have hi := integrableOn_opD K G hκ S hA hw hwc
  rw [opD, ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap u)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [_root_.smul_apply, inner_smul_right]

/-- What commutes with `K` and `G` commutes with the average. -/
theorem commute_opD {X : H →L[ℂ] H} (hK : Commute X K) (hG : Commute X G) (hκ : Continuous κ)
    (S : ℝ) (hA : IsCompact A) (hw : Continuous w) (hwc : HasCompactSupport w) :
    Commute (opD K G κ S A w) X := by
  have h1 : ∀ s, Commute (opT K G w s) X := fun s => by
    have hi := integrable_opT K G hw hwc s
    rw [commute_iff_eq, opT, ← integral_mul_const_of_integrable hi,
      ← integral_const_mul_of_integrable hi]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h2 : Commute X (prop (K - ((2 * s : ℝ) : ℂ) • G) (-t)) :=
      Op.commute_prop (hK.sub_right (hG.smul_right _)) _
    exact (h2.symm.smul_left (w t)).eq
  have hi := integrableOn_opD K G hκ S hA hw hwc
  rw [commute_iff_eq, opD, ← integral_mul_const_of_integrable hi,
    ← integral_const_mul_of_integrable hi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  exact ((h1 s).smul_left _).eq

theorem conj_inner_prop {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (t : ℝ) (u : H) :
    conj ⟪u, prop T (-t) u⟫_ℂ = ⟪u, prop T t u⟫_ℂ := by
  rw [inner_conj_symm, Op.inner_prop_left hT, neg_neg]

/-- **The filter with a window.**  Outside the set `A` only the tails of the kernel count. -/
theorem filter_window {δ : ℝ} (hκ : IsKernel κ δ) (hS : δ < S) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) {a₀ b₀ : ℝ} (ha : 0 < a₀) (hGa : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re)
    (hGb : ∀ u, (⟪u, G u⟫_ℂ).re ≤ b₀ * ‖u‖ ^ 2) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθ0 : tsupport θ ⊆ Ioi 0)
    (hθ1 : ∀ t, S - δ ≤ 2 * b₀ * t → 2 * a₀ * t ≤ S + δ → θ t = 1)
    (hw : Continuous fun t => ((θ t / t ^ 2 : ℝ) : ℂ))
    (hwc : HasCompactSupport fun t => ((θ t / t ^ 2 : ℝ) : ℂ)) (hA : IsCompact A) {M : ℝ}
    (hM : ∀ s : ℝ, ‖K - ((2 * s : ℝ) : ℂ) • G‖ ≤ M * (1 + |s|)) (u : H) :
    ‖(∫ s in A, (κ s : ℂ) * cexp (I * S * s) *
        ⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ) + (2 * Real.pi : ℂ)⁻¹ *
          conj ⟪u, opD K G κ S A (fun t => ((θ t / t ^ 2 : ℝ) : ℂ)) u⟫_ℂ‖ ≤
      (M + ∫ t, |θ t / t ^ 2|) * (∫ s in Aᶜ, κ s * (1 + |s|)) * ‖u‖ ^ 2 := by
  have hf := fourier_filter hκ hS hK hG ha hGa hGb hθ hθc hθ0 hθ1 u
  set v : ℝ → ℝ := fun t => θ t / t ^ 2
  have hκc := hκ.continuous
  have hAm := hA.measurableSet
  have hsa : ∀ s : ℝ, IsSelfAdjoint (K - ((2 * s : ℝ) : ℂ) • G) := fun s =>
    hK.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) hG)
  have hnorm : ∀ s : ℝ, ‖(κ s : ℂ) * cexp (I * S * s)‖ = κ s := fun s => by
    have e : I * S * s = I * ((S * s : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, e, norm_cexp_I, mul_one, norm_real, Real.norm_of_nonneg (hκ.nonneg s)]
  have hi1 : Integrable fun s => κ s * (1 + |s|) := by
    simpa only [pow_zero, one_mul] using R3.integrable_moment hκ 0
  have hu := norm_nonneg u
  -- the left side
  set f : ℝ → ℂ := fun s => (κ s : ℂ) * cexp (I * S * s) *
    ⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ with hfdef
  have bf : ∀ s, ‖f s‖ ≤ M * ‖u‖ ^ 2 * (κ s * (1 + |s|)) := fun s => by
    have h1 : ‖fcal negP (K - ((2 * s : ℝ) : ℂ) • G)‖ ≤ 1 * ‖K - ((2 * s : ℝ) : ℂ) • G‖ :=
      R3.norm_fcal_le_mul zero_le_one R3.abs_negP_le _
    have h2 := hκ.nonneg s
    rw [hfdef]
    simp only
    rw [norm_mul, hnorm]
    calc κ s * ‖⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ‖ ≤
          κ s * (‖u‖ * ((M * (1 + |s|)) * ‖u‖)) := by
          gcongr
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (h1.trans (by rw [one_mul]; exact hM s)) _
      _ = _ := by ring
  have cf : Continuous f := by
    have h1 := continuous_fcal_pencil hK hG R3.continuous_negP
    have h2 : Continuous fun s : ℝ => ⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ :=
      continuous_const.inner (h1.clm_apply continuous_const)
    exact Continuous.mul (by fun_prop) h2
  have jf : Integrable f := (hi1.const_mul _).mono' cf.aestronglyMeasurable (.of_forall bf)
  -- the right side
  set g : ℝ → ℝ → ℂ := fun t s => ((v t : ℝ) : ℂ) * ((κ s : ℂ) * cexp (I * S * s) *
    ⟪u, prop (K - ((2 * s : ℝ) : ℂ) • G) t u⟫_ℂ) with hg
  have cg : Continuous fun q : ℝ × ℝ => g q.1 q.2 := by
    have h2 : Continuous fun q : ℝ × ℝ => ⟪u, prop (K - ((2 * q.2 : ℝ) : ℂ) • G) q.1 u⟫_ℂ :=
      continuous_const.inner (((continuous_pencil K G).comp (f := fun q : ℝ × ℝ => (q.2, q.1))
        (by fun_prop)).clm_apply continuous_const)
    have h3 : Continuous fun q : ℝ × ℝ => ((v q.1 : ℝ) : ℂ) := hw.comp continuous_fst
    exact h3.mul (Continuous.mul (by fun_prop) h2)
  have bg : ∀ t s, ‖g t s‖ ≤ |v t| * (‖u‖ ^ 2 * κ s) := fun t s => by
    have h2 := hκ.nonneg s
    rw [hg]
    simp only
    rw [norm_mul, norm_mul, hnorm, norm_real, Real.norm_eq_abs]
    calc _ ≤ |v t| * (κ s * (‖u‖ * ‖u‖)) := by
          gcongr
          refine (norm_inner_le_norm _ _).trans ?_
          rw [Op.norm_prop_apply (hsa s)]
      _ = _ := by ring
  have jv : Integrable fun t => |v t| := by
    have := (hw.integrable_of_hasCompactSupport (μ := volume) hwc).norm
    simpa only [norm_real, Real.norm_eq_abs] using this
  have jg : Integrable (fun q : ℝ × ℝ => g q.1 q.2) (volume.prod volume) :=
    (jv.mul_prod (hκ.integrable.const_mul (‖u‖ ^ 2))).mono' cg.aestronglyMeasurable
      (.of_forall fun q => bg q.1 q.2)
  set Y : ℝ → ℂ := fun s => ∫ t, g t s with hY
  have jY : Integrable Y := jg.integral_prod_right
  have bY : ∀ s, ‖Y s‖ ≤ (∫ t, |v t|) * ‖u‖ ^ 2 * κ s := fun s => by
    refine (norm_integral_le_of_norm_le (jv.mul_const (‖u‖ ^ 2 * κ s)) (.of_forall fun t =>
      bg t s)).trans (le_of_eq ?_)
    rw [integral_mul_const]; ring
  have e1 : (∫ t : ℝ, ((v t : ℝ) : ℂ) * ∫ s, (κ s : ℂ) * cexp (I * S * s) *
      ⟪u, prop (K - ((2 * s : ℝ) : ℂ) • G) t u⟫_ℂ) = ∫ s, Y s := by
    simp only [← integral_const_mul]
    exact integral_integral_swap jg
  have e2 : conj ⟪u, opD K G κ S A (fun t => ((v t : ℝ) : ℂ)) u⟫_ℂ = ∫ s in A, Y s := by
    rw [inner_opD K G hκc S hA hw hwc, ← integral_conj]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    rw [inner_opT K G hw hwc, map_mul, ← integral_conj, ← integral_const_mul, hY]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have e3 : conj ((κ s : ℂ) * cexp (-(I * S * s))) = (κ s : ℂ) * cexp (I * S * s) := by
      rw [map_mul, conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [conj_ofReal]
    simp only [e3, map_mul, conj_ofReal, conj_inner_prop (hsa s), hg]
    ring
  have h1 := integral_add_compl hAm jf
  have h2 := integral_add_compl hAm jY
  rw [e1] at hf
  have e4 : (∫ s in A, f s) + (2 * Real.pi : ℂ)⁻¹ * (∫ s in A, Y s) =
      -(∫ s in Aᶜ, f s) - (2 * Real.pi : ℂ)⁻¹ * ∫ s in Aᶜ, Y s := by
    linear_combination h1 + (2 * Real.pi : ℂ)⁻¹ * h2 + hf
  rw [e2, e4]
  set τ := ∫ s in Aᶜ, κ s * (1 + |s|)
  have b1 : ‖∫ s in Aᶜ, f s‖ ≤ M * ‖u‖ ^ 2 * τ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi1.const_mul _).integrableOn (.of_forall bf)
  have hv0 : 0 ≤ ∫ t, |v t| := integral_nonneg fun t => abs_nonneg _
  have b2 : ‖∫ s in Aᶜ, Y s‖ ≤ (∫ t, |v t|) * ‖u‖ ^ 2 * τ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi1.const_mul _).integrableOn (.of_forall fun s => ?_)
    refine (bY s).trans ?_
    have h3 : κ s ≤ κ s * (1 + |s|) :=
      le_mul_of_one_le_right (hκ.nonneg s) (by linarith [abs_nonneg s])
    gcongr
  have b3 : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    have h3 : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h4 := Real.pi_gt_three
    rw [h3, norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  calc _ ≤ ‖∫ s in Aᶜ, f s‖ + ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖∫ s in Aᶜ, Y s‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul]
    _ ≤ M * ‖u‖ ^ 2 * τ + 1 * ((∫ t, |v t|) * ‖u‖ ^ 2 * τ) := by gcongr
    _ = _ := by ring

end Operator

/-! ### The energy of the crystal -/

section Crystal

variable {B : ℝ} {κ : ℝ → ℝ} {w : ℝ → ℂ}

/-- The average for the crystal. -/
def avgD (C : Cut d B) (κ : ℝ → ℝ) (S : ℝ) (w : ℝ → ℂ) (h : ℝ) : L2 d →L[ℂ] L2 d :=
  opD (hamh h C.m (bumpW d)) (opX (bumpW d)) κ S (win h) w

/-- `avgR` is a matrix element of the average. -/
theorem inner_avgD (C : Cut d B) (hκ : Continuous κ) (S : ℝ) (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) (z : Phase d) :
    ⟪pkf h z C.χS (gau0 0), avgD C κ S w h (pkf h z C.χS (gau0 0))⟫_ℂ =
      avgR C (bumpW d) κ S w h z := by
  obtain ⟨Bn, hW, -⟩ := exists_bounds_rods d
  rw [avgD, inner_opD _ _ hκ S (isCompact_win h) hw hwc, avgR_eq]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [inner_opT _ _ hw hwc, tel]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [mel, Ug, hamh_potS hW C.m hh.ne']

theorem latComm_avgD (C : Cut d B) (hκ : Continuous κ) (S : ℝ) (hw : Continuous w)
    (hwc : HasCompactSupport w) (h : ℝ) : Asm.LatComm (latt 6) (avgD C κ S w h) := by
  obtain ⟨Bn, hW, -⟩ := exists_bounds_rods d
  have hp : ∀ (a : Fin d → ℤ) x, bumpW d (x + latt 6 a) = bumpW d x := fun a x =>
    R12.invariant_bump d a x
  have h1 : Asm.LatComm (latt 6) (hamh h C.m (bumpW d)) := Asm.latComm_hamh hW.memLp hp h C.m
  have h2 : Asm.LatComm (latt 6) (opX (bumpW d)) := Asm.latComm_opX hW.memLp hp
  exact Asm.latComm_iff.2 fun a => commute_opD (Asm.latComm_iff.1 h1 a).symm
    (Asm.latComm_iff.1 h2 a).symm hκ S (isCompact_win h) hw hwc

/-- The integral of `avgR` over the cell. -/
theorem trace_avgD (C : Cut d B) (hκ : Continuous κ) (S : ℝ) (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun z => avgR C (bumpW d) κ S w h z) (Geom.cell d (.periodic 6) ×ˢ univ) ∧
    ∫ z in Geom.cell d (.periodic 6) ×ˢ univ, avgR C (bumpW d) κ S w h z =
      ((2 * Real.pi * h) ^ d * ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖ ^ 2 : ℝ) *
        ∫ x in Geom.cell d (.periodic 6), ⟪pt h x C.χS, avgD C κ S w h (pt h x C.χS)⟫_ℂ := by
  have h1 := trace_cell_packets (by norm_num : (0 : ℝ) < 6) C (latComm_avgD C hκ S hw hwc h)
    (gau0 0) hh
  simp only [inner_avgD C hκ S hw hwc hh] at h1
  exact h1

theorem gau0_norm_pos : 0 < ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h1 : (gau0 (d := d) 0) = 0 := by
    refine SchwartzMap.injective_toLp (p := 2) two_ne_zero volume (h.trans ?_)
    exact (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Pos d)))).symm
  have h2 := Ret.gau0_apply (d := d) 0 0
  rw [h1] at h2
  simp at h2

/-- The densities `⟨e_x, (K_s)₋ e_x⟩`. -/
def densN (C : Cut d B) (h : ℝ) (y : ℝ × Pos d) : ℝ :=
  dens h C.m (fun x => (1 + 2 * h * y.1) * bumpW d x) C.χS negP y.2

theorem continuous_densN (C : Cut d B) {h : ℝ} (hh : 0 < h) : Continuous (densN C h) :=
  R3.continuous_dens_pencil hh.ne' _ _ _ R3.continuous_negP

theorem continuous_phase (hκ : Continuous κ) (S : ℝ) :
    Continuous fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) := by fun_prop

theorem integrable_densN (C : Cut d B) (hκ : Continuous κ) (S : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun y : ℝ × Pos d => (κ y.1 : ℂ) * cexp (I * S * y.1) * ((densN C h y : ℝ) : ℂ))
      ((volume.restrict (win h)).prod (volume.restrict (Geom.cell d (.periodic 6)))) := by
  rw [Measure.prod_restrict]
  have h1 : Continuous fun y : ℝ × Pos d =>
      (κ y.1 : ℂ) * cexp (I * S * y.1) * ((densN C h y : ℝ) : ℂ) :=
    ((continuous_phase hκ S).comp continuous_fst).mul
      (continuous_ofReal.comp (continuous_densN C hh))
  exact (h1.continuousOn.integrableOn_compact ((isCompact_win h).prod
    (Loc.isBounded_geomCell (d := d) 6).isCompact_closure)).mono_set
      (prod_mono_right subset_closure)

/-- **The Fourier coefficient of the densities**, in terms of the packets. -/
theorem dens_osc (C : Cut d B) {δ S : ℝ} (hκ : IsKernel κ δ) (hS : δ < S)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθ0 : tsupport θ ⊆ Ioi 0)
    (hθ1 : ∀ t, S - δ ≤ 2 * 6 * t → 2 * 1 * t ≤ S + δ → θ t = 1)
    (hw : Continuous fun t => ((θ t / t ^ 2 : ℝ) : ℂ))
    (hwc : HasCompactSupport fun t => ((θ t / t ^ 2 : ℝ) : ℂ)) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
      ‖(∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
          ((∫ x in Geom.cell d (.periodic 6), densN C h (s, x) : ℝ) : ℂ)) +
        (2 * Real.pi : ℂ)⁻¹ * ((((2 * Real.pi * h) ^ d *
          ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖ ^ 2)⁻¹ : ℝ) : ℂ) *
            conj (∫ z in Geom.cell d (.periodic 6) ×ˢ univ,
              avgR C (bumpW d) κ S (fun t => ((θ t / t ^ 2 : ℝ) : ℂ)) h z)‖ ≤ A * h ^ 4 := by
  obtain ⟨B₁, hW, -⟩ := exists_bounds_rods d
  obtain ⟨B₂, hm⟩ : ∃ B₂ : ℕ → ℝ, CbB 1 B₂ C.m := by
    choose B₂ hB₂ using C.m_bounded
    exact ⟨B₂, C.m_smooth, fun n x => by simpa using hB₂ n x⟩
  have hB1 := hW.nonneg zero_le_one 0
  have hB2 := hm.nonneg zero_le_one 0
  have hκc := hκ.continuous
  obtain ⟨A, hA, htail⟩ := R3.integral_tail_le hκ (d + 5)
  set Q := Geom.cell d (.periodic 6) with hQ
  have hQb : Bornology.IsBounded Q := Loc.isBounded_geomCell (d := d) 6
  set v : ℝ → ℝ := fun t => θ t / t ^ 2
  set V := ∫ t, |v t|
  have hV : 0 ≤ V := integral_nonneg fun t => abs_nonneg _
  set c := (∫ p, C.χ p ^ 2) / (2 * Real.pi) ^ d with hc
  have hc0 : 0 ≤ c := div_nonneg (integral_nonneg fun p => by positivity) (by positivity)
  set M := B₂ 0 + 3 * B₁ 0
  have hM : 0 ≤ M := by positivity
  refine ⟨(M + V) * A * c * volume.real Q, by positivity, fun h hh hh1 => ?_⟩
  have hi : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1
  set K := hamh h C.m (bumpW d)
  set G := opX (bumpW d)
  have hK : IsSelfAdjoint K := Op.isSelfAdjoint_hamh h C.m _
  have hG : IsSelfAdjoint G := Op.isSelfAdjoint_opX _
  have hGa : ∀ u : L2 d, 1 * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re := R3.le_form_opX hW (one_le_bumpW d)
  have hGb : ∀ u : L2 d, (⟪u, G u⟫_ℂ).re ≤ 6 * ‖u‖ ^ 2 :=
    Asm.form_opX_le (fun x => (bumpW_pos d x).le) fun x => by linarith [bumpW_le d x]
  have hMs : ∀ s : ℝ, ‖K - ((2 * s : ℝ) : ℂ) • G‖ ≤ M * h⁻¹ * (1 + |s|) := fun s => by
    rw [← R3.hamh_pencil hh.ne']; exact R3.norm_pencil_le hm hW hh hh1 s
  -- for every point `x`
  have key : ∀ x : Pos d, ‖(∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
      ((densN C h (s, x) : ℝ) : ℂ)) + (2 * Real.pi : ℂ)⁻¹ *
        conj ⟪pt h x C.χS, avgD C κ S (fun t => ((v t : ℝ) : ℂ)) h (pt h x C.χS)⟫_ℂ‖ ≤
      (M + V) * A * c * h ^ 4 := fun x => by
    have h1 := filter_window (K := K) (G := G) hκ hS hK hG one_pos hGa hGb hθ hθc hθ0 hθ1 hw hwc
      (isCompact_win h) hMs (pt h x C.χS)
    have e1 : ∀ s : ℝ, ((densN C h (s, x) : ℝ) : ℂ) =
        ⟪pt h x C.χS, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) (pt h x C.χS)⟫_ℂ := fun s => by
      rw [densN, dens, R3.hamh_pencil hh.ne', Op.ofReal_re_inner_fcal]
    simp only [e1]
    refine h1.trans ?_
    have e2 : ‖pt h x C.χS‖ ^ 2 = c * (h ^ d)⁻¹ := by
      rw [hc, ← Asm.norm_pt_χS_sq C hh x, mul_pow (2 * Real.pi) h d]
      field_simp
    rw [e2]
    have h2 := htail h hh
    have h3 : 0 ≤ ∫ s in (win h)ᶜ, κ s * (1 + |s|) := integral_nonneg fun s =>
      mul_nonneg (hκ.nonneg s) (by positivity)
    calc _ ≤ ((M + V) * h⁻¹) * (A * h ^ (d + 5)) * (c * (h ^ d)⁻¹) := by
          gcongr
          have : V ≤ V * h⁻¹ := le_mul_of_one_le_right hV hi
          linarith
      _ = _ := by
          rw [show d + 5 = d + 1 + 4 by ring, pow_add h (d + 1) 4, pow_succ h d]
          field_simp
  -- the integral over the cell
  have cN := continuous_densN C hh
  have e3 : ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * ((∫ x in Q, densN C h (s, x) : ℝ) : ℂ) =
      ∫ x in Q, ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * ((densN C h (s, x) : ℝ) : ℂ) := by
    have h1 := integral_integral_swap (f := fun (s : ℝ) (x : Pos d) =>
      (κ s : ℂ) * cexp (I * S * s) * ((densN C h (s, x) : ℝ) : ℂ)) (integrable_densN C hκc S hh)
    rw [← h1]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    rw [integral_const_mul, integral_complex_ofReal]
  have i1 : IntegrableOn (fun x => ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
      ((densN C h (s, x) : ℝ) : ℂ)) Q := (integrable_densN C hκc S hh).integral_prod_right
  have c2 : Continuous fun x : Pos d =>
      conj ⟪pt h x C.χS, avgD C κ S (fun t => ((v t : ℝ) : ℂ)) h (pt h x C.χS)⟫_ℂ := by
    have h1 := Asm.continuous_pt h C.χS
    exact continuous_conj.comp (h1.inner ((ContinuousLinearMap.continuous _).comp h1))
  have i2 : IntegrableOn (fun x => (2 * Real.pi : ℂ)⁻¹ *
      conj ⟪pt h x C.χS, avgD C κ S (fun t => ((v t : ℝ) : ℂ)) h (pt h x C.χS)⟫_ℂ) Q :=
    ((continuous_const.mul c2).continuousOn.integrableOn_compact
      hQb.isCompact_closure).mono_set subset_closure
  obtain ⟨-, e4⟩ := trace_avgD C hκc S hw hwc hh
  set g := ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖ with hg
  have hg0 : 0 < g := gau0_norm_pos
  have hP : 0 < (2 * Real.pi * h) ^ d * g ^ 2 := by have := Real.pi_pos; positivity
  have e5 : (2 * Real.pi : ℂ)⁻¹ * ((((2 * Real.pi * h) ^ d * g ^ 2)⁻¹ : ℝ) : ℂ) *
      conj (∫ z in Q ×ˢ univ, avgR C (bumpW d) κ S (fun t => ((v t : ℝ) : ℂ)) h z) =
      ∫ x in Q, (2 * Real.pi : ℂ)⁻¹ *
        conj ⟪pt h x C.χS, avgD C κ S (fun t => ((v t : ℝ) : ℂ)) h (pt h x C.χS)⟫_ℂ := by
    rw [e4, map_mul, conj_ofReal, integral_const_mul, integral_conj, mul_assoc, ← mul_assoc
      ((((2 * Real.pi * h) ^ d * g ^ 2)⁻¹ : ℝ) : ℂ), ← ofReal_mul, inv_mul_cancel₀ hP.ne',
      ofReal_one, one_mul]
  rw [e3, e5, ← integral_add i1 i2]
  refine (norm_setIntegral_le_of_norm_le_const hQb.measure_lt_top fun x _ => key x).trans
    (le_of_eq ?_)
  ring

theorem tel_add (C : Cut d B) {h : ℝ} (hh : 0 < h) {w₁ w₂ : ℝ → ℂ} (h₁ : Continuous w₁)
    (c₁ : HasCompactSupport w₁) (h₂ : Continuous w₂) (c₂ : HasCompactSupport w₂) (s : ℝ)
    (z : Phase d) : tel C (bumpW d) (fun t => w₁ t + w₂ t) h s z =
      tel C (bumpW d) w₁ h s z + tel C (bumpW d) w₂ h s z := by
  obtain ⟨Bn, hW, -⟩ := exists_bounds_rods d
  have cm : Continuous fun t => mel C (bumpW d) h s z t :=
    (continuous_mel C hW (h := h) hh).comp
      (g := fun q : (ℝ × Phase d) × ℝ => mel C (bumpW d) h q.1.1 q.1.2 q.2)
      (f := fun t : ℝ => ((s, z), t)) (by fun_prop)
  have i₁ : Integrable fun t => w₁ t * mel C (bumpW d) h s z t :=
    (h₁.mul cm).integrable_of_hasCompactSupport c₁.mul_right
  have i₂ : Integrable fun t => w₂ t * mel C (bumpW d) h s z t :=
    (h₂.mul cm).integrable_of_hasCompactSupport c₂.mul_right
  rw [tel, tel, tel, ← integral_add i₁ i₂]
  exact integral_congr_ae (.of_forall fun t => by simp only; ring)

theorem avgR_add (C : Cut d B) (hκ : Continuous κ) (S : ℝ) {h : ℝ} (hh : 0 < h) {w₁ w₂ : ℝ → ℂ}
    (h₁ : Continuous w₁) (c₁ : HasCompactSupport w₁) (h₂ : Continuous w₂)
    (c₂ : HasCompactSupport w₂) (z : Phase d) :
    avgR C (bumpW d) κ S (fun t => w₁ t + w₂ t) h z =
      avgR C (bumpW d) κ S w₁ h z + avgR C (bumpW d) κ S w₂ h z := by
  obtain ⟨Bn, hW, -⟩ := exists_bounds_rods d
  have ci : ∀ {w : ℝ → ℂ}, Continuous w → HasCompactSupport w → IntegrableOn (fun s : ℝ =>
      (κ s : ℂ) * cexp (-(I * S * s)) * tel C (bumpW d) w h s z) (win h) := fun hw hc => by
    have h1 := (continuous_tel C hW hw hc hh).comp (g := fun q : ℝ × Phase d =>
      tel C (bumpW d) _ h q.1 q.2) (f := fun s : ℝ => (s, z)) (by fun_prop)
    have h2 : Continuous fun s : ℝ => (κ s : ℂ) * cexp (-(I * S * s)) := by fun_prop
    exact (h2.mul h1).continuousOn.integrableOn_compact (isCompact_win h)
  rw [avgR_eq, avgR_eq, avgR_eq, ← integral_add (ci h₁ c₁) (ci h₂ c₂)]
  exact integral_congr_ae (.of_forall fun s => by
    simp only [tel_add C hh h₁ c₁ h₂ c₂]; ring)

/-- The time weight `θ/t²` is smooth. -/
theorem contDiff_div_sq {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : tsupport θ ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun t => θ t / t ^ 2 := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : θ =ᶠ[𝓝 0] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl (0 : ℝ) (hθ0 h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with t ht
    rw [ht, zero_div]
  · exact hθ.contDiffAt.div (contDiffAt_id.pow 2) (pow_ne_zero 2 ht)

/-- `S/24 ≤ T ≤ 3S/4` for the circles. -/
theorem circT_mem {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) :
    0 < circS r₀ ∧ 0 < circT r₀ ∧ circS r₀ / 24 ≤ circT r₀ ∧ circT r₀ ≤ 3 * circS r₀ / 4 := by
  have h0 : 0 < r₀ := hr.pos.trans hr.lt
  have h1 := expNegInvGlue.nonneg (1 - r₀)
  have h2 := glue_le_one (1 - r₀)
  have h3 : r₀ ≤ FB r₀ := by rw [FB]; nlinarith
  have h4 : FB r₀ ≤ 6 * r₀ := by rw [FB]; nlinarith
  have h5 : 0 < √(FB r₀) := Real.sqrt_pos.2 (h0.trans_le h3)
  have h6 : √(FB r₀) * √(FB r₀) = FB r₀ := Real.mul_self_sqrt (h0.trans_le h3).le
  have hpi := Real.pi_pos
  refine ⟨by rw [circS]; positivity, by rw [circT]; positivity, ?_, ?_⟩
  · rw [circS, circT, le_div_iff₀ h5]
    calc 2 * Real.pi * √(FB r₀) / 24 * √(FB r₀) = Real.pi * (FB r₀ / 12) := by
          linear_combination (2 * Real.pi / 24) * h6
      _ ≤ Real.pi * r₀ := by gcongr; linarith
  · rw [circS, circT, div_le_iff₀ h5]
    calc Real.pi * r₀ ≤ Real.pi * (3 / 2 * FB r₀) := by gcongr; linarith
      _ = _ := by linear_combination -(3 * (2 * Real.pi) / 4) * h6

/-- **The trace of the average** has the size `h^{(d+2)/2}`. -/
theorem trace_lower (hd : d = 2 ∨ d = 3) (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B)
    (hrad : IsRad C) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hw0 : tsupport w ⊆ Ioi 0) (hwT : w (circT r₀) ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ κ δ, IsKernel κ δ → δ ≤ δ₀ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      c * h ^ (((d : ℝ) + 2) / 2) ≤ ‖∫ z in Geom.cell d (.periodic 6) ×ˢ univ,
        avgR C (bumpW d) κ (circS r₀) w h z‖ := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : (d : ℝ) ≤ 3 := by rcases hd with rfl | rfl <;> norm_num
  obtain ⟨a, ε, ha, hε, hnear⟩ := near_part_limit hd2 hB C hrad hr
  let η : ContDiffBump (circT r₀) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hη : ContDiff ℝ ∞ fun t => ((η t : ℝ) : ℂ) := ofRealCLM.contDiff.comp η.contDiff
  have hη0 : ∀ t, ε ≤ |t - circT r₀| → ((η t : ℝ) : ℂ) = 0 := fun t ht => by
    rw [η.zero_of_le_dist (by simpa [Real.dist_eq] using ht), ofReal_zero]
  have hη1 : ∀ t, |t - circT r₀| ≤ ε / 2 → ((η t : ℝ) : ℂ) = 1 := fun t ht => by
    rw [η.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht), ofReal_one]
  set w₁ : ℝ → ℂ := fun t => (1 - ((η t : ℝ) : ℂ)) * w t with hw₁
  set w₂ : ℝ → ℂ := fun t => ((η t : ℝ) : ℂ) * w t with hw₂
  have d1 : ContDiff ℝ ∞ w₁ := (contDiff_const.sub hη).mul hw
  have d2 : ContDiff ℝ ∞ w₂ := hη.mul hw
  have k1 : HasCompactSupport w₁ := hwc.mul_left
  have k2 : HasCompactSupport w₂ := hwc.mul_left
  have t1 : tsupport w₁ ⊆ Ioi 0 := tsupport_mul_subset_right.trans hw0
  have t2 : tsupport w₂ ⊆ Ioi 0 := tsupport_mul_subset_right.trans hw0
  have e : w = fun t => w₁ t + w₂ t := by funext t; simp only [hw₁, hw₂]; ring
  obtain ⟨δ₁, hδ₁, f1⟩ := far_part hd2 hB C hr d1 k1 t1 (half_pos hε)
  obtain ⟨δ₂, hδ₂, f2⟩ := far_part hd2 hB C hr d2 k2 t2 hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun κ δ hκ hδ => ?_⟩
  obtain ⟨A₁, hA₁, g1⟩ := f1 κ δ hκ (hδ.trans (min_le_left _ _)) 4
  obtain ⟨A₂, hA₂, g2⟩ := f2 κ δ hκ (hδ.trans (min_le_right _ _)) 4
  have lim := (hnear w₂ d2 (fun t ht => by simp only [hw₂, hη0 t ht, zero_mul]) κ δ hκ).norm
  have hL : w₂ (circT r₀) * a ≠ 0 := by
    refine mul_ne_zero ?_ ha
    simp only [hw₂]
    rwa [hη1 _ (by rw [sub_self, abs_zero]; positivity), one_mul]
  set L := ‖w₂ (circT r₀) * a‖
  have hL0 : 0 < L := norm_pos_iff.2 hL
  have hsmall : Tendsto (fun h : ℝ => (A₁ + A₂) * h ^ (4 - ((d : ℝ) + 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < 4 - ((d : ℝ) + 2) / 2 := by linarith
    have h2 := (Real.continuousAt_rpow_const 0 (4 - ((d : ℝ) + 2) / 2) (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h2
    simpa using (h2.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (A₁ + A₂)
  refine ⟨L / 4, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, lim.eventually_const_lt (half_lt_self hL0),
    hsmall.eventually_le_const (show 0 < L / 4 by positivity)] with h hh h1 h2
  have hh0 : 0 < h := hh.1
  have hκc := hκ.continuous
  obtain ⟨-, u1⟩ := g1 h hh0 hh.2
  have u1' := u1 fun t ht => by simp only [hw₁, hη1 t ht, sub_self, zero_mul]
  obtain ⟨u2, -⟩ := g2 h hh0 hh.2
  obtain ⟨i1, -⟩ := trace_avgD C hκc (circS r₀) d1.continuous k1 hh0
  obtain ⟨i2, -⟩ := trace_avgD C hκc (circS r₀) d2.continuous k2 hh0
  have hp : 0 < h ^ (((d : ℝ) + 2) / 2) := Real.rpow_pos_of_pos hh0 _
  have hpe : h ^ (-((d : ℝ) + 2) / 2) = (h ^ (((d : ℝ) + 2) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hh0.le]
  have e2 : ∫ z in Geom.cell d (.periodic 6) ×ˢ univ, avgR C (bumpW d) κ (circS r₀) w h z =
      (∫ z in Geom.cell d (.periodic 6) ×ˢ univ, avgR C (bumpW d) κ (circS r₀) w₁ h z) +
      ((∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) ∩ circTube d r₀ ε,
          avgR C (bumpW d) κ (circS r₀) w₂ h z) +
        ∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) \ circTube d r₀ ε,
          avgR C (bumpW d) κ (circS r₀) w₂ h z) := by
    rw [integral_inter_add_sdiff (R9.measurableSet_circTube d r₀ ε) i2, ← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [e, avgR_add C hκc _ hh0 d1.continuous k1 d2.continuous k2]
  rw [e2]
  set X := ∫ z in Geom.cell d (.periodic 6) ×ˢ univ, avgR C (bumpW d) κ (circS r₀) w₁ h z
  set Y := ∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) ∩ circTube d r₀ ε,
    avgR C (bumpW d) κ (circS r₀) w₂ h z
  set Z := ∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) \ circTube d r₀ ε,
    avgR C (bumpW d) κ (circS r₀) w₂ h z
  have h3 : L / 2 * h ^ (((d : ℝ) + 2) / 2) ≤ ‖Y‖ := by
    rw [norm_mul, norm_mul, ← mul_neg, ← ofReal_neg, norm_cexp_I, mul_one, norm_real, hpe,
      Real.norm_of_nonneg (inv_pos.2 hp).le, lt_inv_mul_iff₀ hp] at h1
    linarith
  have h4 : (A₁ + A₂) * h ^ 4 ≤ L / 4 * h ^ (((d : ℝ) + 2) / 2) := by
    have h5 : h ^ 4 = h ^ (4 - ((d : ℝ) + 2) / 2) * h ^ (((d : ℝ) + 2) / 2) := by
      rw [← Real.rpow_add hh0, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [h5, ← mul_assoc]; gcongr
  have h6 : ‖Y‖ ≤ ‖X + (Y + Z)‖ + ‖X‖ + ‖Z‖ := by
    have h7 : Y = X + (Y + Z) - X - Z := by ring
    calc ‖Y‖ = ‖X + (Y + Z) - X - Z‖ := by rw [← h7]
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  linarith

end Crystal

end R11

variable {d : ℕ}

open R11 in
/-- **T9** (the closed circles).  One Fourier coefficient of the energy has the size `h^{2+d/2}`. -/
theorem fourier_osc (hd : d = 2 ∨ d = 3) {B : ℝ}
    (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B) (hrad : IsRad C) : ∃ S δ₁ : ℝ, 0 < δ₁ ∧
    ∀ κ δ, IsKernel κ δ → δ ≤ δ₁ →
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → c * h ^ (2 + d / 2 : ℝ) ≤
      ‖∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * oscE 6 C (densityOf (bumpW d)) h s‖ := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : (d : ℝ) ≤ 3 := by rcases hd with rfl | rfl <;> norm_num
  obtain ⟨r₁, r₀, hr⟩ := exists_isShape
  obtain ⟨hS0, hT0, hST, hTS⟩ := circT_mem hr
  set S := circS r₀ with hS
  set T := circT r₀ with hT
  -- the time weight
  let θ : ContDiffBump (19 * S / 48) := ⟨17 * S / 48, 18 * S / 48, by positivity, by linarith⟩
  have hθs : tsupport θ ⊆ Ioi 0 := fun t ht => by
    rw [θ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at ht
    have h1 := (abs_le.1 ht).1
    change -(18 * S / 48) ≤ _ at h1
    simp only [mem_Ioi]; linarith
  have hθ1 : ∀ t, S / 24 ≤ t → t ≤ 3 * S / 4 → θ t = 1 := fun t h1 h2 => by
    refine θ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    change _ ≤ 17 * S / 48
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set w : ℝ → ℂ := fun t => ((θ t / t ^ 2 : ℝ) : ℂ) with hw
  have cw : ContDiff ℝ ∞ w := ofRealCLM.contDiff.comp (contDiff_div_sq θ.contDiff hθs)
  have hsupp : tsupport w ⊆ tsupport θ := by
    refine closure_mono fun t ht => ?_
    contrapose ht
    simp only [hw, Function.mem_support, not_not] at ht ⊢
    rw [ht, zero_div, ofReal_zero]
  have hwc : HasCompactSupport w := θ.hasCompactSupport.mono' (subset_closure.trans hsupp)
  have hwT : w T ≠ 0 := by
    simp only [hw]
    rw [hθ1 T hST hTS]
    exact_mod_cast (by positivity : 1 / T ^ 2 ≠ 0)
  obtain ⟨δ₀, hδ₀, htr⟩ := trace_lower hd hB C hrad hr cw hwc (hsupp.trans hθs) hwT
  refine ⟨S, min (S / 2) δ₀, by positivity, fun κ δ hκ hδ => ?_⟩
  have hδS : δ ≤ S / 2 := hδ.trans (min_le_left _ _)
  have hδ' : δ < S := by linarith
  obtain ⟨c, hc, hev⟩ := htr κ δ hκ (hδ.trans (min_le_right _ _))
  obtain ⟨A₃, hA₃, hdens⟩ := dens_osc C hκ hδ' θ.contDiff θ.hasCompactSupport hθs
    (fun t h1 h2 => hθ1 t (by linarith) (by linarith)) cw.continuous hwc
  obtain ⟨A₁, h₁, hA₁, hh₁, s1⟩ := smooth_osc hκ hδ' (1 + d / 2)
  obtain ⟨A₂, h₂, hA₂, hh₂, s2⟩ := smooth_osc hκ hδ' (d / 2)
  have hκc := hκ.continuous
  set Q := Geom.cell d (.periodic 6) with hQ
  set e₀ : ℝ := ∫ x in Q, eTF d (bumpW d x) with he₀
  set g₀ : ℝ := expectedCoeff d * gradR Q (densityOf (bumpW d)) with hg₀
  set g := ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖ with hg
  have hg0 : 0 < g := gau0_norm_pos
  have hpi := Real.pi_pos
  set c₃ : ℝ := (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ d * g ^ 2)⁻¹ with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  set A := A₃ + |e₀| * A₁ + |g₀| * A₂ with hA
  have hA0 : 0 ≤ A := by positivity
  have hsmall : Tendsto (fun h : ℝ => A * h ^ (2 - (d : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < 2 - (d : ℝ) / 2 := by linarith
    have h2 := (Real.continuousAt_rpow_const 0 (2 - (d : ℝ) / 2) (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h2
    simpa using (h2.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul A
  have hfin : ∀ᶠ h in 𝓝[>] (0 : ℝ), c₃ * c / 2 * h ^ (2 + d / 2 : ℝ) ≤
      ‖∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * oscE 6 C (densityOf (bumpW d)) h s‖ := by
    filter_upwards [hev, Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hh₁, Ioc_mem_nhdsGT hh₂,
      hsmall.eventually_le_const (show 0 < c₃ * c / 2 by positivity)] with h hZ hh hle1 hle2 hsm
    have hh0 : 0 < h := hh.1
    obtain ⟨i1, b1⟩ := s1 h hh0 hle1.2
    obtain ⟨i2, b2⟩ := s2 h hh0 hle2.2
    have b3 := hdens h hh0 hh.2
    set Z := ∫ z in Q ×ˢ univ, avgR C (bumpW d) κ S w h z
    have i3 : IntegrableOn (fun s : ℝ => (κ s : ℂ) * cexp (I * S * s) *
        ((∫ x in Q, densN C h (s, x) : ℝ) : ℂ)) (win h) := by
      have h1 := (integrable_densN C hκc S hh0).integral_prod_left
      refine h1.congr (.of_forall fun s => ?_)
      simp only
      rw [integral_const_mul, integral_complex_ofReal]
    set X := ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
      ((∫ x in Q, densN C h (s, x) : ℝ) : ℂ)
    set P₁ := ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
      (((1 + 2 * h * s) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ)
    set P₂ := ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) *
      (((1 + 2 * h * s) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
    have e1 : ∫ s in win h, (κ s : ℂ) * cexp (I * S * s) * oscE 6 C (densityOf (bumpW d)) h s =
        ((h ^ (d + 1) : ℝ) : ℂ) * X - (e₀ : ℂ) * P₁ + ((h ^ 2 * g₀ : ℝ) : ℂ) * P₂ := by
      have j1 : IntegrableOn (fun s : ℝ => ((h ^ (d + 1) : ℝ) : ℂ) * ((κ s : ℂ) *
          cexp (I * S * s) * ((∫ x in Q, densN C h (s, x) : ℝ) : ℂ)) - (e₀ : ℂ) * ((κ s : ℂ) *
            cexp (I * S * s) * (((1 + 2 * h * s) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ))) (win h) :=
        (i3.const_mul _).sub (i1.const_mul _)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i3.const_mul _) (i1.const_mul _), ← integral_add j1 (i2.const_mul _)]
      refine integral_congr_ae (.of_forall fun s => ?_)
      have e2 : oscE 6 C (densityOf (bumpW d)) h s = h ^ (d + 1) * (∫ x in Q, densN C h (s, x)) -
          (1 + 2 * h * s) ^ (1 + (d : ℝ) / 2) * e₀ +
            h ^ 2 * (1 + 2 * h * s) ^ ((d : ℝ) / 2) * g₀ := by
        rw [oscE, potential_bump hd2]; rfl
      simp only [e2]
      push_cast; ring
    rw [e1]
    set q : ℂ := (2 * Real.pi : ℂ)⁻¹ * ((((2 * Real.pi * h) ^ d * g ^ 2)⁻¹ : ℝ) : ℂ) with hq
    have hqn : ‖q‖ = (2 * Real.pi)⁻¹ * ((2 * Real.pi * h) ^ d * g ^ 2)⁻¹ := by
      have h3 : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [hq, h3, ← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have hpow : h ^ (d + 1) * ‖q‖ = c₃ * h := by
      rw [hqn, hc₃, mul_pow (2 * Real.pi) h d, pow_succ]; field_simp
    have hX : ‖q‖ * ‖Z‖ ≤ ‖X‖ + A₃ * h ^ 4 := by
      have h1 : q * conj Z = X + q * conj Z - X := by ring
      calc ‖q‖ * ‖Z‖ = ‖q * conj Z‖ := by rw [norm_mul q, RCLike.norm_conj]
        _ = ‖X + q * conj Z - X‖ := by rw [← h1]
        _ ≤ ‖X + q * conj Z‖ + ‖X‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hhd : h ^ (d + 1) ≤ 1 := pow_le_one₀ hh0.le hh.2
    have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh.2
    have hY : h ^ (d + 1) * ‖X‖ ≤ ‖((h ^ (d + 1) : ℝ) : ℂ) * X - (e₀ : ℂ) * P₁ +
        ((h ^ 2 * g₀ : ℝ) : ℂ) * P₂‖ + |e₀| * (A₁ * h ^ 4) + |g₀| * (A₂ * h ^ 4) := by
      set J := ((h ^ (d + 1) : ℝ) : ℂ) * X - (e₀ : ℂ) * P₁ + ((h ^ 2 * g₀ : ℝ) : ℂ) * P₂
      have h1 : ((h ^ (d + 1) : ℝ) : ℂ) * X = J + (e₀ : ℂ) * P₁ - ((h ^ 2 * g₀ : ℝ) : ℂ) * P₂ := by
        simp only [J]; ring
      have h2 : ‖(e₀ : ℂ) * P₁‖ ≤ |e₀| * (A₁ * h ^ 4) := by
        rw [norm_mul, norm_real, Real.norm_eq_abs]; gcongr
      have h3 : ‖((h ^ 2 * g₀ : ℝ) : ℂ) * P₂‖ ≤ |g₀| * (A₂ * h ^ 4) := by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        calc h ^ 2 * |g₀| * ‖P₂‖ ≤ 1 * |g₀| * (A₂ * h ^ 4) := by gcongr
          _ = _ := by ring
      calc h ^ (d + 1) * ‖X‖ = ‖((h ^ (d + 1) : ℝ) : ℂ) * X‖ := by
            rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖J‖ + ‖(e₀ : ℂ) * P₁‖ + ‖((h ^ 2 * g₀ : ℝ) : ℂ) * P₂‖ := by
            rw [h1]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by gcongr
    have hZ1 : c₃ * c * h ^ (2 + d / 2 : ℝ) ≤ h ^ (d + 1) * (‖q‖ * ‖Z‖) := by
      have h1 : h ^ (2 + d / 2 : ℝ) = h * h ^ (((d : ℝ) + 2) / 2) := by
        rw [← Real.rpow_one_add' hh0.le (by positivity)]; congr 1; ring
      rw [← mul_assoc, hpow, h1]
      calc c₃ * c * (h * h ^ (((d : ℝ) + 2) / 2)) = c₃ * h * (c * h ^ (((d : ℝ) + 2) / 2)) := by
            ring
        _ ≤ _ := by gcongr
    have h4 : A * h ^ 4 ≤ c₃ * c / 2 * h ^ (2 + d / 2 : ℝ) := by
      have h5 : h ^ 4 = h ^ (2 - (d : ℝ) / 2) * h ^ (2 + d / 2 : ℝ) := by
        rw [← Real.rpow_add hh0, ← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [h5, ← mul_assoc]
      have := Real.rpow_pos_of_pos hh0 (2 + d / 2 : ℝ)
      gcongr
    have h6 : h ^ (d + 1) * (‖q‖ * ‖Z‖) ≤ h ^ (d + 1) * ‖X‖ + A₃ * h ^ 4 := by
      calc _ ≤ h ^ (d + 1) * (‖X‖ + A₃ * h ^ 4) := by gcongr
        _ = h ^ (d + 1) * ‖X‖ + h ^ (d + 1) * (A₃ * h ^ 4) := by ring
        _ ≤ h ^ (d + 1) * ‖X‖ + 1 * (A₃ * h ^ 4) := by gcongr
        _ = _ := by ring
    rw [hA] at h4
    linarith
  obtain ⟨h₀, hh₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hfin
  exact ⟨c₃ * c / 2, h₀, by positivity, hh₀, fun h hh hle => hsub ⟨hh, hle⟩⟩

end NextOrder.Fourth.Rods

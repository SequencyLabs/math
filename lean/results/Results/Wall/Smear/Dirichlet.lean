import Results.Wall.Smear.Energy

/-! Integration by parts for the potential of finitely many smeared charges. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.Sm

variable (σ : Smear) {m : ℕ} (w : Fin m → ℝ) (c : Fin m → E3)

/-- Integration by parts in one direction against a Lipschitz function of compact support. -/
theorem parts_one {f : E3 → ℝ} {C : NNReal} (hf : LipschitzWith C f) (hfc : HasCompactSupport f)
    (a : Fin 3) :
    ∫ x, dpot σ w c a x * lineDeriv ℝ f x (ev a)
      = -∫ x, fderiv ℝ (dpot σ w c a) x (ev a) * f x := by
  obtain ⟨R, hR⟩ := hfc.isBounded.subset_ball (0 : E3)
  set R' := max R 1 with hR'
  have hR1 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let χ : ContDiffBump (0 : E3) := ⟨R', R' + 1, hR1, lt_add_one _⟩
  have hχ : ∀ x ∈ tsupport f, (χ : E3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx
    have hx' : x ∈ Metric.ball (0 : E3) R' :=
      Metric.ball_subset_ball (le_max_left _ _) (hR hx)
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  set v : E3 → ℝ := fun x => χ x * dpot σ w c a x with hv
  have hvs : ContDiff ℝ ∞ v := χ.contDiff.mul (dpot_smooth σ w c a)
  have hvc : HasCompactSupport v := χ.hasCompactSupport.mul_right
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hvs (by norm_num)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hD hf hfc (ev a)
  have e1 : (fun x => lineDeriv ℝ v x (ev a) * f x)
      = fun x => fderiv ℝ (dpot σ w c a) x (ev a) * f x := by
    funext x
    by_cases hx : x ∈ tsupport f
    · have h : v =ᶠ[𝓝 x] dpot σ w c a := by
        filter_upwards [hχ x hx] with y hy
        simp only [hv, hy, one_mul]
      rw [(hvs.differentiable (by norm_num) x).lineDeriv_eq_fderiv, h.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have e2 : (fun x => lineDeriv ℝ f x (-ev a) * v x)
      = fun x => -(dpot σ w c a x * lineDeriv ℝ f x (ev a)) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · have h : v x = dpot σ w c a x := by
        simp only [hv, (hχ x hx).eq_of_nhds, one_mul]
      rw [h, lineDeriv_neg]
      ring
    · have h : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      rw [h.lineDeriv_eq, h.lineDeriv_eq]
      simp [lineDeriv]
  rw [e1, e2, integral_neg] at key
  linarith

/-- A partial derivative of a Lipschitz function of compact support times `dpot` is integrable. -/
theorem integrable_parts {f : E3 → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (hfc : HasCompactSupport f) (a : Fin 3) :
    Integrable fun x => dpot σ w c a x * lineDeriv ℝ f x (ev a) := by
  have hz : ∀ x ∉ tsupport f, lineDeriv ℝ f x (ev a) = 0 := by
    intro x hx
    have h : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    rw [h.lineDeriv_eq]
    simp [lineDeriv]
  have h1 : IntegrableOn (fun x => dpot σ w c a x * lineDeriv ℝ f x (ev a)) (tsupport f) := by
    refine Integrable.mono'
      (g := fun x => ‖dpot σ w c a x‖ * ((C : ℝ) * ‖ev a‖)) ?_ ?_ (.of_forall fun x => ?_)
    · exact (((dpot_smooth σ w c a).continuous.norm.mul continuous_const).continuousOn
        ).integrableOn_compact hfc
    · exact ((dpot_smooth σ w c a).continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_lineDeriv hf.continuous volume)).restrict
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_lineDeriv_le_of_lipschitz ℝ hf) (norm_nonneg _)
  refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [hz x hx, mul_zero]

/-- The weak form of `-Δu = 4π Σ wᵢ ς(· - cᵢ)`. -/
theorem weak_eq {f : E3 → ℝ} {C : NNReal} (hf : LipschitzWith C f) (hfc : HasCompactSupport f) :
    ∫ x, ∑ a, dpot σ w c a x * lineDeriv ℝ f x (ev a)
      = 4 * Real.pi * ∫ x, chg σ w c x * f x := by
  have hi : ∀ a, Integrable fun x => fderiv ℝ (dpot σ w c a) x (ev a) * f x := by
    intro a
    have h : Continuous fun x => fderiv ℝ (dpot σ w c a) x (ev a) :=
      ((dpot_smooth σ w c a).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (h.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  rw [integral_finsetSum _ fun a _ => integrable_parts σ w c hf hfc a]
  simp only [parts_one σ w c hf hfc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun a _ => hi a, ← integral_neg,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← Finset.sum_mul, sum_fderiv_dpot]
  ring

/-- A continuous function with decay `|x|⁻⁴` is integrable. -/
theorem integrable_of_decay {h : E3 → ℝ} (hc : Continuous h) {R C : ℝ}
    (hd : ∀ x, R ≤ ‖x‖ → |h x| ≤ C / ‖x‖ ^ 4) : Integrable h := by
  set R' := max R 1 with hR'
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R').exists_bound_of_continuousOn
    hc.continuousOn
  have hR1 : 1 ≤ R' := le_max_right _ _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by
    rw [mem_closedBall_zero_iff, norm_zero]; linarith))
  set M := max (B * (1 + R') ^ 4) (16 * max C 0) with hM
  have hI : Integrable fun x : E3 => M * (1 + ‖x‖) ^ (-(4 : ℝ)) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul M
  refine hI.mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1 4)]
  rcases le_or_gt ‖x‖ R' with hx | hx
  · refine le_trans ?_ (le_max_left _ _)
    refine mul_le_mul (hB x (mem_closedBall_zero_iff.2 hx)) ?_ (by positivity) hB0
    exact pow_le_pow_left₀ h1.le (by linarith) 4
  · refine le_trans ?_ (le_max_right _ _)
    have hx1 : 1 ≤ ‖x‖ := hR1.trans hx.le
    have hx4 : 0 < ‖x‖ ^ 4 := pow_pos (lt_of_lt_of_le one_pos hx1) 4
    have h2 : |h x| * ‖x‖ ^ 4 ≤ max C 0 := by
      rw [← le_div_iff₀ hx4]
      exact (hd x ((le_max_left _ _).trans hx.le)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hx4.le)
    calc ‖h x‖ * (1 + ‖x‖) ^ 4 ≤ |h x| * (2 * ‖x‖) ^ 4 := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le (by linarith) 4) (abs_nonneg _)
      _ = 16 * (|h x| * ‖x‖ ^ 4) := by ring
      _ ≤ 16 * max C 0 := by linarith

/-- Decay of the potential and of its derivatives. -/
theorem decay : ∃ R W : ℝ, 0 < R ∧ 0 ≤ W ∧ ∀ x : E3, R ≤ ‖x‖ →
    |upot σ w c x| ≤ W / ‖x‖ ∧ ∀ a, |dpot σ w c a x| ≤ W / ‖x‖ ^ 2 := by
  set R := σ.η + 2 * ∑ i, ‖c i‖ with hR
  have hS : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hη := σ.η0
  refine ⟨R, 4 * ∑ i, |w i|, by linarith, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  have hfar : ∀ i, σ.η / 2 ≤ ‖x - c i‖ ∧ ‖x‖ / 2 ≤ ‖x - c i‖ := by
    intro i
    have h1 : ‖c i‖ ≤ ∑ j, ‖c j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i)
    have h2 := norm_sub_norm_le x (c i)
    constructor <;> linarith
  constructor
  · have h : ∀ i, |w i * pot σ.ς (x - c i)| ≤ |w i| * (2 / ‖x‖) := by
      intro i
      rw [abs_mul, u0_far σ (hfar i).1,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x - c i‖)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc 1 / ‖x - c i‖ ≤ 1 / (‖x‖ / 2) := one_div_le_one_div_of_le (by positivity) (hfar i).2
        _ = 2 / ‖x‖ := by rw [one_div_div]
    calc |upot σ w c x| ≤ ∑ i, |w i| * (2 / ‖x‖) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
      _ ≤ (4 * ∑ i, |w i|) / ‖x‖ := by
          rw [← Finset.sum_mul, mul_div_assoc', div_le_div_iff_of_pos_right hx0]
          have : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
  · intro a
    have h : ∀ i, |w i * fderiv ℝ (pot σ.ς) (x - c i) (ev a)| ≤ |w i| * (4 / ‖x‖ ^ 2) := by
      intro i
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((du0_far σ (hfar i).1 _).trans ?_) (abs_nonneg _)
      have he : ‖ev a‖ = 1 := by simp [ev]
      rw [he]
      calc 1 / ‖x - c i‖ ^ 2 ≤ 1 / (‖x‖ / 2) ^ 2 :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_left₀ (by positivity) (hfar i).2 2)
        _ = 4 / ‖x‖ ^ 2 := by field_simp; ring
    calc |dpot σ w c a x| ≤ ∑ i, |w i| * (4 / ‖x‖ ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
      _ = (4 * ∑ i, |w i|) / ‖x‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring

/-- The square of a partial derivative is integrable. -/
theorem integrable_dpot_sq (a : Fin 3) : Integrable fun x => dpot σ w c a x ^ 2 := by
  obtain ⟨R, W, hR, hW, h⟩ := decay σ w c
  refine integrable_of_decay ((dpot_smooth σ w c a).continuous.pow 2) (R := R) (C := W ^ 2)
    fun x hx => ?_
  have h1 := (h x hx).2 a
  rw [abs_pow]
  calc |dpot σ w c a x| ^ 2 ≤ (W / ‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = W ^ 2 / ‖x‖ ^ 4 := by rw [div_pow, ← pow_mul]

/-- The standard cutoff. -/
def bump : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `n + 1`. -/
def cut (n : ℕ) (x : E3) : ℝ := bump (((n : ℝ) + 1)⁻¹ • x)

/-- The cutoff equals one on a ball. -/
theorem cut_one (n : ℕ) {x : E3} (hx : ‖x‖ ≤ n + 1) : cut n x = 1 := by
  refine bump.one_of_mem_closedBall ?_
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ h]
  linarith

/-- The cutoff is smooth. -/
theorem cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  bump.contDiff.comp (contDiff_const_smul _)

/-- The cutoff has compact support. -/
theorem cut_compact (n : ℕ) : HasCompactSupport (cut n) :=
  bump.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

/-- The derivative of the cutoff is of size `1/|x|`, uniformly in the scale. -/
theorem cut_deriv : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (x : E3) (a : Fin 3),
    |fderiv ℝ (cut n) x (ev a)| ≤ K / (1 + ‖x‖) := by
  have hb : ContDiff ℝ ∞ (bump : E3 → ℝ) := bump.contDiff
  have hc : Continuous fun z : E3 => ‖z‖ * ‖fderiv ℝ (bump : E3 → ℝ) z‖ :=
    continuous_norm.mul (hb.continuous_fderiv (by norm_num)).norm
  have hs : HasCompactSupport fun z : E3 => ‖z‖ * ‖fderiv ℝ (bump : E3 → ℝ) z‖ :=
    (bump.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_left
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨2 * K, by positivity, fun n x a => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ n + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · have h : cut n =ᶠ[𝓝 x] fun _ => 1 := by
      have : x ∈ Metric.ball (0 : E3) 1 := mem_ball_zero_iff.2 hx
      filter_upwards [Metric.isOpen_ball.mem_nhds this] with y hy
      exact cut_one n ((mem_ball_zero_iff.1 hy).le.trans hn1)
    rw [h.fderiv_eq, fderiv_const_apply, zero_apply, abs_zero]
    positivity
  · set z : E3 := ((n : ℝ) + 1)⁻¹ • x with hz
    have hxz : ‖x‖ = (n + 1) * ‖z‖ := by
      rw [hz, norm_smul, norm_inv, Real.norm_of_nonneg hn.le, mul_inv_cancel_left₀ hn.ne']
    have hd : fderiv ℝ (cut n) x = ((n : ℝ) + 1)⁻¹ • fderiv ℝ (bump : E3 → ℝ) z := by
      have h1 := ((hb.differentiable (by norm_num)) z).hasFDerivAt
      have h2 := h1.comp x ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹))
      have h3 : HasFDerivAt (cut n)
          (((n : ℝ) + 1)⁻¹ • fderiv ℝ (bump : E3 → ℝ) z) x := by
        refine h2.congr_fderiv ?_
        ext v
        simp
      exact h3.fderiv
    have he : ‖ev a‖ = 1 := by simp [ev]
    have h4 : |fderiv ℝ (bump : E3 → ℝ) z (ev a)| ≤ ‖fderiv ℝ (bump : E3 → ℝ) z‖ := by
      have := (fderiv ℝ (bump : E3 → ℝ) z).le_opNorm (ev a)
      rwa [he, mul_one, Real.norm_eq_abs] at this
    have h5 : ‖z‖ * ‖fderiv ℝ (bump : E3 → ℝ) z‖ ≤ K := by
      have := hK z
      rwa [Real.norm_of_nonneg (by positivity)] at this
    rw [hd, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hn),
      le_div_iff₀ (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * |fderiv ℝ (bump : E3 → ℝ) z (ev a)| * (1 + ‖x‖)
        ≤ ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ (bump : E3 → ℝ) z‖ * (2 * ‖x‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith)
            (by positivity) (by positivity)
      _ = 2 * (‖z‖ * ‖fderiv ℝ (bump : E3 → ℝ) z‖) := by
          rw [hxz]; field_simp
      _ ≤ 2 * K := by linarith

/-- The Dirichlet integral of the potential is `4π` times the self-energy. -/
theorem dirichlet : ∫ x, ∑ a, dpot σ w c a x ^ 2
    = 4 * Real.pi * ∑ i, ∑ j, w i * w j * σ.g (c i - c j) := by
  obtain ⟨K, hK, hcut⟩ := cut_deriv
  obtain ⟨R, W, hR, hW, hdec⟩ := decay σ w c
  set u := upot σ w c with hu
  set d := dpot σ w c with hd
  have huc : Continuous u := (upot_smooth σ w c).continuous
  have hdc : ∀ a, Continuous (d a) := fun a => (dpot_smooth σ w c a).continuous
  set f : ℕ → E3 → ℝ := fun n x => cut n x * u x with hf
  set F : ℕ → E3 → ℝ := fun n x => ∑ a, d a x * lineDeriv ℝ (f n) x (ev a) with hF
  have hfs : ∀ n, ContDiff ℝ ∞ (f n) := fun n => (cut_smooth n).mul (upot_smooth σ w c)
  have hfc : ∀ n, HasCompactSupport (f n) := fun n => (cut_compact n).mul_right
  have hld : ∀ n x a, lineDeriv ℝ (f n) x (ev a)
      = cut n x * d a x + u x * fderiv ℝ (cut n) x (ev a) := by
    intro n x a
    have h1 := ((cut_smooth n).differentiable (by norm_num)) x
    have h2 := ((upot_smooth σ w c).differentiable (by norm_num)) x
    rw [((hfs n).differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    simp only [hf]
    rw [fderiv_fun_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul, hu, fderiv_upot, hd]
  have hweak : ∀ n, ∫ x, F n x = 4 * Real.pi * ∫ x, chg σ w c x * f n x := by
    intro n
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hfc n) (hfs n) (by norm_num)
    exact weak_eq σ w c hC (hfc n)
  have hev : ∀ᶠ n : ℕ in atTop,
      ∫ x, F n x = 4 * Real.pi * ∑ i, ∑ j, w i * w j * σ.g (c i - c j) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (σ.η + ∑ i, ‖c i‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hweak n, ← integral_chg_upot σ w c]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ (n + 1) with hx | hx
    · simp only [hf, hu, cut_one n hx, one_mul]
    · have h0 : chg σ w c x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : ‖c i‖ ≤ ∑ j, ‖c j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i)
        have h2 := norm_sub_norm_le x (c i)
        have h3 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        have h4 := σ.η0
        rw [σ.zero (x - c i) (by linarith), mul_zero]
      simp only [h0, zero_mul]
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, ∑ a, d a x ^ 2)) := by
    set bnd : E3 → ℝ := fun x => ∑ a, (d a x ^ 2 + |d a x * u x| * (K / (1 + ‖x‖))) with hbnd
    have hKc : Continuous fun x : E3 => K / (1 + ‖x‖) :=
      continuous_const.div (continuous_const.add continuous_norm) fun x =>
        (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'
    have hbi : Integrable bnd := by
      refine integrable_finsetSum _ fun a _ => (integrable_dpot_sq σ w c a).add ?_
      refine integrable_of_decay (((hdc a).mul huc).abs.mul hKc) (R := R) (C := W ^ 2 * K)
        fun x hx => ?_
      have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hR hx
      have h1 := (hdec x hx).2 a
      have h2 := (hdec x hx).1
      have h3 : K / (1 + ‖x‖) ≤ K / ‖x‖ := div_le_div_of_nonneg_left hK hx0 (by linarith)
      rw [abs_mul, abs_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K / (1 + ‖x‖))]
      calc |d a x| * |u x| * (K / (1 + ‖x‖)) ≤ W / ‖x‖ ^ 2 * (W / ‖x‖) * (K / ‖x‖) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (by positivity)
              (by positivity)
        _ = W ^ 2 * K / ‖x‖ ^ 4 := by field_simp
    refine tendsto_integral_of_dominated_convergence bnd (fun n => ?_) hbi (fun n => ?_) ?_
    · refine (continuous_finsetSum _ fun a _ => (hdc a).mul ?_).aestronglyMeasurable
      simp only [hld]
      exact ((cut_smooth n).continuous.mul (hdc a)).add (huc.mul
        (((cut_smooth n).continuous_fderiv (by norm_num)).clm_apply continuous_const))
    · refine .of_forall fun x => ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [hld, mul_add, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have h0 : 0 ≤ cut n x := bump.nonneg
        have h1 : cut n x ≤ 1 := bump.le_one
        rw [show d a x * (cut n x * d a x) = cut n x * d a x ^ 2 by ring,
          abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) h1
      · rw [← mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcut n x a) (abs_nonneg _)
    · refine .of_forall fun x => tendsto_finsetSum _ fun a _ => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h3 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      have h : cut n =ᶠ[𝓝 x] fun _ => 1 := by
        have : x ∈ Metric.ball (0 : E3) N := mem_ball_zero_iff.2 hN
        filter_upwards [Metric.isOpen_ball.mem_nhds this] with y hy
        exact cut_one n (by linarith [mem_ball_zero_iff.1 hy])
      rw [hld, h.fderiv_eq, h.eq_of_nhds, fderiv_const_apply, zero_apply, mul_zero, add_zero,
        one_mul, sq]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun n h => h.symm))

end Results.Wall.Sm

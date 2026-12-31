/-
D69N formalization, route node H6 (`H6_Responses`), auxiliary file: a weak derivative of a function
that is differentiable off the origin of one electron and bounded near it.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.Cutoff

/-!
# Weak derivatives of functions that are smooth off the origin

If `g` is locally integrable, bounded near the origin of the single electron, differentiable at
every `x` with `x₀ ≠ 0`, and its classical partial derivative there is a locally integrable `L`,
then `L` is the weak partial derivative of `g` (`hasWeakPartial_of_excised`).  The proof cuts out
a small ball with the smooth function `excisor c`, which is `0` on `|x₀| ≤ 1/c` and `1` on
`|x₀| ≥ 2/c`; the boundary term is `O(c⁻²)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace D69N

/-- The smooth function `1 - θ(c x₀)`: zero on `|x₀| ≤ 1/c`, one on `|x₀| ≥ 2/c`. -/
noncomputable def excisor (c : ℝ) (x : Pos 1) : ℝ := 1 - cutoffProfile (c • x 0)

theorem contDiff_excisor (c : ℝ) : ContDiff ℝ ∞ (excisor c) := by
  unfold excisor
  have h : ContDiff ℝ ∞ fun x : Pos 1 => c • x 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff).const_smul c
  exact contDiff_const.sub (cutoffProfile_contDiff.comp h)

theorem excisor_eq_zero {c : ℝ} (hc : 0 < c) {x : Pos 1} (h : ‖x 0‖ ≤ 1 / c) :
    excisor c x = 0 := by
  unfold excisor
  rw [cutoffProfile_eq_one, sub_self]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc c * ‖x 0‖ ≤ c * (1 / c) := mul_le_mul_of_nonneg_left h hc.le
    _ = 1 := by field_simp

theorem excisor_eq_one {c : ℝ} (hc : 0 < c) {x : Pos 1} (h : 2 / c ≤ ‖x 0‖) :
    excisor c x = 1 := by
  unfold excisor
  rw [cutoffProfile_eq_zero, sub_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc (2 : ℝ) = c * (2 / c) := by field_simp
    _ ≤ c * ‖x 0‖ := mul_le_mul_of_nonneg_left h hc.le

theorem excisor_nonneg (c : ℝ) (x : Pos 1) : 0 ≤ excisor c x := by
  unfold excisor; linarith [cutoffProfile_le_one (c • x 0)]

theorem excisor_le_one (c : ℝ) (x : Pos 1) : excisor c x ≤ 1 := by
  unfold excisor; linarith [cutoffProfile_nonneg (c • x 0)]

/-- Gradient bound for the excisor. -/
theorem exists_fderiv_excisor_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ), 0 < c → ∀ (b : Fin 3) (x : Pos 1),
    ‖fderiv ℝ (excisor c) x (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))‖ ≤ D * c ∧
    (2 / c < ‖x 0‖ →
      fderiv ℝ (excisor c) x (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) = 0) := by
  obtain ⟨D, hD0, hD⟩ := exists_fderiv_cutoffProfile_bound
  refine ⟨D, hD0, fun c hc b x => ?_⟩
  have hp : HasFDerivAt (fun x : Pos 1 => c • x 0)
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0) x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_smul c)
  have hθ : HasFDerivAt cutoffProfile (fderiv ℝ cutoffProfile (c • x 0)) (c • x 0) :=
    (cutoffProfile_contDiff.differentiable (by simp) _).hasFDerivAt
  have h := (hasFDerivAt_const (1 : ℝ) x).sub (hθ.comp x hp)
  have e : fderiv ℝ (excisor c) x = -(fderiv ℝ cutoffProfile (c • x 0)).comp
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0) := by
    have hfun : excisor c = (fun _ => (1 : ℝ)) - cutoffProfile ∘ fun x : Pos 1 => c • x 0 := rfl
    rw [hfun, h.fderiv, zero_sub]
  have key : fderiv ℝ (excisor c) x (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))
      = -(fderiv ℝ cutoffProfile (c • x 0) (c • EuclideanSpace.single b (1 : ℝ))) := by
    rw [e]; simp
  rw [key]
  refine ⟨?_, fun hx => ?_⟩
  · rw [norm_neg]
    calc ‖fderiv ℝ cutoffProfile (c • x 0) (c • EuclideanSpace.single b (1 : ℝ))‖
        ≤ ‖fderiv ℝ cutoffProfile (c • x 0)‖ * ‖c • EuclideanSpace.single b (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ D * c := by
          have h1 : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by simp
          rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_right (hD _) hc.le
  · have hz : fderiv ℝ cutoffProfile (c • x 0) = 0 := by
      have hev : cutoffProfile =ᶠ[𝓝 (c • x 0)] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : E3 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
        have hmem : c • x 0 ∈ {y : E3 | 2 < ‖y‖} := by
          show 2 < ‖c • x 0‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
          calc (2 : ℝ) = c * (2 / c) := by field_simp
            _ < c * ‖x 0‖ := mul_lt_mul_of_pos_left hx hc
        filter_upwards [hopen.mem_nhds hmem] with y hy
        exact cutoffProfile_eq_zero (le_of_lt hy)
      rw [hev.fderiv_eq]; simp
    rw [hz]; simp

/-! ## The boundary term -/

/-- The measure of the ball: `∫_{Pos 1} 1_{|x₀| ≤ r} = r³ · |B₁|`. -/
theorem integral_indicator_closedBall_pos_one {r : ℝ} (hr : 0 ≤ r) :
    ∫ x : Pos 1, (Metric.closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) (x 0)
      = r ^ 3 * (volume : Measure E3).real (Metric.closedBall 0 1) := by
  rw [integral_pos_one
    (fun z : E3 => (Metric.closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) z)]
  have h := integral_indicator_one (μ := (volume : Measure E3))
    (Metric.isClosed_closedBall (α := E3) (x := (0 : E3)) (ε := r) |>.measurableSet)
  have h2 : (fun z : E3 => (Metric.closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) z)
      = (Metric.closedBall (0 : E3) r).indicator 1 := rfl
  rw [h2, h, Measure.addHaar_real_closedBall' volume 0 hr, finrank_euclideanSpace_fin]

theorem integrable_indicator_closedBall_pos_one (r : ℝ) :
    Integrable fun x : Pos 1 =>
      (Metric.closedBall (0 : E3) r).indicator (fun _ => (1 : ℝ)) (x 0) := by
  rw [integrable_pos_one_iff (fun z : E3 => (Metric.closedBall (0 : E3) r).indicator
    (fun _ => (1 : ℝ)) z)]
  exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := r)).ne)

/-- The boundary term of the excision tends to `0`. -/
theorem tendsto_boundary_term {g : Pos 1 → ℂ} {ψ : Pos 1 → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {M : ℝ} (hM : ∀ x : Pos 1, ‖x 0‖ ≤ 2 → ‖g x‖ ≤ M) (b : Fin 3) :
    Tendsto (fun n : ℕ => ∫ x : Pos 1,
      (ψ x * ((fderiv ℝ (excisor ((n : ℝ) + 1)) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) : ℝ) : ℂ)) * g x) atTop (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := exists_fderiv_excisor_bound
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hψc
  have hC0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  set V := (volume : Measure E3).real (Metric.closedBall 0 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K : ℝ := Cψ * D * |M| with hK
  have hK0 : 0 ≤ K := by positivity
  refine squeeze_zero_norm (f := fun n : ℕ => ∫ x : Pos 1,
      (ψ x * ((fderiv ℝ (excisor ((n : ℝ) + 1)) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) : ℝ) : ℂ)) * g x)
    (a := fun n : ℕ => 8 * K * V * (1 / ((n : ℝ) + 1)) ^ 2) (fun n => ?_) ?_
  · have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set c : ℝ := (n : ℝ) + 1 with hcdef
    have hc1 : 1 ≤ c := by rw [hcdef]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr : 0 ≤ 2 / c := by positivity
    calc _ ≤ ∫ x : Pos 1, K * c * (Metric.closedBall (0 : E3) (2 / c)).indicator
            (fun _ => (1 : ℝ)) (x 0) := by
          refine norm_integral_le_of_norm_le
            ((integrable_indicator_closedBall_pos_one (2 / c)).const_mul _)
            (.of_forall fun x => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real]
          by_cases hx : ‖x 0‖ ≤ 2 / c
          · have hxm : x 0 ∈ Metric.closedBall (0 : E3) (2 / c) := by simpa using hx
            rw [Set.indicator_of_mem hxm, mul_one]
            have h2 : ‖x 0‖ ≤ 2 := hx.trans (by rw [div_le_iff₀ hc]; nlinarith)
            have e1 := (hD c hc b x).1
            calc ‖ψ x‖ * ‖fderiv ℝ (excisor c) x
                    (Pi.single 0 (EuclideanSpace.single b (1 : ℝ)))‖ * ‖g x‖
                ≤ Cψ * (D * c) * |M| :=
                  mul_le_mul (mul_le_mul (hCψ x) e1 (norm_nonneg _) hC0)
                    ((hM x h2).trans (le_abs_self M)) (norm_nonneg _) (by positivity)
              _ = K * c := by rw [hK]; ring
          · have hx' : 2 / c < ‖x 0‖ := not_le.1 hx
            rw [(hD c hc b x).2 hx']
            simp only [norm_zero, mul_zero, zero_mul]
            have : 0 ≤ (Metric.closedBall (0 : E3) (2 / c)).indicator (fun _ => (1 : ℝ)) (x 0) :=
              Set.indicator_nonneg (fun _ _ => zero_le_one) _
            positivity
      _ = 8 * K * V * (1 / c) ^ 2 := by
          rw [integral_const_mul, integral_indicator_closedBall_pos_one hr, hV]
          field_simp
          ring
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa using h.const_mul (8 * K * V)

/-! ## The bulk terms -/

/-- `∫ (ρ · excisor) u → ∫ ρ u` as the excised ball shrinks. -/
theorem tendsto_excised_integral {u : Pos 1 → ℂ} (hu : LocallyIntegrable u volume)
    {ρ : Pos 1 → ℂ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) :
    Tendsto (fun n : ℕ => ∫ x : Pos 1, (ρ x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ)) * u x)
      atTop (𝓝 (∫ x : Pos 1, ρ x * u x)) := by
  have hint : Integrable (fun x : Pos 1 => ρ x * u x) :=
    hu.integrable_smul_left_of_hasCompactSupport hρ hρc
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x * u x‖) (fun n => ?_)
    hint.norm (fun n => .of_forall fun x => ?_) ?_
  · exact (((hρ.mul (Complex.continuous_ofReal.comp
      (contDiff_excisor _).continuous)).aestronglyMeasurable)).mul hu.aestronglyMeasurable
  · rw [mul_right_comm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (excisor_nonneg _ x)]
    have h1 := excisor_le_one ((n : ℝ) + 1) x
    nlinarith [norm_nonneg (ρ x), norm_nonneg (u x), excisor_nonneg ((n : ℝ) + 1) x,
      mul_nonneg (norm_nonneg (ρ x)) (norm_nonneg (u x))]
  · filter_upwards [compl_mem_ae_iff.2 (volume_electron_at 1 0 0)] with x hx
    have hx0 : x 0 ≠ 0 := by simpa using hx
    have hpos : 0 < ‖x 0‖ := norm_pos_iff.2 hx0
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / ‖x 0‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 2 / ((n : ℝ) + 1) ≤ ‖x 0‖ := by
      rw [div_le_iff₀ hc]
      have h1 : 2 / ‖x 0‖ ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hpos] at h1
      linarith
    rw [excisor_eq_one hc this]
    simp

/-! ## Integration by parts on the excised region -/

/-- The excised derivative term is integrable (it is continuous with compact support). -/
theorem integrable_excised_partial {g : Pos 1 → ℂ} (b : Fin 3)
    (hcd : ∀ x : Pos 1, x 0 ≠ 0 → ContDiffAt ℝ 1 g x)
    {ψ : Pos 1 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {c : ℝ} (hc : 0 < c) :
    Integrable fun x : Pos 1 => (ψ x * ((excisor c x : ℝ) : ℂ)) * partialDeriv g 0 b x := by
  set v : Pos 1 := Pi.single 0 (EuclideanSpace.single b (1 : ℝ)) with hv
  have hex := contDiff_excisor c
  have hexC : ContDiff ℝ ∞ (fun x => ((excisor c x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hex
  have hf : ContDiff ℝ ∞ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) := hψ.mul hexC
  have hc1 : 0 < 1 / c := by positivity
  have hcontL : Continuous fun x : Pos 1 =>
      (ψ x * ((excisor c x : ℝ) : ℂ)) * partialDeriv g 0 b x := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x 0‖ < 1 / c
    · have hev : (fun x : Pos 1 => (ψ x * ((excisor c x : ℝ) : ℂ)) * partialDeriv g 0 b x)
          =ᶠ[𝓝 x] fun _ => 0 := by
        have hopen : IsOpen {y : Pos 1 | ‖y 0‖ < 1 / c} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hx] with y hy
        rw [excisor_eq_zero hc (le_of_lt hy)]
        simp
      exact continuousAt_const.congr hev.symm
    · have h0 : x 0 ≠ 0 := norm_pos_iff.1 (hc1.trans_le (not_lt.1 hx))
      have h1 : ContinuousAt (fderiv ℝ g) x :=
        ((hcd x h0).fderiv_right (m := 0) (by simp)).continuousAt
      exact (hf.continuous.continuousAt).mul (h1.clm_apply continuousAt_const)
  refine hcontL.integrable_of_hasCompactSupport ?_
  exact (hψc.mul_right).mul_right

/-- Integration by parts for `ψ · excisor c` against `g`. -/
theorem excised_ibp {g : Pos 1 → ℂ} (b : Fin 3)
    (hg : LocallyIntegrable g volume)
    (hcd : ∀ x : Pos 1, x 0 ≠ 0 → ContDiffAt ℝ 1 g x)
    {ψ : Pos 1 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {c : ℝ} (hc : 0 < c) :
    ∫ x : Pos 1, (ψ x * ((excisor c x : ℝ) : ℂ)) * partialDeriv g 0 b x
      = -((∫ x : Pos 1, (partialDeriv ψ 0 b x * ((excisor c x : ℝ) : ℂ)) * g x)
        + ∫ x : Pos 1, (ψ x * ((fderiv ℝ (excisor c) x
            (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) : ℝ) : ℂ)) * g x) := by
  set v : Pos 1 := Pi.single 0 (EuclideanSpace.single b (1 : ℝ)) with hv
  have hex := contDiff_excisor c
  have hexC : ContDiff ℝ ∞ (fun x => ((excisor c x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hex
  have hf : ContDiff ℝ ∞ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) := hψ.mul hexC
  have hfc : HasCompactSupport (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) := hψc.mul_right
  have hfd : Differentiable ℝ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) :=
    hf.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hexd : Differentiable ℝ (excisor c) := hex.differentiable (by simp)
  have hexCd : Differentiable ℝ (fun x => ((excisor c x : ℝ) : ℂ)) := hexC.differentiable (by simp)
  have hI : ∀ (u : Pos 1 → ℂ), LocallyIntegrable u volume → ∀ (ρ : Pos 1 → ℂ), Continuous ρ →
      HasCompactSupport ρ → Integrable (fun x => ρ x * u x) :=
    fun u hu ρ hρ hρc => hu.integrable_smul_left_of_hasCompactSupport hρ hρc
  have hfv : ∀ x, fderiv ℝ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) x v
      = partialDeriv ψ 0 b x * ((excisor c x : ℝ) : ℂ)
        + ψ x * ((fderiv ℝ (excisor c) x v : ℝ) : ℂ) := by
    intro x
    have h := partialDeriv_mul (χ := ψ) (φ := fun x => ((excisor c x : ℝ) : ℂ)) (x := x)
      (hψd x) (hexCd x) 0 b
    rw [partialDeriv_ofReal hexd] at h
    have e : partialDeriv (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) 0 b x
        = fderiv ℝ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) x v := rfl
    rw [← e, h]
    ring
  have hpos : ∀ x : Pos 1, excisor c x ≠ 0 → 1 / c < ‖x 0‖ := fun x hx => by
    by_contra h
    exact hx (excisor_eq_zero hc (not_lt.1 h))
  have hc1 : 0 < 1 / c := by positivity
  have hsupp : tsupport (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) ⊆ {x : Pos 1 | 1 / c ≤ ‖x 0‖} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (by fun_prop))
    have : excisor c x ≠ 0 := fun h => hx (by simp [h])
    exact (hpos x this).le
  have hcontI := integrable_excised_partial b hcd hψ hψc hc
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Pos 1))) (f := fun x => ψ x * ((excisor c x : ℝ) : ℂ)) (g := g)
    (v := v)
    (hI g hg _ ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hfc.fderiv_apply ℝ v))
    hcontI
    (hI g hg _ hf.continuous hfc)
    (fun x _ => hfd x)
    (fun x hx => (hcd x (norm_pos_iff.1 (hc1.trans_le (hsupp hx)))).differentiableAt (by simp))
  have i1 : Integrable (fun x : Pos 1 => (partialDeriv ψ 0 b x * ((excisor c x : ℝ) : ℂ)) * g x) :=
    hI g hg (fun x => partialDeriv ψ 0 b x * ((excisor c x : ℝ) : ℂ))
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hexC.continuous)
      ((hψc.fderiv_apply ℝ v).mul_right)
  have i2 : Integrable (fun x : Pos 1 =>
      (ψ x * ((fderiv ℝ (excisor c) x v : ℝ) : ℂ)) * g x) :=
    hI g hg (fun x => ψ x * ((fderiv ℝ (excisor c) x v : ℝ) : ℂ))
      (hψ.continuous.mul (Complex.continuous_ofReal.comp
        ((hex.continuous_fderiv (by simp)).clm_apply continuous_const)))
      (hψc.mul_right)
  have e2 : ∫ x : Pos 1, fderiv ℝ (fun x => ψ x * ((excisor c x : ℝ) : ℂ)) x v * g x
      = (∫ x : Pos 1, (partialDeriv ψ 0 b x * ((excisor c x : ℝ) : ℂ)) * g x)
        + ∫ x : Pos 1, (ψ x * ((fderiv ℝ (excisor c) x v : ℝ) : ℂ)) * g x := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hfv x, add_mul]
  rw [e2] at key
  exact key

/-! ## The weak divergence -/

/-- **Weak divergence of a field that is smooth off the origin.**  If the three components `g b`
are locally integrable, bounded near the origin and `C¹` off it, and the classical divergence `Ld`
is locally integrable, then for every test function `ψ`,
`∑_b ∫ g_b ∂_bψ = -∫ Ld ψ`. -/
theorem weak_divergence_of_excised {g : Fin 3 → Pos 1 → ℂ} {Ld : Pos 1 → ℂ}
    (hg : ∀ b, LocallyIntegrable (g b) volume) (hL : LocallyIntegrable Ld volume)
    (hbd : ∃ M : ℝ, ∀ (b : Fin 3) (x : Pos 1), ‖x 0‖ ≤ 2 → ‖g b x‖ ≤ M)
    (hcd : ∀ (b : Fin 3) (x : Pos 1), x 0 ≠ 0 → ContDiffAt ℝ 1 (g b) x)
    (hdiv : ∀ x : Pos 1, x 0 ≠ 0 → ∑ b, partialDeriv (g b) 0 b x = Ld x)
    {ψ : Pos 1 → ℂ} (hψ : IsTestFunction ψ) :
    ∑ b, ∫ x : Pos 1, g b x * partialDeriv ψ 0 b x = -∫ x : Pos 1, Ld x * ψ x := by
  obtain ⟨M, hM⟩ := hbd
  have hψc := hψ.2
  have hψ' := hψ.1
  have T1 := tendsto_excised_integral hL hψ'.continuous hψc
  have T2 : ∀ b : Fin 3, Tendsto (fun n : ℕ => ∫ x : Pos 1,
      (partialDeriv ψ 0 b x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ)) * g b x) atTop
      (𝓝 (∫ x : Pos 1, partialDeriv ψ 0 b x * g b x)) := fun b =>
    tendsto_excised_integral (hg b)
      ((hψ'.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψc.fderiv_apply ℝ _)
  have T3 : ∀ b : Fin 3, Tendsto (fun n : ℕ => ∫ x : Pos 1,
      (ψ x * ((fderiv ℝ (excisor ((n : ℝ) + 1)) x
        (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) : ℝ) : ℂ)) * g b x) atTop (𝓝 0) :=
    fun b => tendsto_boundary_term hψ'.continuous hψc (fun x hx => hM b x hx) b
  have hid : ∀ n : ℕ, ∫ x : Pos 1, (ψ x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ)) * Ld x
      = -∑ b : Fin 3, ((∫ x : Pos 1, (partialDeriv ψ 0 b x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ))
            * g b x)
        + ∫ x : Pos 1, (ψ x * ((fderiv ℝ (excisor ((n : ℝ) + 1)) x
            (Pi.single 0 (EuclideanSpace.single b (1 : ℝ))) : ℝ) : ℂ)) * g b x) := by
    intro n
    have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e1 : ∫ x : Pos 1, (ψ x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ)) * Ld x
        = ∫ x : Pos 1, ∑ b : Fin 3,
          (ψ x * ((excisor ((n : ℝ) + 1) x : ℝ) : ℂ)) * partialDeriv (g b) 0 b x := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      by_cases hx : excisor ((n : ℝ) + 1) x = 0
      · simp [hx]
      · have h0 : x 0 ≠ 0 := by
          have := excisor_eq_zero (c := (n : ℝ) + 1) hc (x := x)
          by_contra h
          exact hx (this (by simp [h]; positivity))
        rw [← Finset.mul_sum, hdiv x h0]
    rw [e1, integral_finsetSum _ (fun b _ => integrable_excised_partial b (hcd b) hψ' hψc hc)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => excised_ibp b (hg b) (hcd b) hψ' hψc hc
  have T4 := (tendsto_finsetSum Finset.univ (fun b _ => (T2 b).add (T3 b))).neg
  simp only [add_zero] at T4
  have hlim : ∫ x : Pos 1, ψ x * Ld x
      = -∑ b : Fin 3, ∫ x : Pos 1, partialDeriv ψ 0 b x * g b x :=
    tendsto_nhds_unique (T1.congr hid) T4
  rw [show ∑ b : Fin 3, ∫ x : Pos 1, g b x * partialDeriv ψ 0 b x
      = ∑ b : Fin 3, ∫ x : Pos 1, partialDeriv ψ 0 b x * g b x from
    Finset.sum_congr rfl fun b _ => integral_congr_ae (.of_forall fun x => mul_comm _ _)]
  rw [← neg_neg (∑ b : Fin 3, ∫ x : Pos 1, partialDeriv ψ 0 b x * g b x), ← hlim]
  congr 1
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end D69N

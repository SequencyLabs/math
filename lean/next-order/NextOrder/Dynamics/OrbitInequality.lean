module

public import NextOrder.Dynamics.Period
public import NextOrder.Dynamics.Fenchel

/-!
# The inequality on one closed orbit

`frequency_sq_le_turnSq`: for `z ∈ 𝒵`, with `f = |∇W|²/W` and `f₁ = (p·∇W/W)²`,
`ω(z)² ≤ (1/τ) ∫_0^τ (f - f₁)(Φ^t z) dt`.

The direction `e = Ξ/|Ξ|` of the momentum is a closed curve on the unit sphere with
`∫ |Ξ| e dt = 0`, so its length is at least `2π`; and `|ė|² = f - f₁`.  The paper drops `f₁`; it
gives the better constant `(8/d)(1 - 1/d)` in Lemma 4.3.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

variable {d : ℕ} {W : Pos d → ℝ}

/-- `f - f₁ = |∇W|²/W - (p·∇W/W)²`, the squared speed of the direction of the momentum. -/
noncomputable def turnSq (W : Pos d → ℝ) (z : Phase d) : ℝ :=
  ‖gradient W z.1‖ ^ 2 / W z.1 - (inner ℝ z.2 (gradient W z.1) / W z.1) ^ 2

theorem continuous_gradient (hW : IsPotential W) : Continuous (gradient W) :=
  (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
    (hW.contDiff_one.continuous_fderiv one_ne_zero)

theorem continuous_turnSq (hW : IsPotential W) : Continuous (turnSq W) := by
  have h1 := continuous_gradient hW
  have h2 : Continuous fun z : Phase d => W z.1 := hW.continuous.comp continuous_fst
  have h3 : Continuous fun z : Phase d => gradient W z.1 := h1.comp continuous_fst
  have h0 : ∀ z : Phase d, W z.1 ≠ 0 := fun z => (hW.pos _).ne'
  exact ((h3.norm.pow 2).div h2 h0).sub (((continuous_snd.inner h3).div h2 h0).pow 2)

theorem turnSq_nonneg (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W) : 0 ≤ turnSq W z := by
  have hp := hW.pos z.1
  have h1 : ‖z.2‖ ^ 2 = W z.1 := hz
  have h2 := abs_real_inner_le_norm z.2 (gradient W z.1)
  have h3 : (inner ℝ z.2 (gradient W z.1) : ℝ) ^ 2 ≤ W z.1 * ‖gradient W z.1‖ ^ 2 := by
    rw [← h1, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [turnSq, sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) hp]
  nlinarith

/-- Cauchy-Schwarz for the mean over an interval. -/
theorem sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, f t) ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  set m := (∫ t in (0 : ℝ)..T, f t) / T with hm
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 T := fun h =>
    h.intervalIntegrable _ _
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
  have h2 : ∫ t in (0 : ℝ)..T, (f t - m) ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) - 2 * m * (∫ t in (0 : ℝ)..T, f t) + T * m ^ 2 := by
    have e : ∀ t, (f t - m) ^ 2 = f t ^ 2 - 2 * m * f t + m ^ 2 := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  rw [h2] at h1
  have h3 : (∫ t in (0 : ℝ)..T, f t) = m * T := by rw [hm]; field_simp
  rw [h3] at h1 ⊢
  have h4 : 0 ≤ T * ((∫ t in (0 : ℝ)..T, f t ^ 2) - 2 * m * (m * T) + T * m ^ 2) :=
    mul_nonneg hT.le h1
  nlinarith

/-- **The inequality on one closed orbit.** -/
theorem frequency_sq_le_turnSq (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    frequency W z ^ 2 ≤ (period W z)⁻¹ * ∫ t in (0 : ℝ)..period W z, turnSq W (flow W t z) := by
  obtain ⟨hτ, hτz⟩ := period_spec hW hz
  set τ := period W z with hτdef
  set q : ℝ → Pos d := fun t => (flow W t z).1 with hq
  set p : ℝ → Pos d := fun t => (flow W t z).2 with hp
  have hflow := continuous_flow_left hW z
  have hqc : Continuous q := continuous_fst.comp hflow
  have hpc : Continuous p := continuous_snd.comp hflow
  have hqd : ∀ t, HasDerivAt q ((2 : ℝ) • p t) t := fun t =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t
      (hW.isGlobalFlow.hasDerivAt t z)
  have hpd : ∀ t, HasDerivAt p (gradient W (q t)) t := fun t =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t
      (hW.isGlobalFlow.hasDerivAt t z)
  have hsh : ∀ t, ‖p t‖ ^ 2 = W (q t) := fun t => (flow_mem_shell hW t z).2 hz.1
  have hp0 : ∀ t, 0 < ‖p t‖ := fun t =>
    norm_pos_iff.2 (snd_ne_zero_of_mem_shell hW.pos ((flow_mem_shell hW t z).2 hz.1))
  have hGc : Continuous fun t => gradient W (q t) := (continuous_gradient hW).comp hqc
  -- the direction of the momentum and its derivative
  set s : ℝ → ℝ := fun t => inner ℝ (p t) (gradient W (q t)) / ‖p t‖ ^ 2 with hs
  set e : ℝ → Pos d := fun t => (‖p t‖)⁻¹ • p t with he
  set e' : ℝ → Pos d := fun t => (‖p t‖)⁻¹ • (gradient W (q t) - s t • p t) with he'
  have hed : ∀ t, HasDerivAt e (e' t) t := fun t => by
    have h1 : HasDerivAt (fun t => ‖p t‖ ^ 2) (2 * inner ℝ (p t) (gradient W (q t))) t :=
      (hpd t).norm_sq
    have h2 : HasDerivAt (fun t => ‖p t‖) (inner ℝ (p t) (gradient W (q t)) / ‖p t‖) t := by
      have h3 := h1.sqrt (pow_pos (hp0 t) 2).ne'
      simp only [Real.sqrt_sq (norm_nonneg _)] at h3
      refine h3.congr_deriv ?_
      field_simp
    have h4 := (h2.fun_inv (hp0 t).ne').smul (hpd t)
    refine h4.congr_deriv ?_
    have h5 := (hp0 t).ne'
    simp only [he', hs, smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  have hsc : Continuous s := (hpc.inner hGc).div (hpc.norm.pow 2) fun t => (pow_pos (hp0 t) 2).ne'
  have he'c : Continuous e' :=
    (hpc.norm.inv₀ fun t => (hp0 t).ne').smul (hGc.sub (hsc.smul hpc))
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by
    rw [he]; simp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hp0 t).ne']
  have hcl : e τ = e 0 := by
    have h1 : p τ = p 0 := by simp only [hp, hτz, hW.isGlobalFlow.zero]
    simp only [he, h1]
  have hmean : ∫ t in (0 : ℝ)..τ, ‖p t‖ • e t = 0 := by
    have h1 : ∀ t, ‖p t‖ • e t = (2 : ℝ)⁻¹ • ((2 : ℝ) • p t) := fun t => by
      simp only [he, smul_smul, mul_inv_cancel₀ (hp0 t).ne', one_smul]
      norm_num
    simp only [h1]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hqd t) ((hpc.const_smul (2 : ℝ)).intervalIntegrable _ _)]
    simp only [hq, hτz, hW.isGlobalFlow.zero, sub_self, smul_zero]
  have hlen := two_pi_le_length hed he'c hen hτ hcl hpc.norm hp0 hmean
  -- the speed of the direction
  have hspeed : ∀ t, ‖e' t‖ ^ 2 = turnSq W (flow W t z) := fun t => by
    have h1 : ‖gradient W (q t) - s t • p t‖ ^ 2 =
        ‖gradient W (q t)‖ ^ 2 - (inner ℝ (p t) (gradient W (q t)) : ℝ) ^ 2 / ‖p t‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm (p t), mul_pow,
        Real.norm_eq_abs, sq_abs]
      have h5 := (hp0 t).ne'
      simp only [hs]
      field_simp
      ring
    have h2 : ‖e' t‖ ^ 2 = (‖p t‖ ^ 2)⁻¹ * ‖gradient W (q t) - s t • p t‖ ^ 2 := by
      rw [he']; simp only
      rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    rw [h2, h1, hsh t]
    change _ = ‖gradient W (q t)‖ ^ 2 / W (q t) -
      (inner ℝ (p t) (gradient W (q t)) / W (q t)) ^ 2
    have := (hW.pos (q t)).ne'
    field_simp
  have hcs := sq_integral_le he'c.norm hτ
  simp only [hspeed] at hcs
  have hfreq : frequency W z = 2 * Real.pi / τ := rfl
  have hpi := Real.pi_pos
  have h6 : (2 * Real.pi) ^ 2 ≤ τ * ∫ t in (0 : ℝ)..τ, turnSq W (flow W t z) :=
    (pow_le_pow_left₀ (by positivity) hlen 2).trans hcs
  rw [hfreq, div_pow, div_le_iff₀ (by positivity)]
  calc (2 * Real.pi) ^ 2 ≤ τ * ∫ t in (0 : ℝ)..τ, turnSq W (flow W t z) := h6
    _ = τ⁻¹ * (∫ t in (0 : ℝ)..τ, turnSq W (flow W t z)) * τ ^ 2 := by field_simp

end NextOrder.Dyn

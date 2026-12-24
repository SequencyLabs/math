/-
Functions of finite energy have a gradient in L², and the energy is the integral of its square.
-/
module

public import Determinant.Grad.Basic

/-!
# Existence of gradients, and the energy

1. If `G` is the weak gradient of `f ∈ L²`, then the difference quotients of `f` converge to `G`
   in `L²` (`HasGrad.of_isWeakGradient`, `HasGrad.of_isWeakGradient_real`).  In Fourier variables
   the difference quotient is the multiplier `t⁻¹ (e(t ξ_j) - 1)`, bounded by `2π|ξ_j|`.
2. Functions `V : ℝ^d → ℝⁿ` in `L²` of finite energy have a gradient (`exists_hasGrad`).
3. `energy V = ∑_j ∫ |G_j|²` (`HasGrad.energy_eq`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter FourierTransform
open scoped ENNReal NNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

variable {d : ℕ}

/-! ## Weak gradients are limits of difference quotients -/

section Fourier

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `t⁻¹ (e(t v·ξ) - 1) → 2πi v·ξ` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_fourierChar_quotient (v ξ : Rd d) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t • v) ξ) : ℂ) - 1)) (𝓝[≠] 0)
      (𝓝 (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ))) := by
  have hd : HasDerivAt (fun s : ℝ => (Real.fourierChar (s * inner ℝ v ξ) : ℂ))
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ)) 0 := by
    have h2 := (Real.hasDerivAt_fourierChar (0 * inner ℝ v ξ)).scomp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ v ξ))
    have h3 : (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ) : ℂ) = (1 * inner ℝ v ξ : ℝ) •
        (2 * Real.pi * Complex.I * (Real.fourierChar (0 * inner ℝ v ξ) : ℂ)) := by
      rw [Complex.real_smul]
      simp [real_inner_comm, mul_comm]
    rw [h3]
    exact h2
  refine hd.tendsto_slope_zero.congr fun t => ?_
  simp [inner_smul_left]

/-- The Fourier transform of a difference quotient minus the weak derivative. -/
theorem fourier_quotient_sub {f g : Lp K 2 (volume : Measure (Rd d))} {v : Rd d}
    (hw : Kinetic.HasWeakDeriv f g v) (t : ℝ) :
    (𝓕 ((t : ℂ)⁻¹ • (Kinetic.translate (t • v) f - f) - g) : Lp K 2 (volume : Measure (Rd d)))
      =ᵐ[volume] fun ξ => ((t : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t • v) ξ) : ℂ) - 1) -
        2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ)) • (𝓕 f : Lp K 2 volume) ξ := by
  rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, FourierTransform.fourier_sub,
    Kinetic.fourier_translate]
  filter_upwards [(Kinetic.hasWeakDeriv_iff_fourier f g v).1 hw,
    Lp.coeFn_sub ((t : ℂ)⁻¹ • (Kinetic.mulOp (Kinetic.charLp (t • v)) (𝓕 f) - 𝓕 f)) (𝓕 g),
    Lp.coeFn_smul ((t : ℂ)⁻¹) (Kinetic.mulOp (Kinetic.charLp (t • v)) (𝓕 f) - 𝓕 f),
    Kinetic.mulOp_ae (Kinetic.charLp (t • v)) (𝓕 f), Kinetic.charLp_ae (t • v),
    Lp.coeFn_sub (Kinetic.mulOp (Kinetic.charLp (t • v)) (𝓕 f)) (𝓕 f)] with ξ h1 h2 h3 h4 h5 h6
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h6, Pi.sub_apply, h4, h5, h1]
  simp only [sub_smul, mul_smul, one_smul]

/-- **Difference quotients converge in `L²` to the weak derivative.** -/
theorem tendsto_quotient_of_hasWeakDeriv {f g : Lp K 2 (volume : Measure (Rd d))} {v : Rd d}
    (hw : Kinetic.HasWeakDeriv f g v) :
    Tendsto (fun t : ℝ => ‖(t : ℂ)⁻¹ • (Kinetic.translate (t • v) f - f) - g‖ₑ) (𝓝[≠] 0)
      (𝓝 0) := by
  set F : Lp K 2 (volume : Measure (Rd d)) := 𝓕 f with hF
  have h0 (t : ℝ) : ‖(t : ℂ)⁻¹ • (Kinetic.translate (t • v) f - f) - g‖ₑ =
      eLpNorm (fun ξ => ((t : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t • v) ξ) : ℂ) - 1) -
        2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ)) • F ξ) 2 volume := by
    rw [← eLpNorm_congr_ae (fourier_quotient_sub hw t), ← Lp.eNorm_def, ← ofReal_norm,
      ← ofReal_norm, Lp.norm_fourier_eq]
  simp_rw [h0]
  have hb : MemLp (fun ξ => 2 * ‖(𝓕 g : Lp K 2 (volume : Measure (Rd d))) ξ‖) 2 volume :=
    (Lp.memLp _).norm.const_mul 2
  refine tendsto_eLpNorm_two_of_dominated hb (.of_forall fun t => ?_) ?_ (.of_forall fun ξ => ?_)
  · have := Real.continuous_fourierChar
    exact (by fun_prop : Continuous fun ξ : Rd d =>
      (t : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t • v) ξ) : ℂ) - 1) -
        2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable F)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [(Kinetic.hasWeakDeriv_iff_fourier f g v).1 hw] with ξ h1
    have ht' : 0 < |t| := abs_pos.2 ht
    have h2 : ‖(2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ) : ℂ)‖ =
        2 * Real.pi * |inner ℝ ξ v| := by simp [abs_of_pos Real.pi_pos]
    have h3 : ‖(t : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (t • v) ξ) : ℂ) - 1)‖ ≤
        2 * Real.pi * |inner ℝ ξ v| := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ ht']
      refine (Kinetic.norm_fourierChar_sub_one_le _).trans (le_of_eq ?_)
      rw [inner_smul_left, abs_mul, real_inner_comm]
      simp only [conj_trivial]
      ring
    rw [h1, norm_smul, norm_smul, h2, ← mul_assoc]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [h2]
    linarith
  · have h1 := ((tendsto_fourierChar_quotient v ξ).sub_const
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ))).smul_const (F ξ)
    simpa using h1

/-- **A weak gradient in `L²` is a gradient in the sense of difference quotients.** -/
theorem HasGrad.of_isWeakGradient {f : Rd d → K} {G : Fin d → Rd d → K}
    (h : Kinetic.IsWeakGradient f G) : HasGrad f G where
  memLp := h.memLp
  grad_memLp := h.memLp_grad
  tendsto j := by
    have hf := h.memLp.coeFn_toLp
    have hG := (h.memLp_grad j).coeFn_toLp
    have hw : Kinetic.HasWeakDeriv (h.memLp.toLp f) ((h.memLp_grad j).toLp (G j)) (ev j) := by
      intro φ h1 h2
      refine Eq.trans (integral_congr_ae ?_) ((h.integral_eq j φ h1 h2).trans
        (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [hf] with x hx
        rw [hx]
      · filter_upwards [hG] with x hx
        rw [hx]
    refine (tendsto_quotient_of_hasWeakDeriv hw).congr fun t => ?_
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    set f' := h.memLp.toLp f
    set g' := (h.memLp_grad j).toLp (G j)
    filter_upwards [Lp.coeFn_sub ((t : ℂ)⁻¹ • (Kinetic.translate (t • ev j) f' - f')) g',
      Lp.coeFn_smul ((t : ℂ)⁻¹) (Kinetic.translate (t • ev j) f' - f'),
      Lp.coeFn_sub (Kinetic.translate (t • ev j) f') f', Kinetic.translate_ae (t • ev j) f',
      Kinetic.ae_shift_and hf (t • ev j), hG] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5.1, h5.2, h6,
      ← Complex.ofReal_inv, Complex.coe_smul]

/-- `HasGrad.of_isWeakGradient` for real functions. -/
theorem HasGrad.of_isWeakGradient_real {f : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (h : Kinetic.IsWeakGradient f G) : HasGrad f G := by
  have h1 := (HasGrad.of_isWeakGradient (h.comp_isometry Complex.ofRealLI)).clm_apply Complex.reCLM
  simpa using h1

/-- A real function in `L²` of finite energy has a gradient. -/
theorem exists_hasGrad_real {f : Rd d → ℝ} (hf : dirichlet f ≠ ⊤) (hm : MemLp f 2 volume) :
    ∃ G : Fin d → Rd d → ℝ, HasGrad f G := by
  rw [dirichlet_eq hm] at hf
  obtain ⟨G, hG⟩ := Kinetic.dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 hf)
  exact ⟨G, .of_isWeakGradient_real hG⟩

end Fourier

/-- **Existence of the gradient**: a function `V : ℝ^d → ℝⁿ` in `L²` of finite energy has a
gradient, and it can be chosen strongly measurable. -/
theorem exists_hasGrad {n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) (hE : energy V ≠ ⊤) :
    ∃ G : Fin d → Rd d → Vec n, HasGrad V G ∧ ∀ j, StronglyMeasurable (G j) := by
  have h1 (k : Fin n) : ∃ G : Fin d → Rd d → ℝ, HasGrad (fun x => V x k) G :=
    exists_hasGrad_real (ne_top_of_le_ne_top hE
      (Finset.single_le_sum (f := fun k => dirichlet fun x => V x k) (fun _ _ => bot_le)
        (Finset.mem_univ k))) (memLp_component hV k)
  choose g hg using h1
  have h2 : HasGrad V fun j x => WithLp.toLp 2 fun k => g k j x := .of_component hg
  obtain ⟨G, hG, -, h3⟩ := h2.exists_stronglyMeasurable
  exact ⟨G, h3, hG⟩

/-! ## The energy is the integral of the squared gradient -/

namespace HasGrad

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Rd d → E} {G : Fin d → Rd d → E}

/-- The norms of the difference quotients converge to the norm of the gradient. -/
theorem tendsto_eLpNorm_dq (h : HasGrad V G) (j : Fin d) :
    Tendsto (fun t => eLpNorm (dq V j t) 2 volume) (𝓝[≠] 0) (𝓝 (eLpNorm (G j) 2 volume)) := by
  have h0 := (h.grad_memLp j).eLpNorm_ne_top
  have h1 : Tendsto (fun t => eLpNorm (G j) 2 volume - eLpNorm (dq V j t - G j) 2 volume) (𝓝[≠] 0)
      (𝓝 (eLpNorm (G j) 2 volume)) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (h.tendsto_dq j) (.inl h0)
  have h2 : Tendsto (fun t => eLpNorm (dq V j t - G j) 2 volume + eLpNorm (G j) 2 volume) (𝓝[≠] 0)
      (𝓝 (eLpNorm (G j) 2 volume)) := by
    simpa using (h.tendsto_dq j).add_const (eLpNorm (G j) 2 volume)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun t => ?_) fun t => ?_
  · refine tsub_le_iff_right.2 ?_
    have h3 : G j = dq V j t - (dq V j t - G j) := by abel
    conv_lhs => rw [h3]
    exact eLpNorm_sub_le (by norm_num)
  · have h3 : dq V j t = (dq V j t - G j) + G j := by abel
    conv_lhs => rw [h3]
    exact eLpNorm_add_le (by norm_num)

/-- `‖dq V j t‖₂² = |t|⁻² ∫ |V(x + t e_j) - V(x)|² dx`. -/
theorem eLpNorm_dq_sq {V : Rd d → E} (hV : AEStronglyMeasurable V) (j : Fin d) (t : ℝ) :
    eLpNorm (dq V j t) 2 volume ^ 2 = ‖t⁻¹‖ₑ ^ 2 * Kinetic.diffSq V (t • ev j) := by
  rw [Kinetic.diffSq_eq_eLpNorm_sq hV, ← mul_pow, ← eLpNorm_const_smul]
  rfl

/-- `t⁻² ∑_j ∫ |V(x + t e_j) - V(x)|² dx → ∑_j ∫ |G_j|²` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_sum_diffSq (h : HasGrad V G) :
    Tendsto (fun t : ℝ => ‖t⁻¹‖ₑ ^ 2 * ∑ j, Kinetic.diffSq V (t • ev j)) (𝓝[≠] 0)
      (𝓝 (∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2)) := by
  simp_rw [Finset.mul_sum, ← eLpNorm_dq_sq h.memLp.aestronglyMeasurable,
    ← eLpNorm_two_sq (h.grad_memLp _).aestronglyMeasurable]
  exact tendsto_finsetSum _ fun j _ =>
    ((ENNReal.continuous_pow 2).tendsto _).comp (h.tendsto_eLpNorm_dq j)

/-- `∑_j ∫ |G_j|²` is finite. -/
theorem sum_lintegral_ne_top (h : HasGrad V G) : ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => (Kinetic.lintegral_sq_lt_top (h.grad_memLp j)).ne

/-- If `∑_j ∫ |G_j|² < a`, then `∑_j ∫ |V(x + t e_j) - V(x)|² dx ≤ t² a` for small `t ≠ 0`. -/
theorem eventually_sum_diffSq_le (h : HasGrad V G) {a : ℝ≥0∞}
    (ha : ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 < a) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑ j, Kinetic.diffSq V (t • ev j) ≤ ‖t‖ₑ ^ 2 * a := by
  filter_upwards [h.tendsto_sum_diffSq.eventually_le_const ha, self_mem_nhdsWithin] with t h1 h2
  have h3 : ‖t‖ₑ ^ 2 * ‖t⁻¹‖ₑ ^ 2 = 1 := by
    rw [← mul_pow, ← eNorm_mul, mul_inv_cancel₀ h2]
    simp
  calc _ = ‖t‖ₑ ^ 2 * (‖t⁻¹‖ₑ ^ 2 * ∑ j, Kinetic.diffSq V (t • ev j)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ _ := by gcongr

end General

variable {n : ℕ} {V : Rd d → Vec n} {G : Fin d → Rd d → Vec n}

/-- **The energy is the integral of the squared gradient.** -/
theorem energy_eq (h : HasGrad V G) : energy V = ∑ j, ∫⁻ x, ‖G j x‖ₑ ^ 2 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) ?_
  · exact energy_le_of_frequently h.memLp (h.eventually_sum_diffSq_le ha).frequently
  · refine le_of_tendsto h.tendsto_sum_diffSq ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (mul_le_mul_right (sum_diffSq_le_energy h.memLp t) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_pow, ← eNorm_mul, inv_mul_cancel₀ ht]
    simp

/-- A function with a gradient has finite energy. -/
theorem energy_ne_top (h : HasGrad V G) : energy V ≠ ⊤ := by
  rw [h.energy_eq]
  exact h.sum_lintegral_ne_top

/-- `∑_j ∫ |G_j|²` as a real number is the energy. -/
theorem toReal_energy (h : HasGrad V G) : (energy V).toReal = ∑ j, ∫ x, ‖G j x‖ ^ 2 := by
  rw [h.energy_eq, ENNReal.toReal_sum fun j _ => (Kinetic.lintegral_sq_lt_top (h.grad_memLp j)).ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : AEStronglyMeasurable (fun x => ‖G j x‖ ^ 2) volume :=
    (h.grad_memLp j).aestronglyMeasurable.norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity) hm]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The energy of a real function with gradient `G` is `∑_j ∫ |G_j|²`. -/
theorem dirichlet_eq {f : Rd d → ℝ} {g : Fin d → Rd d → ℝ} (h : HasGrad f g) :
    dirichlet f = ∑ j, ∫⁻ x, ‖g j x‖ₑ ^ 2 := by
  have h1 : HasGrad (fun x => (WithLp.toLp 2 fun _ => f x : Vec 1))
      fun j x => WithLp.toLp 2 fun _ => g j x := .of_component fun _ => h
  have h2 := h1.energy_eq
  simpa [energy, enorm_sq_eq_sum] using h2

end HasGrad

/-- In `L²`, finite energy is the same as the existence of a gradient. -/
theorem energy_ne_top_iff {n : ℕ} {V : Rd d → Vec n} (hV : MemLp V 2 volume) :
    energy V ≠ ⊤ ↔ ∃ G : Fin d → Rd d → Vec n, HasGrad V G :=
  ⟨fun h => (exists_hasGrad hV h).imp fun _ h => h.1, fun ⟨_, h⟩ => h.energy_ne_top⟩

end Determinant

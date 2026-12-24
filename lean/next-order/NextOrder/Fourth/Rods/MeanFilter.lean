module

public import NextOrder.Fourth.Rods.KernelEntire

/-!
# The mean over `s` sees only short times (R1)

`A_s = K - 2sG` (`pen K G s`), `E = osc φ` with `φ ∈ C_c^∞`, `supp φ ⊆ [c₁,c₂]`, `a₀ ≤ G ≤ b₀`.

* `vanish_pos`, `vanish_low`, `vanish_neg`: `F(t) = ∫ E(s) ⟨v, e^{itA_s}u⟩ ds` is `0` for
  `2a₀t > c₂`, for `t ≥ 0`, `2b₀t < c₁`, and for `t ≤ 0`, `2a₀|t| > -c₁`.
* `genW φ K G u t = ∫ E(s) ⟨u, A_s e^{itA_s}u⟩ ds = -iF'(t)` (`hasDerivAt_genF`).
* `integral_mul_gSm`: `∫ E(s) ⟨u, (ε g_k(ε))(A_s) u⟩ ds = 𝓛_k[W]`.
* `integral_negP`: if `W(t) = 0` for `|t| > τ` and `k = 1` on `[-τ,τ]`, then
  `∫ E(s) ⟨u, (A_s)₋ u⟩ ds = -𝓛_k[W]`.  One uses `k(η·)`, `η → 0`: these functions have the same
  `𝓛[W]`, and `|ε g(ε/η) + (ε)₋| ≤ Aη`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

namespace R4

variable {φ : ℝ → ℂ}

/-! ### Decay on the real line -/

/-- `E` has all moments. -/
theorem integrable_osc_pow (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (n : ℕ) :
    Integrable fun s : ℝ => |s| ^ n * ‖osc φ s‖ := by
  obtain ⟨g, hg⟩ := Op.exists_schwartz_osc hφ hc
  refine (g.integrable_pow_mul volume n).congr (.of_forall fun s => ?_)
  dsimp only
  rw [hg, osc, Real.norm_eq_abs]
  congr 2
  exact integral_congr_ae (.of_forall fun t => by push_cast; rw [mul_assoc])

theorem integrable_osc_sq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable fun s : ℝ => ‖osc φ s‖ * (1 + |s|) ^ 2 :=
  (((integrable_osc_pow hφ hc 0).add ((integrable_osc_pow hφ hc 1).const_mul 2)).add
    (integrable_osc_pow hφ hc 2)).congr (.of_forall fun s => by
      simp only [Pi.add_apply]; ring)

theorem continuous_osc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous fun s : ℝ => osc φ s :=
  (osc_differentiable hφ.continuous hc).continuous.comp continuous_ofReal

/-- `s E_φ(s) = i E_{φ'}(s)`. -/
theorem mul_osc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : ℂ) :
    z * osc φ z = I * osc (deriv φ) z := by
  rw [osc_deriv hφ hc, ← mul_assoc, mul_neg, ← mul_assoc, I_mul_I]; ring

theorem osc_neg (φ : ℝ → ℂ) (z : ℂ) : osc φ (-z) = osc (fun t => φ (-t)) z := by
  rw [osc, ← integral_neg_eq_self, osc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  congr 2
  push_cast; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `A_s = K - 2sG`. -/
abbrev pen (K G : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H := K - ((2 * s : ℝ) : ℂ) • G

/-- `F(t) = ∫ E(s) ⟨v, e^{itA_s}u⟩ ds`. -/
def genF (φ : ℝ → ℂ) (K G : H →L[ℂ] H) (v u : H) (t : ℝ) : ℂ :=
  ∫ s : ℝ, osc φ s * ⟪v, prop (pen K G s) t u⟫_ℂ

/-- `W(t) = ∫ E(s) ⟨u, A_s e^{itA_s}u⟩ ds`. -/
def genW (φ : ℝ → ℂ) (K G : H →L[ℂ] H) (u : H) (t : ℝ) : ℂ :=
  ∫ s : ℝ, osc φ s * ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ

theorem prop_eq_exp (A : H →L[ℂ] H) (t : ℝ) : prop A t = NormedSpace.exp ((I * t) • A) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [prop, Kinetic.evol]
  congr 2
  push_cast
  field_simp

variable [CompleteSpace H] {K G : H →L[ℂ] H}

theorem im_inner_eq_zero (hK : IsSelfAdjoint K) (u : H) : (⟪u, K u⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 (by rw [inner_conj_symm]; exact hK.isSymmetric u u)

theorem isSelfAdjoint_pen (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) (s : ℝ) :
    IsSelfAdjoint (pen K G s) := hK.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) hG)

/-! ### Where `F` vanishes -/

/-- The action filter for one step. -/
theorem filter_one (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {c : ℝ}
    (hs : tsupport φ ⊆ Iic c) (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a t : ℝ}
    (ha : ∀ u, a * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (ht : 0 ≤ t) (hlt : c < t * a) (v u : H) :
    ∫ s : ℝ, osc φ s * ⟪v, prop (K - (s : ℂ) • G) t u⟫_ℂ = 0 := by
  obtain ⟨C, hC, hb⟩ := osc_bound hφ hc
  have h1 := action_filter (osc_differentiable hφ.continuous hc) (c := c) hC
    (fun x σ hσ => hb x (-σ) (c * σ) (hs.trans fun t ht => by
      have : t * σ ≤ c * σ := mul_le_mul_of_nonneg_right ht hσ
      change -(t * -σ) ≤ c * σ
      linarith))
    [⟨t, K, G, a, ht, im_inner_eq_zero hK, im_inner_eq_zero hG, ha⟩] (by simpa [weight]) v u
  rw [← h1]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [steps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Step.op,
    prop_eq_exp]

omit [CompleteSpace H] in
theorem re_inner_smul (c : ℝ) (G : H →L[ℂ] H) (u : H) :
    (⟪u, ((c : ℂ) • G) u⟫_ℂ).re = c * (⟪u, G u⟫_ℂ).re := by
  rw [_root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

theorem isSelfAdjoint_smul (hG : IsSelfAdjoint G) (c : ℝ) : IsSelfAdjoint ((c : ℂ) • G) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) hG

theorem vanish_pos (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {c : ℝ}
    (hs : tsupport φ ⊆ Iic c) (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a₀ t : ℝ}
    (ha : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (ht : 0 ≤ t) (hlt : c < 2 * a₀ * t) (v u : H) :
    genF φ K G v u t = 0 := by
  rw [← filter_one hφ hc hs hK (isSelfAdjoint_smul hG 2) (a := 2 * a₀) (fun u => by
    rw [re_inner_smul]; linarith [ha u]) ht (by linarith) v u, genF]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [pen]
  rw [smul_smul, ← ofReal_mul, mul_comm 2 s]

theorem integral_reflect (φ : ℝ → ℂ) (f : ℝ → ℂ) :
    ∫ s : ℝ, osc φ s * f s = ∫ s : ℝ, osc (fun t => φ (-t)) s * f (-s) := by
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [ofReal_neg, osc_neg]

theorem reflect_tsupport {c : ℝ} (hs : tsupport φ ⊆ Ici c) :
    tsupport (fun t => φ (-t)) ⊆ Iic (-c) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Iic
  have : c ≤ -t := hs (subset_tsupport _ ht)
  exact mem_Iic.2 (by linarith)

theorem vanish_low (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {c : ℝ}
    (hs : tsupport φ ⊆ Ici c) (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {b₀ t : ℝ}
    (hb : ∀ u, (⟪u, G u⟫_ℂ).re ≤ b₀ * ‖u‖ ^ 2) (ht : 0 ≤ t) (hlt : 2 * b₀ * t < c) (v u : H) :
    genF φ K G v u t = 0 := by
  rw [genF, integral_reflect, ← filter_one (φ := fun t => φ (-t)) (hφ.comp contDiff_neg)
    (hc.comp_homeomorph (Homeomorph.neg ℝ)) (reflect_tsupport hs) hK (isSelfAdjoint_smul hG (-2))
    (a := -2 * b₀) (fun u => by rw [re_inner_smul]; linarith [hb u]) ht (by linarith) v u]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [pen]
  rw [smul_smul, ← ofReal_mul, show 2 * -s = s * -2 by ring]

theorem vanish_neg (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {c : ℝ}
    (hs : tsupport φ ⊆ Ici c) (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a₀ t : ℝ}
    (ha : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (ht : t ≤ 0) (hlt : -c < 2 * a₀ * -t) (v u : H) :
    genF φ K G v u t = 0 := by
  rw [genF, integral_reflect, ← filter_one (φ := fun t => φ (-t)) (hφ.comp contDiff_neg)
    (hc.comp_homeomorph (Homeomorph.neg ℝ)) (reflect_tsupport hs) hK.neg (isSelfAdjoint_smul hG 2)
    (a := 2 * a₀) (t := -t) (fun u => by rw [re_inner_smul]; linarith [ha u]) (by linarith)
    (by linarith) v u]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [pen]
  rw [smul_smul, ← ofReal_mul, ← neg_neg (-K - _), Op.prop_neg, neg_neg, neg_sub, sub_neg_eq_add,
    add_comm _ K, show 2 * -s = -(s * 2) by ring, ofReal_neg, neg_smul, sub_neg_eq_add]

/-! ### Bounds and derivatives -/

theorem norm_pen_le (K G : H →L[ℂ] H) (s : ℝ) :
    ‖pen K G s‖ ≤ (‖K‖ + 2 * ‖G‖) * (1 + |s|) := by
  have h1 : ‖((2 * s : ℝ) : ℂ) • G‖ = 2 * |s| * ‖G‖ := by
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  refine (norm_sub_le _ _).trans ?_
  rw [h1]
  have h2 : 0 ≤ ‖K‖ * |s| := by positivity
  have h3 := norm_nonneg G
  linarith

theorem continuous_prop_pen (K G : H →L[ℂ] H) :
    Continuous fun z : ℝ × ℝ => prop (pen K G z.2) z.1 := by
  have h1 : Continuous fun z : ℝ × ℝ => (I * (z.1 : ℂ)) • pen K G z.2 := by unfold pen; fun_prop
  have h2 : Continuous (NormedSpace.exp : (H →L[ℂ] H) → H →L[ℂ] H) :=
    continuous_iff_continuousAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).continuousAt
  exact (h2.comp h1).congr fun z => (prop_eq_exp _ _).symm

theorem norm_mul_inner_prop_le (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) (v u : H)
    (t s : ℝ) : ‖osc φ s * ⟪v, prop (pen K G s) t u⟫_ℂ‖ ≤ ‖osc φ s‖ * (‖v‖ * ‖u‖) := by
  rw [norm_mul]
  gcongr
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [Op.norm_prop_apply (isSelfAdjoint_pen hK hG s)]

theorem integrable_osc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable fun s : ℝ => ‖osc φ s‖ := by simpa using integrable_osc_pow hφ hc 0

theorem continuous_term (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (K G : H →L[ℂ] H)
    (v u : H) : Continuous fun z : ℝ × ℝ => osc φ z.2 * ⟪v, prop (pen K G z.2) z.1 u⟫_ℂ :=
  ((continuous_osc hφ hc).comp continuous_snd).mul
    (continuous_const.inner ((continuous_prop_pen K G).clm_apply continuous_const))

theorem integrable_term (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (v u : H) (t : ℝ) :
    Integrable fun s : ℝ => osc φ s * ⟪v, prop (pen K G s) t u⟫_ℂ :=
  ((integrable_osc hφ hc).mul_const (‖v‖ * ‖u‖)).mono'
    ((continuous_term hφ hc K G v u).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun s => norm_mul_inner_prop_le hK hG v u t s)

theorem continuous_genF (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (v u : H) : Continuous (genF φ K G v u) :=
  continuous_of_dominated (bound := fun s : ℝ => ‖osc φ s‖ * (‖v‖ * ‖u‖))
    (fun t => (integrable_term hφ hc hK hG v u t).aestronglyMeasurable)
    (fun t => .of_forall fun s => norm_mul_inner_prop_le hK hG v u t s)
    ((integrable_osc hφ hc).mul_const _)
    (.of_forall fun _ => continuous_const.mul (continuous_const.inner
      (Op.continuous_prop_apply _ u)))

/-- `φ'` is smooth. -/
theorem smoothD (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2

/-- `W` is a sum of two functions of the type of `F`. -/
theorem genW_eq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (u : H) (t : ℝ) :
    genW φ K G u t = genF φ K G (K u) u t - 2 * I * genF (deriv φ) K G (G u) u t := by
  rw [genW, genF, genF, ← integral_const_mul, ← integral_sub (integrable_term hφ hc hK hG _ _ t)
    ((integrable_term (smoothD hφ) hc.deriv hK hG _ _ t).const_mul _)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [pen]
  rw [_root_.sub_apply, inner_sub_right, _root_.smul_apply, inner_smul_right,
    Op.inner_apply_of_isSelfAdjoint hK, Op.inner_apply_of_isSelfAdjoint hG]
  have h1 := mul_osc hφ hc (s : ℂ)
  push_cast
  linear_combination (-2 * ⟪G u, prop (K - (2 * (s : ℂ)) • G) t u⟫_ℂ) * h1

theorem continuous_genW (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (u : H) : Continuous (genW φ K G u) := by
  rw [funext (genW_eq hφ hc hK hG u)]
  exact (continuous_genF hφ hc hK hG _ _).sub
    (continuous_const.mul (continuous_genF (smoothD hφ) hc.deriv hK hG _ _))

theorem norm_mul_inner_pen_le (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) (u : H) (t s : ℝ) :
    ‖osc φ s * ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ‖ ≤
      ‖osc φ s‖ * (1 + |s|) ^ 2 * ((‖K‖ + 2 * ‖G‖) * ‖u‖ ^ 2) := by
  have h1 : ‖pen K G s (prop (pen K G s) t u)‖ ≤ (‖K‖ + 2 * ‖G‖) * (1 + |s|) * ‖u‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Op.norm_prop_apply (isSelfAdjoint_pen hK hG s)]
    gcongr
    exact norm_pen_le K G s
  have h2 : 1 + |s| ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s]
  rw [norm_mul]
  calc ‖osc φ s‖ * ‖⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ‖
      ≤ ‖osc φ s‖ * (‖u‖ * ((‖K‖ + 2 * ‖G‖) * (1 + |s|) * ‖u‖)) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (by gcongr)
    _ = ‖osc φ s‖ * (1 + |s|) * ((‖K‖ + 2 * ‖G‖) * ‖u‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- `F' = iW`. -/
theorem hasDerivAt_genF (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (u : H) (t : ℝ) :
    HasDerivAt (genF φ K G u u) (I * genW φ K G u t) t := by
  have hW : Continuous fun s : ℝ => osc φ s * ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ := by
    have h1 : Continuous fun s : ℝ => prop (pen K G s) t :=
      (continuous_prop_pen K G).comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun s : ℝ => pen K G s := by unfold pen; fun_prop
    exact (continuous_osc hφ hc).mul
      (continuous_const.inner (h2.clm_apply (h1.clm_apply continuous_const)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun t s : ℝ => osc φ s * ⟪u, prop (pen K G s) t u⟫_ℂ)
    (F' := fun t s : ℝ => I * (osc φ s * ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ))
    (bound := fun s : ℝ => ‖osc φ s‖ * (1 + |s|) ^ 2 * ((‖K‖ + 2 * ‖G‖) * ‖u‖ ^ 2))
    (s := univ) univ_mem
    (.of_forall fun t => (integrable_term hφ hc hK hG u u t).aestronglyMeasurable)
    (integrable_term hφ hc hK hG u u t) (continuous_const.mul hW).aestronglyMeasurable
    (.of_forall fun s t _ => by
      rw [norm_mul, norm_I, one_mul]; exact norm_mul_inner_pen_le hK hG u t s)
    ((integrable_osc_sq hφ hc).mul_const _) (.of_forall fun s t _ => by
      have h1 := (hasDerivAt_const t u).inner ℂ (Op.hasDerivAt_prop_apply (pen K G s) u t)
      refine (h1.const_mul (osc φ s)).congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_smul_right]
      ring)).2
  rwa [integral_const_mul] at h

/-! ### Functions of `A_s` -/

theorem norm_fcal_le {A : H →L[ℂ] H} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε, |ε| ≤ ‖A‖ → |f ε| ≤ c) : ‖fcal f A‖ ≤ c := by
  refine norm_cfc_le hc fun e he => ?_
  rcases subsingleton_or_nontrivial H with h' | h'
  · simp [spectrum.of_subsingleton] at he
  · exact h e (spectrum.norm_le_norm_of_mem he)

/-- `s ↦ E(s) ⟨u, f(A_s) u⟩` is integrable for a continuous function `f` of linear growth. -/
theorem integrable_fcal (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (u : H) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ε, |f ε| ≤ C * |ε|) :
    Integrable fun s : ℝ => osc φ s * ⟪u, fcal f (pen K G s) u⟫_ℂ := by
  refine ((integrable_osc_sq hφ hc).mul_const (C * (‖K‖ + 2 * ‖G‖) * ‖u‖ ^ 2)).mono'
    ((continuous_osc hφ hc).mul (continuous_const.inner
      ((continuous_fcal_pencil hK hG hf).clm_apply continuous_const))).aestronglyMeasurable
    (.of_forall fun s => ?_)
  have h1 : ‖fcal f (pen K G s)‖ ≤ C * ((‖K‖ + 2 * ‖G‖) * (1 + |s|)) :=
    norm_fcal_le (by positivity) fun ε hε => (hb ε).trans (by
      gcongr; exact hε.trans (norm_pen_le K G s))
  have h2 : 1 + |s| ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s]
  rw [norm_mul]
  calc ‖osc φ s‖ * ‖⟪u, fcal f (pen K G s) u⟫_ℂ‖
      ≤ ‖osc φ s‖ * (‖u‖ * (C * ((‖K‖ + 2 * ‖G‖) * (1 + |s|)) * ‖u‖)) := by
        gcongr
        refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ h1 u
    _ = ‖osc φ s‖ * (1 + |s|) * (C * (‖K‖ + 2 * ‖G‖) * ‖u‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

variable {t₀ : ℝ} {k : ℝ → ℝ}

/-- **`(ε g(ε))(A_s)` in the mean, as an integral over the time.** -/
theorem integral_mul_gSm (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (hk : IsSmoother t₀ k) (u : H) :
    ∫ s : ℝ, osc φ s * ⟪u, fcal (fun ε => ε * gSm k ε) (pen K G s) u⟫_ℂ =
      Lam k 1 (genW φ K G u) := by
  have hc1 : Continuous fun z : ℝ × ℝ =>
      osc φ z.2 * ⟪u, pen K G z.2 (prop (pen K G z.2) z.1 u)⟫_ℂ := by
    have h2 : Continuous fun z : ℝ × ℝ => pen K G z.2 := by unfold pen; fun_prop
    exact ((continuous_osc hφ hc).comp continuous_snd).mul (continuous_const.inner
      (h2.clm_apply ((continuous_prop_pen K G).clm_apply continuous_const)))
  have h := (Op.Lam_integral_of_bound hk one_pos volume
    (W := fun t s : ℝ => osc φ s * ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ)
    (B := fun s : ℝ => ‖osc φ s‖ * (1 + |s|) ^ 2 * (2 * (‖K‖ + 2 * ‖G‖) ^ 2 * ‖u‖ ^ 2))
    hc1.aestronglyMeasurable (fun t => ((integrable_osc_sq hφ hc).mul_const _).mono'
      (hc1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun s => norm_mul_inner_pen_le hK hG u t s))
    ((integrable_osc_sq hφ hc).mul_const _) (fun t ht _ s => ?_)).2.2
  · rw [show genW φ K G u = fun t => ∫ s : ℝ, osc φ s *
      ⟪u, pen K G s (prop (pen K G s) t u)⟫_ℂ from rfl, h]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have h1 := Op.inner_fcal_mul_gSm hk one_pos (isSelfAdjoint_pen hK hG s) u u
    rw [inv_one, ofReal_one, one_smul, one_mul] at h1
    dsimp only
    rw [Op.Lam_const_mul, h1]
  · have hA := isSelfAdjoint_pen hK hG s
    have h1 := Op.Split.norm_prop_sub_le hA u ht.le
    have h2 := norm_pen_le K G s
    have h3 : ‖pen K G s u‖ ≤ (‖K‖ + 2 * ‖G‖) * (1 + |s|) * ‖u‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ h2 u
    have h4 : ‖prop (pen K G s) t u - prop (pen K G s) (-t) u‖ ≤
        2 * ((‖K‖ + 2 * ‖G‖) * (1 + |s|) * ‖u‖) * t := h1.trans (by gcongr)
    rw [← mul_sub, ← inner_sub_right, ← map_sub, norm_mul]
    calc ‖osc φ s‖ * ‖⟪u, pen K G s (prop (pen K G s) t u - prop (pen K G s) (-t) u)⟫_ℂ‖
        ≤ ‖osc φ s‖ * (‖u‖ * ((‖K‖ + 2 * ‖G‖) * (1 + |s|) *
          (2 * ((‖K‖ + 2 * ‖G‖) * (1 + |s|) * ‖u‖) * t))) := by
          gcongr
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          exact (ContinuousLinearMap.le_of_opNorm_le _ h2 _).trans
            (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = _ := by ring

/-- `|ε g_{k(η·)}(ε) + (ε)₋| ≤ A η`. -/
theorem abs_mul_gSm_add_negP_le (hk : IsSmoother t₀ k) : ∃ A, 0 ≤ A ∧ ∀ η, 0 < η → ∀ ε,
    |ε * gSm (fun t => k (η * t)) ε + negP ε| ≤ A * η := by
  obtain ⟨A, hA, h⟩ := Op.gSm_decay hk 1
  refine ⟨A, hA, fun η hη ε => ?_⟩
  have h1 : gSm (fun t => k (η * t)) ε = gSm k (η⁻¹ * ε) := (Op.gSm_div k hη ε).symm
  have h2 : negP ε = -(ε * (Iio (0 : ℝ)).indicator 1 (η⁻¹ * ε)) := by
    rcases lt_or_ge ε 0 with he | he
    · have : η⁻¹ * ε < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hη) he
      rw [negP, max_eq_left (by linarith), indicator_of_mem (mem_Iio.2 this), Pi.one_apply, mul_one]
    · have : ¬ η⁻¹ * ε < 0 := not_lt.2 (by positivity)
      rw [negP, max_eq_right (by linarith), indicator_of_notMem (by simpa using this)]; simp
  have h3 := h (η⁻¹ * ε)
  have h4 : ε = η * (η⁻¹ * ε) := by field_simp
  rw [h1, h2, ← sub_eq_add_neg, ← mul_sub, abs_mul]
  generalize gSm k (η⁻¹ * ε) - (Iio (0 : ℝ)).indicator 1 (η⁻¹ * ε) = D at *
  generalize η⁻¹ * ε = e at *
  have h5 : |e| * (1 + |e|)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  rw [pow_one] at h3
  calc |ε| * |D| ≤ η * |e| * (A * (1 + |e|)⁻¹) := by
        rw [h4, abs_mul, abs_of_pos hη]; gcongr
    _ = A * η * (|e| * (1 + |e|)⁻¹) := by ring
    _ ≤ A * η * 1 := by gcongr
    _ = A * η := mul_one _

/-- `𝓛_k[W]` depends only on the values of `k` where `W` lives. -/
theorem Lam_congr {k k' : ℝ → ℝ} {w : ℝ → ℂ} {τ : ℝ} (hw : ∀ t, τ < |t| → w t = 0)
    (h : ∀ t, |t| ≤ τ → k t = k' t) : Lam k 1 w = Lam k' 1 w := by
  rw [Lam, Lam]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rcases le_or_gt |t| τ with h1 | h1
  · rw [one_mul, h t h1]
  · rw [hw t h1, hw (-t) (by rwa [abs_neg])]; simp

theorem continuous_negP : Continuous negP := by unfold negP; fun_prop

/-- **The negative part in the mean.** -/
theorem integral_negP (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (hk : IsSmoother t₀ k) {τ : ℝ} (hk1 : ∀ t, |t| ≤ τ → k t = 1) (u : H)
    (hW : ∀ t, τ < |t| → genW φ K G u t = 0) :
    ∫ s : ℝ, osc φ s * ⟪u, fcal negP (pen K G s) u⟫_ℂ = -Lam k 1 (genW φ K G u) := by
  obtain ⟨A, hA, hb⟩ := abs_mul_gSm_add_negP_le hk
  have hn : ∀ ε, |negP ε| ≤ 1 * |ε| := fun ε => by
    rw [negP, one_mul, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs ε) (abs_nonneg ε)
  have key : ∀ η ∈ Ioc (0 : ℝ) 1,
      ‖(∫ s : ℝ, osc φ s * ⟪u, fcal negP (pen K G s) u⟫_ℂ) + Lam k 1 (genW φ K G u)‖ ≤
        η * (A * ‖u‖ ^ 2 * ∫ s : ℝ, ‖osc φ s‖) := fun η hη => by
    have hη0 := hη.1
    have hk' : IsSmoother (t₀ / η) fun t => k (η * t) :=
      { smooth := hk.smooth.comp (contDiff_const.mul contDiff_id)
        even := fun t => by rw [mul_neg, hk.even]
        supp := fun t ht => hk.supp _ (by
          rw [abs_mul, abs_of_pos hη0]
          rwa [div_le_iff₀' hη0] at ht)
        zero := by rw [mul_zero, hk.zero] }
    obtain ⟨M, hM, hM'⟩ := Op.gSm_bdd hk'
    have hgc : Continuous fun ε => ε * gSm (fun t => k (η * t)) ε :=
      continuous_id.mul (Op.continuous_gSm hk')
    have h1 : Lam k 1 (genW φ K G u) = Lam (fun t => k (η * t)) 1 (genW φ K G u) :=
      Lam_congr hW fun t ht => by
        rw [hk1 t ht, hk1 (η * t)]
        rw [abs_mul, abs_of_pos hη0]
        exact (mul_le_of_le_one_left (abs_nonneg t) hη.2).trans ht
    rw [h1, ← integral_mul_gSm hφ hc hK hG hk' u, ← integral_add
      (integrable_fcal hφ hc hK hG u continuous_negP zero_le_one hn)
      (integrable_fcal hφ hc hK hG u hgc hM fun ε => by
        rw [abs_mul, mul_comm]; gcongr; exact hM' ε), ← integral_const_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((integrable_osc hφ hc).const_mul _).const_mul _) (.of_forall fun s => ?_)
    have h2 : fcal negP (pen K G s) + fcal (fun ε => ε * gSm (fun t => k (η * t)) ε) (pen K G s) =
        fcal (fun ε => ε * gSm (fun t => k (η * t)) ε + negP ε) (pen K G s) := by
      rw [fcal, fcal, fcal, add_comm, ← cfc_add (pen K G s) _ _ hgc.continuousOn
        continuous_negP.continuousOn]
    rw [← mul_add, ← inner_add_right, ← _root_.add_apply, h2, norm_mul]
    calc _ ≤ ‖osc φ s‖ * (‖u‖ * (A * η * ‖u‖)) := by
          gcongr
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _
            (norm_fcal_le (by positivity) fun ε _ => hb η hη0 ε) u
      _ = _ := by ring
  rw [eq_neg_iff_add_eq_zero, ← norm_le_zero_iff]
  have hl : Tendsto (fun η : ℝ => η * (A * ‖u‖ ^ 2 * ∫ s : ℝ, ‖osc φ s‖)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => η * (A * ‖u‖ ^ 2 * ∫ s : ℝ, ‖osc φ s‖)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (A * ‖u‖ ^ 2 * ∫ s : ℝ, ‖osc φ s‖)
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl (by filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη using key η hη)

/-- `W(t) = 0` for `2a₀t > c₂` and for `t ≤ 0`, `2a₀|t| > -c₁`. -/
theorem genW_eq_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {c₁ c₂ : ℝ}
    (hs : tsupport φ ⊆ Icc c₁ c₂) (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a₀ : ℝ}
    (ha : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (u : H) {t : ℝ}
    (ht : (0 ≤ t ∧ c₂ < 2 * a₀ * t) ∨ (t ≤ 0 ∧ -c₁ < 2 * a₀ * -t)) : genW φ K G u t = 0 := by
  have hs' : tsupport (deriv φ) ⊆ Icc c₁ c₂ := tsupport_deriv_subset.trans hs
  rw [genW_eq hφ hc hK hG]
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [vanish_pos hφ hc (hs.trans Icc_subset_Iic_self) hK hG ha h1 h2,
      vanish_pos (smoothD hφ) hc.deriv (hs'.trans Icc_subset_Iic_self) hK hG ha h1 h2]; simp
  · rw [vanish_neg hφ hc (hs.trans Icc_subset_Ici_self) hK hG ha h1 h2,
      vanish_neg (smoothD hφ) hc.deriv (hs'.trans Icc_subset_Ici_self) hK hG ha h1 h2]; simp

end R4

open R4 in
/-- **R1.**  In the mean over `s` only short times count. -/
theorem mean_filter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) {K G : H →L[ℂ] H}
    (hK : IsSelfAdjoint K) (hG : IsSelfAdjoint G) {a₀ t₁ t₀ : ℝ} (ha : 0 < a₀)
    (hGa : ∀ u, a₀ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re) (ht : δ < 2 * a₀ * t₁) {k : ℝ → ℝ}
    (hk : IsSmoother t₀ k) (hk1 : ∀ t, |t| ≤ t₁ → k t = 1) (u : H) :
    ∫ s, (κ s : ℂ) * ⟪u, fcal negP (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ =
      -∫ s, (κ s : ℂ) * ⟪u, fcal (fun ε => ε * gSm k ε) (K - ((2 * s : ℝ) : ℂ) • G) u⟫_ℂ := by
  obtain ⟨φ, hφ, hc, hs, he⟩ := exists_osc hκ 0
  have he' : ∀ s : ℝ, (κ s : ℂ) = osc φ s := fun s => by simp [he]
  simp_rw [he']
  rw [integral_mul_gSm hφ hc hK hG hk u]
  refine integral_negP hφ hc hK hG hk hk1 u fun t h => ?_
  refine genW_eq_zero hφ hc hs hK hG hGa u ?_
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact .inl ⟨h0, by nlinarith⟩
  · rw [abs_of_nonpos h0] at h
    exact .inr ⟨h0, by nlinarith⟩

end NextOrder.Fourth.Rods

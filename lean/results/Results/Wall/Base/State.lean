import Results.Wall.Base.Slab

/-! Package A47: the slab estimate for test functions and then for `H¹` states. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin Wavefn H1State IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.BaseAux

/-- The unit vector of the coordinate `a` of the electron `i`. -/
def dirv {N : ℕ} (i : Fin N) (a : Fin 3) : Pos N := Pi.single i (EuclideanSpace.single a (1 : ℝ))

/-- The direction is not zero. -/
theorem dirv_ne_zero {N : ℕ} (i : Fin N) (a : Fin 3) : dirv i a ≠ 0 := by
  intro h
  have := congrArg (fun x : Pos N => x i a) h
  simp [dirv] at this

/-- The moved coordinate grows by `t`. -/
theorem add_dirv_self {N : ℕ} (i : Fin N) (a : Fin 3) (x : Pos N) (t : ℝ) :
    (x + t • dirv i a) i a = x i a + t := by
  simp [dirv]

/-- The other electrons do not move. -/
theorem add_dirv_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (a : Fin 3) (x : Pos N) (t : ℝ) :
    (x + t • dirv i a) j = x j := by
  simp [dirv, h]

/-- A coordinate of an electron is measurable. -/
theorem measurable_coord {N : ℕ} (i : Fin N) (a : Fin 3) :
    Measurable fun x : Pos N => x i a :=
  ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (continuous_apply i)).measurable

/-- The slab estimate for a smooth function of compact support. -/
theorem slab_test {N : ℕ} (i : Fin N) (a : Fin 3) (f : Pos N → ℂ) (hf : IsTestFunction f)
    (c G : Pos N → ℝ) (hc : Measurable c) (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {B : ℝ}
    (hGB : ∀ x, G x ≤ B) (hcv : ∀ x (t : ℝ), c (x + t • dirv i a) = c x)
    (hGv : ∀ x (t : ℝ), G (x + t • dirv i a) = G x) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, G x * {x | |x i a - c x| < η}.indicator 1 x * ‖f x‖ ^ 2
      ≤ 2 * η * ∫ x, G x * (‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2) := by
  set v := dirv i a with hv
  set S : Set (Pos N) := {x | |x i a - c x| < η} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (((measurable_coord i a).sub hc).norm) measurable_const
  have hpd : Continuous fun x => partialDeriv f i a x :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hcs2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hf.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hcp : HasCompactSupport fun x => partialDeriv f i a x := hf.2.fderiv_apply ℝ _
  have hcp2 : HasCompactSupport fun x => ‖partialDeriv f i a x‖ ^ 2 :=
    hcp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have i1 : Integrable fun x => ‖f x‖ ^ 2 :=
    (hf.1.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2
  have i2 : Integrable fun x => ‖partialDeriv f i a x‖ ^ 2 :=
    (hpd.norm.pow 2).integrable_of_hasCompactSupport hcp2
  set h : Pos N → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ 2 + ‖partialDeriv f i a x‖ₑ ^ 2 with hh
  have hhm : Measurable h :=
    ((hf.1.continuous.eNorm.measurable).pow_const 2).add ((hpd.eNorm.measurable).pow_const 2)
  have hline : ∀ x, ‖f x‖ₑ ^ 2 ≤ ∫⁻ t : ℝ, h (x + t • v) := by
    intro x
    have hemb : IsClosedEmbedding fun t : ℝ => x + t • v :=
      (Homeomorph.addLeft x).isClosedEmbedding.comp
        (isClosedEmbedding_smul_left (dirv_ne_zero i a))
    have hg1 : ContDiff ℝ 1 fun t : ℝ => f (x + t • v) :=
      hf1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg2 : HasCompactSupport fun t : ℝ => f (x + t • v) := hf.2.comp_isClosedEmbedding hemb
    have hder : ∀ t : ℝ, deriv (fun t : ℝ => f (x + t • v)) t = partialDeriv f i a (x + t • v) := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact (((hf1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1).deriv
    have := line_bound hg1 hg2
    simp only [zero_smul, add_zero, hder] at this
    exact this
  have key := slab_average v (fun x => x i a) c (fun x => ENNReal.ofReal (G x)) h
    (measurable_coord i a) hc hG.ennreal_ofReal hhm (fun x t => add_dirv_self i a x t) hcv
    (fun x t => congrArg ENNReal.ofReal (hGv x t)) η
  have hle : ∫⁻ x, ENNReal.ofReal (G x) * S.indicator 1 x * ‖f x‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * η) * ∫⁻ x, ENNReal.ofReal (G x) * h x := by
    rw [← key]
    exact lintegral_mono fun x => mul_le_mul_right (hline x) _
  have e : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hind0 : ∀ x, 0 ≤ S.indicator (1 : Pos N → ℝ) x := fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hind1 : ∀ x, S.indicator (1 : Pos N → ℝ) x ≤ 1 := fun x =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have eind : ∀ x, ENNReal.ofReal (S.indicator (1 : Pos N → ℝ) x)
      = S.indicator (1 : Pos N → ℝ≥0∞) x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx]
  have j1 : Integrable fun x => G x * S.indicator 1 x * ‖f x‖ ^ 2 := by
    refine i1.bdd_mul (c := B) ?_ (Eventually.of_forall fun x => ?_)
    · exact (hG.mul (measurable_one.indicator hSm)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 x) (hind0 x))]
      calc G x * S.indicator 1 x ≤ G x * 1 := mul_le_mul_of_nonneg_left (hind1 x) (hG0 x)
        _ ≤ B := by rw [mul_one]; exact hGB x
  have j2 : Integrable fun x => G x * (‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2) := by
    refine (i1.add i2).bdd_mul (c := B) hG.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
    exact hGB x
  have n1 : ∀ x, 0 ≤ G x * S.indicator 1 x * ‖f x‖ ^ 2 := fun x =>
    mul_nonneg (mul_nonneg (hG0 x) (hind0 x)) (by positivity)
  have n2 : ∀ x, 0 ≤ G x * (‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2) := fun x =>
    mul_nonneg (hG0 x) (by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg n2)),
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal j1 (Eventually.of_forall n1),
    ofReal_integral_eq_lintegral_ofReal j2 (Eventually.of_forall n2)]
  have c1 : ∫⁻ x, ENNReal.ofReal (G x * S.indicator 1 x * ‖f x‖ ^ 2)
      = ∫⁻ x, ENNReal.ofReal (G x) * S.indicator 1 x * ‖f x‖ₑ ^ 2 :=
    lintegral_congr fun x => by
      rw [ENNReal.ofReal_mul (mul_nonneg (hG0 x) (hind0 x)), ENNReal.ofReal_mul (hG0 x), eind, e]
  have c2 : ∫⁻ x, ENNReal.ofReal (G x * (‖f x‖ ^ 2 + ‖partialDeriv f i a x‖ ^ 2))
      = ∫⁻ x, ENNReal.ofReal (G x) * h x :=
    lintegral_congr fun x => by
      rw [ENNReal.ofReal_mul (hG0 x), ENNReal.ofReal_add (by positivity) (by positivity), e, e]
  rw [c1, c2]
  exact hle

/-- Weighted squared norms are continuous under convergence in `L²`. -/
theorem tendsto_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X} (w : X → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {B : ℝ} (hwB : ∀ x, w x ≤ B)
    (g : ℕ → X → ℂ) (g0 : X → ℂ) (hg : ∀ n, MemLp (g n) 2 μ) (hg0 : MemLp g0 2 μ)
    (h : Tendsto (fun n => eLpNorm (g n - g0) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * ‖g n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, w x * ‖g0 x‖ ^ 2 ∂μ)) := by
  have hsm : AEStronglyMeasurable (fun x => (Real.sqrt (w x) : ℂ)) μ :=
    (Complex.measurable_ofReal.comp hw.sqrt).aestronglyMeasurable
  have hbd : ∀ x, ‖(Real.sqrt (w x) : ℂ)‖ ≤ Real.sqrt B := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hwB x)
  have mem : ∀ u : X → ℂ, MemLp u 2 μ → MemLp (fun x => (Real.sqrt (w x) : ℂ) * u x) 2 μ := by
    intro u hu
    refine MemLp.of_le_mul (c := Real.sqrt B) hu (hsm.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
  have val : ∀ u : X → ℂ, (hu : MemLp u 2 μ) →
      ‖(mem u hu).toLp _‖ ^ 2 = ∫ x, w x * ‖u x‖ ^ 2 ∂μ := by
    intro u hu
    rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [(mem u hu).coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 x)]
  have lim : Tendsto (fun n => (mem (g n) (hg n)).toLp _) atTop (𝓝 ((mem g0 hg0).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hz : Tendsto (fun n => ENNReal.ofReal (Real.sqrt B) * eLpNorm (g n - g0) 2 μ) atTop
        (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.sqrt B)) h
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le) fun n => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((mem (g n) (hg n)).sub (mem g0 hg0)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_) 2
    simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
  rw [← val g0 hg0]
  exact ((lim.norm).pow 2).congr fun n => val (g n) (hg n)

end Results.Wall.BaseAux

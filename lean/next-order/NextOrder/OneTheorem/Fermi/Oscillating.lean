module

public import NextOrder.OneTheorem.Fermi.RiemannLebesgue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oscillating kernels

`osc_form_small`: the quadratic form on `L²(B_R; ℝ)` with the kernel `Re b e^{ir Ph}` tends to `0`
in norm for `r → ∞`.

For a bounded kernel `K` on a finite measure space and a real function `g ∈ L²` put
`u(y) = ∫ g(x) K(x,y) dx` and `M(x,x') = ∫ K(x,y) conj K(x',y) dy`.  Then

    |∫∫ g(x)g(y)K(x,y)|² = |∫ g u|² ≤ ‖g‖² ∫|u|²,
    ∫|u|² = ∫∫ g(x)g(x')M(x,x') ≤ ‖g‖² (∫∫|M|²)^{1/2},

so `|∫∫ g(x)g(y)K(x,y)|⁴ ≤ ‖g‖⁸ ∫∫|M|²` (`C5.form_pow_four_le`).  For `K = b e^{ir Ph}` the
function `M` is bounded and tends to `0` for `x ≠ x'` by `tendsto_integral_exp_phase`, and the
diagonal has measure `0` for `d ≥ 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace C5

section Abstract

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem norm_toLp_sq {f : α → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      L2.inner_def, Complex.coe_algebraMap,
      ← integral_complex_ofReal]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
    dsimp only
    rw [hx, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  exact_mod_cast h

/-- The inequality of Cauchy and Schwarz. -/
theorem norm_integral_mul_sq_le {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hf' : MemLp (fun x => conj (f x)) 2 μ := hf.star
  have h1 : ∫ x, f x * g x ∂μ = ⟪hf'.toLp _, hg.toLp g⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have h2 : ∫ x, ‖f x‖ ^ 2 ∂μ = ∫ x, ‖conj (f x)‖ ^ 2 ∂μ := by simp only [RCLike.norm_conj]
  rw [h1, h2, ← norm_toLp_sq hf', ← norm_toLp_sq hg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

variable [IsFiniteMeasure μ] {K : α → α → ℂ} {A : ℝ} {g : α → ℝ}

/-- `M(x,x') = ∫ K(x,y) conj K(x',y) dy`. -/
noncomputable def Mk (μ : Measure α) (K : α → α → ℂ) (p : α × α) : ℂ :=
  ∫ y, K p.1 y * conj (K p.2 y) ∂μ

omit [MeasurableSpace α] in
theorem norm_mul_conj_le (hA : ∀ x y, ‖K x y‖ ≤ A) (x x' y : α) :
    ‖K x y * conj (K x' y)‖ ≤ A ^ 2 := by
  rw [norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul (hA _ _) (hA _ _) (norm_nonneg _) ((norm_nonneg _).trans (hA x y))

theorem norm_Mk_le (hA : ∀ x y, ‖K x y‖ ≤ A) (p : α × α) : ‖Mk μ K p‖ ≤ A ^ 2 * μ.real univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => norm_mul_conj_le hA _ _ y)

theorem measurable_mul_conj (hK : Measurable (Function.uncurry K)) :
    Measurable fun q : (α × α) × α => K q.1.1 q.2 * conj (K q.1.2 q.2) :=
  (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp
      (hK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem stronglyMeasurable_Mk (hK : Measurable (Function.uncurry K)) :
    StronglyMeasurable (Mk μ K) :=
  (measurable_mul_conj hK).stronglyMeasurable.integral_prod_right'

theorem memLp_Mk (hK : Measurable (Function.uncurry K)) (hA : ∀ x y, ‖K x y‖ ≤ A) :
    MemLp (Mk μ K) 2 (μ.prod μ) :=
  MemLp.of_bound (stronglyMeasurable_Mk hK).aestronglyMeasurable (A ^ 2 * μ.real univ)
    (Eventually.of_forall fun p => norm_Mk_le hA p)

/-- `|∫∫ g(x)g(y)K(x,y) dx dy|⁴ ≤ ‖g‖⁸ ∫∫ |∫ K(x,y) conj K(x',y) dy|² dx dx'`. -/
theorem form_pow_four_le (hK : Measurable (Function.uncurry K)) (hA : ∀ x y, ‖K x y‖ ≤ A)
    (hg : MemLp g 2 μ) :
    ‖∫ x, ∫ y, (g x : ℂ) * g y * K x y ∂μ ∂μ‖ ^ 4 ≤
      (∫ x, g x ^ 2 ∂μ) ^ 4 * ∫ p, ‖Mk μ K p‖ ^ 2 ∂(μ.prod μ) := by
  have hG : MemLp (fun x => (g x : ℂ)) 2 μ := hg.ofReal
  have hGi : Integrable (fun x => (g x : ℂ)) μ := hG.integrable one_le_two
  have hP : Integrable (fun p : α × α => (g p.1 : ℂ) * g p.2) (μ.prod μ) := hGi.mul_prod hGi
  have hn : ∀ x, ‖(g x : ℂ)‖ ^ 2 = g x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set u : α → ℂ := fun y => ∫ x, (g x : ℂ) * K x y ∂μ with hu
  have hKs (y : α) : Measurable fun x => K x y := hK.comp measurable_prodMk_right
  have hui (y : α) : Integrable (fun x => (g x : ℂ) * K x y) μ :=
    hGi.mul_bdd (c := A) (hKs y).aestronglyMeasurable (Eventually.of_forall fun x => hA x y)
  have hum : MemLp u 2 μ := by
    refine MemLp.of_bound ?_ ((∫ x, ‖(g x : ℂ)‖ ∂μ) * A) (Eventually.of_forall fun y => ?_)
    · have h : AEStronglyMeasurable (fun q : α × α => (g q.2 : ℂ) * K q.2 q.1) (μ.prod μ) :=
        (hG.aestronglyMeasurable.comp_snd).mul (hK.comp measurable_swap).aestronglyMeasurable
      exact h.integral_prod_right'
    · rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hui y).norm
        (hGi.norm.mul_const _) fun x => ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hA x y) (norm_nonneg _)
  -- first step
  have h1 : ∫ x, ∫ y, (g x : ℂ) * g y * K x y ∂μ ∂μ = ∫ y, (g y : ℂ) * u y ∂μ := by
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hu, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · exact hP.mul_bdd (c := A) hK.aestronglyMeasurable (Eventually.of_forall fun q => hA q.1 q.2)
  have h2 := norm_integral_mul_sq_le hG hum
  -- second step
  have h3 : ((∫ y, ‖u y‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ p, ((g p.1 : ℂ) * g p.2) * Mk μ K p ∂(μ.prod μ) := by
    have e1 (y : α) : ((‖u y‖ ^ 2 : ℝ) : ℂ) =
        ∫ p, ((g p.1 : ℂ) * g p.2) * (K p.1 y * conj (K p.2 y)) ∂(μ.prod μ) := by
      have e2 : conj (u y) = ∫ x, (g x : ℂ) * conj (K x y) ∂μ := by
        rw [hu, ← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp)
      rw [Complex.ofReal_pow, ← Complex.mul_conj', e2, ← integral_prod_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => by ring)
    rw [← integral_complex_ofReal]
    refine (integral_congr_ae (Eventually.of_forall e1)).trans ?_
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [integral_const_mul, Mk]
    · have hP' : Integrable (fun q : α × (α × α) => (g q.2.1 : ℂ) * g q.2.2)
          (μ.prod (μ.prod μ)) := hP.comp_snd μ
      exact hP'.mul_bdd (c := A ^ 2)
        ((measurable_mul_conj hK).comp measurable_swap).aestronglyMeasurable
        (Eventually.of_forall fun q => norm_mul_conj_le hA q.2.1 q.2.2 q.1)
  have hPm : MemLp (fun p : α × α => (g p.1 : ℂ) * g p.2) 2 (μ.prod μ) := by
    rw [memLp_two_iff_integrable_sq_norm hP.1]
    simp only [norm_mul, mul_pow]
    have := hG.integrable_norm_pow two_ne_zero
    exact this.mul_prod this
  have h4 := norm_integral_mul_sq_le hPm (memLp_Mk (μ := μ) hK hA)
  have h5 : ∫ p, ‖(g p.1 : ℂ) * g p.2‖ ^ 2 ∂(μ.prod μ) = (∫ x, g x ^ 2 ∂μ) ^ 2 := by
    simp only [norm_mul, mul_pow, hn]
    rw [integral_prod_mul (fun x => g x ^ 2) fun x => g x ^ 2, sq]
  rw [← h3, h5, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
  rw [← h1] at h2
  simp only [hn] at h2
  calc _ = (‖∫ x, ∫ y, (g x : ℂ) * g y * K x y ∂μ ∂μ‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∫ x, g x ^ 2 ∂μ) * ∫ y, ‖u y‖ ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (∫ x, g x ^ 2 ∂μ) ^ 2 * (∫ y, ‖u y‖ ^ 2 ∂μ) ^ 2 := mul_pow _ _ _
    _ ≤ (∫ x, g x ^ 2 ∂μ) ^ 2 *
        ((∫ x, g x ^ 2 ∂μ) ^ 2 * ∫ p, ‖Mk μ K p‖ ^ 2 ∂(μ.prod μ)) :=
      mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/-- The form with the kernel `Re K` for a real function in `L²`. -/
theorem abs_form_re_le (hK : Measurable (Function.uncurry K)) (hA : ∀ x y, ‖K x y‖ ≤ A)
    (hg : MemLp g 2 μ) :
    |∫ x, ∫ y, g x * g y * (K x y).re ∂μ ∂μ| ≤ ‖∫ x, ∫ y, (g x : ℂ) * g y * K x y ∂μ ∂μ‖ := by
  have hGi : Integrable (fun x => (g x : ℂ)) μ := (hg.integrable one_le_two).ofReal
  have hF : Integrable (fun p : α × α => (g p.1 : ℂ) * g p.2 * K p.1 p.2) (μ.prod μ) :=
    (hGi.mul_prod hGi).mul_bdd (c := A) hK.aestronglyMeasurable
      (Eventually.of_forall fun q => hA q.1 q.2)
  have h : ∫ x, ∫ y, g x * g y * (K x y).re ∂μ ∂μ =
      (∫ x, ∫ y, (g x : ℂ) * g y * K x y ∂μ ∂μ).re := by
    have e : ∀ p : α × α, ((g p.1 : ℂ) * g p.2 * K p.1 p.2).re = g p.1 * g p.2 * (K p.1 p.2).re :=
      fun p => by rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hFr : Integrable (fun p : α × α => g p.1 * g p.2 * (K p.1 p.2).re) (μ.prod μ) :=
      hF.re.congr (Eventually.of_forall e)
    rw [integral_integral (f := fun x y => g x * g y * (K x y).re) hFr,
      integral_integral (f := fun x y => (g x : ℂ) * g y * K x y) hF]
    have := integral_re hF
    refine Eq.trans ?_ this
    exact integral_congr_ae (Eventually.of_forall fun p => (e p).symm)
  rw [h]
  exact Complex.abs_re_le_norm _

end Abstract

/-- For `d ≥ 1` the diagonal of `B_R × B_R` has measure `0`. -/
theorem ae_ne (hd : 1 ≤ d) (R : ℝ) :
    ∀ᵐ p : Pos d × Pos d ∂((volume.restrict (BR d R)).prod (volume.restrict (BR d R))),
      p.1 ≠ p.2 := by
  have : NeZero d := ⟨by omega⟩
  have hm : MeasurableSet {p : Pos d × Pos d | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.measure_prod_null hm]
  refine Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : Pos d × Pos d | p.1 = p.2} = {x} := by
    ext y; simp [eq_comm]
  dsimp only
  rw [this]
  exact measure_singleton x

theorem ae_mem (R : ℝ) :
    ∀ᵐ p : Pos d × Pos d ∂((volume.restrict (BR d R)).prod (volume.restrict (BR d R))),
      ‖p.1‖ < R ∧ ‖p.2‖ < R := by
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_ball.prod measurableSet_ball)]
  exact Eventually.of_forall fun p hp => ⟨mem_ball_zero_iff.1 hp.1, mem_ball_zero_iff.1 hp.2⟩

end C5

open C5 in
/-- **Oscillating kernels.** Let `b` be bounded and measurable, and let the phase satisfy the
property of `IsLog.phase`: for `x ≠ x'` the function `y ↦ Ph x y - Ph x' y` is `C¹` with a non-zero
derivative at almost every `y ∈ B_R` with `b x y ≠ 0`, `b x' y ≠ 0`.  Then the quadratic form on
`L²(B_R; ℝ)` with the kernel `Re b e^{ir Ph}` tends to `0` in norm for `r → ∞`.  (`d ≥ 1` is
needed: the diagonal has to have measure `0`.) -/
theorem osc_form_small (hd : 1 ≤ d) (R : ℝ) {b : Pos d → Pos d → ℂ}
    (hb : Measurable (Function.uncurry b)) {A : ℝ} (hA : ∀ x y, ‖b x y‖ ≤ A)
    {Ph : Pos d → Pos d → ℝ} (hPh : Measurable (Function.uncurry Ph))
    (hph : ∀ x x', ‖x‖ < R → ‖x'‖ < R → x ≠ x' → ∀ᵐ y, ‖y‖ < R → b x y ≠ 0 → b x' y ≠ 0 →
      ContDiffAt ℝ 1 (fun y => Ph x y - Ph x' y) y ∧
      fderiv ℝ (fun y => Ph x y - Ph x' y) y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ g : LR d R,
      |∫ x in BR d R, ∫ y in BR d R, g x * g y *
        (b x y * cexp (I * ((r * Ph x y : ℝ) : ℂ))).re| ≤ ε * ‖g‖ ^ 2 := by
  set μ : Measure (Pos d) := volume.restrict (BR d R) with hμ
  let K : ℝ → Pos d → Pos d → ℂ := fun r x y => b x y * cexp (I * ((r * Ph x y : ℝ) : ℂ))
  have hKm (r : ℝ) : Measurable (Function.uncurry (K r)) :=
    hb.mul (by fun_prop : Measurable fun p : Pos d × Pos d =>
      cexp (I * ((r * Function.uncurry Ph p : ℝ) : ℂ)))
  have hKA (r : ℝ) (x y : Pos d) : ‖K r x y‖ ≤ A := by
    simp only [K]
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hA x y
  -- the function `M` tends to `0`
  have hlim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun r => Mk μ (K r) p) atTop (𝓝 0) := by
    filter_upwards [ae_ne hd R, ae_mem (d := d) R] with p hne hp
    let F : Pos d → ℂ := (BR d R).indicator fun y => b p.1 y * conj (b p.2 y)
    have hbm (x : Pos d) : Measurable (b x) := hb.comp measurable_prodMk_left
    have hFi : Integrable F := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact Integrable.of_bound ((hbm _).mul
        (Complex.continuous_conj.measurable.comp (hbm _))).aestronglyMeasurable (A ^ 2)
        (Eventually.of_forall fun y => norm_mul_conj_le hA _ _ y)
    have h := tendsto_integral_exp_phase hFi (Φ := fun y => Ph p.1 y - Ph p.2 y)
      ((hPh.comp measurable_prodMk_left).sub (hPh.comp measurable_prodMk_left)) ?_
    · refine h.congr fun r => ?_
      rw [Mk, hμ, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [F]
      by_cases hy : y ∈ BR d R
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        simp only [K]
        rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
        congr 2
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    · filter_upwards [hph p.1 p.2 hp.1 hp.2 hne] with y hy hFy
      have hyR : y ∈ BR d R := mem_of_indicator_ne_zero hFy
      simp only [F, indicator_of_mem hyR] at hFy
      exact hy (mem_ball_zero_iff.1 hyR) (left_ne_zero_of_mul hFy)
        fun h0 => right_ne_zero_of_mul hFy (by rw [h0, map_zero])
  have hint : Tendsto (fun r => ∫ p, ‖Mk μ (K r) p‖ ^ 2 ∂(μ.prod μ)) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.prod μ) (l := atTop)
      (F := fun (r : ℝ) p => ‖Mk μ (K r) p‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (A ^ 2 * μ.real univ) ^ 2)
      (Eventually.of_forall fun r =>
        ((stronglyMeasurable_Mk (hKm r)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_Mk_le (hKA r) p) 2)
      (integrable_const _)
      (hlim.mono fun p hp => by simpa using hp.norm.pow 2)
    simpa using h
  filter_upwards [hint.eventually_le_const (by positivity : 0 < ε ^ 4)] with r hr g
  have hg : MemLp (g : Pos d → ℝ) 2 μ := Lp.memLp g
  have hgn : ∫ x, g x ^ 2 ∂μ = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine (abs_form_re_le (hKm r) (hKA r) hg).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  refine (form_pow_four_le (hKm r) (hKA r) hg).trans ?_
  rw [hgn, mul_pow, mul_comm (ε ^ 4)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end NextOrder.OneTheorem.Upper

module

public import NextOrder.Dynamics.Hamiltonian
public import NextOrder.Defs
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# An orbit of energy 0 between any two points

Let `W ∈ C^1(ℝ^d)` with `0 < c ≤ W ≤ B` and bounded gradient, and `x ≠ y`.  Then there are `T > 0`
and a solution of `X' = 2P`, `P' = ∇W(X)` on `[0,T]` with `|P|² = W(X)`, `X(0) = x`, `X(T) = y`
(`exists_connecting_orbit`, `exists_connecting_flow`).  This replaces the theorem of Hopf and Rinow
in the proof of Corollary 9.3(c).

*Proof.*  Minimise `∫_0^T (|γ'|²/4 + W(γ)) dt` over all curves from `x` to `y` **and** all times
`T > 0`.  On `[0,1]` this is `travel W x T v = |v|²/(4T) + T ∫_0^1 W(x + ∫_0^s v) ds` for the
velocity `v ∈ L²([0,1])`.

* `exists_minimiser`: a minimising sequence has bounded `T_n`, `1/T_n`, `|v_n|`; take a weakly
  convergent subsequence.
* `euler_lagrange`: the variation of `v` with fixed ends gives `v = 2T(a + T ∫_0^s ∇W(γ))`.
* `time_variation`: the variation of `T` gives `∫ (|P|² - W(X)) = 0`.  The integrand is constant, so
  it is 0.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal

namespace NextOrder.Ex

namespace Connect


/-! ### Weak compactness -/

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {v : ℕ → H} {R : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ R) : ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ a, Tendsto (fun n => ⟪a, v (φ n)⟫_ℝ) atTop (𝓝 ⟪a, w⟫_ℝ) := by
  obtain ⟨l, -, φ, hφ, hl⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 R
    (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (v n)))
    (fun n => by simpa using hv n)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual l), φ, hφ, fun a => ?_⟩
  have h1 := ((WeakDual.continuous_eval (𝕜 := ℝ) (E := H) continuous_id a).tendsto l).comp hl
  have h2 : ⟪a, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual l)⟫_ℝ = l a := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  rw [h2]
  refine h1.congr fun n => ?_
  rw [real_inner_comm]
  rfl

/-! ### Curves with a velocity in `L²([0,1])` -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lebesgue measure on `[0,1]`. -/
noncomputable abbrev unitMeas : Measure ℝ := volume.restrict (Ioc 0 1)

/-- `L²([0,1]; E)`, the velocities. -/
noncomputable abbrev Vel (E : Type*) [NormedAddCommGroup E] := Lp E 2 unitMeas

instance : IsProbabilityMeasure unitMeas := ⟨by simp⟩

/-- `∫_0^s v(r) dr` for `0 ≤ s ≤ 1`. -/
noncomputable def prim (v : ℝ → E) (s : ℝ) : E := ∫ r in Iic s, v r ∂unitMeas

omit [FiniteDimensional ℝ E] in
theorem prim_eq (v : ℝ → E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    prim v s = ∫ r in (0 : ℝ)..s, v r := by
  rw [prim, Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le hs.1]
  congr 2
  ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs.2⟩

omit [FiniteDimensional ℝ E] in
theorem prim_zero (v : ℝ → E) : prim v 0 = 0 := by
  simp [prim_eq v (left_mem_Icc.2 zero_le_one)]

omit [FiniteDimensional ℝ E] in
theorem prim_one (v : ℝ → E) : prim v 1 = ∫ r, v r ∂unitMeas := by
  rw [prim_eq v (right_mem_Icc.2 zero_le_one), intervalIntegral.integral_of_le zero_le_one]

omit [FiniteDimensional ℝ E] in
theorem prim_eq_interval {v : ℝ → E} (hv : Integrable v unitMeas) (s : ℝ) :
    prim v s = ∫ r in (0 : ℝ)..s, v r ∂unitMeas := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hv.integrableOn hv.integrableOn]
  change _ = prim v s - prim v 0
  rw [prim_zero, sub_zero]

omit [FiniteDimensional ℝ E] in
theorem continuous_prim {v : ℝ → E} (hv : Integrable v unitMeas) : Continuous (prim v) := by
  rw [funext (prim_eq_interval hv)]
  exact intervalIntegral.continuous_primitive (fun a b => hv.intervalIntegrable) 0

omit [FiniteDimensional ℝ E] in
theorem norm_prim_le {v : ℝ → E} (hv : Integrable v unitMeas) (s : ℝ) :
    ‖prim v s‖ ≤ ∫ r, ‖v r‖ ∂unitMeas :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hv.norm (Eventually.of_forall fun _ => norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem prim_congr {v w : ℝ → E} (h : v =ᵐ[unitMeas] w) : prim v = prim w :=
  funext fun _ => integral_congr_ae (ae_restrict_of_ae h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_vel (v : Vel E) : Integrable v unitMeas :=
  (Lp.memLp v).integrable one_le_two

omit [FiniteDimensional ℝ E] in
theorem prim_add_smul (v w : Vel E) (ε s : ℝ) :
    prim ((v + ε • w : Vel E) : ℝ → E) s = prim v s + ε • prim w s := by
  have h : ((v + ε • w : Vel E) : ℝ → E) =ᵐ[unitMeas] fun r => v r + ε • w r := by
    filter_upwards [Lp.coeFn_add v (ε • w), Lp.coeFn_smul ε w] with r h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  rw [prim_congr h]
  refine (integral_add (integrable_vel v).integrableOn
    ((integrable_vel w).smul ε).integrableOn).trans ?_
  congr 1
  exact integral_smul _ _

theorem inner_prim (v : Vel E) (s : ℝ) (c : E) :
    ⟪c, prim v s⟫_ℝ = ⟪(indicatorConstLp 2 (measurableSet_Iic (a := s))
      (measure_ne_top unitMeas _) c : Vel E), v⟫_ℝ :=
  (L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ _ _ c v).symm

/-- Weak convergence of the velocities gives pointwise convergence of the curves. -/
theorem tendsto_prim {v : ℕ → Vel E} {w : Vel E}
    (h : ∀ a, Tendsto (fun n => ⟪a, v n⟫_ℝ) atTop (𝓝 ⟪a, w⟫_ℝ)) (s : ℝ) :
    Tendsto (fun n => prim (v n) s) atTop (𝓝 (prim w s)) := by
  let b := stdOrthonormalBasis ℝ E
  have h1 : Tendsto (fun n => ∑ i, ⟪b i, prim (v n) s⟫_ℝ • b i) atTop
      (𝓝 (∑ i, ⟪b i, prim w s⟫_ℝ • b i)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
    simp only [inner_prim]
    exact h _
  simpa only [b.sum_repr'] using h1

/-- `‖∫ v‖² ≤ ∫ ‖v‖²`. -/
theorem norm_prim_le_norm (v : Vel E) (s : ℝ) : ‖prim v s‖ ≤ ‖v‖ := by
  have h1 := inner_prim v s (prim v s)
  have h2 := real_inner_le_norm (indicatorConstLp 2 (measurableSet_Iic (a := s))
      (measure_ne_top unitMeas _) (prim v s) : Vel E) v
  have h3 : ‖(indicatorConstLp 2 (measurableSet_Iic (a := s))
      (measure_ne_top unitMeas _) (prim v s) : Vel E)‖ ≤ ‖prim v s‖ := by
    refine norm_indicatorConstLp_le.trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Real.rpow_le_one measureReal_nonneg measureReal_le_one (by simp)
  rw [← h1, real_inner_self_eq_norm_sq] at h2
  rcases (norm_nonneg (prim v s)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
    rw [sq] at h4
    exact le_of_mul_le_mul_left h4 h

/-! ### The functional -/

/-- `∫ (|γ'|²/4 + W(γ)) dt` for the curve `γ(t) = x + ∫_0^{t/T} v`, `0 ≤ t ≤ T`, written on
`[0,1]`. -/
noncomputable def travel (W : E → ℝ) (x : E) (T : ℝ) (v : Vel E) : ℝ :=
  ‖v‖ ^ 2 / (4 * T) + T * ∫ s, W (x + prim v s) ∂unitMeas

variable {W : E → ℝ} {c B G T : ℝ} {x D : E} {v : Vel E}

omit [FiniteDimensional ℝ E] in
theorem integrable_pot (hW : Continuous W) (h0 : ∀ x, 0 ≤ W x) (hB : ∀ x, W x ≤ B) (v : Vel E) :
    Integrable (fun s => W (x + prim v s)) unitMeas := by
  refine Integrable.of_bound (C := B) ?_ (Eventually.of_forall fun s => ?_)
  · exact (hW.comp (continuous_const.add
      (continuous_prim (integrable_vel v)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hB _

/-- The functional has a minimiser among all times `T > 0` and all curves with fixed ends. -/
theorem exists_minimiser (hW : Continuous W) (hc : 0 < c) (h1 : ∀ x, c ≤ W x)
    (h2 : ∀ x, W x ≤ B) (x : E) (hD : D ≠ 0) : ∃ T : ℝ, 0 < T ∧ ∃ v : Vel E, prim v 1 = D ∧
      ∀ T' : ℝ, 0 < T' → ∀ v' : Vel E, prim v' 1 = D → travel W x T v ≤ travel W x T' v' := by
  have h0 : ∀ x, 0 ≤ W x := fun x => hc.le.trans (h1 x)
  let S : Set ℝ := {r | ∃ (T : ℝ) (v : Vel E), 0 < T ∧ prim v 1 = D ∧ travel W x T v = r}
  have hlow : ∀ (T : ℝ) (v : Vel E), 0 < T → c * T ≤ ∫ s, T * W (x + prim v s) ∂unitMeas := by
    intro T v hT
    have := integral_mono (integrable_const (c * T))
      ((integrable_pot (x := x) hW h0 h2 v).const_mul T) (fun s => by
        change c * T ≤ T * _
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h1 _) hT.le)
    simpa using this
  have hlow' : ∀ (T : ℝ) (v : Vel E), 0 < T → ‖v‖ ^ 2 / (4 * T) + c * T ≤ travel W x T v := by
    intro T v hT
    have := hlow T v hT
    rw [integral_const_mul] at this
    exact add_le_add_right this _
  have hne : S.Nonempty := by
    refine ⟨_, 1, (memLp_const D).toLp _, one_pos, ?_, rfl⟩
    rw [prim_congr (MemLp.coeFn_toLp _), prim_one]
    simp
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨T, v, hT, -, rfl⟩
    exact le_trans (by positivity) (hlow' T v hT)
  obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hne hbd
  choose T v hT hv hF using hmem
  set F₀ := u 0
  have hle : ∀ n, ‖v n‖ ^ 2 / (4 * T n) + c * T n ≤ F₀ := fun n =>
    (hlow' _ _ (hT n)).trans ((hF n).trans_le (hu (Nat.zero_le n)))
  have hD' : 0 < ‖D‖ := norm_pos_iff.2 hD
  have hF₀ : 0 < F₀ := lt_of_lt_of_le (by have := hT 0; positivity) (hle 0)
  have hTu : ∀ n, T n ≤ F₀ / c := fun n => by
    rw [le_div_iff₀ hc, mul_comm]
    have : 0 ≤ ‖v n‖ ^ 2 / (4 * T n) := by have := hT n; positivity
    linarith [hle n]
  have hvT : ∀ n, ‖v n‖ ^ 2 ≤ F₀ * (4 * T n) := fun n => by
    have h4 : 0 < 4 * T n := by linarith [hT n]
    rw [← div_le_iff₀ h4]
    have : 0 ≤ c * T n := by have := hT n; positivity
    linarith [hle n]
  have hTl : ∀ n, ‖D‖ ^ 2 / (4 * F₀) ≤ T n := fun n => by
    rw [div_le_iff₀ (by positivity)]
    have h3 : ‖D‖ ^ 2 ≤ ‖v n‖ ^ 2 := by
      have := norm_prim_le_norm (v n) 1
      rw [hv n] at this
      gcongr
    linarith [hvT n]
  have hvb : ∀ n, ‖v n‖ ≤ √(F₀ * (4 * (F₀ / c))) := fun n => by
    refine Real.le_sqrt_of_sq_le ((hvT n).trans ?_)
    have := hTu n
    gcongr
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨w, φ, hφ, hw⟩ := exists_weak_subseq hvb
  obtain ⟨T₀, hT₀, ψ, hψ, hTψ⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (⟨hTl (φ n), hTu (φ n)⟩ : T (φ n) ∈ Icc (‖D‖ ^ 2 / (4 * F₀)) (F₀ / c)))
  have hT₀' : 0 < T₀ := lt_of_lt_of_le (by positivity) hT₀.1
  have hw' : ∀ a, Tendsto (fun n => ⟪a, v (φ (ψ n))⟫_ℝ) atTop (𝓝 ⟪a, w⟫_ℝ) := fun a =>
    (hw a).comp hψ.tendsto_atTop
  have hprim := tendsto_prim hw'
  refine ⟨T₀, hT₀', w, ?_, ?_⟩
  · refine tendsto_nhds_unique (hprim 1) ?_
    simp only [hv]
    exact tendsto_const_nhds
  · suffices h : travel W x T₀ w ≤ sInf S by
      intro T' hT' v' hv'
      exact h.trans (csInf_le hbd ⟨T', v', hT', hv', rfl⟩)
    have hpot : Tendsto (fun n => ∫ s, W (x + prim (v (φ (ψ n))) s) ∂unitMeas) atTop
        (𝓝 (∫ s, W (x + prim w s) ∂unitMeas)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (integrable_pot hW h0 h2 _).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h2 _
      · exact ((hW.tendsto _).comp ((hprim s).const_add x))
    have hlhs : Tendsto (fun n => (2 * ⟪w, v (φ (ψ n))⟫_ℝ - ‖w‖ ^ 2) / (4 * T (φ (ψ n))) +
        T (φ (ψ n)) * ∫ s, W (x + prim (v (φ (ψ n))) s) ∂unitMeas) atTop
        (𝓝 (travel W x T₀ w)) := by
      have e : travel W x T₀ w = (2 * ⟪w, w⟫_ℝ - ‖w‖ ^ 2) / (4 * T₀) +
          T₀ * ∫ s, W (x + prim w s) ∂unitMeas := by
        rw [travel, real_inner_self_eq_norm_sq]; ring
      rw [e]
      exact ((((hw' w).const_mul 2).sub_const _).div (hTψ.const_mul 4) (by positivity)).add
        (hTψ.mul hpot)
    have hrhs : Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 (sInf S)) :=
      hlim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    refine le_of_tendsto_of_tendsto' hlhs hrhs fun n => ?_
    rw [← hF, travel]
    refine add_le_add_left ?_ _
    have hTn := hT (φ (ψ n))
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have := norm_sub_sq_real w (v (φ (ψ n)))
    have h3 := sq_nonneg ‖w - v (φ (ψ n))‖
    linarith

/-! ### The equation of the minimiser -/

/-- Integration by parts, by Fubini's theorem on the triangle. -/
theorem integral_inner_prim {f w : ℝ → E} (hf : Integrable f unitMeas)
    (hw : Integrable w unitMeas) (h0 : prim w 1 = 0) :
    ∫ s, ⟪f s, prim w s⟫_ℝ ∂unitMeas = -∫ r, ⟪prim f r, w r⟫_ℝ ∂unitMeas := by
  let K : ℝ → ℝ → ℝ := fun s r => {p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p => ⟪f p.1, w p.2⟫_ℝ) (s, r)
  have hK : Integrable (Function.uncurry K) (unitMeas.prod unitMeas) := by
    have h1 : Integrable (fun p : ℝ × ℝ => ⟪f p.1, w p.2⟫_ℝ) (unitMeas.prod unitMeas) :=
      hf.op_fst_snd (op := fun a b => ⟪a, b⟫_ℝ) (by fun_prop)
        ⟨1, fun a b => by rw [one_mul]; exact norm_inner_le_norm a b⟩ hw
    exact h1.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hl : ∀ s, ⟪f s, prim w s⟫_ℝ = -∫ r, K s r ∂unitMeas := fun s => by
    have h1 := integral_add_compl (measurableSet_Iic (a := s)) hw
    rw [← prim_one, h0, compl_Iic] at h1
    rw [prim, eq_neg_of_add_eq_zero_left h1, inner_neg_right, ← integral_inner hw.integrableOn,
      ← integral_indicator measurableSet_Ioi]
    rfl
  have hr : ∀ r, ⟪prim f r, w r⟫_ℝ = ∫ s, K s r ∂unitMeas := fun r => by
    rw [prim, integral_Iic_eq_integral_Iio, real_inner_comm, ← integral_inner hf.integrableOn,
      ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases h : s < r <;> simp [K, h, real_inner_comm]
  simp_rw [hl, hr]
  rw [integral_neg, integral_integral_swap hK]

theorem hasGradientAt_of_contDiff (hW : ContDiff ℝ 1 W) (x : E) : HasGradientAt W (gradient W x) x :=
  ((hW.differentiable one_ne_zero) x).hasGradientAt

theorem continuous_grad (hW : ContDiff ℝ 1 W) : Continuous (gradient W) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hW.continuous_fderiv one_ne_zero)

omit [FiniteDimensional ℝ E] in
theorem continuous_curve (x : E) (v : Vel E) : Continuous fun s => x + prim v s :=
  continuous_const.add (continuous_prim (integrable_vel v))

/-- The first variation in the direction `w`. -/
theorem first_variation (hW : ContDiff ℝ 1 W) (h0 : ∀ x, 0 ≤ W x) (hB : ∀ x, W x ≤ B)
    (hG : ∀ x, ‖gradient W x‖ ≤ G) (hT : 0 < T) (w : Vel E)
    (hmin : ∀ ε : ℝ, travel W x T v ≤ travel W x T (v + ε • w)) :
    ⟪v, w⟫_ℝ / (2 * T) + T * ∫ s, ⟪gradient W (x + prim v s), prim w s⟫_ℝ ∂unitMeas = 0 := by
  have hp : Continuous (prim w) := continuous_prim (integrable_vel w)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitMeas) (𝕜 := ℝ)
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun _ => G * ∫ r, ‖w r‖ ∂unitMeas)
    (F := fun ε s => W (x + prim v s + ε • prim w s))
    (F' := fun ε s => ⟪gradient W (x + prim v s + ε • prim w s), prim w s⟫_ℝ) univ_mem
    (Eventually.of_forall fun ε => (hW.continuous.comp
      ((continuous_curve x v).add (hp.const_smul ε))).aestronglyMeasurable)
    (by simpa using integrable_pot hW.continuous h0 hB v)
    (((continuous_grad hW).comp
      ((continuous_curve x v).add (hp.const_smul 0))).inner hp).aestronglyMeasurable
    (Eventually.of_forall fun s ε _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hG _) (norm_prim_le (integrable_vel w) s) (norm_nonneg _)
        ((norm_nonneg _).trans (hG 0)))) (integrable_const _)
    (Eventually.of_forall fun s ε _ => by
      have h2 : HasDerivAt (fun ε : ℝ => x + prim v s + ε • prim w s) (prim w s) ε := by
        simpa using ((hasDerivAt_id ε).smul_const (prim w s)).const_add (x + prim v s)
      exact (hasGradientAt_of_contDiff hW _).hasFDerivAt.comp_hasDerivAt ε h2)).2
  have h2 : HasDerivAt (fun ε : ℝ => v + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h4 := (h2.norm_sq.div_const (4 * T)).add (h1.const_mul T)
  have h3 := h4.congr_of_eventuallyEq (f₁ := fun ε : ℝ => travel W x T (v + ε • w))
    (Eventually.of_forall fun ε => by
      simp only [travel, prim_add_smul, add_assoc]
      rfl)
  have h5 : IsLocalMin (fun ε : ℝ => travel W x T (v + ε • w)) 0 :=
    Eventually.of_forall fun ε => by simpa using hmin ε
  have h6 := h5.hasDerivAt_eq_zero h3
  simp only [zero_smul, add_zero] at h6
  rw [← h6]
  congr 1
  field_simp
  ring

/-- The velocity of a minimiser is a continuous function: `v = 2T(a + T ∫_0^s ∇W(γ))`. -/
theorem euler_lagrange (hW : ContDiff ℝ 1 W) (h0 : ∀ x, 0 ≤ W x) (hB : ∀ x, W x ≤ B)
    (hG : ∀ x, ‖gradient W x‖ ≤ G) (hT : 0 < T)
    (hmin : ∀ w : Vel E, prim w 1 = 0 → travel W x T v ≤ travel W x T (v + w)) :
    ∃ a : E, v =ᵐ[unitMeas]
      fun s => (2 * T) • (a + T • prim (fun r => gradient W (x + prim v r)) s) := by
  set f : ℝ → E := fun r => gradient W (x + prim v r)
  have hfc : Continuous f := (continuous_grad hW).comp (continuous_curve x v)
  have hf : Integrable f unitMeas :=
    Integrable.of_bound hfc.aestronglyMeasurable (C := G) (Eventually.of_forall fun s => hG _)
  have hP : MemLp (prim f) 2 unitMeas :=
    MemLp.of_bound (continuous_prim hf).aestronglyMeasurable _
      (Eventually.of_forall fun s => norm_prim_le hf s)
  let P : Vel E := hP.toLp _
  have hEL : ∀ w : Vel E, prim w 1 = 0 → ⟪(2 * T)⁻¹ • v - T • P, w⟫_ℝ = 0 := fun w hw => by
    have h1 := first_variation hW h0 hB hG hT w (fun ε => hmin (ε • w) (by
      have := prim_add_smul (0 : Vel E) w ε 1
      rw [zero_add, hw, smul_zero, add_zero] at this
      rw [this, prim_congr (Lp.coeFn_zero _ _ _)]
      simp [prim]))
    rw [integral_inner_prim hf (integrable_vel w) hw] at h1
    have h2 : ⟪P, w⟫_ℝ = ∫ r, ⟪prim f r, w r⟫_ℝ ∂unitMeas := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hP.coeFn_toLp] with r hr
      rw [hr]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h2, ← h1]
    ring
  set u : Vel E := (2 * T)⁻¹ • v - T • P
  let a : E := prim u 1
  let C : Vel E := (memLp_const a).toLp _
  have hC : (C : ℝ → E) =ᵐ[unitMeas] fun _ => a := MemLp.coeFn_toLp _
  have hw : prim (u - C : Vel E) 1 = 0 := by
    have h1 := prim_add_smul u C (-1) 1
    rw [neg_one_smul, ← sub_eq_add_neg] at h1
    rw [h1, prim_congr hC, prim_one (fun _ => a)]
    simp [a]
  have hCw : ⟪C, u - C⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : ∫ r, ⟪C r, (u - C : Vel E) r⟫_ℝ ∂unitMeas
        = ∫ r, ⟪a, (u - C : Vel E) r⟫_ℝ ∂unitMeas := by
      refine integral_congr_ae ?_
      filter_upwards [hC] with r hr
      rw [hr]
    rw [h1, integral_inner (integrable_vel _), ← prim_one, hw, inner_zero_right]
  have huC : u = C := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 1 [inner_sub_left]
    rw [hEL _ hw, hCw, sub_zero]
  refine ⟨a, ?_⟩
  have hv : v = (2 * T) • (C + T • P) := by
    rw [← huC, sub_add_cancel, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  nth_rw 1 [hv]
  filter_upwards [Lp.coeFn_smul (2 * T) (C + T • P), Lp.coeFn_add C (T • P), Lp.coeFn_smul T P, hC,
    hP.coeFn_toLp] with r h1 h2 h3 h4 h5
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]

omit [FiniteDimensional ℝ E] in
/-- The first variation in the time `T`. -/
theorem time_variation (hT : 0 < T) (hmin : ∀ T', 0 < T' → travel W x T v ≤ travel W x T' v) :
    ‖v‖ ^ 2 / (4 * T ^ 2) = ∫ s, W (x + prim v s) ∂unitMeas := by
  have h1 : HasDerivAt (fun T => travel W x T v)
      (‖v‖ ^ 2 / 4 * (-(T ^ 2)⁻¹) + 1 * ∫ s, W (x + prim v s) ∂unitMeas) T := by
    have := ((hasDerivAt_inv hT.ne').const_mul (‖v‖ ^ 2 / 4)).add
      ((hasDerivAt_id T).mul_const (∫ s, W (x + prim v s) ∂unitMeas))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [travel, Pi.add_apply, id]
    congr 1
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have h2 : IsLocalMin (fun T => travel W x T v) T := by
    filter_upwards [lt_mem_nhds hT] with r hr using hmin r hr
  have h3 := h2.hasDerivAt_eq_zero h1
  rw [div_mul_eq_div_div, div_eq_mul_inv]
  linarith

/-- An orbit of energy 0 of `|p|² - W(x)` between any two points, for `W ∈ C¹` with
`0 < c ≤ W ≤ B` and bounded gradient. -/
theorem exists_orbit (hW : ContDiff ℝ 1 W) (hc : 0 < c) (h1 : ∀ x, c ≤ W x) (h2 : ∀ x, W x ≤ B)
    (h3 : ∀ x, ‖gradient W x‖ ≤ G) {x y : E} (hxy : x ≠ y) : ∃ T : ℝ, 0 < T ∧ ∃ X P : ℝ → E,
      (∀ t ∈ Icc 0 T, HasDerivAt X ((2 : ℝ) • P t) t ∧ HasDerivAt P (gradient W (X t)) t) ∧
      ‖P 0‖ ^ 2 = W (X 0) ∧ X 0 = x ∧ X T = y := by
  have h0 : ∀ x, 0 ≤ W x := fun x => hc.le.trans (h1 x)
  obtain ⟨T, hT, v, hv, hmin⟩ := exists_minimiser hW.continuous hc h1 h2 x
    (sub_ne_zero.2 hxy.symm)
  obtain ⟨a, ha⟩ := euler_lagrange hW h0 h2 h3 hT (v := v) (x := x) fun w hw => hmin T hT _ (by
    have := prim_add_smul v w 1 1
    rwa [one_smul, hw, smul_zero, add_zero, hv] at this)
  have hE := time_variation hT fun T' hT' => hmin T' hT' v hv
  set f : ℝ → E := fun r => gradient W (x + prim v r) with hfdef
  have hfc : Continuous f := (continuous_grad hW).comp (continuous_curve x v)
  let p : ℝ → E := fun s => a + T • ∫ r in (0 : ℝ)..s, f r
  let q : ℝ → E := fun s => x + ∫ r in (0 : ℝ)..s, (2 * T) • p r
  have hp : ∀ s, HasDerivAt p (T • f s) s := fun s =>
    ((hfc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_smul T).const_add a
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun s => (hp s).continuousAt
  have hq : ∀ s, HasDerivAt q ((2 * T) • p s) s := fun s =>
    ((hpc.const_smul (2 * T)).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun s => (hq s).continuousAt
  have hvp : ∀ s ∈ Icc (0 : ℝ) 1, (2 * T) • (a + T • prim f s) = (2 * T) • p s := fun s hs => by
    rw [prim_eq f hs]
  have hqv : ∀ s ∈ Icc (0 : ℝ) 1, x + prim v s = q s := fun s hs => by
    rw [prim_congr ha, prim_eq _ hs]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => hvp r ?_
    rw [uIcc_of_le hs.1] at hr
    exact ⟨hr.1, hr.2.trans hs.2⟩
  have hfq : ∀ s ∈ Icc (0 : ℝ) 1, f s = gradient W (q s) := fun s hs => by
    rw [← hqv s hs]
  -- conservation of energy
  have hcons : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ^ 2 - W (q s) = ‖p 0‖ ^ 2 - W (q 0) := by
    refine constant_of_has_deriv_right_zero
      ((hpc.norm.pow 2).sub (hW.continuous.comp hqc)).continuousOn fun s hs => ?_
    have e1 := (hp s).norm_sq.sub
      ((hasGradientAt_of_contDiff hW (q s)).hasFDerivAt.comp_hasDerivAt s (hq s))
    refine (e1.congr_deriv ?_).hasDerivWithinAt
    rw [hfq s ⟨hs.1, hs.2.le⟩, InnerProductSpace.toDual_apply_apply, inner_smul_right,
      inner_smul_right, real_inner_comm]
    ring
  have hmem : ∀ᵐ s ∂unitMeas, s ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using ⟨hs.1.le, hs.2⟩
  have hkin : ‖v‖ ^ 2 = 4 * T ^ 2 * ∫ s, ‖p s‖ ^ 2 ∂unitMeas := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ha, hmem] with s hs hs'
    rw [hs, hvp s hs', real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hzero : ‖p 0‖ ^ 2 - W (q 0) = 0 := by
    have e1 : ∫ s, ‖p s‖ ^ 2 ∂unitMeas
        = ∫ s, (W (x + prim v s) + (‖p 0‖ ^ 2 - W (q 0))) ∂unitMeas := by
      refine integral_congr_ae ?_
      filter_upwards [hmem] with s hs
      rw [hqv s hs, ← hcons s hs]; ring
    rw [integral_add (integrable_pot hW.continuous h0 h2 v) (integrable_const _), ← hE, hkin,
      integral_const, probReal_univ, one_smul] at e1
    have hT2 : 4 * T ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hT2] at e1
    linarith
  have hdiv : ∀ t, HasDerivAt (fun t : ℝ => t / T) T⁻¹ t := fun t => by
    simpa using (hasDerivAt_id t).div_const T
  refine ⟨T, hT, fun t => q (t / T), fun t => p (t / T), fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ((hq (t / T)).scomp t (hdiv t)).congr_deriv ?_
    rw [smul_smul]
    congr 1
    field_simp
  · have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
    refine ((hp (t / T)).scomp t (hdiv t)).congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul, hfq _ hs]
  · simp only [zero_div]; linarith
  · simp [q]
  · simp only [div_self hT.ne']
    rw [← hqv 1 (right_mem_Icc.2 zero_le_one), hv]
    abel

end Curves

end Connect

/-! ### The statements for the phase space -/

open Kinetic (Pos)

variable {d : ℕ}

/-- X16.  Between any two points there is an orbit of energy 0 of `H(x,p) = |p|² - W(x)`. -/
theorem exists_connecting_orbit {W : Pos d → ℝ} (hW : ContDiff ℝ 2 W) {c B G : ℝ} (hc : 0 < c)
    (h1 : ∀ x, c ≤ W x) (h2 : ∀ x, W x ≤ B) (h3 : ∀ x, ‖gradient W x‖ ≤ G) {x y : Pos d}
    (hxy : x ≠ y) : ∃ T > 0, ∃ γ : ℝ → Phase d,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (hamField W (γ t)) (Icc 0 T) t) ∧ γ 0 ∈ shell W ∧
      (γ 0).1 = x ∧ (γ T).1 = y := by
  obtain ⟨T, hT, X, P, hXP, hE, hx, hy⟩ :=
    Connect.exists_orbit (hW.of_le one_le_two) hc h1 h2 h3 hxy
  exact ⟨T, hT, fun t => (X t, P t), fun t ht =>
    ((hXP t ht).1.prodMk (hXP t ht).2).hasDerivWithinAt, hE, hx, hy⟩

/-- X16 for the flow: any two points are connected by an orbit of `flow W` on `Σ = {H = 0}`. -/
theorem exists_connecting_flow {W : Pos d → ℝ} (hW : IsPotential W) {c G : ℝ} (hc : 0 < c)
    (h1 : ∀ x, c ≤ W x) (h3 : ∀ x, ‖gradient W x‖ ≤ G) {x y : Pos d} (hxy : x ≠ y) :
    ∃ T > 0, ∃ z ∈ shell W, z.1 = x ∧ (flow W T z).1 = y := by
  obtain ⟨B, h2⟩ := hW.bdd
  have hW' : Dyn.IsPotential W := ⟨hW.smooth, hW.pos, hW.bdd⟩
  obtain ⟨T, hT, γ, hγ, hE, hx, hy⟩ := exists_connecting_orbit
    (hW'.contDiffNat 2) hc h1 h2 h3 hxy
  refine ⟨T, hT, γ 0, hE, hx, ?_⟩
  have hfl : ∀ t, HasDerivAt (fun t => flow W t (γ 0)) (hamField W (flow W t (γ 0))) t :=
    fun t => hW'.isGlobalFlow.hasDerivAt t (γ 0)
  have hfc : Continuous fun t => flow W t (γ 0) :=
    continuous_iff_continuousAt.2 fun t => (hfl t).continuousAt
  have hγc : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hγc).isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := (isCompact_Icc.image (s := Icc 0 T) hfc).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (hamField W) (Metric.closedBall 0 (max R R')) :=
    hW'.contDiff_field_one.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => hamField W)
    (s := fun _ => Metric.closedBall 0 (max R R')) (K := K) (fun _ _ => hK) hfc.continuousOn
    (fun t _ => (hfl t).hasDerivWithinAt)
    (fun t ht => Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hR' (mem_image_of_mem _ (Ico_subset_Icc_self ht)))) hγc
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Metric.closedBall_subset_closedBall (le_max_left _ _)
      (hR (mem_image_of_mem _ (Ico_subset_Icc_self ht)))) (hW'.isGlobalFlow.zero _)
    (right_mem_Icc.2 hT.le)
  exact (congrArg Prod.fst this).trans hy

end NextOrder.Ex

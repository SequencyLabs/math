import Results.Wall.SmoothStep.Adjoint
import Results.Wall.TestFns

/-! The test functions of Section 13.2, rescaled to the ball of radius `h`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.SS

/-- `h^{-3/2} g(x/h)`. -/
def sc (h : ℝ) (g : E3 → ℂ) (x : E3) : ℂ := ((Real.sqrt (h ^ 3))⁻¹ : ℝ) * g (h⁻¹ • x)

/-- Change of variables `x = h t`. -/
theorem int_inv_smul {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] {h : ℝ} (h0 : 0 < h)
    (f : E3 → β) : ∫ x, f (h⁻¹ • x) = (h ^ 3) • ∫ x, f x := by
  rw [Measure.integral_comp_inv_smul]
  have : Module.finrank ℝ E3 = 3 := by simp
  rw [this, abs_of_pos (by positivity)]

/-- The normalising constants of `sc`. -/
theorem sc_const {h : ℝ} (h0 : 0 < h) :
    (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ)
      * ((h ^ 3 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

/-- Rescaling keeps `L²`. -/
theorem memLp_inv_smul {h : ℝ} (h0 : 0 < h) {g : E3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun x => g (h⁻¹ • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => g (h⁻¹ • x)) volume :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero h0.ne'))
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  exact Integrable.comp_smul (sq_int hg) (inv_ne_zero h0.ne')

/-- `sc h g` is in `L²`. -/
theorem memLp_sc {h : ℝ} (h0 : 0 < h) {g : E3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (sc h g) 2 volume :=
  (memLp_inv_smul h0 hg).const_mul _

/-- `sc` preserves the `L²` norm. -/
theorem sq_sc {h : ℝ} (h0 : 0 < h) (g : E3 → ℂ) : ∫ x, ‖sc h g x‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have e : ∀ x, ‖sc h g x‖ ^ 2 = (h ^ 3)⁻¹ * ‖g (h⁻¹ • x)‖ ^ 2 := by
    intro x
    rw [sc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
  simp only [e]
  rw [integral_const_mul, int_inv_smul h0 (fun x => ‖g x‖ ^ 2), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The normalised indicator of the ball of radius `h`, as a function. -/
def bb (h : ℝ) : E3 → ℂ :=
  (Metric.ball (0 : E3) h).indicator
    fun _ => (((Real.sqrt (volume.real (Metric.ball (0 : E3) h)))⁻¹ : ℝ) : ℂ)

/-- A ball has positive volume. -/
theorem ballvol_pos {h : ℝ} (h0 : 0 < h) : 0 < volume.real (Metric.ball (0 : E3) h) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 h0).ne'
    (Metric.isBounded_ball (x := (0 : E3)) (r := h)).measure_lt_top.ne

/-- The normalised indicator of a ball is in `L²`. -/
theorem memLp_bb (h : ℝ) : MemLp (bb h) 2 volume :=
  memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet _
    (Or.inr (Metric.isBounded_ball (x := (0 : E3)) (r := h)).measure_lt_top.ne)

/-- The normalised indicator is real. -/
theorem conj_bb (h : ℝ) (x : E3) : conj (bb h x) = bb h x := by
  unfold bb
  by_cases hx : x ∈ Metric.ball (0 : E3) h
  · rw [Set.indicator_of_mem hx, Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hx, map_zero]

/-- The normalised indicator is real, as a function. -/
theorem conj_bb_fun (h : ℝ) : (fun x => conj (bb h x)) = bb h := funext (conj_bb h)

/-- The normalised indicator has `∫ b² = 1`. -/
theorem int_bb {h : ℝ} (h0 : 0 < h) : ∫ x, bb h x * bb h x = 1 := by
  have e : (fun x => bb h x * bb h x) = (Metric.ball (0 : E3) h).indicator
      (fun _ => (((volume.real (Metric.ball (0 : E3) h))⁻¹ : ℝ) : ℂ)) := by
    funext x
    unfold bb
    by_cases hx : x ∈ Metric.ball (0 : E3) h
    · simp only [Set.indicator_of_mem hx]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (ballvol_pos h0).le]
    · simp [Set.indicator_of_notMem hx]
  rw [e, integral_indicator_const _ Metric.isOpen_ball.measurableSet, Complex.real_smul,
    ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ballvol_pos h0).ne', Complex.ofReal_one]

/-- The normalised indicator has norm 1. -/
theorem sq_bb {h : ℝ} (h0 : 0 < h) : ∫ x, ‖bb h x‖ ^ 2 = 1 := by
  have e : ∀ x, ((‖bb h x‖ ^ 2 : ℝ) : ℂ) = bb h x * bb h x := by
    intro x
    push_cast
    rw [← Complex.conj_mul', conj_bb]
  have h1 : ((∫ x, ‖bb h x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp only [e]
    exact int_bb h0
  exact_mod_cast h1

/-- The normalised indicator is a nonzero constant on the ball. -/
theorem bb_mem {h : ℝ} (h0 : 0 < h) : ∃ b : ℂ, b ≠ 0 ∧ ∀ x, ‖x‖ < h → bb h x = b := by
  refine ⟨_, ?_, fun x hx => Set.indicator_of_mem (by simpa using hx) _⟩
  rw [Ne, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero (ballvol_pos h0).le]
  exact (ballvol_pos h0).ne'

/-- The normalised indicator vanishes outside the ball. -/
theorem bb_ne {h : ℝ} {x : E3} (hx : bb h x ≠ 0) : ‖x‖ < h := by
  simpa using Set.mem_of_indicator_ne_zero hx

/-! ### Polynomials -/

/-- A criterion for `IsPoly`. -/
theorem isPoly_of {d : ℕ} {p q : MvPolynomial (Fin 3) ℂ} (h : p.totalDegree < d)
    (hq : q.totalDegree ≤ p.totalDegree) (F : E3 → ℂ)
    (hF : ∀ x : E3, F x = q.eval fun i => (x i : ℂ)) : IsPoly d F :=
  ⟨q, lt_of_le_of_lt hq h, hF⟩

/-- Polynomials are smooth. -/
theorem isPoly_cont {d : ℕ} {F : E3 → ℂ} (hF : IsPoly d F) : ContDiff ℝ ∞ F := by
  obtain ⟨p, -, hp⟩ := hF
  have e : F = fun x : E3 => p.eval fun i => (x i : ℂ) := funext hp
  rw [e]
  clear e hp
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

/-- Rescaled polynomials are polynomials. -/
theorem isPoly_smul {d : ℕ} {F : E3 → ℂ} (hF : IsPoly d F) (c : ℝ) :
    IsPoly d fun x => F (c • x) := by
  obtain ⟨p, h1, hp⟩ := hF
  set q : MvPolynomial (Fin 3) ℂ := ∑ s ∈ p.support,
    MvPolynomial.monomial s (p.coeff s * ∏ i ∈ s.support, (c : ℂ) ^ (s i)) with hq
  refine isPoly_of h1 (q := q) ?_ _ fun x => ?_
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)
  · rw [hp]
    conv_lhs => rw [p.as_sum]
    rw [hq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_assoc]
    congr 1
    unfold Finsupp.prod
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow]
    simp

/-- The classical derivative of a polynomial is a polynomial. -/
theorem isPoly_fderiv {d : ℕ} {F : E3 → ℂ} (hF : IsPoly d F) (a : Fin 3) :
    IsPoly d fun x => fderiv ℝ F x (EuclideanSpace.single a 1) := by
  obtain ⟨p, h1, hp⟩ := hF
  have e : F = fun x : E3 => p.eval fun i => (x i : ℂ) := funext hp
  refine isPoly_of h1 (q := MvPolynomial.pderiv a p) ?_ _ fun x => ?_
  · conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    rw [MvPolynomial.pderiv_monomial]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans
      (le_trans ?_ (MvPolynomial.le_totalDegree hs))
    exact Finsupp.sum_le_sum_index (tsub_le_self) (fun _ _ => monotone_id) fun _ _ => rfl
  · rw [e]
    set v : E3 := EuclideanSpace.single a 1 with hv
    have hc : ∀ (i : Fin 3) (t : ℝ), ((x + t • v) i : ℂ) = (x i : ℂ) + (t : ℂ) * (v i : ℂ) := by
      intro i t
      simp
    have line : ∀ p : MvPolynomial (Fin 3) ℂ,
        HasDerivAt (fun t : ℝ => p.eval fun i => ((x + t • v) i : ℂ))
          ((MvPolynomial.pderiv a p).eval fun i => (x i : ℂ)) 0 := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C b => simpa using hasDerivAt_const (0 : ℝ) b
      | add p q hp hq =>
        simp only [map_add]
        exact hp.add hq
      | mul_X p i hp =>
        have hX : HasDerivAt (fun t : ℝ => ((x + t • v) i : ℂ)) (v i : ℂ) 0 := by
          simp only [hc]
          have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v i : ℂ)).const_add (x i : ℂ)
          simpa using h1
        have h := hp.mul hX
        simp only [map_mul, MvPolynomial.eval_X]
        refine h.congr_deriv ?_
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
        have e0 : x + (0 : ℝ) • v = x := by simp
        rw [e0]
        congr 2
        rw [MvPolynomial.pderiv_X, hv]
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
    have hd : DifferentiableAt ℝ (fun x : E3 => p.eval fun i => (x i : ℂ)) x := by
      have e : F = fun x : E3 => p.eval fun i => (x i : ℂ) := funext hp
      have := isPoly_cont (d := d) (F := F) ⟨p, h1, hp⟩
      rw [e] at this
      exact this.differentiable (by simp) x
    have h2 : HasDerivAt (fun t : ℝ => p.eval fun i => ((x + t • v) i : ℂ))
        (fderiv ℝ (fun x : E3 => p.eval fun i => (x i : ℂ)) x v) 0 := by
      have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have e0 : x + (0 : ℝ) • v = x := by simp
      have hd' : HasFDerivAt (fun x : E3 => p.eval fun i => (x i : ℂ))
          (fderiv ℝ (fun x : E3 => p.eval fun i => (x i : ℂ)) x) (x + (0 : ℝ) • v) := by
        rw [e0]
        exact hd.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) l
    exact h2.unique (line p)

/-! ### The data of `exists_testFns`, rescaled -/

/-- The orthonormal polynomials on the ball of radius `h`. -/
def eh (h : ℝ) (g : E3 → ℂ) : E3 → ℂ := (Metric.ball (0 : E3) h).indicator (sc h g)

/-- A truncated rescaled polynomial is in `L²`. -/
theorem memLp_eh {h : ℝ} (h0 : 0 < h) {d : ℕ} {g : E3 → ℂ} (hg : IsPoly d g) :
    MemLp (eh h g) 2 volume := by
  have hc : Continuous (sc h g) :=
    continuous_const.mul ((isPoly_cont hg).continuous.comp (continuous_const_smul _))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) h).exists_bound_of_continuousOn hc.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) h)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Metric.isBounded_ball (x := (0 : E3)) (r := h)).measure_lt_top⟩
  refine (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 ?_
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  exact hC x (Metric.ball_subset_closedBall hx)

/-- Scaling between the unit ball and the ball of radius `h`. -/
theorem smul_mem_ball {h : ℝ} (h0 : 0 < h) (x : E3) :
    h⁻¹ • x ∈ Metric.ball (0 : E3) 1 ↔ x ∈ Metric.ball (0 : E3) h := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul, norm_inv,
    Real.norm_of_nonneg h0.le, inv_mul_lt_iff₀ h0, mul_one]

/-- `∫ conj (eh e) F = h^{3/2} ∫_{B_1} conj e F(h t)`. -/
theorem int_eh {h : ℝ} (h0 : 0 < h) (g F : E3 → ℂ) :
    ∫ y, conj (eh h g y) * F y = (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) * ((h ^ 3 : ℝ) : ℂ)
      * ∫ t in Metric.ball (0 : E3) 1, conj (g t) * F (h • t) := by
  set u : E3 → ℂ := (Metric.ball (0 : E3) 1).indicator fun t => conj (g t) * F (h • t) with hu
  have e : (fun y => conj (eh h g y) * F y)
      = fun y => (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) * u (h⁻¹ • y) := by
    funext y
    unfold eh
    by_cases hy : y ∈ Metric.ball (0 : E3) h
    · rw [Set.indicator_of_mem hy, hu, Set.indicator_of_mem ((smul_mem_ball h0 y).2 hy), sc,
        map_mul, Complex.conj_ofReal, smul_inv_smul₀ h0.ne']
      ring
    · rw [Set.indicator_of_notMem hy, hu,
        Set.indicator_of_notMem (mt (smul_mem_ball h0 y).1 hy), map_zero, zero_mul, mul_zero]
  rw [e, integral_const_mul, int_inv_smul h0 u, Complex.real_smul, hu,
    integral_indicator Metric.isOpen_ball.measurableSet, mul_assoc]

/-- Expansion of a polynomial in the rescaled basis. -/
theorem eh_expand {d K : ℕ} {e : Fin K → E3 → ℂ}
    (hexp : ∀ F, IsPoly d F → ∀ x,
      F x = ∑ β, (∫ y in Metric.ball (0 : E3) 1, conj (e β y) * F y) * e β x)
    {h : ℝ} (h0 : 0 < h) {F : E3 → ℂ} (hF : IsPoly d F) {x : E3} (hx : ‖x‖ < h) :
    F x = ∑ β, (∫ y, conj (eh h (e β) y) * F y) * eh h (e β) x := by
  have h1 := hexp _ (isPoly_smul hF h) (h⁻¹ • x)
  rw [smul_inv_smul₀ h0.ne'] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [int_eh h0]
  have hxb : x ∈ Metric.ball (0 : E3) h := by simpa using hx
  rw [eh, Set.indicator_of_mem hxb, sc]
  linear_combination -(∫ y in Metric.ball (0 : E3) 1, conj (e β y) * F (h • y))
    * e β (h⁻¹ • x) * sc_const h0

/-- A rescaled test function lives in `|x| < h`. -/
theorem sc_ne {h : ℝ} (h0 : 0 < h) {g : E3 → ℂ} (hg : tsupport g ⊆ Metric.ball 0 1 \ {0})
    {x : E3} (hx : sc h g x ≠ 0) : ‖x‖ < h := by
  have h1 : g (h⁻¹ • x) ≠ 0 := fun h2 => hx (by rw [sc, h2, mul_zero])
  have h2 := (hg (subset_tsupport _ h1)).1
  rw [smul_mem_ball h0] at h2
  simpa using h2

/-- A function supported in the unit ball has compact support. -/
theorem compact_of_supp {g : E3 → ℂ} (hg : tsupport g ⊆ Metric.ball 0 1 \ {0}) :
    HasCompactSupport g :=
  (isCompact_closedBall (0 : E3) 1).of_isClosed_subset (isClosed_tsupport _)
    (hg.trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall))

/-- `g(x) / |x|` is continuous if `g` vanishes near 0. -/
theorem cont_mul_cou {g : E3 → ℂ} (hg : Continuous g) (h0 : (0 : E3) ∉ tsupport g) :
    Continuous fun x => g x * (cou x : ℂ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have : (fun x => g x * (cou x : ℂ)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds h0] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact (continuousAt_congr this).2 continuousAt_const
  · refine hg.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    exact continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hx)

/-- `g(x) / |x|` is in `L²` if `g` vanishes near 0. -/
theorem memLp_cou {g : E3 → ℂ} (hg : Continuous g) (hs : tsupport g ⊆ Metric.ball 0 1 \ {0}) :
    MemLp (fun x => g x * (cou x : ℂ)) 2 volume :=
  (cont_mul_cou hg fun h => (hs h).2 rfl).memLp_of_hasCompactSupport
    ((compact_of_supp hs).mul_right)

/-- The scaling of `g(x) / |x|`. -/
theorem sc_mul_cou {h : ℝ} (h0 : 0 < h) (g : E3 → ℂ) (x : E3) :
    sc h g x * (cou x : ℂ) = ((h⁻¹ : ℝ) : ℂ) * sc h (fun t => g t * (cou t : ℂ)) x := by
  have e : cou (h⁻¹ • x) = h * cou x := by
    unfold cou
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, one_div, one_div, mul_inv, inv_inv]
  simp only [sc]
  rw [e]
  have : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  push_cast
  field_simp

/-- The norm of the rescaled `g(x) / |x|`. -/
theorem sq_sc_cou {h : ℝ} (h0 : 0 < h) (g : E3 → ℂ) :
    ∫ x, ‖sc h g x * (cou x : ℂ)‖ ^ 2 = h⁻¹ ^ 2 * ∫ x, ‖g x * (cou x : ℂ)‖ ^ 2 := by
  have e : ∀ x, ‖sc h g x * (cou x : ℂ)‖ ^ 2
      = h⁻¹ ^ 2 * ‖sc h (fun t => g t * (cou t : ℂ)) x‖ ^ 2 := by
    intro x
    rw [sc_mul_cou h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  simp only [e]
  rw [integral_const_mul, sq_sc h0]

/-- The derivative of a rescaled function. -/
theorem fderiv_sc {h : ℝ} {g : E3 → ℂ} (hg : Differentiable ℝ g) (a : Fin 3) :
    (fun x => fderiv ℝ (sc h g) x (EuclideanSpace.single a 1))
      = fun x => ((h⁻¹ : ℝ) : ℂ) *
        sc h (fun t => fderiv ℝ g t (EuclideanSpace.single a 1)) x := by
  funext x
  have h1 : HasFDerivAt (fun x : E3 => h⁻¹ • x) (h⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul h⁻¹
  have h2 := ((hg (h⁻¹ • x)).hasFDerivAt.comp x h1).const_mul
    (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ)
  have e : fderiv ℝ (sc h g) x = (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) •
      (fderiv ℝ g (h⁻¹ • x)).comp (h⁻¹ • ContinuousLinearMap.id ℝ E3) := h2.fderiv
  rw [e]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    _root_.map_smul, sc, smul_eq_mul, Complex.real_smul]
  ring

/-- Biorthogonality after rescaling. -/
theorem sc_cou_orth {h : ℝ} (h0 : 0 < h) {θ e : E3 → ℂ}
    (hθ : tsupport θ ⊆ Metric.ball 0 1 \ {0}) :
    ∫ x, conj (sc h θ x * (cou x : ℂ)) * eh h e x
      = ((h⁻¹ : ℝ) : ℂ) * ∫ t, conj (θ t) * ((cou t : ℂ) * e t) := by
  set u : E3 → ℂ := fun t => conj (θ t) * ((cou t : ℂ) * e t) with hu
  have E : ∀ x, conj (sc h θ x * (cou x : ℂ)) * eh h e x
      = ((h⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ)
        * (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) * u (h⁻¹ • x)) := by
    intro x
    have ec : cou x = h⁻¹ * cou (h⁻¹ • x) := by
      unfold cou
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, one_div, one_div, mul_inv, inv_inv,
        inv_mul_cancel_left₀ h0.ne']
    by_cases hx : sc h θ x = 0
    · have h1 : θ (h⁻¹ • x) = 0 := by
        rcases mul_eq_zero.1 hx with h2 | h2
        · exact absurd h2 (by
            rw [Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero (by positivity)]
            positivity)
        · exact h2
      simp [hx, hu, h1]
    · have hb : x ∈ Metric.ball (0 : E3) h := by simpa using sc_ne h0 hθ hx
      rw [eh, Set.indicator_of_mem hb, hu, ec]
      simp only [sc, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
  simp only [E]
  rw [integral_const_mul, integral_const_mul, int_inv_smul h0 u, Complex.real_smul]
  linear_combination ((h⁻¹ : ℝ) : ℂ) * (∫ x, u x) * sc_const h0

/-- Orthogonality to polynomials survives rescaling. -/
theorem sc_orth {h : ℝ} (h0 : 0 < h) {θ F : E3 → ℂ} {d : ℕ}
    (hθ : ∀ F, IsPoly d F → ∫ x, conj (θ x) * F x = 0) (hF : IsPoly d F) :
    ∫ x, conj (sc h θ x) * F x = 0 := by
  set u : E3 → ℂ := fun t => conj (θ t) * F (h • t) with hu
  have E : ∀ x, conj (sc h θ x) * F x
      = (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ) * u (h⁻¹ • x) := by
    intro x
    simp only [hu, sc, map_mul, Complex.conj_ofReal, smul_inv_smul₀ h0.ne']
    ring
  simp only [E]
  have h1 : ∫ t, u t = 0 := hθ _ (isPoly_smul hF h)
  rw [integral_const_mul, int_inv_smul h0 u, h1, smul_zero, mul_zero]

/-- `∫ conj (∂²θ) F = ∫ conj θ ∂²F`, so `∂²θ` is orthogonal to the polynomials. -/
theorem orth_deriv {θ : E3 → ℂ} {d : ℕ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hθ : ∀ F, IsPoly d F → ∫ x, conj (θ x) * F x = 0) (a : Fin 3) :
    ∀ F, IsPoly d F → ∫ x, conj (fderiv ℝ θ x (EuclideanSpace.single a 1)) * F x = 0 := by
  intro F hF
  set v : E3 := EuclideanSpace.single a 1 with hv
  set k : E3 → ℂ := fun x => conj (θ x) with hk
  have hks : ContDiff ℝ ∞ k := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hs
  have hkc : HasCompactSupport k := hc.comp_left (g := fun t : ℂ => conj t) (map_zero _)
  have hFs := isPoly_cont hF
  have ek : ∀ x, fderiv ℝ k x v = conj (fderiv ℝ θ x v) := by
    intro x
    have h : HasFDerivAt k ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ θ x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        (hs.differentiable (by simp) x).hasFDerivAt
    rw [h.fderiv]
    rfl
  have c1 : Continuous fun x => fderiv ℝ k x v :=
    (hks.continuous_fderiv (by simp)).clm_apply continuous_const
  have c2 : Continuous fun x => fderiv ℝ F x v :=
    (hFs.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ)
    (μ := (volume : Measure E3)) (f := k) (g := F) (v := v)
    ((c1.mul hFs.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hkc.fderiv_apply ℝ v)))
    ((hks.continuous.mul c2).integrable_of_hasCompactSupport hkc.mul_right)
    ((hks.continuous.mul hFs.continuous).integrable_of_hasCompactSupport hkc.mul_right)
    (fun x _ => hks.differentiable (by simp) x) (fun x _ => hFs.differentiable (by simp) x)
  have h2 : ∫ x, k x * fderiv ℝ F x v = 0 := hθ _ (isPoly_fderiv hF a)
  rw [h2] at h
  simp only [ek] at h
  exact neg_eq_zero.1 h.symm

end Results.Wall.SS

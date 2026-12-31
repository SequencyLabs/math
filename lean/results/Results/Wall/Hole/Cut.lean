import Results.Wall.Hole.Nice

/-! Package A25, part 6: multiplication of a state by a product cut-off. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 HasWeakPartial partialDeriv)

noncomputable section

namespace Results.Wall.Hole

/-! ### The one electron cut-off -/

/-- `0` in the ball `B(y₀, r)`, `1` outside `B(y₀, 2r)`. -/
def hole (y₀ : E3) (r : ℝ) (y : E3) : ℝ :=
  Real.smoothTransition ((‖y - y₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2))

/-- The cut-off is smooth. -/
theorem hole_smooth (y₀ : E3) (r : ℝ) : ContDiff ℝ ∞ (hole y₀ r) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _)

/-- The cut-off takes values in `[0, 1]`. -/
theorem hole_mem (y₀ : E3) (r : ℝ) (y : E3) : 0 ≤ hole y₀ r y ∧ hole y₀ r y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off vanishes in the small ball. -/
theorem hole_zero {y₀ : E3} {r : ℝ} {y : E3} (hy : y ∈ ball y₀ r) :
    hole y₀ r y = 0 := by
  rw [mem_ball_iff_norm] at hy
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
  linarith

/-- The cut-off is one outside the large ball. -/
theorem hole_one {y₀ : E3} {r : ℝ} (hr : 0 < r) {y : E3} (hy : y ∉ ball y₀ (2 * r)) :
    hole y₀ r y = 1 := by
  rw [mem_ball_iff_norm, not_lt] at hy
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]
  have := pow_le_pow_left₀ (by positivity) hy 2
  nlinarith

/-- The derivative of the smooth transition function is bounded. -/
theorem deriv_transition_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
    ‖deriv Real.smoothTransition t‖ ≤ M := by
  have h1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := h1.continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · rw [not_le] at h
      have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with u hu
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      rw [e.deriv_eq, deriv_const]
    · rw [not_le] at h
      have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h] with u hu
        exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
      rw [e.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- The derivative of a function of `(|y - y₀|² - c) / d`. -/
theorem fderiv_radial {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (y₀ y v : E3) (c d : ℝ) :
    fderiv ℝ (fun z => φ ((‖z - y₀‖ ^ 2 - c) / d)) y v
      = deriv φ ((‖y - y₀‖ ^ 2 - c) / d) * (d⁻¹ * (2 * inner ℝ (y - y₀) v)) := by
  have hd : HasFDerivAt (fun z : E3 => (‖z - y₀‖ ^ 2 - c) / d)
      (d⁻¹ • (2 • (innerSL ℝ (y - y₀)).comp (ContinuousLinearMap.id ℝ E3))) y := by
    have h := (((hasFDerivAt_id y).sub_const y₀).norm_sq.sub_const c).const_mul d⁻¹
    simp only [id_eq] at h
    refine h.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only
    ring
  have hc := (hφ ((‖y - y₀‖ ^ 2 - c) / d)).hasDerivAt.comp_hasFDerivAt y hd
  rw [show (fun z => φ ((‖z - y₀‖ ^ 2 - c) / d))
    = φ ∘ fun z => (‖z - y₀‖ ^ 2 - c) / d from rfl, hc.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

/-- The gradient of the cut-off is at most `c / r`, and lives in the large ball. -/
theorem hole_deriv : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y₀ : E3) (r : ℝ), 0 < r → ∀ (y v : E3), ‖v‖ ≤ 1 →
    fderiv ℝ (hole y₀ r) y v ^ 2
      ≤ (c / r) ^ 2 * (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) y := by
  obtain ⟨M, hM, hb⟩ := deriv_transition_bound
  refine ⟨2 * M, by positivity, fun y₀ r hr y v hv => ?_⟩
  have hr2 : (0 : ℝ) < 3 * r ^ 2 := by positivity
  by_cases hy : y ∈ ball y₀ (2 * r)
  swap
  · have hmin : IsLocalMax (hole y₀ r) y :=
      .of_forall fun z => by
        rw [hole_one hr hy]
        exact (hole_mem _ _ _).2
    rw [hmin.fderiv_eq_zero, indicator_of_notMem hy]
    simp
  rw [indicator_of_mem hy, mul_one]
  rw [mem_ball_iff_norm] at hy
  have e : fderiv ℝ (hole y₀ r) y v = deriv Real.smoothTransition
      ((‖y - y₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2)) * ((3 * r ^ 2)⁻¹ * (2 * inner ℝ (y - y₀) v)) :=
    fderiv_radial ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num))
      y₀ y v (r ^ 2) (3 * r ^ 2)
  have hin : |inner ℝ (y - y₀) v| ≤ 2 * r := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖y - y₀‖ * ‖v‖ ≤ (2 * r) * 1 :=
          mul_le_mul hy.le hv (norm_nonneg _) (by positivity)
      _ = 2 * r := mul_one _
  have habs : |fderiv ℝ (hole y₀ r) y v| ≤ 2 * M / r := by
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr2), abs_two]
    have h1 : |deriv Real.smoothTransition ((‖y - y₀‖ ^ 2 - r ^ 2) / (3 * r ^ 2))| ≤ M := hb _
    have h2 : (3 * r ^ 2)⁻¹ * (2 * |inner ℝ (y - y₀) v|) ≤ 2 / r := by
      rw [inv_mul_le_iff₀ hr2]
      have : 3 * r ^ 2 * (2 / r) = 6 * r := by
        field_simp
        ring
      rw [this]
      linarith
    refine (mul_le_mul h1 h2 (by positivity) hM).trans (le_of_eq ?_)
    ring
  have h3 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs] at h3

/-! ### Multiplication of a state by a smooth function -/

/-- A smooth symmetric real function with values in `[0, 1]` and bounded first derivatives. -/
structure Mult {n : ℕ} (f : Pos n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  symm : ∀ (π : Equiv.Perm (Fin n)) x, f (x ∘ π) = f x
  bdd : ∃ C : ℝ, ∀ (j : Fin n) (a : Fin 3) (x : Pos n),
    |fderiv ℝ f x (Pi.single j (EuclideanSpace.single a 1))| ≤ C

/-- The partial derivative `∂f/∂x_{j,a}` of a real function. -/
def df {n : ℕ} (f : Pos n → ℝ) (j : Fin n) (a : Fin 3) (x : Pos n) : ℝ :=
  fderiv ℝ f x (Pi.single j (EuclideanSpace.single a 1))

/-- A bounded measurable real multiple of an `L²` function is in `L²`. -/
theorem memLp_real_mul {n : ℕ} {f : Pos n → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {u : Pos n → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => (f x : ℂ) * u x) 2 volume := by
  refine hu.of_le_mul (c := C)
    ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

namespace Mult

variable {n : ℕ} {f : Pos n → ℝ}

/-- The function is bounded by one. -/
theorem abs_le (h : Mult f) (x : Pos n) : |f x| ≤ 1 :=
  abs_le_of_sq_le_sq (by nlinarith [h.nonneg x, h.le_one x]) zero_le_one

/-- The derivatives are measurable. -/
theorem measurable_df (h : Mult f) (j : Fin n) (a : Fin 3) : Measurable (df f j a) :=
  ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).measurable

/-- The product is in `L²`. -/
theorem memLp (h : Mult f) {u : Pos n → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => (f x : ℂ) * u x) 2 volume :=
  memLp_real_mul h.smooth.continuous.measurable h.abs_le hu

/-- The product of a derivative and an `L²` function is in `L²`. -/
theorem memLp_df (h : Mult f) (j : Fin n) (a : Fin 3) {u : Pos n → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => (df f j a x : ℂ) * u x) 2 volume := by
  obtain ⟨C, hC⟩ := h.bdd
  exact memLp_real_mul (h.measurable_df j a) (hC j a) hu

end Mult

/-- The state `f Φ`. -/
def cutState {n : ℕ} {f : Pos n → ℝ} (h : Mult f) (Φ : H1State n) : H1State n :=
  D69N.H1State.mk' (fun s x => (f x : ℂ) * Φ.ψ s x)
    (fun j a s x => (f x : ℂ) * Φ.grad j a s x + (df f j a x : ℂ) * Φ.ψ s x)
    (fun s => h.memLp (Φ.ψ_memLp s))
    (fun j a s => (h.memLp (Φ.grad_memLp j a s)).add (h.memLp_df j a (Φ.ψ_memLp s)))
    (fun j a s => by
      have hc : ContDiff ℝ ∞ fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp h.smooth
      have key := D69N.HasWeakPartial.smooth_mul (fun x => (f x : ℂ)) hc
        ((Φ.ψ_memLp s).locallyIntegrable one_le_two)
        ((Φ.grad_memLp j a s).locallyIntegrable one_le_two) (Φ.weak j a s)
      have e : ∀ x, partialDeriv (fun x => (f x : ℂ)) j a x = (df f j a x : ℂ) := by
        intro x
        have hd := (h.smooth.differentiable (by simp) x).hasFDerivAt
        have hd' := Complex.ofRealCLM.hasFDerivAt.comp x hd
        unfold partialDeriv df
        rw [show (fun x => (f x : ℂ)) = Complex.ofRealCLM ∘ f from rfl, hd'.fderiv]
        rfl
      simpa only [e] using key)
    (fun π s x => by
      rw [h.symm, Φ.antisymm π s x, mul_left_comm])

/-- The wave function of `f Φ`. -/
theorem cutState_ψ {n : ℕ} {f : Pos n → ℝ} (h : Mult f) (Φ : H1State n) (s : Spin n)
    (x : Pos n) : (cutState h Φ).ψ s x = (f x : ℂ) * Φ.ψ s x := rfl

/-- The weak gradient of `f Φ`. -/
theorem cutState_grad {n : ℕ} {f : Pos n → ℝ} (h : Mult f) (Φ : H1State n) (j : Fin n)
    (a : Fin 3) (s : Spin n) (x : Pos n) : (cutState h Φ).grad j a s x
      = (f x : ℂ) * Φ.grad j a s x + (df f j a x : ℂ) * Φ.ψ s x := rfl

/-- The pointwise identity behind the localisation formula. -/
theorem ims_point (f d : ℝ) (p g : ℂ) :
    (conj ((f : ℂ) * ((f : ℂ) * g + (d : ℂ) * p) + (d : ℂ) * ((f : ℂ) * p)) * g).re
      = ‖(f : ℂ) * g + (d : ℂ) * p‖ ^ 2 - d ^ 2 * ‖p‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The localisation formula. -/
theorem ims {n : ℕ} (H : Ham n) (hm : Measurable H.α) (h1 : ∀ x, 1 / 2 ≤ H.α x)
    (h2 : ∀ x, H.α x ≤ 1) {f : Pos n → ℝ} (h : Mult f) (Φ : H1State n) :
    H.en (cutState h Φ)
      = (H.form (cutState h (cutState h Φ)) Φ).re
        + (∑ s, ∑ j, ∑ a, ∫ x, H.α (x j) / 2 * (df f j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2))
        + ((inner ℂ (cutState h Φ).toL2 (H.B (cutState h Φ).toL2) : ℂ).re
          - (inner ℂ (cutState h (cutState h Φ)).toL2 (H.B Φ.toL2) : ℂ).re) := by
  set v := cutState h (cutState h Φ) with hv
  have hα : ∀ j : Fin n, AEStronglyMeasurable (fun x : Pos n => H.α (x j) / 2) volume :=
    fun j => ((hm.comp (measurable_pi_apply j)).div_const 2).aestronglyMeasurable
  have hαb : ∀ (j : Fin n) (x : Pos n), ‖H.α (x j) / 2‖ ≤ 1 := fun j x => by
    rw [Real.norm_of_nonneg (by linarith [h1 (x j)])]
    linarith [h2 (x j)]
  have sq : ∀ {u : Pos n → ℂ}, MemLp u 2 volume → Integrable fun x => ‖u x‖ ^ 2 :=
    fun hu => (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  -- the kinetic term
  have hk : (∑ s, ∑ j, ∑ a, ∫ x, ((H.α (x j) / 2 : ℝ) : ℂ) *
        (conj (v.grad j a s x) * Φ.grad j a s x)).re
      = kin H.α (cutState h Φ)
        - ∑ s, ∑ j, ∑ a, ∫ x, H.α (x j) / 2 * (df f j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
    unfold kin
    simp only [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    have i0 : Integrable fun x => conj (v.grad j a s x) * Φ.grad j a s x :=
      (v.grad_memLp j a s).star.integrable_mul (Φ.grad_memLp j a s)
    have i1 : Integrable fun x => ((H.α (x j) / 2 : ℝ) : ℂ) *
        (conj (v.grad j a s x) * Φ.grad j a s x) := by
      refine i0.bdd_mul (c := 1) ?_ (.of_forall fun x => ?_)
      · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hα j)
      · rw [Complex.norm_real]
        exact hαb j x
    have i2 : Integrable fun x => H.α (x j) / 2 * ‖(cutState h Φ).grad j a s x‖ ^ 2 :=
      (sq ((cutState h Φ).grad_memLp j a s)).bdd_mul (c := 1) (hα j) (.of_forall (hαb j))
    have i3 : Integrable fun x => H.α (x j) / 2 * (df f j a x ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
      refine Integrable.bdd_mul (c := 1) ?_ (hα j) (.of_forall (hαb j))
      refine (sq (h.memLp_df j a (Φ.ψ_memLp s))).congr (.of_forall fun x => ?_)
      simp only
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← integral_sub i2 i3]
    refine (Complex.reCLM.integral_comp_comm i1).symm.trans
      (integral_congr_ae (.of_forall fun x => ?_))
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [hv, cutState_grad h (cutState h Φ), cutState_grad h Φ, cutState_ψ h Φ, ims_point]
    ring
  have hp : (∑ s, ∫ x, (H.V x : ℂ) * (conj (v.ψ s x) * Φ.ψ s x)).re
      = avg H.V (cutState h Φ).ψ := by
    unfold avg
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : ∀ x, (H.V x : ℂ) * (conj (v.ψ s x) * Φ.ψ s x)
        = ((H.V x * ‖(cutState h Φ).ψ s x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [hv, cutState_ψ, cutState_ψ, map_mul, map_mul, Complex.conj_ofReal, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      rw [← Complex.conj_mul' (Φ.ψ s x)]
      ring
    simp only [e]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [en_eq]
  unfold Ham.form
  rw [Complex.add_re, Complex.add_re, hk, hp]
  ring

end Results.Wall.Hole

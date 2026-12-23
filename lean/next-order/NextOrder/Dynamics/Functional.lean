module

public import NextOrder.Dynamics.MeanOperator
public import NextOrder.Dynamics.Bernoulli
public import NextOrder.Dynamics.Maximiser

/-!
# The functional `J_h` (Lemma 4.4)

`J_h(V) = ½ { -∫ n₀ V² dx + (2π)^{-d} ∫_𝒵 ω² bern2(α_h - V̄/ω) dσ }` is well defined on `L²(n₀ dx)`,
concave, Lipschitz continuous on bounded sets uniformly in `h`, and its supremum `m_h` is attained.
Concavity: `V ↦ ∫ n₀ V² - (2π)^{-d} ∫_𝒵 V̄²` is a quadratic form `≥ 0`, and
`y ↦ -y² + ω² bern2(α-y/ω)` is concave.  Everything holds for all real `h`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace NextOrder.Dyn

open Kinetic (Pos)

/-! ### Two facts about `L²` -/

section L2
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f f' : X → ℝ}

theorem integrable_sq (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf

/-- The parallelogram identity for a convex combination. -/
theorem integral_convex_sq (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) {a b : ℝ} (hab : a + b = 1) :
    ∫ x, (a * f x + b * f' x) ^ 2 ∂μ = a * ∫ x, f x ^ 2 ∂μ + b * ∫ x, f' x ^ 2 ∂μ -
      a * b * ∫ x, (f x - f' x) ^ 2 ∂μ := by
  have i1 := (integrable_sq hf).const_mul a
  have i2 := (integrable_sq hf').const_mul b
  have i3 : Integrable (fun x => a * b * (f x - f' x) ^ 2) μ :=
    (integrable_sq (hf.sub hf')).const_mul _
  have i4 : Integrable (fun x => a * f x ^ 2 + b * f' x ^ 2) μ := i1.add i2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
    ← integral_sub i4 i3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hb : b = 1 - a := by linarith
  subst hb
  simp only; ring

/-- Cauchy-Schwarz. -/
theorem abs_integral_mul_le (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) :
    |∫ x, f x * f' x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, f' x ^ 2 ∂μ) := by
  have i1 := integrable_sq hf
  have i2 := integrable_sq hf'
  have i3 : Integrable (fun x => f x * f' x) μ := hf.integrable_mul hf'
  have h1 : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + (2 * ∫ x, f x * f' x ∂μ) * s +
      ∫ x, f' x ^ 2 ∂μ := fun s => by
    have h2 : 0 ≤ ∫ x, (s * f x + f' x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (s * f x + f' x) ^ 2 =
        (s * s * f x ^ 2 + 2 * s * (f x * f' x)) + f' x ^ 2 := fun x => by ring
    simp only [e] at h2
    have i4 : Integrable (fun x => s * s * f x ^ 2 + 2 * s * (f x * f' x)) μ :=
      (i1.const_mul _).add (i3.const_mul _)
    rw [integral_add i4 i2, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul] at h2
    linarith
  have h3 := discrim_le_zero h1
  have h4 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [discrim] at h3
  rw [← Real.sqrt_mul h4]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  linarith

end L2

variable {d : ℕ} {W : Pos d → ℝ} {g : Geom} {V V' : Pos d → ℝ}

/-- `σ` restricted to the closed orbits. -/
noncomputable abbrev orbMeas (g : Geom) (W : Pos d → ℝ) : Measure (Phase d) :=
  (liouville g W).restrict (closedPts W)

theorem ae_orbMeas (hW : IsPotential W) {p : Phase d → Prop}
    (h : ∀ᵐ z ∂liouville g W, z ∈ closedPts W → p z) : ∀ᵐ z ∂orbMeas g W, p z :=
  (ae_restrict_iff' (measurableSet_closedPts hW)).2 h

theorem ae_mem_closedPts (hW : IsPotential W) : ∀ᵐ z ∂orbMeas g W, z ∈ closedPts W :=
  ae_restrict_mem (measurableSet_closedPts hW)

/-! ### Measurability and integrability -/

theorem aemeasurable_period (hW : IsPotential W) : AEMeasurable (period W) (orbMeas g W) :=
  ⟨_, measurable_period hW, (ae_mem_closedPts hW).mono fun _ hz => (indicator_of_mem hz _).symm⟩

theorem aemeasurable_frequency (hW : IsPotential W) :
    AEMeasurable (frequency W) (orbMeas g W) := (aemeasurable_period hW).const_div _

theorem aemeasurable_action (hW : IsPotential W) : AEMeasurable (action W) (orbMeas g W) :=
  ⟨_, measurable_action hW, (ae_mem_closedPts hW).mono fun _ hz => (indicator_of_mem hz _).symm⟩

theorem aemeasurable_phase (hd : 0 < d) (hW : IsPotential W) (h : ℝ) :
    AEMeasurable (phase W h) (orbMeas g W) := by
  have h1 : AEMeasurable (fun z => (signExp W z : ℝ)) (orbMeas g W) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp_aemeasurable
      (aemeasurable_signExp_liouville hd hW g)
  exact ((aemeasurable_action hW).neg.div_const _).add (h1.div_const _)

theorem frequency_pos (hW : IsPotential W) {z : Phase d} (hz : z ∈ closedPts W) :
    0 < frequency W z := div_pos (by positivity) (period_spec hW hz).1

theorem memLp_frequency (hS : Setting g W) : MemLp (frequency W) 2 (orbMeas g W) := by
  have hm := (aemeasurable_frequency (g := g) hS.pot).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
  exact hS.fin.lt_top

/-- `𝒜 = (2π)^{-d} ∫_𝒵 ω² dσ` as a Bochner integral. -/
theorem orbitWeight_eq (hS : Setting g W) :
    orbitWeight g W = cPi d * ∫ z, frequency W z ^ 2 ∂orbMeas g W := by
  rw [orbitWeight, orbitWeightE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (cPi_pos d).le,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((memLp_frequency hS).aestronglyMeasurable.pow 2)]

theorem orbitWeight_nonneg (g : Geom) (W : Pos d → ℝ) : 0 ≤ orbitWeight g W :=
  ENNReal.toReal_nonneg

/-- The integrand `ω² bern2(α_h - V̄/ω)`. -/
noncomputable def phaseTerm (W : Pos d → ℝ) (h : ℝ) (V : Pos d → ℝ) (z : Phase d) : ℝ :=
  frequency W z ^ 2 * bern2 (phase W h z - orbitMean W V z / frequency W z)

theorem functionalJ_eq (g : Geom) (W : Pos d → ℝ) (h : ℝ) (V : Pos d → ℝ) :
    functionalJ g W h V = 1 / 2 * (-quadTerm g W V + cPi d * ∫ z, phaseTerm W h V z ∂orbMeas g W) :=
  rfl

theorem integrable_phaseTerm (hd : 0 < d) (hS : Setting g W) (hV : IsTrial g W V) (h : ℝ) :
    Integrable (phaseTerm W h V) (orbMeas g W) := by
  have hω := aemeasurable_frequency (g := g) hS.pot
  have hm : AEMeasurable (phaseTerm W h V) (orbMeas g W) :=
    (hω.pow_const 2).mul (measurable_bern2.comp_aemeasurable ((aemeasurable_phase hd hS.pot h).sub
      ((memLp_orbitMean hd hS hV).aestronglyMeasurable.aemeasurable.div hω)))
  refine ((integrable_sq (memLp_frequency hS)).mul_const (1 / 6)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, phaseTerm, abs_mul, abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact abs_bern2_le _

theorem phaseTerm_congr (hd : 0 < d) (hS : Setting g W) (h : ℝ) (he : V =ᵐ[volume] V') :
    phaseTerm W h V =ᵐ[orbMeas g W] phaseTerm W h V' := by
  filter_upwards [ae_orbMeas hS.pot (orbitMean_ae_eq hd hS.pot g he)] with z hz
  simp only [phaseTerm, hz]

/-- `J_h(V)` depends only on the class of `V`. -/
theorem functionalJ_congr_ae (hd : 0 < d) (hS : Setting g W) (h : ℝ) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') (he : V =ᵐ[volume.restrict (g.cell d)] V') :
    functionalJ g W h V = functionalJ g W h V' := by
  have h1 : V =ᵐ[volume] V' := by
    refine ae_of_ae_cell hS.latt ?_ he
    have e1 := hV.invariant
    have e2 := hV'.invariant
    cases g with
    | whole => trivial
    | periodic Λ =>
      intro k x
      simp only [e1 k x, e2 k x]
  have h2 : quadTerm g W V = quadTerm g W V' := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  rw [functionalJ_eq, functionalJ_eq, h2, integral_congr_ae (phaseTerm_congr hd hS h h1)]

/-! ### Concavity -/

theorem functionalJ_concave (hd : 0 < d) (hS : Setting g W) (h : ℝ) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * functionalJ g W h V + b * functionalJ g W h V' ≤
      functionalJ g W h (fun x => a * V x + b * V' x) := by
  set U : Pos d → ℝ := fun x => a * V x + b * V' x with hU
  set D : Pos d → ℝ := fun x => 1 * V x + (-1) * V' x with hD
  have tU : IsTrial g W U := isTrial_lin hV hV' a b
  have tD : IsTrial g W D := isTrial_lin hV hV' 1 (-1)
  have m1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have m2 : MemLp V' 2 (trialMeas g W) := hV'.memLp
  have n1 := memLp_orbitMean hd hS hV
  have n2 := memLp_orbitMean hd hS hV'
  -- the quadratic forms
  have q1 : quadTerm g W U = a * quadTerm g W V + b * quadTerm g W V' -
      a * b * quadTerm g W D := by
    simp only [quadTerm_eq hd hS.pot]
    have e : ∀ x, D x = V x - V' x := fun x => by simp only [hD]; ring
    simp only [e]
    exact integral_convex_sq m1 m2 hab
  have q2 : ∫ z, orbitMean W U z ^ 2 ∂orbMeas g W =
      a * ∫ z, orbitMean W V z ^ 2 ∂orbMeas g W + b * ∫ z, orbitMean W V' z ^ 2 ∂orbMeas g W -
        a * b * ∫ z, orbitMean W D z ^ 2 ∂orbMeas g W := by
    have e1 : ∫ z, orbitMean W U z ^ 2 ∂orbMeas g W =
        ∫ z, (a * orbitMean W V z + b * orbitMean W V' z) ^ 2 ∂orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' a b)] with z hz
      rw [hz]
    have e2 : ∫ z, orbitMean W D z ^ 2 ∂orbMeas g W =
        ∫ z, (orbitMean W V z - orbitMean W V' z) ^ 2 ∂orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' 1 (-1))] with z hz
      rw [hz]; ring
    rw [e1, e2]
    exact integral_convex_sq n1 n2 hab
  -- the concave part
  have hint : ∀ {V}, IsTrial g W V →
      Integrable (fun z => -orbitMean W V z ^ 2 + phaseTerm W h V z) (orbMeas g W) := fun hV =>
    (integrable_sq (memLp_orbitMean hd hS hV)).neg.add (integrable_phaseTerm hd hS hV h)
  have hsplit : ∀ {V}, IsTrial g W V →
      ∫ z, (-orbitMean W V z ^ 2 + phaseTerm W h V z) ∂orbMeas g W =
        -∫ z, orbitMean W V z ^ 2 ∂orbMeas g W + ∫ z, phaseTerm W h V z ∂orbMeas g W := fun hV => by
    have i1 : Integrable (fun z => -orbitMean W _ z ^ 2) (orbMeas g W) :=
      (integrable_sq (memLp_orbitMean hd hS hV)).neg
    rw [integral_add i1 (integrable_phaseTerm hd hS hV h), integral_neg]
  have q3 : a * ∫ z, (-orbitMean W V z ^ 2 + phaseTerm W h V z) ∂orbMeas g W +
      b * ∫ z, (-orbitMean W V' z ^ 2 + phaseTerm W h V' z) ∂orbMeas g W ≤
        ∫ z, (-orbitMean W U z ^ 2 + phaseTerm W h U z) ∂orbMeas g W := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hV).const_mul a) ((hint hV').const_mul b)]
    refine integral_mono_ae (((hint hV).const_mul a).add ((hint hV').const_mul b)) (hint tU) ?_
    filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' a b),
      ae_mem_closedPts hS.pot] with z hz hzc
    have h1 := (concaveOn_bern2 (phase W h z) (frequency W z) (frequency_pos hS.pot hzc)).2
      (mem_univ (orbitMean W V z)) (mem_univ (orbitMean W V' z)) ha hb hab
    simp only [smul_eq_mul] at h1
    have hz' : orbitMean W U z = a * orbitMean W V z + b * orbitMean W V' z := hz
    simp only [phaseTerm, hz']
    exact h1
  rw [hsplit hV, hsplit hV', hsplit tU] at q3
  have q4 := integral_orbitMean_sq_le hd hS tD
  have hc := cPi_pos d
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  simp only [functionalJ_eq]
  rw [q1]
  have q5 := mul_le_mul_of_nonneg_left q3 hc.le
  have q6 := mul_le_mul_of_nonneg_left q4 hab0
  rw [q2] at q5
  linarith

/-! ### Bounds -/

/-- `J_h(V) ≤ 𝒜/12 - ½ ∫ n₀ V²`. -/
theorem functionalJ_le (hd : 0 < d) (hS : Setting g W) (h : ℝ) (hV : IsTrial g W V) :
    functionalJ g W h V ≤ orbitWeight g W / 12 - 1 / 2 * quadTerm g W V := by
  have h1 : ∫ z, phaseTerm W h V z ∂orbMeas g W ≤
      (∫ z, frequency W z ^ 2 ∂orbMeas g W) * (1 / 6) := by
    rw [← integral_mul_const]
    refine integral_mono (integrable_phaseTerm hd hS hV h)
      ((integrable_sq (memLp_frequency hS)).mul_const _) fun z => ?_
    exact mul_le_mul_of_nonneg_left (bern2_le _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
  rw [functionalJ_eq, orbitWeight_eq hS]
  linarith

theorem isTrial_zero (g : Geom) (W : Pos d → ℝ) : IsTrial g W 0 where
  invariant := by cases g <;> simp [Geom.Invariant]
  memLp := MemLp.zero

theorem quadTerm_nonneg (hd : 0 < d) (hW : IsPotential W) (V : Pos d → ℝ) :
    0 ≤ quadTerm g W V := by
  rw [quadTerm_eq hd hW]; exact integral_nonneg fun _ => sq_nonneg _

/-- `J_h(0) ≥ -𝒜/24`. -/
theorem le_functionalJ_zero (hd : 0 < d) (hS : Setting g W) (h : ℝ) :
    -orbitWeight g W / 24 ≤ functionalJ g W h 0 := by
  have h1 : (∫ z, frequency W z ^ 2 ∂orbMeas g W) * (-(1 / 12)) ≤
      ∫ z, phaseTerm W h 0 z ∂orbMeas g W := by
    rw [← integral_mul_const]
    refine integral_mono ((integrable_sq (memLp_frequency hS)).mul_const _)
      (integrable_phaseTerm hd hS (isTrial_zero g W) h) fun z => ?_
    exact mul_le_mul_of_nonneg_left (le_bern2 _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (cPi_pos d).le
  have h3 : quadTerm g W 0 = 0 := by simp [quadTerm]
  rw [functionalJ_eq, orbitWeight_eq hS, h3]
  linarith

/-! ### Lipschitz continuity -/

/-- `|‖f‖² - ‖f'‖²| ≤ ‖f - f'‖ (‖f‖ + ‖f'‖)` in `L²`. -/
theorem abs_integral_sq_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f f' : X → ℝ}
    (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) : |∫ x, f x ^ 2 ∂μ - ∫ x, f' x ^ 2 ∂μ| ≤
      √(∫ x, (f x - f' x) ^ 2 ∂μ) * (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, f' x ^ 2 ∂μ)) := by
  have hc := (le_abs_self _).trans (abs_integral_mul_le hf hf')
  have e : ∫ x, (f x - f' x) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ + ∫ x, f' x ^ 2 ∂μ - 2 * ∫ x, f x * f' x ∂μ := by
    have i3 : Integrable (fun x => f x ^ 2 + f' x ^ 2) μ :=
      (integrable_sq hf).add (integrable_sq hf')
    have i4 : Integrable (fun x => 2 * (f x * f' x)) μ := (hf.integrable_mul hf').const_mul 2
    rw [← integral_const_mul, ← integral_add (integrable_sq hf) (integrable_sq hf'),
      ← integral_sub i3 i4]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have hA := Real.sq_sqrt (integral_nonneg (μ := μ) fun x => sq_nonneg (f x))
  have hB := Real.sq_sqrt (integral_nonneg (μ := μ) fun x => sq_nonneg (f' x))
  set a := √(∫ x, f x ^ 2 ∂μ)
  set b := √(∫ x, f' x ^ 2 ∂μ)
  have h1 : |a - b| ≤ √(∫ x, (f x - f' x) ^ 2 ∂μ) := Real.abs_le_sqrt (by rw [e]; nlinarith)
  have h2 : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← hA, ← hB, sq_sub_sq, abs_mul, abs_of_nonneg h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- **Lipschitz bound**, uniform in `h`. -/
theorem abs_functionalJ_sub_le_add (hd : 0 < d) (hS : Setting g W) (h : ℝ) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') : |functionalJ g W h V - functionalJ g W h V'| ≤
      1 / 2 * (√(quadTerm g W V) + √(quadTerm g W V') + √(orbitWeight g W)) *
        √(quadTerm g W (V - V')) := by
  have tD : IsTrial g W (V - V') := by
    have e : (V - V') = fun x => 1 * V x + (-1) * V' x := by ext x; simp [sub_eq_add_neg]
    rw [e]; exact isTrial_lin hV hV' 1 (-1)
  have m1 : MemLp V 2 (trialMeas g W) := hV.memLp
  have m2 : MemLp V' 2 (trialMeas g W) := hV'.memLp
  have n1 := memLp_orbitMean hd hS hV
  have n2 := memLp_orbitMean hd hS hV'
  -- the quadratic term
  have h1 : |quadTerm g W V - quadTerm g W V'| ≤
      √(quadTerm g W (V - V')) * (√(quadTerm g W V) + √(quadTerm g W V')) := by
    rw [quadTerm_eq hd hS.pot, quadTerm_eq hd hS.pot, quadTerm_eq hd hS.pot]
    exact abs_integral_sq_sub_le m1 m2
  -- the oscillating term
  have h2 : cPi d * |∫ z, phaseTerm W h V z ∂orbMeas g W - ∫ z, phaseTerm W h V' z ∂orbMeas g W| ≤
      √(orbitWeight g W) * √(quadTerm g W (V - V')) := by
    have i1 := integrable_phaseTerm hd hS hV h
    have i2 := integrable_phaseTerm hd hS hV' h
    have hω := memLp_frequency hS
    have nD : MemLp (fun z => |orbitMean W V z - orbitMean W V' z|) 2 (orbMeas g W) :=
      (n1.sub n2).norm
    have e1 : |∫ z, phaseTerm W h V z ∂orbMeas g W - ∫ z, phaseTerm W h V' z ∂orbMeas g W| ≤
        ∫ z, frequency W z * |orbitMean W V z - orbitMean W V' z| ∂orbMeas g W := by
      rw [← integral_sub i1 i2]
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_ae (i1.sub i2).abs (hω.integrable_mul nD) ?_
      filter_upwards [ae_mem_closedPts hS.pot] with z hz
      have hωz := frequency_pos hS.pot hz
      have e2 := abs_bern2_sub_le (phase W h z - orbitMean W V z / frequency W z)
        (phase W h z - orbitMean W V' z / frequency W z)
      have e3 : phase W h z - orbitMean W V z / frequency W z -
          (phase W h z - orbitMean W V' z / frequency W z) =
            -((orbitMean W V z - orbitMean W V' z) / frequency W z) := by ring
      rw [e3, abs_neg, abs_div, abs_of_pos hωz] at e2
      simp only [phaseTerm, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (frequency W z))]
      calc _ ≤ frequency W z ^ 2 *
            (|orbitMean W V z - orbitMean W V' z| / frequency W z) := by gcongr
        _ = frequency W z * |orbitMean W V z - orbitMean W V' z| := by field_simp
    have e4 : ∫ z, |orbitMean W V z - orbitMean W V' z| ^ 2 ∂orbMeas g W =
        ∫ z, orbitMean W (V - V') z ^ 2 ∂orbMeas g W := by
      refine integral_congr_ae ?_
      filter_upwards [ae_orbMeas hS.pot (orbitMean_lin hd hS hV hV' 1 (-1))] with z hz
      have e : (V - V') = fun x => 1 * V x + (-1) * V' x := by ext x; simp [sub_eq_add_neg]
      rw [e, hz, sq_abs]; ring
    have e5 := (le_abs_self _).trans (abs_integral_mul_le hω nD)
    rw [e4] at e5
    have e6 := integral_orbitMean_sq_le hd hS tD
    have hc := cPi_pos d
    set A := ∫ z, frequency W z ^ 2 ∂orbMeas g W with hA
    set B := ∫ z, orbitMean W (V - V') z ^ 2 ∂orbMeas g W with hB
    have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    calc _ ≤ cPi d * (√A * √B) := by gcongr; exact e1.trans e5
      _ = √(cPi d * A) * √(cPi d * B) := by
          rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
          have := Real.mul_self_sqrt hc.le
          calc _ = (√(cPi d) * √(cPi d)) * (√A * √B) := by rw [this]
            _ = _ := by ring
      _ ≤ √(orbitWeight g W) * √(quadTerm g W (V - V')) := by
          rw [orbitWeight_eq hS]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e6) (Real.sqrt_nonneg _)
  have h3 : functionalJ g W h V - functionalJ g W h V' =
      1 / 2 * (-(quadTerm g W V - quadTerm g W V') + cPi d *
        (∫ z, phaseTerm W h V z ∂orbMeas g W - ∫ z, phaseTerm W h V' z ∂orbMeas g W)) := by
    rw [functionalJ_eq, functionalJ_eq]; ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos (cPi_pos d), add_mul]
  exact add_le_add (h1.trans_eq (mul_comm _ _)) h2

theorem abs_functionalJ_sub_le (hd : 0 < d) (hS : Setting g W) (h : ℝ) (hV : IsTrial g W V)
    (hV' : IsTrial g W V') : |functionalJ g W h V - functionalJ g W h V'| ≤
      1 / 2 * (√(2 * quadTerm g W V + 2 * quadTerm g W V') + √(orbitWeight g W)) *
        √(quadTerm g W (V - V')) := by
  refine (abs_functionalJ_sub_le_add hd hS h hV hV').trans ?_
  have h1 : √(quadTerm g W V) + √(quadTerm g W V') ≤
      √(2 * quadTerm g W V + 2 * quadTerm g W V') := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 := Real.sq_sqrt (quadTerm_nonneg (g := g) hd hS.pot V)
    have e2 := Real.sq_sqrt (quadTerm_nonneg (g := g) hd hS.pot V')
    nlinarith [sq_nonneg (√(quadTerm g W V) - √(quadTerm g W V'))]
  gcongr

/-! ### The maximum -/

/-- **The supremum of `J_h` is attained.** -/
theorem exists_max_functionalJ_of_setting (hd : 0 < d) (hS : Setting g W) (h : ℝ) :
    ∃ V, IsTrial g W V ∧ ∀ V', IsTrial g W V' → functionalJ g W h V' ≤ functionalJ g W h V := by
  let H := Lp ℝ 2 (trialMeas g W)
  let rep : H → Pos d → ℝ := fun v x => v (red g x)
  have hrep : ∀ v : H, IsTrial g W (rep v) ∧ rep v =ᵐ[volume.restrict (g.cell d)] v := fun v =>
    isTrial_red hd hS (Lp.memLp v)
  have hrep' : ∀ v : H, rep v =ᵐ[trialMeas g W] v := fun v =>
    (ae_trialMeas_iff hd hS.pot).2 (hrep v).2
  -- the norm
  have hnorm : ∀ (v : H) (U : Pos d → ℝ), U =ᵐ[trialMeas g W] v → quadTerm g W U = ‖v‖ ^ 2 := by
    intro v U hU
    rw [quadTerm_eq hd hS.pot, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  set F : H → ℝ := fun v => 2 * functionalJ g W h (rep v) with hF
  have hconc : ConcaveOn ℝ univ F := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
    have h1 := functionalJ_concave hd hS h (hrep v).1 (hrep w).1 ha hb hab
    have h2 : functionalJ g W h (rep (a • v + b • w)) =
        functionalJ g W h (fun x => a * rep v x + b * rep w x) := by
      refine functionalJ_congr_ae hd hS h (hrep _).1 (isTrial_lin (hrep v).1 (hrep w).1 a b) ?_
      refine (ae_trialMeas_iff hd hS.pot).1 ?_
      filter_upwards [hrep' (a • v + b • w), hrep' v, hrep' w, Lp.coeFn_add (a • v) (b • w),
        Lp.coeFn_smul a v, Lp.coeFn_smul b w] with x x1 x2 x3 x4 x5 x6
      rw [x1, x4, Pi.add_apply, x5, x6, x2, x3]; rfl
    simp only [hF, smul_eq_mul, h2]
    linarith
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun w : H => (√(2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2) + √(orbitWeight g W)) * ‖w - v‖)
        (𝓝 v) (𝓝 0) := by
      have h2 : Continuous fun w : H =>
          (√(2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2) + √(orbitWeight g W)) * ‖w - v‖ := by fun_prop
      simpa using h2.tendsto v
    refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) h1
    have h3 := abs_functionalJ_sub_le hd hS h (hrep w).1 (hrep v).1
    have h4 : quadTerm g W (rep w - rep v) = ‖w - v‖ ^ 2 := by
      refine hnorm _ _ ?_
      filter_upwards [hrep' w, hrep' v, Lp.coeFn_sub w v] with x x1 x2 x3
      rw [x3, Pi.sub_apply, Pi.sub_apply, x1, x2]
    rw [hnorm w _ (hrep' w), hnorm v _ (hrep' v), h4, Real.sqrt_sq (norm_nonneg _)] at h3
    rw [Real.dist_eq, hF]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    linarith
  have hbound : ∀ v : H, F v ≤ orbitWeight g W / 6 - ‖v‖ ^ 2 := fun v => by
    have h1 := functionalJ_le hd hS h (hrep v).1
    rw [hnorm v _ (hrep' v)] at h1
    simp only [hF]
    linarith
  obtain ⟨v, hv⟩ := exists_max_of_concave F hconc hcont _ hbound
  refine ⟨rep v, (hrep v).1, fun V' hV' => ?_⟩
  have m : MemLp V' 2 (trialMeas g W) := hV'.memLp
  have h1 := hv m.toLp
  have h2 : functionalJ g W h (rep m.toLp) = functionalJ g W h V' :=
    functionalJ_congr_ae hd hS h (hrep _).1 hV'
      ((ae_trialMeas_iff hd hS.pot).1 ((hrep' _).trans m.coeFn_toLp))
  simp only [hF, h2] at h1
  linarith

theorem setting_of_inClass (hd : 2 ≤ d) {ρ : Pos d → ℝ} (h : InClass g ρ) :
    Setting g (potential ρ) where
  pot := isPotential_of_inClass h
  latt := by rintro Λ rfl; exact h.geom.1
  inv := invariant_potential h
  fin := by
    have h1 := (closedOrbitWeight d hd g ρ h).2.2.1
    intro h2
    rw [orbitWeightE, h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 (cPi_pos d)).ne'] at h1
    exact h1 rfl

end NextOrder.Dyn

namespace NextOrder

open Dyn

/-- The proposition `FunctionalWellDefined` of the statement file. -/
theorem functionalWellDefined : FunctionalWellDefined := by
  intro d hd g ρ h V hV
  have hS := setting_of_inClass hd h
  have hd0 : 0 < d := by omega
  have m : MemLp V 2 (trialMeas g (potential ρ)) := hV.memLp
  exact ⟨(integrable_trialMeas_iff hd0 hS.pot).1 (integrable_sq m),
    integrable_sq (memLp_orbitMean hd0 hS hV), integral_orbitMean_sq_le hd0 hS hV,
    fun h' _ => ⟨integrable_phaseTerm hd0 hS hV h',
      fun V' hV' he => functionalJ_congr_ae hd0 hS h' hV hV' he⟩⟩

/-- **Lemma 4.4**: the proposition `FunctionalJ` of the statement file. -/
theorem functionalJ_properties : FunctionalJ := by
  intro d hd g ρ h
  have hS := setting_of_inClass hd h
  have hd0 : 0 < d := by omega
  refine ⟨fun h' _ => ?_, fun R => ?_⟩
  · obtain ⟨V, hV, hmax⟩ := exists_max_functionalJ_of_setting hd0 hS h'
    have hgr : IsGreatest (functionalJ g (potential ρ) h' '' {V | IsTrial g (potential ρ) V})
        (functionalJ g (potential ρ) h' V) :=
      ⟨mem_image_of_mem _ hV, by rintro _ ⟨V', hV', rfl⟩; exact hmax V' hV'⟩
    have hm : mh g (potential ρ) h' = functionalJ g (potential ρ) h' V := hgr.csSup_eq
    refine ⟨⟨fun V hV V' hV' a b _ _ _ => isTrial_lin hV hV' a b,
      fun V hV V' hV' a b ha hb hab => functionalJ_concave hd0 hS h' hV hV' ha hb hab⟩,
      hm ▸ hgr, le_functionalJ_zero hd0 hS h', hm ▸ hmax 0 (isTrial_zero g _), ?_⟩
    rw [hm]
    have h1 := functionalJ_le hd0 hS h' hV
    have h2 := quadTerm_nonneg (g := g) hd0 hS.pot V
    linarith
  · refine ⟨1 / 2 * (√(4 * R ^ 2) + √(orbitWeight g (potential ρ))),
      fun h' _ V V' hV hV' h1 h2 => ?_⟩
    refine (abs_functionalJ_sub_le hd0 hS h' hV hV').trans ?_
    gcongr
    linarith

end NextOrder

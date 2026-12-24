module

public import NextOrder.Fourth.DefsGauss

/-!
# The regular solution of the radial equation (A4)

`φ = ∑ a_j τ^j` with the recursion `cof`.  For every `R` the numbers `|a_j| R^j` are bounded,
uniformly for bounded `κ`; so `φ` is entire, jointly continuous in `(κ, τ)`, and solves
`4ħ²(τφ'' + (m+1)φ') = (κ - e^{-τ})φ`.  With `v(y) = e^{my} φ(e^{2y})` this is `ħ² v'' = p v`,
`p = (mħ)² + κτ - τe^{-τ}`, `τ = e^{2y}`; as `v' → 0` at `-∞`, `v` stays positive if `p ≥ 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G5

/-! ### Power series with infinite radius of convergence -/

/-- `|a_j| R^j` is bounded for every `R`. -/
def Fast (a : ℕ → ℂ) : Prop := ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ j, ‖a j‖ * R ^ j ≤ C

/-- The coefficients of the derivative. -/
def dcof (a : ℕ → ℂ) (j : ℕ) : ℂ := (j + 1) * a (j + 1)

theorem dcof_bound {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (h : ∀ j, ‖a j‖ * (2 * R) ^ j ≤ C) (j : ℕ) :
    ‖dcof a j‖ * R ^ j ≤ C / R := by
  have h1 := h (j + 1)
  have h2 : ((j : ℝ) + 1) ≤ 2 ^ (j + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
  have h3 : ‖dcof a j‖ = (j + 1) * ‖a (j + 1)‖ := by
    rw [dcof, norm_mul]; congr 1; exact_mod_cast Complex.norm_natCast (j + 1)
  rw [h3, le_div_iff₀ hR]
  calc (j + 1) * ‖a (j + 1)‖ * R ^ j * R = (j + 1) * (‖a (j + 1)‖ * R ^ (j + 1)) := by ring
    _ ≤ 2 ^ (j + 1) * (‖a (j + 1)‖ * R ^ (j + 1)) := by gcongr
    _ = ‖a (j + 1)‖ * (2 * R) ^ (j + 1) := by rw [mul_pow]; ring
    _ ≤ C := h1

theorem fast_dcof {a : ℕ → ℂ} (h : Fast a) : Fast (dcof a) := fun R hR =>
  let ⟨C, hC⟩ := h (2 * R) (by positivity)
  ⟨C / R, dcof_bound hR hC⟩

theorem term_bound {a : ℕ → ℂ} {R C : ℝ} (h : ∀ j, ‖a j‖ * (2 * R) ^ j ≤ C) {τ : ℂ}
    (hτ : ‖τ‖ ≤ R) (j : ℕ) : ‖a j * τ ^ j‖ ≤ C * (1 / 2) ^ j := by
  have h1 := h j
  rw [norm_mul, norm_pow]
  calc ‖a j‖ * ‖τ‖ ^ j ≤ ‖a j‖ * R ^ j := by gcongr
    _ = ‖a j‖ * (2 * R) ^ j * (1 / 2) ^ j := by rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ C * (1 / 2) ^ j := by gcongr

theorem summable_half (C : ℝ) : Summable fun j : ℕ => C * (1 / 2 : ℝ) ^ j :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

theorem Fast.summable {a : ℕ → ℂ} (h : Fast a) (τ : ℂ) : Summable fun j => ‖a j * τ ^ j‖ := by
  have hR : 0 < ‖τ‖ + 1 := by positivity
  obtain ⟨C, hC⟩ := h (2 * (‖τ‖ + 1)) (by positivity)
  exact (summable_half C).of_nonneg_of_le (fun _ => norm_nonneg _)
    (term_bound hC (by linarith))

theorem Fast.hasDerivAt {a : ℕ → ℂ} (h : Fast a) (τ : ℂ) :
    HasDerivAt (fun τ : ℂ => ∑' j, a j * τ ^ j) (∑' j, dcof a j * τ ^ j) τ := by
  have hR : 0 < ‖τ‖ + 1 := by positivity
  obtain ⟨C, hC⟩ := h (2 * (‖τ‖ + 1)) (by positivity)
  have hd (i : ℕ) : DifferentiableOn ℂ (fun τ : ℂ => a i * τ ^ i) (Metric.ball 0 (‖τ‖ + 1)) := by
    fun_prop
  have hb (i : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (‖τ‖ + 1)) :
      ‖a i * w ^ i‖ ≤ C * (1 / 2) ^ i :=
    term_bound hC (mem_ball_zero_iff.1 hw).le i
  have hτ : τ ∈ Metric.ball (0 : ℂ) (‖τ‖ + 1) := by simp
  have h1 := (Complex.differentiableOn_tsum_of_summable_norm (summable_half C) hd Metric.isOpen_ball
    hb).differentiableAt (Metric.isOpen_ball.mem_nhds hτ)
  have h2 := Complex.hasSum_deriv_of_summable_norm (summable_half C) hd Metric.isOpen_ball hb hτ
  have h3 : ∑' j, dcof a j * τ ^ j = deriv (fun τ : ℂ => ∑' j, a j * τ ^ j) τ := by
    rw [← h2.tsum_eq, h2.summable.tsum_eq_zero_add]
    simp only [deriv_const_mul_field, deriv_pow_field, dcof]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, add_tsub_cancel_right,
      Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun j => by ring
  rw [h3]
  exact h1.hasDerivAt

theorem Fast.deriv_eq {a : ℕ → ℂ} (h : Fast a) :
    deriv (fun τ : ℂ => ∑' j, a j * τ ^ j) = fun τ => ∑' j, dcof a j * τ ^ j :=
  funext fun τ => (h.hasDerivAt τ).deriv

/-- Joint continuity of a family of power series. -/
theorem continuous_series {a : ℝ → ℕ → ℂ} (ha : ∀ j, Continuous fun κ => a κ j)
    (h : ∀ M R : ℝ, 0 < R → ∃ C : ℝ, ∀ κ, |κ| ≤ M → ∀ j, ‖a κ j‖ * R ^ j ≤ C) :
    Continuous fun p : ℝ × ℂ => ∑' j, a p.1 j * p.2 ^ j := by
  rw [continuous_iff_continuousAt]
  rintro ⟨κ, τ⟩
  have hR : 0 < ‖τ‖ + 1 := by positivity
  obtain ⟨C, hC⟩ := h (|κ| + 1) (2 * (‖τ‖ + 1)) (by positivity)
  let U : Set (ℝ × ℂ) := {p | |p.1| < |κ| + 1 ∧ ‖p.2‖ < ‖τ‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hc : ContinuousOn (fun p : ℝ × ℂ => ∑' j, a p.1 j * p.2 ^ j) U := by
    refine continuousOn_tsum (fun j => ?_) (summable_half C) fun j p hp =>
      term_bound (hC p.1 hp.1.le) hp.2.le j
    exact (((ha j).comp continuous_fst).mul (continuous_snd.pow j)).continuousOn
  exact hc.continuousAt (hU.mem_nhds ⟨by simp, by simp⟩)

/-! ### The coefficients of `φ` -/

theorem cof_succ (m ħ κ : ℝ) (j : ℕ) : cof m ħ κ (j + 1) = (κ * cof m ħ κ j -
    ∑ i ∈ Finset.range (j + 1), (-1) ^ i / i.factorial * cof m ħ κ (j - i)) /
      (4 * ħ ^ 2 * (j + 1) * (j + 1 + m)) := by
  rw [cof, Fin.sum_univ_eq_sum_range (fun i => (-1) ^ i / i.factorial * cof m ħ κ (j - i)) (j + 1)]

theorem continuous_cof (m ħ : ℝ) (j : ℕ) : Continuous fun κ => cof m ħ κ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simpa only [cof] using continuous_const
    · simp only [cof_succ]
      refine Continuous.div_const (Continuous.sub (continuous_id.mul (ih j (by lia))) ?_) _
      exact continuous_finsetSum _ fun i _ => (ih (j - i) (by lia)).const_mul _

/-- `|a_j| R^j` is bounded, uniformly for bounded `κ`. -/
theorem cof_bound {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (M R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ κ, |κ| ≤ M → ∀ j, |cof m ħ κ j| * R ^ j ≤ C := by
  rcases lt_or_ge M 0 with hM | hM
  · exact ⟨0, fun κ hκ => absurd ((abs_nonneg κ).trans hκ) (not_le.2 hM)⟩
  set K := R * (M + Real.exp R) / (4 * ħ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  let s : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) ^ 2
  have hs : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hmono : Monotone s := fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hij) fun _ _ _ => by positivity
  refine ⟨Real.exp (K * ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2), fun κ hκ j => ?_⟩
  suffices H : |cof m ħ κ j| * R ^ j ≤ Real.exp (K * s j) by
    refine H.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK0))
    exact hs.sum_le_tsum _ fun _ _ => by positivity
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp [cof, s]
    set E := Real.exp (K * s j) with hE
    have ih' (i : ℕ) (hi : i ≤ j) : |cof m ħ κ i| * R ^ i ≤ E := (ih i (by lia)).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmono hi) hK0))
    have hsum : |∑ i ∈ Finset.range (j + 1), (-1) ^ i / i.factorial * cof m ħ κ (j - i)| * R ^ j ≤
        Real.exp R * E := by
      calc _ ≤ (∑ i ∈ Finset.range (j + 1), |(-1) ^ i / i.factorial * cof m ħ κ (j - i)|) * R ^ j :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ i ∈ Finset.range (j + 1),
            R ^ i / i.factorial * (|cof m ħ κ (j - i)| * R ^ (j - i)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have : R ^ j = R ^ i * R ^ (j - i) := by
              rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; lia
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, this]; ring
        _ ≤ ∑ i ∈ Finset.range (j + 1), R ^ i / i.factorial * E :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih' _ (by lia)) (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), R ^ i / i.factorial) * E := (Finset.sum_mul ..).symm
        _ ≤ Real.exp R * E := mul_le_mul_of_nonneg_right
            (Real.sum_le_exp_of_nonneg hR.le _) (Real.exp_pos _).le
    have hD : 4 * ħ ^ 2 * ((j : ℝ) + 1) ^ 2 ≤ 4 * ħ ^ 2 * (j + 1) * (j + 1 + m) := by
      rw [pow_two ((j : ℝ) + 1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hD0 : 0 < 4 * ħ ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
    have hnum : |κ * cof m ħ κ j - ∑ i ∈ Finset.range (j + 1),
        (-1) ^ i / i.factorial * cof m ħ κ (j - i)| * R ^ (j + 1) ≤ R * (M + Real.exp R) * E := by
      have h1 := abs_sub (κ * cof m ħ κ j) (∑ i ∈ Finset.range (j + 1),
        (-1) ^ i / i.factorial * cof m ħ κ (j - i))
      have h2 : |κ * cof m ħ κ j| * R ^ j ≤ M * E := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul hκ (ih' j le_rfl) (by positivity) hM
      calc _ ≤ (|κ * cof m ħ κ j| + |∑ i ∈ Finset.range (j + 1),
            (-1) ^ i / i.factorial * cof m ħ κ (j - i)|) * R ^ (j + 1) := by gcongr
        _ = R * (|κ * cof m ħ κ j| * R ^ j + |∑ i ∈ Finset.range (j + 1),
            (-1) ^ i / i.factorial * cof m ħ κ (j - i)| * R ^ j) := by ring
        _ ≤ R * (M * E + Real.exp R * E) := by gcongr
        _ = _ := by ring
    rw [cof_succ, abs_div, abs_of_pos (hD0.trans_le hD), div_mul_eq_mul_div]
    calc _ ≤ R * (M + Real.exp R) * E / (4 * ħ ^ 2 * ((j : ℝ) + 1) ^ 2) :=
          div_le_div₀ (by positivity) hnum hD0 hD
      _ = K * (1 / ((j : ℝ) + 1) ^ 2) * E := by rw [hK]; field_simp
      _ ≤ Real.exp (K * (1 / ((j : ℝ) + 1) ^ 2)) * E := by
          gcongr; linarith [Real.add_one_le_exp (K * (1 / ((j : ℝ) + 1) ^ 2))]
      _ = Real.exp (K * s (j + 1)) := by
          rw [hE, ← Real.exp_add]; congr 1; simp only [s, Finset.sum_range_succ]; ring

theorem cof_bound' {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (M R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ κ, |κ| ≤ M → ∀ j, ‖(cof m ħ κ j : ℂ)‖ * R ^ j ≤ C := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using cof_bound hm hħ M R hR

theorem fast_cof {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) : Fast fun j => (cof m ħ κ j : ℂ) :=
  fun R hR => let ⟨C, hC⟩ := cof_bound' hm hħ |κ| R hR; ⟨C, hC κ le_rfl⟩

theorem hasDerivAt_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) (τ : ℂ) :
    HasDerivAt (phi m ħ κ) (deriv (phi m ħ κ) τ) τ :=
  ((fast_cof hm hħ κ).hasDerivAt τ).differentiableAt.hasDerivAt

theorem deriv_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    deriv (phi m ħ κ) = fun τ => ∑' j, dcof (fun j => (cof m ħ κ j : ℂ)) j * τ ^ j :=
  (fast_cof hm hħ κ).deriv_eq

theorem deriv_deriv_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    deriv (deriv (phi m ħ κ)) =
      fun τ => ∑' j, dcof (dcof (fun j => (cof m ħ κ j : ℂ))) j * τ ^ j := by
  rw [deriv_phi hm hħ]; exact (fast_dcof (fast_cof hm hħ κ)).deriv_eq

theorem hasDerivAt_deriv_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) (τ : ℂ) :
    HasDerivAt (deriv (phi m ħ κ)) (deriv (deriv (phi m ħ κ)) τ) τ := by
  rw [deriv_deriv_phi hm hħ, deriv_phi hm hħ]; exact (fast_dcof (fast_cof hm hħ κ)).hasDerivAt τ

theorem phi_zero (m ħ κ : ℝ) : phi m ħ κ 0 = 1 := by
  rw [phi, tsum_eq_single 0 fun j hj => by simp [hj]]; simp [cof]

theorem phi_ode {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) (τ : ℂ) :
    4 * ħ ^ 2 * (τ * deriv (deriv (phi m ħ κ)) τ + (m + 1) * deriv (phi m ħ κ) τ) =
      (κ - Complex.exp (-τ)) * phi m ħ κ τ := by
  set a : ℕ → ℂ := fun j => (cof m ħ κ j : ℂ) with ha
  have hf : Fast a := fast_cof hm hħ κ
  have s0 := (hf.summable τ).of_norm
  have s1 := ((fast_dcof hf).summable τ).of_norm
  have s2 := ((fast_dcof (fast_dcof hf)).summable τ).of_norm
  -- `τ φ''`
  have e2 : τ * ∑' j, dcof (dcof a) j * τ ^ j = ∑' j : ℕ, j * dcof a j * τ ^ j := by
    have s2' : Summable fun j : ℕ => (j : ℂ) * dcof a j * τ ^ j := by
      refine (summable_nat_add_iff 1).1 ((s2.mul_left τ).congr fun j => ?_)
      simp only [dcof]; push_cast; ring
    rw [s2'.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    exact tsum_congr fun j => by simp only [dcof]; push_cast; ring
  have s2' : Summable fun j : ℕ => (j : ℂ) * dcof a j * τ ^ j := by
    refine (summable_nat_add_iff 1).1 ((s2.mul_left τ).congr fun j => ?_)
    simp only [dcof]; push_cast; ring
  -- `e^{-τ} φ`
  have hexp : Complex.exp (-τ) = ∑' i : ℕ, (-τ) ^ i / i.factorial := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hes : Summable fun i : ℕ => ‖(-τ) ^ i / (i.factorial : ℂ)‖ :=
    NormedSpace.norm_expSeries_div_summable (-τ)
  have e0 : Complex.exp (-τ) * ∑' j, a j * τ ^ j = ∑' j : ℕ,
      (∑ i ∈ Finset.range (j + 1), (-1) ^ i / (i.factorial : ℂ) * a (j - i)) * τ ^ j := by
    rw [hexp, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hes (hf.summable τ)]
    refine tsum_congr fun j => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : τ ^ j = τ ^ i * τ ^ (j - i) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; lia
    rw [this, neg_pow]; ring
  have se : Summable fun j : ℕ =>
      (∑ i ∈ Finset.range (j + 1), (-1) ^ i / (i.factorial : ℂ) * a (j - i)) * τ ^ j := by
    refine (summable_norm_sum_mul_range_of_summable_norm hes (hf.summable τ)).of_norm.congr
      fun j => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : τ ^ j = τ ^ i * τ ^ (j - i) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; lia
    rw [this, neg_pow]; ring
  rw [deriv_deriv_phi hm hħ, deriv_phi hm hħ, sub_mul]
  change 4 * (ħ : ℂ) ^ 2 * (τ * ∑' j, dcof (dcof a) j * τ ^ j + (m + 1) * ∑' j, dcof a j * τ ^ j) =
    κ * (∑' j, a j * τ ^ j) - Complex.exp (-τ) * ∑' j, a j * τ ^ j
  rw [e2, e0, ← tsum_mul_left, ← tsum_mul_left, ← s2'.tsum_add (s1.mul_left _), ← tsum_mul_left,
    ← (s0.mul_left _).tsum_sub se]
  refine tsum_congr fun j => ?_
  have hD : 4 * ħ ^ 2 * ((j : ℝ) + 1) * (j + 1 + m) ≠ 0 := by positivity
  have h1 := cof_succ m ħ κ j
  rw [eq_div_iff hD] at h1
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) h1
  push_cast at h2
  simp only [dcof, ha]
  linear_combination (τ ^ j) * h2

theorem phi_ofReal (m ħ κ t : ℝ) : phi m ħ κ t = ((∑' j, cof m ħ κ j * t ^ j : ℝ) : ℂ) := by
  rw [phi, Complex.ofReal_tsum]; exact tsum_congr fun j => by push_cast; ring

theorem deriv_phi_ofReal {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ t : ℝ) :
    deriv (phi m ħ κ) t = ((∑' j : ℕ, (j + 1) * cof m ħ κ (j + 1) * t ^ j : ℝ) : ℂ) := by
  rw [deriv_phi hm hħ, Complex.ofReal_tsum]
  exact tsum_congr fun j => by simp only [dcof]; push_cast; ring

theorem phi_im (m ħ κ t : ℝ) : (phi m ħ κ t).im = 0 := by
  rw [phi_ofReal]; exact Complex.ofReal_im _

theorem continuous_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) :
    Continuous fun p : ℝ × ℂ => phi m ħ p.1 p.2 :=
  continuous_series (a := fun κ j => (cof m ħ κ j : ℂ))
    (fun j => Complex.continuous_ofReal.comp (continuous_cof m ħ j)) (cof_bound' hm hħ)

theorem continuous_deriv_phi {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) :
    Continuous fun p : ℝ × ℂ => deriv (phi m ħ p.1) p.2 := by
  simp only [deriv_phi hm hħ]
  refine continuous_series (a := fun κ => dcof fun j => (cof m ħ κ j : ℂ)) (fun j => ?_) ?_
  · exact (Complex.continuous_ofReal.comp (continuous_cof m ħ (j + 1))).const_mul _
  · intro M R hR
    obtain ⟨C, hC⟩ := cof_bound' hm hħ M (2 * R) (by positivity)
    exact ⟨C / R, fun κ hκ => dcof_bound hR (hC κ hκ)⟩

/-! ### The equation on the line -/

/-- `v(y) = e^{my} φ(e^{2y})`. -/
noncomputable def vv (m ħ κ y : ℝ) : ℝ := Real.exp (m * y) * (phi m ħ κ (Real.exp (2 * y) : ℝ)).re

/-- `v'`. -/
noncomputable def dv (m ħ κ y : ℝ) : ℝ := Real.exp (m * y) *
  (m * (phi m ħ κ (Real.exp (2 * y) : ℝ)).re +
    2 * Real.exp (2 * y) * (deriv (phi m ħ κ) (Real.exp (2 * y) : ℝ)).re)

/-- `p = (mħ)² + κτ - τe^{-τ}`, `τ = e^{2y}`. -/
noncomputable def pr (m ħ κ y : ℝ) : ℝ :=
  (m * ħ) ^ 2 + κ * Real.exp (2 * y) - Real.exp (2 * y) * Real.exp (-Real.exp (2 * y))

theorem hasDerivAt_exp_mul (c y : ℝ) :
    HasDerivAt (fun y => Real.exp (c * y)) (c * Real.exp (c * y)) y := by
  simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp

theorem hasDerivAt_vv {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ y : ℝ) :
    HasDerivAt (vv m ħ κ) (dv m ħ κ y) y := by
  have h1 := (hasDerivAt_phi hm hħ κ (Real.exp (2 * y) : ℝ)).real_of_complex
  have h2 := (h1.comp y (hasDerivAt_exp_mul 2 y))
  refine ((hasDerivAt_exp_mul m y).mul h2).congr_deriv ?_
  simp only [Function.comp_def, dv]; ring

theorem re_ode {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ t : ℝ) :
    4 * ħ ^ 2 * (t * (deriv (deriv (phi m ħ κ)) t).re + (m + 1) * (deriv (phi m ħ κ) t).re) =
      (κ - Real.exp (-t)) * (phi m ħ κ t).re := by
  have h := congrArg Complex.re (phi_ode hm hħ κ t)
  have e1 : (4 * (ħ : ℂ) ^ 2) = ((4 * ħ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((κ : ℂ) - Complex.exp (-(t : ℂ))) = ((κ - Real.exp (-t) : ℝ) : ℂ) := by push_cast; ring
  rwa [e1, e2, e3, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h

theorem hasDerivAt_dv {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ y : ℝ) :
    HasDerivAt (dv m ħ κ) (pr m ħ κ y / ħ ^ 2 * vv m ħ κ y) y := by
  have h1 := (hasDerivAt_phi hm hħ κ (Real.exp (2 * y) : ℝ)).real_of_complex.comp y
    (hasDerivAt_exp_mul 2 y)
  have h2 := (hasDerivAt_deriv_phi hm hħ κ (Real.exp (2 * y) : ℝ)).real_of_complex.comp y
    (hasDerivAt_exp_mul 2 y)
  have h3 := re_ode hm hħ κ (Real.exp (2 * y))
  refine ((hasDerivAt_exp_mul m y).mul ((h1.const_mul m).add
    (((hasDerivAt_exp_mul 2 y).const_mul 2).mul h2))).congr_deriv ?_
  simp only [Function.comp_def, pr, vv, Pi.add_apply, Pi.mul_apply]
  generalize Real.exp (2 * y) = t at h3 ⊢
  field_simp
  linear_combination t * h3

theorem tendsto_sq_atBot : Tendsto (fun y : ℝ => Real.exp (2 * y)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos two_pos).2 tendsto_id)

theorem tendsto_phi_atBot {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    Tendsto (fun y : ℝ => (phi m ħ κ (Real.exp (2 * y) : ℝ)).re) atBot (𝓝 1) := by
  have h : Continuous fun t : ℝ => (phi m ħ κ t).re :=
    Complex.continuous_re.comp ((continuous_phi hm hħ).comp (by fun_prop :
      Continuous fun t : ℝ => (κ, (t : ℂ))))
  have := (h.tendsto 0).comp tendsto_sq_atBot
  simpa [Function.comp_def, phi_zero] using this

theorem tendsto_dphi_atBot {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    Tendsto (fun y : ℝ => 2 * Real.exp (2 * y) * (deriv (phi m ħ κ) (Real.exp (2 * y) : ℝ)).re)
      atBot (𝓝 0) := by
  have h : Continuous fun t : ℝ => 2 * t * (deriv (phi m ħ κ) t).re :=
    (by fun_prop : Continuous fun t : ℝ => 2 * t).mul
    (Complex.continuous_re.comp ((continuous_deriv_phi hm hħ).comp (by fun_prop :
      Continuous fun t : ℝ => (κ, (t : ℂ)))))
  have := (h.tendsto 0).comp tendsto_sq_atBot
  simpa [Function.comp_def] using this

/-- `v` is positive near `-∞`. -/
theorem vv_pos_atBot {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    ∀ᶠ y in atBot, 0 < vv m ħ κ y := by
  filter_upwards [(tendsto_phi_atBot hm hħ κ).eventually (lt_mem_nhds one_pos)] with y hy
  exact mul_pos (Real.exp_pos _) hy

/-- `v'/v → m` at `-∞`. -/
theorem tendsto_dv_div_vv {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    Tendsto (fun y => dv m ħ κ y / vv m ħ κ y) atBot (𝓝 m) := by
  have h1 := tendsto_phi_atBot hm hħ κ
  have h := ((h1.const_mul m).add (tendsto_dphi_atBot hm hħ κ)).div h1 one_ne_zero
  rw [mul_one, add_zero, div_one] at h
  refine h.congr fun y => ?_
  simp only [dv, vv, Pi.div_apply]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- `v' → 0` at `-∞`. -/
theorem tendsto_dv {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ : ℝ) :
    Tendsto (dv m ħ κ) atBot (𝓝 0) := by
  rcases hm.eq_or_lt with rfl | hm'
  · refine (tendsto_dphi_atBot le_rfl hħ κ).congr fun y => ?_
    rw [dv, zero_mul, zero_mul, Real.exp_zero, one_mul, zero_add]
  · have h1 := (tendsto_phi_atBot hm hħ κ).const_mul m
    have h2 : Tendsto (fun y : ℝ => Real.exp (m * y)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hm').2 tendsto_id)
    have h3 := h2.mul (h1.add (tendsto_dphi_atBot hm hħ κ))
    rw [zero_mul] at h3
    exact h3

/-- If `p ≥ 0`, then `v > 0`. -/
theorem vv_pos {m ħ κ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (hp : ∀ y, 0 ≤ pr m ħ κ y) (y : ℝ) :
    0 < vv m ħ κ y := by
  have cv : Continuous (vv m ħ κ) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_vv hm hħ κ y).continuousAt
  have cd : Continuous (dv m ħ κ) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_dv hm hħ κ y).continuousAt
  by_contra hy
  let A : Set ℝ := {y | vv m ħ κ y ≤ 0}
  have hA : A.Nonempty := ⟨y, not_lt.1 hy⟩
  have hAc : IsClosed A := isClosed_le cv continuous_const
  obtain ⟨B, hB⟩ := eventually_atBot.1 (vv_pos_atBot hm hħ κ)
  have hAb : BddBelow A := ⟨B, fun x hx => (not_le.1 fun h => absurd (hB x h) (not_lt.2 hx)).le⟩
  set z := sInf A
  have hz : vv m ħ κ z ≤ 0 := hAc.csInf_mem hA hAb
  have hpos (x : ℝ) (hx : x < z) : 0 < vv m ħ κ x := not_le.1 fun h => notMem_of_lt_csInf hx hAb h
  have mono1 : MonotoneOn (dv m ħ κ) (Iic z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic z) cd.continuousOn
      (fun x _ => (hasDerivAt_dv hm hħ κ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_dv hm hħ κ x).deriv]
    exact mul_nonneg (div_nonneg (hp x) (by positivity)) (hpos x hx).le
  have hdv (x : ℝ) (hx : x ≤ z) : 0 ≤ dv m ħ κ x := by
    refine le_of_tendsto (tendsto_dv hm hħ κ) ?_
    filter_upwards [eventually_le_atBot x] with w hw using mono1 (hw.trans hx) hx hw
  have mono2 : MonotoneOn (vv m ħ κ) (Iic z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic z) cv.continuousOn
      (fun x _ => (hasDerivAt_vv hm hħ κ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_vv hm hħ κ x).deriv]
    exact hdv x (mem_Iio.1 hx).le
  have h1 := mono2 (show z - 1 ∈ Iic z by simp) (mem_Iic.2 le_rfl) (by linarith)
  linarith [hpos (z - 1) (by linarith)]

/-- Uniqueness: `v` and `v'` have no common zero. -/
theorem dv_ne_zero {m ħ κ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) {y : ℝ} (h : vv m ħ κ y = 0) :
    dv m ħ κ y ≠ 0 := by
  intro h'
  obtain ⟨B, hB⟩ := eventually_atBot.1 (vv_pos_atBot hm hħ κ)
  set x := min B (y - 1)
  have hxy : x ≤ y := (min_le_right _ _).trans (by linarith)
  have cp : Continuous (pr m ħ κ) := by unfold pr; fun_prop
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x y)
    (cp.div_const (ħ ^ 2)).continuousOn
  let F : ℝ → ℝ × ℝ := fun t => (vv m ħ κ t, dv m ħ κ t)
  let w : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q => (q.2, pr m ħ κ t / ħ ^ 2 * q.1)
  have hF (t : ℝ) : HasDerivAt F (w t (F t)) t :=
    (hasDerivAt_vv hm hħ κ t).prodMk (hasDerivAt_dv hm hħ κ t)
  have hw (t : ℝ) (ht : t ∈ Ioc x y) :
      LipschitzOnWith (max 1 P.toNNReal) (w t) (univ : Set (ℝ × ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun q _ q' _ => ?_
    have hP' := hP t (Ioc_subset_Icc_self ht)
    have hP0 : 0 ≤ P := (norm_nonneg _).trans hP'
    simp only [w, Prod.dist_eq, Real.dist_eq, NNReal.coe_max, NNReal.coe_one,
      Real.coe_toNNReal _ hP0]
    have a1 := le_max_left |q.1 - q'.1| |q.2 - q'.2|
    have a2 := le_max_right |q.1 - q'.1| |q.2 - q'.2|
    have a0 : 0 ≤ max |q.1 - q'.1| |q.2 - q'.2| := (abs_nonneg _).trans a1
    refine max_le ?_ ?_
    · calc |q.2 - q'.2| ≤ 1 * max |q.1 - q'.1| |q.2 - q'.2| := by rwa [one_mul]
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hP'.trans (le_max_right _ _)) a1 (abs_nonneg _) (by positivity)
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have huniq := ODE_solution_unique_of_mem_Icc_left (v := w) (s := fun _ => univ) (f := F)
    (g := fun _ => 0) (a := x) (b := y) hw cF.continuousOn
    (fun t _ => (hF t).hasDerivWithinAt) (fun _ _ => trivial) continuousOn_const
    (fun t _ => (hasDerivWithinAt_const t (Iic t) (0 : ℝ × ℝ)).congr_deriv (by simp [w]; rfl))
    (fun _ _ => trivial) (by simp [F, h, h'])
  have h1 := congrArg Prod.fst (huniq (left_mem_Icc.2 hxy))
  exact (hB x (min_le_left _ _)).ne' h1

theorem exp_half_log {t : ℝ} (ht : 0 < t) : Real.exp (2 * (Real.log t / 2)) = t := by
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log ht]

end G5

open G5

/-- If `p ≥ 0` on the half-line, there is no zero. -/
theorem phi_pos_of_nonneg {m ħ κ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ)
    (hp : ∀ τ : ℝ, 0 < τ → 0 ≤ (m * ħ) ^ 2 + κ * τ - τ * Real.exp (-τ)) {t : ℝ} (ht : 0 ≤ t) :
    0 < (phi m ħ κ t).re := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [phi_zero]
  have h := vv_pos hm hħ (κ := κ) (fun y => hp _ (Real.exp_pos (2 * y))) (Real.log t / 2)
  rw [vv, exp_half_log ht] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem deriv_phi_im {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) (κ t : ℝ) :
    (deriv (phi m ħ κ) t).im = 0 := by
  rw [deriv_phi_ofReal hm hħ]; exact Complex.ofReal_im _

/-- The zeros on the half-line are simple. -/
theorem deriv_phi_ne_zero {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) {κ t : ℝ} (ht : 0 < t)
    (h : phi m ħ κ t = 0) : deriv (phi m ħ κ) t ≠ 0 := by
  intro h'
  refine dv_ne_zero hm hħ (κ := κ) (y := Real.log t / 2) ?_ ?_
  · rw [vv, exp_half_log ht, h]; simp
  · rw [dv, exp_half_log ht, h, h']; simp

/-- A4.  The regular solution: `φ` is entire, `φ(0) = 1`, it solves the radial equation, is real on
the real axis, depends continuously on `(κ, τ)` with its derivative, and `φ > 0` on `[0,∞)` for
`κ = 1`. -/
theorem phi_facts {m ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) :
    (∀ κ, Differentiable ℂ (phi m ħ κ)) ∧ (∀ κ, phi m ħ κ 0 = 1) ∧
    (∀ κ τ, 4 * ħ ^ 2 * (τ * deriv (deriv (phi m ħ κ)) τ + (m + 1) * deriv (phi m ħ κ) τ) =
      (κ - Complex.exp (-τ)) * phi m ħ κ τ) ∧
    (∀ κ (t : ℝ), (phi m ħ κ t).im = 0) ∧ (Continuous fun p : ℝ × ℂ => phi m ħ p.1 p.2) ∧
    (Continuous fun p : ℝ × ℂ => deriv (phi m ħ p.1) p.2) ∧
    ∀ t : ℝ, 0 ≤ t → 0 < (phi m ħ 1 t).re := by
  refine ⟨fun κ τ => (hasDerivAt_phi hm hħ κ τ).differentiableAt, phi_zero m ħ, phi_ode hm hħ,
    phi_im m ħ, continuous_phi hm hħ, continuous_deriv_phi hm hħ, fun t ht => ?_⟩
  refine phi_pos_of_nonneg hm hħ (fun τ hτ => ?_) ht
  have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [sq_nonneg (m * ħ)]

end NextOrder.Fourth.Gauss

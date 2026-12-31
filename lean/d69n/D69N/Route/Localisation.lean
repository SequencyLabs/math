/-
D69N formalization, the route to `WitnessHartree`: node A4, localisation.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Cutoff
public import D69N.Foundations.SmoothState
public import D69N.Route.Statements
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Node A4: localisation (Ismagilov, Morgan, Simon) for several balls

**The partition** (`A4.exists_partition`).  With `θ = cutoffProfile` (`1` on the unit ball, `0`
outside the ball of radius `2`) let `P = sin(½π θ(2z))` and `Q = cos(½π θ(2z))`, and

`χ_i(x) = P((x - y_i)/b)`,  `χ_none(x) = ∏_i Q((x - y_i)/b)`.

For centres at mutual distance `≥ 4b` there is, near every point, at most one site whose functions
are not constant (`A4.exists_site`).  This gives `∑_o χ_o² = 1` and `∑_o |∇χ_o|² ≤ A₀/b²`.  Where
`χ_i = 1` every `χ_o` has an extremum, so its gradient vanishes, also on the closed ball.

**The formula**, for every partition `χ` and every group `S` of electrons.  For an assignment `lab`
let `X_lab(x) = ∏_j χ_{lab j}(x_j)` (`A4.wt`), so that `Ψ_lab = X_lab Ψ`.  Products of sums give

`∑_lab X_lab² = 1`,  `∑_lab X_lab ∂_{j,a} X_lab = 0`,
`∑_lab (∂_{j,a} X_lab)² = ∑_o (∂_a χ_o(x_j))²`,

hence `∑_lab |∂_{j,a} Ψ_lab|² = |∂_{j,a} Ψ|² + ∑_o (∂_a χ_o(x_j))² |Ψ|²` (`A4.sum_norm_sq_comb`).

## Lemmas for other files

* `nSq_eq_sum_branch`: the norm identity;
* `kinOn_eq_sum_branch`, `formOn_eq_sum_branch`: the kinetic identity and the localisation formula
  for the energy of a group `S` of electrons (`S = univ` in the node);
* `smooth_branch`, `antisymmOn_branch`: the pieces are test functions, antisymmetric in each group;
* `mean_eq_sum_branch` (if `F |Ψ|²` is integrable) and `mean_branch` (`F` bounded and measurable):
  means are sums over the assignments;
* `sum_norm_sq_branch`, `norm_sq_branch_le`, `integrable_mul_branch`, `integral_eq_sum_branch`,
  `partialDeriv_branch`: pointwise forms, also for functions that are not smooth.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff Topology

namespace D69N

variable {n m : ℕ}

namespace A4

/-! ## Construction of the partition -/

/-- The profile `ζ(t) = sin(½π s(t))` with `s(t) = S((4 - (2t)²)/3)`, where `S` is the
smooth step `Real.smoothTransition`: `s = 1` for `t ≤ ½` and `s = 0` for `t ≥ 1` (`0 ≤ t`). -/
noncomputable def zeta (t : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * Real.smoothTransition ((4 - (2 * t) ^ 2) / 3))

/-- `P(z) = sin(½π θ(2z))`, the function of a site in units of `b`. -/
noncomputable def sinP (z : E3) : ℝ := Real.sin (Real.pi / 2 * cutoffProfile ((2 : ℝ) • z))

/-- `Q(z) = cos(½π θ(2z))`, the complementary function: `P² + Q² = 1`. -/
noncomputable def cosQ (z : E3) : ℝ := Real.cos (Real.pi / 2 * cutoffProfile ((2 : ℝ) • z))

theorem sinP_eq_zeta (z : E3) : sinP z = zeta ‖z‖ := by
  rw [sinP, zeta, cutoffProfile, norm_smul, Real.norm_of_nonneg zero_le_two]

theorem contDiff_sinP : ContDiff ℝ ∞ sinP :=
  Real.contDiff_sin.comp (contDiff_const.mul
    (cutoffProfile_contDiff.comp (contDiff_id.const_smul (2 : ℝ))))

theorem contDiff_cosQ : ContDiff ℝ ∞ cosQ :=
  Real.contDiff_cos.comp (contDiff_const.mul
    (cutoffProfile_contDiff.comp (contDiff_id.const_smul (2 : ℝ))))

theorem angle_mem (z : E3) :
    Real.pi / 2 * cutoffProfile ((2 : ℝ) • z) ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨mul_nonneg Real.pi_div_two_pos.le (cutoffProfile_nonneg _),
    mul_le_of_le_one_right Real.pi_div_two_pos.le (cutoffProfile_le_one _)⟩

theorem sinP_nonneg (z : E3) : 0 ≤ sinP z :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem z).1
    ((angle_mem z).2.trans (half_le_self Real.pi_pos.le))

theorem cosQ_nonneg (z : E3) : 0 ≤ cosQ z :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    ((neg_nonpos.2 Real.pi_div_two_pos.le).trans (angle_mem z).1) (angle_mem z).2

theorem cosQ_sq_add (z : E3) : cosQ z ^ 2 + sinP z ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem cutoff_two_eq_zero {z : E3} (h : 1 ≤ ‖z‖) : cutoffProfile ((2 : ℝ) • z) = 0 := by
  apply cutoffProfile_eq_zero
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith

theorem sinP_eq_zero {z : E3} (h : 1 ≤ ‖z‖) : sinP z = 0 := by
  rw [sinP, cutoff_two_eq_zero h, mul_zero, Real.sin_zero]

theorem cosQ_eq_one {z : E3} (h : 1 ≤ ‖z‖) : cosQ z = 1 := by
  rw [cosQ, cutoff_two_eq_zero h, mul_zero, Real.cos_zero]

theorem sinP_eq_one {z : E3} (h : ‖z‖ ≤ 1 / 2) : sinP z = 1 := by
  rw [sinP, cutoffProfile_eq_one, mul_one, Real.sin_pi_div_two]
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith

/-- The gradients of `P` and `Q` are bounded by one constant. -/
theorem exists_fderiv_bound : ∃ M : ℝ, ∀ z,
    ‖fderiv ℝ sinP z‖ ≤ M ∧ ‖fderiv ℝ cosQ z‖ ≤ M := by
  have h1 : HasCompactSupport sinP :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz =>
      sinP_eq_zero (not_le.1 (by rwa [mem_closedBall_zero_iff] at hz)).le
  have h2 : HasCompactSupport fun z => cosQ z - 1 :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by
      rw [cosQ_eq_one (not_le.1 (by rwa [mem_closedBall_zero_iff] at hz)).le, sub_self]
  obtain ⟨M₁, hM₁⟩ := (contDiff_sinP.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h1.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := ((contDiff_cosQ.sub contDiff_const).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (h2.fderiv ℝ)
  refine ⟨max M₁ M₂, fun z => ⟨(hM₁ z).trans (le_max_left _ _), ?_⟩⟩
  have h := hM₂ z
  rw [fderiv_sub_const] at h
  exact h.trans (le_max_right _ _)

/-- The gradient of a function in units of `b`. -/
theorem norm_fderiv_scale_le {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {M b : ℝ} (hb : 0 < b)
    (hM : ∀ z, ‖fderiv ℝ f z‖ ≤ M) (y x : E3) :
    ‖fderiv ℝ (fun x => f (b⁻¹ • (x - y))) x‖ ≤ M / b := by
  have h1 : HasFDerivAt (fun x : E3 => b⁻¹ • (x - y)) (b⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
    ((hasFDerivAt_id x).sub_const y).const_smul b⁻¹
  have h2 : HasFDerivAt (fun x => f (b⁻¹ • (x - y))) _ x :=
    ((hf.differentiable (by simp) (b⁻¹ • (x - y))).hasFDerivAt).comp x h1
  rw [h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
    Real.norm_of_nonneg hb.le, inv_mul_eq_div]
  gcongr
  exact hM _

/-- The partition: `χ_i(x) = P((x - y_i)/b)` and `χ_none(x) = ∏_i Q((x - y_i)/b)`. -/
noncomputable def chi (b : ℝ) (y : Fin m → E3) : Option (Fin m) → E3 → ℝ
  | none => fun x => ∏ i, cosQ (b⁻¹ • (x - y i))
  | some i => fun x => sinP (b⁻¹ • (x - y i))

theorem norm_scale {b : ℝ} (hb : 0 < b) (x y : E3) : ‖b⁻¹ • (x - y)‖ = ‖x - y‖ / b := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hb.le, inv_mul_eq_div]

theorem chi_nonneg (b : ℝ) (y : Fin m → E3) (o : Option (Fin m)) (x : E3) : 0 ≤ chi b y o x := by
  cases o with
  | none => exact Finset.prod_nonneg fun _ _ => cosQ_nonneg _
  | some i => exact sinP_nonneg _

theorem contDiff_chi (b : ℝ) (y : Fin m → E3) (o : Option (Fin m)) : ContDiff ℝ ∞ (chi b y o) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : E3 => b⁻¹ • (x - y i) := fun i =>
    (contDiff_id.sub contDiff_const).const_smul b⁻¹
  cases o with
  | none => exact contDiff_prod fun i _ => contDiff_cosQ.comp (h i)
  | some i => exact contDiff_sinP.comp (h i)

/-- Near every point there is at most one ball: for a suitable `T` (a site or `none`) all sites
different from `T` have distance at least `b` from the points near `x`. -/
theorem exists_site {b : ℝ} (hb : 0 < b) {y : Fin m → E3}
    (hy : ∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) (x : E3) : ∃ T : Option (Fin m),
    ∀ᶠ x' in 𝓝 x, ∀ l, some l ≠ T → b ≤ ‖x' - y l‖ := by
  have hc : ∀ l, b < ‖x - y l‖ → ∀ᶠ x' in 𝓝 x, b ≤ ‖x' - y l‖ := fun l hl =>
    (((continuous_id.sub continuous_const).norm.tendsto x).eventually_const_lt hl).mono
      fun _ h => h.le
  by_cases h : ∃ i, ‖x - y i‖ < 2 * b
  · obtain ⟨i, hi⟩ := h
    refine ⟨some i, Filter.eventually_all.2 fun l => ?_⟩
    by_cases hl : l = i
    · exact Filter.Eventually.of_forall fun _ h => absurd (congrArg some hl) h
    · refine (hc l ?_).mono fun _ h _ => h
      have h1 := hy i l (Ne.symm hl)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (y i) x (y l)
      rw [norm_sub_rev (y i) x] at h2
      linarith
  · refine ⟨none, Filter.eventually_all.2 fun l => (hc l ?_).mono fun _ h _ => h⟩
    have h1 := not_lt.1 (not_exists.1 h l)
    linarith

/-- The functions of the partition at points far from all sites. -/
theorem chi_far {b : ℝ} (hb : 0 < b) {y : Fin m → E3} {x : E3}
    (h : ∀ l, b ≤ ‖x - y l‖) : chi b y none x = 1 ∧ ∀ l, chi b y (some l) x = 0 := by
  have h' : ∀ l, 1 ≤ ‖b⁻¹ • (x - y l)‖ := fun l => by
    rw [norm_scale hb, one_le_div hb]; exact h l
  exact ⟨Finset.prod_eq_one fun l _ => cosQ_eq_one (h' l), fun l => sinP_eq_zero (h' l)⟩

/-- The functions of the partition at points far from all sites except `i`. -/
theorem chi_near {b : ℝ} (hb : 0 < b) {y : Fin m → E3} {x : E3} {i : Fin m}
    (h : ∀ l, l ≠ i → b ≤ ‖x - y l‖) :
    chi b y none x = cosQ (b⁻¹ • (x - y i)) ∧ ∀ l, l ≠ i → chi b y (some l) x = 0 := by
  have h' : ∀ l, l ≠ i → 1 ≤ ‖b⁻¹ • (x - y l)‖ := fun l hl => by
    rw [norm_scale hb, one_le_div hb]; exact h l hl
  exact ⟨Fintype.prod_eq_single i fun l hl => cosQ_eq_one (h' l hl),
    fun l hl => sinP_eq_zero (h' l hl)⟩

theorem sum_chi_sq {b : ℝ} (hb : 0 < b) {y : Fin m → E3}
    (hy : ∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) (x : E3) : ∑ o, chi b y o x ^ 2 = 1 := by
  obtain ⟨T, hT⟩ := exists_site hb hy x
  have h := hT.self_of_nhds
  rw [Fintype.sum_option]
  cases T with
  | none =>
    obtain ⟨h1, h2⟩ := chi_far hb fun l => h l (Option.some_ne_none l)
    simp [h1, h2]
  | some i =>
    obtain ⟨h1, h2⟩ := chi_near hb fun l hl => h l fun e => hl (Option.some_injective _ e)
    rw [h1, Fintype.sum_eq_single i fun l hl => by rw [h2 l hl, zero_pow two_ne_zero]]
    exact cosQ_sq_add _

theorem sum_fderiv_chi_le {M b : ℝ} (hb : 0 < b)
    (hM : ∀ z, ‖fderiv ℝ sinP z‖ ≤ M ∧ ‖fderiv ℝ cosQ z‖ ≤ M) {y : Fin m → E3}
    (hy : ∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) (x : E3) :
    ∑ o, ‖fderiv ℝ (chi b y o) x‖ ^ 2 ≤ (2 * M ^ 2 + 1) / b ^ 2 := by
  obtain ⟨T, hT⟩ := exists_site hb hy x
  have hz : ∀ {f : E3 → ℝ} {c : ℝ}, (∀ᶠ x' in 𝓝 x, f x' = c) → fderiv ℝ f x = 0 := by
    intro f c hf
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := f) (f := fun _ => c) hf, fderiv_fun_const]
  rw [Fintype.sum_option]
  cases T with
  | none =>
    have h0 := hT.mono fun x' h => chi_far hb fun l => h l (Option.some_ne_none l)
    rw [hz (h0.mono fun _ h => h.1), Finset.sum_eq_zero fun l _ => by
      rw [hz (h0.mono fun _ h => h.2 l), norm_zero, zero_pow two_ne_zero], norm_zero,
      add_zero, zero_pow two_ne_zero]
    positivity
  | some i =>
    have h0 := hT.mono fun x' h => chi_near (i := i) hb fun l hl =>
      h l fun e => hl (Option.some_injective _ e)
    rw [Fintype.sum_eq_single i fun l hl => by
        rw [hz (h0.mono fun _ h => h.2 l hl), norm_zero, zero_pow two_ne_zero],
      Filter.EventuallyEq.fderiv_eq (h0.mono fun _ h => h.1)]
    have h1 := norm_fderiv_scale_le contDiff_cosQ hb (fun z => (hM z).2) (y i) x
    have h2 := norm_fderiv_scale_le contDiff_sinP hb (fun z => (hM z).1) (y i) x
    calc _ ≤ (M / b) ^ 2 + (M / b) ^ 2 := add_le_add
            (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      _ = (2 * M ^ 2) / b ^ 2 := by rw [div_pow]; ring
      _ ≤ _ := by gcongr; linarith

/-- Where one of the functions is `1` all gradients vanish: every `χ_o` has an extremum there. -/
theorem fderiv_eq_zero_of_eq_one {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ}
    (h0 : ∀ o x, 0 ≤ χ o x) (h1 : ∀ x, ∑ o, χ o x ^ 2 = 1) {x : E3} {i : ι} (hi : χ i x = 1)
    (o : ι) : fderiv ℝ (χ o) x = 0 := by
  classical
  by_cases ho : o = i
  · subst ho
    refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun x' => ?_)
    have h2 : χ o x' ^ 2 ≤ 1 := by
      rw [← h1 x']
      exact Finset.single_le_sum (f := fun o => χ o x' ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ o)
    rw [hi]
    exact (sq_le_one_iff₀ (h0 o x')).1 h2
  · have h2 : χ o x = 0 := by
      have h3 := h1 x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at h3
      have h4 : ∑ l ∈ Finset.univ.erase i, χ l x ^ 2 = 0 := by linarith
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h4 o
        (Finset.mem_erase.2 ⟨ho, Finset.mem_univ o⟩)
      exact pow_eq_zero_iff two_ne_zero |>.1 h5
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x' => ?_)
    rw [h2]
    exact h0 o x'

/-- **The partition.**  `chi b y` is a partition of unity for centres at mutual distance `≥ 4b`. -/
theorem isPartition_chi {M b : ℝ} (hb : 0 < b)
    (hM : ∀ z, ‖fderiv ℝ sinP z‖ ≤ M ∧ ‖fderiv ℝ cosQ z‖ ≤ M) {y : Fin m → E3}
    (hy : ∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) : IsPartition (2 * M ^ 2 + 1) b y (chi b y) := by
  have one : ∀ i x, ‖x - y i‖ ≤ b / 2 → chi b y (some i) x = 1 := fun i x h => by
    refine sinP_eq_one ?_
    rw [norm_scale hb, div_le_iff₀ hb]
    linarith
  exact
  { smooth := contDiff_chi b y
    sum_sq := sum_chi_sq hb hy
    supp := fun i x h => sinP_eq_zero (by rwa [norm_scale hb, one_le_div hb])
    one := one
    grad_le := sum_fderiv_chi_le hb hM hy
    grad_zero := fun i x h =>
      fderiv_eq_zero_of_eq_one (chi_nonneg b y) (sum_chi_sq hb hy) (one i x h) }

/-- **Existence of the partition, with one constant and one radial profile for all sites.** -/
theorem exists_partition : ∃ (A₀ : ℝ) (ζ : ℝ → ℝ), 0 < A₀ ∧
    ∀ (m : ℕ) (y : Fin m → E3) (b : ℝ), 0 < b →
      (∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) → ∃ χ, IsPartition A₀ b y χ ∧
        (∀ i x, χ (some i) x = ζ (‖x - y i‖ / b)) ∧ ∀ o x, 0 ≤ χ o x := by
  obtain ⟨M, hM⟩ := exists_fderiv_bound
  refine ⟨2 * M ^ 2 + 1, zeta, by positivity, fun m y b hb hy =>
    ⟨chi b y, isPartition_chi hb hM hy, fun i x => ?_, chi_nonneg b y⟩⟩
  rw [← norm_scale hb]
  exact sinP_eq_zeta _

/-! ## The weights of the assignments -/

/-- `X_lab(x) = ∏_j χ_{lab j}(x_j)`, the factor in front of `Ψ` in `branch χ lab Ψ`. -/
noncomputable def wt (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m)) (x : Pos n) : ℝ :=
  ∏ j, χ (lab j) (x j)

/-- `∂X_lab/∂x_{j,a}`: in the product the factor of electron `j` is differentiated. -/
noncomputable def dwt (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) (x : Pos n) : ℝ :=
  ∏ l, if l = j then fderiv ℝ (χ (lab l)) (x l) (EuclideanSpace.single a 1) else χ (lab l) (x l)

variable {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}

theorem branch_eq (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m)) (Ψ : Wavefn n)
    (s : Spin n) (x : Pos n) : branch χ lab Ψ s x = (wt χ lab x : ℂ) * Ψ s x := rfl

theorem contDiff_wt (hχ : ∀ o, ContDiff ℝ ∞ (χ o)) (lab : Fin n → Option (Fin m)) :
    ContDiff ℝ ∞ (wt χ lab) :=
  contDiff_prod fun j _ => (hχ (lab j)).comp (contDiff_apply ℝ (fun _ : Fin n => E3) j)

/-- `∑_lab ∏_l f_l(lab l) = ∏_l ∑_o f_l(o)`. -/
theorem sum_lab (f : Fin n → Option (Fin m) → ℝ) :
    ∑ lab : Fin n → Option (Fin m), ∏ l, f l (lab l) = ∏ l, ∑ o, f l o :=
  (Fintype.prod_sum f).symm

/-- `∑_o χ_o ∂_v χ_o = 0`. -/
theorem sum_mul_fderiv (hχ : IsPartition A₀ b y χ) (x v : E3) :
    ∑ o, χ o x * fderiv ℝ (χ o) x v = 0 := by
  have hd : ∀ o, HasFDerivAt (χ o) (fderiv ℝ (χ o) x) x := fun o =>
    ((hχ.smooth o).differentiable (by simp) x).hasFDerivAt
  have h1 : HasFDerivAt (fun x => ∑ o, χ o x ^ 2)
      (∑ o, (2 • χ o x ^ (2 - 1)) • fderiv ℝ (χ o) x) x :=
    HasFDerivAt.fun_sum fun o _ => (hd o).pow 2
  have h2 : HasFDerivAt (fun x => ∑ o, χ o x ^ 2) (0 : E3 →L[ℝ] ℝ) x := by
    simp only [hχ.sum_sq]
    exact hasFDerivAt_const _ _
  have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at h3
  have h4 : 2 * ∑ o, χ o x * fderiv ℝ (χ o) x v = 0 := by
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by simp; ring
  linarith

/-- `∑_lab X_lab² = 1`. -/
theorem sum_wt_sq (hχ : IsPartition A₀ b y χ) (x : Pos n) :
    ∑ lab : Fin n → Option (Fin m), wt χ lab x ^ 2 = 1 := by
  simp only [wt, ← Finset.prod_pow]
  rw [sum_lab fun l o => χ o (x l) ^ 2]
  simp only [hχ.sum_sq, Finset.prod_const_one]

/-- `∑_lab X_lab ∂X_lab = 0`. -/
theorem sum_wt_mul_dwt (hχ : IsPartition A₀ b y χ) (j : Fin n) (a : Fin 3) (x : Pos n) :
    ∑ lab : Fin n → Option (Fin m), wt χ lab x * dwt χ lab j a x = 0 := by
  simp only [wt, dwt, ← Finset.prod_mul_distrib]
  rw [sum_lab fun l o => χ o (x l) *
    if l = j then fderiv ℝ (χ o) (x l) (EuclideanSpace.single a 1) else χ o (x l)]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [ite_true]
  exact sum_mul_fderiv hχ _ _

/-- `∑_lab (∂X_lab)² = ∑_o (∂_a χ_o(x_j))²`. -/
theorem sum_dwt_sq (hχ : IsPartition A₀ b y χ) (j : Fin n) (a : Fin 3) (x : Pos n) :
    ∑ lab : Fin n → Option (Fin m), dwt χ lab j a x ^ 2
      = ∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2 := by
  simp only [dwt, ← Finset.prod_pow]
  rw [sum_lab fun l o =>
    (if l = j then fderiv ℝ (χ o) (x l) (EuclideanSpace.single a 1) else χ o (x l)) ^ 2,
    Fintype.prod_eq_single j fun l hl => by simp only [ite_eq_right hl, hχ.sum_sq]]
  simp only [ite_true]

/-- The derivative of `X_lab`. -/
theorem partialDeriv_wt (hχ : ∀ o, ContDiff ℝ ∞ (χ o)) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) (x : Pos n) :
    partialDeriv (fun x => (wt χ lab x : ℂ)) j a x = (dwt χ lab j a x : ℂ) := by
  have hd : ∀ l : Fin n, HasFDerivAt (fun x : Pos n => χ (lab l) (x l))
      ((fderiv ℝ (χ (lab l)) (x l)).comp (ContinuousLinearMap.proj l)) x := fun l =>
    (((hχ (lab l)).differentiable (by simp) (x l)).hasFDerivAt).comp x (hasFDerivAt_apply l x)
  have h1 : HasFDerivAt (wt χ lab) _ x := HasFDerivAt.finsetProd (u := Finset.univ) fun l _ => hd l
  have h2 : HasFDerivAt (fun x => (wt χ lab x : ℂ)) (Complex.ofRealCLM.comp _) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  rw [partialDeriv, h2.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, dwt,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ite_true]
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]
  congr 1
  exact Finset.prod_congr rfl fun l hl => (ite_eq_right (Finset.ne_of_mem_erase hl)).symm

/-- `|r z + t w|² = r²|z|² + 2 r t Re(z̄ w) + t²|w|²` for real `r`, `t`. -/
theorem norm_sq_comb (r t : ℝ) (z w : ℂ) : ‖(r : ℂ) * z + (t : ℂ) * w‖ ^ 2
    = r ^ 2 * ‖z‖ ^ 2 + 2 * (r * t) * (z.re * w.re + z.im * w.im) + t ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `∑_a (L e_a)² = ‖L‖²`. -/
theorem sum_apply_sq (L : E3 →L[ℝ] ℝ) : ∑ a, L (EuclideanSpace.single a 1) ^ 2 = ‖L‖ ^ 2 := by
  simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual L).symm

/-- **The pointwise localisation identity.**  For complex `z`, `w` (the values of `∂Ψ` and `Ψ`)
`∑_lab |X_lab z + ∂X_lab w|² = |z|² + ∑_o (∂_a χ_o(x_j))² |w|²`. -/
theorem sum_norm_sq_comb (hχ : IsPartition A₀ b y χ) (j : Fin n) (a : Fin 3) (x : Pos n) (z w : ℂ) :
    ∑ lab : Fin n → Option (Fin m), ‖(wt χ lab x : ℂ) * z + (dwt χ lab j a x : ℂ) * w‖ ^ 2
      = ‖z‖ ^ 2 + (∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2) * ‖w‖ ^ 2 := by
  simp only [norm_sq_comb, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_wt_sq hχ,
    sum_wt_mul_dwt hχ, sum_dwt_sq hχ]
  ring

/-- `∑_a ∑_o (∂_a χ_o)² = ∑_o |∇χ_o|² = 2 debit χ`. -/
theorem sum_sum_apply_sq (χ : Option (Fin m) → E3 → ℝ) (x : E3) :
    ∑ a, ∑ o, fderiv ℝ (χ o) x (EuclideanSpace.single a 1) ^ 2 = 2 * debit χ x := by
  rw [Finset.sum_comm, debit]
  simp only [sum_apply_sq]
  ring

/-! ## Integrability -/

theorem continuous_debit (hχ : IsPartition A₀ b y χ) : Continuous (debit χ) :=
  continuous_const.mul (continuous_finsetSum _ fun o _ =>
    ((hχ.smooth o).continuous_fderiv (by simp)).norm.pow 2)

theorem integrable_norm_sq {f : Pos n → ℂ} (hf : IsTestFunction f) :
    Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hf.memLp_two.aestronglyMeasurable).1 hf.memLp_two

theorem integrable_mul_norm_sq {f : Pos n → ℂ} (hf : IsTestFunction f) {F : Pos n → ℝ}
    (hF : Continuous F) : Integrable fun x => F x * ‖f x‖ ^ 2 := by
  have h1 : Continuous fun x => F x * ‖f x‖ ^ 2 := hF.mul (hf.1.continuous.norm.pow 2)
  have h2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hf.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2.mul_left

/-- `coulOn Y S |f|²` is integrable for `f ∈ C_c^∞`. -/
theorem integrable_coulOn (Y : Finset E3) (S : Finset (Fin n)) {f : Pos n → ℂ}
    (hf : IsTestFunction f) : Integrable fun x => coulOn Y S x * ‖f x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 f := hf.1.of_le (by norm_cast)
  have ha : ∀ (j : Fin n) (a : E3), Integrable fun x => 1 / ‖x j - a‖ * ‖f x‖ ^ 2 := fun j a =>
    (coulomb_le_of_contDiff f h1 j hf.memLp_two
      (fun c => (hf.partialDeriv j c).memLp_two) a).1.congr
      (Filter.Eventually.of_forall fun x => (one_div_mul_eq_div _ _).symm)
  have hb : ∀ j l : Fin n, j < l → Integrable fun x => 1 / ‖x j - x l‖ * ‖f x‖ ^ 2 := fun j l hl =>
    (coulomb_pair_le_of_contDiff f h1 j l hl.ne hf.memLp_two
      (fun c => (hf.partialDeriv j c).memLp_two)).1.congr
      (Filter.Eventually.of_forall fun x => (one_div_mul_eq_div _ _).symm)
  have e : ∀ x, coulOn Y S x * ‖f x‖ ^ 2 = -(∑ j ∈ S, ∑ a ∈ Y, 1 / ‖x j - a‖ * ‖f x‖ ^ 2)
      + (∑ j ∈ S, ∑ l ∈ S with j < l, 1 / ‖x j - x l‖ * ‖f x‖ ^ 2) + nucRep Y * ‖f x‖ ^ 2 := by
    intro x
    simp only [coulOn, add_mul, neg_mul, Finset.sum_mul]
  simp only [e]
  refine ((integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => ha j a).neg.add
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l hl =>
      hb j l (Finset.mem_filter.1 hl).2)).add ((integrable_norm_sq hf).const_mul _)

end A4

/-! ## The localisation formula for a given partition -/

variable {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}

/-- `∑_lab |Ψ_lab|² = |Ψ|²` at every point. -/
theorem sum_norm_sq_branch (hχ : IsPartition A₀ b y χ) (Ψ : Wavefn n) (s : Spin n) (x : Pos n) :
    ∑ lab : Fin n → Option (Fin m), ‖branch χ lab Ψ s x‖ ^ 2 = ‖Ψ s x‖ ^ 2 := by
  simp only [A4.branch_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, A4.sum_wt_sq hχ, one_mul]

/-- A branch is not larger than the function: `|Ψ_lab|² ≤ |Ψ|²`. -/
theorem norm_sq_branch_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (Ψ : Wavefn n)
    (s : Spin n) (x : Pos n) : ‖branch χ lab Ψ s x‖ ^ 2 ≤ ‖Ψ s x‖ ^ 2 := by
  rw [← sum_norm_sq_branch hχ Ψ s x]
  exact Finset.single_le_sum (f := fun lab => ‖branch χ lab Ψ s x‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ lab)

/-- **The pieces are test functions**: `Ψ_lab ∈ C_c^∞` for `Ψ ∈ C_c^∞`. -/
theorem smooth_branch (hχ : IsPartition A₀ b y χ) {Ψ : Wavefn n} (hΨ : Smooth Ψ)
    (lab : Fin n → Option (Fin m)) : Smooth (branch χ lab Ψ) := fun s =>
  ⟨(Complex.ofRealCLM.contDiff.comp (A4.contDiff_wt hχ.smooth lab)).mul (hΨ s).1, (hΨ s).2.mul_left⟩

/-- If `F |Ψ|²` is integrable then so is `F |Ψ_lab|²`. -/
theorem integrable_mul_branch (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m))
    {Ψ : Wavefn n} {F : Pos n → ℝ} {s : Spin n} (hF : Integrable fun x => F x * ‖Ψ s x‖ ^ 2) :
    Integrable fun x => F x * ‖branch χ lab Ψ s x‖ ^ 2 := by
  have h1 : ∀ x : Pos n, A4.wt χ lab x ^ 2 ≤ 1 := fun x => by
    rw [← A4.sum_wt_sq hχ x]
    exact Finset.single_le_sum (f := fun lab => A4.wt χ lab x ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ lab)
  refine (hF.bdd_mul (c := 1) (f := fun x => A4.wt χ lab x ^ 2)
    ((A4.contDiff_wt hχ.smooth lab).continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)).congr (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact h1 x
  · simp only [A4.branch_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

/-- `∫ F |Ψ_s|² = ∑_lab ∫ F |Ψ_{lab,s}|²` for one spin configuration `s`. -/
theorem integral_eq_sum_branch (hχ : IsPartition A₀ b y χ) {Ψ : Wavefn n} {F : Pos n → ℝ}
    {s : Spin n} (hF : Integrable fun x => F x * ‖Ψ s x‖ ^ 2) :
    ∫ x, F x * ‖Ψ s x‖ ^ 2 = ∑ lab, ∫ x, F x * ‖branch χ lab Ψ s x‖ ^ 2 := by
  rw [← integral_finsetSum _ fun lab _ => integrable_mul_branch hχ lab hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Finset.mul_sum, sum_norm_sq_branch hχ]

/-- **Means are sums over the assignments**, first form: `⟨F⟩_Ψ = ∑_lab ⟨F⟩_{Ψ_lab}` whenever
`F |Ψ|²` is integrable.  `Ψ` need not be smooth. -/
theorem mean_eq_sum_branch (hχ : IsPartition A₀ b y χ) {Ψ : Wavefn n} {F : Pos n → ℝ}
    (hF : ∀ s, Integrable fun x => F x * ‖Ψ s x‖ ^ 2) :
    mean Ψ F = ∑ lab, mean (branch χ lab Ψ) F := by
  simp only [mean]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => integral_eq_sum_branch hχ (hF s)

/-- **Means are sums over the assignments**, second form: for bounded measurable `F` and test
functions `Ψ_lab`. -/
theorem mean_branch (hχ : IsPartition A₀ b y χ) {Ψ : Wavefn n}
    (hs : ∀ lab, Smooth (branch χ lab Ψ)) {F : Pos n → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) : mean Ψ F = ∑ lab, mean (branch χ lab Ψ) F := by
  refine mean_eq_sum_branch hχ fun s => ?_
  have h : Integrable fun x => ‖Ψ s x‖ ^ 2 := by
    simp only [← sum_norm_sq_branch hχ Ψ s]
    exact integrable_finsetSum _ fun lab _ => A4.integrable_norm_sq (hs lab s)
  exact h.bdd_mul hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)

/-- **The norm identity**: `‖Ψ‖² = ∑_lab ‖Ψ_lab‖²`, for `Ψ ∈ L²` in the form `∫ |Ψ_s|² < ∞`. -/
theorem nSq_eq_sum_branch (hχ : IsPartition A₀ b y χ) {Ψ : Wavefn n}
    (hΨ : ∀ s, Integrable fun x => ‖Ψ s x‖ ^ 2) :
    nSq Ψ = ∑ lab, nSq (branch χ lab Ψ) := by
  have h := mean_eq_sum_branch hχ (F := fun _ => 1) (Ψ := Ψ) (by simpa only [one_mul] using hΨ)
  simp only [mean, one_mul] at h
  exact h

/-- `∂_{j,a} Ψ_lab = X_lab ∂_{j,a} Ψ + ∂_{j,a} X_lab Ψ`. -/
theorem partialDeriv_branch (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m))
    {Ψ : Wavefn n} (hΨ : Smooth Ψ) (s : Spin n) (j : Fin n) (a : Fin 3) (x : Pos n) :
    partialDeriv (branch χ lab Ψ s) j a x
      = (A4.wt χ lab x : ℂ) * partialDeriv (Ψ s) j a x + (A4.dwt χ lab j a x : ℂ) * Ψ s x := by
  have h1 : Differentiable ℝ fun x : Pos n => (A4.wt χ lab x : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp (A4.contDiff_wt hχ.smooth lab)).differentiable (by simp)
  have h := partialDeriv_mul (h1 x) ((hΨ s).1.differentiable (by simp) x) j a
  rw [A4.partialDeriv_wt hχ.smooth lab j a x] at h
  exact h

/-- **The kinetic identity** for the electrons of a group `S`:
`∑_{j∈S} ‖∇_j Ψ‖² = ∑_lab (∑_{j∈S} ‖∇_j Ψ_lab‖² - 2 ⟨∑_{j∈S} debit χ (x_j)⟩_{Ψ_lab})`. -/
theorem kinOn_eq_sum_branch (hχ : IsPartition A₀ b y χ) (S : Finset (Fin n)) {Ψ : Wavefn n}
    (hΨ : Smooth Ψ) :
    kinOn S Ψ = ∑ lab, (kinOn S (branch χ lab Ψ)
      - 2 * mean (branch χ lab Ψ) fun x => ∑ j ∈ S, debit χ (x j)) := by
  simp only [kinOn, mean, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin n → Option (Fin m)), Finset.sum_comm (γ := Fin n → Option (Fin m)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi : ∀ j a, Integrable fun x => ‖partialDeriv (Ψ s) j a x‖ ^ 2 := fun j a =>
    A4.integrable_norm_sq ((hΨ s).partialDeriv j a)
  have hc : ∀ j : Fin n, Continuous fun x : Pos n => debit χ (x j) := fun j =>
    (A4.continuous_debit hχ).comp (continuous_apply j)
  have hg : ∀ (j : Fin n) (a : Fin 3), Continuous fun x : Pos n =>
      ∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2 := fun j a =>
    continuous_finsetSum _ fun o _ => ((((hχ.smooth o).continuous_fderiv (by simp)).comp
      (continuous_apply j)).clm_apply continuous_const).pow 2
  -- one electron `j`, one direction `a`
  have key : ∀ j a, ∑ lab, ∫ x, ‖partialDeriv (branch χ lab Ψ s) j a x‖ ^ 2
      = (∫ x, ‖partialDeriv (Ψ s) j a x‖ ^ 2)
        + ∫ x, (∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2) * ‖Ψ s x‖ ^ 2 := by
    intro j a
    rw [← integral_finsetSum _ fun lab _ =>
        A4.integrable_norm_sq ((smooth_branch hχ hΨ lab s).partialDeriv j a),
      ← integral_add (hi j a) (A4.integrable_mul_norm_sq (hΨ s) (hg j a))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [partialDeriv_branch hχ _ hΨ, A4.sum_norm_sq_comb hχ]
  -- the gradient terms of electron `j`
  have h2 : ∀ j : Fin n, ∑ a, ∫ x, (∑ o, fderiv ℝ (χ o) (x j) (EuclideanSpace.single a 1) ^ 2)
      * ‖Ψ s x‖ ^ 2 = 2 * ∫ x, debit χ (x j) * ‖Ψ s x‖ ^ 2 := by
    intro j
    rw [← integral_finsetSum _ fun a _ => A4.integrable_mul_norm_sq (hΨ s) (hg j a),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Finset.sum_mul, A4.sum_sum_apply_sq, mul_assoc]
  have h3 : ∫ x, (∑ j ∈ S, debit χ (x j)) * ‖Ψ s x‖ ^ 2
      = ∑ j ∈ S, ∫ x, debit χ (x j) * ‖Ψ s x‖ ^ 2 := by
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ fun j _ => A4.integrable_mul_norm_sq (hΨ s) (hc j)
  rw [← Finset.mul_sum, ← integral_eq_sum_branch hχ
    (A4.integrable_mul_norm_sq (hΨ s) (continuous_finsetSum _ fun j _ => hc j)), h3, Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Option (Fin m)))) (t := S),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, ← h2]
  simp only [key, Finset.sum_add_distrib, add_sub_cancel_right]

/-- **The localisation formula** for the energy of the electrons of a group `S`. -/
theorem formOn_eq_sum_branch (hχ : IsPartition A₀ b y χ) (Y : Finset E3) (S : Finset (Fin n))
    {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    formOn Y S Ψ = ∑ lab, (formOn Y S (branch χ lab Ψ)
      - mean (branch χ lab Ψ) fun x => ∑ j ∈ S, debit χ (x j)) := by
  simp only [formOn]
  rw [kinOn_eq_sum_branch hχ S hΨ,
    mean_eq_sum_branch hχ fun s => A4.integrable_coulOn Y S (hΨ s), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun lab _ => by ring

/-- **Antisymmetry within the groups**: permutations of electrons with the same label do not change
the factor `∏_j χ_{lab j}(x_j)`. -/
theorem antisymmOn_branch (χ : Option (Fin m) → E3 → ℝ) (lab : Fin n → Option (Fin m))
    (o : Option (Fin m)) {Ψ : Wavefn n} (hΨ : Antisymm Ψ) :
    AntisymmOn (grp lab o) (branch χ lab Ψ) := by
  intro π hπ s x
  have hl : ∀ j, lab (π j) = lab j := fun j => by
    by_cases hj : j ∈ grp lab o
    · have h2 : π j ∈ grp lab o := by
        by_contra h
        exact h (by rwa [π.injective (hπ _ h)])
      rw [(Finset.mem_filter.1 hj).2, (Finset.mem_filter.1 h2).2]
    · rw [hπ j hj]
  have h1 : ∏ j, χ (lab j) ((x ∘ π) j) = ∏ j, χ (lab j) (x j) := by
    rw [← Equiv.prod_comp π fun j => χ (lab j) (x j)]
    simp only [hl, Function.comp_apply]
  rw [branch, branch, h1, hΨ π (fun j hj => absurd (Finset.mem_univ j) hj) s x]
  ring

/-- **Node A4, localisation.**  There are an absolute `A₀ > 0` and a radial profile `ζ` such that
for all `b > 0` and centres at mutual distance `≥ 4b` there is a partition `∑_o χ_o² = 1` with
`χ_i(x) = ζ(|x - y_i|/b)` and `χ_o ≥ 0`.  For every partition and every `Ψ ∈ C_c^∞`:
`‖Ψ‖² = ∑_lab ‖Ψ_lab‖²`, `form_Y(Ψ) = ∑_lab (form_Y(Ψ_lab) - ⟨∑_j debit χ (x_j)⟩_{Ψ_lab})`,
`Ψ_lab ∈ C_c^∞`, and `Ψ_lab` is antisymmetric within each group if `Ψ` is antisymmetric. -/
theorem A4_Localisation_holds : A4_Localisation :=
  ⟨A4.exists_partition, fun _ _ _ _ _ hχ _ _ hΨ =>
    ⟨nSq_eq_sum_branch hχ fun s => A4.integrable_norm_sq (hΨ s),
      fun Y => formOn_eq_sum_branch hχ Y Finset.univ hΨ,
      fun lab => ⟨smooth_branch hχ hΨ lab, fun o ha => antisymmOn_branch _ lab o ha⟩⟩⟩

end D69N

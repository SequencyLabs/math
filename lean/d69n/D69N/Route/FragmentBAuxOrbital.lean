/-
D69N formalization, first auxiliary file for the node S7 (`S7_FragmentB`): the orbital of the added
electron.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.HydrogenTrial
public import D69N.Route.CoreEnergy
public import D69N.Route.Reading
public import D69N.Route.Wedge

/-!
# S7: one more electron in an empty ball

* `S7.exists_orbital`: with an absolute `M` there is, for every ball `B(z₀, ϱ/2)`, a smooth `η` that
  lives in it, with `∫ η² = 1`, `η² ≤ M ϱ⁻³` and `∫ |∇η|² ≤ M ϱ⁻²`.
* `S7.orb η`: the state of one electron with spin `0` and orbital `η`.
* `S7.coul_orb`: its Coulomb energy in the field of the protons `Y` and of the electrons of a state
  `Ψ` that vanishes on configurations with an electron in `B(z₀, ϱ)` is `-∫ η(z)² ⟨Θ(z)⟩_Ψ dz`.
* `S7.gsE_add_one_le`: with the wedge product (A5) and A1,
  `E_Y(n + 1) ≤ form_Y(Ψ) + (3/2) ∫ |∇η|² - ∫ η(z)² ⟨Θ(z)⟩_Ψ dz`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N.S7

variable {n : ℕ}

/-! ## The orbital -/

/-- **The orbital of the added electron**: a cut-off function, scaled to the ball `B(z₀, ϱ/2)` and
normalised. -/
theorem exists_orbital : ∃ M : ℝ, 0 < M ∧ ∀ (z₀ : E3) (ϱ : ℝ), 0 < ϱ → ∃ η : E3 → ℝ,
    ContDiff ℝ ∞ η ∧ (∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ ϱ / 2) ∧ ∫ z, η z ^ 2 = 1 ∧
    (∀ z, η z ^ 2 ≤ M / ϱ ^ 3) ∧ ∫ z, ‖fderiv ℝ η z‖ ^ 2 ≤ M / ϱ ^ 2 := by
  have hθ := cutoffProfile_contDiff
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ z, cutoffProfile z ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ z, ‖fderiv ℝ cutoffProfile z‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact (hθ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (cutoffProfile_hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
      (fun z => sq_nonneg _) (x := 0) (by simp [cutoffProfile_eq_one (y := 0) (by simp)])
  have hD0 : 0 ≤ D := by rw [hD]; exact integral_nonneg fun _ => sq_nonneg _
  refine ⟨64 / N + 16 * D / N, by positivity, fun z₀ ϱ hϱ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (64 / (N * ϱ ^ 3)) := ⟨_, rfl⟩
  have hc2 : c ^ 2 = 64 / (N * ϱ ^ 3) := by rw [hc]; exact Real.sq_sqrt (by positivity)
  have hint : ∀ f : E3 → ℝ, ∫ z, f ((4 / ϱ) • (z - z₀)) = (ϱ / 4) ^ 3 * ∫ z, f z := fun f => by
    rw [integral_sub_right_eq_self (fun z => f ((4 / ϱ) • z)) z₀, Measure.integral_comp_smul,
      finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul]
    congr 1
    field_simp
  refine ⟨fun z => c * cutoffProfile ((4 / ϱ) • (z - z₀)),
    contDiff_const.mul (hθ.comp (g := cutoffProfile) (by fun_prop)), fun z hz => ?_, ?_,
    fun z => ?_, ?_⟩
  · by_contra h
    refine hz (mul_eq_zero_of_right c (cutoffProfile_eq_zero ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hϱ]
    linarith
  · simp only [mul_pow]
    rw [integral_const_mul, hint fun z => cutoffProfile z ^ 2, ← hN, hc2]
    field_simp
    norm_num
  · have h1 : cutoffProfile ((4 / ϱ) • (z - z₀)) ^ 2 ≤ 1 :=
      pow_le_one₀ (cutoffProfile_nonneg _) (cutoffProfile_le_one _)
    calc (c * cutoffProfile ((4 / ϱ) • (z - z₀))) ^ 2 ≤ c ^ 2 * 1 := by rw [mul_pow]; gcongr
      _ = 64 / N / ϱ ^ 3 := by rw [hc2, mul_one]; field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : ∀ z, fderiv ℝ (fun z => c * cutoffProfile ((4 / ϱ) • (z - z₀))) z
        = (c * (4 / ϱ)) • fderiv ℝ cutoffProfile ((4 / ϱ) • (z - z₀)) := fun z => by
      have h2 : HasFDerivAt (fun z : E3 => (4 / ϱ) • (z - z₀))
          ((4 / ϱ) • ContinuousLinearMap.id ℝ E3) z :=
        ((hasFDerivAt_id z).sub_const z₀).const_smul (4 / ϱ)
      have h3 := ((hθ.differentiable (by simp)) ((4 / ϱ) • (z - z₀))).hasFDerivAt.comp z h2
      refine (h3.const_mul c).fderiv.trans ?_
      ext v
      simp [mul_assoc]
    simp only [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, hint fun z => ‖fderiv ℝ cutoffProfile z‖ ^ 2, ← hD, hc2]
    calc _ = 16 * D / N / ϱ ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-! ## The state of one electron -/

/-- One electron with spin `0` and orbital `η`. -/
noncomputable def orb (η : E3 → ℝ) : Wavefn 1 := fun s x => if s = 0 then (η (x 0) : ℂ) else 0

theorem mean_orb (η : E3 → ℝ) (F : Pos 1 → ℝ) :
    mean (orb η) F = ∫ z, F (fun _ => z) * η z ^ 2 := by
  have h : ∀ x : Pos 1, (fun _ => x 0) = x := fun x => by
    funext i; rw [Subsingleton.elim i 0]
  rw [mean, Finset.sum_eq_single (0 : Spin 1)]
  · rw [← integral_pos_one fun z => F (fun _ => z) * η z ^ 2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [orb, h]
  · intro s _ hs
    simp [orb, hs]
  · simp

section Orbital
variable {η : E3 → ℝ} {z₀ : E3} {R : ℝ}

theorem smooth_orb (hη : ContDiff ℝ ∞ η) (hs : ∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ R) : Smooth (orb η) := by
  intro s
  by_cases h : s = 0
  · have e : orb η s = fun x => ((η (x 0) : ℝ) : ℂ) := by funext x; simp [orb, h]
    rw [e]
    refine ⟨Complex.ofRealCLM.contDiff.comp (hη.comp (f := fun x : Pos 1 => x 0) (by fun_prop)),
      HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_closedBall z₀ R) fun x hx => ?_⟩
    by_contra h0
    refine hx (Set.mem_univ_pi.2 fun i => ?_)
    rw [Subsingleton.elim i 0, Metric.mem_closedBall, dist_eq_norm]
    exact hs _ fun h1 => h0 (by simp [h1])
  · have e : orb η s = fun _ => 0 := by funext x; simp [orb, h]
    rw [e]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

theorem antisymm_orb (η : E3 → ℝ) : Antisymm (orb η) := fun π _ s x => by
  obtain rfl : π = 1 := Subsingleton.elim _ _
  simp

theorem suppIn_orb (hs : ∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ R) :
    SuppIn (Metric.closedBall z₀ R) Finset.univ (orb η) := fun s x hx j _ => by
  have hne : η (x 0) ≠ 0 := fun h => hx (by simp [orb, h])
  rw [Subsingleton.elim j 0, Metric.mem_closedBall, dist_eq_norm]
  exact hs _ hne

theorem nSq_orb (η : E3 → ℝ) : nSq (orb η) = ∫ z, η z ^ 2 := by
  have h := mean_orb η fun _ => 1
  simpa only [M5.mean_const, one_mul] using h

/-- Each of the three partial derivatives is at most the gradient. -/
theorem kinOn_orb_le (hη : ContDiff ℝ ∞ η) (hs : ∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ R) :
    kinOn Finset.univ (orb η) ≤ 3 * ∫ z, ‖fderiv ℝ η z‖ ^ 2 := by
  have hc : HasCompactSupport η :=
    HasCompactSupport.intro (isCompact_closedBall z₀ R) fun z hz => by
      by_contra h
      exact hz (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hs z h)
  have hint : Integrable fun z => ‖fderiv ℝ η z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z => ‖fderiv ℝ η z‖ ^ 2)
      ((hη.continuous_fderiv (by simp)).norm.pow 2)
      ((hc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have h1 : ∀ a (x : Pos 1), partialDeriv (orb η 0) 0 a x
      = ((fderiv ℝ η (x 0) (EuclideanSpace.single a (1 : ℝ)) : ℝ) : ℂ) := fun a x => by
    have e : orb η 0 = fun x => ((η (x 0) : ℝ) : ℂ) := by funext x; simp [orb]
    have h2 : HasFDerivAt (fun x : Pos 1 => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0) x := hasFDerivAt_apply 0 x
    have h3 := ((hη.differentiable (by simp)) (x 0)).hasFDerivAt.comp x h2
    have h4 := (Complex.ofRealCLM.hasFDerivAt.comp x h3).fderiv
    rw [partialDeriv, e]
    refine (congrArg (fun L => L (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))) h4).trans ?_
    simp
  have h2 : ∀ a, ∫ x, ‖partialDeriv (orb η 0) 0 a x‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ η z‖ ^ 2 := fun a => by
    simp only [h1, Complex.norm_real]
    rw [integral_pos_one fun z => ‖fderiv ℝ η z (EuclideanSpace.single a (1 : ℝ))‖ ^ 2]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun z => ?_)
    have := (fderiv ℝ η z).le_opNorm (EuclideanSpace.single a (1 : ℝ))
    rw [show ‖(EuclideanSpace.single a (1 : ℝ) : E3)‖ = 1 by simp, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [kinOn, Finset.sum_eq_single (0 : Spin 1)]
  · rw [Fin.sum_univ_one, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  · intro s _ hs'
    have e : orb η s = fun _ => 0 := by funext x; simp [orb, hs']
    simp [e, partialDeriv]
  · simp

theorem coulOn_one (Y : Finset E3) (x : Pos 1) :
    coulOn Y Finset.univ x = nucRep Y - ∑ a ∈ Y, 1 / ‖x 0 - a‖ := by
  simp only [coulOn, Finset.sum_filter, Fin.sum_univ_one, lt_irrefl, ite_false]
  ring

/-! ## The Coulomb energy of the added electron -/

/-- `⟨Coulomb energy with the protons⟩ + cross = nucRep - ∫ η² ⟨Θ⟩`, if the state `Ψ` vanishes on
configurations with an electron in `B(z₀, ϱ)`, and `η` lives in `B(z₀, ϱ/2)`.  There the repulsion
kernel is at most `2/ϱ`, so Fubini's theorem applies. -/
theorem coul_orb (Y : Finset E3) {Ψ : Wavefn n} (hΨ : Smooth Ψ) (hn : nSq Ψ = 1) {ϱ : ℝ}
    (hη : ContDiff ℝ ∞ η) (hϱ : 0 < ϱ) (hs : ∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ ϱ / 2)
    (h1 : ∫ z, η z ^ 2 = 1) (h0 : ∀ s x, Ψ s x ≠ 0 → ∀ j, ϱ ≤ ‖x j - z₀‖) :
    mean (orb η) (coulOn Y Finset.univ) + cross Ψ (orb η)
      = nucRep Y - ∫ z, η z ^ 2 * mean Ψ (theta Y z) := by
  have hη2 : Integrable fun z => η z ^ 2 := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hsq := fun s => M5.integrable_sq (hΨ s).memLp_two
  -- the attraction by the protons
  have ia : Integrable fun z => (∑ a ∈ Y, 1 / ‖z - a‖) * η z ^ 2 := by
    have h2 : Integrable fun x : Pos 1 => (fun z : E3 => (nucRep Y - ∑ a ∈ Y, 1 / ‖z - a‖)
        * η z ^ 2) (x 0) := by
      refine (M5.mInt_coulOn (smooth_orb hη hs) Y Finset.univ 0).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [coulOn_one, orb, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 := (integrable_pos_one_iff
      fun z : E3 => (nucRep Y - ∑ a ∈ Y, 1 / ‖z - a‖) * η z ^ 2).1 h2
    refine ((hη2.const_mul (nucRep Y)).sub h3).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have e1 : mean (orb η) (coulOn Y Finset.univ)
      = nucRep Y - ∫ z, (∑ a ∈ Y, 1 / ‖z - a‖) * η z ^ 2 := by
    rw [mean_orb]
    simp only [coulOn_one, sub_mul]
    rw [integral_sub (hη2.const_mul _) ia, integral_const_mul, h1, mul_one]
  -- the bounded kernel
  obtain ⟨g, hg⟩ : ∃ g : E3 → Pos n → ℝ, g = fun z x => ∑ j, min (1 / ‖z - x j‖) (2 / ϱ) :=
    ⟨_, rfl⟩
  have hgm : Measurable (Function.uncurry g) := by
    rw [hg]
    refine Finset.measurable_sum _ fun j _ => Measurable.min ?_ measurable_const
    fun_prop
  have hgb : ∀ z x, |g z x| ≤ n * (2 / ϱ) := fun z x => by
    have h2 : 0 ≤ g z x := by
      rw [hg]; exact Finset.sum_nonneg fun j _ => le_min (by positivity) (by positivity)
    rw [abs_of_nonneg h2, hg]
    refine (Finset.sum_le_card_nsmul _ _ (2 / ϱ) fun j _ => min_le_right _ _).trans ?_
    simp
  have key : ∀ z s x, η z ≠ 0 → Ψ s x ≠ 0 → ∑ j, 1 / ‖z - x j‖ = g z x := fun z s x hz hx => by
    rw [hg]
    refine Finset.sum_congr rfl fun j _ => (min_eq_left ?_).symm
    have d3 : ϱ / 2 ≤ ‖z - x j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (x j) z z₀
      rw [norm_sub_rev (x j) z] at this
      linarith [hs z hz, h0 s x hx j]
    rw [div_le_div_iff₀ (by linarith) hϱ]
    linarith
  -- the mean of `Θ`
  have e2 : ∀ z, η z ^ 2 * mean Ψ (theta Y z)
      = (∑ a ∈ Y, 1 / ‖z - a‖) * η z ^ 2 - ∑ s, ∫ x, η z ^ 2 * (g z x * ‖Ψ s x‖ ^ 2) := fun z => by
    by_cases hz : η z = 0
    · simp [hz]
    have h2 : mean Ψ (theta Y z) = ∑ a ∈ Y, 1 / ‖z - a‖ - mean Ψ (g z) := by
      have h3 : mean Ψ (theta Y z) = mean Ψ fun x => ∑ a ∈ Y, 1 / ‖z - a‖ - g z x :=
        S4a.mean_congr fun s x hx => by rw [theta, key z s x hz hx]
      have h4 : M5.MInt Ψ (g z) := M5.BM.mInt hΨ ⟨hgm.comp measurable_prodMk_left, _, hgb z⟩
      rw [h3, M5.mean_sub (M5.mInt_const hΨ _) h4, M5.mean_const, hn, mul_one]
    rw [h2, mean]
    simp only [integral_const_mul, ← Finset.mul_sum]
    ring
  -- Fubini
  have prod : ∀ s, Integrable (Function.uncurry fun (z : E3) (x : Pos n) =>
      η z ^ 2 * (g z x * ‖Ψ s x‖ ^ 2)) (volume.prod volume) := fun s => by
    refine ((hη2.mul_prod (hsq s)).bdd_mul (c := n * (2 / ϱ)) hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hgb p.1 p.2)).congr
        (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  have e3 : cross Ψ (orb η) = ∑ s, ∫ z, ∫ x, η z ^ 2 * (g z x * ‖Ψ s x‖ ^ 2) := by
    rw [cross, mean]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_integral_swap (prod s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [mean_orb]
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : η z = 0
    · simp [hz]
    by_cases hx : Ψ s x = 0
    · simp [hx]
    simp only [Fin.sum_univ_one, norm_sub_rev (x _) z, key z s x hz hx]
    ring
  have pl : ∀ s, Integrable fun z => ∫ x, η z ^ 2 * (g z x * ‖Ψ s x‖ ^ 2) := fun s =>
    (prod s).integral_prod_left
  have e4 : ∫ z, η z ^ 2 * mean Ψ (theta Y z) = (∫ z, (∑ a ∈ Y, 1 / ‖z - a‖) * η z ^ 2)
      - ∑ s, ∫ z, ∫ x, η z ^ 2 * (g z x * ‖Ψ s x‖ ^ 2) := by
    simp only [e2]
    rw [integral_sub ia (integrable_finsetSum _ fun s _ => pl s),
      integral_finsetSum _ fun s _ => pl s]
  rw [e1, e3, e4]
  ring

/-! ## The upper bound for one more electron -/

/-- The electrons of a state that vanishes on configurations with an electron in `B(z₀, ϱ)` live in
a compact set outside this ball. -/
theorem exists_compact {Ψ : Wavefn n} (hΨ : Smooth Ψ) {ϱ : ℝ}
    (h0 : ∀ s x, Ψ s x ≠ 0 → ∀ j, ϱ ≤ ‖x j - z₀‖) :
    ∃ K : Set E3, IsCompact K ∧ SuppIn K Finset.univ Ψ ∧ ∀ z ∈ K, ϱ ≤ ‖z - z₀‖ := by
  refine ⟨(⋃ s, ⋃ j, (fun x : Pos n => x j) '' tsupport (Ψ s)) \ Metric.ball z₀ ϱ, ?_, ?_, ?_⟩
  · refine IsCompact.diff ?_ Metric.isOpen_ball
    exact isCompact_iUnion fun s => isCompact_iUnion fun j =>
      (hΨ s).2.isCompact.image (continuous_apply j)
  · intro s x hx j _
    refine ⟨Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨j, x, subset_tsupport _ hx, rfl⟩⟩, fun h => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at h
    exact absurd (h0 s x hx j) (not_le.2 h)
  · intro z hz
    have := hz.2
    rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this

/-- **One more electron in an empty ball**, from the wedge product (A5) of `Ψ` and `orb η`:
`E_Y(n + 1) ≤ form_Y(Ψ) + (3/2) ∫ |∇η|² - ∫ η² ⟨Θ⟩_Ψ`. -/
theorem gsE_add_one_le (Y : Finset E3) {Ψ : Wavefn n} (hΨ : Smooth Ψ) (ha : Antisymm Ψ)
    (hn : nSq Ψ = 1) {ϱ : ℝ} (hη : ContDiff ℝ ∞ η) (hϱ : 0 < ϱ)
    (hs : ∀ z, η z ≠ 0 → ‖z - z₀‖ ≤ ϱ / 2) (h1 : ∫ z, η z ^ 2 = 1)
    (h0 : ∀ s x, Ψ s x ≠ 0 → ∀ j, ϱ ≤ ‖x j - z₀‖) :
    gsE (n + 1) Y ≤ formOn Y Finset.univ Ψ + 3 / 2 * (∫ z, ‖fderiv ℝ η z‖ ^ 2)
      - ∫ z, η z ^ 2 * mean Ψ (theta Y z) := by
  obtain ⟨K, k1, k2, k3⟩ := exists_compact hΨ h0
  obtain ⟨Φ, w1, w2, w3, -, -, w4⟩ := A5_Wedge_holds n 1 Ψ (orb η) K (Metric.closedBall z₀ (ϱ / 2))
    hΨ (smooth_orb hη hs) ha (antisymm_orb η) k1 (isCompact_closedBall _ _)
    (Set.disjoint_left.2 fun z hz hz' => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz'
      linarith [k3 z hz]) k2 (suppIn_orb hs) hn ((nSq_orb η).trans h1)
  have h2 := A1_CoreEnergy_holds.2.1 _ Y Φ w1 w2
  rw [w3, mul_one, w4 Y] at h2
  have h3 := coul_orb Y hΨ hn hη hϱ hs h1 h0
  have h4 := kinOn_orb_le hη hs
  have h5 : formOn Y Finset.univ (orb η) = 1 / 2 * kinOn Finset.univ (orb η)
      + mean (orb η) (coulOn Y Finset.univ) := rfl
  linarith

end Orbital

end D69N.S7

import Results.Wall.Smear

/-! The attraction by `G°` is at most a quarter of the kinetic energy plus `C n ‖Φ‖²`: the Coulomb
uncertainty inequality, localised by one cut-off around each nucleus. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State HasWeakPartial partialDeriv)

noncomputable section

namespace Results.Wall.Stab

/-- The short kernel vanishes outside the smearing radius. -/
theorem g0_eq_zero (σ : Smear) {y : E3} (hy : σ.η ≤ ‖y‖) : σ.g0 y = 0 := by
  rw [Smear.g0, σ.g_eq hy, cou, sub_self]

/-- The short kernel is at most the Coulomb kernel. -/
theorem g0_le (σ : Smear) (y : E3) : σ.g0 y ≤ 1 / ‖y‖ := by
  have := (σ.g_bounds y).1
  unfold Smear.g0
  linarith

/-- The short kernel is nonnegative away from the origin. -/
theorem g0_nonneg (σ : Smear) {y : E3} (hy : y ≠ 0) : 0 ≤ σ.g0 y := by
  have := σ.g_le hy
  unfold cou at this
  unfold Smear.g0
  linarith

/-- A bound for the absolute value of the short kernel. -/
theorem abs_g0_le (σ : Smear) (y : E3) : |σ.g0 y| ≤ 1 / ‖y‖ + σ.g 0 := by
  have h := σ.g_bounds y
  have h1 : (0 : ℝ) ≤ 1 / ‖y‖ := by positivity
  unfold Smear.g0
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The short kernel is measurable. -/
theorem measurable_g0 (σ : Smear) : Measurable σ.g0 :=
  (measurable_const.div measurable_norm).sub σ.g_smooth.continuous.measurable

/-- A sum of numbers in `[0, b]` of which at most one is nonzero is at most `b`. -/
theorem sum_le_of_subsingleton {ι : Type*} [Fintype ι] {φ : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hφ : ∀ i, φ i ≤ b) (h : ∀ i k, φ i ≠ 0 → φ k ≠ 0 → i = k) : ∑ i, φ i ≤ b := by
  by_cases h0 : ∃ i, φ i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.sum_eq_single i (fun k _ hk => by_contra fun hk0 => hk (h k i hk0 hi))
      (fun hn => absurd (Finset.mem_univ i) hn)]
    exact hφ i
  · push Not at h0
    rw [Finset.sum_eq_zero fun i _ => h0 i]
    exact hb

/-- `√a √b ≤ (t/2) b + a/(2t)`. -/
theorem sqrt_mul_sqrt_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Real.sqrt a * Real.sqrt b ≤ t / 2 * b + 1 / (2 * t) * a := by
  have h := two_mul_le_add_sq (t * Real.sqrt b) (Real.sqrt a)
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  have e : t / 2 * b + 1 / (2 * t) * a = (t ^ 2 * b + a) / (2 * t) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- The cut-off of electron `j` around the point `R`, times a component of a state: the Coulomb
inequality. -/
theorem cut_coulomb {n : ℕ} (Φ : H1State n) (s : Spin n) (j : Fin n) (R : E3) {θ : E3 → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ y, |θ y| ≤ 1) {B : ℝ} (hB : ∀ y, ‖fderiv ℝ θ y‖ ≤ B)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Pos n => (θ (x j - R) * ‖Φ.ψ s x‖) ^ 2 / ‖x j - R‖) ∧
    ∫ x : Pos n, (θ (x j - R) * ‖Φ.ψ s x‖) ^ 2 / ‖x j - R‖ ≤
      t / 2 * (∑ a : Fin 3, ∫ x : Pos n,
          (2 * (θ (x j - R) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
            + 2 * ((fderiv ℝ θ (x j - R) (EuclideanSpace.single a 1)) ^ 2 * ‖Φ.ψ s x‖ ^ 2)))
        + 1 / (2 * t) * ∫ x : Pos n, θ (x j - R) ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set X : Pos n → ℂ := fun x => (θ (x j - R) : ℂ) with hX
  have hr : ∀ x : Pos n, HasFDerivAt (fun x : Pos n => x j - R)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) j) x :=
    fun x => (hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const R
  have hXs : ContDiff ℝ ∞ X := by
    have h0 : ContDiff ℝ ∞ fun x : Pos n => x j - R :=
      ((contDiff_pi.1 contDiff_id) j).sub contDiff_const
    exact Complex.ofRealCLM.contDiff.comp (hθ.comp h0)
  have hXd : ∀ (x : Pos n) (a : Fin 3), partialDeriv X j a x
      = ((fderiv ℝ θ (x j - R) (EuclideanSpace.single a 1) : ℝ) : ℂ) := by
    intro x a
    have h2 := ((hθ.differentiable (by simp)) (x j - R)).hasFDerivAt.comp x (hr x)
    have h3 : HasFDerivAt X (Complex.ofRealCLM.comp
        ((fderiv ℝ θ (x j - R)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => E3) j))) x :=
      (Complex.ofRealCLM.hasFDerivAt).comp x h2
    unfold partialDeriv
    rw [h3.fderiv]
    simp
  set f : Pos n → ℂ := fun x => X x * Φ.ψ s x with hf
  set G : Fin 3 → Pos n → ℂ := fun a x =>
    X x * Φ.grad j a s x + partialDeriv X j a x * Φ.ψ s x with hG
  have hXn : ∀ x, ‖X x‖ = |θ (x j - R)| := fun x => by
    simp only [hX, Complex.norm_real, Real.norm_eq_abs]
  have hXle : ∀ x, ‖X x‖ ≤ 1 := fun x => (hXn x).trans_le (h1 _)
  have hdXle : ∀ x a, ‖partialDeriv X j a x‖ ≤ B := by
    intro x a
    rw [hXd, Complex.norm_real]
    refine ((fderiv ℝ θ (x j - R)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hB _
  have hXc : Continuous X := hXs.continuous
  have hdXc : ∀ a, Continuous (partialDeriv X j a) := fun a =>
    (hXs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfm : MemLp f 2 volume := by
    refine (Φ.ψ_memLp s).of_le (hXc.aestronglyMeasurable.mul
      (Φ.ψ_memLp s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    simp only [hf]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hXle x)
  have hGm : ∀ a, MemLp (G a) 2 volume := by
    intro a
    have h1 : MemLp (fun x => X x * Φ.grad j a s x) 2 volume := by
      refine (Φ.grad_memLp j a s).of_le (hXc.aestronglyMeasurable.mul
        (Φ.grad_memLp j a s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hXle x)
    have h2 : MemLp (fun x => partialDeriv X j a x * Φ.ψ s x) 2 volume := by
      refine (Φ.ψ_memLp s).of_le_mul (c := B) ((hdXc a).aestronglyMeasurable.mul
        (Φ.ψ_memLp s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hdXle x a) (norm_nonneg _)
    exact h1.add h2
  have hweak : ∀ a, HasWeakPartial f (G a) j a := fun a =>
    D69N.HasWeakPartial.smooth_mul X hXs ((Φ.ψ_memLp s).locallyIntegrable one_le_two)
      ((Φ.grad_memLp j a s).locallyIntegrable one_le_two) (Φ.weak j a s)
  obtain ⟨hi, hle⟩ := D69N.coulomb_le_of_hasWeakPartial f G j hfm hGm hweak R
  have hfn : ∀ x, ‖f x‖ ^ 2 = (θ (x j - R) * ‖Φ.ψ s x‖) ^ 2 := fun x => by
    simp only [hf]
    rw [norm_mul, hXn, mul_pow, mul_pow, sq_abs]
  simp only [hfn] at hi hle
  refine ⟨hi, hle.trans ?_⟩
  refine (sqrt_mul_sqrt_le (integral_nonneg fun x => sq_nonneg _)
    (Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _) ht).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
    (le_of_eq ?_)
  · have hθc : Continuous fun x : Pos n => θ (x j - R) :=
      hθ.continuous.comp ((continuous_apply j).sub continuous_const)
    have hθdc : Continuous fun x : Pos n =>
        fderiv ℝ θ (x j - R) (EuclideanSpace.single a 1) :=
      ((hθ.continuous_fderiv (by simp)).comp
        ((continuous_apply j).sub continuous_const)).clm_apply continuous_const
    have i1 : Integrable fun x : Pos n => θ (x j - R) ^ 2 * ‖Φ.grad j a s x‖ ^ 2 := by
      refine (Φ.integrable_grad_norm_sq j a s).bdd_mul (c := 1)
        (hθc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (h1 _)
    have i2 : Integrable fun x : Pos n =>
        (fderiv ℝ θ (x j - R) (EuclideanSpace.single a 1)) ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
      refine (Φ.integrable_norm_sq s).bdd_mul (c := B ^ 2)
        (hθdc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine ((fderiv ℝ θ (x j - R)).le_opNorm _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hB _
    refine integral_mono ((memLp_two_iff_integrable_sq_norm (hGm a).aestronglyMeasurable).1
      (hGm a)) ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
    have h3 : ‖G a x‖ ≤ |θ (x j - R)| * ‖Φ.grad j a s x‖
        + |fderiv ℝ θ (x j - R) (EuclideanSpace.single a 1)| * ‖Φ.ψ s x‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hXn, hXd, Complex.norm_real, Real.norm_eq_abs]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine h4.trans ((add_sq_le).trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, sq_abs, sq_abs, mul_add]
  · congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_pow _ _ _)

/-- The attraction felt by one electron is integrable against `|ψ|²`. -/
theorem integrable_attr (σ : Smear) {n : ℕ} (Φ : H1State n) (s : Spin n)
    (j : Fin n) (R : E3) : Integrable fun x : Pos n => σ.g0 (x j - R) * ‖Φ.ψ s x‖ ^ 2 := by
  refine (((Φ.coulomb_integrable s).1 j R).add ((Φ.integrable_norm_sq s).const_mul (σ.g 0))).mono'
    (((measurable_g0 σ).comp ((show Measurable fun x : Pos n => x j from measurable_pi_apply j).sub
      (measurable_const (a := R)))).aestronglyMeasurable.mul
      (Φ.integrable_norm_sq s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
    div_eq_mul_one_div, mul_comm (‖Φ.ψ s x‖ ^ 2), ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_g0_le σ _) (sq_nonneg _)

/-- `G°*ν(x_j) |ψ|²` is integrable. -/
theorem integrable_npot (σ : Smear) (mol : Molecule) {n : ℕ} (Φ : H1State n) (s : Spin n)
    (j : Fin n) : Integrable fun x : Pos n => npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2 := by
  have h : (fun x : Pos n => npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2) = fun x =>
      ∑ m, (mol.charge m : ℝ) * (σ.g0 (x j - mol.pos m) * ‖Φ.ψ s x‖ ^ 2) := by
    funext x
    rw [npot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  rw [h]
  exact integrable_finsetSum _ fun m _ => (integrable_attr σ Φ s j _).const_mul _

/-- **One electron.**  The attraction is at most a quarter of its kinetic energy plus a constant. -/
theorem attr_one (σ : Smear) (z : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (mol : Molecule),
    (∀ m, mol.charge m ≤ z) → (∀ l m, l ≠ m → 16 * σ.η ≤ ‖mol.pos l - mol.pos m‖) →
    ∀ (n : ℕ) (Φ : H1State n) (s : Spin n) (j : Fin n),
      ∫ x : Pos n, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2
        ≤ (1 / 4) * (∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2) + C * ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
  have hη := σ.η0
  let θ : ContDiffBump (0 : E3) := ⟨σ.η, 2 * σ.η, hη, by linarith⟩
  have hθs : ContDiff ℝ ∞ θ := θ.contDiff
  have hθd : Continuous (fderiv ℝ θ) := hθs.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (θ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hθd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hθ1 : ∀ y, |θ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg θ.nonneg]; exact θ.le_one
  set t : ℝ := 1 / (4 * ((z : ℝ) + 1)) with ht
  have ht0 : 0 < t := by positivity
  have hzt : (z : ℝ) * t ≤ 1 / 4 := by
    rw [ht, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set C : ℝ := (z : ℝ) * (3 * t * B ^ 2 + 1 / (2 * t)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun mol hz hsep n Φ s j => ?_⟩
  -- at most one cut-off is nonzero at a point
  have hsupp : ∀ (y : E3) (m : Fin mol.M), y - mol.pos m ∈ tsupport θ →
      ‖y - mol.pos m‖ ≤ 2 * σ.η := fun y m h => by
    rw [θ.tsupport_eq] at h
    simpa [Metric.mem_closedBall, dist_eq_norm] using h
  have huniq : ∀ (y : E3) (l m : Fin mol.M), y - mol.pos l ∈ tsupport θ →
      y - mol.pos m ∈ tsupport θ → l = m := by
    intro y l m hl hm
    by_contra hne
    have h1 := hsupp y l hl
    have h2 := hsupp y m hm
    have h3 := hsep l m hne
    have h4 : ‖mol.pos l - mol.pos m‖ ≤ ‖y - mol.pos m‖ + ‖y - mol.pos l‖ := by
      have := norm_sub_le (y - mol.pos m) (y - mol.pos l)
      rwa [sub_sub_sub_cancel_left] at this
    linarith
  have hS0 : ∀ y : E3, ∑ m : Fin mol.M, θ (y - mol.pos m) ^ 2 ≤ 1 := by
    intro y
    refine sum_le_of_subsingleton zero_le_one
      (fun m => pow_le_one₀ θ.nonneg θ.le_one) fun l m hl hm => ?_
    exact huniq y l m
      (subset_tsupport _ (Function.mem_support.2 (ne_zero_pow two_ne_zero hl)))
      (subset_tsupport _ (Function.mem_support.2 (ne_zero_pow two_ne_zero hm)))
  have hS1 : ∀ (y : E3) (a : Fin 3), ∑ m : Fin mol.M,
      (fderiv ℝ θ (y - mol.pos m) (EuclideanSpace.single a 1)) ^ 2 ≤ B ^ 2 := by
    intro y a
    have hmem : ∀ m : Fin mol.M,
        (fderiv ℝ θ (y - mol.pos m) (EuclideanSpace.single a 1)) ^ 2 ≠ 0 →
          y - mol.pos m ∈ tsupport θ := by
      intro m hm
      by_contra h
      rw [fderiv_of_notMem_tsupport ℝ h] at hm
      simp at hm
    refine sum_le_of_subsingleton (sq_nonneg _) (fun m => ?_)
      fun l m hl hm => huniq y l m (hmem l hl) (hmem m hm)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ θ (y - mol.pos m)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hB _
  -- integrability of the pieces
  have hθc : ∀ m : Fin mol.M, Continuous fun x : Pos n => θ (x j - mol.pos m) := fun m =>
    hθs.continuous.comp ((continuous_apply j).sub continuous_const)
  have hθdc : ∀ (m : Fin mol.M) (a : Fin 3), Continuous fun x : Pos n =>
      fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1) := fun m a =>
    (hθd.comp ((continuous_apply j).sub continuous_const)).clm_apply continuous_const
  have i0 : ∀ m : Fin mol.M,
      Integrable fun x : Pos n => θ (x j - mol.pos m) ^ 2 * ‖Φ.ψ s x‖ ^ 2 := fun m => by
    refine (Φ.integrable_norm_sq s).bdd_mul (c := 1)
      ((hθc m).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hθ1 _)
  have i1 : ∀ (m : Fin mol.M) (a : Fin 3), Integrable fun x : Pos n =>
      θ (x j - mol.pos m) ^ 2 * ‖Φ.grad j a s x‖ ^ 2 := fun m a => by
    refine (Φ.integrable_grad_norm_sq j a s).bdd_mul (c := 1)
      ((hθc m).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hθ1 _)
  have i2 : ∀ (m : Fin mol.M) (a : Fin 3), Integrable fun x : Pos n =>
      (fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1)) ^ 2 * ‖Φ.ψ s x‖ ^ 2 := by
    intro m a
    refine (Φ.integrable_norm_sq s).bdd_mul (c := B ^ 2)
      ((hθdc m a).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((fderiv ℝ θ (x j - mol.pos m)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hB _
  set K : ℝ := ∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2 with hK
  set P : ℝ := ∫ x, ‖Φ.ψ s x‖ ^ 2 with hP
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  have hP0 : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  -- the two sums over the nuclei
  have hsum0 : ∑ m : Fin mol.M, ∫ x : Pos n, θ (x j - mol.pos m) ^ 2 * ‖Φ.ψ s x‖ ^ 2 ≤ P := by
    rw [← integral_finsetSum _ fun m _ => i0 m]
    refine integral_mono (integrable_finsetSum _ fun m _ => i0 m) (Φ.integrable_norm_sq s)
      fun x => ?_
    show ∑ m, θ (x j - mol.pos m) ^ 2 * ‖Φ.ψ s x‖ ^ 2 ≤ ‖Φ.ψ s x‖ ^ 2
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hS0 _)
  have hsum1 : ∑ m : Fin mol.M, ∑ a : Fin 3, ∫ x : Pos n,
      (2 * (θ (x j - mol.pos m) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
        + 2 * ((fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1)) ^ 2 * ‖Φ.ψ s x‖ ^ 2))
      ≤ 2 * K + 6 * B ^ 2 * P := by
    have e : 2 * K + 6 * B ^ 2 * P
        = ∑ a : Fin 3, (2 * (∫ x, ‖Φ.grad j a s x‖ ^ 2) + 2 * B ^ 2 * P) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hK, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [Finset.sum_comm, e]
    refine Finset.sum_le_sum fun a _ => ?_
    have i3 : ∀ m : Fin mol.M, Integrable fun x : Pos n =>
        2 * (θ (x j - mol.pos m) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
          + 2 * ((fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1)) ^ 2
            * ‖Φ.ψ s x‖ ^ 2) := fun m => ((i1 m a).const_mul 2).add ((i2 m a).const_mul 2)
    have i4 : Integrable fun x : Pos n =>
        2 * ‖Φ.grad j a s x‖ ^ 2 + 2 * B ^ 2 * ‖Φ.ψ s x‖ ^ 2 :=
      ((Φ.integrable_grad_norm_sq j a s).const_mul 2).add
        ((Φ.integrable_norm_sq s).const_mul _)
    have e2 : 2 * (∫ x, ‖Φ.grad j a s x‖ ^ 2) + 2 * B ^ 2 * P
        = ∫ x : Pos n, (2 * ‖Φ.grad j a s x‖ ^ 2 + 2 * B ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
      rw [integral_add ((Φ.integrable_grad_norm_sq j a s).const_mul 2)
        ((Φ.integrable_norm_sq s).const_mul _), integral_const_mul, integral_const_mul]
    rw [← integral_finsetSum _ fun m _ => i3 m, e2]
    refine integral_mono (integrable_finsetSum _ fun m _ => i3 m) i4 fun x => ?_
    show ∑ m : Fin mol.M, (2 * (θ (x j - mol.pos m) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
        + 2 * ((fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1)) ^ 2 * ‖Φ.ψ s x‖ ^ 2))
      ≤ 2 * ‖Φ.grad j a s x‖ ^ 2 + 2 * B ^ 2 * ‖Φ.ψ s x‖ ^ 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_mul, mul_assoc 2 (B ^ 2)]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    · exact mul_le_of_le_one_left (sq_nonneg _) (hS0 _)
    · exact mul_le_mul_of_nonneg_right (hS1 _ _) (sq_nonneg _)
  -- one nucleus
  have hone : ∀ m : Fin mol.M,
      ∫ x : Pos n, (mol.charge m : ℝ) * (σ.g0 (x j - mol.pos m) * ‖Φ.ψ s x‖ ^ 2)
        ≤ (z : ℝ) * (t / 2 * (∑ a : Fin 3, ∫ x : Pos n,
            (2 * (θ (x j - mol.pos m) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
              + 2 * ((fderiv ℝ θ (x j - mol.pos m) (EuclideanSpace.single a 1)) ^ 2
                * ‖Φ.ψ s x‖ ^ 2)))
          + 1 / (2 * t) * ∫ x : Pos n, θ (x j - mol.pos m) ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
    intro m
    obtain ⟨hi, hle⟩ := cut_coulomb Φ s j (mol.pos m) hθs hθ1 hB ht0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg z))
    rw [← integral_const_mul]
    refine integral_mono ((integrable_attr σ Φ s j _).const_mul _) (hi.const_mul _)
      fun x => ?_
    show (mol.charge m : ℝ) * (σ.g0 (x j - mol.pos m) * ‖Φ.ψ s x‖ ^ 2)
      ≤ (z : ℝ) * ((θ (x j - mol.pos m) * ‖Φ.ψ s x‖) ^ 2 / ‖x j - mol.pos m‖)
    have hrhs : 0 ≤ (θ (x j - mol.pos m) * ‖Φ.ψ s x‖) ^ 2 / ‖x j - mol.pos m‖ :=
      div_nonneg (sq_nonneg _) (norm_nonneg _)
    rcases le_or_gt σ.η ‖x j - mol.pos m‖ with h | h
    · rw [g0_eq_zero σ h, zero_mul, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hrhs
    · have h1 : θ (x j - mol.pos m) = 1 :=
        θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using h.le)
      have h2 : σ.g0 (x j - mol.pos m) * ‖Φ.ψ s x‖ ^ 2
          ≤ (θ (x j - mol.pos m) * ‖Φ.ψ s x‖) ^ 2 / ‖x j - mol.pos m‖ := by
        rw [h1, one_mul, div_eq_mul_one_div, mul_comm (‖Φ.ψ s x‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (g0_le σ _) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hz m) hrhs)
  have e : (fun x : Pos n => npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2) = fun x =>
      ∑ m, (mol.charge m : ℝ) * (σ.g0 (x j - mol.pos m) * ‖Φ.ψ s x‖ ^ 2) := by
    funext x
    rw [npot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  rw [e, integral_finsetSum _ fun m _ => (integrable_attr σ Φ s j _).const_mul _]
  refine (Finset.sum_le_sum fun m _ => hone m).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum1
    (by positivity)) (mul_le_mul_of_nonneg_left hsum0 (by positivity)))
    (Nat.cast_nonneg z)).trans ?_
  have h5 : (z : ℝ) * (t / 2 * (2 * K + 6 * B ^ 2 * P) + 1 / (2 * t) * P)
      = (z : ℝ) * t * K + C * P := by
    rw [hC]; ring
  rw [h5]
  exact add_le_add (mul_le_mul_of_nonneg_right hzt hK0) le_rfl

end Results.Wall.Stab

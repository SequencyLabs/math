/-
Kinetic energy at prescribed density: every density of the headlines has an admissible operator.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Infimum
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The infimum `T` is over a nonempty set and is finite

For `d, q ≥ 1` and every `ρ ≥ 0` with `√ρ ∈ H¹(ℝ^d)` there is an operator `0 ≤ γ ≤ 1` with density
exactly `ρ` and finite kinetic energy (`exists_admissible`).  Hence `T(ρ) < ∞`
(`kineticInf_ne_top`).  This is proved here directly and does not use any of the headlines.

**Construction.**  Let `N ≥ 2 ∫ ρ` and `f_k(x) = N^{-1/2} e^{2πi t k x·a} √ρ(x) e` for `k < N`, with
unit vectors `a ∈ ℝ^d` and `e ∈ ℂ^q`.  Then `∑_k |f_k|² = ρ` for every `t`.  The inner products are
`⟨f_k, f_l⟩ = N^{-1} ∫ ρ(x) e^{2πi t (l-k) x·a} dx`.  By the Riemann–Lebesgue lemma they tend to `0`
as `t → ∞` for `k ≠ l`, and they are at most `1/2` for `k = l`.  So `∑_k |f_k⟩⟨f_k| ≤ 1` for large
`t`, and the energy is finite for each `t`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff InnerProductSpace Topology

namespace Kinetic

variable {d q : ℕ}

/-! ## Plane waves -/

/-- The plane wave `e^{2πi x·a}`. -/
noncomputable def planeWave (a x : Pos d) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪a, x⟫_ℝ : ℝ) : ℂ) * Complex.I)

theorem norm_planeWave (a x : Pos d) : ‖planeWave a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem hasFDerivAt_planeWave (a x : Pos d) : HasFDerivAt (planeWave a)
    (planeWave a x • ((Complex.ofRealCLM.comp ((2 * Real.pi) • innerSL ℝ a)).smulRight
      Complex.I)) x := by
  have h1 : HasFDerivAt (fun x : Pos d => ((2 * Real.pi * ⟪a, x⟫_ℝ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 * Real.pi) • innerSL ℝ a)) x :=
    (Complex.ofRealCLM.comp ((2 * Real.pi) • innerSL ℝ a)).hasFDerivAt
  exact (h1.mul_const' Complex.I).cexp

theorem contDiff_planeWave (a : Pos d) : ContDiff ℝ ∞ (planeWave a) := by
  have h1 : ContDiff ℝ ∞ (fun x : Pos d => ((2 * Real.pi * ⟪a, x⟫_ℝ : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.comp ((2 * Real.pi) • innerSL ℝ a)).contDiff
  exact (h1.mul contDiff_const).cexp

theorem norm_fderiv_planeWave_le (a : Pos d) (j : Fin d) (x : Pos d) :
    ‖fderiv ℝ (planeWave a) x (EuclideanSpace.single j 1)‖ ≤ 2 * Real.pi * ‖a‖ := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  rw [(hasFDerivAt_planeWave a x).fderiv]
  have h1 : ‖⟪a, (EuclideanSpace.single j 1 : Pos d)⟫_ℝ‖ ≤ ‖a‖ := by
    simpa using norm_inner_le_norm (𝕜 := ℝ) a (EuclideanSpace.single j 1 : Pos d)
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
    norm_planeWave, Complex.norm_real, Complex.norm_I, one_mul, mul_one, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg hπ]
  gcongr

theorem conj_planeWave_mul (a b x : Pos d) :
    (starRingEnd ℂ) (planeWave a x) * planeWave b x = Real.fourierChar (-⟪x, a - b⟫_ℝ) := by
  rw [planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, Real.fourierChar_apply]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_right, real_inner_comm a x,
    real_inner_comm b x]
  push_cast
  ring

/-! ## Orbitals multiplied by plane waves -/

theorem memLp_planeWave_smul (a : Pos d) (g : OneBody d q) :
    MemLp (fun x => planeWave a x • g x) 2 volume :=
  (Lp.memLp g).of_le
    ((contDiff_planeWave a).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
    (.of_forall fun x => by rw [norm_smul, norm_planeWave, one_mul])

/-- The orbital `x ↦ e^{2πi x·a} g(x)`. -/
noncomputable def boost (a : Pos d) (g : OneBody d q) : OneBody d q :=
  (memLp_planeWave_smul a g).toLp

theorem coeFn_boost (a : Pos d) (g : OneBody d q) :
    boost a g =ᵐ[volume] fun x => planeWave a x • g x := MemLp.coeFn_toLp _

theorem memH1_boost (a : Pos d) {g : OneBody d q}
    (hg : MemH1 (g : Pos d → EuclideanSpace ℂ (Fin q))) :
    MemH1 (boost a g : Pos d → EuclideanSpace ℂ (Fin q)) := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨_, (hG.smooth_smul (contDiff_planeWave a) (fun x => (norm_planeWave a x).le)
    (norm_fderiv_planeWave_le a)).congr (coeFn_boost a g).symm⟩

theorem inner_boost (a b : Pos d) (g : OneBody d q) : ⟪boost a g, boost b g⟫_ℂ =
    ∫ x, Real.fourierChar (-⟪x, a - b⟫_ℝ) • ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boost a g, coeFn_boost b g] with x h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc,
    conj_planeWave_mul, Circle.smul_def, smul_eq_mul]
  push_cast
  rfl

/-- `⟨e^{2πi t k x·a} g, e^{2πi t l x·a} g⟩ → 0` as `t → ∞` for `k ≠ l`. -/
theorem tendsto_inner_boost {a : Pos d} (ha : a ≠ 0) (g : OneBody d q) {k l : ℕ} (hkl : k ≠ l) :
    Tendsto (fun t : ℝ => ⟪boost ((t * k) • a) g, boost ((t * l) • a) g⟫_ℂ) atTop (𝓝 0) := by
  simp_rw [inner_boost]
  have hkl' : (k : ℝ) - l ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hkl)
  have h1 : Tendsto (fun t : ℝ => (t * k) • a - (t * l) • a) atTop (cocompact (Pos d)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h2 (t : ℝ) : ‖(t * k) • a - (t * l) • a‖ = |t| * (|(k : ℝ) - l| * ‖a‖) := by
      rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    simp_rw [h2]
    exact tendsto_abs_atTop_atTop.atTop_mul_const
      (mul_pos (abs_pos.2 hkl') (norm_pos_iff.2 ha))
  exact (tendsto_integral_exp_inner_smul_cocompact
    (f := fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ))).comp h1

/-! ## Existence -/

open InnerProductSpace in
/-- **The infimum is over a nonempty set.** For `d, q ≥ 1`, every `ρ ≥ 0` with `√ρ ∈ H¹(ℝ^d)` is
the density of an admissible operator of finite kinetic energy. -/
theorem exists_admissible (hd : 1 ≤ d) (hq : 1 ≤ q) {ρ : Pos d → ℝ} (h : IsH1Density ρ) :
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧ kinetic γ ≠ ⊤ := by
  have hm0 : 0 ≤ ∫ x, ρ x := integral_nonneg_of_ae h.nonneg
  let e : EuclideanSpace ℂ (Fin q) := EuclideanSpace.single ⟨0, hq⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let a : Pos d := EuclideanSpace.single ⟨0, hd⟩ 1
  have ha : a ≠ 0 := norm_ne_zero_iff.1 (by simp [a])
  let g : OneBody d q := sqrtOrbital h e
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * ∫ x, ρ x)
  let N : ℕ := n + 1
  have hN : (0 : ℝ) < N := by positivity
  have hNm : ∫ x, ρ x ≤ N / 2 := by
    have : (N : ℝ) = n + 1 := by simp [N]
    linarith
  let c : ℂ := ((√(N : ℝ))⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = (N : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hN.le]
  -- a frequency for which all inner products of different orbitals are small
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ k l : Fin N, k ≠ l →
      ‖⟪boost ((t * (k : ℕ)) • a) g, boost ((t * (l : ℕ)) • a) g⟫_ℂ‖ ≤ 1 / 2 := by
    have h1 : ∀ᶠ t : ℝ in atTop, ∀ k l : Fin N, k ≠ l →
        ‖⟪boost ((t * (k : ℕ)) • a) g, boost ((t * (l : ℕ)) • a) g⟫_ℂ‖ ≤ 1 / 2 := by
      refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
      by_cases hkl : k = l
      · exact .of_forall fun t h => absurd hkl h
      · have h2 := (tendsto_inner_boost ha g (Fin.val_ne_of_ne hkl)).norm
        rw [norm_zero] at h2
        filter_upwards [h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with t h3 _
        exact h3
    exact h1.exists
  let f (k : Fin N) : OneBody d q := c • boost ((t * (k : ℕ)) • a) g
  have hinner (k l : Fin N) :
      ‖⟪f k, f l⟫_ℂ‖ ≤ (N : ℝ)⁻¹ * (if k = l then (N : ℝ) / 2 else 1 / 2) := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc,
      ← sq, hc]
    gcongr
    split_ifs with hkl
    · subst hkl
      refine le_trans (le_of_eq ?_) hNm
      rw [inner_boost]
      have h1 : ∫ x, Real.fourierChar (-⟪x, (t * (k : ℕ)) • a - (t * (k : ℕ)) • a⟫_ℝ) •
          ((‖g x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ρ x : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [norm_sqrtOrbital_sq h he] with x hx
        rw [hx]
        simp
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hm0]
    · exact ht k l hkl
  have hgram (k : Fin N) : ∑ l, ‖⟪f k, f l⟫_ℂ‖ ≤ 1 := by
    have h1 (l : Fin N) : (N : ℝ)⁻¹ * (if k = l then (N : ℝ) / 2 else 1 / 2) ≤
        (if k = l then 1 / 2 else 0) + (N : ℝ)⁻¹ * (1 / 2) := by
      split_ifs
      · have : (N : ℝ)⁻¹ * (N / 2) = 1 / 2 := by field_simp
        rw [this]
        have : 0 ≤ (N : ℝ)⁻¹ * (1 / 2) := by positivity
        linarith
      · linarith
    calc ∑ l, ‖⟪f k, f l⟫_ℂ‖
        ≤ ∑ l, ((if k = l then 1 / 2 else 0) + (N : ℝ)⁻¹ * (1 / 2)) :=
          Finset.sum_le_sum fun l _ => (hinner k l).trans (h1 l)
      _ = 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ k,
            ite_eq_left (Finset.mem_univ k), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN.ne']
          norm_num
  have hle := sum_rankOne_le_one (norm_sum_smul_sq_le hgram)
  have hH (k : Fin N) : dirichlet (f k) < ⊤ := by
    rw [dirichlet_smul_coe]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top)
      (dirichlet_lt_top_iff.2 (memH1_boost _ (memH1_sqrtOrbital h he)))
  refine ⟨∑ k, rankOne ℂ (f k) (f k), (admissible_sum_rankOne hle).congr ?_, ?_⟩
  · have h3 : ∀ᵐ x, ∀ k, ‖f k x‖ ^ 2 = (N : ℝ)⁻¹ * ρ x := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Lp.coeFn_smul c (boost ((t * (k : ℕ)) • a) g),
        coeFn_boost ((t * (k : ℕ)) • a) g, norm_sqrtOrbital_sq h he] with x h1 h2 h3
      rw [h1, Pi.smul_apply, norm_smul, mul_pow, hc, h2, norm_smul, norm_planeWave, one_mul, h3]
    filter_upwards [h3] with x hx
    simp_rw [hx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN.ne', one_mul]
  · rw [kinetic_sum_rankOne fun k => dirichlet_lt_top_iff.1 (hH k)]
    exact (ENNReal.sum_lt_top.2 fun k _ => hH k).ne

/-- `T(ρ) < ∞` for `d, q ≥ 1` and every density `ρ` of the headlines. -/
theorem kineticInf_ne_top (hd : 1 ≤ d) (hq : 1 ≤ q) {ρ : Pos d → ℝ} (h : IsH1Density ρ) :
    kineticInf q ρ ≠ ⊤ :=
  kineticInf_ne_top_iff.2 (exists_admissible hd hq h)

end Kinetic

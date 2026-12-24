module

public import NextOrder.Fourth.DefsGauss
public import Kinetic.Sanity.WeakGradient

/-!
# Test functions are dense in `H¹(ℝ^d)` (node A1)

First `f` is replaced by `φ ⋆ f` with a smooth probability density `φ` of small support: the weak
gradient of `φ ⋆ f` is `φ ⋆ g`, the function `φ ⋆ f` is smooth, and `φ ⋆ g → g` in `L²` because
translations are continuous in `L²`.  Then the smooth function is multiplied by `χ(x/R)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsWeakGradient)
open scoped ENNReal ContDiff Convolution

namespace NextOrder.Fourth.G13

variable {d : ℕ}

/-- A real function with a finite integral of its square, computed in `[0,∞]`. -/
theorem of_lintegral_sq_le {u : Pos d → ℝ} (hm : AEStronglyMeasurable u volume) {η : ℝ}
    (hη : 0 ≤ η) (h : ∫⁻ x, ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal η) :
    MemLp u 2 volume ∧ ∫ x, u x ^ 2 ≤ η := by
  have h0 : 0 ≤ᵐ[volume] fun x => u x ^ 2 := .of_forall fun x => sq_nonneg _
  have hi : Integrable fun x => u x ^ 2 := by
    refine ⟨hm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hη, ofReal_integral_eq_lintegral_ofReal hi h0]
  exact h

/-- Translations are continuous in `L²`. -/
theorem translate_small {g : Pos d → ℝ} (hg : MemLp g 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y : Pos d, ‖y‖ < r →
      ∫⁻ x, ENNReal.ofReal ((g (x - y) - g x) ^ 2) ≤ ENNReal.ofReal η := by
  let T : C(Pos d, C(Pos d, Pos d)) :=
    (ContinuousMap.mk (fun a : Pos d × Pos d => a.2 - a.1) (by fun_prop)).curry
  have hT (y : Pos d) : MeasurePreserving (T y) volume volume := measurePreserving_sub_right _ y
  have hc : Continuous fun y => Lp.compMeasurePreserving (T y) (hT y) hg.toLp :=
    continuous_const.compMeasurePreservingLp T.continuous hT (by simp)
  have h0 := Metric.tendsto_nhds_nhds.1 (hc.tendsto 0) (√η) (Real.sqrt_pos.2 hη)
  obtain ⟨r, hr, h⟩ := h0
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 := h (by simpa using hy)
  have e1 (y : Pos d) : Lp.compMeasurePreserving (T y) (hT y) hg.toLp =
      (hg.comp_measurePreserving (hT y)).toLp := Lp.toLp_compMeasurePreserving hg (hT y)
  rw [e1, e1, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at h1
  have hm := (hg.comp_measurePreserving (hT y)).sub (hg.comp_measurePreserving (hT 0))
  have e2 : (g ∘ T y - g ∘ T 0) = fun x => g (x - y) - g x := by
    funext x
    simp [T]
  rw [e2] at h1 hm
  have h2 : ∫ x, (g (x - y) - g x) ^ 2 ≤ η := by
    have h3 := hm.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
    rw [h3, ENNReal.toReal_ofReal (by positivity)] at h1
    have h4 : (0 : ℝ) ≤ ∫ x, ‖g (x - y) - g x‖ ^ (ENNReal.toReal 2) :=
      integral_nonneg fun x => by positivity
    have h5 := h1.le
    rw [Real.le_sqrt (by positivity) hη.le, ← Real.rpow_natCast, ← Real.rpow_mul h4] at h5
    simpa using h5
  rw [← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h2

/-- **Jensen's inequality** for the square and a probability density `φ`. -/
theorem jensen_sq {φ : Pos d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) {g : Pos d → ℝ} (hg : MemLp g 2 volume) (x : Pos d) :
    ENNReal.ofReal (((∫ y, φ y * g (x - y)) - g x) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal ((g (x - y) - g x) ^ 2) := by
  have hgx : MemLp (fun y => g (x - y)) 2 volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have i0 : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have i1 : Integrable fun y => φ y * g (x - y) :=
    Kinetic.integrable_smul_of_memLp (𝕜 := ℝ) hφ hc hgx
  have i2 : Integrable fun y => φ y * g (x - y) ^ 2 :=
    hgx.integrable_sq.bdd_mul hφ.aestronglyMeasurable (.of_forall hC)
  set m := (∫ y, φ y * g (x - y)) - g x
  have i3 : Integrable fun y => φ y * (g (x - y) - g x) ^ 2 := by
    refine ((i2.sub (i1.const_mul (2 * g x))).add (i0.const_mul (g x ^ 2))).congr
      (.of_forall fun y => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have e : ∫ y, φ y * (g (x - y) - g x - m) ^ 2 =
      (∫ y, φ y * (g (x - y) - g x) ^ 2) - m ^ 2 := by
    have e1 : (fun y => φ y * (g (x - y) - g x - m) ^ 2) = fun y =>
        φ y * (g (x - y) - g x) ^ 2 - 2 * m * (φ y * g (x - y)) +
          (2 * m * g x + m ^ 2) * φ y := by
      funext y; ring
    have i4 : Integrable fun y =>
        φ y * (g (x - y) - g x) ^ 2 - 2 * m * (φ y * g (x - y)) := i3.sub (i1.const_mul _)
    rw [e1, integral_add i4 (i0.const_mul _), integral_sub i3 (i1.const_mul _),
      integral_const_mul, integral_const_mul, h1]
    have : ∫ y, φ y * g (x - y) = m + g x := by simp [m]
    rw [this]; ring
  have p : 0 ≤ ∫ y, φ y * (g (x - y) - g x - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (h0 y) (sq_nonneg _)
  have q : ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal ((g (x - y) - g x) ^ 2) =
      ENNReal.ofReal (∫ y, φ y * (g (x - y) - g x) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i3
      (.of_forall fun y => mul_nonneg (h0 y) (sq_nonneg _))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (h0 y)).symm
  rw [q]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Mollifiers converge in `L²`.**  If `‖g(· - y) - g‖² ≤ η` on the support of the probability
density `φ`, then `‖φ ⋆ g - g‖² ≤ η`. -/
theorem mollify_close {φ : Pos d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) {g : Pos d → ℝ} (hg : MemLp g 2 volume) {η : ℝ}
    (h : ∀ y, φ y ≠ 0 → ∫⁻ x, ENNReal.ofReal ((g (x - y) - g x) ^ 2) ≤ ENNReal.ofReal η) :
    ∫⁻ x, ENNReal.ofReal (((∫ y, φ y * g (x - y)) - g x) ^ 2) ≤ ENNReal.ofReal η := by
  have hm : AEMeasurable (fun p : Pos d × Pos d =>
      ENNReal.ofReal (φ p.2) * ENNReal.ofReal ((g (p.1 - p.2) - g p.1) ^ 2))
      (volume.prod volume) := by
    have m1 : AEStronglyMeasurable (fun p : Pos d × Pos d => g (p.1 - p.2))
        (volume.prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have m2 : AEStronglyMeasurable (fun p : Pos d × Pos d => g p.1) (volume.prod volume) :=
      hg.aestronglyMeasurable.comp_fst
    exact (hφ.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable.mul
      ((m1.sub m2).pow 2).aemeasurable.ennreal_ofReal
  calc _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal ((g (x - y) - g x) ^ 2) :=
        lintegral_mono fun x => jensen_sq hφ hc h0 h1 hg x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (φ y) * ENNReal.ofReal ((g (x - y) - g x) ^ 2) :=
        lintegral_lintegral_swap hm
    _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal η := by
        refine lintegral_mono fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hy : φ y = 0
        · simp [hy]
        · gcongr
          exact h y hy
    _ = ENNReal.ofReal η := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hc)
            (.of_forall h0), h1]
        simp

/-- The partial derivatives of `φ ⋆ f` are `φ ⋆ g_j`, if `g` is the weak gradient of `f`. -/
theorem fderiv_mollify {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (hf : IsWeakGradient f g)
    {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin d) (x : Pos d) :
    fderiv ℝ (fun x => ∫ y, φ y * f (x - y)) x (EuclideanSpace.single j 1) =
      ∫ y, φ y * g j (x - y) := by
  have hl : LocallyIntegrable f volume := hf.memLp.locallyIntegrable (by norm_num)
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hφ.of_le (by simp)) hl x
  have h2 : (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) = fun x => ∫ y, φ y * f (x - y) := rfl
  rw [h2] at h1
  have hex := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Pos d)) (hφ.continuous_fderiv (by simp)) hl x
  rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  have e1 : ∫ t, (((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Pos d) (fderiv ℝ φ t)) (f (x - t)))
      (EuclideanSpace.single j 1) =
      ∫ t, fderiv ℝ φ t (EuclideanSpace.single j 1) * f (x - t) := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [ContinuousLinearMap.precompL_apply]
  rw [e1]
  have e2 := integral_sub_left_eq_self
    (fun t => fderiv ℝ φ t (EuclideanSpace.single j 1) * f (x - t)) volume x
  have e3 := integral_sub_left_eq_self (fun t => φ t * g j (x - t)) volume x
  rw [← e2, ← e3]
  simp only [sub_sub_cancel]
  have hψ : ContDiff ℝ ∞ fun t => φ (x - t) := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun t => φ (x - t) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have e4 := hf.integral_eq j _ hψ hψc
  have e5 (t : Pos d) : fderiv ℝ (fun t => φ (x - t)) t (EuclideanSpace.single j 1) =
      -fderiv ℝ φ (x - t) (EuclideanSpace.single j 1) := by
    have h := ((hφ.differentiable (by simp) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t)))
    have h' : fderiv ℝ (fun t => φ (x - t)) t = _ := h.fderiv
    rw [h']
    simp
  simp only [e5, smul_eq_mul, neg_mul, integral_neg, neg_inj] at e4
  exact e4

/-- Smooth functions are dense in `H¹`. -/
theorem exists_smooth {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (hf : IsWeakGradient f g)
    {η : ℝ} (hη : 0 < η) : ∃ u : Pos d → ℝ, ContDiff ℝ ∞ u ∧ MemLp u 2 volume ∧
      (∀ j, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) 2 volume) ∧
      ∫ x, (f x - u x) ^ 2 ≤ η ∧
      ∀ j, ∫ x, (g j x - fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2 ≤ η := by
  obtain ⟨r, hr, h⟩ := translate_small hf.memLp hη
  choose r' hr' h' using fun j => translate_small (hf.memLp_grad j) hη
  obtain ⟨s, hs, hsr, hsr'⟩ : ∃ s > 0, s ≤ r ∧ ∀ j, s ≤ r' j := by
    have : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ r ∧ ∀ j, s ≤ r' j := by
      refine (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr)).and ?_
      exact eventually_all.2 fun j =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr' j))
    obtain ⟨s, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  let b : ContDiffBump (0 : Pos d) := ⟨s / 2, s, by linarith, by linarith⟩
  let φ : Pos d → ℝ := b.normed volume
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hc : HasCompactSupport φ := b.hasCompactSupport_normed
  have h0 : ∀ x, 0 ≤ φ x := b.nonneg_normed
  have h1 : ∫ x, φ x = 1 := b.integral_normed
  have hsup (y : Pos d) (hy : φ y ≠ 0) : ‖y‖ < s := by
    have : y ∈ Function.support φ := hy
    rw [b.support_normed_eq] at this
    simpa using this
  have hl : LocallyIntegrable f volume := hf.memLp.locallyIntegrable (by norm_num)
  have hu : ContDiff ℝ ∞ fun x => ∫ y, φ y * f (x - y) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ hl
  have key {v w : Pos d → ℝ} (hv : MemLp v 2 volume) (hw : Continuous w)
      (hwv : ∀ x, w x = ∫ y, φ y * v (x - y))
      (hvy : ∀ y, ‖y‖ < s → ∫⁻ x, ENNReal.ofReal ((v (x - y) - v x) ^ 2) ≤ ENNReal.ofReal η) :
      MemLp w 2 volume ∧ ∫ x, (v x - w x) ^ 2 ≤ η := by
    have h2 := mollify_close hφ.continuous hc h0 h1 hv fun y hy => hvy y (hsup y hy)
    simp only [← hwv] at h2
    obtain ⟨h3, h4⟩ := of_lintegral_sq_le
      (hw.aestronglyMeasurable.sub hv.aestronglyMeasurable) hη.le h2
    refine ⟨by simpa using h3.add hv, ?_⟩
    simpa only [Pi.sub_apply, sub_sq_comm] using h4
  have a := key hf.memLp hu.continuous (fun _ => rfl) fun y hy => h y (hy.trans_le hsr)
  have a' (j : Fin d) := key (hf.memLp_grad j)
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun x => fderiv_mollify hf hφ hc j x) fun y hy => h' j y (hy.trans_le (hsr' j))
  exact ⟨_, hu, a.1, fun j => (a' j).1, a.2, fun j => (a' j).2⟩

/-- A smooth function of `H¹` is approximated by its products with `χ(x/R)`. -/
theorem exists_cutoff {u : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (hL : MemLp u 2 volume)
    (hL' : ∀ j, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) 2 volume)
    {η : ℝ} (hη : 0 < η) : ∃ v : Pos d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      ∫ x, (u x - v x) ^ 2 ≤ η ∧
      ∀ j, ∫ x, (fderiv ℝ u x (EuclideanSpace.single j 1) -
        fderiv ℝ v x (EuclideanSpace.single j 1)) ^ 2 ≤ η := by
  let b : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbd : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hbd.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hc0 (n : ℕ) : 0 < c n := by positivity
  have hc1 (n : ℕ) : c n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hcl : Tendsto c atTop (𝓝 0) := by
    simpa [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcx (x : Pos d) : Tendsto (fun n => c n • x) atTop (𝓝 0) := by
    simpa using hcl.smul_const x
  let v : ℕ → Pos d → ℝ := fun n x => b (c n • x) * u x
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := (hb.comp (contDiff_const_smul (c n))).mul hu
  have hvc (n : ℕ) : HasCompactSupport (v n) :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (c n) (hc0 n).ne')).mul_right
  have hD (n : ℕ) (j : Fin d) (x : Pos d) : fderiv ℝ (v n) x (EuclideanSpace.single j 1) =
      b (c n • x) * fderiv ℝ u x (EuclideanSpace.single j 1) +
        c n * fderiv ℝ b (c n • x) (EuclideanSpace.single j 1) * u x := by
    have h1 : HasFDerivAt (fun x => b (c n • x)) _ x :=
      (hb.differentiable (by simp) (c n • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (c n))
    have h2 := h1.mul (hu.differentiable (by simp) x).hasFDerivAt
    have h3 : fderiv ℝ (v n) x = _ := h2.fderiv
    rw [h3]
    simp
    ring
  have hone (x : Pos d) : ∀ᶠ n in atTop, b (c n • x) = 1 := by
    have : ∀ᶠ y in 𝓝 (0 : Pos d), b y = 1 := b.eventuallyEq_one
    exact (hcx x).eventually this
  have hb01 (y : Pos d) : 0 ≤ b y ∧ b y ≤ 1 := ⟨b.nonneg, b.le_one⟩
  have t1 : Tendsto (fun n => ∫ x, (u x - v n x) ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n x => (u x - v n x) ^ 2) (f := fun _ => 0) (fun x => u x ^ 2)
      (fun n => ((hu.continuous.sub (hv n).continuous).pow 2).aestronglyMeasurable)
      hL.integrable_sq (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · simpa using this
    · obtain ⟨h1, h2⟩ := hb01 (c n • x)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have : (u x - v n x) ^ 2 = (1 - b (c n • x)) ^ 2 * u x ^ 2 := by simp only [v]; ring
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone x] with n hn
      simp [v, hn]
  have t2 (j : Fin d) : Tendsto (fun n => ∫ x, (fderiv ℝ u x (EuclideanSpace.single j 1) -
      fderiv ℝ (v n) x (EuclideanSpace.single j 1)) ^ 2) atTop (𝓝 0) := by
    have hB (y : Pos d) : |fderiv ℝ b y (EuclideanSpace.single j 1)| ≤ C := by
      have := (fderiv ℝ b y).le_of_opNorm_le (hC y) (EuclideanSpace.single j 1)
      simpa using this
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n x => (fderiv ℝ u x (EuclideanSpace.single j 1) -
        fderiv ℝ (v n) x (EuclideanSpace.single j 1)) ^ 2) (f := fun _ => 0)
      (fun x => 2 * fderiv ℝ u x (EuclideanSpace.single j 1) ^ 2 + 2 * C ^ 2 * u x ^ 2)
      (fun n => ((((hu.continuous_fderiv (by simp)).clm_apply continuous_const).sub
        (((hv n).continuous_fderiv (by simp)).clm_apply continuous_const)).pow
          2).aestronglyMeasurable)
      (((hL' j).integrable_sq.const_mul 2).add (hL.integrable_sq.const_mul (2 * C ^ 2)))
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · simpa using this
    · obtain ⟨h1, h2⟩ := hb01 (c n • x)
      rw [Real.norm_of_nonneg (sq_nonneg _), hD]
      set D := fderiv ℝ u x (EuclideanSpace.single j 1)
      set B := fderiv ℝ b (c n • x) (EuclideanSpace.single j 1)
      have q1 : (c n * B) ^ 2 ≤ C ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hC0, abs_mul, abs_of_pos (hc0 n)]
        calc c n * |B| ≤ 1 * C := mul_le_mul (hc1 n) (hB _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      have q2 : (1 - b (c n • x)) ^ 2 ≤ 1 := by nlinarith
      have q3 := mul_le_mul_of_nonneg_right q1 (sq_nonneg (u x))
      have q4 := mul_le_mul_of_nonneg_right q2 (sq_nonneg D)
      nlinarith [sq_nonneg ((1 - b (c n • x)) * D + c n * B * u x)]
    · have l1 : Tendsto (fun n => (c n * C * |u x|) ^ 2) atTop (𝓝 0) := by
        have := ((hcl.mul_const C).mul_const |u x|).pow 2
        simpa using this
      refine squeeze_zero' (.of_forall fun n => sq_nonneg _) ?_ l1
      filter_upwards [hone x] with n hn
      rw [hD, hn, sq_le_sq]
      have : fderiv ℝ u x (EuclideanSpace.single j 1) - (1 * fderiv ℝ u x
          (EuclideanSpace.single j 1) + c n * fderiv ℝ b (c n • x) (EuclideanSpace.single j 1) *
          u x) = -(c n * fderiv ℝ b (c n • x) (EuclideanSpace.single j 1) * u x) := by ring
      rw [this, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg hC0]
      gcongr
      exact hB _
  have := (t1.eventually (eventually_le_nhds hη)).and
    (eventually_all.2 fun j => (t2 j).eventually (eventually_le_nhds hη))
  obtain ⟨n, h1, h2⟩ := this.exists
  exact ⟨v n, hv n, hvc n, h1, h2⟩

/-- Triangle inequality for the square of the distance in `L²`. -/
theorem integral_sub_sq_le {u v w : Pos d → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : MemLp w 2 volume) : ∫ x, (u x - w x) ^ 2 ≤
      2 * (∫ x, (u x - v x) ^ 2) + 2 * ∫ x, (v x - w x) ^ 2 := by
  have i1 := (hu.sub hv).integrable_sq
  have i2 := (hv.sub hw).integrable_sq
  simp only [Pi.sub_apply] at i1 i2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono (hu.sub hw).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
  nlinarith [sq_nonneg (u x - v x - (v x - w x))]

end NextOrder.Fourth.G13

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G13

/-- A1.  **Test functions are dense in `H¹(ℝ^d)`.** -/
theorem h1_approx {d : ℕ} {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (hf : IsWeakGradient f g)
    {ε : ℝ} (hε : 0 < ε) : ∃ u ∈ TestFun d, ∫ x, (f x - u x) ^ 2 ≤ ε ∧
      ∑ j, ∫ x, (g j x - fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2 ≤ ε := by
  set η := ε / (4 * (d + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hd : 4 * (d + 1) * η = ε := by rw [hη]; field_simp
  obtain ⟨u, hu, hL, hL', h1, h2⟩ := exists_smooth hf hη0
  obtain ⟨v, hv, hvc, h3, h4⟩ := exists_cutoff hu hL hL' hη0
  have hvL : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hvL' (j : Fin d) : MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single j 1)) 2 volume :=
    (Kinetic.isWeakGradient_of_contDiff hv hvc).memLp_grad j
  refine ⟨v, ⟨hv, hvc⟩, ?_, ?_⟩
  · have := integral_sub_sq_le hf.memLp hL hvL
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hη0.le]
  · calc _ ≤ ∑ _j : Fin d, 4 * η := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := integral_sub_sq_le (hf.memLp_grad j) (hL' j) (hvL' j)
          linarith [h2 j, h4 j]
      _ = d * (4 * η) := by simp
      _ ≤ ε := by nlinarith

end NextOrder.Fourth.Gauss

module

public import NextOrder.Defs
public import NextOrder.Short.Defs
public import NextOrder.Stub.O1
public import NextOrder.Stub.O3
public import NextOrder.Stub.K2
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tools for the splitting of the densities

Node P18 of `notes/plan/PACKETS.md`, preparations.

* `Split.inner_pt_prop_const`: matrix elements of the free evolution between point vectors as
  integrals over the momentum; `Split.norm_pt_eq`: the norm of a point vector.
* `Split.IsWin`, `Split.med`: a cut-off in time, and the part of `𝓛[w]` that belongs to `|s| ≥ S`.
* `Split.norm_Lam_small`: if `w = O(h³(1+|s|)⁶)`, `w(s) - w(-s) = O(s)` and the part of the times
  `|s| ≥ S = h^{-1/14}` is `O(S^{-35})`, then `𝓛[w] = O(h^{5/2})`.
* `Split.PolyFam`, `Split.polyFam_wAns`: the ansatz is a finite sum of fixed Schwartz functions with
  powers of `s` and with bounded coefficients.
* `Split.osc`: the explicit integrals `∫ f(p) e^{is(m(p)-c)} dp`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Split

/-! ### Matrix elements between point vectors -/

theorem inner_pt_fourierMul {h : ℝ} (hh : 0 < h) (x : Pos d) (f g : 𝓢(Pos d, ℂ)) {G : Pos d → ℂ}
    (hG : MemLp (fun ζ => G ((2 * Real.pi * h) • ζ)) ∞ (volume : Measure (Pos d))) :
    ((2 * Real.pi * h) ^ d : ℝ) *
      ⟪pt h x f, fourierMul (fun ζ => G ((2 * Real.pi * h) • ζ)) (pt h x g)⟫_ℂ =
      ∫ p, conj (f p) * g p * G p := by
  have hΓ : 0 < 2 * Real.pi * h := by positivity
  have h1 : ⟪pt h x f, fourierMul (fun ζ => G ((2 * Real.pi * h) • ζ)) (pt h x g)⟫_ℂ =
      ∫ ζ : Pos d, (fun p => conj (f p) * g p * G p) ((2 * Real.pi * h) • ζ) := by
    rw [Kinetic.inner_fourierMul hG]
    refine integral_congr_ae ?_
    filter_upwards [Point.fourier_pt_ae hh.ne' x f, Point.fourier_pt_ae hh.ne' x g] with ζ h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul]
    linear_combination (conj (f ((2 * Real.pi * h) • ζ)) * g ((2 * Real.pi * h) • ζ) *
      G ((2 * Real.pi * h) • ζ)) * Point.conj_chr_mul x ζ
  rw [h1, Measure.integral_comp_smul volume (fun p => conj (f p) * g p * G p),
    finrank_euclideanSpace_fin, Complex.real_smul, abs_of_pos (by positivity), ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

theorem memLp_cexp {m : Pos d → ℝ} (hm : Continuous m) (s c h : ℝ) :
    MemLp (fun ζ => cexp (I * ((s * (m ((2 * Real.pi * h) • ζ) - c) : ℝ) : ℂ))) ∞
      (volume : Measure (Pos d)) :=
  memLp_top_of_bound (by
    have : Continuous fun ζ : Pos d =>
        cexp (I * ((s * (m ((2 * Real.pi * h) • ζ) - c) : ℝ) : ℂ)) := by fun_prop
    exact this.aestronglyMeasurable) 1 (.of_forall fun ζ => (norm_cexp_I_mul _).le)

theorem ham_const_eq {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (h c : ℝ) :
    ham h m (fun _ => c) = opP h fun p => m p - c := by
  rw [ham, opX_const, opP_sub_const hm]

/-- Matrix elements of the free evolution. -/
theorem inner_pt_prop_const {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) {h : ℝ} (hh : 0 < h)
    (x : Pos d) (f g : 𝓢(Pos d, ℂ)) (c s : ℝ) :
    ((2 * Real.pi * h) ^ d : ℝ) *
      ⟪pt h x f, prop (ham h m fun _ => c) s (pt h x g)⟫_ℂ =
      ∫ p, conj (f p) * g p * cexp (I * ((s * (m p - c) : ℝ) : ℂ)) := by
  rw [ham_const_eq hm, prop_opP ((hm.sub_const zero_le_one c).memLp_smul _)]
  exact inner_pt_fourierMul hh x f g (G := fun p => cexp (I * ((s * (m p - c) : ℝ) : ℂ)))
    (memLp_cexp hm.smooth.continuous s c h)

theorem norm_pt_sq {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    (2 * Real.pi * h) ^ d * ‖pt h x f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  have h1 := inner_pt_fourierMul hh x f f (G := fun _ => 1) (memLp_top_const _)
  have h3 : ⟪pt h x f, pt h x f⟫_ℂ = ((‖pt h x f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [Kinetic.fourierMul_const, one_smul, _root_.one_apply_eq_self, h3, ← Complex.ofReal_mul] at h1
  have h2 : ∀ p, conj (f p) * f p * 1 = ((‖f p‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  exact Complex.ofReal_injective h1

/-- `‖pt h x f‖ = h^{-d/2} (∫|f|²/(2π)^d)^{1/2}`. -/
theorem norm_pt_eq {h : ℝ} (hh : 0 < h) (x : Pos d) (f : 𝓢(Pos d, ℂ)) :
    ‖pt h x f‖ = √((∫ p, ‖f p‖ ^ 2) / (2 * Real.pi) ^ d) * h ^ (-(d / 2 : ℝ)) := by
  have h0 : 0 ≤ ∫ p, ‖f p‖ ^ 2 := integral_nonneg fun p => by positivity
  have h1 : 0 < h ^ (-(d / 2 : ℝ)) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    ← norm_pt_sq hh x f, ← Real.rpow_natCast (h ^ (-(d / 2 : ℝ))), ← Real.rpow_mul hh.le,
    show -(d / 2 : ℝ) * (2 : ℕ) = -(d : ℝ) by push_cast; ring, Real.rpow_neg hh.le,
    Real.rpow_natCast, mul_pow (2 * Real.pi) h d]
  field_simp

theorem gamma_mul {h : ℝ} (hh : 0 < h) :
    (2 * Real.pi * h) ^ d * (h ^ (-(d / 2 : ℝ)) * h ^ (-(d / 2 : ℝ))) = (2 * Real.pi) ^ d := by
  rw [← Real.rpow_add hh, show -(d / 2 : ℝ) + -(d / 2 : ℝ) = -(d : ℝ) by ring, Real.rpow_neg hh.le,
    Real.rpow_natCast, mul_pow (2 * Real.pi) h d]
  field_simp

/-! ### Cut-offs in time -/

/-- A cut-off in time: smooth, even, `1` on `[-1,1]`, `0` for `|t| ≥ 2`. -/
structure IsWin (wc : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ wc
  even : ∀ t, wc (-t) = wc t
  one : ∀ t, |t| ≤ 1 → wc t = 1
  zero : ∀ t, 2 ≤ |t| → wc t = 0

theorem exists_isWin : ∃ wc : ℝ → ℝ, IsWin wc := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, f.contDiff, fun t => f.neg t, fun t ht => f.one_of_mem_closedBall ?_,
    fun t ht => f.zero_of_le_dist ?_⟩
  · simpa [f] using ht
  · simpa [f] using ht

/-- The part of `𝓛[w]` that belongs to the times `|s| ≥ S`. -/
def med (k wc : ℝ → ℝ) (h S : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∫ s, ((k (h * s) * (1 - wc (s / S)) * s⁻¹ : ℝ) : ℂ) * w s

section
variable {t₀ : ℝ} {k wc : ℝ → ℝ}

theorem integrable_med (hk : IsSmoother t₀ k) (hwc : IsWin wc) {h S : ℝ} (hh : 0 < h) (hS : 0 < S)
    {w : ℝ → ℂ} (hw : Continuous w) :
    Integrable fun s => ((k (h * s) * (1 - wc (s / S)) * s⁻¹ : ℝ) : ℂ) * w s := by
  have hkc := hk.continuous
  have hwcc := hwc.smooth.continuous
  have h1 : Integrable fun s => ((k (h * s) * (1 - wc (s / S)) * S⁻¹ : ℝ) : ℂ) * w s := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.mul_right ?_)
    refine HasCompactSupport.intro (isCompact_Icc (a := -(t₀ / h)) (b := t₀ / h)) fun s hs => ?_
    rw [hk.supp, zero_mul, zero_mul, Complex.ofReal_zero]
    by_contra hc
    refine hs (abs_le.1 ?_)
    rw [not_le, abs_mul, abs_of_pos hh] at hc
    rw [le_div_iff₀ hh]; linarith
  refine h1.mono ((Measurable.aestronglyMeasurable (by fun_prop)).mul hw.aestronglyMeasurable)
    (.of_forall fun s => ?_)
  simp only [norm_mul, Complex.norm_real]
  rcases le_or_gt |s / S| 1 with h2 | h2
  · simp [hwc.one _ h2]
  · rw [abs_div, abs_of_pos hS, one_lt_div hS] at h2
    gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hS]
    gcongr

theorem med_sub (hk : IsSmoother t₀ k) (hwc : IsWin wc) {h S : ℝ} (hh : 0 < h) (hS : 0 < S)
    {w₁ w₂ : ℝ → ℂ} (h₁ : Continuous w₁) (h₂ : Continuous w₂) :
    med k wc h S (fun s => w₁ s - w₂ s) = med k wc h S w₁ - med k wc h S w₂ := by
  rw [med, med, med,
    ← integral_sub (integrable_med hk hwc hh hS h₁) (integrable_med hk hwc hh hS h₂)]
  simp only [← mul_sub]

theorem med_add (hk : IsSmoother t₀ k) (hwc : IsWin wc) {h S : ℝ} (hh : 0 < h) (hS : 0 < S)
    {w₁ w₂ : ℝ → ℂ} (h₁ : Continuous w₁) (h₂ : Continuous w₂) :
    med k wc h S (fun s => w₁ s + w₂ s) = med k wc h S w₁ + med k wc h S w₂ := by
  simp only [med, mul_add]
  exact integral_add (integrable_med hk hwc hh hS h₁) (integrable_med hk hwc hh hS h₂)

theorem med_const_mul (h S : ℝ) (c : ℂ) (w : ℝ → ℂ) :
    med k wc h S (fun s => c * w s) = c * med k wc h S w := by
  simp only [med, mul_left_comm _ c, integral_const_mul]

theorem med_sum (hk : IsSmoother t₀ k) (hwc : IsWin wc) {h S : ℝ} (hh : 0 < h) (hS : 0 < S)
    {ι : Type*} [Fintype ι] {w : ι → ℝ → ℂ} (hw : ∀ i, Continuous (w i)) :
    med k wc h S (fun s => ∑ i, w i s) = ∑ i, med k wc h S (w i) := by
  simp only [med, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_med hk hwc hh hS (hw i)

/-! ### Small functions -/

theorem interp {x Q s h : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hh : 0 < h) (h1 : x ≤ Q * s)
    (h2 : x ≤ Q * h ^ 3) : x ≤ s * (Q * h ^ (5 / 2 : ℝ) * s ^ (-(5 / 6) : ℝ)) := by
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_left (hx.trans h1) hs
  calc x = x ^ (1 / 6 : ℝ) * x ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num
    _ ≤ (Q * s) ^ (1 / 6 : ℝ) * (Q * h ^ 3) ^ (5 / 6 : ℝ) := by gcongr
    _ = (Q ^ (1 / 6 : ℝ) * Q ^ (5 / 6 : ℝ)) * s ^ (1 / 6 : ℝ) * (h ^ 3) ^ (5 / 6 : ℝ) := by
        rw [Real.mul_rpow hQ hs.le, Real.mul_rpow hQ (by positivity)]; ring
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg hQ (by norm_num) (by norm_num), ← Real.rpow_natCast h 3,
          ← Real.rpow_mul hh.le]
        have e : s ^ (1 / 6 : ℝ) = s * s ^ (-(5 / 6) : ℝ) := by
          rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
        rw [e]
        norm_num
        ring

/-- **The remainder is small.**  If `w = O(h³(1+|s|)⁶)`, `w(s) - w(-s) = O(s)` for `s ≤ 1`, and the
part of the times `|s| ≥ S = h^{-1/14}` is `O(S^{-35})`, then `𝓛[w] = O(h^{5/2})`. -/
theorem norm_Lam_small (hk : IsSmoother t₀ k) (hwc : IsWin wc) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ (w : ℝ → ℂ), Continuous w → LamInt k h w → ∀ Q, 0 ≤ Q →
      (∀ s, ‖w s‖ ≤ Q * h ^ 3 * (1 + |s|) ^ 6) →
      (∀ s, 0 < s → s ≤ 1 → ‖w s - w (-s)‖ ≤ Q * s) →
      ‖med k wc h (h ^ (-(1 / 14) : ℝ)) w‖ ≤ Q * ((h ^ (-(1 / 14) : ℝ)) ^ 35)⁻¹ →
      ‖Lam k h w‖ ≤ A * Q * h ^ (5 / 2 : ℝ) := by
  obtain ⟨A, hA, hLS⟩ := norm_LamS_le hk hwc.smooth.continuous hwc.zero
  refine ⟨1 + A * (128 * 6 + 2916) + ‖(2 * Real.pi * I : ℂ)⁻¹‖, by positivity,
    fun h hh hh1 w hw hwi Q hQ h1 h2 h3 => ?_⟩
  set S := h ^ (-(1 / 14) : ℝ) with hSdef
  have hS1 : 1 ≤ S := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by norm_num)
  have hS : 0 < S := by positivity
  have hS35 : (S ^ 35)⁻¹ = h ^ (5 / 2 : ℝ) := by
    rw [hSdef, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le]; norm_num
  have hS7 : h ^ 3 * S ^ 7 = h ^ (5 / 2 : ℝ) := by
    rw [hSdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh]; norm_num
  have hh3 : h ^ 3 ≤ h ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [Lam_split hk hwc.smooth.continuous hwc.even hwc.one hh hS hw hwi]
  let b₁ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun s =>
    128 * Q * h ^ (5 / 2 : ℝ) * s ^ (-(5 / 6) : ℝ)
  have hi1 : IntegrableOn (fun s : ℝ => 128 * Q * h ^ (5 / 2 : ℝ) * s ^ (-(5 / 6) : ℝ)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
  have hb1 : Integrable b₁ := (integrable_indicator_iff measurableSet_Ioc).2 hi1
  have hcI : IntegrableOn (fun _ : ℝ => 2 * Q * h ^ 3 * (3 * S) ^ 6) (Ioc 0 (2 * S)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h4 := hLS h S hS w (fun s => b₁ s + 2 * Q * h ^ 3 * (3 * S) ^ 6)
    (hb1.integrableOn.add hcI) fun s hs => by
      obtain ⟨hs0, hs1⟩ := hs
      have e1 : ‖w s - w (-s)‖ ≤ 2 * Q * h ^ 3 * (1 + s) ^ 6 := by
        refine (norm_sub_le _ _).trans ?_
        have a1 := h1 s
        have a2 := h1 (-s)
        rw [abs_neg] at a2
        rw [abs_of_pos hs0] at a1 a2
        linarith
      have hb0 : 0 ≤ 2 * Q * h ^ 3 * (3 * S) ^ 6 := by positivity
      rcases le_or_gt s 1 with h5 | h5
      · have e2 : ‖w s - w (-s)‖ ≤ 128 * Q * h ^ 3 := by
          refine e1.trans ?_
          calc 2 * Q * h ^ 3 * (1 + s) ^ 6 ≤ 2 * Q * h ^ 3 * (1 + 1) ^ 6 := by gcongr
            _ = _ := by ring
        have e3 := interp (norm_nonneg _) hs0 hh ((h2 s hs0 h5).trans (by nlinarith)) e2
        refine e3.trans ?_
        gcongr
        simp only [b₁]
        rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs0, h5⟩)]
        linarith
      · have e4 : b₁ s = 0 := indicator_of_notMem (fun h6 : s ∈ Ioc (0 : ℝ) 1 => h5.not_ge h6.2) _
        rw [e4, zero_add]
        refine e1.trans ?_
        calc 2 * Q * h ^ 3 * (1 + s) ^ 6 ≤ 2 * Q * h ^ 3 * (3 * S) ^ 6 := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_left hb0 h5.le
  have h5 : ∫ s in Ioc 0 (2 * S), (b₁ s + 2 * Q * h ^ 3 * (3 * S) ^ 6) ≤
      (128 * 6 + 2916) * Q * h ^ (5 / 2 : ℝ) := by
    rw [integral_add hb1.integrableOn hcI, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (by linarith)), integral_const_mul,
      setIntegral_const, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (.inl (by norm_num)), Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, ← hS7]
    have : ((1 : ℝ) ^ (-(5 / 6) + 1 : ℝ) - 0 ^ (-(5 / 6) + 1 : ℝ)) / (-(5 / 6) + 1) = 6 := by
      rw [Real.zero_rpow (by norm_num)]; norm_num
    rw [this]
    exact le_of_eq (by ring)
  have h6 : ‖w 0‖ ≤ Q * h ^ (5 / 2 : ℝ) := (h1 0).trans (by simpa using by gcongr)
  have h7 : 0 ≤ Q * h ^ (5 / 2 : ℝ) := by positivity
  rw [hS35] at h3
  calc _ ≤ ‖LamS k wc h S w‖ + ‖(2 * Real.pi * I : ℂ)⁻¹‖ * ‖med k wc h S w‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul]; rfl
    _ ≤ (‖w 0‖ / 2 + A * ((128 * 6 + 2916) * Q * h ^ (5 / 2 : ℝ))) +
        ‖(2 * Real.pi * I : ℂ)⁻¹‖ * (Q * h ^ (5 / 2 : ℝ)) := by
        gcongr
        exact h4.trans (by gcongr)
    _ ≤ _ := by linarith

end

/-! ### Finite sums of fixed functions with bounded coefficients -/

/-- `w q s = ∑_i c_i(q) s^{n_i} F_i` with fixed Schwartz functions `F_i` and with coefficients that
are bounded for `q ∈ T`. -/
def PolyFam {P : Type*} (T : Set P) (w : P → ℝ → 𝓢(Pos d, ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → 𝓢(Pos d, ℂ)) (n : ι → ℕ) (c : P → ι → ℂ) (C : ℝ), 0 ≤ C ∧
    (∀ q ∈ T, ∀ i, ‖c q i‖ ≤ C) ∧ ∀ q ∈ T, ∀ s : ℝ, w q s = ∑ i, (c q i * (s : ℂ) ^ n i) • F i

section
variable {P : Type*} {T : Set P} {w w₁ w₂ : P → ℝ → 𝓢(Pos d, ℂ)}

theorem PolyFam.congr (hw : PolyFam T w₁) (h : ∀ q ∈ T, ∀ s, w₂ q s = w₁ q s) : PolyFam T w₂ := by
  obtain ⟨ι, _, F, n, c, C, hC, hc, e⟩ := hw
  exact ⟨ι, inferInstance, F, n, c, C, hC, hc, fun q hq s => (h q hq s).trans (e q hq s)⟩

theorem polyFam_mono (T : Set P) (F : 𝓢(Pos d, ℂ)) (n : ℕ) {c : P → ℂ} {C : ℝ}
    (hc : ∀ q ∈ T, ‖c q‖ ≤ C) : PolyFam T fun q s => (c q * (s : ℂ) ^ n) • F :=
  ⟨Unit, inferInstance, fun _ => F, fun _ => n, fun q _ => c q, |C|, abs_nonneg _,
    fun q hq _ => (hc q hq).trans (le_abs_self _), fun q _ s => by simp⟩

theorem PolyFam.add (h₁ : PolyFam T w₁) (h₂ : PolyFam T w₂) :
    PolyFam T fun q s => w₁ q s + w₂ q s := by
  obtain ⟨ι, _, F, n, c, C, hC, hc, e⟩ := h₁
  obtain ⟨ι', _, F', n', c', C', hC', hc', e'⟩ := h₂
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim F F', Sum.elim n n', fun q => Sum.elim (c q) (c' q),
    C + C', by positivity, ?_, fun q hq s => ?_⟩
  · rintro q hq (i | i)
    · exact (hc q hq i).trans (by linarith)
    · exact (hc' q hq i).trans (by linarith)
  · rw [Fintype.sum_sum_type]; exact congrArg₂ (· + ·) (e q hq s) (e' q hq s)

theorem polyFam_zero (T : Set P) : PolyFam T fun _ _ => (0 : 𝓢(Pos d, ℂ)) :=
  ⟨Empty, inferInstance, nofun, nofun, fun _ => nofun, 0, le_rfl, fun _ _ => nofun, by simp⟩

theorem PolyFam.sum {κ : Type*} (K : Finset κ) {w : κ → P → ℝ → 𝓢(Pos d, ℂ)}
    (h : ∀ j ∈ K, PolyFam T (w j)) : PolyFam T fun q s => ∑ j ∈ K, w j q s := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using polyFam_zero T
  | insert j K hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun l hl => h l (by simp [hl]))

theorem PolyFam.smul (hw : PolyFam T w) {a : P → ℂ} {C : ℝ} (ha : ∀ q ∈ T, ‖a q‖ ≤ C) :
    PolyFam T fun q s => a q • w q s := by
  obtain ⟨ι, _, F, n, c, C', hC', hc, e⟩ := hw
  refine ⟨ι, inferInstance, F, n, fun q i => a q * c q i, |C| * C', by positivity,
    fun q hq i => ?_, fun q hq s => ?_⟩
  · rw [norm_mul]
    gcongr
    · exact (ha q hq).trans (le_abs_self _)
    · exact hc q hq i
  · simp only [e q hq, Finset.smul_sum, smul_smul, mul_assoc]

theorem PolyFam.sub (h₁ : PolyFam T w₁) (h₂ : PolyFam T w₂) :
    PolyFam T fun q s => w₁ q s - w₂ q s :=
  (h₁.add (h₂.smul (a := fun _ => -1) (C := 1) (by simp))).congr fun q _ s => by
    rw [neg_one_smul, sub_eq_add_neg]

/-- A term with a numerical coefficient. -/
theorem polyFam_term (T : Set P) (F : 𝓢(Pos d, ℂ)) (n : ℕ) (z : ℂ) :
    PolyFam T fun _ s => (z * (s : ℂ) ^ n) • F :=
  polyFam_mono T F n (c := fun _ => z) (C := ‖z‖) fun _ _ => le_rfl

end

/-! ### The ansatz is such a sum -/

/-- The parameters `(U, h, x)`. -/
def Par (d : ℕ) (B : ℕ → ℝ) (K v₀ : ℝ) : Set ((Pos d → ℝ) × ℝ × Pos d) :=
  {q | IsPot B K v₀ q.1 ∧ 0 < q.2.1 ∧ q.2.1 ≤ 1}

theorem abs_pd_le {B : ℕ → ℝ} {U : Pos d → ℝ} (hU : CbB 1 B U) (j : Fin d) (x : Pos d) :
    |pd j U x| ≤ B 1 := (hU.pd_one j).abs_le x

theorem abs_pd_pd_le {B : ℕ → ℝ} {U : Pos d → ℝ} (hU : CbB 1 B U) (j l : Fin d) (x : Pos d) :
    |pd j (pd l U) x| ≤ B 2 := ((hU.pd_one l).pd_one j).abs_le x

theorem polyFam_wAns {B : ℕ → ℝ} {K v₀ : ℝ} (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) :
    PolyFam (Par d B K v₀) fun q s => wAns m χ q.1 q.2.1 q.2.2 s := by
  have hh : ∀ q ∈ Par d B K v₀, ‖(q.2.1 : ℂ)‖ ≤ 1 := fun q hq => by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.2.1.le]; exact hq.2.2
  have hh2 : ∀ q ∈ Par d B K v₀, ‖(q.2.1 ^ 2 : ℂ)‖ ≤ 1 := fun q hq => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hh q hq)
  have hg : ∀ j, ∀ q ∈ Par d B K v₀, ‖(pd j q.1 q.2.2 : ℂ)‖ ≤ B 1 := fun j q hq => by
    rw [Complex.norm_real]; exact abs_pd_le hq.1.cb j _
  have hgg : ∀ j l, ∀ q ∈ Par d B K v₀,
      ‖((pd j q.1 q.2.2 * pd l q.1 q.2.2 : ℝ) : ℂ)‖ ≤ B 1 * B 1 := fun j l q hq => by
    rw [Complex.norm_real, norm_mul]
    exact mul_le_mul (abs_pd_le hq.1.cb j _) (abs_pd_le hq.1.cb l _) (norm_nonneg _)
      ((abs_nonneg _).trans (abs_pd_le hq.1.cb j q.2.2))
  have hG : ∀ j l, ∀ q ∈ Par d B K v₀, ‖((pd j (pd l q.1) q.2.2 / 2 : ℝ) : ℂ)‖ ≤ B 2 / 2 :=
    fun j l q hq => by
      rw [Complex.norm_real, norm_div, Real.norm_two]
      gcongr; exact abs_pd_pd_le hq.1.cb j l _
  have e0 : PolyFam (Par d B K v₀) fun _ _ => χ :=
    (polyFam_term _ χ 0 1).congr fun q _ s => by simp
  have e1 : PolyFam (Par d B K v₀) fun q s => v1 m (fun j => pd j q.1 q.2.2) χ s := by
    refine PolyFam.sum _ fun j _ => PolyFam.smul ?_ (hg j)
    refine PolyFam.add ?_ ?_
    · exact (polyFam_term _ (Dj j χ) 1 1).congr fun q _ s => by simp
    · exact (polyFam_term _ (Mj m j χ) 2 (I / 2)).congr fun q _ s => by congr 1; ring
  have e2 : PolyFam (Par d B K v₀) fun q s =>
      v2 m (fun j => pd j q.1 q.2.2) (fun j l => pd j (pd l q.1) q.2.2) χ s := by
    refine PolyFam.add ?_ ?_
    · refine PolyFam.sum _ fun j _ => PolyFam.sum _ fun l _ => PolyFam.smul ?_ (hgg j l)
      refine PolyFam.sub (PolyFam.add (PolyFam.add ?_ ?_) ?_) ?_
      · exact (polyFam_term _ (Dj j (Dj l χ)) 2 (1 / 2)).congr fun q _ s => by congr 1; ring
      · exact (polyFam_term _ (Dj j (Mj m l χ)) 3 (I / 6)).congr fun q _ s => by congr 1; ring
      · exact (polyFam_term _ (Mj m j (Dj l χ)) 3 (I / 3)).congr fun q _ s => by congr 1; ring
      · exact (polyFam_term _ (Mj m j (Mj m l χ)) 4 (1 / 8)).congr fun q _ s => by congr 1; ring
    · refine PolyFam.sum _ fun j _ => PolyFam.sum _ fun l _ => PolyFam.smul ?_ (hG j l)
      refine PolyFam.sub (PolyFam.sub ?_ ?_) ?_
      · exact (polyFam_term _ (Dj j (Dj l χ)) 1 I).congr fun q _ s => by congr 1; ring
      · exact (polyFam_term _ (Dj j (Mj m l χ) + Mj m j (Dj l χ)) 2 (1 / 2)).congr fun q _ s => by
          congr 1; ring
      · exact (polyFam_term _ (Mj m j (Mj m l χ)) 3 (I / 3)).congr fun q _ s => by congr 1; ring
  exact (e0.add (e1.smul hh)).add (e2.smul hh2)

/-! ### The explicit integrals -/

/-- `∫ f(p) e^{is(m(p)-c)} dp`. -/
def osc (m : Pos d → ℝ) (c : ℝ) (f : Pos d → ℂ) (s : ℝ) : ℂ :=
  ∫ p, f p * cexp (I * ((s * (m p - c) : ℝ) : ℂ))

section
variable {m : Pos d → ℝ} {c R : ℝ} {f : Pos d → ℂ}

theorem norm_osc_le (f : Pos d → ℂ) (s : ℝ) : ‖osc m c f s‖ ≤ ∫ p, ‖f p‖ :=
  (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul, norm_cexp_I_mul, mul_one])

theorem integrable_osc (hm : Continuous m) (hf : Integrable f) (s : ℝ) :
    Integrable fun p => f p * cexp (I * ((s * (m p - c) : ℝ) : ℂ)) :=
  integrable_mul_cexp (hm.sub continuous_const).measurable.aemeasurable hf s

theorem integrable_a_mul (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f) :
    Integrable fun p => ((m p - c : ℝ) : ℂ) * f p :=
  hf.bdd_mul (by
    have : Continuous fun p => ((m p - c : ℝ) : ℂ) := by fun_prop
    exact this.aestronglyMeasurable) (c := R) (.of_forall fun p => by
      rw [Complex.norm_real]; exact hR p)

theorem integral_a_mul_le (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f) :
    ∫ p, ‖((m p - c : ℝ) : ℂ) * f p‖ ≤ R * ∫ p, ‖f p‖ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_a_mul hm hR hf).norm (hf.norm.const_mul _) fun p => ?_
  simp only [norm_mul, Complex.norm_real]
  gcongr
  exact hR p

theorem norm_osc_sub_le (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f) {s : ℝ}
    (hs : 0 ≤ s) : ‖osc m c f s - osc m c f (-s)‖ ≤ 2 * R * (∫ p, ‖f p‖) * s := by
  rw [osc, osc, ← integral_sub (integrable_osc hm hf s) (integrable_osc hm hf (-s))]
  calc _ ≤ ∫ p, 2 * R * s * ‖f p‖ := by
        refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (.of_forall fun p => ?_)
        rw [← mul_sub, norm_mul, neg_mul, mul_comm]
        gcongr
        refine (norm_cexp_sub_cexp_neg_le _).trans ?_
        rw [abs_mul, abs_of_nonneg hs]
        nlinarith [hR p]
    _ = _ := by rw [integral_const_mul]; ring

theorem hasDerivAt_osc (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f) (s : ℝ) :
    HasDerivAt (osc m c f) (I * osc m c (fun p => ((m p - c : ℝ) : ℂ) * f p) s) s :=
  hasDerivAt_integral_cexp (hm.sub continuous_const).measurable.aemeasurable hf
    (integrable_a_mul hm hR hf) s

theorem continuous_osc (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f) :
    Continuous (osc m c f) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_osc hm hR hf s).continuousAt

/-- `s^n ∫ f e^{is(m-c)}` is Lipschitz at `0`. -/
theorem norm_pow_osc_sub_le (hm : Continuous m) (hR : ∀ p, |m p - c| ≤ R) (hf : Integrable f)
    (hR0 : 0 ≤ R) (n : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖(s : ℂ) ^ n * osc m c f s - ((-s : ℝ) : ℂ) ^ n * osc m c f (-s)‖ ≤
      2 * (R + 1) * (∫ p, ‖f p‖) * s := by
  have h0 : 0 ≤ ∫ p, ‖f p‖ := integral_nonneg fun p => norm_nonneg _
  rcases n with _ | n
  · simp only [pow_zero, one_mul]
    refine (norm_osc_sub_le hm hR hf hs.le).trans ?_
    gcongr; linarith
  · have h1 : ∀ r : ℝ, |r| = s → ‖(r : ℂ) ^ (n + 1) * osc m c f r‖ ≤ s * ∫ p, ‖f p‖ :=
        fun r hr => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hr]
      gcongr
      · rw [pow_succ]; exact mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le hs1)
      · exact norm_osc_le f r
    refine (norm_sub_le _ _).trans ?_
    have a1 := h1 s (abs_of_pos hs)
    have a2 := h1 (-s) (by rw [abs_neg, abs_of_pos hs])
    have : 0 ≤ R * (∫ p, ‖f p‖) * s := by positivity
    nlinarith

end

end Split

end Op

end NextOrder

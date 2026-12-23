module

public import NextOrder.Short.ExplicitTerms

/-!
# The explicit terms: inner values

Second part of node P20 of `notes/plan/PACKETS.md`.  `φ` is a cut-off in the energy `|p|²`, equal to
`1` near `u` (`IsEnergyCut`).  A term with the function `f` depends only on the values of `f` in the
ball `|p| < K`, where `χ = 1` and `m = |p|²`, up to `O(h^N)` (`ord_zero`, `ord_inner`).  There
`D_jχ = 0`, `M_jχ = 2p_j`, `D_jM_lχ = 2δ_{jl}`, `M_jM_lχ = 4p_jp_l`.  The integrals over the angles
and the limits `h → 0` come from `Short/Radial`.  Results: `ord_zero`, `ord_M`, `ord_DM`, `ord_MM`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Asymptotics
open Kinetic (Pos toTest)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op.Expl

variable {d : ℕ} {t₀ : ℝ} {k : ℝ → ℝ}

/-! ## The cut-off in the energy and the inner functions -/

/-- A smooth cut-off of the energy `|p|²`: `1` on `[v₀/2, K²-1/2]`, supported in `(0,K²)`. -/
structure IsEnergyCut (K v₀ : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ioi 0
  lt : ∀ y, φ y ≠ 0 → y < K ^ 2
  one : ∀ y, v₀ / 2 ≤ y → y ≤ K ^ 2 - 1 / 2 → φ y = 1

theorem exists_energyCut {K v₀ : ℝ} (hv : 0 < v₀) (h : v₀ ≤ K ^ 2 - 1) :
    ∃ φ, IsEnergyCut K v₀ φ := by
  let ε := min (v₀ / 4) (1 / 4)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ v₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  let c : ℝ := (K ^ 2 - 1 / 2 + v₀ / 2) / 2
  let r : ℝ := (K ^ 2 - 1 / 2 - v₀ / 2) / 2
  let f : ContDiffBump c := ⟨r, r + ε, by simp only [r]; linarith, by linarith⟩
  have hs : ∀ y ∈ Metric.closedBall c (r + ε), v₀ / 4 ≤ y ∧ y ≤ K ^ 2 - 1 / 4 := fun y hy => by
    rw [Real.closedBall_eq_Icc] at hy
    simp only [c, r] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hts : tsupport f = Metric.closedBall c (r + ε) := f.tsupport_eq
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun y hy => ?_, fun y hy => ?_, fun y h1 h2 => ?_⟩
  · have := (hs y (hts ▸ hy)).1
    exact mem_Ioi.2 (by linarith)
  · have := (hs y (hts ▸ subset_tsupport _ hy)).2
    linarith
  · refine f.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]
    simp only [f, c, r]
    exact ⟨by linarith, by linarith⟩

section Inner
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {φ : ℝ → ℝ}

theorem contDiff_radial_mul (hφ : IsEnergyCut K v₀ φ) {P : Pos d → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun p => P p * φ (‖p‖ ^ 2) :=
  hP.mul (hφ.smooth.comp (contDiff_norm_sq ℝ))

theorem norm_lt_of_cut (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ) {p : Pos d}
    (h : φ (‖p‖ ^ 2) ≠ 0) : ‖p‖ < K := lt_of_pow_lt_pow_left₀ 2 hK.le (hφ.lt _ h)

theorem hasCompactSupport_radial_mul (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ) (P : Pos d → ℝ) :
    HasCompactSupport fun p => P p * φ (‖p‖ ^ 2) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) K) fun p hp => ?_
  by_contra h
  exact hp (mem_closedBall_zero_iff.2 (norm_lt_of_cut hK hφ (right_ne_zero_of_mul h)).le)

/-- The Schwartz function `P(p) φ(|p|²)`. -/
def radS (φ : ℝ → ℝ) (P : Pos d → ℝ) : 𝓢(Pos d, ℂ) := toTest fun p => P p * φ (‖p‖ ^ 2)

theorem radS_apply (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ) {P : Pos d → ℝ} (hP : ContDiff ℝ ∞ P)
    (p : Pos d) : radS φ P p = (P p : ℂ) * (φ (‖p‖ ^ 2) : ℂ) := by
  rw [radS, Kinetic.toTest_apply (contDiff_radial_mul hφ hP)
    (hasCompactSupport_radial_mul hK hφ P), ofReal_mul]

/-- The radial integral with the weight `|p|^{2r}` as an integral over the energy. -/
theorem integral_radial_weight (hφ : IsEnergyCut K v₀ φ) (hd : 1 ≤ d) (r : ℕ) (F : ℝ → ℂ) :
    ∫ p : Pos d, ((‖p‖ ^ 2 : ℝ) : ℂ) ^ r * ((φ (‖p‖ ^ 2) : ℂ) * F (‖p‖ ^ 2)) =
      ∫ y, (nW d φ r y : ℂ) * F y := by
  rw [integral_radial hd fun y => (y : ℂ) ^ r * ((φ y : ℂ) * F y)]
  have h1 : ∀ y ∉ Ioi (0 : ℝ), (nW d φ r y : ℂ) * F y = 0 := fun y hy => by
    have : φ y = 0 := by
      by_contra h
      exact hy (hφ.supp (subset_tsupport _ h))
    simp [nW, this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [nW, Complex.real_smul]
  push_cast; ring

variable (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ) (hm : IsSymbol B K m) (hχ : IsCut K χ)
include hK hφ hm hχ

/-- On the inner functions `χ = 1` and `m = |p|²`. -/
theorem wv_rad {P : Pos d → ℝ} (hP : ContDiff ℝ ∞ P) (u : ℝ) (n : ℕ) (s : ℝ) :
    wv m χ u n (radS φ P) s = (s : ℂ) ^ n * ∫ p : Pos d, (P p : ℂ) *
      ((φ (‖p‖ ^ 2) : ℂ) * cexp (I * ((s * (‖p‖ ^ 2 - u) : ℝ) : ℂ))) := by
  rw [wv]
  congr 1
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [radS_apply hK hφ hP]
  by_cases h : φ (‖p‖ ^ 2) = 0
  · simp [h]
  · have hp := (norm_lt_of_cut hK hφ h).le
    rw [hχ.one p hp, hm.eq_sq p hp]
    ring

theorem wv_coord (j : Fin d) (u : ℝ) (n : ℕ) : wv m χ u n (radS φ fun p => p j) = 0 := by
  funext s
  rw [wv_rad hK hφ hm hχ (by fun_prop)]
  rw [integral_coord_radial j fun y => (φ y : ℂ) * cexp (I * ((s * (y - u) : ℝ) : ℂ))]
  simp

theorem wv_one (hd : 1 ≤ d) (u : ℝ) (n : ℕ) (s : ℝ) :
    wv m χ u n (radS φ fun _ => 1) s =
      I ^ n * ∫ y, ((iteratedDeriv n (nW d φ 0) y : ℝ) : ℂ) *
        cexp (I * ((s * (y - u) : ℝ) : ℂ)) := by
  rw [wv_rad hK hφ hm hχ contDiff_const, ← pow_mul_integral_osc (contDiff_nW d hφ.smooth hφ.supp 0)
    (hasCompactSupport_nW d hφ.compact 0),
    ← integral_radial_weight hφ hd 0 fun y => cexp (I * ((s * (y - u) : ℝ) : ℂ))]
  simp

theorem wv_coord_coord (hd : 1 ≤ d) (j l : Fin d) (u : ℝ) (n : ℕ) (s : ℝ) :
    wv m χ u n (radS φ fun p => p j * p l) s = (if j = l then (d : ℂ)⁻¹ else 0) *
      (I ^ n * ∫ y, ((iteratedDeriv n (nW d φ 1) y : ℝ) : ℂ) *
        cexp (I * ((s * (y - u) : ℝ) : ℂ))) := by
  rw [wv_rad hK hφ hm hχ (by fun_prop), ← pow_mul_integral_osc (contDiff_nW d hφ.smooth hφ.supp 1)
    (hasCompactSupport_nW d hφ.compact 1),
    ← integral_radial_weight hφ hd 1 fun y => cexp (I * ((s * (y - u) : ℝ) : ℂ))]
  have hi : ∀ i : Fin d, Integrable fun p : Pos d => ((p i : ℝ) : ℂ) * ((p i : ℝ) : ℂ) *
      ((φ (‖p‖ ^ 2) : ℂ) * cexp (I * ((s * (‖p‖ ^ 2 - u) : ℝ) : ℂ))) := fun i => by
    have hP : ContDiff ℝ ∞ fun p : Pos d => p i * p i := by fun_prop
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := hφ.smooth.continuous
      fun_prop
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) K) fun p hp => ?_
      have : φ (‖p‖ ^ 2) = 0 := by
        by_contra h
        exact hp (mem_closedBall_zero_iff.2 (norm_lt_of_cut hK hφ h).le)
      simp [this]
  simp only [ofReal_mul]
  have h1 := integral_coord_coord_radial j l
    (fun y => (φ y : ℂ) * cexp (I * ((s * (y - u) : ℝ) : ℂ))) hi
  simp only [ofReal_mul] at h1
  rw [h1]
  split_ifs
  · simp only [pow_one]; ring
  · simp


end Inner

/-! ### `𝓛` of the inner functions -/

section LamInner

theorem Lam_osc (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {ν : ℝ → ℝ} (hν : Continuous ν)
    (hc : HasCompactSupport ν) (w : ℝ) :
    Lam k h (fun s => ∫ y, (ν y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ))) =
        ∫ y, (ν y : ℂ) * (gSm k ((y - w) / h) : ℝ) ∧
      Lam k h (fun s => -I * deriv (fun s : ℝ =>
          ∫ y, (ν y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ))) s) =
        ∫ y, ((y - w : ℝ) : ℂ) * (ν y : ℂ) * (gSm k ((y - w) / h) : ℝ) := by
  have ha : AEMeasurable (fun y : ℝ => y - w) volume := by fun_prop
  have hc' : HasCompactSupport fun y => (ν y : ℂ) :=
    hc.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero
  have i0 : Integrable fun y => (ν y : ℂ) :=
    (continuous_ofReal.comp hν).integrable_of_hasCompactSupport hc'
  have i1 : Integrable fun y => ((y - w : ℝ) : ℂ) * (ν y : ℂ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc'.mul_left
  have i2 : Integrable fun y => ((y - w : ℝ) : ℂ) * (((y - w : ℝ) : ℂ) * (ν y : ℂ)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc'.mul_left.mul_left
  exact ⟨Lam_integral hk hh ha i0 i1, Lam_deriv_integral hk hh ha i0 i1 i2⟩

/-- `𝓛` of `c i^n ∫ n^{(n)} e^{is(λ-w)} dλ` and of its derivative: bounds uniform in `w`. -/
theorem Lam_osc_bounds (hk : IsSmoother t₀ k) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hc : HasCompactSupport ν) (n : ℕ) : ∃ A, 0 ≤ A ∧ ∀ w h : ℝ, 0 < h → h ≤ 1 → ∀ c : ℂ,
    ‖Lam k h (fun s => c * (I ^ n * ∫ y, ((iteratedDeriv n ν y : ℝ) : ℂ) *
      cexp (I * ((s * (y - w) : ℝ) : ℂ))))‖ ≤ ‖c‖ * A ∧
    ‖Lam k h (fun s => -I * deriv (fun s : ℝ => c * (I ^ (n + 2) *
      ∫ y, ((iteratedDeriv (n + 2) ν y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)))) s) -
        c * (I ^ n * (iteratedDeriv n ν w : ℝ))‖ ≤ ‖c‖ * (A * h ^ 2) := by
  obtain ⟨A₁, hA₁, h1⟩ := integral_mul_gSm_le hk
    ((contDiff_iteratedDeriv hν n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hc n))
  obtain ⟨A₂, hA₂, h2⟩ := integral_deriv_deriv_gSm hk (contDiff_iteratedDeriv hν n)
    (hasCompactSupport_iteratedDeriv hc n)
  refine ⟨A₁ + A₂, by positivity, fun w h hh hh1 c => ⟨?_, ?_⟩⟩
  · rw [Lam_const_mul, Lam_const_mul, (Lam_osc hk hh (contDiff_iteratedDeriv hν n).continuous
      (hasCompactSupport_iteratedDeriv hc n) w).1, norm_mul, norm_mul, norm_pow, norm_I, one_pow,
      one_mul]
    gcongr
    exact (h1 w h).trans (by linarith)
  · have e1 : iteratedDeriv (n + 2) ν = deriv (deriv (iteratedDeriv n ν)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hc2 : ContDiff ℝ ∞ (deriv (deriv (iteratedDeriv n ν))) := by
      rw [← e1]; exact contDiff_iteratedDeriv hν _
    have hs2 : HasCompactSupport (deriv (deriv (iteratedDeriv n ν))) := by
      rw [← e1]; exact hasCompactSupport_iteratedDeriv hc _
    have e2 : (fun s : ℝ => -I * deriv (fun s : ℝ => c * (I ^ (n + 2) *
        ∫ y, ((iteratedDeriv (n + 2) ν y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)))) s) =
        fun s => c * (I ^ (n + 2) * (-I * deriv (fun s : ℝ =>
          ∫ y, ((deriv (deriv (iteratedDeriv n ν)) y : ℝ) : ℂ) *
            cexp (I * ((s * (y - w) : ℝ) : ℂ))) s)) := by
      funext s
      rw [deriv_const_mul_field, deriv_const_mul_field, e1]
      ring
    rw [e2, Lam_const_mul, Lam_const_mul, (Lam_osc hk hh hc2.continuous hs2 w).2, ← mul_sub,
      norm_mul]
    have h3 := h2 w h hh hh1
    rw [show I ^ (n + 2) = -I ^ n by rw [pow_add, I_sq]; ring]
    generalize (∫ y, ((y - w : ℝ) : ℂ) * ((deriv (deriv (iteratedDeriv n ν)) y : ℝ) : ℂ) *
      (gSm k ((y - w) / h) : ℝ)) = J at h3 ⊢
    rw [show -I ^ n * J - I ^ n * ((iteratedDeriv n ν w : ℝ) : ℂ) =
      -I ^ n * (J - ((-iteratedDeriv n ν w : ℝ) : ℂ)) by push_cast; ring, norm_mul, norm_neg,
      norm_pow, norm_I, one_pow, one_mul]
    gcongr
    exact h3.trans (by gcongr; linarith)

end LamInner

section Main
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {φ : ℝ → ℝ}
  (hk : IsSmoother t₀ k) (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ) (hm : IsSymbol B K m)
  (hχ : IsCut K χ) (hd : 1 ≤ d)

include hK hφ hχ

theorem TL_coord (j : Fin d) (q : Par K v₀) (n : ℕ) :
    TL hk hm.cb χ q n (radS φ fun p => p j) = 0 := by
  rw [TL_apply, wv_coord hK hφ hm hχ]
  exact Lam_zero k q.h

theorem TD_coord (j : Fin d) (q : Par K v₀) (n : ℕ) :
    TD hk hm.cb χ q n (radS φ fun p => p j) = 0 := by
  rw [TD_apply, wv_coord hK hφ hm hχ]
  simpa using Lam_zero k q.h

include hd

theorem inner_one (n : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q n (radS φ fun _ => 1)) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) (radS φ fun _ => 1) -
      I ^ n * (iteratedDeriv n (nW d φ 0) q.u : ℝ)) =O[⊤] fun q => q.h ^ 2) := by
  obtain ⟨A, hA, h1⟩ := Lam_osc_bounds hk (contDiff_nW d hφ.smooth hφ.supp 0)
    (hasCompactSupport_nW d hφ.compact 0) n
  refine ⟨isBigO_of_le A fun q => ?_, isBigO_of_le A fun q => ?_⟩
  · have := (h1 q.u q.h q.pos q.le 1).1
    simp only [one_mul, norm_one] at this
    rw [TL_apply, funext (wv_one hK hφ hm hχ hd q.u n), pow_zero, mul_one]
    exact this
  · have := (h1 q.u q.h q.pos q.le 1).2
    simp only [one_mul, norm_one] at this
    rw [TD_apply, funext (wv_one hK hφ hm hχ hd q.u (n + 2))]
    exact this

theorem inner_coord_coord (j l : Fin d) (n : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q n (radS φ fun p => p j * p l)) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) (radS φ fun p => p j * p l) -
      (if j = l then (d : ℂ)⁻¹ else 0) * (I ^ n * (iteratedDeriv n (nW d φ 1) q.u : ℝ))) =O[⊤]
        fun q => q.h ^ 2) := by
  obtain ⟨A, hA, h1⟩ := Lam_osc_bounds hk (contDiff_nW d hφ.smooth hφ.supp 1)
    (hasCompactSupport_nW d hφ.compact 1) n
  refine ⟨isBigO_of_le (‖(if j = l then (d : ℂ)⁻¹ else 0)‖ * A) fun q => ?_,
    isBigO_of_le (‖(if j = l then (d : ℂ)⁻¹ else 0)‖ * A) fun q => ?_⟩
  · rw [TL_apply, funext (wv_coord_coord hK hφ hm hχ hd j l q.u n), pow_zero, mul_one]
    exact (h1 q.u q.h q.pos q.le _).1
  · rw [TD_apply, funext (wv_coord_coord hK hφ hm hχ hd j l q.u (n + 2)), mul_assoc _ A]
    exact (h1 q.u q.h q.pos q.le _).2

end Main

/-! ### Values in the ball `|p| < K` -/

section Values
variable {B : ℕ → ℝ} {K : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}

theorem Dj_apply (j : Fin d) (f : 𝓢(Pos d, ℂ)) (p : Pos d) : Dj j f p = fderiv ℝ f p (eb j) := by
  rw [Dj, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem Mj_apply (hm : CbB 1 B m) (j : Fin d) (f : 𝓢(Pos d, ℂ)) (p : Pos d) :
    Mj m j f p = (pd j m p : ℂ) * f p := by
  rw [Mj, SchwartzMap.smulLeftCLM_apply_apply ((hm.pd_one j).temperate one_pos), smul_eq_mul]

theorem Dj_eq_zero (f : 𝓢(Pos d, ℂ)) {c : ℂ} (hf : ∀ p, ‖p‖ < K → f p = c) (j : Fin d) {p : Pos d}
    (hp : ‖p‖ < K) : Dj j f p = 0 := by
  have h1 : (f : Pos d → ℂ) =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
    exact hf y hy
  rw [Dj_apply, h1.fderiv_eq]
  simp

theorem pd_symbol (hm : IsSymbol B K m) (j : Fin d) {p : Pos d} (hp : ‖p‖ < K) :
    pd j m p = 2 * p j := by
  have h1 : m =ᶠ[𝓝 p] fun y => ‖y‖ ^ 2 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
    exact hm.eq_sq y (le_of_lt hy)
  rw [pd, h1.fderiv_eq, (hasStrictFDerivAt_norm_sq p).hasFDerivAt.fderiv]
  simpa using inner_eb p j

theorem Mj_inner (hm : IsSymbol B K m) (hχ : IsCut K χ) (j : Fin d) {p : Pos d} (hp : ‖p‖ < K) :
    Mj m j χ p = 2 * (p j : ℂ) := by
  rw [Mj_apply hm.cb, pd_symbol hm j hp, hχ.one p hp.le]; push_cast; ring

theorem Dj_Mj_inner (hm : IsSymbol B K m) (hχ : IsCut K χ) (j l : Fin d) {p : Pos d}
    (hp : ‖p‖ < K) : Dj j (Mj m l χ) p = if j = l then 2 else 0 := by
  have h1 : (Mj m l χ : Pos d → ℂ) =ᶠ[𝓝 p] fun y => ((2 * y l : ℝ) : ℂ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
    rw [Mj_inner hm hχ l hy]; push_cast; rfl
  have h2 : HasFDerivAt (fun y : Pos d => ((2 * y l : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 : ℝ) • (EuclideanSpace.proj l : Pos d →L[ℝ] ℝ))) p :=
    (Complex.ofRealCLM.comp ((2 : ℝ) • (EuclideanSpace.proj l : Pos d →L[ℝ] ℝ))).hasFDerivAt
  rw [Dj_apply, h1.fderiv_eq, h2.fderiv]
  by_cases h : j = l
  · subst h; simp
  · simp [h, Ne.symm h]

end Values


/-! ### Orders of the terms -/

section Orders
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {φ : ℝ → ℝ}
  (hk : IsSmoother t₀ k) (hv : 0 < v₀) (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ)
  (hm : IsSymbol B K m) (hχ : IsCut K χ) (hd : 1 ≤ d)

include hm in
theorem one_le_of_outside (q : Par K v₀) {p : Pos d} (hp : K ≤ ‖p‖) : 1 ≤ m p - q.u := by
  linarith [hm.ge p hp, q.hi]

include hφ hm in
/-- Where the cut-off is not `1`, the energy is far from `0`. -/
theorem far_of_cut_ne (q : Par K v₀) {p : Pos d} (hp : φ (‖p‖ ^ 2) ≠ 1) :
    min (v₀ / 2) (1 / 2) ≤ |m p - q.u| := by
  rcases le_or_gt K ‖p‖ with h | h
  · have := one_le_of_outside hm q h
    exact (min_le_right _ _).trans (le_trans (by linarith) (le_abs_self _))
  · rw [hm.eq_sq p h.le]
    by_cases h1 : v₀ / 2 ≤ ‖p‖ ^ 2
    · have h2 : K ^ 2 - 1 / 2 < ‖p‖ ^ 2 := by
        by_contra h2
        exact hp (hφ.one _ h1 (not_lt.1 h2))
      exact (min_le_right _ _).trans (le_trans (by linarith [q.hi]) (le_abs_self _))
    · refine (min_le_left _ _).trans (le_trans ?_ (neg_le_abs _))
      linarith [q.lo, not_le.1 h1]

include hk hv hm in
/-- Terms that vanish in the ball `|p| < K`. -/
theorem ord_zero {f : 𝓢(Pos d, ℂ)} (hf : ∀ p, ‖p‖ < K → f p = 0) (n N : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q (n + 1) f) =O[⊤] fun q => q.h ^ N) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 1) f) =O[⊤] fun q => q.h ^ N) := by
  have h1 : ∀ p, χ p * f p ≠ 0 → ∀ q : Par K v₀, (1 : ℝ) ≤ m p - q.u := fun p hp q => by
    refine one_le_of_outside hm q (not_lt.1 fun h => ?_)
    exact hp (by rw [hf p h, mul_zero])
  have h2 := fun p hp q => (h1 p hp q).trans (le_abs_self _)
  refine ⟨TL_junk hk hm.cb f one_pos h2 n N, ?_⟩
  cases n with
  | zero => exact TD_junk_one hk hm.cb hv f one_pos h1 N
  | succ n => exact TD_junk hk hm.cb hv f one_pos h2 n N

include hk hv hK hφ hm in
/-- Terms with the inner values `c P(p)`: only the inner part counts. -/
theorem ord_inner {f : 𝓢(Pos d, ℂ)} {P : Pos d → ℝ} (hP : ContDiff ℝ ∞ P) {c : ℂ}
    (hf : ∀ p, ‖p‖ < K → f p = c * P p) (n N : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q (n + 1) f - c * TL hk hm.cb χ q (n + 1) (radS φ P))
      =O[⊤] fun q => q.h ^ N) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) f - c * TD hk hm.cb χ q (n + 2) (radS φ P))
      =O[⊤] fun q => q.h ^ N) := by
  have h1 : ∀ p, χ p * (f - c • radS φ P) p ≠ 0 → ∀ q : Par K v₀,
      min (v₀ / 2) (1 / 2) ≤ |m p - q.u| := fun p hp q => by
    refine far_of_cut_ne hφ hm q fun h => hp ?_
    have h2 := norm_lt_of_cut hK hφ (p := p) (by rw [h]; exact one_ne_zero)
    rw [sub_apply, smul_apply, radS_apply hK hφ hP, h, hf p h2]
    simp
  have hc : 0 < min (v₀ / 2) (1 / 2) := by positivity
  have h3 := TL_junk hk hm.cb _ hc h1 n N
  have h4 := TD_junk hk hm.cb hv _ hc h1 n N
  simp only [map_sub, map_smul, smul_eq_mul] at h3 h4
  exact ⟨h3, h4⟩

variable (χ)

include hk hv hK hφ hm hχ in
theorem ord_M (j : Fin d) (n N : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q (n + 1) (Mj m j χ)) =O[⊤] fun q => q.h ^ N) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) (Mj m j χ)) =O[⊤] fun q => q.h ^ N) := by
  have h := ord_inner (χ := χ) hk hv hK hφ hm (f := Mj m j χ) (P := fun p => p j) (by fun_prop)
    (fun p hp => Mj_inner hm hχ j hp) n N
  simpa only [TL_coord hk hK hφ hm hχ, TD_coord hk hK hφ hm hχ, mul_zero, sub_zero] using h

include hk hv hK hφ hm hχ hd in
theorem ord_DM_aux (j l : Fin d) (n : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q (n + 1) (Dj j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) (Dj j (Mj m l χ)) - (if j = l then 2 else 0) *
      (I ^ n * (iteratedDeriv n (nW d φ 0) q.u : ℝ))) =O[⊤] fun q => q.h ^ 2) := by
  have h := fun N => ord_inner (χ := χ) hk hv hK hφ hm (f := Dj j (Mj m l χ)) (P := fun _ => 1)
    contDiff_const (c := if j = l then 2 else 0)
    (fun p hp => by rw [Dj_Mj_inner hm hχ j l hp]; simp) n N
  have h1 := inner_one hk hK hφ hm hχ hd
  refine ⟨?_, ?_⟩
  · refine ((h 0).1.add ((h1 (n + 1)).1.const_mul_left (if j = l then 2 else 0))).congr_left
      fun q => ?_
    ring
  · refine ((h 2).2.add ((h1 n).2.const_mul_left (if j = l then 2 else 0))).congr_left fun q => ?_
    ring

include hk hv hK hφ hm hχ hd in
theorem ord_MM_aux (j l : Fin d) (n : ℕ) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q (n + 1) (Mj m j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q (n + 2) (Mj m j (Mj m l χ)) -
      4 * ((if j = l then (d : ℂ)⁻¹ else 0) *
        (I ^ n * (iteratedDeriv n (nW d φ 1) q.u : ℝ)))) =O[⊤] fun q => q.h ^ 2) := by
  have h := fun N => ord_inner (χ := χ) hk hv hK hφ hm (f := Mj m j (Mj m l χ))
    (P := fun p => p j * p l) (by fun_prop) (c := 4)
    (fun p hp => by
      rw [Mj_apply hm.cb, Mj_inner hm hχ l hp, pd_symbol hm j hp]; push_cast; ring) n N
  have h1 := inner_coord_coord hk hK hφ hm hχ hd j l
  refine ⟨?_, ?_⟩
  · refine ((h 0).1.add ((h1 (n + 1)).1.const_mul_left 4)).congr_left fun q => ?_
    ring
  · refine ((h 2).2.add ((h1 n).2.const_mul_left 4)).congr_left fun q => ?_
    ring

include hv hφ in
theorem cut_eventually_one (q : Par K v₀) : φ =ᶠ[𝓝 q.u] 1 := by
  filter_upwards [Ioo_mem_nhds (a := v₀ / 2) (b := K ^ 2 - 1 / 2) (by linarith [q.lo])
    (by linarith [q.hi])] with y hy
  exact hφ.one y hy.1.le hy.2.le

include hk hv hK hφ hm hχ hd in
theorem ord_DM (j l : Fin d) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q 2 (Dj j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TL hk hm.cb χ q 3 (Dj j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q 2 (Dj j (Mj m l χ)) -
      (if j = l then 2 * (dos d q.u : ℂ) else 0)) =O[⊤] fun q => q.h ^ 2) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q 3 (Dj j (Mj m l χ)) -
      (if j = l then 2 * I * (dos' d q.u : ℂ) else 0)) =O[⊤] fun q => q.h ^ 2) := by
  have h := ord_DM_aux χ hk hv hK hφ hm hχ hd j l
  refine ⟨(h 1).1, (h 2).1, (h 0).2.congr_left fun q => ?_, (h 1).2.congr_left fun q => ?_⟩
  · rw [iteratedDeriv_zero, (nW_zero_eq (cut_eventually_one hv hφ q)).eq_of_nhds]
    split_ifs <;> simp
  · rw [iteratedDeriv_one, deriv_nW_zero (hv.trans_le q.lo) (cut_eventually_one hv hφ q)]
    split_ifs <;> simp [mul_assoc]

include hk hv hK hφ hm hχ hd in
theorem ord_MM (j l : Fin d) :
    ((fun q : Par K v₀ => TL hk hm.cb χ q 3 (Mj m j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TL hk hm.cb χ q 4 (Mj m j (Mj m l χ))) =O[⊤] fun q => q.h ^ 0) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q 3 (Mj m j (Mj m l χ)) -
      (if j = l then 2 * I * (dos d q.u : ℂ) else 0)) =O[⊤] fun q => q.h ^ 2) ∧
    ((fun q : Par K v₀ => TD hk hm.cb χ q 4 (Mj m j (Mj m l χ)) -
      (if j = l then -2 * (dos' d q.u : ℂ) else 0)) =O[⊤] fun q => q.h ^ 2) := by
  have h := ord_MM_aux χ hk hv hK hφ hm hχ hd j l
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  refine ⟨(h 2).1, (h 3).1, (h 1).2.congr_left fun q => ?_, (h 2).2.congr_left fun q => ?_⟩
  · rw [iteratedDeriv_one,
      (deriv_nW_one (hv.trans_le q.lo) (cut_eventually_one hv hφ q)).eq_of_nhds]
    split_ifs
    · push_cast; field_simp; ring
    · simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      deriv_deriv_nW_one (hv.trans_le q.lo) (cut_eventually_one hv hφ q)]
    split_ifs
    · rw [I_sq]; push_cast; field_simp; ring
    · simp

end Orders

end NextOrder.Op.Expl

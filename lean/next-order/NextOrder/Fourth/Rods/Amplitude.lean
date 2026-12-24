module

public import NextOrder.Fourth.DefsRods
public import NextOrder.Fourth.Rods.ToolsGauss

/-!
# The total amplitude does not vanish

Node T5 of `notes/plan4/PERIODIC.md`.  `matLim(ζ,u) = c₀ e^{-q(ζ,u)}` with `c₀ ≠ 0` and a complex
quadratic form `q`, because the exponent of the integrand is a quadratic form in `(x,ζ,u)` with
positive real part in `x`.  The integral over `u` converges, so it is `c₁ e^{-q₁(ζ)}` with `c₁ ≠ 0`.
On the section it decays, so `Re q₁ > 0` there, and the integral over the section is not `0`.

* `isCQ_of_bilin`, `IsCQ.mul`, `IsCQ.sum`, ...: rules for complex quadratic forms;
* `matLim_eq`: the formula `matLim = c₀ e^{-q}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Matrix

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R8

/-! ### Rules for complex quadratic forms -/

section Rules

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The bilinear form need not be symmetric. -/
theorem isCQ_of_bilin (B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) : IsCQ fun x => B x x :=
  ⟨(1 / 2 : ℝ) • (B + B.flip), fun x y => by simp [add_comm], fun x => by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, real_smul]
    push_cast; ring⟩

theorem isCQ_congr {p q : E → ℂ} (hp : IsCQ p) (h : ∀ x, q x = p x) : IsCQ q := by
  rwa [show q = p from funext h]

theorem isCQ_mul (l m : E →ₗ[ℝ] ℂ) : IsCQ fun x => l x * m x :=
  isCQ_of_bilin ((LinearMap.mul ℝ ℂ).compl₁₂ l m)

theorem isCQ_add {p q : E → ℂ} (hp : IsCQ p) (hq : IsCQ q) : IsCQ fun x => p x + q x := by
  obtain ⟨B, -, hB⟩ := hp
  obtain ⟨B', -, hB'⟩ := hq
  exact isCQ_congr (isCQ_of_bilin (B + B')) fun x => by simp [hB, hB']

theorem isCQ_const_mul (c : ℂ) {q : E → ℂ} (hq : IsCQ q) : IsCQ fun x => c * q x := by
  obtain ⟨B, -, hB⟩ := hq
  exact isCQ_congr (isCQ_of_bilin (B.compr₂ (LinearMap.mul ℝ ℂ c))) fun x => by simp [hB]

theorem isCQ_sum {ι : Type*} (s : Finset ι) {q : ι → E → ℂ} (hq : ∀ i, IsCQ (q i)) :
    IsCQ fun x => ∑ i ∈ s, q i x := by
  choose B _ hB using hq
  exact isCQ_congr (isCQ_of_bilin (∑ i ∈ s, B i)) fun x => by simp [hB, LinearMap.sum_apply]

theorem isCQ_comp {q : E → ℂ} (hq : IsCQ q) (l : F →ₗ[ℝ] E) : IsCQ fun x => q (l x) := by
  obtain ⟨B, -, hB⟩ := hq
  exact isCQ_congr (isCQ_of_bilin (B.compl₁₂ l l)) fun x => by simp [hB]

theorem isCQ_smul {q : E → ℂ} (hq : IsCQ q) (r : ℝ) (x : E) : q (r • x) = (r ^ 2 : ℝ) * q x := by
  obtain ⟨B, -, hB⟩ := hq
  rw [hB, hB, map_smul, map_smul, LinearMap.smul_apply, smul_smul, real_smul]
  push_cast; ring

end Rules

/-! ### The formula for `matLim` -/

/-- The displacement `w = (dΦ^T-1)ζ + uX` as a linear map. -/
def dispL (W : Pos d → ℝ) (z : Phase d) (T : ℝ) : Phase d × ℝ →ₗ[ℝ] Phase d :=
  ((linFlow W T z).toLinearMap - LinearMap.id).comp (LinearMap.fst ℝ _ _) +
    (LinearMap.toSpanSingleton ℝ (Phase d) (hamField W z)).comp (LinearMap.snd ℝ _ _)

theorem dispL_apply (W : Pos d → ℝ) (z : Phase d) (T : ℝ) (y : Phase d × ℝ) :
    dispL W z T y = linFlow W T z y.1 - y.1 + y.2 • hamField W z := by
  simp [dispL]

/-- A coordinate as a complex linear form. -/
def coordC (i : Fin d) : Pos d →ₗ[ℝ] ℂ :=
  ofRealCLM.toLinearMap.comp (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).toLinearMap

theorem coordC_apply (i : Fin d) (x : Pos d) : coordC i x = (x i : ℂ) := rfl

/-- The exponent of the integrand of `matLim`, with the sign of `gaussian_param`. -/
def expoQ (W : Pos d → ℝ) (z : Phase d) (T : ℝ) (P R : CMat d) (y : (Fin d → ℝ) × (Phase d × ℝ)) :
    ℂ :=
  -(I * ((fderiv ℝ (fderiv ℝ (phaseF W)) (z, T) y.2 y.2 / 2 : ℝ) : ℂ)) +
    (((‖(WithLp.toLp 2 y.1 : Pos d)‖ ^ 2 / 2 : ℝ) : ℂ) -
      I * ((⟪(dispL W z T y.2).2, (WithLp.toLp 2 y.1 : Pos d)⟫_ℝ : ℝ) : ℂ)) -
    I / 2 * (cv (WithLp.toLp 2 y.1 - (dispL W z T y.2).1) ⬝ᵥ
      (R * P⁻¹) *ᵥ cv (WithLp.toLp 2 y.1 - (dispL W z T y.2).1))

theorem isCQ_expoQ (W : Pos d → ℝ) (z : Phase d) (T : ℝ) (P R : CMat d) :
    IsCQ (expoQ W z T P R) := by
  -- the linear forms
  let e : (Fin d → ℝ) →ₗ[ℝ] Pos d := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  let x : Fin d → (Fin d → ℝ) × (Phase d × ℝ) →ₗ[ℝ] ℂ := fun i =>
    ((coordC i).comp e).comp (LinearMap.fst ℝ _ _)
  let a : Fin d → (Fin d → ℝ) × (Phase d × ℝ) →ₗ[ℝ] ℂ := fun i =>
    (((coordC i).comp (LinearMap.fst ℝ _ _)).comp (dispL W z T)).comp (LinearMap.snd ℝ _ _)
  let b : Fin d → (Fin d → ℝ) × (Phase d × ℝ) →ₗ[ℝ] ℂ := fun i =>
    (((coordC i).comp (LinearMap.snd ℝ _ _)).comp (dispL W z T)).comp (LinearMap.snd ℝ _ _)
  let D : Phase d × ℝ →ₗ[ℝ] Phase d × ℝ →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun v v' => ((fderiv ℝ (fderiv ℝ (phaseF W)) (z, T) v v' : ℝ) : ℂ))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have h1 : IsCQ fun y : (Fin d → ℝ) × (Phase d × ℝ) => D y.2 y.2 :=
    isCQ_comp (q := fun v => D v v) (isCQ_of_bilin D) (LinearMap.snd ℝ (Fin d → ℝ) (Phase d × ℝ))
  have h2 := isCQ_sum Finset.univ fun i => isCQ_mul (x i) (x i)
  have h3 := isCQ_sum Finset.univ fun i => isCQ_mul (b i) (x i)
  have h4 := isCQ_sum Finset.univ fun i => isCQ_sum Finset.univ fun j =>
    isCQ_const_mul ((R * P⁻¹) i j) (isCQ_mul (x i - a i) (x j - a j))
  have h := isCQ_add (isCQ_add (isCQ_const_mul (-(I / 2)) h1) (isCQ_add (isCQ_const_mul (1 / 2) h2)
    (isCQ_const_mul (-I) h3))) (isCQ_const_mul (-(I / 2)) h4)
  refine isCQ_congr h fun y => ?_
  have e1 : ((‖(WithLp.toLp 2 y.1 : Pos d)‖ ^ 2 : ℝ) : ℂ) = ∑ i, x i y * x i y := by
    rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    exact Finset.sum_congr rfl fun i _ => sq _
  have e2 : ((⟪(dispL W z T y.2).2, (WithLp.toLp 2 y.1 : Pos d)⟫_ℝ : ℝ) : ℂ) =
      ∑ i, b i y * x i y := by
    rw [PiLp.inner_apply]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      simp [b, x, e, coordC_apply, mul_comm]
  have e3 : cv (WithLp.toLp 2 y.1 - (dispL W z T y.2).1) ⬝ᵥ
      (R * P⁻¹) *ᵥ cv (WithLp.toLp 2 y.1 - (dispL W z T y.2).1) =
      ∑ i, ∑ j, (R * P⁻¹) i j * ((x i - a i) y * (x j - a j) y) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have k : ∀ i, cv (WithLp.toLp 2 y.1 - (dispL W z T y.2).1) i = (x i - a i) y := fun i => by
      simp [cv, x, a, e, coordC_apply]
    rw [k, k]; ring
  have e4 : D y.2 y.2 = ((fderiv ℝ (fderiv ℝ (phaseF W)) (z, T) y.2 y.2 : ℝ) : ℂ) := rfl
  rw [expoQ, e3, e2, e4, ofReal_div, ofReal_div, e1]
  push_cast
  ring

theorem re_expoQ {P R : CMat d} (hL : IsLagr P R) (W : Pos d → ℝ) (z : Phase d) (T : ℝ)
    (y : Fin d → ℝ) : 1 / 2 * ∑ i, y i ^ 2 ≤ (expoQ W z T P R (y, 0)).re := by
  have h1 : expoQ W z T P R (y, 0) = (((‖(WithLp.toLp 2 y : Pos d)‖ ^ 2 / 2 : ℝ) : ℂ)) -
      I / 2 * (cv (WithLp.toLp 2 y) ⬝ᵥ (R * P⁻¹) *ᵥ cv (WithLp.toLp 2 y)) := by
    simp [expoQ]
  have h2 : ∀ q : ℂ, (I / 2 * q).re = -q.im / 2 := fun q => by simp [Complex.mul_re]; ring
  rw [h1, sub_re, ofReal_re, h2, hL.im_quad, EuclideanSpace.real_norm_sq_eq]
  have h3 : 0 ≤ ∑ j, ‖(P⁻¹ *ᵥ cv (WithLp.toLp 2 y : Pos d)) j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  simp only
  linarith

/-- `matLim = c₀ e^{-q}` with `c₀ ≠ 0` and a complex quadratic form `q`. -/
theorem matLim_eq (W : Pos d → ℝ) (z : Phase d) (T : ℝ) (hs : IsSympl (linFlow W T z)) {r : ℂ}
    (hr : r ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ∃ q : Phase d × ℝ → ℂ, IsCQ q ∧
      ∀ y, matLim W z T r y = c * cexp (-q y) := by
  set P := cornerP (linFlow W T z)
  set R := cornerR (linFlow W T z)
  obtain ⟨c, hc, q, hq, h⟩ := gaussian_param d (expoQ W z T P R) (isCQ_expoQ W z T P R)
    ⟨1 / 2, by norm_num, re_expoQ hs.isLagr W z T⟩
  refine ⟨r⁻¹ * c, mul_ne_zero (inv_ne_zero hr) hc, q, hq, fun y => ?_⟩
  rw [mul_assoc, ← h y, matLim, ← dispL_apply, ← integral_const_mul, ← integral_const_mul]
  have hm := (PiLp.volume_preserving_toLp (Fin d))
  rw [← hm.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [expoQ, gau, Ret.cv_zero, zero_dotProduct, mul_zero, add_zero, sub_zero]
  rw [show ∀ a b c : ℂ, a * (b * (r⁻¹ * c)) = r⁻¹ * (a * b * c) from fun a b c => by ring,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-! ### The section -/

/-- `secL` as a linear map. -/
def secLin (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] Phase d where
  toFun := secL d
  map_add' σ τ := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · by_cases h : (i : ℕ) = 0 <;> simp [secL, h]
    · simp [secL]
  map_smul' a σ := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · by_cases h : (i : ℕ) = 0 <;> simp [secL, h]
    · simp [secL]

theorem secLin_apply (σ : Fin (d + 1) → ℝ) : secLin d σ = secL d σ := rfl

/-- The amplitude for the function `c₀ e^{-q}`: only the integrability in `u` and some decay in `σ`
are used. -/
theorem double_ne_zero {n : ℕ} {q : (Fin n → ℝ) × ℝ → ℂ} (hq : IsCQ q) {c : ℂ} (hc : c ≠ 0)
    (hi : Integrable fun u => c * cexp (-q (0, u)))
    (hdec : ∀ σ, σ ≠ 0 → Tendsto (fun t : ℝ => ‖∫ u, c * cexp (-q (t • σ, u))‖) atTop (𝓝 0)) :
    ∫ σ : Fin n → ℝ, ∫ u : ℝ, c * cexp (-q (σ, u)) ≠ 0 := by
  -- the quadratic form in the variables `(u,σ)`
  let L : (Fin 1 → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
    (LinearMap.snd ℝ _ _).prod ((LinearMap.proj 0).comp (LinearMap.fst ℝ _ _))
  have hL : ∀ v σ, L (v, σ) = (σ, v 0) := fun _ _ => rfl
  have ha : 0 < (q (0, 1)).re := by
    have e : ∀ u : ℝ, ‖c * cexp (-q (0, u))‖ =
        ‖c‖ * Real.exp (-(q (0, 1)).re * u ^ 2) := fun u => by
      have : ((0 : Fin n → ℝ), u) = u • ((0 : Fin n → ℝ), (1 : ℝ)) := by simp
      rw [this, isCQ_smul hq, norm_mul, Complex.norm_exp, neg_re, re_ofReal_mul]
      congr 2; ring
    have h1 := hi.norm
    simp only [e] at h1
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (norm_ne_zero_iff.2 hc))] at h1
    exact integrable_exp_neg_mul_sq_iff.1 h1
  obtain ⟨c₁, hc₁, q₁, hq₁, h1⟩ := gaussian_param 1 (fun x => q (L x)) (isCQ_comp hq L)
    ⟨(q (0, 1)).re, ha, fun v => by
      have : L (v, 0) = v 0 • ((0 : Fin n → ℝ), (1 : ℝ)) := by simp [hL]
      rw [this, isCQ_smul hq, re_ofReal_mul]
      simp [mul_comm]⟩
  have h2 : ∀ σ, ∫ u : ℝ, c * cexp (-q (σ, u)) = c * c₁ * cexp (-q₁ σ) := fun σ => by
    rw [integral_const_mul, mul_assoc, ← h1 σ]
    congr 1
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp
      (MeasurableEquiv.measurableEmbedding _) fun u => cexp (-q (σ, u))).symm
  have hcc : c * c₁ ≠ 0 := mul_ne_zero hc hc₁
  obtain ⟨κ, hκ, hpos⟩ := pos_of_decay hq₁ fun σ hσ => by
    have h3 := (hdec σ hσ).const_mul ‖c * c₁‖⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    rw [h2, norm_mul (c * c₁) (cexp _), inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hcc)]
  simp_rw [h2]
  rw [integral_const_mul]
  exact mul_ne_zero hcc (gaussian_ne_zero hq₁ hκ hpos)

end R8

open R8 in
/-- T5.  **The total amplitude does not vanish.** -/
theorem amplitude_ne_zero {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W)
    {T : ℝ} (hT : flow W T z = z) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r)
    (hdec : ∃ A, ∀ σ : Fin (d + 1) → ℝ, Integrable (fun u => matLim W z T (r T) (secL d σ, u)) ∧
      ‖∫ u, matLim W z T (r T) (secL d σ, u)‖ ≤ A * ((1 + ‖σ‖) ^ (d + 2))⁻¹) :
    ∫ σ : Fin (d + 1) → ℝ, ∫ u : ℝ, matLim W z T (r T) (secL d σ, u) ≠ 0 := by
  -- the closed orbit is not needed for the algebra: the hypotheses only fix the meaning of `z`, `T`
  have _ := And.intro hz hT
  have hs : ∀ t, IsSympl (linFlow W t z) := fun t => Dyn.isSympl_linFlow hW t z
  obtain ⟨c, hc, q, hq, h1⟩ := matLim_eq W z T (hs T) (Ret.isRootAlong_ne_zero hr hs T)
  obtain ⟨A, hA⟩ := hdec
  simp only [h1] at hA ⊢
  refine double_ne_zero (q := fun x => q (secL d x.1, x.2))
    (isCQ_comp hq ((secLin d).prodMap LinearMap.id)) hc (hA 0).1 fun σ hσ => ?_
  have h2 : Tendsto (fun t : ℝ => A * ((1 + ‖t • σ‖) ^ (d + 2))⁻¹) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = A * 0 by rw [mul_zero]]
    refine (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp
      (tendsto_atTop_add_const_left _ _ ?_))).const_mul A
    simp only [norm_smul, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hσ)
  exact squeeze_zero (fun t => norm_nonneg _) (fun t => (hA (t • σ)).2) h2

end NextOrder.Fourth.Rods

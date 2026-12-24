module

public import NextOrder.OneTheorem.Fermi.Equicontinuity
public import NextOrder.OneTheorem.Stub.C1
public import NextOrder.OneTheorem.Stub.C3
public import NextOrder.OneTheorem.Stub.C4
public import NextOrder.OneTheorem.Stub.C5

/-!
# Lemma 9: the limit of the operators `KK_h` (package C6)

`kernel_limit`.  **Order of the constants**: `R`; `s` and `t₁ = s/2` (short orbits); the frame, `Q`
and `q = Q²`; for every `η` a time `τ` (`Setup.short`: the times `|t| ≤ τ` contribute at most `η`)
and an operator `T_η` (`Setup.long`); the limit `KK` of `T_η` for `η → 0` (`Setup.limit`).  None of
these depends on a potential `V`; `V = 0` is used in the proof that the `T_η` converge.  Then the
test space `ψ`, `A₁`, `e'`; a finite net of coefficients `c'` (`Setup.equi`); and `h`.

**One potential** (`Setup.long`).  For the times `τ/2 ≤ |t| ≤ t₀` the kernel is `D₊ + D₋`, one term
for each direction of the time, and `D_± = c_± e^{±i(Th/h+Iv)} + o(1)` outside the diagonal.  So
`|D₊+D₋|² = |c₊|² + |c₋|² + 2 Re(c₊ conj(c₋) e^{2iIv} e^{2iTh/h}) + o(1)`.  The `o(1)` is bounded,
so it is small in `L²(B_R × B_R)` (`frm_error_small`); the oscillating part is small in the norm of
operators (`osc_small`); and `T` has the kernel `|c₊|² + |c₋|²`, made symmetric.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Topology Set Complex
open Kinetic (Pos fourierMul)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper.C6

/-! ## 1. The kernel as an integral over the time -/

section Time

variable {d : ℕ} {R : ℝ}

/-- `h^{d-1} |F(H/h)(x,y)|² = |Dk|²` for the weight `w = F^`. -/
theorem ker2_eq (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) {F : ℝ → ℝ}
    (hF : Band F) (x y : Pos d) : ker2 h m U χ F x y = ‖Dk h m U χ χ (hatR F) x y‖ ^ 2 := by
  have h1 : (h ^ (((d : ℝ) - 1) / 2)) ^ 2 = h ^ (d - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_natCast h, Nat.cast_sub hd]
    congr 1
    push_cast
    ring
  have h2 : wker h m U χ F x y = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, hatR F t * ⟪pt h x χ, Ug h m U t (pt h y χ)⟫_ℂ :=
    Op.inner_fcal_band hF (Op.isSelfAdjoint_hamh _ _ _) _ _
  rw [Dk, ← h2, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, h1, ker2]

theorem Dk_add (h : ℝ) (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w w' : ℝ → ℂ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hw' : Continuous w') (hc' : HasCompactSupport w') (x y : Pos d) :
    Dk h m U f₁ f₂ (fun t => w t + w' t) x y =
      Dk h m U f₁ f₂ w x y + Dk h m U f₁ f₂ w' x y := by
  have hi : ∀ {w : ℝ → ℂ}, Continuous w → HasCompactSupport w →
      Integrable fun t => w t * ⟪pt h x f₁, Ug h m U t (pt h y f₂)⟫_ℂ := fun hw hc =>
    (hw.mul (continuous_const.inner
      (Op.continuous_Ug_apply h m U _))).integrable_of_hasCompactSupport hc.mul_right
  simp only [Dk, add_mul]
  rw [integral_add (hi hw hc) (hi hw' hc')]
  ring

end Time

/-! ## 2. Errors that tend to `0` at almost every point -/

section Error

variable {d : ℕ} {R : ℝ}

/-- A bounded error that tends to `0` outside the diagonal is small in the norm of forms. -/
theorem frm_error_small (hd : 1 ≤ d) (R : ℝ) {E : ℝ → Pos d → Pos d → ℝ}
    (hm : ∀ h, Measurable (Function.uncurry (E h))) {A : ℝ}
    (hA : ∀ h, 0 < h → h ≤ 1 → ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |E h x y| ≤ A)
    (ht : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → Tendsto (fun h => E h x y) (𝓝[>] 0) (𝓝 0))
    {e : ℝ} (he : 0 < e) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : LR d R, |frm R (E h) g| ≤ e * ‖g‖ ^ 2 := by
  set μ := volume.restrict (BR d R) with hμ
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hB : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (mem_ball_zero_iff.1 hx).le
  have hBB : ∀ᵐ z ∂(μ.prod μ), ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R :=
    (Measure.quasiMeasurePreserving_fst.ae hB).and (Measure.quasiMeasurePreserving_snd.ae hB)
  have hD : ∀ᵐ z ∂(μ.prod μ), z.1 ≠ z.2 := by
    refine Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl
      |>.2 (.of_forall fun x => ?_)
    filter_upwards [(Measure.ae_ne μ x)] with y hy using hy.symm
  have hJ : Tendsto (fun h => ∫ z : Pos d × Pos d, E h z.1 z.2 ^ 2 ∂(μ.prod μ)) (𝓝[>] 0)
      (𝓝 (∫ _ : Pos d × Pos d, (0 : ℝ) ∂(μ.prod μ))) := by
    have h01 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A ^ 2)
      (.of_forall fun h => ((hm h).pow_const 2).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [h01] with h hh
      filter_upwards [hBB] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA h hh.1 hh.2 _ _ hz.1 hz.2) 2
    · filter_upwards [hBB, hD] with z hz hz'
      simpa using (ht _ _ hz.1 hz.2 hz').pow 2
  rw [integral_zero] at hJ
  filter_upwards [hJ.eventually (gt_mem_nhds (by positivity : 0 < e ^ 2)),
    Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with h h1 h2 g
  rcases (sq_nonneg ‖g‖).eq_or_lt with h0 | h0
  · have hg : g = 0 := by simpa using h0.symm
    have : frm R (E h) g = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [hg]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [Pi.zero_apply] at hx
      simp_rw [hx, zero_mul]
      exact integral_zero _ _
    rw [this, abs_zero]; positivity
  set G := ‖g‖ ^ 2 with hG
  have i1 : Integrable (fun z : Pos d × Pos d => g z.1 ^ 2 * g z.2 ^ 2) (μ.prod μ) :=
    (integrable_sq_LR g).mul_prod (integrable_sq_LR g)
  have e1 : ∫ z : Pos d × Pos d, g z.1 ^ 2 * g z.2 ^ 2 ∂(μ.prod μ) = G * G := by
    rw [integral_prod_mul (fun x => g x ^ 2) fun y => g y ^ 2, integral_sq_LR]
  have i2 : Integrable (fun z : Pos d × Pos d => E h z.1 z.2 ^ 2) (μ.prod μ) := by
    refine (integrable_const (A ^ 2)).mono' ((hm h).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hBB] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA h h2.1 h2.2 _ _ hz.1 hz.2) 2
  have i3 := ((i1.const_mul (e / G)).add (i2.const_mul (G / e))).const_mul (1 / 2)
  have hp : ∀ z : Pos d × Pos d, ‖g z.1 * g z.2 * E h z.1 z.2‖ ≤
      1 / 2 * (e / G * (g z.1 ^ 2 * g z.2 ^ 2) + G / e * E h z.1 z.2 ^ 2) := fun z => by
    set a := g z.1 * g z.2
    set b := E h z.1 z.2
    have h3 : e / G * (g z.1 ^ 2 * g z.2 ^ 2) + G / e * b ^ 2 - 2 * (|a| * |b|) =
        e / G * (|a| - G / e * |b|) ^ 2 := by
      rw [← sq_abs b, ← mul_pow, ← sq_abs (g z.1 * g z.2)]
      field_simp
      ring
    have h4 : 0 ≤ e / G * (|a| - G / e * |b|) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul]
    linarith
  have hi : Integrable (fun z : Pos d × Pos d => g z.1 * g z.2 * E h z.1 z.2) (μ.prod μ) :=
    i3.mono' (((integrable_LR g).mul_prod (integrable_LR g)).1.mul (hm h).aestronglyMeasurable)
      (.of_forall hp)
  have e3 : frm R (E h) g = ∫ z : Pos d × Pos d, g z.1 * g z.2 * E h z.1 z.2 ∂(μ.prod μ) :=
    (integral_prod _ hi).symm
  rw [e3, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (.of_forall hp)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, e1]
  have h5 : G / e * ∫ z : Pos d × Pos d, E h z.1 z.2 ^ 2 ∂(μ.prod μ) ≤ G / e * e ^ 2 := by gcongr
  have h6 : G / e * e ^ 2 = e * G := by field_simp
  have h7 : e / G * (G * G) = e * G := by field_simp
  rw [h6] at h5
  rw [h7]
  linarith

theorem frm_add (g : LR d R) {N N' : Pos d → Pos d → ℝ}
    (hN : Measurable (Function.uncurry N)) {A : ℝ} (hA : ∀ x y, |N x y| ≤ A)
    (hN' : Measurable (Function.uncurry N')) {A' : ℝ} (hA' : ∀ x y, |N' x y| ≤ A') :
    frm R (fun x y => N x y + N' x y) g = frm R N g + frm R N' g := by
  rw [frm_eq g hN hA, frm_eq g hN' hA', frm_eq g (N := fun x y => N x y + N' x y) (hN.add hN')
    (A := A + A') fun x y => (abs_add_le _ _).trans (add_le_add (hA x y) (hA' x y)),
    ← integral_add (integrable_form g hN hA) (integrable_form g hN' hA')]
  exact integral_congr_ae (.of_forall fun p => mul_add _ _ _)

/-- An operator with a bounded kernel, made symmetric; its quadratic form is the same. -/
theorem exists_symmOp (R : ℝ) {N : Pos d → Pos d → ℝ} (hN : Measurable (Function.uncurry N))
    {A : ℝ} (hA : ∀ x y, |N x y| ≤ A) : ∃ T : LR d R →L[ℝ] LR d R, IsCompactOperator T ∧
      (∀ f g : LR d R, ⟪f, T g⟫_ℝ = ⟪g, T f⟫_ℝ) ∧ ∀ g : LR d R, ⟪g, T g⟫_ℝ = frm R N g := by
  have hNs : Measurable (Function.uncurry fun x y => N y x) := hN.comp measurable_swap
  have hm : Measurable (Function.uncurry fun x y => (N x y + N y x) / 2) :=
    (hN.add hNs).div_const 2
  have hb : ∀ x y, |(N x y + N y x) / 2| ≤ A := fun x y => by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_add_le (N x y) (N y x), hA x y, hA y x]
  obtain ⟨T, hT, h⟩ := exists_kernelOp R hm hb
  set μ := volume.restrict (BR d R) with hμ
  have sw : ∀ (f g : LR d R) {N : Pos d → Pos d → ℝ}, Measurable (Function.uncurry N) →
      (∀ x y, |N x y| ≤ A) →
      ∫ x, ∫ y, f x * g y * N x y ∂μ ∂μ = ∫ x, ∫ y, g x * f y * N y x ∂μ ∂μ := by
    intro f g N hN hA
    rw [integral_integral_swap]
    · exact integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => by
        beta_reduce; ring))
    · exact ((integrable_LR f).mul_prod (integrable_LR g)).mul_bdd (c := A)
        hN.aestronglyMeasurable (.of_forall fun p => hA p.1 p.2)
  refine ⟨T, hT, fun f g => ?_, fun g => ?_⟩
  · rw [h, h, sw f g hm hb]
    refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
    beta_reduce
    rw [add_comm (N y x)]
  · have e1 : frm R (fun x y => N y x) g = frm R N g := (sw g g hN hA).symm
    have e2 := frm_add g hN hA hNs fun x y => hA y x
    rw [e1] at e2
    have e3 : frm R (fun x y => N x y + N y x) g = 2 * ⟪g, T g⟫_ℝ := by
      rw [h, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      ring
    linarith

end Error

/-! ## 3. One potential -/

section One

variable {d : ℕ} {R : ℝ} {V₁ v₀ K t₀ : ℝ} {W m : Pos d → ℝ} {B₁ B : ℕ → ℝ} {χ : 𝓢(Pos d, ℂ)}
  {κ : ℝ → ℝ}

theorem Setup.isPotential (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) : IsPotential W :=
  ⟨S.hW.smooth, fun x => lt_of_lt_of_le (by linarith [S.hv]) (S.lo x), V₁, S.hi⟩

theorem Setup.pots (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) {V : Pos d → ℝ} {b : ℕ → ℝ}
    (hV : CbB 1 b V) : Pots W V v₀ V₁ :=
  ⟨S.hW.smooth, fun n => ⟨B₁ n, S.hW.norm_iteratedFDeriv_le n⟩, hV.smooth,
    fun n => ⟨b n, hV.norm_iteratedFDeriv_le n⟩, S.hv, fun x => by linarith [S.lo x, S.hv], S.hi⟩

/-- `| |D|² - |z|² | ≤ |D - z| (2|z| + |D - z|)`. -/
theorem abs_normSq_sub_le (D z : ℂ) : |‖D‖ ^ 2 - ‖z‖ ^ 2| ≤ ‖D - z‖ * (2 * ‖z‖ + ‖D - z‖) := by
  have h1 := abs_norm_sub_norm_le D z
  have h2 : ‖D‖ ≤ ‖z‖ + ‖D - z‖ := by simpa using norm_add_le z (D - z)
  rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖D‖ + ‖z‖)]
  exact mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg _)

/-- `|c e^{iφ} + c' e^{-iφ}|² = |c|² + |c'|² + 2 Re(c conj(c') e^{2iφ})`, for `φ = rS + I`. -/
theorem normSq_two (c c' : ℂ) (r S J : ℝ) :
    ‖c * cexp (I * (((1 : ℝ) * (S * r + J) : ℝ) : ℂ)) +
      c' * cexp (I * (((-1 : ℝ) * (S * r + J) : ℝ) : ℂ))‖ ^ 2 =
    ‖c‖ ^ 2 + ‖c'‖ ^ 2 + (2 * c * conj c' * cexp (I * ((2 * J : ℝ) : ℂ)) *
      cexp (I * ((r * (2 * S) : ℝ) : ℂ))).re := by
  have h1 : ∀ z w : ℂ, ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := fun z w => by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add]
  rw [h1, norm_mul, norm_mul, norm_osc, norm_osc, mul_one, mul_one, map_mul, ← Complex.exp_conj,
    map_mul, conj_I, conj_ofReal]
  have h2 : 2 * c * conj c' * cexp (I * ((2 * J : ℝ) : ℂ)) * cexp (I * ((r * (2 * S) : ℝ) : ℂ)) =
      ((2 : ℝ) : ℂ) * (c * cexp (I * (((1 : ℝ) * (S * r + J) : ℝ) : ℂ)) *
        (conj c' * cexp (-I * (((-1 : ℝ) * (S * r + J) : ℝ) : ℂ)))) := by
    rw [show ∀ a b e f : ℂ, a * b * (e * f) = a * e * (b * f) by intros; ring, ← Complex.exp_add,
      show ∀ a e f g : ℂ, 2 * a * e * f * g = ((2 : ℝ) : ℂ) * (a * e * (f * g)) by
        intros; push_cast; ring, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [h2, re_ofReal_mul]

theorem meas_swap {f : Pos d → Pos d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : Pos d × Pos d => f p.2 p.1 := hf.comp measurable_swap

theorem meas_add {N N' : Pos d → Pos d → ℝ} (hN : Measurable (Function.uncurry N))
    (hN' : Measurable (Function.uncurry N')) :
    Measurable (Function.uncurry fun x y => N x y + N' x y) := hN.add hN'

/-- The oscillating part of `|D₊ + D₋|²`. -/
def osc (W V : Pos d → ℝ) (lg : Pos d → Pos d → Pos d) (c c' : Pos d → Pos d → ℂ) (h : ℝ)
    (x y : Pos d) : ℝ :=
  (2 * c x y * conj (c' x y) * cexp (I * ((2 * Iv W V lg y x : ℝ) : ℂ)) *
    cexp (I * ((h⁻¹ * (2 * Th W lg y x) : ℝ) : ℂ))).re

/-- The sum of the contributions of the two directions of the time. -/
def zz (W V : Pos d → ℝ) (lg : Pos d → Pos d → Pos d) (c c' : Pos d → Pos d → ℂ) (h : ℝ)
    (x y : Pos d) : ℂ :=
  c x y * cexp (I * (((1 : ℝ) * (Th W lg y x / h + Iv W V lg y x) : ℝ) : ℂ)) +
    c' x y * cexp (I * (((-1 : ℝ) * (Th W lg y x / h + Iv W V lg y x) : ℝ) : ℂ))

section Osc

variable {lg : Pos d → Pos d → Pos d} {c c' : Pos d → Pos d → ℂ} {V : Pos d → ℝ} {C C' : ℝ}

theorem zz_sq (W V : Pos d → ℝ) (h : ℝ) (x y : Pos d) :
    ‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2 + osc W V lg c c' h x y = ‖zz W V lg c c' h x y‖ ^ 2 := by
  rw [zz, div_eq_mul_inv, normSq_two, osc]

theorem norm_zz_le (hC : ∀ x y, ‖c x y‖ ≤ C) (hC' : ∀ x y, ‖c' x y‖ ≤ C') (W V : Pos d → ℝ) (h : ℝ)
    (x y : Pos d) : ‖zz W V lg c c' h x y‖ ≤ C + C' := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_osc, norm_osc, mul_one, mul_one]
  exact add_le_add (hC x y) (hC' x y)

theorem abs_osc_le (hC : ∀ x y, ‖c x y‖ ≤ C) (hC' : ∀ x y, ‖c' x y‖ ≤ C') (W V : Pos d → ℝ) (h : ℝ)
    (x y : Pos d) : |osc W V lg c c' h x y| ≤ 2 * C * C' := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_osc, mul_one, norm_mul, norm_osc, mul_one, norm_mul, norm_mul,
    RCLike.norm_conj, Complex.norm_ofNat]
  gcongr
  exacts [hC x y, hC' x y]

theorem measurable_amp (hc : Measurable (Function.uncurry c))
    (hc' : Measurable (Function.uncurry c'))
    {f : Pos d → Pos d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun x y =>
      2 * c x y * conj (c' x y) * cexp (I * ((2 * f y x : ℝ) : ℂ))) :=
  ((hc.const_mul 2).mul (continuous_conj.measurable.comp hc')).mul
    (measurable_exp.comp ((measurable_ofReal.comp ((meas_swap hf).const_mul 2)).const_mul I))

theorem measurable_osc (hc : Measurable (Function.uncurry c))
    (hc' : Measurable (Function.uncurry c')) (hT : Measurable (Function.uncurry (Th W lg)))
    (hI : Measurable (Function.uncurry (Iv W V lg))) (h : ℝ) :
    Measurable (Function.uncurry (osc W V lg c c' h)) :=
  measurable_re.comp ((measurable_amp hc hc' hI).mul (measurable_exp.comp ((measurable_ofReal.comp
    (((meas_swap hT).const_mul 2).const_mul h⁻¹)).const_mul I)))

/-- **The oscillating part tends to `0` in norm.** -/
theorem osc_small (hd : 2 ≤ d) (hW : IsPotential W) {s : ℝ} (hL : IsLog W R s lg)
    (hV : Continuous V) (hc : Measurable (Function.uncurry c))
    (hc' : Measurable (Function.uncurry c')) (hC : ∀ x y, ‖c x y‖ ≤ C) (hC' : ∀ x y, ‖c' x y‖ ≤ C')
    (hc0 : ∀ x y, lg y x = 0 → c x y = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : LR d R, |frm R (osc W V lg c c' h) g| ≤ e * ‖g‖ ^ 2 := by
  obtain ⟨hTm, hIv⟩ := hL.measurable hW
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have h1 := osc_form_small (by omega) R (measurable_amp hc hc' (hIv V hV).1) (A := 2 * C * C')
    (fun x y => ?_) (Ph := fun x y => 2 * Th W lg y x) ((meas_swap hTm).const_mul 2)
    (fun x x' hx hx' hne => ?_) he
  · filter_upwards [tendsto_inv_nhdsGT_zero.eventually h1] with h h2 g using h2 g
  · rw [norm_mul, norm_osc, mul_one, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_ofNat]
    gcongr
    exacts [hC x y, hC' x y]
  · filter_upwards [hL.phase hd hW hx.le hx'.le hne] with y hy hyR hb hb'
    have hlg : ∀ {x : Pos d}, 2 * c x y * conj (c' x y) *
        cexp (I * ((2 * Iv W V lg y x : ℝ) : ℂ)) ≠ 0 → lg y x ≠ 0 := fun {x} hb hl => hb (by
      rw [hc0 x y hl, mul_zero, zero_mul, zero_mul])
    obtain ⟨h1, h2⟩ := hy hyR (hlg hb) (hlg hb')
    have h3 : (fun y => 2 * Th W lg y x - 2 * Th W lg y x') =
        fun y => 2 * (Th W lg y x - Th W lg y x') := funext fun y => (mul_sub _ _ _).symm
    rw [h3]
    refine ⟨contDiffAt_const.mul h1, ?_⟩
    rw [fderiv_const_mul (h1.differentiableAt one_ne_zero)]
    exact smul_ne_zero two_ne_zero h2

end Osc

/-- The two weights: `q^ (1 - ch(./τ)) = w₊ + w₋`, `w₊` supported in `[-t₀,-τ/2]`, `w₋` in
`[τ/2,t₀]`. -/
theorem exists_weights {q F : ℝ → ℝ} (hq : Band q) {t₀ : ℝ}
    (hq0 : ∀ t, t₀ ≤ |t| → hatR q t = 0) {τ : ℝ} (hτ : 0 < τ)
    (hFh : ∀ t, hatR F t = hatR q t * (1 - ch (t / τ))) : ∃ wp wm : ℝ → ℂ,
    (ContDiff ℝ ∞ wp ∧ HasCompactSupport wp ∧ ∀ t, wp t ≠ 0 → τ / 2 ≤ -(1 * t) ∧ -(1 * t) ≤ t₀) ∧
    (ContDiff ℝ ∞ wm ∧ HasCompactSupport wm ∧ ∀ t, wm t ≠ 0 → τ / 2 ≤ -(-1 * t) ∧ -(-1 * t) ≤ t₀) ∧
    hatR F = fun t => wp t + wm t := by
  have hqs := hq.contDiff_hatR
  have hq1 : ∀ t, hatR q t ≠ 0 → |t| ≤ t₀ := fun t ht => by
    by_contra h
    exact ht (hq0 t (not_le.1 h).le)
  have hth : ∀ t, th t ≠ 0 → 1 / 2 ≤ t := fun t ht => by
    by_contra h
    exact ht (th_of_le (not_le.1 h).le)
  refine ⟨fun t => hatR q t * (th (-(t / τ)) : ℂ), fun t => hatR q t * (th (t / τ) : ℂ),
    ⟨?_, hq.compact.mul_right, fun t ht => ?_⟩, ⟨?_, hq.compact.mul_right, fun t ht => ?_⟩, ?_⟩
  · exact hqs.mul (ofRealCLM.contDiff.comp (contDiff_th.comp (contDiff_id.div_const τ).neg))
  · have h1 := hth _ (ofReal_ne_zero.1 (right_ne_zero_of_mul ht))
    have h2 := hq1 t (left_ne_zero_of_mul ht)
    rw [← neg_div, le_div_iff₀ hτ] at h1
    have := neg_abs_le t
    constructor <;> linarith
  · exact hqs.mul (ofRealCLM.contDiff.comp (contDiff_th.comp (contDiff_id.div_const τ)))
  · have h1 := hth _ (ofReal_ne_zero.1 (right_ne_zero_of_mul ht))
    have h2 := hq1 t (left_ne_zero_of_mul ht)
    rw [le_div_iff₀ hτ] at h1
    have := le_abs_self t
    constructor <;> linarith
  · funext t
    rw [hFh, ch]; push_cast; ring

/-- The pointwise convergence and the boundedness of the error. -/
theorem error_small (hd : 1 ≤ d) {lg : Pos d → Pos d → Pos d} {c c' : Pos d → Pos d → ℂ}
    {V : Pos d → ℝ} {C C' A : ℝ} (hC : ∀ x y, ‖c x y‖ ≤ C) (hC' : ∀ x y, ‖c' x y‖ ≤ C')
    {k : ℝ → Pos d → Pos d → ℝ} {D : ℝ → Pos d → Pos d → ℂ}
    (hk : ∀ h, 0 < h → ∀ x y, k h x y = ‖D h x y‖ ^ 2)
    (hD : ∀ h, 0 < h → h ≤ 1 → ∀ x y, ‖y‖ ≤ R → ‖D h x y‖ ≤ A)
    (hDz : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y →
      Tendsto (fun h => D h x y - zz W V lg c c' h x y) (𝓝[>] 0) (𝓝 0))
    (hm : ∀ h, Measurable (Function.uncurry fun x y =>
      k h x y - (‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2 + osc W V lg c c' h x y))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : LR d R, |frm R (fun x y =>
      k h x y - (‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2 + osc W V lg c c' h x y)) g| ≤ e * ‖g‖ ^ 2 := by
  refine frm_error_small hd R (E := fun h x y =>
      k h x y - (‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2 + osc W V lg c c' h x y)) hm (A := A ^ 2 + (C + C') ^ 2)
    (fun h hh hh1 x y _ hy => ?_) (fun x y hx hy hxy => ?_) he
  · rw [zz_sq, hk h hh]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD h hh hh1 x y hy) 2
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_zz_le hC hC' W V h x y) 2
  · have h2 := (hDz x y hx hy hxy).norm
    rw [norm_zero] at h2
    have h4 := h2.mul (h2.const_add (2 * (C + C')))
    rw [zero_mul] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [zz_sq, hk h hh, Real.norm_eq_abs]
    refine (abs_normSq_sub_le _ _).trans ?_
    gcongr
    exact norm_zz_le hC hC' W V h x y

/-- **One potential.**  Let `F^(t) = q^(t) (1 - ch(t/τ))`, where `q^` is supported in `|t| < t₀`,
and `t₀ < s`.  The forms with the kernels `h^{d-1}|F(H/h)(x,y)|²` converge in norm to the form of a
compact operator, which does not depend on the potential `V`. -/
theorem Setup.long (hd : 2 ≤ d) {C₀ : Cut d V₁} (S : Setup V₁ v₀ K t₀ W C₀.m B₁ B χ κ) {s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) (hs : t₀ < s) {q F : ℝ → ℝ} (hq : Band q)
    (hq0 : ∀ t, t₀ ≤ |t| → hatR q t = 0) {τ : ℝ} (hτ : 0 < τ) (hF : Band F)
    (hFh : ∀ t, hatR F t = hatR q t * (1 - ch (t / τ))) :
    ∃ T : LR d R →L[ℝ] LR d R, IsCompactOperator T ∧ (∀ f g : LR d R, ⟪f, T g⟫_ℝ = ⟪g, T f⟫_ℝ) ∧
      ∀ (V : Pos d → ℝ) (b : ℕ → ℝ), CbB 1 b V → ∀ e : ℝ, 0 < e → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ g : LR d R, |frm R (ker2 h C₀.m (fun x => W x + h * V x) χ F) g - ⟪g, T g⟫_ℝ| ≤
          e * ‖g‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hWp := S.isPotential
  obtain ⟨wp, wm, ⟨hps, hpc, hpJ⟩, ⟨hms, hmc, hmJ⟩, hw⟩ := exists_weights hq hq0 hτ hFh
  have hpJ' : ∀ t, wp t ≠ 0 → τ / 2 ≤ |t| ∧ |t| ≤ t₀ := fun t ht => by
    obtain ⟨h1, h2⟩ := hpJ t ht
    rw [one_mul] at h1 h2
    rw [abs_of_neg (by linarith)]
    exact ⟨h1, h2⟩
  have hmJ' : ∀ t, wm t ≠ 0 → τ / 2 ≤ |t| ∧ |t| ≤ t₀ := fun t ht => by
    obtain ⟨h1, h2⟩ := hmJ t ht
    rw [neg_one_mul, neg_neg] at h1 h2
    rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩
  have h0 : CbB 1 (fun n => if n = 0 then |(0 : ℝ)| else 0) fun _ : Pos d => (0 : ℝ) := .const 1 0
  have hτ2 : 0 < τ / 2 := by positivity
  obtain ⟨c, hcm, ⟨C, hC⟩, hc0, hcl⟩ :=
    Dk_limit hd1 C₀ χ χ (S.pots h0) hL hps (.inl rfl) hτ2 hs hpJ
  obtain ⟨c', hcm', ⟨C', hC'⟩, -, hcl'⟩ :=
    Dk_limit hd1 C₀ χ χ (S.pots h0) hL hms (.inr rfl) hτ2 hs hmJ
  have hNm : Measurable (Function.uncurry fun x y => ‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2) :=
    (hcm.norm.pow_const 2).add (hcm'.norm.pow_const 2)
  have hNA : ∀ x y, |‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2| ≤ C ^ 2 + C' ^ 2 := fun x y => by
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC x y) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hC' x y) 2)
  obtain ⟨T, hT, hTs, hTN⟩ := exists_symmOp R hNm hNA
  refine ⟨T, hT, hTs, fun V b hV e he => ?_⟩
  have hPV := S.pots hV
  obtain ⟨hTm, hIv⟩ := hL.measurable hWp
  have hOm := measurable_osc hcm hcm' hTm (hIv V hV.smooth.continuous).1
  have hosc := osc_small hd hWp hL hV.smooth.continuous hcm hcm' hC hC' hc0 (half_pos he)
  obtain ⟨A, hA0, hA⟩ := Dk_bound hd1 C₀ χ χ (S.pots h0) hL hps hτ2 hs hpJ' b
  obtain ⟨A', hA0', hA'⟩ := Dk_bound hd1 C₀ χ χ (S.pots h0) hL hms hτ2 hs hmJ' b
  have herr := error_small (W := W) (V := V) (lg := lg) (R := R) hd1 hC hC' (A := A + A')
    (k := fun h => ker2 h C₀.m (fun x => W x + h * V x) χ F)
    (D := fun h x y => Dk h C₀.m (fun x => W x + h * V x) χ χ wp x y +
      Dk h C₀.m (fun x => W x + h * V x) χ χ wm x y)
    (fun h hh x y => by
      rw [ker2_eq hd1 hh _ _ _ hF, hw, Dk_add _ _ _ _ _ hps.continuous hpc hms.continuous hmc])
    (fun h hh hh1 x y hy => (norm_add_le _ _).trans
      (add_le_add (hA V hV h hh hh1 x y hy) (hA' V hV h hh hh1 x y hy)))
    (fun x y hx hy hxy => by
      have h1 := (hcl V hPV x y hx hy hxy).add (hcl' V hPV x y hx hy hxy)
      rw [add_zero] at h1
      refine h1.congr fun h => ?_
      rw [zz]
      ring)
    (fun h => (measurable_ker2 h C₀.m _ χ F).sub (hNm.add (hOm h))) (half_pos he)
  filter_upwards [herr, hosc, self_mem_nhdsWithin] with h h1 h2 hh g
  obtain ⟨A₂, hA₂⟩ := exists_ker2_le hh C₀.m (fun x => W x + h * V x) χ F
  have hOA := abs_osc_le (lg := lg) hC hC' W V h
  have e1 := frm_sub g (measurable_ker2 h C₀.m (fun x => W x + h * V x) χ F) hA₂
    (meas_add hNm (hOm h)) (fun x y => (abs_add_le _ _).trans (add_le_add (hNA x y) (hOA x y)))
  have e2 := frm_add g hNm hNA (hOm h) hOA
  rw [hTN g]
  have e3 := h1 g
  rw [← e1, e2] at e3
  have e4 := abs_add_le (frm R (ker2 h C₀.m (fun x => W x + h * V x) χ F) g -
    (frm R (fun x y => ‖c x y‖ ^ 2 + ‖c' x y‖ ^ 2) g + frm R (osc W V lg c c' h) g))
      (frm R (osc W V lg c c' h) g)
  rw [show ∀ a b c : ℝ, a - (b + c) + c = a - b by intros; ring] at e4
  linarith [h2 g]

end One

/-! ## 4. The limit `τ → 0` -/

section Limit

theorem opNorm_le_of_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : E →L[ℝ] E} (hS : ∀ f g, ⟪f, S g⟫_ℝ = ⟪g, S f⟫_ℝ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ g, |⟪g, S g⟫_ℝ| ≤ η * ‖g‖ ^ 2) : ‖S‖ ≤ η := by
  refine S.opNorm_le_bound hη fun g => ?_
  rcases (norm_nonneg (S g)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  rcases (norm_nonneg g).eq_or_lt with h1 | h1
  · rw [norm_eq_zero.1 h1.symm, map_zero, norm_zero, mul_zero]
  -- `f` has the direction of `Sg` and the length of `g`
  set f := (‖g‖ / ‖S g‖) • S g with hf
  have h2 : ‖f‖ = ‖g‖ := by
    rw [hf, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h3 : ⟪f, S g⟫_ℝ = ‖g‖ * ‖S g‖ := by
    rw [hf, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  have h4 : 4 * ⟪f, S g⟫_ℝ = ⟪f + g, S (f + g)⟫_ℝ - ⟪f - g, S (f - g)⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hS g f]; ring
  have h5 := parallelogram_law_with_norm ℝ f g
  have h6 := (abs_le.1 (h (f + g))).2
  have h7 := (abs_le.1 (h (f - g))).1
  have h8 : 4 * (‖g‖ * ‖S g‖) ≤ 4 * (‖g‖ * (η * ‖g‖)) := by
    rw [← h3, h4]
    have : η * ‖f + g‖ ^ 2 + η * ‖f - g‖ ^ 2 = 4 * (‖g‖ * (η * ‖g‖)) := by
      rw [← mul_add, h5, h2]; ring
    linarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h8 (by norm_num)) h1

/-- Compact symmetric operators `T_η` with `|⟨g,T_η g⟩ - ⟨g,T_η' g⟩| ≤ (η+η')‖g‖²` have a compact
limit. -/
theorem exists_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : ℝ → (E →L[ℝ] E) → Prop} (h1 : ∀ η, 0 < η → ∃ T, P η T ∧ IsCompactOperator T ∧
      ∀ f g : E, ⟪f, T g⟫_ℝ = ⟪g, T f⟫_ℝ)
    (h2 : ∀ η η' T T', P η T → P η' T' → ∀ g, |⟪g, T g⟫_ℝ - ⟪g, T' g⟫_ℝ| ≤ (η + η') * ‖g‖ ^ 2) :
    ∃ KK : E →L[ℝ] E, IsCompactOperator KK ∧ ∀ e, 0 < e → ∃ η T, η ≤ e ∧ P η T ∧
      ∀ g, |⟪g, T g⟫_ℝ - ⟪g, KK g⟫_ℝ| ≤ e * ‖g‖ ^ 2 := by
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose T hP hT hS using fun n : ℕ => h1 _ (hη n)
  have key : ∀ i j, ‖T i - T j‖ ≤ 1 / (i + 1) + 1 / (j + 1) := fun i j => by
    refine opNorm_le_of_form (fun f g => ?_) (add_pos (hη i) (hη j)).le fun g => ?_
    · rw [sub_apply, sub_apply, inner_sub_right, inner_sub_right, hS i, hS j]
    · rw [sub_apply, inner_sub_right]
      exact h2 _ _ _ _ (hP i) (hP j) g
  have hc : CauchySeq T := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) (fun i j n hi hj => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    rw [dist_eq_norm]
    have e1 : 1 / ((i : ℝ) + 1) ≤ 1 / (n + 1) := by gcongr
    have e2 : 1 / ((j : ℝ) + 1) ≤ 1 / (n + 1) := by gcongr
    linarith [key i j]
  obtain ⟨KK, hKK⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨KK, isCompactOperator_of_tendsto hKK (.of_forall hT), fun e he => ?_⟩
  have e1 := (tendsto_iff_norm_sub_tendsto_zero.1 hKK).eventually (gt_mem_nhds he)
  have e2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)
  obtain ⟨n, h3, h4⟩ := (e1.and e2).exists
  refine ⟨_, T n, h4.le, hP n, fun g => ?_⟩
  rw [← inner_sub_right, ← sub_apply]
  calc |⟪g, (T n - KK) g⟫_ℝ| ≤ ‖g‖ * ‖(T n - KK) g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * (e * ‖g‖) := by gcongr; exact (T n - KK).le_of_opNorm_le h3.le g
    _ = _ := by ring

variable {d : ℕ} {R : ℝ} {V₁ v₀ K t₀ : ℝ} {W m : Pos d → ℝ} {B₁ B : ℕ → ℝ} {χ : 𝓢(Pos d, ℂ)}
  {κ : ℝ → ℝ}

/-- For every `η` there is a compact operator whose form is, for each `V` and for small `h`, up to
`η ‖g‖²` the form with the kernel `h^{d-1}|q(H/h)(x,y)|²`. -/
theorem Setup.approx (hd : 2 ≤ d) {C₀ : Cut d V₁} (S : Setup V₁ v₀ K t₀ W C₀.m B₁ B χ κ) {s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) (hs : t₀ < s) {q : ℝ → ℝ} (hq : Band q)
    (hqR : Rapid q) (hq0 : ∀ t, t₀ ≤ |t| → hatR q t = 0) {η : ℝ} (hη : 0 < η) :
    ∃ T : LR d R →L[ℝ] LR d R, (∀ (V : Pos d → ℝ) (b : ℕ → ℝ), CbB 1 b V → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ g : LR d R, |frm R (ker2 h C₀.m (fun x => W x + h * V x) χ q) g - ⟪g, T g⟫_ℝ| ≤
          η * ‖g‖ ^ 2) ∧ IsCompactOperator T ∧ ∀ f g : LR d R, ⟪f, T g⟫_ℝ = ⟪g, T f⟫_ℝ := by
  obtain ⟨τ, hτ, f, hf, hfh, h1⟩ := S.short (R := R) (by omega) hq hqR (half_pos hη)
  obtain ⟨T, hT, hTs, h2⟩ := S.long hd hL hs hq hq0 hτ.1 (F := fun s => q s - f s) (hq.sub hf)
    fun t => by rw [hatR_sub hq.integrable hf.integrable, hfh]; ring
  refine ⟨T, fun V b hV => ?_, hT, hTs⟩
  obtain ⟨h₀, hh₀, h3⟩ := h1 b
  filter_upwards [h2 V b hV _ (half_pos hη), Ioc_mem_nhdsGT hh₀] with h h4 h5 g
  have e1 := h3 V hV h h5.1 h5.2 g
  have e2 := h4 g
  have e3 := abs_sub_le (frm R (ker2 h C₀.m (fun x => W x + h * V x) χ q) g)
    (frm R (ker2 h C₀.m (fun x => W x + h * V x) χ fun s => q s - f s) g) ⟪g, T g⟫_ℝ
  linarith

/-- The limit operator. -/
theorem Setup.limit (hd : 2 ≤ d) {C₀ : Cut d V₁} (S : Setup V₁ v₀ K t₀ W C₀.m B₁ B χ κ) {s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) (hs : t₀ < s) {q : ℝ → ℝ} (hq : Band q)
    (hqR : Rapid q) (hq0 : ∀ t, t₀ ≤ |t| → hatR q t = 0) :
    ∃ KK : LR d R →L[ℝ] LR d R, IsCompactOperator KK ∧ ∀ e : ℝ, 0 < e →
      ∀ (V : Pos d → ℝ) (b : ℕ → ℝ), CbB 1 b V → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ g : LR d R,
        |frm R (ker2 h C₀.m (fun x => W x + h * V x) χ q) g - ⟪g, KK g⟫_ℝ| ≤ e * ‖g‖ ^ 2 := by
  obtain ⟨KK, hKK, h1⟩ := exists_limit (E := LR d R)
    (fun η hη => S.approx (R := R) hd hL hs hq hqR hq0 hη) fun η η' T T' h1 h2 g => by
      have h0 : CbB 1 (fun n => if n = 0 then |(0 : ℝ)| else 0) fun _ : Pos d => (0 : ℝ) :=
        .const 1 0
      obtain ⟨h, h3, h4⟩ := ((h1 _ _ h0).and (h2 _ _ h0)).exists
      have e1 := h3 g
      have e2 := h4 g
      rw [abs_sub_comm] at e1
      have e3 := abs_sub_le ⟪g, T g⟫_ℝ
        (frm R (ker2 h C₀.m (fun x => W x + h * (fun _ => (0 : ℝ)) x) χ q) g) ⟪g, T' g⟫_ℝ
      linarith
  refine ⟨KK, hKK, fun e he V b hV => ?_⟩
  obtain ⟨η, T, hη, h2, h3⟩ := h1 (e / 2) (half_pos he)
  filter_upwards [h2 V b hV] with h h4 g
  have e1 := h4 g
  have e2 := h3 g
  have e3 := abs_sub_le (frm R (ker2 h C₀.m (fun x => W x + h * V x) χ q) g) ⟪g, T g⟫_ℝ ⟪g, KK g⟫_ℝ
  have e4 : η * ‖g‖ ^ 2 ≤ e / 2 * ‖g‖ ^ 2 := by gcongr
  linarith

end Limit

/-! ## 5. Uniformity in the potential, and the end of the proof -/

section Final

variable {d : ℕ} {R : ℝ}

/-- Functions in `C_c^∞` have bounded derivatives. -/
theorem exists_cbB_test {ψ : Pos d → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : tsupport ψ ⊆ Metric.ball 0 R) :
    ∃ b : ℕ → ℝ, CbB 1 b ψ := by
  have hc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Pos d) R)
    ((subset_tsupport ψ).trans (h2.trans Metric.ball_subset_closedBall))
  have h3 : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n ψ x‖ ≤ C := fun n =>
    (hc.iteratedFDeriv n).exists_bound_of_continuous
      (h1.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using h3
  exact ⟨C, h1, fun n x => by rw [one_pow, one_mul]; exact hC n x⟩

theorem cbB_sum {ι : Type*} (s : Finset ι) {F : ι → Pos d → ℝ} {b : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, CbB 1 (b i) (F i)) :
    CbB 1 (fun n => ∑ i ∈ s, b i n) fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine (CbB.const (d := d) 1 0).mono fun n => ?_
    split_ifs <;> simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add zero_le_one
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The potentials `∑ c_i ψ_i` with `|c_i| ≤ A₁` are in a bounded set, and depend on `c` in a
Lipschitz continuous way. -/
theorem exists_cbB_comb {n : ℕ} {ψ : Fin n → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) :
    ∃ (b : ℕ → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ c : Fin n → ℝ, (∀ i, |c i| ≤ A₁) →
      CbB 1 b fun x => ∑ i, c i * ψ i x) ∧ ∀ (c c' : Fin n → ℝ) (δ : ℝ), (∀ i, |c i - c' i| ≤ δ) →
        ∀ x, |∑ i, c i * ψ i x - ∑ i, c' i * ψ i x| ≤ δ * L := by
  choose b hb using fun i => exists_cbB_test (hψ.1 i) (hψ.2 i)
  refine ⟨fun k => ∑ i, A₁ * b i k, ∑ i, b i 0,
    Finset.sum_nonneg fun i _ => (hb i).nonneg zero_le_one 0, fun c hc => ?_,
    fun c c' δ hc x => ?_⟩
  · exact cbB_sum Finset.univ fun i _ => ((hb i).const_mul (c i)).mono fun k =>
      mul_le_mul_of_nonneg_right (hc i) ((hb i).nonneg zero_le_one k)
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (hc i) ((hb i).abs_le x) (abs_nonneg _) ((abs_nonneg _).trans (hc i))

/-- A finite net in the box `|c_i| ≤ A₁`. -/
theorem exists_net_box (n : ℕ) (A₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ s : Set (Fin n → ℝ), s.Finite ∧
    (∀ c ∈ s, ∀ i, |c i| ≤ A₁) ∧ ∀ c : Fin n → ℝ, (∀ i, |c i| ≤ A₁) → ∃ c' ∈ s,
      ∀ i, |c i - c' i| ≤ δ := by
  have hK : IsCompact (univ.pi fun _ : Fin n => Icc (-A₁) A₁) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨s, hs, hsf, hsc⟩ := hK.finite_cover_balls hδ
  refine ⟨s, hsf, fun c hc i => abs_le.2 (hs hc i trivial), fun c hc => ?_⟩
  obtain ⟨c', hc', h1⟩ := mem_iUnion₂.1 (hsc (fun i _ => abs_le.1 (hc i)))
  refine ⟨c', hc', fun i => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist c c' i).trans (Metric.mem_ball.1 h1).le

end Final

end NextOrder.OneTheorem.Upper.C6

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

open C6 in
/-- **Lemma 9.** The quadratic form with the kernel `h^{d-1}|Q²(H_V/h)(x,y)|²` on `B_R × B_R`
converges to the one of a compact operator `KK`, uniformly in `V` in a ball of a finite-dimensional
space.  `t₁` depends on `W` and `R`; `KK` depends on `W, R, C₀, χ, Q` and *not on `ψ`, `A₁`*. -/
theorem kernel_limit (hd : 2 ≤ d) {V₁ v₀ : ℝ} (hv : 0 < v₀) (C₀ : Cut d V₁) {W : Pos d → ℝ}
    {B₁ : ℕ → ℝ} (hW : CbB 1 B₁ W) (hW1 : ∀ x, 3 * v₀ ≤ W x ∧ W x ≤ V₁) (R : ℝ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ (K t₀ : ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) (B : ℕ → ℝ), t₀ ≤ t₁ →
    V₁ + 3 ≤ K ^ 2 → (∀ n, B₁ n ≤ B n) → B₁ 1 + 1 ≤ B 1 → LFrame B K v₀ t₀ C₀.m χ κ →
    ∀ Q : ℝ → ℝ, Band Q → Rapid Q → (∀ t, t₀ / 2 ≤ |t| → hatR Q t = 0) →
    ∃ KK : LR d R →L[ℝ] LR d R, IsCompactOperator KK ∧
    ∀ (n : ℕ) (ψ : Fin n → Pos d → ℝ) (A₁ e' : ℝ), Test R ψ → 0 < e' → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ c : Fin n → ℝ, (∀ i, |c i| ≤ A₁) → ∀ g : LR d R,
      |(∫ x in BR d R, ∫ y in BR d R, g x * g y * (h ^ (d - 1) *
        ‖wker h C₀.m (fun z => W z + h * ∑ i, c i * ψ i z) χ (fun s => Q s ^ 2) x y‖ ^ 2)) -
          ⟪g, KK g⟫_ℝ| ≤ e' * ‖g‖ ^ 2 := by
  have hWp : IsPotential W := ⟨hW.smooth, fun x => by linarith [(hW1 x).1], V₁, fun x => (hW1 x).2⟩
  obtain ⟨s, hs, hlg⟩ := exists_isLog hWp R
  obtain ⟨lg, hL⟩ := hlg s ⟨hs.1, le_rfl⟩
  have hs0 : 0 < s := hs.1
  refine ⟨s / 2, half_pos hs0, fun K t₀ χ κ B ht hK hB hB1 hF Q hQ hQR hQ0 => ?_⟩
  have S : Setup V₁ v₀ K t₀ W C₀.m B₁ B χ κ :=
    ⟨hv, hW, fun x => (hW1 x).1, fun x => (hW1 x).2, hK, hB, hB1, hF⟩
  obtain ⟨KK, hKK, h1⟩ := S.limit hd hL (by linarith) (band_sq hQ hQR hQ0) (rapid_sq hQR)
    fun t => hatR_sq_eq_zero hQ hQ0
  refine ⟨KK, hKK, fun n ψ A₁ e' hψ he => ?_⟩
  obtain ⟨A, hA0, h2⟩ := S.equi (R := R) (by omega) hQ hQR
  obtain ⟨b, L, hL0, h3, h4⟩ := exists_cbB_comb hψ A₁
  obtain ⟨h₀, hh₀, h5⟩ := h2 b
  set δ := e' / (2 * (A + 1) * (L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN, hNA, hNc⟩ := exists_net_box n A₁ hδ0
  have h6 : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ c ∈ N, ∀ g : LR d R,
      |frm R (ker2 h C₀.m (fun z => W z + h * ∑ i, c i * ψ i z) χ fun s => Q s ^ 2) g -
        ⟪g, KK g⟫_ℝ| ≤ e' / 2 * ‖g‖ ^ 2 :=
    (eventually_all_finite hN).2 fun c hc => h1 _ (half_pos he) _ b (h3 c (hNA c hc))
  filter_upwards [h6, Ioc_mem_nhdsGT hh₀] with h h7 h8 c hc g
  obtain ⟨c', hc', h9⟩ := hNc c hc
  have e1 := h5 _ _ (h3 c hc) (h3 c' (hNA c' hc')) (δ * (L + 1)) (by positivity)
    (fun x => (h4 c c' δ h9 x).trans (by gcongr; linarith)) h h8.1 h8.2 g
  have e2 := h7 c' hc' g
  have e3 : A * (δ * (L + 1)) ≤ e' / 2 := by
    calc A * (δ * (L + 1)) ≤ (A + 1) * (δ * (L + 1)) := by gcongr; linarith
      _ = e' / 2 := by rw [hδ]; field_simp
  have e4 : A * (δ * (L + 1)) * ‖g‖ ^ 2 ≤ e' / 2 * ‖g‖ ^ 2 := by gcongr
  have e5 := abs_sub_le
    (frm R (ker2 h C₀.m (fun z => W z + h * ∑ i, c i * ψ i z) χ fun s => Q s ^ 2) g)
    (frm R (ker2 h C₀.m (fun z => W z + h * ∑ i, c' i * ψ i z) χ fun s => Q s ^ 2) g) ⟪g, KK g⟫_ℝ
  change |frm R (ker2 h C₀.m (fun z => W z + h * ∑ i, c i * ψ i z) χ fun s => Q s ^ 2) g -
    ⟪g, KK g⟫_ℝ| ≤ _
  linarith

end NextOrder.OneTheorem.Upper

/-
Kinetic energy at prescribed density: the response of the projection to a potential.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Expansion
public import Kinetic.Core.Symmetrise
public import Kinetic.Upper.Projection

/-!
# Response and freezing (`notes/proof/UPPER.md`, Propositions U4 and U5)

This is Corollary 9' of `notes/proof/LOWER.md` for `s = 0`, in the form in which the upper bound
uses it.  `I_x(h)` is `avgW h x`, `Q(φ)` is `wNorm (checkLp φ)`, `F_φ(u)(x)` is `respF n φ u x`.

* `kerL n φ` is `ℓ_φ(z) = 2 ∫₀^∞ Re k_t(z) dt/t`: `measurable_kerL`, `kerL_neg`, `abs_kerL_le`,
  `integrable_kerL`, `integrable_norm_mul_kerL` (U4 (a)).
* `abs_respF_sub_le` (U4 (b)): the linear response with a remainder that is Lipschitz.  It holds
  for every `x`.
* `enorm_integral_freeze_le` (U5): `∫ f (F_φ(u) - ∫ φ² 1_{h < u(x)}) dx` is bounded by the gradient
  constants of `f` and `u`.  The constant is `constU5 d`.  `respM n φ u t x` is
  `⟨φ^x, (U_u(t) - U_{u(x)}(t)) φ^x⟩`, and `enorm_integral_mul_respM_le` is the bound for one time.

All constants depend on `d` only.  The vector `n` is any unit vector.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

variable {d : ℕ}

/-! ## Three integrals in time -/

/-- `∫₀^∞ dt/(1+t²)² = π/4`, with integrability. -/
theorem integral_time_zero : IntegrableOn (fun t : ℝ => ((1 + t ^ 2) ^ 2)⁻¹) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ 2)⁻¹ = π / 4 := by
  have h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => (t / (1 + t ^ 2) + Real.arctan t) / 2)
      (((1 + t ^ 2) ^ 2)⁻¹) t := fun t _ => by
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    refine ((((hasDerivAt_id t).div h2 h0.ne').add (Real.hasDerivAt_arctan t)).div_const
      2).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have h3 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ((1 + t ^ 2) ^ 2)⁻¹ := fun t _ => by positivity
  have h4 : Tendsto (fun t : ℝ => (t / (1 + t ^ 2) + Real.arctan t) / 2) atTop
      (𝓝 ((0 + π / 2) / 2)) := by
    refine (Tendsto.add ?_ (tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atTop)).div_const 2
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht => by positivity)
      ((eventually_gt_atTop 0).mono fun t ht => ?_) tendsto_inv_atTop_zero
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]
    nlinarith
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h1 h3 h4, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 h3 h4]
  simp
  ring

/-- `∫₀^∞ t dt/(1+t²)² = 1/2`, with integrability. -/
theorem integral_time_one : IntegrableOn (fun t : ℝ => t * ((1 + t ^ 2) ^ 2)⁻¹) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t * ((1 + t ^ 2) ^ 2)⁻¹ = 1 / 2 := by
  have h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 + t ^ 2)⁻¹ / 2)
      (t * ((1 + t ^ 2) ^ 2)⁻¹) t := fun t _ => by
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    refine ((h2.inv h0.ne').neg.div_const 2).congr_deriv ?_
    field_simp
  have h3 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * ((1 + t ^ 2) ^ 2)⁻¹ := fun t (ht : 0 < t) => by positivity
  have h4 : Tendsto (fun t : ℝ => -(1 + t ^ 2)⁻¹ / 2) atTop (𝓝 (-0 / 2)) := by
    refine (tendsto_inv_atTop_zero.comp ?_).neg.div_const 2
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h1 h3 h4, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 h3 h4]
  norm_num

/-! ## The kernel `ℓ_φ`: U4 (a) -/

/-- `ℓ_φ(z) = 2 ∫₀^∞ Re k_t(z) dt/t`, with the first-order kernel `k_t = waveKer Λ n φ t`. -/
def kerL (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (z : Pos d) : ℝ :=
  2 * ∫ t in Ioi (0 : ℝ), (waveKer (fermiLam d) n φ t z).re / t

theorem kerL_neg (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (z : Pos d) : kerL n φ (-z) = kerL n φ z := by
  simp only [kerL, waveKer_neg]

theorem measurable_kerL (n : Pos d) (φ : 𝓢(Pos d, ℂ)) : Measurable (kerL n φ) := by
  have h : Measurable fun p : Pos d × ℝ => (waveKer (fermiLam d) n φ p.2 p.1).re / p.2 := by
    refine Measurable.div (Complex.measurable_re.comp ?_) measurable_snd
    exact ((continuous_waveKer (fermiLam d) n φ).comp
      (continuous_snd.prodMk continuous_fst)).measurable
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
    |>.const_mul 2

section

variable {n : Pos d} {φ : 𝓢(Pos d, ℂ)}

theorem abs_waveKer_div_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) {t : ℝ}
    (ht : 0 < t) (z : Pos d) : ‖(waveKer (fermiLam d) n φ t z).re / t‖ ≤
      constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) z * ((1 + t ^ 2) ^ 2)⁻¹ := by
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
  refine (Complex.abs_re_le_norm _).trans ((norm_waveKer_le hn hφ ht.le z).trans (le_of_eq ?_))
  ring

/-- `|k_t(z)|/t ≤ C₈ Q(φ)² (1+t²)^{-2} W(z)`: the integral in `kerL` converges absolutely. -/
theorem integrableOn_waveKer_div (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (z : Pos d) : IntegrableOn (fun t : ℝ => (waveKer (fermiLam d) n φ t z).re / t) (Ioi 0) := by
  have hm : Measurable fun t : ℝ => (waveKer (fermiLam d) n φ t z).re / t :=
    (Complex.measurable_re.comp ((continuous_waveKer (fermiLam d) n φ).comp
      (continuous_id.prodMk continuous_const)).measurable).div measurable_id
  refine (integral_time_zero.1.const_mul
    (constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) z)).mono' hm.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (.of_forall fun t ht => abs_waveKer_div_le hn hφ ht z)

/-- **U4 (a)**: `|ℓ_φ| ≤ (π/2) C₈ Q(φ)² W`. -/
theorem abs_kerL_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) (z : Pos d) :
    |kerL n φ z| ≤ π / 2 * constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) z := by
  have h := norm_integral_le_of_norm_le (integral_time_zero.1.const_mul
    (constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) z))
      ((ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun t ht => abs_waveKer_div_le hn hφ ht z))
  rw [integral_const_mul, integral_time_zero.2, Real.norm_eq_abs] at h
  rw [kerL, abs_mul, abs_two]
  linarith

theorem integrable_kerL (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) :
    Integrable (kerL n φ) :=
  ((integrable_vecW d).const_mul _).mono' (measurable_kerL n φ).aestronglyMeasurable
    (.of_forall fun z => abs_kerL_le hn hφ z)

/-- `|z| ℓ_φ(z)` is integrable, because `|z| ≤ 1 + |z|²`. -/
theorem integrable_norm_mul_kerL (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) :
    Integrable fun z => ‖z‖ * |kerL n φ z| := by
  have h := ((integrable_vecW d).add (integrable_norm_sq_mul_vecW d)).const_mul
    (π / 2 * constC8 d * wNorm (checkLp φ) ^ 2)
  refine h.mono' (measurable_norm.mul
    (continuous_abs.measurable.comp (measurable_kerL n φ))).aestronglyMeasurable
    (.of_forall fun z => ?_)
  have h1 := abs_kerL_le hn hφ z
  have h2 := (vecW_pos (expM d) z).le
  have h3 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have h4 := constC8_nonneg d
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ * |kerL n φ z| ≤ (1 + ‖z‖ ^ 2) *
        (π / 2 * constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) z) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

/-! ## Linear response: U4 (b) -/

variable {u u' : Pos d → ℝ}

theorem norm_im_div_le_of_le {z : ℂ} {t B : ℝ} (ht : 0 < t) (h : ‖z‖ ≤ B) : ‖z.im / t‖ ≤ B / t := by
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
  gcongr
  exact (Complex.abs_im_le_norm _).trans h

/-- `I_x(h) ≤ C W₀` if `|h| ≤ C`. -/
theorem avgW_le_mul_constW0 {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (x : Pos d) : avgW h x ≤ C * constW0 d := by
  rw [avgW, constW0, ← integral_const_mul]
  refine integral_mono (integrable_avgW hh hC x) ((integrable_vecW d).const_mul C) fun z => ?_
  have := (vecW_pos (expM d) z).le
  simp only
  rw [mul_comm]
  gcongr
  exact hC _

/-- `|∫ k_t(z) h(x+z) dz| ≤ C₈ Q(φ)² t (1+t²)^{-2} I_x(h)`. -/
theorem norm_firstOrder_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (x : Pos d) : ‖∫ z, waveKer (fermiLam d) n φ t z * (h (x + z) : ℂ)‖ ≤
      constC8 d * wNorm (checkLp φ) ^ 2 * (t * ((1 + t ^ 2) ^ 2)⁻¹) * avgW h x := by
  rw [avgW, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_avgW hh hC x).const_mul _)
    (.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  exact norm_waveKer_le hn hφ ht z

/-- The bound that makes the time integral of U4 converge; from `expansion` with `s = 0` and
`norm_waveKer_le`. -/
theorem norm_inner_evol_sub_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hu' : Measurable u') (hub : ∀ x, |u x| ≤ potB d)
    (hub' : ∀ x, |u' x| ≤ potB d) {t : ℝ} (ht : 0 ≤ t) (x : Pos d) :
    ‖⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
        evol (patchD (fermiLam d) n u') t) (shift x (checkLp φ))⟫_ℂ‖ ≤
      wNorm (checkLp φ) ^ 2 * (2 * π * constC8 d * (t * ((1 + t ^ 2) ^ 2)⁻¹) +
        2 * potB d * constW0 d * constC9 d * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹)) *
          avgW (fun y => u y - u' y) x := by
  have hC : ∀ y, |u y - u' y| ≤ potB d + potB d := fun y =>
    (abs_sub _ _).trans (add_le_add (hub y) (hub' y))
  have hC8 := constC8_nonneg d
  have hC9 := constC9_nonneg d
  have h0 : |(0 : ℝ)| ≤ potB d := by simpa using (potB_pos d).le
  have h1 := expansion hn hφ hu hu' hub hub' h0 ht x
  have h2 := norm_firstOrder_le hn hφ (h := fun y => u y - u' y) (hu.sub hu') hC ht x
  simp only [sub_zero, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at h1
  have h3 := avgW_le_mul_constW0 hu hub x
  have h4 := avgW_le_mul_constW0 hu' hub' x
  have h5 := avgW_nonneg (fun y => u y - u' y) x
  set I := avgW (fun y => u y - u' y) x
  set L := ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u' (x + z) : ℝ) : ℂ)
  have h6 : ‖2 * (π : ℂ) * Complex.I * L‖ = 2 * π * ‖L‖ := by
    simp [abs_of_pos Real.pi_pos]
  refine (norm_le_norm_sub_add _ (2 * (π : ℂ) * Complex.I * L)).trans ?_
  rw [h6]
  have h7 : 2 * π * ‖L‖ ≤ 2 * π * (constC8 d * wNorm (checkLp φ) ^ 2 *
      (t * ((1 + t ^ 2) ^ 2)⁻¹) * I) := by gcongr
  have h8 : constC9 d * wNorm (checkLp φ) ^ 2 * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) *
      ((avgW u x + avgW u' x) * I) ≤ constC9 d * wNorm (checkLp φ) ^ 2 *
        (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) * ((potB d * constW0 d + potB d * constW0 d) * I) := by
    gcongr
  refine (add_le_add (h1.trans h8) h7).trans (le_of_eq ?_)
  ring

theorem integrableOn_im_inner_evol_sub (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hu' : Measurable u') (hub : ∀ x, |u x| ≤ potB d)
    (hub' : ∀ x, |u' x| ≤ potB d) (x : Pos d) :
    IntegrableOn (fun t : ℝ => (⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
      evol (patchD (fermiLam d) n u') t) (shift x (checkLp φ))⟫_ℂ).im / t) (Ioi 0) := by
  set I := avgW (fun y => u y - u' y) x with hI
  have hc : Continuous fun t : ℝ => ⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
      evol (patchD (fermiLam d) n u') t) (shift x (checkLp φ))⟫_ℂ := by fun_prop
  refine ((((integral_time_zero.1.const_mul (2 * π * constC8 d)).add (integral_time_one.1.const_mul
    (2 * potB d * constW0 d * constC9 d))).const_mul (wNorm (checkLp φ) ^ 2)).mul_const I).mono'
      ((Complex.measurable_im.comp hc.measurable).div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  refine (norm_im_div_le_of_le ht0 (norm_inner_evol_sub_le hn hφ hu hu' hub hub' ht0.le x)).trans
    (le_of_eq ?_)
  simp only [Pi.add_apply, ← hI]
  field_simp

/-- Fubini in `(t, z)` for the first-order term. -/
theorem integral_kerL_mul (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    {h : Pos d → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (x : Pos d) :
    IntegrableOn (fun t : ℝ => 2 * π *
      (∫ z, waveKer (fermiLam d) n φ t z * (h (x + z) : ℂ)).re / t) (Ioi 0) ∧
    ∫ z, kerL n φ z * h (x + z) = 1 / π * ∫ t in Ioi (0 : ℝ), 2 * π *
      (∫ z, waveKer (fermiLam d) n φ t z * (h (x + z) : ℂ)).re / t := by
  set F : ℝ → Pos d → ℝ := fun t z => (waveKer (fermiLam d) n φ t z).re / t * h (x + z) with hF
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hC8 := constC8_nonneg d
  have hhx : Measurable fun z => h (x + z) := hh.comp (measurable_const_add x)
  have hFm : Measurable (Function.uncurry F) :=
    ((Complex.measurable_re.comp (continuous_waveKer (fermiLam d) n φ).measurable).div
      measurable_fst).mul (hhx.comp measurable_snd)
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integral_time_zero.1.mul_prod ((integrable_vecW d).const_mul
      (constC8 d * wNorm (checkLp φ) ^ 2 * C))).mono' hFm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))))] with p hp
    simp only [Function.uncurry, hF]
    rw [norm_mul, Real.norm_eq_abs (h _)]
    have h2 := (vecW_pos (expM d) p.2).le
    calc _ ≤ constC8 d * wNorm (checkLp φ) ^ 2 * vecW (expM d) p.2 * ((1 + p.1 ^ 2) ^ 2)⁻¹ * C := by
          gcongr
          · exact abs_waveKer_div_le hn hφ hp p.2
          · exact hC _
      _ = _ := by ring
  have e : ∀ t ∈ Ioi (0 : ℝ), 2 * π * (∫ z, waveKer (fermiLam d) n φ t z * (h (x + z) : ℂ)).re / t =
      2 * π * ∫ z, F t z := fun t ht => by
    have hi : Integrable fun z => waveKer (fermiLam d) n φ t z * (h (x + z) : ℂ) :=
      (integrable_waveKer hn hφ (le_of_lt ht)).mul_bdd (c := C)
        (Complex.measurable_ofReal.comp hhx).aestronglyMeasurable (.of_forall fun z => by
          simpa using hC (x + z))
    rw [← RCLike.re_eq_complex_re, ← integral_re hi, mul_div_assoc, ← integral_div]
    congr 1
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hF, RCLike.re_eq_complex_re, Complex.re_mul_ofReal]
    ring
  constructor
  · exact (hFi.integral_prod_left.const_mul (2 * π)).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (e t ht).symm))
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_integral_swap hFi,
      ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hF, kerL]
    rw [integral_mul_const]
    have := Real.pi_pos.ne'
    field_simp

/-- **Proposition U4 (b), linear response.**  For measurable `u`, `u'` with values in `[-b, b]` and
every `x`
`|F_φ(u)(x) - F_φ(u')(x) - ∫ ℓ_φ(z) (u - u')(x+z) dz| ≤ C₉/(2π) Q(φ)² (I_x(u)+I_x(u')) I_x(u-u')`.

Proof: `re_inner_negProj_sub` with `integrableOn_im_inner_evol_sub`; then `expansion` with `s = 0`
in the integrand, divided by `t`; `integral_time_one` for the remainder; Fubini in `(t, z)` for the
first-order term, by `norm_waveKer_le`, `integral_time_zero` and the bound of `u - u'`. -/
theorem abs_respF_sub_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hu' : Measurable u') (hub : ∀ x, |u x| ≤ potB d)
    (hub' : ∀ x, |u' x| ≤ potB d) (x : Pos d) :
    |respF n φ u x - respF n φ u' x - ∫ z, kerL n φ z * (u (x + z) - u' (x + z))| ≤
      constC9 d / (2 * π) * wNorm (checkLp φ) ^ 2 *
        ((avgW u x + avgW u' x) * avgW (fun y => u y - u' y) x) := by
  have hC : ∀ y, |u y - u' y| ≤ potB d + potB d := fun y =>
    (abs_sub _ _).trans (add_le_add (hub y) (hub' y))
  have hC9 := constC9_nonneg d
  have h0 : |(0 : ℝ)| ≤ potB d := by simpa using (potB_pos d).le
  set I := (avgW u x + avgW u' x) * avgW (fun y => u y - u' y) x with hI
  set M : ℝ → ℂ := fun t => ⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
      evol (patchD (fermiLam d) n u') t) (shift x (checkLp φ))⟫_ℂ with hM
  have hMi : IntegrableOn (fun t => (M t).im / t) (Ioi 0) :=
    integrableOn_im_inner_evol_sub hn hφ hu hu' hub hub' x
  obtain ⟨hLi, hL⟩ := integral_kerL_mul hn hφ (hu.sub hu') hC x
  simp only [Pi.sub_apply] at hLi hL
  have h1 : respF n φ u x - respF n φ u' x = 1 / π * ∫ t in Ioi (0 : ℝ), (M t).im / t :=
    re_inner_negProj_sub (isSelfAdjoint_patchD _ n u) (isSelfAdjoint_patchD _ n u') _ hMi
  rw [h1, hL, ← mul_sub, ← integral_sub hMi hLi, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  have h2 := norm_integral_le_of_norm_le (integral_time_one.1.const_mul
    (constC9 d * wNorm (checkLp φ) ^ 2 * I)) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t => (M t).im / t - 2 * π * (∫ z, waveKer (fermiLam d) n φ t z *
      ((u (x + z) - u' (x + z) : ℝ) : ℂ)).re / t)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => by
      have ht0 : 0 < t := ht
      have h3 := expansion hn hφ hu hu' hub hub' h0 ht0.le x
      simp only [sub_zero, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at h3
      have h4 := norm_im_div_le_of_le ht0 h3
      have e : ∀ L : ℂ, (M t - 2 * (π : ℂ) * Complex.I * L).im = (M t).im - 2 * π * L.re :=
        fun L => by simp
      rw [e, sub_div] at h4
      refine h4.trans (le_of_eq ?_)
      rw [hI]
      field_simp))
  rw [integral_const_mul, integral_time_one.2, Real.norm_eq_abs] at h2
  calc _ ≤ 1 / π * (constC9 d * wNorm (checkLp φ) ^ 2 * I * (1 / 2)) := by gcongr
    _ = _ := by ring

/-! ## Freezing: U5 -/

/-- `C_{U5} = C₈ W₂ (π/8 + π) + C₉ W₀ W₂/(2π)`. -/
def constU5 (d : ℕ) : ℝ :=
  constC8 d * constW2 d * (π / 8 + π) + constC9 d * constW0 d * constW2 d / (2 * π)

theorem constU5_nonneg (d : ℕ) : 0 ≤ constU5 d := by
  have h1 := constC8_nonneg d
  have h2 := constC9_nonneg d
  have h3 := constW0_nonneg d
  have h4 := constW2_nonneg d
  unfold constU5
  positivity

theorem integrable_norm_sq_schwartz (φ : 𝓢(Pos d, ℂ)) : Integrable fun ξ => ‖φ ξ‖ ^ 2 := by
  simpa using (φ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero

/-- The frozen function `x ↦ ∫ φ² 1_{h < u(x)}` is measurable. -/
theorem measurable_frozen (φ : 𝓢(Pos d, ℂ)) (hu : Measurable u) :
    Measurable fun x => ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2 := by
  have hi : Integrable fun ξ => ‖φ ξ‖ ^ 2 := integrable_norm_sq_schwartz φ
  have h : Monotone fun s : ℝ => ∫ ξ in {ξ | levelH d ξ < s}, ‖φ ξ‖ ^ 2 := fun s s' hs =>
    setIntegral_mono_set hi.integrableOn (.of_forall fun ξ => sq_nonneg _)
      (ae_of_all _ fun ξ (hξ : levelH d ξ < s) => hξ.trans_le hs)
  exact h.measurable.comp hu

/-- The bracket of U5 is bounded, so its product with `f ∈ L¹` is integrable. -/
theorem integrable_mul_freeze (φ : 𝓢(Pos d, ℂ)) (n : Pos d) (hu : Measurable u) {f : Pos d → ℝ}
    (hf : Integrable f) : Integrable fun x =>
      f x * (respF n φ u x - ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2) := by
  have hi : Integrable fun ξ => ‖φ ξ‖ ^ 2 := integrable_norm_sq_schwartz φ
  refine hf.mul_bdd (c := ‖checkLp φ‖ ^ 2) ((continuous_respF n φ u).measurable.sub
    (measurable_frozen φ hu)).aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 := respF_nonneg n φ u x
  have h2 := respF_le n φ u x
  have h3 : 0 ≤ ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2 ≤ ‖checkLp φ‖ ^ 2 := by
    rw [norm_checkLp_sq]
    exact setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- `M_t(x) = ⟨φ^x, (U_u(t) - U_{u(x)}(t)) φ^x⟩`. -/
def respM (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (t : ℝ) (x : Pos d) : ℂ :=
  ⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
    evol (patchD (fermiLam d) n fun _ => u x) t) (shift x (checkLp φ))⟫_ℂ

/-- `M_t(x)` is measurable in `(t, x)`, although the operator `D_{u(x)}` depends on `x`. -/
theorem measurable_respM (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u) :
    Measurable (Function.uncurry (respM n φ u)) := by
  have hs : Continuous fun p : ℝ × Pos d => shift p.2 (checkLp φ) :=
    (continuous_shift (checkLp φ)).comp continuous_snd
  have h1 : ∀ v : Pos d → ℝ, Continuous fun p : ℝ × Pos d => ⟪shift p.2 (checkLp φ),
      evol (patchD (fermiLam d) n v) p.1 (shift p.2 (checkLp φ))⟫_ℂ := fun v => by fun_prop
  have he : Continuous fun s : ℝ => (Real.fourierChar s : ℂ) := by
    have := Real.continuous_fourierChar
    fun_prop
  have h3 : Function.uncurry (respM n φ u) = fun p => ⟪shift p.2 (checkLp φ),
      evol (patchD (fermiLam d) n u) p.1 (shift p.2 (checkLp φ))⟫_ℂ -
        (Real.fourierChar (p.1 * u p.2) : ℂ) * ⟪shift p.2 (checkLp φ),
          evol (patchD (fermiLam d) n fun _ => 0) p.1 (shift p.2 (checkLp φ))⟫_ℂ := by
    funext p
    rw [Function.uncurry, respM, _root_.sub_apply, inner_sub_right,
      evol_patchD_const_eq_smul (hφ.fourier_shift_eq_zero p.2), inner_smul_right]
  rw [h3]
  exact (h1 u).measurable.sub ((he.measurable.comp
    (measurable_fst.mul (hu.comp measurable_snd))).mul (h1 fun _ => 0).measurable)

/-- `|M_t| ≤ 2 ‖φ‖²`. -/
theorem norm_respM_le (n : Pos d) (φ : 𝓢(Pos d, ℂ)) (u : Pos d → ℝ) (t : ℝ) (x : Pos d) :
    ‖respM n φ u t x‖ ≤ 2 * ‖checkLp φ‖ ^ 2 := by
  rw [respM, _root_.sub_apply, inner_sub_right]
  have h : ∀ v : Pos d → ℝ, ‖⟪shift x (checkLp φ),
      evol (patchD (fermiLam d) n v) t (shift x (checkLp φ))⟫_ℂ‖ ≤ ‖checkLp φ‖ ^ 2 := fun v => by
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_evol_apply (isSelfAdjoint_patchD _ _ _), LinearIsometryEquiv.norm_map, sq]
  refine (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans (le_of_eq ?_))
  ring

theorem integrable_mul_respM (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u)
    {f : Pos d → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable fun x => (f x : ℂ) * respM n φ u t x :=
  hf.ofReal.mul_bdd (c := 2 * ‖checkLp φ‖ ^ 2)
    ((measurable_respM hφ hu).comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun x => norm_respM_le n φ u t x)

/-- The bound for Fubini in `(t, x)`: it does not depend on `x`. -/
theorem norm_respM_div_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {t : ℝ} (ht : 0 < t) (x : Pos d) :
    ‖(respM n φ u t x).im / t‖ ≤ wNorm (checkLp φ) ^ 2 * ((potB d + potB d) * constW0 d) *
      (2 * π * constC8 d * ((1 + t ^ 2) ^ 2)⁻¹ +
        2 * potB d * constW0 d * constC9 d * (t * ((1 + t ^ 2) ^ 2)⁻¹)) := by
  have hC8 := constC8_nonneg d
  have hC9 := constC9_nonneg d
  have hW0 := constW0_nonneg d
  have hb := (potB_pos d).le
  have h1 := norm_inner_evol_sub_le hn hφ hu measurable_const hub (fun _ => hub x) ht.le x
  have h2 : avgW (fun y => u y - u x) x ≤ (potB d + potB d) * constW0 d :=
    avgW_le_mul_constW0 (hu.sub_const _)
      (fun y => (abs_sub _ _).trans (add_le_add (hub y) (hub x))) x
  refine (norm_im_div_le_of_le ht (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans
    (le_of_eq ?_)
  field_simp

/-- The remainder of the expansion, integrated: `∫ I_x(u - u(x))² dx ≤ W₀ W₂ A_u`. -/
theorem lintegral_avgW_sub_sq_le (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {Au : ℝ≥0∞}
    (hAu : IsGradConst u Au) :
    ∫⁻ x, ENNReal.ofReal (avgW (fun y => u y - u x) x ^ 2) ≤
      ENNReal.ofReal (constW0 d * constW2 d) * Au := by
  have h := lintegral_sq_lintegral_weight_diff_le hAu hu.aestronglyMeasurable
    (k := fun z => ENNReal.ofReal (vecW (expM d) z))
    (continuous_vecW _).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_vecW, lintegral_enorm_sq_mul_vecW, ← mul_assoc,
    ← ENNReal.ofReal_mul (constW0_nonneg d)] at h
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  rw [ENNReal.ofReal_pow (avgW_nonneg _ x), ofReal_avgW (hu.sub_const _) (C := potB d + potB d)
    fun y => (abs_sub _ _).trans (add_le_add (hub y) (hub x))]

/-- `K(t)`, the bound for one time in U5 before the division by `t`. -/
def freezeK (d : ℕ) (Q B₀ t : ℝ) : ℝ :=
  π * constC8 d * constW2 d * Q * (t * ((1 + t ^ 2) ^ 2)⁻¹) * (1 / 2 + 2 * π * (t * B₀)) +
    B₀ * constC9 d * Q * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) * (constW0 d * constW2 d)

/-- **U5 at one time**: `expansion_const` with `s = u x`, and `symmetrise'` for the first-order
term. -/
theorem enorm_integral_mul_respM_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {f : Pos d → ℝ} (hfm : Measurable f)
    (hf : Integrable f) {B₀ : ℝ} (hfb : ∀ x, |f x| ≤ B₀) {Af Au : ℝ≥0∞} (hAf : IsGradConst f Af)
    (hAu : IsGradConst u Au) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ x, (f x : ℂ) * respM n φ u t x‖ₑ ≤
      ENNReal.ofReal (freezeK d (wNorm (checkLp φ) ^ 2) B₀ t) * (Af + Au) := by
  set Q := wNorm (checkLp φ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hfb 0)
  have hC8 := constC8_nonneg d
  have hC9 := constC9_nonneg d
  have hW0 := constW0_nonneg d
  have hW2 := constW2_nonneg d
  have hpi := Real.pi_pos
  have hk := integrable_waveKer hn hφ ht
  set J : Pos d → ℂ := fun x => (f x : ℂ) * Real.fourierChar (t * u x) *
    ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u x : ℝ) : ℂ) with hJ
  have hJi : Integrable J := symmetrise_integrable' hf hu hub hk
  set c : ℂ := 2 * π * Complex.I with hc
  set R : Pos d → ℂ := fun x => (f x : ℂ) * respM n φ u t x - c * J x with hR
  have hbM : ∀ x, ‖R x‖ ≤ B₀ * constC9 d * Q * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) *
      avgW (fun y => u y - u x) x ^ 2 := fun x => by
    have h9 := expansion_const hn hφ hu hub (hub x) ht x
    have e : R x = (f x : ℂ) * (respM n φ u t x - c * ((Real.fourierChar (t * u x) : ℂ) *
        ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u x : ℝ) : ℂ))) := by
      simp only [hR, hJ]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hfb x) h9 (norm_nonneg _) hB0).trans (le_of_eq ?_)
    ring
  have hMi := integrable_mul_respM (n := n) hφ hu hf t
  have hcJ : Integrable fun x => c * J x := hJi.const_mul c
  have hRi : Integrable R := hMi.sub hcJ
  have h1 : ∫ x, (f x : ℂ) * respM n φ u t x = c * (∫ x, J x) + ∫ x, R x := by
    rw [← integral_const_mul, ← integral_add hcJ hRi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hR]
    ring
  -- the first-order term
  have h2 : ‖c * ∫ x, J x‖ₑ ≤ ENNReal.ofReal (π * constC8 d * constW2 d * Q *
      (t * ((1 + t ^ 2) ^ 2)⁻¹) * (1 / 2 + 2 * π * (t * B₀))) * (Af + Au) := by
    have h3 : ‖c * ∫ x, J x‖ₑ = ENNReal.ofReal π * (2 * ‖∫ x, J x‖ₑ) := by
      have e' : ENNReal.ofReal π * (2 * ‖∫ x, J x‖ₑ) =
          ENNReal.ofReal (π * (2 * ‖∫ x, J x‖)) := by
        rw [ENNReal.ofReal_mul hpi.le, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
          ofReal_norm]
      have e'' : ‖c‖ = 2 * π := by simp [hc, abs_of_pos hpi]
      rw [e', ← ofReal_norm, norm_mul, e'']
      congr 1
      ring
    have h4 := symmetrise' (B := t * B₀) hf hfm hu hub hk (waveKer_neg _ n φ t)
      (fun x => by
        rw [abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hfb x) ht) hAf hAu
    refine h3.le.trans ((mul_le_mul_right (h4.trans (mul_le_mul_left
      (lintegral_waveKer_sq_le hn hφ ht) _)) _).trans ?_)
    set X := constC8 d * Q * (t * ((1 + t ^ 2) ^ 2)⁻¹) * constW2 d with hX
    have hX0 : 0 ≤ X := by positivity
    have e1 : (Af + Au) / 2 = ENNReal.ofReal (1 / 2) * (Af + Au) := by
      rw [ENNReal.div_eq_inv_mul, one_div, ENNReal.ofReal_inv_of_pos two_pos]
      simp
    have e2 : (Af + Au) / 2 + ENNReal.ofReal (2 * π * (t * B₀)) * Au ≤
        ENNReal.ofReal (1 / 2 + 2 * π * (t * B₀)) * (Af + Au) := by
      rw [e1, ENNReal.ofReal_add (by norm_num) (by positivity), add_mul]
      gcongr
      exact le_add_self
    refine (mul_le_mul_right (mul_le_mul_right e2 _) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hpi.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hX]
    ring
  -- the remainder
  have h7 : ‖∫ x, R x‖ₑ ≤ ENNReal.ofReal (B₀ * constC9 d * Q * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) *
      (constW0 d * constW2 d)) * (Af + Au) := by
    have h8 : ∀ x, ‖R x‖ₑ ≤ ENNReal.ofReal (B₀ * constC9 d * Q * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹)) *
        ENNReal.ofReal (avgW (fun y => u y - u x) x ^ 2) := fun x => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hbM x)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono h8).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_avgW_sub_sq_le hu hub hAu) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl le_add_self
  rw [h1]
  refine (eNorm_add_le _ _).trans ((add_le_add h2 h7).trans (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), freezeK]

/-- **Proposition U5 (freezing).**  For measurable `u` with values in `[-b, b]` and `f ∈ L¹` with
`|f| ≤ B₀`, with gradient constants `A_u`, `A_f`,
`|∫ f(x) (F_φ(u)(x) - ∫ φ² 1_{h < u(x)} dξ) dx| ≤ C_{U5} Q(φ)² (1 + B₀) (A_f + A_u)`.

Proof: `respF_const` with `s = u x` and `re_inner_negProj_sub` write the bracket as a time integral;
Fubini (bound `norm_inner_evol_sub_le`, measurability in `(t, x)` by `evol_patchD_const_eq_smul`);
for fixed `t` apply `expansion_const` with `s = u x`, then `symmetrise'` with `w = f`,
`k = waveKer Λ n φ t`, `B = t B₀` and `lintegral_waveKer_sq_le` to the first-order term, and
Cauchy-Schwarz with Tonelli (`lintegral_sq_lintegral_weight_diff_le`) to `avgW (u - u x) x ^ 2`;
last, `integral_time_zero` and `integral_time_one`. -/
theorem enorm_integral_freeze_le (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {f : Pos d → ℝ} (hfm : Measurable f)
    (hf : Integrable f) {B₀ : ℝ} (hfb : ∀ x, |f x| ≤ B₀) {Af Au : ℝ≥0∞} (hAf : IsGradConst f Af)
    (hAu : IsGradConst u Au) :
    ‖∫ x, f x * (respF n φ u x - ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2)‖ₑ ≤
      ENNReal.ofReal (constU5 d * wNorm (checkLp φ) ^ 2 * (1 + B₀)) * (Af + Au) := by
  set Q := wNorm (checkLp φ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hfb 0)
  have hC8 := constC8_nonneg d
  have hC9 := constC9_nonneg d
  have hW0 := constW0_nonneg d
  have hW2 := constW2_nonneg d
  have hpi := Real.pi_pos
  set K : ℝ → ℝ := fun t => Q * ((potB d + potB d) * constW0 d) *
      (2 * π * constC8 d * ((1 + t ^ 2) ^ 2)⁻¹ +
        2 * potB d * constW0 d * constC9 d * (t * ((1 + t ^ 2) ^ 2)⁻¹)) with hK
  have hKi : IntegrableOn K (Ioi 0) := ((integral_time_zero.1.const_mul _).add
    (integral_time_one.1.const_mul _)).const_mul _
  have hMm := measurable_respM (n := n) hφ hu
  -- Step 1: the bracket as a time integral, and Fubini
  have h1 : ∀ x, respF n φ u x - ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2 =
      1 / π * ∫ t in Ioi (0 : ℝ), (respM n φ u t x).im / t := fun x => by
    rw [← respF_const hn hφ (u x) x]
    exact re_inner_negProj_sub (isSelfAdjoint_patchD _ n u) (isSelfAdjoint_patchD _ n _) _
      (integrableOn_im_inner_evol_sub hn hφ hu measurable_const hub (fun _ => hub x) x)
  set F : ℝ → Pos d → ℝ := fun t x => f x * ((respM n φ u t x).im / t) with hF
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    have hFm : Measurable (Function.uncurry F) := (hfm.comp measurable_snd).mul
      ((Complex.measurable_im.comp hMm).div measurable_fst)
    refine (hKi.mul_prod hf.norm).mono' hFm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))))] with p hp
    simp only [Function.uncurry, hF]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_respM_div_le hn hφ hu hub hp p.2) (norm_nonneg _)
  have h2 : ∫ x, f x * (respF n φ u x - ∫ ξ in {ξ | levelH d ξ < u x}, ‖φ ξ‖ ^ 2) =
      1 / π * ∫ t in Ioi (0 : ℝ), ∫ x, F t x := by
    rw [integral_integral_swap hFi, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hF]
    rw [h1, integral_const_mul]
    ring
  -- Step 2: one time
  set a := π * constC8 d * constW2 d * Q * (1 / 2) with ha
  set b := (π * constC8 d * constW2 d * Q * (2 * π) + constC9 d * Q * (constW0 d * constW2 d)) *
    B₀ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set k : ℝ → ℝ := fun t => a * ((1 + t ^ 2) ^ 2)⁻¹ + b * (t * ((1 + t ^ 2) ^ 2)⁻¹) with hk
  have hki : IntegrableOn k (Ioi 0) :=
    (integral_time_zero.1.const_mul a).add (integral_time_one.1.const_mul b)
  have h3 : ∀ t ∈ Ioi (0 : ℝ), ‖∫ x, F t x‖ₑ ≤ ENNReal.ofReal (k t) * (Af + Au) := fun t ht => by
    have ht0 : 0 < t := ht
    have h4 := enorm_integral_mul_respM_le hn hφ hu hub hfm hf hfb hAf hAu ht0.le
    have hi := integrable_mul_respM (n := n) hφ hu hf t
    have e : ∫ x, F t x = t⁻¹ * (∫ x, (f x : ℂ) * respM n φ u t x).im := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hi, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hF, RCLike.im_eq_complex_im, Complex.im_ofReal_mul]
      ring
    have h5 : ‖∫ x, F t x‖ₑ ≤ ENNReal.ofReal t⁻¹ * ‖∫ x, (f x : ℂ) * respM n φ u t x‖ₑ := by
      rw [e, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 ht0.le)]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    refine h5.trans ((mul_le_mul_right h4 _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
    congr 2
    rw [freezeK, hk, ha, hb]
    field_simp
    ring
  -- Step 3: integration in time
  have h6 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k t) =
      ENNReal.ofReal (a * (π / 4) + b * (1 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hki
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => by
        simp only [hk, Pi.zero_apply]; positivity)),
      integral_add (integral_time_zero.1.const_mul a) (integral_time_one.1.const_mul b),
      integral_const_mul, integral_const_mul, integral_time_zero.2, integral_time_one.2]
  have h7 : ‖∫ t in Ioi (0 : ℝ), ∫ x, F t x‖ₑ ≤
      ENNReal.ofReal (a * (π / 4) + b * (1 / 2)) * (Af + Au) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((setLIntegral_mono' measurableSet_Ioi h3).trans (le_of_eq ?_))
    rw [lintegral_mul_const'' _ hki.1.aemeasurable.ennreal_ofReal, h6]
  rw [h2, eNorm_mul, Real.eNorm_eq_ofReal (by positivity : 0 ≤ 1 / π)]
  refine (mul_le_mul_right h7 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h8 : 1 / π * (a * (π / 4) + b * (1 / 2)) = constC8 d * constW2 d * (π / 8) * Q +
      (constC8 d * constW2 d * π + constC9 d * constW0 d * constW2 d / (2 * π)) * Q * B₀ := by
    rw [ha, hb]
    field_simp
    ring
  have h9 : constU5 d * Q * (1 + B₀) = 1 / π * (a * (π / 4) + b * (1 / 2)) +
      ((constC8 d * constW2 d * π + constC9 d * constW0 d * constW2 d / (2 * π)) * Q +
        constC8 d * constW2 d * (π / 8) * Q * B₀) := by
    rw [h8, constU5]
    ring
  rw [h9]
  exact le_add_of_nonneg_right (by positivity)

end

end Kinetic

/-
Kinetic energy at prescribed density: the expansion of the propagator to second order.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.ExpansionAux

/-!
# The expansion (`notes/proof/LOWER.md`, Theorem 9)

`expansion`: for measurable `u`, `u'` with values in `[-b, b]`, a constant `s ∈ [-b, b]`, `t ≥ 0`
and every `x`
`⟨φ^x, (U_u(t) - U_{u'}(t)) φ^x⟩ = 2πi e(ts) ∫ k_t(z) (u - u')(x+z) dz + R`,
`|R| ≤ C₉ Q(φ)² t² (1+t²)^{-2} (I_x(u-s) + I_x(u'-s)) I_x(u-u')`.

The constant `C₉ = constC9 d` does not depend on `n`, `φ`, `u`, `u'`, `s`, `x`, `t`.  Lemma 8 and
the second-order terms are in `Kinetic/Core/ExpansionAux.lean`.  `expansion_const` is the case
`u' = s` that the lower bound uses.

Proof: `norm_inner_evol_sub_evol_sub_le` with `A = D_u`, `B = D_{u'}`, `C = D_s` reduces everything
to the first-order term, computed by `inner_evol_const_patchD_sub` and Fubini
(`integral_firstOrder`), and to the two matrix elements in `norm_chain_two_le`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

variable {d : ℕ}

/-- `C₉ = 2π² 100^N C₆³ q₀⁴`. -/
def constC9 (d : ℕ) : ℝ := 2 * Real.pi ^ 2 * constC9a d

theorem constC9_nonneg (d : ℕ) : 0 ≤ constC9 d := by
  have := constC9a_nonneg d
  unfold constC9
  positivity

variable {n : Pos d} {φ : 𝓢(Pos d, ℂ)} {u u' : Pos d → ℝ}

/-- **The first-order term**: Fubini in `(r, z)` and the substitution `z' = x + z`. -/
theorem integral_firstOrder (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ)
    {g : Pos d → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (x : Pos d) :
    ∫ r in (0 : ℝ)..t, ∫ z, (g z : ℂ) * (freeWave (fermiLam d) n φ (t - r) (x - z) *
        freeWave (fermiLam d) n φ r (z - x)) =
      ∫ z, waveKer (fermiLam d) n φ t z * (g (x + z) : ℂ) := by
  set F : ℝ → Pos d → ℂ := fun r z => (g (x + z) : ℂ) *
    (freeWave (fermiLam d) n φ (t - r) (-z) * freeWave (fermiLam d) n φ r z) with hF
  set K := constC8 d * wNorm (checkLp φ) ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹ with hK
  have h1 : ∀ r, ∫ z, (g z : ℂ) * (freeWave (fermiLam d) n φ (t - r) (x - z) *
      freeWave (fermiLam d) n φ r (z - x)) = ∫ z, F r z := fun r => by
    rw [← integral_add_left_eq_self _ x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hF, sub_add_cancel_left, add_sub_cancel_left]
  have hfw := continuous_freeWave (fermiLam d) n φ
  have hm : Measurable (Function.uncurry F) := by
    refine (Complex.measurable_ofReal.comp
      (hg.comp ((measurable_const_add x).comp measurable_snd))).mul (Continuous.measurable ?_)
    exact (hfw.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd.neg)).mul
      (hfw.comp (continuous_fst.prodMk continuous_snd))
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) := by
    have h2 : Integrable (fun p : ℝ × Pos d => (C * K) * vecW (expM d) p.2)
        ((volume.restrict (Ioc 0 t)).prod volume) :=
      (integrable_const (C * K)).mul_prod (integrable_vecW d)
    refine h2.mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b := t)))]
      with p hp
    simp only [Function.uncurry, hF]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 := norm_freeWave_mul_le hn hφ p.2 hp.1.le hp.2
    have h4 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    calc _ ≤ C * (constC8 d * wNorm (checkLp φ) ^ 2 *
          (((1 + t ^ 2) ^ 2)⁻¹ * vecW (expM d) p.2)) := by
          gcongr
          exact hC _
      _ = _ := by rw [hK]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_of_le ht, integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hF]
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, waveKer, mul_comm]

/-- **Theorem 9 (the expansion).** -/
theorem expansion (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u)
    (hu' : Measurable u') (hub : ∀ x, |u x| ≤ potB d) (hub' : ∀ x, |u' x| ≤ potB d) {s : ℝ}
    (hs : |s| ≤ potB d) {t : ℝ} (ht : 0 ≤ t) (x : Pos d) :
    ‖⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t - evol (patchD (fermiLam d) n u') t)
        (shift x (checkLp φ))⟫_ℂ -
      2 * Real.pi * Complex.I * ((Real.fourierChar (t * s) : ℂ) *
        ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u' (x + z) : ℝ) : ℂ))‖ ≤
      constC9 d * wNorm (checkLp φ) ^ 2 * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) *
        ((avgW (fun y => u y - s) x + avgW (fun y => u' y - s) x) *
          avgW (fun y => u y - u' y) x) := by
  have hsm : Measurable fun _ : Pos d => s := measurable_const
  have hsb : ∀ x : Pos d, |(fun _ : Pos d => s) x| ≤ potB d := fun _ => hs
  have h := norm_inner_evol_sub_evol_sub_le (patchD (fermiLam d) n u) (patchD (fermiLam d) n u')
    (patchD (fermiLam d) n fun _ => s) ht (shift x (checkLp φ)) (shift x (checkLp φ))
    (fun r r' hr hr' hrr => norm_chain_two_le hn hφ hu' hu hsm hub' hub hsb hu hsm hu hu' hub hsb
      hub hub' hr hr' (by linarith) (by ring) x)
    (fun r r' hr' hrr hr => norm_chain_two_le hn hφ hsm hu' hsm hsb hub' hsb hu hu' hu' hsm hub
      hub' hub' hsb hr' (sub_nonneg.2 hrr) (sub_nonneg.2 hr) (by ring) x)
  have h1 : ∫ r in (0 : ℝ)..t, ⟪shift x (checkLp φ), evol (patchD (fermiLam d) n fun _ => s) (t - r)
      ((patchD (fermiLam d) n u' - patchD (fermiLam d) n u)
        (evol (patchD (fermiLam d) n fun _ => s) r (shift x (checkLp φ))))⟫_ℂ =
      (Real.fourierChar (t * s) : ℂ) *
        ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - u' (x + z) : ℝ) : ℂ) := by
    have hC : ∀ y, |u y - u' y| ≤ potB d + potB d := fun y =>
      (abs_sub _ _).trans (add_le_add (hub y) (hub' y))
    rw [← integral_firstOrder hn hφ (g := fun y => u y - u' y) (hu.sub hu') hC ht x,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ =>
      inner_evol_const_patchD_sub hφ hu hu' hub hub' s t r x
  rw [h1] at h
  refine h.trans (le_of_eq ?_)
  rw [constC9]
  ring

/-- Theorem 9 with `u' = s` a constant: the difference to the group of the constant potential. -/
theorem expansion_const (hn : ‖n‖ = 1) (hφ : IsPatchSymbol (fermiLam d) n φ) (hu : Measurable u)
    (hub : ∀ x, |u x| ≤ potB d) {s : ℝ} (hs : |s| ≤ potB d) {t : ℝ} (ht : 0 ≤ t) (x : Pos d) :
    ‖⟪shift x (checkLp φ), (evol (patchD (fermiLam d) n u) t -
        evol (patchD (fermiLam d) n fun _ => s) t) (shift x (checkLp φ))⟫_ℂ -
      2 * Real.pi * Complex.I * ((Real.fourierChar (t * s) : ℂ) *
        ∫ z, waveKer (fermiLam d) n φ t z * ((u (x + z) - s : ℝ) : ℂ))‖ ≤
      constC9 d * wNorm (checkLp φ) ^ 2 * (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) *
        avgW (fun y => u y - s) x ^ 2 := by
  refine (expansion hn hφ hu measurable_const hub (fun _ => hs) hs ht x).trans (le_of_eq ?_)
  simp only [sub_self, avgW_zero, add_zero]
  ring

end Kinetic

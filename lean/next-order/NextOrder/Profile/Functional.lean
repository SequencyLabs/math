module

public import NextOrder.Profile.Smoother

/-!
# The functional `𝓛`: `g(H/h)` as an integral over the time

Node P15 of `notes/plan/PACKETS.md`.  `k` is a smoother (`IsSmoother t₀ k`), `g = gSm k`, and
`𝓛[w] = Lam k h w = w(0)/2 - (2πi)⁻¹ ∫_0^∞ (k(hs)/s)(w(s) - w(-s)) ds`.

* `fcal_gSm`: `⟨u, g(H/h) v⟩ = 𝓛[s ↦ ⟨u, e^{isH} v⟩]`, and the same with `H g(H/h)`.
* `Lam_exp`: `𝓛[e^{isa}] = g(a/h)`; `Lam_pow_exp`: `𝓛[s^{n+1} e^{isa}] = h^{-(n+1)} Q_{n+1}(a/h)`.
* `LamInt k h w`: the integral in `𝓛[w]` exists; then `𝓛` is linear (`Lam_add`, `Lam_sum`, ...).
* `Lam_integral`, `Lam_pow_integral`: `𝓛` commutes with integrals over parameters.
* `Lam_split`, `norm_LamS_le`: the splitting into short and longer times.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos evol)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

namespace Op

variable {t₀ : ℝ} {k : ℝ → ℝ}

/-! ### Functions of an operator -/

/-- `g(a/h)` as an integral over `s = t/h`. -/
theorem gSm_div (k : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    gSm k (h⁻¹ * a) = 1 / 2 - Real.pi⁻¹ *
      ∫ s in Ioi (0 : ℝ), k (h * s) * (a * Real.sinc (s * a)) := by
  have h1 := integral_comp_mul_left_Ioi' (fun t => k t * (h⁻¹ * a * Real.sinc (t * (h⁻¹ * a)))) 0 hh
  rw [mul_zero] at h1
  rw [gSm, ← h1, smul_eq_mul, ← integral_const_mul]
  congr 2
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [show h * s * (h⁻¹ * a) = s * a by field_simp]
  field_simp

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `e^{isH} - e^{-isH} = 2i sin(sH)`. -/
theorem prop_sub_prop_neg {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℝ) :
    prop H s - prop H (-s) = (2 * I : ℂ) • cfc (fun x : ℝ => Real.sin (s * x)) H := by
  have hn : IsStarNormal H := hH.isStarNormal
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [prop, prop, Kinetic.evol_eq_cfc, Kinetic.evol_eq_cfc, ← cfc_sub .., cfc_real_eq_complex _ hH,
    ← cfc_smul (2 * I : ℂ) _ H]
  refine cfc_congr fun z hz => ?_
  have hz' : z = (z.re : ℂ) := hH.mem_spectrum_eq_re hz
  rw [hz', smul_eq_mul, Complex.ofReal_re, Complex.ofReal_sin, Complex.sin]
  have e1 : -(2 * (Real.pi : ℂ) * ((-(s / (2 * Real.pi)) : ℝ) : ℂ) * I) * (z.re : ℂ) =
      ((s * z.re : ℝ) : ℂ) * I := by push_cast; field_simp
  have e2 : -(2 * (Real.pi : ℂ) * ((-(-s / (2 * Real.pi)) : ℝ) : ℂ) * I) * (z.re : ℂ) =
      -((s * z.re : ℝ) : ℂ) * I := by push_cast; field_simp
  rw [e1, e2]
  ring_nf
  simp only [I_sq]
  ring

/-- **`g(H/h)` as an integral over the time.** -/
theorem inner_fcal_gSm (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (u v : E) :
    ⟪u, fcal (gSm k) (((h⁻¹ : ℝ) : ℂ) • H) v⟫_ℂ = Lam k h fun s => ⟪u, prop H s v⟫_ℂ := by
  have hkc := hk.continuous
  have hs := Real.continuous_sinc
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let F : ℝ → ℝ → ℝ := fun s x => k (h * s) * (x * Real.sinc (s * x))
  have hF : Continuous (Function.uncurry F) := by
    simp only [F, Function.uncurry_def]; fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ spectrum ℝ H, ‖z‖ ≤ R :=
    (spectrum.isCompact (𝕜 := ℝ) (a := H)).isBounded.exists_norm_le
  have hkh : Integrable fun s => k (h * s) := hk.integrable.comp_mul_left' hh.ne'
  have hB : HasFiniteIntegral (fun s => ‖k (h * s)‖ * R) (volume.restrict (Ioi (0 : ℝ))) :=
    (hkh.norm.mul_const R).integrableOn.2
  have hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ spectrum ℝ H, ‖F s z‖ ≤ ‖k (h * s)‖ * R :=
    .of_forall fun s z hz => by
      rw [norm_mul, norm_mul]
      gcongr
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sinc_le_one _)).trans (hR z hz)
  have h1 : cfc (fun x => ∫ s in Ioi (0 : ℝ), F s x) H = ∫ s in Ioi (0 : ℝ), cfc (F s) H :=
    cfc_setIntegral measurableSet_Ioi F _ H hF.continuousOn hb hB
  have hint : IntegrableOn (fun s => cfc (F s) H) (Ioi 0) :=
    integrableOn_cfc measurableSet_Ioi F _ H hF.continuousOn hb hB
  have hg := continuous_gSm hk
  have hJ : Continuous fun x => ∫ s in Ioi (0 : ℝ), F s x := by
    have : (fun x => ∫ s in Ioi (0 : ℝ), F s x) = fun x => Real.pi * (1 / 2 - gSm k (h⁻¹ * x)) := by
      funext x
      rw [gSm_div k hh, sub_sub_cancel, mul_inv_cancel_left₀ Real.pi_ne_zero]
    rw [this]; fun_prop
  have h2 : fcal (gSm k) (((h⁻¹ : ℝ) : ℂ) • H) =
      (1 / 2 : ℝ) • (1 : E →L[ℂ] E) - Real.pi⁻¹ • ∫ s in Ioi (0 : ℝ), cfc (F s) H := by
    rw [fcal, Complex.coe_smul, ← cfc_comp_const_mul h⁻¹ (gSm k) H hg.continuousOn hH]
    simp_rw [gSm_div k hh]
    rw [cfc_sub (fun _ => (1 / 2 : ℝ)) (fun x => Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), F s x) H
        continuousOn_const (hJ.const_mul _).continuousOn,
      cfc_const_mul _ _ _ hJ.continuousOn, h1, cfc_const _ _ hH, Algebra.algebraMap_eq_smul_one]
  have h3 : ∀ s ∈ Ioi (0 : ℝ), ⟪u, cfc (F s) H v⟫_ℂ =
      (2 * I)⁻¹ * (((k (h * s) / s : ℝ) : ℂ) * (⟪u, prop H s v⟫_ℂ - ⟪u, prop H (-s) v⟫_ℂ)) := by
    intro s hs0
    have hs0' : s ≠ 0 := (mem_Ioi.1 hs0).ne'
    have e1 : cfc (F s) H = (k (h * s) / s) • cfc (fun x : ℝ => Real.sin (s * x)) H := by
      rw [← cfc_smul _ _ H]
      refine cfc_congr fun x _ => ?_
      simp only [F, mul_sinc hs0', smul_eq_mul]
      ring
    have e2 : ⟪u, prop H s v⟫_ℂ - ⟪u, prop H (-s) v⟫_ℂ =
        2 * I * ⟪u, cfc (fun x : ℝ => Real.sin (s * x)) H v⟫_ℂ := by
      rw [← inner_sub_right, ← _root_.sub_apply, prop_sub_prop_neg hH,
        _root_.smul_apply, inner_smul_right]
    rw [e2, e1, _root_.smul_apply, ← Complex.coe_smul, inner_smul_right]
    have := I_ne_zero
    field_simp
  have h4 : prop H 0 v = v := by simp [prop]
  have h5 : ⟪u, (∫ s in Ioi (0 : ℝ), cfc (F s) H) v⟫_ℂ = (2 * I)⁻¹ * ∫ s in Ioi (0 : ℝ),
      ((k (h * s) / s : ℝ) : ℂ) * (⟪u, prop H s v⟫_ℂ - ⟪u, prop H (-s) v⟫_ℂ) := by
    rw [ContinuousLinearMap.integral_apply hint,
      ← integral_inner (hint.apply_continuousLinearMap v),
      setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul]
  rw [h2, Lam, h4, _root_.sub_apply, inner_sub_right, _root_.smul_apply, _root_.smul_apply,
    ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right, h5]
  change ((1 / 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ - _ = _
  push_cast
  field_simp

theorem inner_apply_of_isSelfAdjoint {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (u v : E) :
    ⟪u, H v⟫_ℂ = ⟪H u, v⟫_ℂ := (hH.isSymmetric u v).symm

/-- `H g(H/h)` as an integral over the time. -/
theorem inner_mul_fcal_gSm (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (u v : E) :
    ⟪u, H (fcal (gSm k) (((h⁻¹ : ℝ) : ℂ) • H) v)⟫_ℂ = Lam k h fun s => ⟪u, H (prop H s v)⟫_ℂ := by
  rw [inner_apply_of_isSelfAdjoint hH, inner_fcal_gSm hk hh hH]
  simp_rw [inner_apply_of_isSelfAdjoint hH u]

/-- **P15.**  `⟨u, g(H/h) v⟩ = 𝓛[s ↦ ⟨u, e^{isH} v⟩]` and
`⟨u, H g(H/h) v⟩ = 𝓛[s ↦ ⟨u, H e^{isH} v⟩]` for a bounded self-adjoint operator `H` and `h > 0`. -/
theorem fcal_gSm (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (u v : E) :
    ⟪u, fcal (gSm k) (((h⁻¹ : ℝ) : ℂ) • H) v⟫_ℂ = Lam k h (fun s => ⟪u, prop H s v⟫_ℂ) ∧
    ⟪u, H (fcal (gSm k) (((h⁻¹ : ℝ) : ℂ) • H) v)⟫_ℂ =
      Lam k h (fun s => ⟪u, H (prop H s v)⟫_ℂ) :=
  ⟨inner_fcal_gSm hk hh hH u v, inner_mul_fcal_gSm hk hh hH u v⟩

/-- `h · (ε g(ε))(H/h) = H g(H/h)`. -/
theorem smul_fcal_mul {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : h ≠ 0) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (v : E) :
    (h : ℂ) • fcal (fun ε => ε * f ε) (((h⁻¹ : ℝ) : ℂ) • H) v =
      H (fcal f (((h⁻¹ : ℝ) : ℂ) • H) v) := by
  have hA : IsSelfAdjoint (((h⁻¹ : ℝ) : ℂ) • H) := by
    rw [Complex.coe_smul]; exact (IsSelfAdjoint.all (h⁻¹ : ℝ)).smul hH
  have h1 : fcal (fun ε => ε * f ε) (((h⁻¹ : ℝ) : ℂ) • H) =
      (((h⁻¹ : ℝ) : ℂ) • H) * fcal f (((h⁻¹ : ℝ) : ℂ) • H) := by
    rw [fcal, cfc_mul (fun ε => ε) f _ continuousOn_id hf.continuousOn, cfc_id' ℝ _ hA, fcal]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [h1, mul_apply_eq_comp, _root_.smul_apply, smul_smul, Complex.ofReal_inv,
    mul_inv_cancel₀ hh', one_smul]

/-- The same as `fcal_gSm` for the function `ε g(ε)`. -/
theorem inner_fcal_mul_gSm (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (u v : E) :
    (h : ℂ) * ⟪u, fcal (fun ε => ε * gSm k ε) (((h⁻¹ : ℝ) : ℂ) • H) v⟫_ℂ =
      Lam k h fun s => ⟪u, H (prop H s v)⟫_ℂ := by
  rw [← inner_smul_right, smul_fcal_mul (continuous_gSm hk) hh.ne' hH,
    inner_mul_fcal_gSm hk hh hH]

/-- `⟨u, f(A) u⟩` is real. -/
theorem ofReal_re_inner_fcal (f : ℝ → ℝ) (A : E →L[ℂ] E) (u : E) :
    (((⟪u, fcal f A u⟫_ℂ).re : ℝ) : ℂ) = ⟪u, fcal f A u⟫_ℂ := by
  have h1 : IsSelfAdjoint (fcal f A) := cfc_predicate f A
  exact Complex.conj_eq_iff_re.1 (by rw [inner_conj_symm]; exact h1.isSymmetric u u)

end Hilbert

/-- The density of `χ(hD) g(H/h) χ(hD)` in terms of the propagator.  `ham h m U` is self-adjoint. -/
theorem dens_gSm {d : ℕ} (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {m U : Pos d → ℝ}
    (hH : IsSelfAdjoint (ham h m U)) (χ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    (dens h m U χ (gSm k) x : ℂ) =
      Lam k h fun s => ⟪pt h x χ, prop (ham h m U) s (pt h x χ)⟫_ℂ := by
  rw [dens, ofReal_re_inner_fcal]
  exact inner_fcal_gSm hk hh hH _ _

/-- The energy density, that is `χ(hD) H g(H/h) χ(hD)`, in terms of the propagator. -/
theorem dens_mul_gSm {d : ℕ} (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {m U : Pos d → ℝ}
    (hH : IsSelfAdjoint (ham h m U)) (χ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    ((h * dens h m U χ (fun ε => ε * gSm k ε) x : ℝ) : ℂ) =
      Lam k h fun s => ⟪pt h x χ, ham h m U (prop (ham h m U) s (pt h x χ))⟫_ℂ := by
  rw [dens, Complex.ofReal_mul, ofReal_re_inner_fcal]
  exact inner_fcal_mul_gSm hk hh hH _ _

/-! ### Linearity -/

/-- The integral in `𝓛[w]` exists. -/
def LamInt (k : ℝ → ℝ) (h : ℝ) (w : ℝ → ℂ) : Prop :=
  IntegrableOn (fun s => ((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s))) (Ioi 0)

theorem LamInt.add {h : ℝ} {w₁ w₂ : ℝ → ℂ} (h₁ : LamInt k h w₁) (h₂ : LamInt k h w₂) :
    LamInt k h fun s => w₁ s + w₂ s :=
  (IntegrableOn.add h₁ h₂).congr (.of_forall fun s => by simp only [Pi.add_apply]; ring)

theorem LamInt.const_mul {h : ℝ} {w : ℝ → ℂ} (hw : LamInt k h w) (c : ℂ) :
    LamInt k h fun s => c * w s :=
  (Integrable.const_mul hw c).congr (.of_forall fun s => by ring)

theorem LamInt.neg {h : ℝ} {w : ℝ → ℂ} (hw : LamInt k h w) : LamInt k h fun s => -w s := by
  simpa using hw.const_mul (-1)

theorem LamInt.sub {h : ℝ} {w₁ w₂ : ℝ → ℂ} (h₁ : LamInt k h w₁) (h₂ : LamInt k h w₂) :
    LamInt k h fun s => w₁ s - w₂ s := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem lamInt_zero (k : ℝ → ℝ) (h : ℝ) : LamInt k h fun _ => 0 := by
  simp [LamInt]

theorem LamInt.sum {ι : Type*} (S : Finset ι) {h : ℝ} {w : ι → ℝ → ℂ}
    (hw : ∀ i ∈ S, LamInt k h (w i)) : LamInt k h fun s => ∑ i ∈ S, w i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lamInt_zero k h
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hw i (by simp)).add (ih fun j hj => hw j (by simp [hj]))

theorem Lam_const_mul (k : ℝ → ℝ) (h : ℝ) (w : ℝ → ℂ) (c : ℂ) :
    Lam k h (fun s => c * w s) = c * Lam k h w := by
  have : ∀ s : ℝ, ((k (h * s) / s : ℝ) : ℂ) * (c * w s - c * w (-s)) =
      c * (((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s))) := fun s => by ring
  simp only [Lam, this, integral_const_mul]
  ring

theorem Lam_neg (k : ℝ → ℝ) (h : ℝ) (w : ℝ → ℂ) : Lam k h (fun s => -w s) = -Lam k h w := by
  simpa using Lam_const_mul k h w (-1)

theorem Lam_zero (k : ℝ → ℝ) (h : ℝ) : Lam k h (fun _ => 0) = 0 := by simp [Lam]

theorem Lam_add {h : ℝ} {w₁ w₂ : ℝ → ℂ} (h₁ : LamInt k h w₁) (h₂ : LamInt k h w₂) :
    Lam k h (fun s => w₁ s + w₂ s) = Lam k h w₁ + Lam k h w₂ := by
  have : ∀ s : ℝ, ((k (h * s) / s : ℝ) : ℂ) * (w₁ s + w₂ s - (w₁ (-s) + w₂ (-s))) =
      ((k (h * s) / s : ℝ) : ℂ) * (w₁ s - w₁ (-s)) +
        ((k (h * s) / s : ℝ) : ℂ) * (w₂ s - w₂ (-s)) := fun s => by ring
  simp only [Lam, this]
  rw [integral_add h₁ h₂]
  ring

theorem Lam_sub {h : ℝ} {w₁ w₂ : ℝ → ℂ} (h₁ : LamInt k h w₁) (h₂ : LamInt k h w₂) :
    Lam k h (fun s => w₁ s - w₂ s) = Lam k h w₁ - Lam k h w₂ := by
  simpa [sub_eq_add_neg, Lam_neg] using Lam_add h₁ h₂.neg

theorem Lam_sum {ι : Type*} (S : Finset ι) {h : ℝ} {w : ι → ℝ → ℂ}
    (hw : ∀ i ∈ S, LamInt k h (w i)) :
    Lam k h (fun s => ∑ i ∈ S, w i s) = ∑ i ∈ S, Lam k h (w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Lam_zero k h
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Lam_add (hw i (by simp)) (LamInt.sum S fun j hj => hw j (by simp [hj])),
      ih fun j hj => hw j (by simp [hj])]

/-- `𝓛[w]` exists if `‖w(s) - w(-s)‖ ≤ C s` for `0 < s ≤ t₀/h`. -/
theorem lamInt_of_bound (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {w : ℝ → ℂ}
    (hw : AEStronglyMeasurable w) {C : ℝ}
    (hC : ∀ s, 0 < s → h * s < t₀ → ‖w s - w (-s)‖ ≤ C * s) : LamInt k h w := by
  have hkh : Integrable fun s => k (h * s) := hk.integrable.comp_mul_left' hh.ne'
  have hkc := hk.continuous
  have hm : AEStronglyMeasurable (fun s => ((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s))) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul
      (hw.sub (hw.comp_measurePreserving (Measure.measurePreserving_neg volume)))
  refine Integrable.mono' (hkh.norm.mul_const |C|).integrableOn hm.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hs0 : 0 < s := hs
  rcases lt_or_ge (h * s) t₀ with h1 | h1
  · rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg hs0.le]
    calc ‖k (h * s)‖ / s * ‖w s - w (-s)‖ ≤ ‖k (h * s)‖ / s * (|C| * s) := by
          gcongr; exact (hC s hs0 h1).trans (by gcongr; exact le_abs_self _)
      _ = ‖k (h * s)‖ * |C| := by field_simp
  · rw [hk.supp _ (h1.trans (le_abs_self _))]; simp

/-- `𝓛[w]` exists for `w ∈ C¹`. -/
theorem lamInt_of_hasDerivAt (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {w w' : ℝ → ℂ}
    (hw : ∀ s, HasDerivAt w (w' s) s) (hw' : Continuous w') : LamInt k h w := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hw s).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(t₀ / h)) (b := t₀ / h)).exists_bound_of_continuousOn
    hw'.continuousOn
  refine lamInt_of_bound hk hh hwc.aestronglyMeasurable (C := 2 * C) fun s hs hst => ?_
  have hs' : s ≤ t₀ / h := by rw [le_div_iff₀ hh]; linarith
  have := (convex_Icc (-(t₀ / h)) (t₀ / h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := w) (f' := w') (C := C) (x := -s) (y := s) (fun x _ => (hw x).hasDerivWithinAt) hC
    ⟨by linarith, by linarith⟩ ⟨by linarith, hs'⟩
  refine this.trans_eq ?_
  rw [Real.norm_of_nonneg (by linarith)]; ring

/-! ### Values -/

/-- `e^{ix} - e^{-ix} = 2i sin x`. -/
theorem cexp_sub_cexp_neg (x : ℝ) :
    cexp (I * (x : ℂ)) - cexp (I * ((-x : ℝ) : ℂ)) = 2 * I * (Real.sin x : ℂ) := by
  rw [mul_comm I, mul_comm I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

theorem norm_cexp_sub_cexp_neg_le (x : ℝ) :
    ‖cexp (I * (x : ℂ)) - cexp (I * ((-x : ℝ) : ℂ))‖ ≤ 2 * |x| := by
  rw [cexp_sub_cexp_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I]
  simpa using Real.abs_sin_le_abs (x := x)

theorem norm_cexp_I_mul (x : ℝ) : ‖cexp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- `𝓛[e^{isa}] = g(a/h)`. -/
theorem Lam_exp (k : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Lam k h (fun s => cexp (I * ((s * a : ℝ) : ℂ))) = (gSm k (a / h) : ℝ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : EqOn (fun s : ℝ => ((k (h * s) / s : ℝ) : ℂ) *
      (cexp (I * ((s * a : ℝ) : ℂ)) - cexp (I * ((-s * a : ℝ) : ℂ))))
      (fun s => 2 * I * ((k (h * s) * (a * Real.sinc (s * a)) : ℝ) : ℂ)) (Ioi 0) := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_Ioi.1 hs).ne'
    dsimp only
    rw [neg_mul, cexp_sub_cexp_neg, mul_sinc hs0]
    push_cast; ring
  rw [Lam, setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, integral_complex_ofReal,
    div_eq_inv_mul a h, gSm_div k hh]
  generalize (∫ s in Ioi (0 : ℝ), k (h * s) * (a * Real.sinc (s * a))) = J
  push_cast
  simp only [zero_mul, mul_zero, Complex.exp_zero]
  field_simp

/-- `𝓛[s^{n+1} e^{isa}] = h^{-(n+1)} Q_{n+1}(a/h)`. -/
theorem Lam_pow_exp (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) :
    Lam k h (fun s => (s : ℂ) ^ (n + 1) * cexp (I * ((s * a : ℝ) : ℂ))) =
      ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) * Qsm k n (a / h) := by
  have hkc := hk.continuous
  let G : ℝ → ℂ := fun s => ((k (h * s) * s ^ n : ℝ) : ℂ) * cexp (I * ((s * a : ℝ) : ℂ))
  have hGi : Integrable G := by
    have hc : Continuous G := by simp only [G]; fun_prop
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    refine HasCompactSupport.intro (isCompact_Icc (a := -(t₀ / h)) (b := t₀ / h)) fun s hs => ?_
    rw [hk.supp, zero_mul, Complex.ofReal_zero]
    by_contra hc
    refine hs (abs_le.1 ?_)
    rw [not_le, abs_mul, abs_of_pos hh] at hc
    rw [le_div_iff₀ hh]; linarith
  have h1 : EqOn (fun s : ℝ => ((k (h * s) / s : ℝ) : ℂ) *
      ((s : ℂ) ^ (n + 1) * cexp (I * ((s * a : ℝ) : ℂ)) -
        ((-s : ℝ) : ℂ) ^ (n + 1) * cexp (I * ((-s * a : ℝ) : ℂ))))
      (fun s => G s + G (-s)) (Ioi 0) := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hs).ne'
    simp only [G, mul_neg, hk.even, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, pow_succ]
    field_simp
    ring
  have h2 : ∫ s in Ioi (0 : ℝ), (G s + G (-s)) = ∫ s, G s := by
    have h3 := integral_even_line (f := fun s => G s + G (-s)) fun s => by
      rw [neg_neg, add_comm]
    rw [integral_add hGi hGi.comp_neg, integral_neg_eq_self G volume, ← two_smul ℝ] at h3
    exact ((smul_right_injective ℂ (two_ne_zero (α := ℝ))) h3).symm
  have h4 : ∫ s, G s = ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) *
      ∫ t, ((k t * t ^ n : ℝ) : ℂ) * cexp (I * ((t * (a / h) : ℝ) : ℂ)) := by
    have h5 := Measure.integral_comp_mul_left (fun t : ℝ => ((k t * t ^ n : ℝ) : ℂ) *
      cexp (I * ((t * (a / h) : ℝ) : ℂ))) h
    rw [abs_of_pos (inv_pos.2 hh)] at h5
    have h6 : ∀ s, G s = ((h⁻¹ ^ n : ℝ) : ℂ) * (((k (h * s) * (h * s) ^ n : ℝ) : ℂ) *
        cexp (I * ((h * s * (a / h) : ℝ) : ℂ))) := fun s => by
      have h7 : h * s * (a / h) = s * a := by field_simp
      have h8 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      simp only [G, h7]
      push_cast
      rw [mul_pow, inv_pow]
      field_simp
    rw [integral_congr_ae (.of_forall h6), integral_const_mul, h5, Complex.real_smul]
    push_cast; ring
  rw [Lam, setIntegral_congr_fun measurableSet_Ioi h1, h2, h4, Qsm]
  simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, zero_div, zero_sub]
  ring

/-! ### Integrals over parameters -/

/-- `𝓛` commutes with integrals over a parameter (Fubini).  The bound is needed only where
`k(hs) ≠ 0` can hold. -/
theorem Lam_integral_of_bound (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [SFinite μ] {W : ℝ → X → ℂ}
    (hm : AEStronglyMeasurable (Function.uncurry W) (volume.prod μ))
    (hi : ∀ s, Integrable (W s) μ) {B : X → ℝ} (hB : Integrable B μ)
    (hb : ∀ s, 0 < s → h * s < t₀ → ∀ p, ‖W s p - W (-s) p‖ ≤ s * B p) :
    LamInt k h (fun s => ∫ p, W s p ∂μ) ∧ Integrable (fun p => Lam k h fun s => W s p) μ ∧
      Lam k h (fun s => ∫ p, W s p ∂μ) = ∫ p, Lam k h (fun s => W s p) ∂μ := by
  have hkh : Integrable fun s => k (h * s) := hk.integrable.comp_mul_left' hh.ne'
  have hkc := hk.continuous
  let F : ℝ → X → ℂ := fun s p => ((k (h * s) / s : ℝ) : ℂ) * (W s p - W (-s) p)
  have hac : ((volume.restrict (Ioi (0 : ℝ))).prod μ) ≪ volume.prod μ :=
    Measure.restrict_le_self.absolutelyContinuous.prod .rfl
  have hm2 : AEStronglyMeasurable (fun z : ℝ × X => W (-z.1) z.2) (volume.prod μ) :=
    hm.comp_measurePreserving ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id μ))
  have hFm : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul ((hm.sub hm2).mono_ac hac)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine Integrable.mono' ((hkh.norm.integrableOn (s := Ioi (0 : ℝ))).mul_prod hB.norm) hFm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))))] with z hz
    obtain ⟨s, p⟩ := z
    have hs0 : 0 < s := hz
    simp only [Function.uncurry_apply_pair, F]
    rcases lt_or_ge (h * s) t₀ with h1 | h1
    · rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg hs0.le]
      calc ‖k (h * s)‖ / s * ‖W s p - W (-s) p‖ ≤ ‖k (h * s)‖ / s * (s * ‖B p‖) := by
            gcongr
            exact (hb s hs0 h1 p).trans (by gcongr; exact Real.le_norm_self _)
        _ = ‖k (h * s)‖ * ‖B p‖ := by field_simp
    · rw [hk.supp _ (h1.trans (le_abs_self _))]; simp
  have h1 : ∀ s : ℝ, ((k (h * s) / s : ℝ) : ℂ) * (∫ p, W s p ∂μ - ∫ p, W (-s) p ∂μ) =
      ∫ p, F s p ∂μ := fun s => by
    rw [← integral_sub (hi s) (hi (-s)), ← integral_const_mul]
  have h2 : Integrable (fun p => ∫ s in Ioi (0 : ℝ), F s p) μ := hF.integral_prod_right
  refine ⟨hF.integral_prod_left.congr (.of_forall fun s => (h1 s).symm),
    ((hi 0).div_const 2).sub (h2.const_mul (2 * Real.pi * I)⁻¹), ?_⟩
  have h3 : ∫ p, Lam k h (fun s => W s p) ∂μ =
      ∫ p, (W 0 p / 2 - (2 * Real.pi * I)⁻¹ * ∫ s in Ioi (0 : ℝ), F s p) ∂μ := rfl
  rw [h3, integral_sub ((hi 0).div_const 2) (h2.const_mul _), integral_div, integral_const_mul,
    ← integral_integral_swap hF, Lam]
  simp_rw [h1]

section Param
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {a : X → ℝ}

theorem integrable_mul_cexp (ha : AEMeasurable a μ) (hf : Integrable f μ) (s : ℝ) :
    Integrable (fun p => f p * cexp (I * ((s * a p : ℝ) : ℂ))) μ := by
  refine hf.mul_bdd (c := 1) ?_ (.of_forall fun p => (norm_cexp_I_mul _).le)
  have hc : Continuous fun x : ℝ => cexp (I * ((s * x : ℝ) : ℂ)) := by fun_prop
  exact hc.comp_aestronglyMeasurable ha.aestronglyMeasurable

theorem aestronglyMeasurable_mul_cexp [SFinite μ] (ha : AEMeasurable a μ)
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : ℝ × X => f z.2 * cexp (I * ((z.1 * a z.2 : ℝ) : ℂ)))
      (volume.prod μ) := by
  refine hf.comp_snd.mul ?_
  exact Complex.continuous_exp.comp_aestronglyMeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable
      (measurable_fst.aemeasurable.mul ha.comp_snd)).const_mul I).aestronglyMeasurable

/-- `𝓛` commutes with integrals, with the existence of all integrals. -/
theorem Lam_integral_aux (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ) :
    LamInt k h (fun s => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) ∧
      Integrable (fun p => f p * (gSm k (a p / h) : ℝ)) μ ∧
      Lam k h (fun s => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) =
        ∫ p, f p * (gSm k (a p / h) : ℝ) ∂μ := by
  have h1 := Lam_integral_of_bound hk hh μ
    (W := fun s p => f p * cexp (I * ((s * a p : ℝ) : ℂ))) (B := fun p => 2 * ‖(a p : ℂ) * f p‖)
    (aestronglyMeasurable_mul_cexp ha hf.1) (integrable_mul_cexp ha hf) (hfa.norm.const_mul 2)
    fun s hs _ p => by
      rw [← mul_sub, neg_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_cexp_sub_cexp_neg_le (s * a p))
        (norm_nonneg _)).trans_eq ?_
      rw [abs_mul, abs_of_pos hs, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  simpa only [Lam_const_mul, Lam_exp k hh] using h1

/-- **Rule (d) of P15.**  `𝓛[∫ f(p) e^{isa(p)} dp] = ∫ f(p) g(a(p)/h) dp`. -/
theorem Lam_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ) :
    Lam k h (fun s => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) =
      ∫ p, f p * (gSm k (a p / h) : ℝ) ∂μ :=
  (Lam_integral_aux hk hh ha hf hfa).2.2

theorem lamInt_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ) :
    LamInt k h (fun s => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) :=
  (Lam_integral_aux hk hh ha hf hfa).1

/-- `𝓛` of `s^{n+1} ∫ f(p) e^{isa(p)} dp`, with the existence of all integrals.  Here `a f` need not
be integrable. -/
theorem Lam_pow_integral_aux (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (n : ℕ) :
    LamInt k h (fun s => (s : ℂ) ^ (n + 1) * ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) ∧
      Integrable (fun p => f p * Qsm k n (a p / h)) μ ∧
      Lam k h (fun s => (s : ℂ) ^ (n + 1) * ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) =
        ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) * ∫ p, f p * Qsm k n (a p / h) ∂μ := by
  have h1 := Lam_integral_of_bound hk hh μ
    (W := fun s p => (s : ℂ) ^ (n + 1) * (f p * cexp (I * ((s * a p : ℝ) : ℂ))))
    (B := fun p => 2 * (t₀ / h) ^ n * ‖f p‖)
    ((Measurable.aestronglyMeasurable (by fun_prop)).mul (aestronglyMeasurable_mul_cexp ha hf.1))
    (fun s => (integrable_mul_cexp ha hf s).const_mul _) (hf.norm.const_mul _)
    fun s hs hst p => by
      have hst' : s ≤ t₀ / h := by rw [le_div_iff₀ hh]; linarith
      have e1 : ∀ r : ℝ, ‖(r : ℂ) ^ (n + 1) * (f p * cexp (I * ((r * a p : ℝ) : ℂ)))‖ =
          |r| ^ (n + 1) * ‖f p‖ := fun r => by
        rw [norm_mul, norm_mul, norm_cexp_I_mul, norm_pow, Complex.norm_real, mul_one,
          Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans ?_
      rw [e1, e1, abs_neg, abs_of_pos hs, pow_succ]
      calc s ^ n * s * ‖f p‖ + s ^ n * s * ‖f p‖ = s * (2 * s ^ n * ‖f p‖) := by ring
        _ ≤ s * (2 * (t₀ / h) ^ n * ‖f p‖) := by gcongr
  have h2 : ∀ p, Lam k h (fun s => (s : ℂ) ^ (n + 1) * (f p * cexp (I * ((s * a p : ℝ) : ℂ)))) =
      ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) * (f p * Qsm k n (a p / h)) := fun p => by
    simp_rw [mul_left_comm _ (f p)]
    rw [Lam_const_mul, Lam_pow_exp hk hh]
  simp only [h2, integral_const_mul] at h1
  refine ⟨h1.1, ?_, h1.2.2⟩
  have hne : ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (inv_pos.2 hh) _).ne'
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hne) _).1 h1.2.1

/-- `𝓛[s^{n+1} ∫ f(p) e^{isa(p)} dp] = h^{-(n+1)} ∫ f(p) Q_{n+1}(a(p)/h) dp`. -/
theorem Lam_pow_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (n : ℕ) :
    Lam k h (fun s => (s : ℂ) ^ (n + 1) * ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) =
      ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) * ∫ p, f p * Qsm k n (a p / h) ∂μ :=
  (Lam_pow_integral_aux hk hh ha hf n).2.2

/-- The integral in `𝓛[s^n ∫ f(p) e^{isa(p)} dp]` exists for every `n`. -/
theorem lamInt_pow_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ)
    (n : ℕ) :
    LamInt k h (fun s => (s : ℂ) ^ n * ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) := by
  cases n with
  | zero => simpa using lamInt_integral hk hh ha hf hfa
  | succ n => exact (Lam_pow_integral_aux hk hh ha hf n).1

/-! ### Derivatives: the energy -/

theorem hasDerivAt_integral_cexp (ha : AEMeasurable a μ) (hf : Integrable f μ)
    (hfa : Integrable (fun p => (a p : ℂ) * f p) μ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ)
      (I * ∫ p, (a p : ℂ) * f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) s := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s)
    (F := fun (s : ℝ) p => f p * cexp (I * ((s * a p : ℝ) : ℂ)))
    (F' := fun s p => I * ((a p : ℂ) * f p * cexp (I * ((s * a p : ℝ) : ℂ))))
    (bound := fun p => ‖(a p : ℂ) * f p‖) (s := univ) univ_mem
    (.of_forall fun s => (integrable_mul_cexp ha hf s).1) (integrable_mul_cexp ha hf s)
    ((integrable_mul_cexp ha hfa s).1.const_mul I)
    (.of_forall fun p s _ => by
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul _ (cexp _), norm_cexp_I_mul, mul_one])
    hfa.norm (.of_forall fun p s _ => by
      have h1 : HasDerivAt (fun s : ℝ => I * ((s * a p : ℝ) : ℂ)) (I * (a p : ℂ)) s := by
        have := (((hasDerivAt_id s).mul_const (a p)).ofReal_comp).const_mul I
        simpa using this
      refine (h1.cexp.const_mul (f p)).congr_deriv ?_
      ring)).2
  rwa [integral_const_mul] at this

theorem hasDerivAt_pow_mul_integral_cexp (ha : AEMeasurable a μ) (hf : Integrable f μ)
    (hfa : Integrable (fun p => (a p : ℂ) * f p) μ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ n * ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ)
      (n * (s : ℂ) ^ (n - 1) * (∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) +
        (s : ℂ) ^ n * (I * ∫ p, (a p : ℂ) * f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ n) (n * (s : ℂ) ^ (n - 1)) s := by
    simpa using (hasDerivAt_pow n (s : ℂ)).comp_ofReal
  exact h1.mul (hasDerivAt_integral_cexp ha hf hfa s)

/-- `𝓛[-i∂_s ∫ f(p) e^{isa(p)} dp] = ∫ f(p) a(p) g(a(p)/h) dp`. -/
theorem Lam_deriv_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ)
    (hfaa : Integrable (fun p => (a p : ℂ) * ((a p : ℂ) * f p)) μ) :
    Lam k h (fun s => -I * deriv (fun s : ℝ => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) s) =
      ∫ p, (a p : ℂ) * f p * (gSm k (a p / h) : ℝ) ∂μ := by
  rw [← Lam_integral hk hh ha hfa hfaa]
  congr 1
  funext s
  rw [(hasDerivAt_integral_cexp ha hf hfa s).deriv, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

/-- `𝓛[-i∂_s (s^{n+1} w)] = 𝓛[s^{n+1} (-iw')] - i(n+1) 𝓛[s^n w]` for `w(s) = ∫ f(p) e^{isa(p)} dp`:
the first term is `h^{-(n+1)} ∫ f a Q_{n+1}(a/h)`. -/
theorem Lam_deriv_pow_integral (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) [SFinite μ]
    (ha : AEMeasurable a μ) (hf : Integrable f μ) (hfa : Integrable (fun p => (a p : ℂ) * f p) μ)
    (n : ℕ) :
    Lam k h (fun s => -I * deriv (fun s : ℝ => (s : ℂ) ^ (n + 1) *
        ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) s) =
      ((h⁻¹ ^ (n + 1) : ℝ) : ℂ) * ∫ p, (a p : ℂ) * f p * Qsm k n (a p / h) ∂μ -
        I * (n + 1) * Lam k h (fun s => (s : ℂ) ^ n *
          ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ) := by
  have h1 := Lam_pow_integral_aux hk hh ha hfa n
  rw [← h1.2.2, ← Lam_const_mul, ← Lam_sub h1.1
    ((lamInt_pow_integral hk hh ha hf hfa n).const_mul _)]
  congr 1
  funext s
  rw [(hasDerivAt_pow_mul_integral_cexp ha hf hfa (n + 1) s).deriv, Nat.add_sub_cancel]
  generalize ∫ p, (a p : ℂ) * f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ = J₁
  generalize ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ = J₂
  push_cast
  linear_combination (-(s : ℂ) ^ (n + 1) * J₁) * I_mul_I

end Param

/-! ### Splitting into short and longer times -/

/-- `𝓛_S[w]`: the functional `𝓛` with `k(hs) wc(s/S)` instead of `k(hs)`. -/
def LamS (k wc : ℝ → ℝ) (h S : ℝ) (w : ℝ → ℂ) : ℂ :=
  w 0 / 2 - (2 * Real.pi * I)⁻¹ *
    ∫ s in Ioi (0 : ℝ), ((k (h * s) * wc (s / S) / s : ℝ) : ℂ) * (w s - w (-s))

/-- **Rule (c) of P15.**  For an even cut-off `wc` with `wc = 1` on `[-1,1]`:
`𝓛[w] = 𝓛_S[w] - (2πi)⁻¹ ∫_ℝ k(hs)(1 - wc(s/S)) s⁻¹ w(s) ds`. -/
theorem Lam_split (hk : IsSmoother t₀ k) {wc : ℝ → ℝ} (hwc : Continuous wc)
    (hwce : ∀ t, wc (-t) = wc t) (hwc1 : ∀ t, |t| ≤ 1 → wc t = 1) {h : ℝ} (hh : 0 < h) {S : ℝ}
    (hS : 0 < S) {w : ℝ → ℂ} (hw : Continuous w) (hwi : LamInt k h w) :
    Lam k h w = LamS k wc h S w - (2 * Real.pi * I)⁻¹ *
      ∫ s, ((k (h * s) * (1 - wc (s / S)) * s⁻¹ : ℝ) : ℂ) * w s := by
  have hkc := hk.continuous
  let G : ℝ → ℂ := fun s => ((k (h * s) * (1 - wc (s / S)) * s⁻¹ : ℝ) : ℂ) * w s
  have hGm : AEStronglyMeasurable G :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul hw.aestronglyMeasurable
  let G' : ℝ → ℂ := fun s => ((k (h * s) * (1 - wc (s / S)) * S⁻¹ : ℝ) : ℂ) * w s
  have hG'i : Integrable G' := by
    have hc : Continuous G' := by simp only [G']; fun_prop
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    refine HasCompactSupport.intro (isCompact_Icc (a := -(t₀ / h)) (b := t₀ / h)) fun s hs => ?_
    rw [hk.supp, zero_mul, zero_mul, Complex.ofReal_zero]
    by_contra hc
    refine hs (abs_le.1 ?_)
    rw [not_le, abs_mul, abs_of_pos hh] at hc
    rw [le_div_iff₀ hh]; linarith
  have hGi : Integrable G := by
    refine hG'i.mono hGm (.of_forall fun s => ?_)
    simp only [G, G', norm_mul, Complex.norm_real]
    rcases le_or_gt |s / S| 1 with h1 | h1
    · simp [hwc1 _ h1]
    · rw [abs_div, abs_of_pos hS, one_lt_div hS] at h1
      gcongr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hS]
      gcongr
  have h2 : ∫ s in Ioi (0 : ℝ), (G s + G (-s)) = ∫ s, G s := by
    have h3 := integral_even_line (f := fun s => G s + G (-s)) fun s => by
      rw [neg_neg, add_comm]
    rw [integral_add hGi hGi.comp_neg, integral_neg_eq_self G volume, ← two_smul ℝ] at h3
    exact ((smul_right_injective ℂ (two_ne_zero (α := ℝ))) h3).symm
  have h4 : ∀ s, ((k (h * s) * wc (s / S) / s : ℝ) : ℂ) * (w s - w (-s)) =
      ((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s)) - (G s + G (-s)) := fun s => by
    simp only [G, mul_neg, hk.even, neg_div, hwce, inv_neg]
    push_cast; ring
  have hsum : IntegrableOn (fun s => G s + G (-s)) (Ioi 0) := (hGi.add hGi.comp_neg).integrableOn
  rw [LamS, Lam]
  simp_rw [h4]
  rw [integral_sub hwi hsum, h2]
  ring

/-- **The bound for short times.**  If `‖w(s) - w(-s)‖ ≤ s b(s)` for `0 < s ≤ 2S`, then
`|𝓛_S[w]| ≤ ½|w(0)| + A ∫_0^{2S} b`, where `A` depends on `k` and `wc` only. -/
theorem norm_LamS_le (hk : IsSmoother t₀ k) {wc : ℝ → ℝ} (hwc : Continuous wc)
    (hwc2 : ∀ t, 2 ≤ |t| → wc t = 0) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (h S : ℝ), 0 < S → ∀ (w : ℝ → ℂ)
      (b : ℝ → ℝ), IntegrableOn b (Ioc 0 (2 * S)) →
      (∀ s ∈ Ioc 0 (2 * S), ‖w s - w (-s)‖ ≤ s * b s) →
      ‖LamS k wc h S w‖ ≤ ‖w 0‖ / 2 + A * ∫ s in Ioc 0 (2 * S), b s := by
  obtain ⟨A₁, hA₁, h1⟩ := hk.exists_bound
  have hc : HasCompactSupport wc := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx => hwc2 x ?_
    by_contra h
    exact hx (abs_le.1 (not_le.1 h).le)
  obtain ⟨A₂, h2⟩ := hc.exists_bound_of_continuous hwc
  have hA₂ : 0 ≤ A₂ := (norm_nonneg _).trans (h2 0)
  refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * (A₁ * A₂), by positivity, fun h S hS w b hb hw => ?_⟩
  have h3 : ∀ s ∈ Ioi (0 : ℝ), ‖((k (h * s) * wc (s / S) / s : ℝ) : ℂ) * (w s - w (-s))‖ ≤
      (Ioc 0 (2 * S)).indicator (fun s => A₁ * A₂ * b s) s := by
    intro s hs
    have hs0 : 0 < s := hs
    by_cases h4 : s ≤ 2 * S
    · rw [indicator_of_mem (show s ∈ Ioc 0 (2 * S) from ⟨hs0, h4⟩), norm_mul, Complex.norm_real,
        norm_div, norm_mul, Real.norm_of_nonneg hs0.le]
      calc ‖k (h * s)‖ * ‖wc (s / S)‖ / s * ‖w s - w (-s)‖ ≤ A₁ * A₂ / s * (s * b s) := by
            gcongr
            · exact h1 _
            · exact h2 _
            · exact hw s ⟨hs0, h4⟩
        _ = A₁ * A₂ * b s := by field_simp
    · rw [indicator_of_notMem (show s ∉ Ioc 0 (2 * S) from fun h5 => h4 h5.2), hwc2]
      · simp
      · rw [abs_div, abs_of_pos hs0, abs_of_pos hS, le_div_iff₀ hS]; exact (not_le.1 h4).le
  have h5 : IntegrableOn ((Ioc 0 (2 * S)).indicator fun s => A₁ * A₂ * b s) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (hb.const_mul _)).integrableOn
  have h6 := norm_integral_le_of_norm_le h5 (ae_restrict_of_forall_mem measurableSet_Ioi h3)
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioi_self), integral_const_mul] at h6
  rw [LamS]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_div]; simp) ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- The bound for all times: `|𝓛[w]| ≤ ½|w(0)| + A ∫_0^{t₀/h} b` if `‖w(s) - w(-s)‖ ≤ s b(s)`. -/
theorem norm_Lam_le (hk : IsSmoother t₀ k) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ), 0 < h → ∀ (w : ℝ → ℂ)
      (b : ℝ → ℝ), IntegrableOn b (Ioc 0 (t₀ / h)) →
      (∀ s ∈ Ioc 0 (t₀ / h), ‖w s - w (-s)‖ ≤ s * b s) →
      ‖Lam k h w‖ ≤ ‖w 0‖ / 2 + A * ∫ s in Ioc 0 (t₀ / h), b s := by
  obtain ⟨A₁, hA₁, h1⟩ := hk.exists_bound
  refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * A₁, by positivity, fun h hh w b hb hw => ?_⟩
  have h3 : ∀ s ∈ Ioi (0 : ℝ), ‖((k (h * s) / s : ℝ) : ℂ) * (w s - w (-s))‖ ≤
      (Ioc 0 (t₀ / h)).indicator (fun s => A₁ * b s) s := by
    intro s hs
    have hs0 : 0 < s := hs
    by_cases h4 : s ≤ t₀ / h
    · rw [indicator_of_mem (show s ∈ Ioc 0 (t₀ / h) from ⟨hs0, h4⟩), norm_mul, Complex.norm_real,
        norm_div, Real.norm_of_nonneg hs0.le]
      calc ‖k (h * s)‖ / s * ‖w s - w (-s)‖ ≤ A₁ / s * (s * b s) := by
            gcongr
            · exact h1 _
            · exact hw s ⟨hs0, h4⟩
        _ = A₁ * b s := by field_simp
    · rw [indicator_of_notMem (show s ∉ Ioc 0 (t₀ / h) from fun h5 => h4 h5.2), hk.supp]
      · simp
      · rw [not_le, div_lt_iff₀ hh] at h4
        rw [abs_of_pos (by positivity)]; linarith
  have h5 : IntegrableOn ((Ioc 0 (t₀ / h)).indicator fun s => A₁ * b s) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (hb.const_mul _)).integrableOn
  have h6 := norm_integral_le_of_norm_le h5 (ae_restrict_of_forall_mem measurableSet_Ioi h3)
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioi_self), integral_const_mul] at h6
  rw [Lam]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_div]; simp) ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

end Op

end NextOrder

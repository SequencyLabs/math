module

public import NextOrder.Short.Radial

/-!
# The explicit terms: linearity, and terms far from the energy surface

First half of node P20 of `notes/plan/PACKETS.md`.  All terms of `uAns` have the form
`s^n ∫ χ(p) f(p) e^{is(m(p)-u)} dp` (`wv`, `wvL`) with a fixed Schwartz function `f`.

* `LamL`, `LamD`: `w ↦ 𝓛[w]` and `w ↦ 𝓛[-i∂_s w]` as linear maps on `C²`.
* `Par K v₀`: the parameters `u ∈ [v₀, K²-1]`, `h ∈ (0,1]`.  Estimates that are uniform in the
  parameters are written as `F =O[⊤] fun q => q.h ^ N`.
* `TL`, `TD`: `𝓛` and `𝓛[-i∂_s ·]` of the term with `s^n` and `f`.
* `TL_junk`, `TD_junk`, `TD_junk_one`: if `|m - u| ≥ c > 0` where `χf ≠ 0`, the term is `O(h^N)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Asymptotics
open Kinetic (Pos toTest)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op.Expl

variable {d : ℕ} {t₀ : ℝ} {k : ℝ → ℝ}

/-! ## The functional `𝓛` as a linear map -/

/-- The functions of the time that occur: `C²`. -/
def C2fun : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | ContDiff ℝ 2 w}
  add_mem' h₁ h₂ := ContDiff.add (mem_ofPred.1 h₁) (mem_ofPred.1 h₂)
  zero_mem' := mem_ofPred.2 contDiff_const
  smul_mem' c w h := by
    rw [mem_ofPred] at h ⊢
    exact h.const_smul c

theorem mem_C2fun {w : ℝ → ℂ} : w ∈ C2fun ↔ ContDiff ℝ 2 w := mem_ofPred

theorem lamInt_of_contDiff (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 1 w) : LamInt k h w :=
  lamInt_of_hasDerivAt hk hh (fun s => (hw.differentiable (by simp) s).hasDerivAt)
    (hw.continuous_deriv le_rfl)

/-- `𝓛` as a linear map. -/
def LamL (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) : C2fun →ₗ[ℂ] ℂ where
  toFun w := Lam k h w
  map_add' w₁ w₂ := Lam_add (lamInt_of_contDiff hk hh ((mem_C2fun.1 w₁.2).of_le (by norm_num)))
    (lamInt_of_contDiff hk hh ((mem_C2fun.1 w₂.2).of_le (by norm_num)))
  map_smul' c w := Lam_const_mul k h w c

theorem contDiff_deriv_of_mem {w : ℝ → ℂ} (hw : w ∈ C2fun) :
    ContDiff ℝ 1 fun s => -I * deriv w s := by
  have h1 := mem_C2fun.1 hw
  exact contDiff_const.mul (ContDiff.deriv' (n := 1) h1)

/-- `w ↦ 𝓛[-i∂_s w]` as a linear map. -/
def LamD (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) : C2fun →ₗ[ℂ] ℂ where
  toFun w := Lam k h fun s => -I * deriv (w : ℝ → ℂ) s
  map_add' w₁ w₂ := by
    rw [← Lam_add (lamInt_of_contDiff hk hh (contDiff_deriv_of_mem w₁.2))
      (lamInt_of_contDiff hk hh (contDiff_deriv_of_mem w₂.2))]
    congr 1
    funext s
    have h1 : ContDiff ℝ 2 (w₁ : ℝ → ℂ) := mem_C2fun.1 w₁.2
    have h2 : ContDiff ℝ 2 (w₂ : ℝ → ℂ) := mem_C2fun.1 w₂.2
    rw [Submodule.coe_add, deriv_add (h1.differentiable (by simp) s)
      (h2.differentiable (by simp) s), mul_add]
  map_smul' c w := by
    have h1 : ContDiff ℝ 2 (w : ℝ → ℂ) := mem_C2fun.1 w.2
    rw [RingHom.id_apply, smul_eq_mul, ← Lam_const_mul]
    congr 1
    funext s
    rw [Submodule.coe_smul, deriv_const_smul c (h1.differentiable (by simp) s), smul_eq_mul]
    ring

theorem contDiff_integral_cexp {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (ha : AEMeasurable a μ) {C : ℝ} (hC : ∀ p, |a p| ≤ C) (j : ℕ) : ∀ {f : X → ℂ},
      Integrable f μ → ContDiff ℝ j fun s : ℝ => ∫ p, f p * cexp (I * ((s * a p : ℝ) : ℂ)) ∂μ := by
  have hi : ∀ {f : X → ℂ}, Integrable f μ → Integrable (fun p => (a p : ℂ) * f p) μ := fun hf =>
    hf.bdd_mul (c := C) (measurable_ofReal.comp_aemeasurable ha).aestronglyMeasurable
      (.of_forall fun p => by rw [Complex.norm_real]; exact hC p)
  induction j with
  | zero =>
    intro f hf
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_integral_cexp ha hf (hi hf) s).continuousAt)
  | succ j ih =>
    intro f hf
    have hd := hasDerivAt_integral_cexp ha hf (hi hf)
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hd s).deriv]
    exact contDiff_const.mul (ih (hi hf))

/-! ## The terms of the ansatz -/

section Terms
variable {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ))

include hm in
theorem abs_symbol_sub_le (u : ℝ) (p : Pos d) : |m p - u| ≤ B 0 + |u| :=
  (abs_sub _ _).trans (by gcongr; exact hm.abs_le p)

include hm in
theorem aemeasurable_symbol_sub (u : ℝ) : AEMeasurable (fun p => m p - u) :=
  (hm.smooth.continuous.sub continuous_const).measurable.aemeasurable

theorem integrable_mul_schwartz (f : 𝓢(Pos d, ℂ)) : Integrable fun p => χ p * f p := by
  have h : Integrable f := f.integrable
  exact h.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 χ) χ.continuous.aestronglyMeasurable
    (.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ χ p)

/-- `s^n ∫ χ(p) f(p) e^{is(m(p)-u)} dp`. -/
def wv (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (u : ℝ) (n : ℕ) (f : 𝓢(Pos d, ℂ)) (s : ℝ) : ℂ :=
  (s : ℂ) ^ n * ∫ p, χ p * f p * cexp (I * ((s * (m p - u) : ℝ) : ℂ))

/-- `wv` as a linear map. -/
def wvL (u : ℝ) (n : ℕ) : 𝓢(Pos d, ℂ) →ₗ[ℂ] C2fun where
  toFun f := ⟨wv m χ u n f, mem_C2fun.2 <| (Complex.ofRealCLM.contDiff.pow n).mul
    (contDiff_integral_cexp (aemeasurable_symbol_sub hm u) (abs_symbol_sub_le hm u) 2
      (integrable_mul_schwartz χ f))⟩
  map_add' f g := by
    ext s
    have h1 := integrable_mul_cexp (aemeasurable_symbol_sub hm u) (integrable_mul_schwartz χ f) s
    have h2 := integrable_mul_cexp (aemeasurable_symbol_sub hm u) (integrable_mul_schwartz χ g) s
    simp only [wv, Submodule.coe_add, Pi.add_apply]
    rw [← mul_add, ← integral_add h1 h2]
    congr 1
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [add_apply]; ring
  map_smul' c f := by
    ext s
    simp only [wv, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm c, ← integral_const_mul c]
    congr 1
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [smul_apply, smul_eq_mul]; ring

end Terms

/-! ## Parameters and orders -/

/-- The parameters `u = U(x) ∈ [v₀, K²-1]` and `h ∈ (0,1]`. -/
structure Par (K v₀ : ℝ) where
  u : ℝ
  h : ℝ
  lo : v₀ ≤ u
  hi : u ≤ K ^ 2 - 1
  pos : 0 < h
  le : h ≤ 1

/-- Bounds by powers of `h`, uniformly in the parameters. -/
theorem isBigO_of_le {ι : Type*} {F : ι → ℂ} {η : ι → ℝ} {N : ℕ} (A : ℝ)
    (h : ∀ q, ‖F q‖ ≤ A * η q ^ N) : F =O[⊤] fun q => η q ^ N :=
  isBigO_top.2 ⟨|A|, fun q => (h q).trans ((le_abs_self _).trans_eq (by
    rw [abs_mul, Real.norm_eq_abs]))⟩

section Junk
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}

/-- `𝓛` of `s^n ∫ χ f e^{is(m-u)}`. -/
def TL (hk : IsSmoother t₀ k) (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (q : Par K v₀) (n : ℕ) :
    𝓢(Pos d, ℂ) →ₗ[ℂ] ℂ := (LamL hk q.pos).comp (wvL hm χ q.u n)

/-- `𝓛` of `-i∂_s (s^n ∫ χ f e^{is(m-u)})`. -/
def TD (hk : IsSmoother t₀ k) (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (q : Par K v₀) (n : ℕ) :
    𝓢(Pos d, ℂ) →ₗ[ℂ] ℂ := (LamD hk q.pos).comp (wvL hm χ q.u n)

variable (hk : IsSmoother t₀ k) (hm : CbB 1 B m)

theorem TL_apply (q : Par K v₀) (n : ℕ) (f : 𝓢(Pos d, ℂ)) :
    TL hk hm χ q n f = Lam k q.h (wv m χ q.u n f) := rfl

theorem TD_apply (q : Par K v₀) (n : ℕ) (f : 𝓢(Pos d, ℂ)) :
    TD hk hm χ q n f = Lam k q.h fun s => -I * deriv (wv m χ q.u n f) s := rfl

include hm in
theorem integrable_symbol_mul (u : ℝ) {f : Pos d → ℂ} (hf : Integrable f) :
    Integrable fun p => ((m p - u : ℝ) : ℂ) * f p :=
  hf.bdd_mul (c := B 0 + |u|)
    (measurable_ofReal.comp_aemeasurable (aemeasurable_symbol_sub hm u)).aestronglyMeasurable
    (.of_forall fun p => by rw [Complex.norm_real]; exact abs_symbol_sub_le hm u p)

theorem TL_zero (q : Par K v₀) (f : 𝓢(Pos d, ℂ)) :
    TL hk hm χ q 0 f = ∫ p, χ p * f p * (gSm k ((m p - q.u) / q.h) : ℝ) := by
  have hf := integrable_mul_schwartz χ f
  rw [TL_apply, ← Lam_integral hk q.pos (aemeasurable_symbol_sub hm q.u) hf
    (integrable_symbol_mul hm q.u hf)]
  congr 1; funext s; simp [wv]

theorem TD_zero (q : Par K v₀) (f : 𝓢(Pos d, ℂ)) :
    TD hk hm χ q 0 f =
      ∫ p, ((m p - q.u : ℝ) : ℂ) * (χ p * f p) * (gSm k ((m p - q.u) / q.h) : ℝ) := by
  have hf := integrable_mul_schwartz χ f
  have hf1 := integrable_symbol_mul hm q.u hf
  have h1 : wv m χ q.u 0 f = fun s : ℝ =>
      ∫ p, χ p * f p * cexp (I * ((s * (m p - q.u) : ℝ) : ℂ)) := by
    funext s; simp [wv]
  rw [TD_apply, h1]
  exact Lam_deriv_integral hk q.pos (aemeasurable_symbol_sub hm q.u) hf hf1
    (integrable_symbol_mul hm q.u hf1)

theorem TL_succ (q : Par K v₀) (n : ℕ) (f : 𝓢(Pos d, ℂ)) :
    TL hk hm χ q (n + 1) f = ((q.h⁻¹ ^ (n + 1) : ℝ) : ℂ) *
      ∫ p, χ p * f p * Qsm k n ((m p - q.u) / q.h) :=
  Lam_pow_integral hk q.pos (aemeasurable_symbol_sub hm q.u) (integrable_mul_schwartz χ f) n

theorem TD_succ (q : Par K v₀) (n : ℕ) (f : 𝓢(Pos d, ℂ)) :
    TD hk hm χ q (n + 1) f = ((q.h⁻¹ ^ (n + 1) : ℝ) : ℂ) *
      (∫ p, ((m p - q.u : ℝ) : ℂ) * (χ p * f p) * Qsm k n ((m p - q.u) / q.h)) -
        I * (n + 1) * TL hk hm χ q n f :=
  Lam_deriv_pow_integral hk q.pos (aemeasurable_symbol_sub hm q.u) (integrable_mul_schwartz χ f)
    (integrable_symbol_mul hm q.u (integrable_mul_schwartz χ f)) n

/-- An integral over the region where the weight `G(a/h)` is small. -/
theorem integral_far_le {f G : Pos d → ℂ} (hf : Integrable f) {C : ℝ}
    (h : ∀ p, f p ≠ 0 → ‖G p‖ ≤ C) : ‖∫ p, f p * G p‖ ≤ (∫ p, ‖f p‖) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const C) (.of_forall fun p => ?_)
  rw [norm_mul]
  by_cases h0 : f p = 0
  · simp [h0]
  · gcongr; exact h p h0

include hm in
theorem integral_symbol_mul_le (q : Par K v₀) (hv : 0 < v₀) {f : Pos d → ℂ} (hf : Integrable f) :
    ∫ p, ‖((m p - q.u : ℝ) : ℂ) * f p‖ ≤ (B 0 + K ^ 2) * ∫ p, ‖f p‖ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_symbol_mul hm q.u hf).norm (hf.norm.const_mul _) fun p => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (abs_symbol_sub_le hm q.u p).trans ?_
  have h1 := q.lo
  have h2 := q.hi
  rw [abs_of_pos (hv.trans_le h1)]
  linarith

theorem inv_pow_mul_pow (q : Par K v₀) (n N : ℕ) : q.h⁻¹ ^ n * q.h ^ (N + n) = q.h ^ N := by
  have := q.pos.ne'
  rw [pow_add, inv_pow]; field_simp

/-- **Junk lemma, first half.**  `𝓛[s^{n+1} ∫ χ f e^{isa}] = O(h^N)` if `|a| ≥ c` where `χf ≠ 0`. -/
theorem TL_junk (f : 𝓢(Pos d, ℂ)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p, χ p * f p ≠ 0 → ∀ q : Par K v₀, c ≤ |m p - q.u|) (n N : ℕ) :
    (fun q : Par K v₀ => TL hk hm χ q (n + 1) f) =O[⊤] fun q => q.h ^ N := by
  obtain ⟨A, hA, h1⟩ := Qsm_far hk n hc (N + (n + 1))
  refine isBigO_of_le ((∫ p, ‖χ p * f p‖) * A) fun q => ?_
  rw [TL_succ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := q.pos; positivity)]
  have h2 := integral_far_le (integrable_mul_schwartz χ f)
    (G := fun p => Qsm k n ((m p - q.u) / q.h)) fun p hp => h1 q.h q.pos _ (hf p hp q)
  calc _ ≤ q.h⁻¹ ^ (n + 1) * ((∫ p, ‖χ p * f p‖) * (A * q.h ^ (N + (n + 1)))) := by
        have := q.pos
        gcongr
    _ = (∫ p, ‖χ p * f p‖) * A * (q.h⁻¹ ^ (n + 1) * q.h ^ (N + (n + 1))) := by ring
    _ = _ := by rw [inv_pow_mul_pow]

include hk hm in
theorem TD_junk_aux (hv : 0 < v₀) (f : 𝓢(Pos d, ℂ)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p, χ p * f p ≠ 0 → ∀ q : Par K v₀, c ≤ |m p - q.u|) (n N : ℕ) :
    (fun q : Par K v₀ => ((q.h⁻¹ ^ (n + 1) : ℝ) : ℂ) *
      ∫ p, ((m p - q.u : ℝ) : ℂ) * (χ p * f p) * Qsm k n ((m p - q.u) / q.h)) =O[⊤]
      fun q => q.h ^ N := by
  obtain ⟨A, hA, h1⟩ := Qsm_far hk n hc (N + (n + 1))
  refine isBigO_of_le ((B 0 + K ^ 2) * (∫ p, ‖χ p * f p‖) * A) fun q => ?_
  have hi := integrable_mul_schwartz χ f
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := q.pos; positivity)]
  have h2 := integral_far_le (integrable_symbol_mul hm q.u hi)
    (G := fun p => Qsm k n ((m p - q.u) / q.h))
    fun p hp => h1 q.h q.pos _ (hf p (right_ne_zero_of_mul hp) q)
  have h3 := integral_symbol_mul_le hm q hv hi
  calc _ ≤ q.h⁻¹ ^ (n + 1) *
        (((B 0 + K ^ 2) * ∫ p, ‖χ p * f p‖) * (A * q.h ^ (N + (n + 1)))) := by
        have := q.pos
        gcongr
        exact h2.trans (by gcongr)
    _ = (B 0 + K ^ 2) * (∫ p, ‖χ p * f p‖) * A * (q.h⁻¹ ^ (n + 1) * q.h ^ (N + (n + 1))) := by ring
    _ = _ := by rw [inv_pow_mul_pow]

/-- **Junk lemma, second half.**  The same for `-i∂_s`, with `s^{n+2}`. -/
theorem TD_junk (hv : 0 < v₀) (f : 𝓢(Pos d, ℂ)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p, χ p * f p ≠ 0 → ∀ q : Par K v₀, c ≤ |m p - q.u|) (n N : ℕ) :
    (fun q : Par K v₀ => TD hk hm χ q (n + 2) f) =O[⊤] fun q => q.h ^ N := by
  simp only [TD_succ hk hm _ (n + 1) f]
  exact (TD_junk_aux hk hm hv f hc hf (n + 1) N).sub
    ((TL_junk hk hm f hc hf n N).const_mul_left _)

/-- The same with `s¹`; here the sign of `a` matters. -/
theorem TD_junk_one (hv : 0 < v₀) (f : 𝓢(Pos d, ℂ)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p, χ p * f p ≠ 0 → ∀ q : Par K v₀, c ≤ m p - q.u) (N : ℕ) :
    (fun q : Par K v₀ => TD hk hm χ q 1 f) =O[⊤] fun q => q.h ^ N := by
  simp only [TD_succ hk hm _ 0 f]
  refine (TD_junk_aux hk hm hv f hc (fun p hp q => (hf p hp q).trans (le_abs_self _)) 0 N).sub
    (IsBigO.const_mul_left ?_ _)
  obtain ⟨A, hA, h1⟩ := gSm_far_pos hk hc N
  refine isBigO_of_le ((∫ p, ‖χ p * f p‖) * A) fun q => ?_
  rw [TL_zero, mul_assoc]
  exact integral_far_le (integrable_mul_schwartz χ f) fun p hp => by
    rw [Complex.norm_real]; exact h1 q.h q.pos _ (hf p hp q)

end Junk

end NextOrder.Op.Expl

module

public import NextOrder.Short.Defs
public import NextOrder.Stub.K2
public import NextOrder.Stub.O1

/-!
# Radial integrals and one-dimensional limits

Node P19 of `notes/plan/PACKETS.md`.  `n = dos d` is the density of states, `g = gSm k`.

* `integral_radial`: `∫ F(|p|²) dp = ∫_0^∞ n(λ) F(λ) dλ`; `integral_ball_one`, `integral_ball_sub`.
* `integral_coord_radial`, `integral_coord_coord_radial`: isotropy.
* `pow_mul_integral_osc`: `s^l ∫ n e^{is(λ-w)} dλ = i^l ∫ n^{(l)} e^{is(λ-w)} dλ`.
* `integral_gRem_zero`, `integral_gRem_one`, `integral_deriv_deriv_gSm`: limits `h → 0` of integrals
  that contain `g((λ-w)/h)`, with the error.
* `nW d φ r`: the weight `λ^r n(λ) φ(λ)` with a cut-off `φ`, and its derivatives where `φ = 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op.Expl

variable {d : ℕ} {t₀ : ℝ} {k : ℝ → ℝ} {n : ℝ → ℝ}

/-! ## Polar coordinates and isotropy -/

/-- `∫ F(|p|²) dp = ∫_0^∞ n(λ) F(λ) dλ`, `n` the density of states. -/
theorem integral_radial (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) : ∫ p : Pos d, F (‖p‖ ^ 2) = ∫ y in Ioi (0 : ℝ), dos d y • F y := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Pos d) := inferInstance
  rw [integral_fun_norm_addHaar (volume : Measure (Pos d)) fun r : ℝ => F (r ^ 2),
    finrank_euclideanSpace_fin,
    ← integral_comp_rpow_Ioi_of_pos (g := fun y => dos d y • F y) (p := 2) two_pos,
    ← integral_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  simp only [smul_smul, Real.rpow_two]
  congr 1
  rw [dos, volB, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_natCast y (d - 1),
    ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le, Nat.cast_sub hd]
  have h1 : y * y ^ ((2 : ℕ) * ((d : ℝ) / 2 - 1)) = y ^ ((d : ℝ) - (1 : ℕ)) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1; push_cast; ring
  rw [← h1]; ring

/-- The reflection `p_j ↦ -p_j`. -/
def flipL (j : Fin d) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipL_apply (j i : Fin d) (p : Pos d) : flipL j p i = if i = j then -p i else p i := by
  unfold flipL
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = j <;> simp [h]

theorem integral_flip (j : Fin d) (f : Pos d → ℂ) : ∫ p, f (flipL j p) = ∫ p, f p :=
  (flipL j).measurePreserving.integral_comp (flipL j).toHomeomorph.measurableEmbedding f

/-- `∫ p_j F(|p|²) dp = 0`. -/
theorem integral_coord_radial (j : Fin d) (F : ℝ → ℂ) :
    ∫ p : Pos d, ((p j : ℝ) : ℂ) * F (‖p‖ ^ 2) = 0 := by
  have h := integral_flip j fun p : Pos d => ((p j : ℝ) : ℂ) * F (‖p‖ ^ 2)
  simp only [LinearIsometryEquiv.norm_map, flipL_apply, ite_true, ofReal_neg, neg_mul,
    integral_neg] at h
  exact self_eq_neg.1 h.symm

theorem integral_coord_coord_radial_ne {j l : Fin d} (hjl : l ≠ j) (F : ℝ → ℂ) :
    ∫ p : Pos d, ((p j : ℝ) : ℂ) * ((p l : ℝ) : ℂ) * F (‖p‖ ^ 2) = 0 := by
  have h := integral_flip j fun p : Pos d => ((p j : ℝ) : ℂ) * ((p l : ℝ) : ℂ) * F (‖p‖ ^ 2)
  simp only [LinearIsometryEquiv.norm_map, flipL_apply, ite_true, ofReal_neg, neg_mul,
    integral_neg, ite_eq_right hjl] at h
  exact self_eq_neg.1 h.symm

theorem integral_coord_sq_swap (j l : Fin d) (F : ℝ → ℂ) :
    ∫ p : Pos d, ((p j : ℝ) : ℂ) * ((p j : ℝ) : ℂ) * F (‖p‖ ^ 2) =
      ∫ p : Pos d, ((p l : ℝ) : ℂ) * ((p l : ℝ) : ℂ) * F (‖p‖ ^ 2) := by
  let e : Pos d ≃ₗᵢ[ℝ] Pos d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j l)
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    fun p : Pos d => ((p l : ℝ) : ℂ) * ((p l : ℝ) : ℂ) * F (‖p‖ ^ 2)
  have he : ∀ p : Pos d, e p l = p j := fun p => by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply]
  simpa only [LinearIsometryEquiv.norm_map, he] using h

/-- `∫ p_j p_l F(|p|²) dp = (δ_{jl}/d) ∫ |p|² F(|p|²) dp`. -/
theorem integral_coord_coord_radial (j l : Fin d) (F : ℝ → ℂ)
    (hF : ∀ i : Fin d, Integrable fun p : Pos d => ((p i : ℝ) : ℂ) * ((p i : ℝ) : ℂ) *
      F (‖p‖ ^ 2)) :
    ∫ p : Pos d, ((p j : ℝ) : ℂ) * ((p l : ℝ) : ℂ) * F (‖p‖ ^ 2) =
      if j = l then (d : ℂ)⁻¹ * ∫ p : Pos d, ((‖p‖ ^ 2 : ℝ) : ℂ) * F (‖p‖ ^ 2) else 0 := by
  split_ifs with h
  · subst h
    have hd : (d : ℂ) ≠ 0 := by
      have := Fin.pos j
      exact_mod_cast this.ne'
    rw [eq_inv_mul_iff_mul_eq₀ hd]
    have h1 : ∀ p : Pos d, ((‖p‖ ^ 2 : ℝ) : ℂ) * F (‖p‖ ^ 2) =
        ∑ i, ((p i : ℝ) : ℂ) * ((p i : ℝ) : ℂ) * F (‖p‖ ^ 2) := fun p => by
      rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [← ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => hF i]
    rw [Finset.sum_congr rfl fun i _ => integral_coord_sq_swap i j F]
    simp
  · exact integral_coord_coord_radial_ne (Ne.symm h) F

/-! ## Integrals over the line -/

theorem hasCompactSupport_iteratedDeriv (hc : HasCompactSupport n) (l : ℕ) :
    HasCompactSupport (iteratedDeriv l n) := by
  induction l with
  | zero => simpa using hc
  | succ l ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem contDiff_iteratedDeriv (hn : ContDiff ℝ ∞ n) (l : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv l n) := by
  induction l with
  | zero => simpa using hn
  | succ l ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.1 ih).2

/-- `s ∫ n e^{is(λ-w)} dλ = i ∫ n' e^{is(λ-w)} dλ`. -/
theorem mul_integral_osc (hn : ContDiff ℝ ∞ n) (hc : HasCompactSupport n) (w s : ℝ) :
    (s : ℂ) * ∫ y, (n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) =
      I * ∫ y, ((deriv n y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) := by
  have hn' : Continuous (deriv n) := (contDiff_infty_iff_deriv.1 hn).2.continuous
  have hd : ∀ y, HasDerivAt n (deriv n y) y := fun y =>
    ((contDiff_infty_iff_deriv.1 hn).1 y).hasDerivAt
  have hosc : Continuous fun y : ℝ => cexp (I * ((s * (y - w) : ℝ) : ℂ)) := by fun_prop
  have i1 : Integrable fun y => (n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) :=
    ((continuous_ofReal.comp hn.continuous).mul hosc).integrable_of_hasCompactSupport
      ((hc.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero).mul_right)
  have i2 : Integrable fun y => ((deriv n y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) :=
    ((continuous_ofReal.comp hn').mul hosc).integrable_of_hasCompactSupport
      ((hc.deriv.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero).mul_right)
  have h1 := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun y => (n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)))
    (f' := fun y => ((deriv n y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) +
      I * s * ((n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)))) (fun y => by
      have h2 : HasDerivAt (fun y : ℝ => I * ((s * (y - w) : ℝ) : ℂ)) (I * s) y := by
        have := ((((hasDerivAt_id y).sub_const w).const_mul s).ofReal_comp).const_mul I
        simpa using this
      refine ((hd y).ofReal_comp.mul h2.cexp).congr_deriv ?_
      ring) (i2.add (i1.const_mul _)) i1
  rw [integral_add i2 (i1.const_mul _), integral_const_mul] at h1
  linear_combination -I * h1 + (s : ℂ) * (∫ y, (n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ))) *
    I_mul_I

/-- `s^l ∫ n e^{is(λ-w)} dλ = i^l ∫ n^{(l)} e^{is(λ-w)} dλ`. -/
theorem pow_mul_integral_osc (hn : ContDiff ℝ ∞ n) (hc : HasCompactSupport n) (w s : ℝ) (l : ℕ) :
    (s : ℂ) ^ l * ∫ y, (n y : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) =
      I ^ l * ∫ y, ((iteratedDeriv l n y : ℝ) : ℂ) * cexp (I * ((s * (y - w) : ℝ) : ℂ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have := mul_integral_osc (contDiff_iteratedDeriv hn l)
      (hasCompactSupport_iteratedDeriv hc l) w s
    rw [pow_succ', mul_assoc, ih, mul_left_comm, this, iteratedDeriv_succ, pow_succ]
    ring

/-- `∫_{λ<w} n''(λ) (λ-w) dλ = -n(w)`. -/
theorem integral_deriv_deriv_mul (hn : ContDiff ℝ ∞ n) (hc : HasCompactSupport n) (w : ℝ) :
    ∫ y in Iio w, deriv (deriv n) y * (y - w) = -n w := by
  have hn1 := (contDiff_infty_iff_deriv.1 hn).2
  let f : ℝ → ℝ := fun y => deriv n y * (y - w) - n y
  have hf : ContDiff ℝ ∞ f := (hn1.mul (by fun_prop)).sub hn
  have hfc : HasCompactSupport f := hc.deriv.mul_right.sub hc
  have h1 := hfc.integral_Iic_deriv_eq (hf.of_le (by simp)) w
  have h2 : ∀ y, deriv f y = deriv (deriv n) y * (y - w) := fun y => by
    have h3 : HasDerivAt f _ y := (((contDiff_infty_iff_deriv.1 hn1).1 y).hasDerivAt.mul
      ((hasDerivAt_id y).sub_const w)).sub ((contDiff_infty_iff_deriv.1 hn).1 y).hasDerivAt
    rw [h3.deriv]
    simp
  simp only [h2] at h1
  rw [← integral_Iic_eq_integral_Iio, h1]
  simp [f]

/-! ## Limits `h → 0` -/

/-- `g - 1_{e<0}`. -/
def gRem (k : ℝ → ℝ) (e : ℝ) : ℝ := gSm k e - (Iio (0 : ℝ)).indicator 1 e

theorem measurable_gRem (hk : IsSmoother t₀ k) : Measurable (gRem k) :=
  (continuous_gSm hk).measurable.sub (measurable_one.indicator measurableSet_Iio)

theorem gRem_bdd (hk : IsSmoother t₀ k) : ∃ A, 0 ≤ A ∧ ∀ e, |gRem k e| ≤ A := by
  obtain ⟨A, hA, h⟩ := gSm_decay hk 0
  exact ⟨A, hA, fun e => by simpa [gRem] using h e⟩

theorem gRem_far (hk : IsSmoother t₀ k) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → ∀ a, c ≤ |a| → |gRem k (a / h)| ≤ A * h ^ N := by
  obtain ⟨A, hA, h1⟩ := gSm_decay hk N
  refine ⟨A * c⁻¹ ^ N, by positivity, fun h hh a ha => ?_⟩
  rw [mul_assoc]
  exact (h1 _).trans (mul_le_mul_of_nonneg_left (inv_one_add_pow_le hc hh ha N) hA)

/-- Substitution `λ = w + he`. -/
theorem integral_comp_div (F : ℝ → ℝ) (w : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ y, F y = h * ∫ e, F (w + h * e) := by
  have h1 := Measure.integral_comp_mul_left (fun y => F (w + y)) h
  rw [h1, integral_add_left_eq_self F w, abs_of_pos (inv_pos.2 hh), smul_eq_mul,
    mul_inv_cancel_left₀ hh.ne']

/-- The integral of `n(λ) ((λ-w)/h)^j (g - 1_{e<0})((λ-w)/h)` for Lipschitz `n`. -/
theorem integral_gRem_aux (hk : IsSmoother t₀ k) (j : ℕ) {ν : ℝ → ℝ} (hν : Continuous ν) {L w : ℝ}
    (hlip : ∀ y, |ν y - ν w| ≤ L * |y - w|) {h : ℝ} (hh : 0 < h) :
    |(∫ y, ν y * (((y - w) / h) ^ j * gRem k ((y - w) / h))) -
      h * (ν w * ∫ e, e ^ j * gRem k e)| ≤ L * h ^ 2 * ∫ e, |e ^ (j + 1) * gRem k e| := by
  have hi := integrable_pow_mul_gSm_sub hk
  rw [integral_comp_div _ w hh]
  have e1 : ∀ e, (w + h * e - w) / h = e := fun e => by field_simp; ring
  simp only [e1]
  have hb : ∀ e, ‖(ν (w + h * e) - ν w) * (e ^ j * gRem k e)‖ ≤
      L * h * ‖e ^ (j + 1) * gRem k e‖ := fun e => by
    have h2 := hlip (w + h * e)
    rw [show w + h * e - w = h * e by ring, abs_mul, abs_of_pos hh] at h2
    rw [norm_mul, pow_succ, mul_right_comm (e ^ j), norm_mul (e ^ j * gRem k e)]
    calc _ ≤ L * (h * |e|) * ‖e ^ j * gRem k e‖ := by gcongr; exact h2
      _ = _ := by rw [Real.norm_eq_abs e]; ring
  have i1 : Integrable fun e => (ν (w + h * e) - ν w) * (e ^ j * gRem k e) := by
    refine Integrable.mono' ((hi (j + 1)).norm.const_mul (L * h)) ?_ (.of_forall hb)
    exact (Measurable.mul (by fun_prop)
      ((measurable_id.pow_const j).mul (measurable_gRem hk))).aestronglyMeasurable
  have i2 : Integrable fun e => ν w * (e ^ j * gRem k e) := (hi j).const_mul _
  have h3 : ∫ e, ν (w + h * e) * (e ^ j * gRem k e) =
      (∫ e, (ν (w + h * e) - ν w) * (e ^ j * gRem k e)) + ν w * ∫ e, e ^ j * gRem k e := by
    rw [← integral_const_mul, ← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun e => by ring)
  rw [h3, ← mul_sub, add_sub_cancel_right, abs_mul, abs_of_pos hh]
  calc h * |∫ e, (ν (w + h * e) - ν w) * (e ^ j * gRem k e)| ≤
        h * ∫ e, L * h * ‖e ^ (j + 1) * gRem k e‖ := by
        gcongr
        exact norm_integral_le_of_norm_le ((hi (j + 1)).norm.const_mul (L * h)) (.of_forall hb)
    _ = _ := by rw [integral_const_mul]; simp only [Real.norm_eq_abs]; ring

/-- `∫ n(λ) (g - 1_{e<0})((λ-w)/h) dλ = O(h²)`. -/
theorem integral_gRem_zero (hk : IsSmoother t₀ k) : ∃ A, 0 ≤ A ∧ ∀ (ν : ℝ → ℝ) (L w h : ℝ),
    Continuous ν → (∀ y, |ν y - ν w| ≤ L * |y - w|) → 0 < h →
      |∫ y, ν y * gRem k ((y - w) / h)| ≤ A * L * h ^ 2 := by
  refine ⟨∫ e, |e ^ 1 * gRem k e|, integral_nonneg fun _ => abs_nonneg _,
    fun ν L w h hν hl hh => ?_⟩
  have h1 := integral_gRem_aux hk 0 hν hl hh
  have h2 : ∫ e, gRem k e = 0 := integral_gSm_sub k
  simp only [pow_zero, one_mul, h2, mul_zero, sub_zero, zero_add] at h1
  exact h1.trans_eq (by ring)

/-- `∫ n(λ) (λ-w) (g - 1_{e<0})((λ-w)/h) dλ = ½ v h² n(w) + O(h³)`. -/
theorem integral_gRem_one (hk : IsSmoother t₀ k) : ∃ A, 0 ≤ A ∧ ∀ (ν : ℝ → ℝ) (L w h : ℝ),
    Continuous ν → (∀ y, |ν y - ν w| ≤ L * |y - w|) → 0 < h →
      |(∫ y, ν y * ((y - w) * gRem k ((y - w) / h))) - h ^ 2 * (vSm k / 2 * ν w)| ≤
        A * L * h ^ 3 := by
  refine ⟨∫ e, |e ^ 2 * gRem k e|, integral_nonneg fun _ => abs_nonneg _,
    fun ν L w h hν hl hh => ?_⟩
  have h1 := integral_gRem_aux hk 1 hν hl hh
  have h2 : ∫ e, e * gRem k e = vSm k / 2 := integral_mul_gSm_sub hk
  simp only [pow_one, h2] at h1
  have h3 : ∫ y, ν y * ((y - w) * gRem k ((y - w) / h)) =
      h * ∫ y, ν y * ((y - w) / h * gRem k ((y - w) / h)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by dsimp only; field_simp)
  rw [h3, show h ^ 2 * (vSm k / 2 * ν w) = h * (h * (ν w * (vSm k / 2))) by ring, ← mul_sub,
    abs_mul, abs_of_pos hh]
  calc _ ≤ h * (L * h ^ 2 * ∫ e, |e ^ (1 + 1) * gRem k e|) := by gcongr
    _ = _ := by ring

/-! ## Weights -/

theorem integral_mul_gSm_le (hk : IsSmoother t₀ k) {ν : ℝ → ℝ} (hν : Integrable ν) :
    ∃ A, 0 ≤ A ∧ ∀ w h : ℝ, ‖∫ y, ((ν y : ℝ) : ℂ) * (gSm k ((y - w) / h) : ℝ)‖ ≤ A := by
  obtain ⟨A, hA, h1⟩ := gSm_bdd hk
  refine ⟨∫ y, ‖ν y‖ * A, integral_nonneg fun y => by positivity, fun w h => ?_⟩
  refine norm_integral_le_of_norm_le (hν.norm.mul_const A) (.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  gcongr
  exact h1 _

/-- `∫ n''(λ) (λ-w) g((λ-w)/h) dλ = -n(w) + O(h²)`. -/
theorem integral_deriv_deriv_gSm (hk : IsSmoother t₀ k) (hn : ContDiff ℝ ∞ n)
    (hc : HasCompactSupport n) : ∃ A, 0 ≤ A ∧ ∀ w h : ℝ, 0 < h → h ≤ 1 →
      ‖(∫ y, ((y - w : ℝ) : ℂ) * ((deriv (deriv n) y : ℝ) : ℂ) * (gSm k ((y - w) / h) : ℝ)) -
        ((-n w : ℝ) : ℂ)‖ ≤ A * h ^ 2 := by
  have hn2 : ContDiff ℝ ∞ (deriv (deriv n)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hn).2).2
  have hc2 : HasCompactSupport (deriv (deriv n)) := hc.deriv.deriv
  obtain ⟨L, hL⟩ := hn2.lipschitzWith_of_hasCompactSupport hc2 (by simp)
  obtain ⟨M, hM⟩ := hc2.exists_bound_of_continuous hn2.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨A, hA, h1⟩ := integral_gRem_one hk
  obtain ⟨G, hG, h2⟩ := gRem_bdd hk
  refine ⟨A * L + |vSm k / 2| * M, by positivity, fun w h hh hh1 => ?_⟩
  have h3 := h1 (deriv (deriv n)) L w h hn2.continuous (fun y => hL.norm_sub_le y w) hh
  have hci : Integrable fun y => deriv (deriv n) y * (y - w) :=
    (hn2.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc2.mul_right
  have i1 : Integrable fun y => deriv (deriv n) y * ((y - w) * gRem k ((y - w) / h)) := by
    simp only [← mul_assoc]
    exact hci.mul_bdd ((measurable_gRem hk).comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun y => h2 _)
  have i2 : Integrable ((Iio w).indicator fun y => deriv (deriv n) y * (y - w)) :=
    hci.indicator measurableSet_Iio
  have h4 : ∫ y, ((y - w : ℝ) : ℂ) * ((deriv (deriv n) y : ℝ) : ℂ) * (gSm k ((y - w) / h) : ℝ) =
      (((∫ y, deriv (deriv n) y * ((y - w) * gRem k ((y - w) / h))) + -n w : ℝ) : ℂ) := by
    rw [← integral_deriv_deriv_mul hn hc w, ← integral_indicator measurableSet_Iio,
      ← integral_add i1 i2, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← ofReal_mul, ← ofReal_mul]
    congr 1
    by_cases hy : y < w
    · have : (y - w) / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
      rw [indicator_of_mem (by exact hy), gRem, indicator_of_mem (by exact this), Pi.one_apply]
      ring
    · have : ¬ (y - w) / h < 0 := not_lt.2 (div_nonneg (by linarith) hh.le)
      rw [indicator_of_notMem (by exact hy), gRem, indicator_of_notMem (by exact this)]
      ring
  rw [h4, ← ofReal_sub, Complex.norm_real, add_sub_cancel_right, Real.norm_eq_abs]
  calc |∫ y, deriv (deriv n) y * ((y - w) * gRem k ((y - w) / h))|
      ≤ A * L * h ^ 3 + |h ^ 2 * (vSm k / 2 * deriv (deriv n) w)| := by
        have := abs_sub_abs_le_abs_sub
          (∫ y, deriv (deriv n) y * ((y - w) * gRem k ((y - w) / h)))
          (h ^ 2 * (vSm k / 2 * deriv (deriv n) w))
        linarith
    _ ≤ A * L * h ^ 2 + |vSm k / 2| * M * h ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 2), mul_comm (h ^ 2)]
        have h5 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
        gcongr
        exact hM w
    _ = _ := by ring

/-- The weight `λ^r n(λ) φ(λ)`: density of states with a cut-off. -/
def nW (d : ℕ) (φ : ℝ → ℝ) (r : ℕ) (y : ℝ) : ℝ := y ^ r * dos d y * φ y

variable {φ : ℝ → ℝ}

theorem contDiffAt_dos (d : ℕ) {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ (dos d) y :=
  contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hy.ne')

theorem contDiff_nW (d : ℕ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioi 0) (r : ℕ) :
    ContDiff ℝ ∞ (nW d φ r) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport φ
  · exact ((contDiffAt_id.pow r).mul (contDiffAt_dos d (hs hy))).mul hφ.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp [nW, hz]

theorem hasCompactSupport_nW (d : ℕ) (hφ : HasCompactSupport φ) (r : ℕ) :
    HasCompactSupport (nW d φ r) := hφ.mul_left

theorem hasDerivAt_dos (d : ℕ) {w : ℝ} (hw : 0 < w) : HasDerivAt (dos d) (dos' d w) w := by
  refine ((Real.hasDerivAt_rpow_const (p := (d / 2 - 1 : ℝ)) (.inl hw.ne')).const_mul
    (d / 2 * volB d)).congr_deriv ?_
  rw [dos', show (d / 2 - 1 - 1 : ℝ) = d / 2 - 2 by ring]
  ring

theorem hasDerivAt_mul_dos (d : ℕ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun y => y * dos d y) (d / 2 * dos d w) w := by
  refine ((hasDerivAt_id w).mul (hasDerivAt_dos d hw)).congr_deriv ?_
  have h1 : w * w ^ (d / 2 - 2 : ℝ) = w ^ (d / 2 - 1 : ℝ) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    congr 1; ring
  rw [dos', dos, id, one_mul]
  linear_combination d / 2 * volB d * (d / 2 - 1) * h1

section Values
variable {w : ℝ} (hw : 0 < w) (h1 : φ =ᶠ[𝓝 w] 1)
include h1

theorem nW_zero_eq : nW d φ 0 =ᶠ[𝓝 w] dos d := by
  filter_upwards [h1] with y hy
  simp [nW, hy]

theorem nW_one_eq : nW d φ 1 =ᶠ[𝓝 w] fun y => y * dos d y := by
  filter_upwards [h1] with y hy
  simp [nW, hy]

include hw

theorem deriv_nW_zero : deriv (nW d φ 0) w = dos' d w := by
  rw [(nW_zero_eq h1).deriv_eq, (hasDerivAt_dos d hw).deriv]

theorem deriv_nW_one : deriv (nW d φ 1) =ᶠ[𝓝 w] fun y => d / 2 * dos d y := by
  filter_upwards [(nW_one_eq (d := d) h1).eventuallyEq_nhds, lt_mem_nhds hw] with y hy hy0
  rw [hy.deriv_eq, (hasDerivAt_mul_dos d hy0).deriv]

theorem deriv_deriv_nW_one : deriv (deriv (nW d φ 1)) w = d / 2 * dos' d w := by
  rw [(deriv_nW_one hw h1).deriv_eq, ((hasDerivAt_dos d hw).const_mul _).deriv]

end Values

/-- `c w^{d/2} = ∫_{|p|²<w} dp`. -/
theorem integral_ball_one (hd : 1 ≤ d) {w : ℝ} (hw : 0 < w) :
    ∫ p : Pos d, (Iio w).indicator (fun _ => (1 : ℝ)) (‖p‖ ^ 2) = volB d * w ^ (d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [integral_radial hd]
  have h1 : ∀ y, dos d y • (Iio w).indicator (fun _ => (1 : ℝ)) y =
      (Iio w).indicator (dos d) y := fun y => by
    by_cases hy : y ∈ Iio w <;> simp [hy]
  simp only [h1]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hw.le]
  simp only [dos]
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow (by positivity)]
  field_simp
  ring

/-- `∫_{|p|²<w} (|p|²-w) dp = -(2/(d+2)) c w^{1+d/2}`. -/
theorem integral_ball_sub (hd : 1 ≤ d) {w : ℝ} (hw : 0 < w) :
    ∫ p : Pos d, (Iio w).indicator (fun y => y - w) (‖p‖ ^ 2) =
      -(2 / (d + 2)) * volB d * w ^ (1 + d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [integral_radial hd]
  have h1 : ∀ y ∈ Ioi (0 : ℝ), dos d y • (Iio w).indicator (fun y => y - w) y =
      (Iio w).indicator (fun y => d / 2 * volB d * y ^ (d / 2 : ℝ) -
        w * (d / 2 * volB d * y ^ (d / 2 - 1 : ℝ))) y := fun y (hy0 : 0 < y) => by
    by_cases hy : y ∈ Iio w
    · have h2 : y * y ^ (d / 2 - 1 : ℝ) = y ^ (d / 2 : ℝ) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]
        congr 1; ring
      simp only [hy, indicator_of_mem, smul_eq_mul, dos]
      rw [← h2]; ring
    · simp [hy]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).const_mul _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)),
    integral_rpow (.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), add_comm (d / 2 : ℝ) 1,
    Real.rpow_add hw, Real.rpow_one]
  field_simp
  ring

end NextOrder.Op.Expl

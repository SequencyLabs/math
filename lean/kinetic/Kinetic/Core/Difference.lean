/-
Kinetic energy at prescribed density: difference quotients and gradient constants.
Everything in this file is proved.
-/
module

public import Kinetic.Sanity.Fourier
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Difference quotients and gradient constants

For `w : ℝ^d → F` let `diffSq w z = ∫ |w(x+z) - w(x)|² dx`, a lower Lebesgue integral in `[0,∞]`.
A number `A ∈ [0,∞]` is a *gradient constant* of `w` (`IsGradConst w A`) if
`diffSq w z ≤ |z|² A` for every `z ∈ ℝ^d`.

1. Calculus: null sets, translations, scaling, sums, products, composition with Lipschitz functions
   (`IsGradConst.…`), and comparison of whole families (`tsum_diffSq_le`).
2. Limits: `diffSq_le_liminf`, `IsGradConst.of_tendsto_ae`, `IsGradConst.of_tendsto_eLpNorm`.
3. Fourier form: `diffSq_eq_fourier`, `integral_norm_sq_sub_eq_fourier`.
4. Energy: `dirichlet f` is a gradient constant of `f` (`isGradConst_dirichlet`), and if the sum
   over the coordinate directions `e_j` of `diffSq f (t e_j)` is at most `t² a` for a sequence `t
   → 0`, then `dirichlet f ≤ a` (`dirichlet_le_of_frequently`). Both without loss in the constant,
   for countable families too (`tsum_dirichlet_le`), and for values in `ℝ` and in complex Hilbert
   spaces.
5. Densities: `gradCost ρ` is a gradient constant of `√ρ` (`isGradConst_sqrt`).
6. Measurability in `(x,z)` and integrals in `z` against a weight.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Filter
open scoped ENNReal NNReal ContDiff InnerProductSpace Topology

namespace Kinetic

/-! ## Definitions -/

section Defs

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- `∫ |w(x+z) - w(x)|² dx ∈ [0,∞]`. -/
noncomputable def diffSq (w : Pos d → F) (z : Pos d) : ℝ≥0∞ := ∫⁻ x, ‖w (x + z) - w x‖ₑ ^ 2

/-- `A ∈ [0,∞]` is a gradient constant of `w`: `∫ |w(x+z) - w(x)|² dx ≤ |z|² A` for all `z`.
Measurability of `w` is not part of the definition; the lemmas ask for it where it is needed. -/
def IsGradConst (w : Pos d → F) (A : ℝ≥0∞) : Prop := ∀ z, diffSq w z ≤ ‖z‖ₑ ^ 2 * A

end Defs

/-! ## Calculus of `diffSq` -/

section Calculus

variable {d : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
variable {v w : Pos d → F} {z : Pos d}

/-- A property of almost every point holds for `x + z` and `x` together, for almost every `x`. -/
theorem ae_shift_and {p : Pos d → Prop} (hp : ∀ᵐ x, p x) (z : Pos d) :
    ∀ᵐ x, p (x + z) ∧ p x :=
  ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae hp).and hp

theorem aestronglyMeasurable_shift (hw : AEStronglyMeasurable w) (z : Pos d) :
    AEStronglyMeasurable (fun x => w (x + z)) :=
  hw.comp_measurePreserving (measurePreserving_add_right volume z)

theorem aemeasurable_diff (hw : AEStronglyMeasurable w) (z : Pos d) :
    AEMeasurable (fun x => ‖w (x + z) - w x‖ₑ ^ 2) :=
  ((aestronglyMeasurable_shift hw z).sub hw).eNorm.pow_const 2

theorem diffSq_congr (h : v =ᵐ[volume] w) (z : Pos d) : diffSq v z = diffSq w z := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_shift_and h z] with x hx
  rw [hx.1, hx.2]

@[simp] theorem diffSq_zero (w : Pos d → F) : diffSq w 0 = 0 := by simp [diffSq]

@[simp] theorem diffSq_const (c : F) (z : Pos d) : diffSq (fun _ => c) z = 0 := by simp [diffSq]

theorem diffSq_neg (w : Pos d → F) (z : Pos d) : diffSq w (-z) = diffSq w z := by
  unfold diffSq
  rw [← lintegral_add_right_eq_self _ z]
  refine lintegral_congr fun x => ?_
  rw [add_neg_cancel_right, eNorm_sub_rev]

theorem diffSq_translate (w : Pos d → F) (a z : Pos d) :
    diffSq (fun x => w (x + a)) z = diffSq w z := by
  refine Eq.trans ?_ (lintegral_add_right_eq_self (fun x => ‖w (x + z) - w x‖ₑ ^ 2) a)
  refine lintegral_congr fun x => ?_
  simp only [add_right_comm x a z]

theorem diffSq_comp_neg (w : Pos d → F) (z : Pos d) : diffSq (fun x => w (-x)) z = diffSq w z := by
  rw [← diffSq_neg w]
  unfold diffSq
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  simp only [neg_neg, neg_add]

theorem diffSq_add_const (w : Pos d → F) (c : F) (z : Pos d) :
    diffSq (fun x => w x + c) z = diffSq w z := by simp [diffSq]

theorem diffSq_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (c : 𝕜) (w : Pos d → F)
    (z : Pos d) : diffSq (fun x => c • w x) z = ‖c‖ₑ ^ 2 * diffSq w z := by
  unfold diffSq
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun x => ?_
  rw [← smul_sub, eNorm_smul, mul_pow]

theorem diffSq_dilation (w : Pos d → F) {s : ℝ} (hs : 0 < s) (z : Pos d) :
    diffSq (fun x => w (s • x)) z = ENNReal.ofReal (s ^ d)⁻¹ * diffSq w (s • z) := by
  unfold diffSq
  rw [← lintegral_comp_dilation _ hs]
  simp_rw [smul_add]

/-- `diffSq w z = ‖w(· + z) - w‖₂²`. -/
theorem diffSq_eq_eLpNorm_sq (hw : AEStronglyMeasurable w) (z : Pos d) :
    diffSq w z = eLpNorm (fun x => w (x + z) - w x) 2 volume ^ 2 := by
  have hm : AEStronglyMeasurable (fun x => w (x + z) - w x) :=
    (aestronglyMeasurable_shift hw z).sub hw
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp [diffSq]

/-- **Comparison of families.**  If for almost all points `x`, `y` (those with the property `p`)
`∑_i |v_i(x) - v_i(y)|² ≤ ∑_j |w_j(x) - w_j(y)|² + C |r(x) - r(y)|²`, then the same inequality holds
for the integrals `diffSq`. -/
theorem tsum_diffSq_le {ι κ : Type*} [Countable ι] [Countable κ] {F'' : Type*}
    [NormedAddCommGroup F''] {v : ι → Pos d → F} {w : κ → Pos d → F'} {r : Pos d → F''} {C : ℝ≥0∞}
    {p : Pos d → Prop} (hp : ∀ᵐ x, p x) (hv : ∀ i, AEStronglyMeasurable (v i))
    (hw : ∀ j, AEStronglyMeasurable (w j)) (hr : AEStronglyMeasurable r)
    (h : ∀ x y, p x → p y → ∑' i, ‖v i x - v i y‖ₑ ^ 2 ≤
      ∑' j, ‖w j x - w j y‖ₑ ^ 2 + C * ‖r x - r y‖ₑ ^ 2) (z : Pos d) :
    ∑' i, diffSq (v i) z ≤ ∑' j, diffSq (w j) z + C * diffSq r z := by
  unfold diffSq
  rw [← lintegral_tsum fun i => aemeasurable_diff (hv i) z,
    ← lintegral_tsum fun j => aemeasurable_diff (hw j) z,
    ← lintegral_const_mul'' _ (aemeasurable_diff hr z),
    ← lintegral_add_right' _ ((aemeasurable_diff hr z).const_mul C)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_shift_and hp z] with x hx
  exact h _ _ hx.1 hx.2

/-- **Comparison.**  `|v(x) - v(y)| ≤ L |w(x) - w(y)|` for almost all points `x`, `y`. -/
theorem diffSq_le_of_norm_sub_le {v : Pos d → F} {w : Pos d → F'} {L : ℝ≥0} {p : Pos d → Prop}
    (hp : ∀ᵐ x, p x) (h : ∀ x y, p x → p y → ‖v x - v y‖ ≤ L * ‖w x - w y‖) (z : Pos d) :
    diffSq v z ≤ (L : ℝ≥0∞) ^ 2 * diffSq w z := by
  unfold diffSq
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_shift_and hp z] with x hx
  rw [← mul_pow]
  gcongr
  have h1 := h _ _ hx.1 hx.2
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul L.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h1

theorem diffSq_isometry {Φ : F → F'} (hΦ : Isometry Φ) (w : Pos d → F) (z : Pos d) :
    diffSq (fun x => Φ (w x)) z = diffSq w z := by
  refine lintegral_congr fun x => ?_
  rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, hΦ.edist_eq]

/-- `(a + b)² ≤ 2 (a² + b²)` in `[0,∞]`. -/
theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  norm_num at this
  exact this

/-- `a b ≤ (a² + b²)/2` in `[0,∞]`. -/
theorem ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have := two_mul_le_add_sq (a : ℝ) b
  rw [mul_assoc] at this
  exact_mod_cast this

theorem diffSq_add_le (hv : AEStronglyMeasurable v) (w : Pos d → F) (z : Pos d) :
    diffSq (fun x => v x + w x) z ≤ 2 * (diffSq v z + diffSq w z) := by
  unfold diffSq
  rw [← lintegral_add_left' (aemeasurable_diff hv z), ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (ennreal_add_sq_le _ _)
  gcongr
  rw [add_sub_add_comm]
  exact eNorm_add_le _ _

/-- `diffSq w (z + z') ≤ 2 (diffSq w z + diffSq w z')`. -/
theorem diffSq_add_shift_le (hw : AEStronglyMeasurable w) (z z' : Pos d) :
    diffSq w (z + z') ≤ 2 * (diffSq w z + diffSq w z') := by
  have h1 : diffSq w z = ∫⁻ x, ‖w (x + z' + z) - w (x + z')‖ₑ ^ 2 :=
    (lintegral_add_right_eq_self (fun x => ‖w (x + z) - w x‖ₑ ^ 2) z').symm
  rw [h1]
  unfold diffSq
  rw [← lintegral_add_right' _ (aemeasurable_diff hw z'),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (ennreal_add_sq_le _ _)
  gcongr
  have h2 : w (x + (z + z')) - w x = (w (x + z' + z) - w (x + z')) + (w (x + z') - w x) := by
    rw [sub_add_sub_cancel, add_assoc, add_comm z' z]
  rw [h2]
  exact eNorm_add_le _ _

end Calculus

/-! ## Calculus of gradient constants -/

section GradConst

variable {d : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
variable {v w : Pos d → F} {A B : ℝ≥0∞}

theorem isGradConst_top (w : Pos d → F) : IsGradConst w ⊤ := fun z => by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [ENNReal.mul_top (by simpa using hz)]; exact le_top

theorem isGradConst_const (c : F) (A : ℝ≥0∞) : IsGradConst (fun _ : Pos d => c) A := fun z => by
  simp

theorem IsGradConst.mono (h : IsGradConst w A) (hAB : A ≤ B) : IsGradConst w B := fun z =>
  (h z).trans (by gcongr)

theorem IsGradConst.congr (h : IsGradConst w A) (hvw : v =ᵐ[volume] w) : IsGradConst v A :=
  fun z => (diffSq_congr hvw z).trans_le (h z)

theorem isGradConst_congr (hvw : v =ᵐ[volume] w) : IsGradConst v A ↔ IsGradConst w A :=
  ⟨fun h => h.congr hvw.symm, fun h => h.congr hvw⟩

theorem IsGradConst.translate (h : IsGradConst w A) (a : Pos d) :
    IsGradConst (fun x => w (x + a)) A := fun z => (diffSq_translate w a z).trans_le (h z)

theorem IsGradConst.comp_neg (h : IsGradConst w A) : IsGradConst (fun x => w (-x)) A :=
  fun z => (diffSq_comp_neg w z).trans_le (h z)

theorem IsGradConst.add_const (h : IsGradConst w A) (c : F) : IsGradConst (fun x => w x + c) A :=
  fun z => (diffSq_add_const w c z).trans_le (h z)

theorem IsGradConst.sub_const (h : IsGradConst w A) (c : F) : IsGradConst (fun x => w x - c) A := by
  simpa only [sub_eq_add_neg] using h.add_const (-c)

/-- `x ↦ c w(x)` has the gradient constant `|c|² A`. -/
theorem IsGradConst.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    (h : IsGradConst w A) (c : 𝕜) : IsGradConst (fun x => c • w x) (‖c‖ₑ ^ 2 * A) := fun z => by
  rw [diffSq_const_smul, mul_left_comm]
  gcongr
  exact h z

/-- `x ↦ c w(x)` has the gradient constant `c² A`, for real functions. -/
theorem IsGradConst.const_mul {w : Pos d → ℝ} (h : IsGradConst w A) (c : ℝ) :
    IsGradConst (fun x => c * w x) (ENNReal.ofReal (c ^ 2) * A) := by
  have h1 := h.const_smul c
  rwa [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs] at h1

/-- `x ↦ w(s x)` has the gradient constant `s^{2-d} A`. -/
theorem IsGradConst.comp_dilation (h : IsGradConst w A) {s : ℝ} (hs : 0 < s) :
    IsGradConst (fun x => w (s • x)) (ENNReal.ofReal (s ^ 2 / s ^ d) * A) := fun z => by
  rw [diffSq_dilation w hs]
  refine (mul_le_mul_right (h _) _).trans (le_of_eq ?_)
  rw [eNorm_smul, mul_pow, ← ofReal_norm s, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  ring

/-- `x ↦ w(x/K)` has the gradient constant `K^{d-2} A`. -/
theorem IsGradConst.comp_dilation_inv (h : IsGradConst w A) {K : ℝ} (hK : 0 < K) :
    IsGradConst (fun x => w (K⁻¹ • x)) (ENNReal.ofReal (K ^ d / K ^ 2) * A) := by
  have h1 := h.comp_dilation (inv_pos.2 hK)
  rwa [inv_pow, inv_pow, inv_div_inv] at h1

/-- **Comparison**: if `|v(x) - v(y)| ≤ L |w(x) - w(y)|` for almost all points `x`, `y`, then
`L² A` is a gradient constant of `v`. -/
theorem IsGradConst.of_norm_sub_le_ae {v : Pos d → F'} (h : IsGradConst w A) {L : ℝ≥0}
    {p : Pos d → Prop} (hp : ∀ᵐ x, p x)
    (hv : ∀ x y, p x → p y → ‖v x - v y‖ ≤ L * ‖w x - w y‖) :
    IsGradConst v ((L : ℝ≥0∞) ^ 2 * A) := fun z => by
  refine (diffSq_le_of_norm_sub_le hp hv z).trans ?_
  rw [mul_left_comm]
  gcongr
  exact h z

/-- **Comparison** for all points. -/
theorem IsGradConst.of_norm_sub_le {v : Pos d → F'} (h : IsGradConst w A) {L : ℝ≥0}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖w x - w y‖) : IsGradConst v ((L : ℝ≥0∞) ^ 2 * A) :=
  h.of_norm_sub_le_ae (p := fun _ => True) (.of_forall fun _ => trivial) fun _ _ _ _ => hv _ _

/-- Composition with a function that is Lipschitz on a set containing almost all values. -/
theorem IsGradConst.comp_lipschitzOn (h : IsGradConst w A) {Φ : F → F'} {L : ℝ≥0} {s : Set F}
    (hΦ : LipschitzOnWith L Φ s) (hs : ∀ᵐ x, w x ∈ s) :
    IsGradConst (fun x => Φ (w x)) ((L : ℝ≥0∞) ^ 2 * A) :=
  h.of_norm_sub_le_ae hs fun _ _ hx hy => hΦ.norm_sub_le hx hy

theorem IsGradConst.comp_lipschitz (h : IsGradConst w A) {Φ : F → F'} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) : IsGradConst (fun x => Φ (w x)) ((L : ℝ≥0∞) ^ 2 * A) :=
  h.of_norm_sub_le fun _ _ => hΦ.norm_sub_le _ _

theorem isGradConst_isometry_iff {Φ : F → F'} (hΦ : Isometry Φ) :
    IsGradConst (fun x => Φ (w x)) A ↔ IsGradConst w A := by
  simp only [IsGradConst, diffSq_isometry hΦ]

theorem IsGradConst.neg (h : IsGradConst w A) : IsGradConst (fun x => -w x) A :=
  (isGradConst_isometry_iff (IsometryEquiv.neg F).isometry).2 h

theorem IsGradConst.norm (h : IsGradConst w A) : IsGradConst (fun x => ‖w x‖) A := by
  simpa using h.comp_lipschitz lipschitzWith_one_norm

/-- Sums, with the constant `2 (A + B)`. -/
theorem IsGradConst.add (h : IsGradConst v A) (h' : IsGradConst w B)
    (hv : AEStronglyMeasurable v) : IsGradConst (fun x => v x + w x) (2 * (A + B)) := fun z => by
  refine (diffSq_add_le hv w z).trans ?_
  rw [mul_left_comm, mul_add (‖z‖ₑ ^ 2)]
  gcongr
  exacts [h z, h' z]

theorem IsGradConst.sub (h : IsGradConst v A) (h' : IsGradConst w B)
    (hv : AEStronglyMeasurable v) : IsGradConst (fun x => v x - w x) (2 * (A + B)) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg hv

/-- Sums, sharp: if `v`, `w` have the gradient constants `a²`, `b²`, then `v + w` has `(a + b)²`. -/
theorem IsGradConst.add_sq {a b : ℝ≥0∞} (h : IsGradConst v (a ^ 2)) (h' : IsGradConst w (b ^ 2))
    (hv : AEStronglyMeasurable v) (hw : AEStronglyMeasurable w) :
    IsGradConst (fun x => v x + w x) ((a + b) ^ 2) := fun z => by
  have h1 := h z
  have h2 := h' z
  rw [diffSq_eq_eLpNorm_sq hv, ← mul_pow, ENNReal.pow_le_pow_left_iff two_ne_zero] at h1
  rw [diffSq_eq_eLpNorm_sq hw, ← mul_pow, ENNReal.pow_le_pow_left_iff two_ne_zero] at h2
  have hvw : AEStronglyMeasurable (fun x => v x + w x) := hv.add hw
  rw [diffSq_eq_eLpNorm_sq hvw, ← mul_pow, mul_add]
  gcongr
  refine le_trans ?_ (add_le_add h1 h2)
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
  congr 1
  ext x
  exact add_sub_add_comm _ _ _ _

/-- Products of bounded functions: `|Δ(c w)| ≤ M |Δ w| + N |Δ c|`. -/
theorem IsGradConst.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] {c : Pos d → 𝕜}
    (hc : IsGradConst c A) (hw : IsGradConst w B) (hcm : AEStronglyMeasurable c) {M N : ℝ≥0}
    (hM : ∀ᵐ x, ‖c x‖ ≤ M) (hN : ∀ᵐ x, ‖w x‖ ≤ N) :
    IsGradConst (fun x => c x • w x) (2 * ((N : ℝ≥0∞) ^ 2 * A + (M : ℝ≥0∞) ^ 2 * B)) := fun z => by
  calc diffSq (fun x => c x • w x) z
      ≤ 2 * ((N : ℝ≥0∞) ^ 2 * diffSq c z + (M : ℝ≥0∞) ^ 2 * diffSq w z) := by
        unfold diffSq
        rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
          ← lintegral_add_left' ((aemeasurable_diff hcm z).const_mul _),
          ← lintegral_const_mul' _ _ (by finiteness)]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_shift_and hM z, ae_shift_and hN z] with x h1 h2
        rw [← mul_pow, ← mul_pow]
        refine le_trans ?_ (ennreal_add_sq_le _ _)
        gcongr
        have h3 : c (x + z) • w (x + z) - c x • w x =
            (c (x + z) - c x) • w x + c (x + z) • (w (x + z) - w x) := by
          rw [sub_smul, smul_sub]; abel
        have h4 : ‖w x‖ₑ ≤ N := by exact_mod_cast h2.2
        have h5 : ‖c (x + z)‖ₑ ≤ M := by exact_mod_cast h1.1
        rw [h3]
        refine (eNorm_add_le _ _).trans ?_
        rw [eNorm_smul, eNorm_smul, mul_comm (N : ℝ≥0∞)]
        gcongr
    _ ≤ 2 * ((N : ℝ≥0∞) ^ 2 * (‖z‖ₑ ^ 2 * A) + (M : ℝ≥0∞) ^ 2 * (‖z‖ₑ ^ 2 * B)) := by
        gcongr
        exacts [hc z, hw z]
    _ = _ := by ring

/-- Products of bounded real functions. -/
theorem IsGradConst.mul {v w : Pos d → ℝ} (hv : IsGradConst v A) (hw : IsGradConst w B)
    (hvm : AEStronglyMeasurable v) {M N : ℝ≥0} (hM : ∀ᵐ x, |v x| ≤ M) (hN : ∀ᵐ x, |w x| ≤ N) :
    IsGradConst (fun x => v x * w x) (2 * ((N : ℝ≥0∞) ^ 2 * A + (M : ℝ≥0∞) ^ 2 * B)) :=
  hv.smul hw hvm hM hN

/-- Squares of bounded real functions: `|Δ(w²)| ≤ 2 M |Δ w|`. -/
theorem IsGradConst.sq {w : Pos d → ℝ} (h : IsGradConst w A) {M : ℝ≥0} (hM : ∀ᵐ x, |w x| ≤ M) :
    IsGradConst (fun x => w x ^ 2) (4 * (M : ℝ≥0∞) ^ 2 * A) := by
  have h1 := h.of_norm_sub_le_ae (v := fun x => w x ^ 2) (L := 2 * M) hM fun x y hx hy => by
    rw [sq_sub_sq, norm_mul, NNReal.coe_mul]
    gcongr
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith
  refine h1.mono (le_of_eq ?_)
  push_cast
  ring

end GradConst

/-! ## Limits -/

section Limits

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] {ι : Type*} {l : Filter ι} [l.NeBot]
  [l.IsCountablyGenerated] {w : ι → Pos d → F} {w₀ : Pos d → F} {A : ℝ≥0∞}

/-- Fatou's lemma for `diffSq`. -/
theorem diffSq_le_liminf (hw : ∀ k, AEStronglyMeasurable (w k))
    (hlim : ∀ᵐ x, Tendsto (fun k => w k x) l (𝓝 (w₀ x))) (z : Pos d) :
    diffSq w₀ z ≤ liminf (fun k => diffSq (w k) z) l := by
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le' fun k => aemeasurable_diff (hw k) z)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_shift_and hlim z] with x hx
  exact ((ENNReal.continuous_pow 2).tendsto _ |>.comp (hx.1.sub hx.2).eNorm).liminf_eq.symm

/-- **Lower semicontinuity.**  A common gradient constant survives limits almost everywhere. -/
theorem IsGradConst.of_tendsto_ae (hA : ∃ᶠ k in l, IsGradConst (w k) A)
    (hw : ∀ k, AEStronglyMeasurable (w k))
    (hlim : ∀ᵐ x, Tendsto (fun k => w k x) l (𝓝 (w₀ x))) : IsGradConst w₀ A := fun z =>
  (diffSq_le_liminf hw hlim z).trans (liminf_le_of_frequently_le (hA.mono fun _ hk => hk z))

/-- **Lower semicontinuity**, for limits in measure on `ℝ^d`. -/
theorem IsGradConst.of_tendstoInMeasure (hA : ∀ k, IsGradConst (w k) A)
    (hw : ∀ k, AEStronglyMeasurable (w k)) (hlim : TendstoInMeasure volume w l w₀) :
    IsGradConst w₀ A := by
  obtain ⟨n, -, hn⟩ := hlim.exists_seq_tendsto_ae'
  exact .of_tendsto_ae (.of_forall fun k => hA (n k)) (fun k => hw (n k)) hn

/-- **Lower semicontinuity**, for limits in `L^p`, `p ≠ 0`. -/
theorem IsGradConst.of_tendsto_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0) (hA : ∀ k, IsGradConst (w k) A)
    (hw : ∀ k, AEStronglyMeasurable (w k))
    (hlim : Tendsto (fun k => eLpNorm (w k - w₀) p volume) l (𝓝 0)) : IsGradConst w₀ A :=
  .of_tendstoInMeasure hA hw (tendstoInMeasure_of_tendsto_eLpNorm hp hlim)

end Limits

/-! ## The Fourier form -/

section Fourier

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem diffSq_eq_enorm_translate_sub (f : Lp K 2 (volume : Measure (Pos d))) (z : Pos d) :
    diffSq f z = ‖translate z f - f‖ₑ ^ 2 := by
  rw [enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (translate z f) f, translate_ae z f] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

omit [InnerProductSpace ℂ K] in
theorem diffSq_toLp {f : Pos d → K} (hf : MemLp f 2 volume) (z : Pos d) :
    diffSq (hf.toLp f) z = diffSq f z := diffSq_congr hf.coeFn_toLp z

/-- The factor of the Fourier form is a measurable function of `ξ`. -/
theorem measurable_enorm_fourierChar_sub_one (z : Pos d) (c : ℝ) :
    Measurable fun ξ : Pos d => ‖c • ((Real.fourierChar (inner ℝ z ξ) : ℂ) - 1)‖ₑ ^ 2 := by
  have hc := Real.continuous_fourierChar
  have h : Continuous fun ξ : Pos d => c • ((Real.fourierChar (inner ℝ z ξ) : ℂ) - 1) := by
    fun_prop
  exact h.measurable.eNorm.pow_const 2

omit [InnerProductSpace ℂ K] in
theorem aemeasurable_enorm_sq_coe (f : Lp K 2 (volume : Measure (Pos d))) :
    AEMeasurable (fun ξ => ‖f ξ‖ₑ ^ 2) := (Lp.aestronglyMeasurable f).eNorm.pow_const 2

variable [CompleteSpace K]

/-- **Fourier form**: `∫ |f(x+z) - f(x)|² dx = ∫ |e(z·ξ) - 1|² |f̂(ξ)|² dξ`, `e(t) = e^{2πit}`. -/
theorem diffSq_eq_fourier (f : Lp K 2 (volume : Measure (Pos d))) (z : Pos d) :
    diffSq f z = ∫⁻ ξ, ‖(Real.fourierChar (inner ℝ z ξ) : ℂ) - 1‖ₑ ^ 2 *
      ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2 := by
  have h0 : ‖translate z f - f‖ₑ = ‖mulOp (charLp z) (𝓕 f : Lp K 2 volume) - 𝓕 f‖ₑ := by
    rw [← ofReal_norm, ← Lp.norm_fourier_eq, FourierTransform.fourier_sub, fourier_translate,
      ofReal_norm]
  rw [diffSq_eq_enorm_translate_sub, h0, enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [mulOp_ae (charLp z) (𝓕 f), charLp_ae z,
    Lp.coeFn_sub (mulOp (charLp z) (𝓕 f)) (𝓕 f)] with ξ h2 h3 h4
  rw [h4, Pi.sub_apply, h2, h3, ← mul_pow, ← eNorm_smul, sub_smul, one_smul]

/-- The Fourier form with Bochner integrals. -/
theorem integral_norm_sq_sub_eq_fourier (f : Lp K 2 (volume : Measure (Pos d))) (z : Pos d) :
    ∫ x, ‖f (x + z) - f x‖ ^ 2 = ∫ ξ, ‖(Real.fourierChar (inner ℝ z ξ) : ℂ) - 1‖ ^ 2 *
      ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ ^ 2 := by
  have hc := Real.continuous_fourierChar
  have h1 : AEStronglyMeasurable (fun ξ => ‖(Real.fourierChar (inner ℝ z ξ) : ℂ) - 1‖ ^ 2 *
      ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ ^ 2) volume :=
    (by fun_prop : Continuous fun ξ : Pos d =>
      ‖(Real.fourierChar (inner ℝ z ξ) : ℂ) - 1‖ ^ 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have h2 : AEStronglyMeasurable (fun x => ‖f (x + z) - f x‖ ^ 2) volume :=
    ((aestronglyMeasurable_shift (Lp.aestronglyMeasurable f) z).sub
      (Lp.aestronglyMeasurable f)).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity) h1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity) h2]
  congr 1
  refine Eq.trans ?_ ((diffSq_eq_fourier f z).trans ?_)
  · refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]

end Fourier

/-! ## The energy bounds the difference quotients -/

section Energy

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A linear map of norm at most `1` does not increase the energy. -/
theorem dirichlet_clm_le {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1)
    (f : Pos d → F) : dirichlet (fun x => L (f x)) ≤ dirichlet f := by
  refine le_iInf₂ fun G hG => ?_
  have hw : IsWeakGradient (fun x => L (f x)) fun j x => L (G j x) := by
    refine ⟨L.comp_memLp' hG.memLp, fun j => L.comp_memLp' (hG.memLp_grad j), fun j φ hφ hc => ?_⟩
    have e := congrArg L (hG.integral_eq j φ hφ hc)
    have i {ψ : Pos d → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {g : Pos d → F}
        (hg : MemLp g 2 volume) : Integrable fun x => ψ x • g x :=
      integrable_smul_of_memLp hψ hs hg
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ (i ((hφ.continuous_fderiv (by
        simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _) hG.memLp),
      ← ContinuousLinearMap.integral_comp_comm _ (i hφ.continuous hc (hG.memLp_grad j))] at e
    simpa using e
  refine (iInf₂_le _ hw).trans ?_
  gcongr with j _ x
  have h1 := L.le_opNorm (G j x)
  exact eNorm_le_iff_norm_le.2 (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hL))

/-- The energy of a real function is the energy of the same function with complex values. -/
theorem dirichlet_ofReal (f : Pos d → ℝ) : dirichlet (fun x => (f x : ℂ)) = dirichlet f := by
  refine le_antisymm (dirichlet_clm_le Complex.ofRealCLM (by rw [Complex.ofRealCLM_norm]) f) ?_
  simpa using dirichlet_clm_le Complex.reCLM (by rw [Complex.reCLM_norm]) fun x => (f x : ℂ)

/-- `∫ |f(x+z) - f(x)|² dx ≤ |z|² ∫ |∇f|²`, with the value `∞` on the right if `f` is not in
`H¹`. -/
theorem diffSq_le_dirichlet (f : Pos d → K) (z : Pos d) :
    diffSq f z ≤ ‖z‖ₑ ^ 2 * dirichlet f := by
  by_cases hf : MemH1 f
  · have hm : MemLp f 2 volume := hf.elim fun G hG => hG.memLp
    rw [← diffSq_toLp hm, ← dirichlet_congr hm.coeFn_toLp, diffSq_eq_fourier, dirichlet_eq_fourier,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun ξ => ?_
    rw [← mul_assoc]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    refine (norm_fourierChar_sub_one_le _).trans ?_
    calc 2 * Real.pi * |inner ℝ z ξ| ≤ 2 * Real.pi * (‖z‖ * ‖ξ‖) := by
          gcongr; exact abs_real_inner_le_norm z ξ
      _ = _ := by ring
  · rw [dirichlet_eq_top hf]
    exact isGradConst_top f z

/-- The sharp form in the coordinate directions: `∑_j ∫ |f(x+te_j) - f(x)|² dx ≤ t² ∫ |∇f|²`. -/
theorem sum_diffSq_le_dirichlet (f : Pos d → K) (t : ℝ) :
    ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * dirichlet f := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  by_cases hf : MemH1 f
  · have hm : MemLp f 2 volume := hf.elim fun G hG => hG.memLp
    have hfm (j : Fin d) : AEMeasurable (fun ξ : Pos d => ‖(Real.fourierChar (inner ℝ
        (t • EuclideanSpace.single j (1 : ℝ)) ξ) : ℂ) - 1‖ₑ ^ 2 *
          ‖(𝓕 (hm.toLp f) : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2) := by
      have h1 := measurable_enorm_fourierChar_sub_one (t • EuclideanSpace.single j (1 : ℝ)) 1
      simp only [one_smul] at h1
      exact h1.aemeasurable.mul (aemeasurable_enorm_sq_coe _)
    simp_rw [← diffSq_toLp hm, diffSq_eq_fourier]
    rw [← dirichlet_congr hm.coeFn_toLp, dirichlet_eq_fourier,
      ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_finsetSum' _ fun j _ => hfm j]
    refine lintegral_mono fun ξ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    gcongr
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ j, ‖(Real.fourierChar (inner ℝ (t • EuclideanSpace.single j (1 : ℝ)) ξ) : ℂ) - 1‖ ^ 2
        ≤ ∑ j, (2 * Real.pi * |t * ξ j|) ^ 2 := by
          gcongr with j
          refine (norm_fourierChar_sub_one_le _).trans (le_of_eq ?_)
          simp [inner_smul_left, EuclideanSpace.inner_single_left]
      _ = _ := by
          simp_rw [mul_pow, sq_abs, mul_pow]
          rw [← Finset.mul_sum, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq ξ]
          simp only [Real.norm_eq_abs, sq_abs]
          ring
  · rw [dirichlet_eq_top hf, ENNReal.mul_top (by simpa using ht)]
    exact le_top

/-- **`∫ |∇f|²` is a gradient constant of `f`**, for every function `f`; the value is `∞` outside
`H¹`. -/
theorem isGradConst_dirichlet (f : Pos d → K) : IsGradConst f (dirichlet f) :=
  diffSq_le_dirichlet f

theorem diffSq_ofReal (f : Pos d → ℝ) (z : Pos d) : diffSq (fun x => (f x : ℂ)) z = diffSq f z :=
  diffSq_isometry Complex.isometry_ofReal f z

/-- `isGradConst_dirichlet` for real functions. -/
theorem isGradConst_dirichlet_real (f : Pos d → ℝ) : IsGradConst f (dirichlet f) := fun z => by
  rw [← diffSq_ofReal, ← dirichlet_ofReal]
  exact diffSq_le_dirichlet _ z

/-- `sum_diffSq_le_dirichlet` for real functions. -/
theorem sum_diffSq_le_dirichlet_real (f : Pos d → ℝ) (t : ℝ) :
    ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * dirichlet f := by
  rw [← dirichlet_ofReal]
  simpa only [diffSq_ofReal] using sum_diffSq_le_dirichlet (fun x => (f x : ℂ)) t

end Energy

/-! ## Difference quotients bound the energy -/

section Converse

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `t⁻² ∑_j |e(t ξ_j) - 1|² → (2π|ξ|)²` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_sum_enorm_fourierChar_sub_one (ξ : Pos d) :
    Tendsto (fun t : ℝ => ∑ j, ‖t⁻¹ • ((Real.fourierChar
      (inner ℝ (t • EuclideanSpace.single j (1 : ℝ)) ξ) : ℂ) - 1)‖ₑ ^ 2) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2))) := by
  have h1 : ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) =
      ∑ j, ‖(2 * Real.pi * Complex.I * (ξ j : ℝ) : ℂ)‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    congr 1
    simp_rw [norm_mul, mul_pow]
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq ξ]
    simp [abs_of_pos Real.pi_pos]
  rw [h1]
  refine tendsto_finsetSum _ fun j _ => ?_
  refine ((ENNReal.continuous_pow 2).tendsto _).comp (Tendsto.eNorm ?_)
  have hd : HasDerivAt (fun s : ℝ => (Real.fourierChar (s * ξ j) : ℂ))
      (2 * Real.pi * Complex.I * (ξ j : ℝ) : ℂ) 0 := by
    have h2 := (Real.hasDerivAt_fourierChar (0 * ξ j)).scomp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (ξ j))
    have h3 : (2 * Real.pi * Complex.I * (ξ j : ℝ) : ℂ) =
        (1 * ξ j : ℝ) • (2 * Real.pi * Complex.I * (Real.fourierChar (0 * ξ j) : ℂ)) := by
      rw [Complex.real_smul]; simp [mul_comm]
    rw [h3]
    exact h2
  refine hd.tendsto_slope_zero.congr fun t => ?_
  simp [inner_smul_left, EuclideanSpace.inner_single_left]

/-- The converse for a countable family in `L²`, with the sharp constant. -/
theorem tsum_dirichlet_le_of_frequently_Lp {ι : Type*} [Countable ι]
    (f : ι → Lp K 2 (volume : Measure (Pos d))) {a : ℝ≥0∞}
    (h : ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ∑' i, ∑ j, diffSq (f i) (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a) :
    ∑' i, dirichlet (f i) ≤ a := by
  obtain ⟨t, ht, hta⟩ := exists_seq_forall_of_frequently (h.and_eventually self_mem_nhdsWithin)
  set g : Pos d → ℝ≥0∞ := fun ξ => ∑' i, ‖(𝓕 (f i) : Lp K 2 volume) ξ‖ₑ ^ 2 with hg
  set m : ℕ → Pos d → ℝ≥0∞ := fun n ξ => ∑ j, ‖(t n)⁻¹ • ((Real.fourierChar
      (inner ℝ (t n • EuclideanSpace.single j (1 : ℝ)) ξ) : ℂ) - 1)‖ₑ ^ 2 with hm
  have hfm (i : ι) : AEMeasurable (fun ξ => ‖(𝓕 (f i) : Lp K 2 volume) ξ‖ₑ ^ 2)
      (volume : Measure (Pos d)) := (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  have hgm : AEMeasurable g volume := AEMeasurable.tsum hfm
  have hmm (n : ℕ) : Measurable (m n) :=
    Finset.measurable_sum _ fun _ _ => measurable_enorm_fourierChar_sub_one _ _
  have h1 : ∑' i, dirichlet (f i) = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) * g ξ := by
    simp_rw [dirichlet_eq_fourier, hg, ← ENNReal.tsum_mul_left]
    have h3 : Measurable fun ξ : Pos d => ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) := by fun_prop
    exact (lintegral_tsum fun i => h3.aemeasurable.mul (hfm i)).symm
  have h2 (n : ℕ) : ∫⁻ ξ, m n ξ * g ξ ≤ a := by
    have h3 : ∫⁻ ξ, m n ξ * g ξ = ‖(t n)⁻¹‖ₑ ^ 2 *
        ∑' i, ∑ j, diffSq (f i) (t n • EuclideanSpace.single j (1 : ℝ)) := by
      simp_rw [hg, ← ENNReal.tsum_mul_left]
      refine (lintegral_tsum fun i => (hmm n).aemeasurable.mul (hfm i)).trans ?_
      refine tsum_congr fun i => ?_
      simp_rw [diffSq_eq_fourier, Pi.mul_apply, hm, Finset.sum_mul]
      refine (lintegral_finsetSum' _ fun j _ =>
        (measurable_enorm_fourierChar_sub_one _ _).aemeasurable.mul (hfm i)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_congr fun ξ => ?_
      simp only [Pi.mul_apply, eNorm_smul, mul_pow, mul_assoc]
    rw [h3]
    refine (mul_le_mul_right (hta n).1 _).trans (le_of_eq ?_)
    have h4 : t n ≠ 0 := (hta n).2
    rw [← mul_assoc, ← mul_pow, ← eNorm_mul, inv_mul_cancel₀ h4]
    simp
  rw [h1]
  calc ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) * g ξ
      ≤ ∫⁻ ξ, liminf (fun n => m n ξ * g ξ) atTop := by
        refine lintegral_mono fun ξ => ?_
        rcases eq_or_ne (ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2)) 0 with h0 | h0
        · rw [h0, zero_mul]; exact bot_le
        · exact (ENNReal.Tendsto.mul_const ((tendsto_sum_enorm_fourierChar_sub_one ξ).comp ht)
            (.inl h0)).liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ ξ, m n ξ * g ξ) atTop :=
        lintegral_liminf_le' fun n => (hmm n).aemeasurable.mul hgm
    _ ≤ a := liminf_le_of_frequently_le (.of_forall h2)

/-- **From difference quotients to the energy**, for a countable family in `L²`: if
`∑_i ∑_j ∫ |f_i(x+te_j) - f_i(x)|² dx ≤ t² a` for a sequence of `t ≠ 0` with limit `0`, then
`∑_i ∫ |∇f_i|² ≤ a`. -/
theorem tsum_dirichlet_le_of_frequently {ι : Type*} [Countable ι] {f : ι → Pos d → K}
    (hf : ∀ i, MemLp (f i) 2 volume) {a : ℝ≥0∞} (h : ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ∑' i, ∑ j, diffSq (f i) (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a) :
    ∑' i, dirichlet (f i) ≤ a := by
  simp_rw [← dirichlet_congr (hf _).coeFn_toLp]
  refine tsum_dirichlet_le_of_frequently_Lp _ ?_
  simpa only [diffSq_toLp] using h

/-- `tsum_dirichlet_le_of_frequently` for real functions. -/
theorem tsum_dirichlet_le_of_frequently_real {ι : Type*} [Countable ι] {f : ι → Pos d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 volume) {a : ℝ≥0∞} (h : ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ∑' i, ∑ j, diffSq (f i) (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a) :
    ∑' i, dirichlet (f i) ≤ a := by
  simp_rw [← dirichlet_ofReal]
  refine tsum_dirichlet_le_of_frequently (fun i => (hf i).ofReal) ?_
  simpa only [diffSq_ofReal] using h

/-- The hypothesis may contain an error of higher order: if
`∑_i ∑_j ∫ |f_i(x+te_j) - f_i(x)|² dx ≤ t² (a + a' t)` for small `t > 0`, `a' < ∞`, then
`∑_i ∫ |∇f_i|² ≤ a`. -/
theorem tsum_dirichlet_le_of_error {ι : Type*} [Countable ι] {f : ι → Pos d → K}
    (hf : ∀ i, MemLp (f i) 2 volume) {a a' : ℝ≥0∞} (ha' : a' ≠ ⊤) (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑' i, ∑ j, diffSq (f i) (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * (a + a' * ‖t‖ₑ)) :
    ∑' i, dirichlet (f i) ≤ a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h1 : Tendsto (fun t : ℝ => a' * ‖t‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => ‖t‖ₑ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_eNorm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h2 (.inr ha')
  have h3 := h.and (h1.eventually_le_const (ENNReal.coe_pos.2 hε))
  refine tsum_dirichlet_le_of_frequently hf ((h3.frequently.filter_mono
    (nhdsWithin_mono _ fun _ => ne_of_gt)).mono fun t ht => ht.1.trans ?_)
  gcongr
  exact ht.2

/-- One function: `∑_j diffSq f (t e_j) ≤ t² a` for a sequence `t → 0` gives `∫ |∇f|² ≤ a`. -/
theorem dirichlet_le_of_frequently {f : Pos d → K} (hf : MemLp f 2 volume) {a : ℝ≥0∞}
    (h : ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a) : dirichlet f ≤ a := by
  simpa using tsum_dirichlet_le_of_frequently (ι := Unit) (f := fun _ => f) (fun _ => hf)
    (by simpa using h)

/-- `dirichlet_le_of_frequently` for real functions. -/
theorem dirichlet_le_of_frequently_real {f : Pos d → ℝ} (hf : MemLp f 2 volume) {a : ℝ≥0∞}
    (h : ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a) : dirichlet f ≤ a := by
  simpa using tsum_dirichlet_le_of_frequently_real (ι := Unit) (f := fun _ => f) (fun _ => hf)
    (by simpa using h)

/-- For `f ∈ L²`: `∫ |∇f|² ≤ a` if and only if `∑_j diffSq f (t e_j) ≤ t² a` for all `t`. -/
theorem dirichlet_le_iff {f : Pos d → K} (hf : MemLp f 2 volume) {a : ℝ≥0∞} : dirichlet f ≤ a ↔
    ∀ t : ℝ, ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a :=
  ⟨fun h t => (sum_diffSq_le_dirichlet f t).trans (by gcongr),
    fun h => dirichlet_le_of_frequently hf (Eventually.of_forall h).frequently⟩

/-- `dirichlet_le_iff` for real functions. -/
theorem dirichlet_le_iff_real {f : Pos d → ℝ} (hf : MemLp f 2 volume) {a : ℝ≥0∞} :
    dirichlet f ≤ a ↔
      ∀ t : ℝ, ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * a :=
  ⟨fun h t => (sum_diffSq_le_dirichlet_real f t).trans (by gcongr),
    fun h => dirichlet_le_of_frequently_real hf (Eventually.of_forall h).frequently⟩

/-- **Constants in the coordinate directions**: if `diffSq f (t e_j) ≤ t² A_j` for all `j` and `t`,
then `∫ |∇f|² ≤ ∑_j A_j`. -/
theorem dirichlet_le_sum_of_coord {f : Pos d → K} (hf : MemLp f 2 volume) {A : Fin d → ℝ≥0∞}
    (h : ∀ j, ∀ t : ℝ, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * A j) :
    dirichlet f ≤ ∑ j, A j :=
  (dirichlet_le_iff hf).2 fun t => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h j t

/-- The same bound for the kinetic form `t[f] = ∫ |ξ|² |f̂(ξ)|² dξ`. -/
theorem lintegral_sq_fourier_le_sum_of_coord (f : Lp K 2 (volume : Measure (Pos d)))
    {A : Fin d → ℝ≥0∞}
    (h : ∀ j, ∀ t : ℝ, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * A j) :
    ENNReal.ofReal ((2 * Real.pi) ^ 2) *
      ∫⁻ ξ, ‖ξ‖ₑ ^ 2 * ‖(𝓕 f : Lp K 2 (volume : Measure (Pos d))) ξ‖ₑ ^ 2 ≤ ∑ j, A j := by
  refine le_trans (le_of_eq ?_) (dirichlet_le_sum_of_coord (Lp.memLp f) h)
  rw [dirichlet_eq_fourier, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun ξ => ?_
  rw [← mul_assoc, ← ofReal_norm ξ, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]

theorem sum_diffSq_le_of_isGradConst {F : Type*} [NormedAddCommGroup F] {f : Pos d → F}
    {A : ℝ≥0∞} (h : IsGradConst f A) (t : ℝ) :
    ∑ j, diffSq f (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * (d * A) := by
  calc _ ≤ ∑ _j : Fin d, ‖t‖ₑ ^ 2 * A := Finset.sum_le_sum fun j _ => by
        simpa [eNorm_smul, ← ofReal_norm (EuclideanSpace.single j (1 : ℝ))] using
          h (t • EuclideanSpace.single j (1 : ℝ))
    _ = _ := by simp [mul_left_comm]

/-- If `f ∈ L²` has the gradient constant `A`, then `∫ |∇f|² ≤ d A`. -/
theorem IsGradConst.dirichlet_le {f : Pos d → K} {A : ℝ≥0∞} (h : IsGradConst f A)
    (hf : MemLp f 2 volume) : dirichlet f ≤ d * A :=
  (dirichlet_le_iff hf).2 (sum_diffSq_le_of_isGradConst h)

/-- `IsGradConst.dirichlet_le` for real functions. -/
theorem IsGradConst.dirichlet_le_real {f : Pos d → ℝ} {A : ℝ≥0∞} (h : IsGradConst f A)
    (hf : MemLp f 2 volume) : dirichlet f ≤ d * A :=
  (dirichlet_le_iff_real hf).2 (sum_diffSq_le_of_isGradConst h)

/-- A function in `L²` with a finite gradient constant belongs to `H¹`. -/
theorem IsGradConst.memH1 {f : Pos d → K} {A : ℝ≥0∞} (h : IsGradConst f A) (hA : A ≠ ⊤)
    (hf : MemLp f 2 volume) : MemH1 f :=
  dirichlet_lt_top_iff.1 ((h.dirichlet_le hf).trans_lt (by finiteness))

/-- `IsGradConst.memH1` for real functions. -/
theorem IsGradConst.memH1_real {f : Pos d → ℝ} {A : ℝ≥0∞} (h : IsGradConst f A) (hA : A ≠ ⊤)
    (hf : MemLp f 2 volume) : MemH1 f :=
  dirichlet_lt_top_iff.1 ((h.dirichlet_le_real hf).trans_lt (by finiteness))

/-- **Comparison of energies of families.**  Let `v_i ∈ L²`, and suppose that
`∑_i |v_i(x) - v_i(y)|² ≤ ∑_j |w_j(x) - w_j(y)|² + C |r(x) - r(y)|²` for almost all points `x`, `y`
(those with the property `p`).  Then `∑_i ∫ |∇v_i|² ≤ ∑_j ∫ |∇w_j|² + C ∫ |∇r|²`. -/
theorem tsum_dirichlet_le {ι κ : Type*} [Countable ι] [Countable κ] {K' : Type*}
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] {v : ι → Pos d → K}
    {w : κ → Pos d → K'} {r : Pos d → ℝ} {C : ℝ≥0∞} {p : Pos d → Prop} (hp : ∀ᵐ x, p x)
    (hv : ∀ i, MemLp (v i) 2 volume) (hw : ∀ j, AEStronglyMeasurable (w j))
    (hr : AEStronglyMeasurable r)
    (h : ∀ x y, p x → p y → ∑' i, ‖v i x - v i y‖ₑ ^ 2 ≤
      ∑' j, ‖w j x - w j y‖ₑ ^ 2 + C * ‖r x - r y‖ₑ ^ 2) :
    ∑' i, dirichlet (v i) ≤ ∑' j, dirichlet (w j) + C * dirichlet r := by
  refine tsum_dirichlet_le_of_frequently hv (Eventually.of_forall fun t => ?_).frequently
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  calc _ ≤ ∑ l, (∑' j, diffSq (w j) (t • EuclideanSpace.single l (1 : ℝ)) +
        C * diffSq r (t • EuclideanSpace.single l (1 : ℝ))) :=
        Finset.sum_le_sum fun l _ =>
          tsum_diffSq_le hp (fun i => (hv i).aestronglyMeasurable) hw hr h _
    _ = ∑' j, ∑ l, diffSq (w j) (t • EuclideanSpace.single l (1 : ℝ)) +
        C * ∑ l, diffSq r (t • EuclideanSpace.single l (1 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum,
          Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ ∑' j, ‖t‖ₑ ^ 2 * dirichlet (w j) + C * (‖t‖ₑ ^ 2 * dirichlet r) := by
        gcongr with j
        · exact sum_diffSq_le_dirichlet _ t
        · exact sum_diffSq_le_dirichlet_real _ t
    _ = _ := by rw [ENNReal.tsum_mul_left]; ring

/-- `tsum_dirichlet_le` for a family of functions of one real function `r`. -/
theorem tsum_dirichlet_le_real {ι : Type*} [Countable ι] {v : ι → Pos d → ℝ}
    {r : Pos d → ℝ} {C : ℝ≥0∞} {p : Pos d → Prop} (hp : ∀ᵐ x, p x)
    (hv : ∀ i, MemLp (v i) 2 volume) (hr : AEStronglyMeasurable r)
    (h : ∀ x y, p x → p y → ∑' i, ‖v i x - v i y‖ₑ ^ 2 ≤ C * ‖r x - r y‖ₑ ^ 2) :
    ∑' i, dirichlet (v i) ≤ C * dirichlet r := by
  have h1 := tsum_dirichlet_le (κ := PEmpty.{1}) (K' := ℂ) (w := fun _ _ => 0)
    (v := fun i x => (v i x : ℂ)) (C := C) hp (fun i => (hv i).ofReal)
    (fun j => j.elim) hr fun x y hx hy => by
      have e (a b : ℝ) : ‖(a : ℂ) - b‖ₑ = ‖a - b‖ₑ := by
        rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      simpa only [e, tsum_empty, zero_add] using h x y hx hy
  simpa only [dirichlet_ofReal, tsum_empty, zero_add] using h1

/-- **Many functions of one real function.**  If `v_i - c_i ∈ L²` and
`∑_i |v_i(x) - v_i(y)|² ≤ C |r(x) - r(y)|²` for almost all points `x`, `y`, then the `v_i` have
gradient constants `A_i` with `∑_i A_i ≤ C ∫ |∇r|²`. -/
theorem exists_isGradConst_tsum_le {ι : Type*} [Countable ι] {v : ι → Pos d → ℝ} {c : ι → ℝ}
    {r : Pos d → ℝ} {C : ℝ≥0∞} {p : Pos d → Prop} (hp : ∀ᵐ x, p x)
    (hv : ∀ i, MemLp (fun x => v i x - c i) 2 volume) (hr : AEStronglyMeasurable r)
    (h : ∀ x y, p x → p y → ∑' i, ‖v i x - v i y‖ₑ ^ 2 ≤ C * ‖r x - r y‖ₑ ^ 2) :
    ∃ A : ι → ℝ≥0∞, (∀ i, IsGradConst (v i) (A i)) ∧ ∑' i, A i ≤ C * dirichlet r := by
  refine ⟨fun i => dirichlet fun x => v i x - c i, fun i => ?_, ?_⟩
  · simpa using (isGradConst_dirichlet_real fun x => v i x - c i).add_const (c i)
  · refine tsum_dirichlet_le_real hp hv hr fun x y hx hy => ?_
    simpa only [sub_sub_sub_cancel_right] using h x y hx hy

theorem sum_liminf_le_liminf_sum {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    (u : κ → ι → ℝ≥0∞) :
    ∑ j ∈ s, liminf (u j) l ≤ liminf (fun k => ∑ j ∈ s, u j k) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add le_rfl ih).trans (ENNReal.le_liminf_add _ _)

/-- **Lower semicontinuity of the energy**: Fatou's lemma for `∫ |∇f|²`. -/
theorem dirichlet_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → Pos d → K} {f₀ : Pos d → K} (hf : ∀ k, AEStronglyMeasurable (f k))
    (hf₀ : MemLp f₀ 2 volume) (hlim : ∀ᵐ x, Tendsto (fun k => f k x) l (𝓝 (f₀ x))) :
    dirichlet f₀ ≤ liminf (fun k => dirichlet (f k)) l := by
  refine dirichlet_le_of_frequently hf₀ (Eventually.of_forall fun t => ?_).frequently
  calc _ ≤ ∑ j, liminf (fun k => diffSq (f k) (t • EuclideanSpace.single j (1 : ℝ))) l :=
        Finset.sum_le_sum fun j _ => diffSq_le_liminf hf hlim _
    _ ≤ liminf (fun k => ∑ j, diffSq (f k) (t • EuclideanSpace.single j (1 : ℝ))) l :=
        sum_liminf_le_liminf_sum _ _
    _ ≤ liminf (fun k => ‖t‖ₑ ^ 2 * dirichlet (f k)) l :=
        liminf_le_liminf (.of_forall fun k => sum_diffSq_le_dirichlet (f k) t)
    _ = _ := ENNReal.liminf_const_mul_of_ne_top (by finiteness)

/-- `dirichlet_le_liminf` for real functions. -/
theorem dirichlet_le_liminf_real {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → Pos d → ℝ} {f₀ : Pos d → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k))
    (hf₀ : MemLp f₀ 2 volume) (hlim : ∀ᵐ x, Tendsto (fun k => f k x) l (𝓝 (f₀ x))) :
    dirichlet f₀ ≤ liminf (fun k => dirichlet (f k)) l := by
  simp_rw [← dirichlet_ofReal]
  refine dirichlet_le_liminf
    (fun k => Complex.continuous_ofReal.comp_aestronglyMeasurable (hf k)) hf₀.ofReal ?_
  filter_upwards [hlim] with x hx
  exact (Complex.continuous_ofReal.tendsto _).comp hx

end Converse

/-! ## Densities -/

section Density

variable {d : ℕ} {ρ : Pos d → ℝ}

/-- **`gradCost ρ = ∫ |∇√ρ|²` is a gradient constant of `√ρ`**, for every `ρ`. -/
theorem isGradConst_sqrt (ρ : Pos d → ℝ) : IsGradConst (fun x => √(ρ x)) (gradCost ρ) :=
  isGradConst_dirichlet_real _

/-- The sharp form in the coordinate directions. -/
theorem sum_diffSq_sqrt_le (ρ : Pos d → ℝ) (t : ℝ) :
    ∑ j, diffSq (fun x => √(ρ x)) (t • EuclideanSpace.single j (1 : ℝ)) ≤ ‖t‖ₑ ^ 2 * gradCost ρ :=
  sum_diffSq_le_dirichlet_real _ t

/-- A function of `√ρ` that is `L`-Lipschitz on `[0,∞)` has the gradient constant `L² P`. -/
theorem isGradConst_comp_sqrt {F : Type*} [NormedAddCommGroup F] (ρ : Pos d → ℝ) {Φ : ℝ → F}
    {L : ℝ≥0} (hΦ : LipschitzOnWith L Φ (Set.Ici 0)) :
    IsGradConst (fun x => Φ (√(ρ x))) ((L : ℝ≥0∞) ^ 2 * gradCost ρ) :=
  (isGradConst_sqrt ρ).comp_lipschitzOn hΦ (.of_forall fun x => Real.sqrt_nonneg (ρ x))

theorem IsH1Density.memLp_sqrt (h : IsH1Density ρ) : MemLp (fun x => √(ρ x)) 2 volume :=
  h.sqrt_memH1.elim fun _ hG => hG.memLp

/-- **Many functions of `√ρ`.**  If `∑_i |Φ_i(s) - Φ_i(s')|² ≤ C |s - s'|²` for `s, s' ≥ 0` and
`Φ_i(√ρ) - c_i ∈ L²`, then the functions `Φ_i(√ρ)` have gradient constants `A_i` with
`∑_i A_i ≤ C ∫ |∇√ρ|²`. -/
theorem IsH1Density.exists_isGradConst_tsum_le (h : IsH1Density ρ) {ι : Type*} [Countable ι]
    {Φ : ι → ℝ → ℝ} {c : ι → ℝ} {C : ℝ≥0∞}
    (hΦ : ∀ i, MemLp (fun x => Φ i (√(ρ x)) - c i) 2 volume)
    (hC : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → ∑' i, ‖Φ i s - Φ i s'‖ₑ ^ 2 ≤ C * ‖s - s'‖ₑ ^ 2) :
    ∃ A : ι → ℝ≥0∞, (∀ i, IsGradConst (fun x => Φ i (√(ρ x))) (A i)) ∧
      ∑' i, A i ≤ C * gradCost ρ :=
  Kinetic.exists_isGradConst_tsum_le (p := fun _ => True) (.of_forall fun _ => trivial) hΦ
    h.memLp_sqrt.aestronglyMeasurable
    fun x y _ _ => hC _ _ (Real.sqrt_nonneg (ρ x)) (Real.sqrt_nonneg (ρ y))

/-- A nonnegative integrable function whose square root has a finite gradient constant is one of
the densities of the headlines. -/
theorem IsGradConst.isH1Density {A : ℝ≥0∞} (h : IsGradConst (fun x => √(ρ x)) A) (hA : A ≠ ⊤)
    (h0 : ∀ᵐ x, 0 ≤ ρ x) (hi : Integrable ρ) : IsH1Density ρ := by
  refine ⟨h0, h.memH1_real hA ?_⟩
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).2 (hi.congr ?_)
  filter_upwards [h0] with x hx
  exact (Real.sq_sqrt hx).symm

end Density

/-! ## Measurability in `(x,z)` and weights in `z` -/

section Joint

variable {d : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
variable {w : Pos d → F} {u : Pos d → F'} {A B : ℝ≥0∞}

/-- `(x,z) ↦ w(x+z)` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_shift_prod (hw : AEStronglyMeasurable w) :
    AEStronglyMeasurable (fun p : Pos d × Pos d => w (p.1 + p.2)) (volume.prod volume) :=
  hw.comp_quasiMeasurePreserving (quasiMeasurePreserving_add volume volume)

/-- `(x,z) ↦ w(x+z) - w(x)` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_diff_prod (hw : AEStronglyMeasurable w) :
    AEStronglyMeasurable (fun p : Pos d × Pos d => w (p.1 + p.2) - w p.1) (volume.prod volume) :=
  (aestronglyMeasurable_shift_prod hw).sub hw.comp_fst

/-- `(x,z) ↦ w(x+z) - w(x)` is measurable if `w` is. -/
theorem measurable_diff_prod [MeasurableSpace F] [MeasurableSub₂ F] (hw : Measurable w) :
    Measurable fun p : Pos d × Pos d => w (p.1 + p.2) - w p.1 := by fun_prop

/-- `z ↦ ∫ |w(x+z) - w(x)|² dx` is almost everywhere measurable. -/
theorem aemeasurable_diffSq (hw : AEStronglyMeasurable w) : AEMeasurable (diffSq w) :=
  ((aestronglyMeasurable_diff_prod hw).eNorm.pow_const 2).lintegral_prod_left'

/-- The substitution `(x,z) ↦ (x+z,-z)` preserves Lebesgue measure on `ℝ^d × ℝ^d`. -/
theorem measurePreserving_flip : MeasurePreserving (fun p : Pos d × Pos d => (p.1 + p.2, -p.2))
    (volume.prod volume) (volume.prod volume) := by
  have h1 := measurePreserving_add_prod (volume : Measure (Pos d)) (volume : Measure (Pos d))
  exact ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp h1

/-- `∫ |w(x+z) - w(x)| |u(x+z) - u(x)| dx ≤ |z|² (A + B)/2`. -/
theorem lintegral_diff_mul_diff_le (hwA : IsGradConst w A) (huB : IsGradConst u B)
    (hw : AEStronglyMeasurable w) (z : Pos d) :
    2 * ∫⁻ x, ‖w (x + z) - w x‖ₑ * ‖u (x + z) - u x‖ₑ ≤ ‖z‖ₑ ^ 2 * (A + B) := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine (lintegral_mono fun x => ennreal_two_mul_le _ _).trans ?_
  rw [lintegral_add_left' (aemeasurable_diff hw z), mul_add]
  exact add_le_add (hwA z) (huB z)

/-- `∫∫ k(z) |w(x+z) - w(x)|² dz dx ≤ A ∫ |z|² k(z) dz` for a weight `k ≥ 0`. -/
theorem lintegral_lintegral_weight_diff_le (hwA : IsGradConst w A) (hw : AEStronglyMeasurable w)
    {k : Pos d → ℝ≥0∞} (hk : AEMeasurable k) :
    ∫⁻ x, ∫⁻ z, k z * ‖w (x + z) - w x‖ₑ ^ 2 ≤ (∫⁻ z, ‖z‖ₑ ^ 2 * k z) * A := by
  have hm := (aestronglyMeasurable_diff_prod hw).eNorm.pow_const 2
  rw [lintegral_lintegral_swap (hk.comp_snd.mul hm),
    ← lintegral_mul_const'' _ (by fun_prop)]
  refine lintegral_mono fun z => ?_
  rw [lintegral_const_mul'' _ (aemeasurable_diff hw z), mul_comm (‖z‖ₑ ^ 2), mul_assoc]
  gcongr
  exact hwA z

/-- Cauchy-Schwarz with a weight: `(∫ k g)² ≤ ∫ k · ∫ k g²` in `[0,∞]`. -/
theorem sq_lintegral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {k g : X → ℝ≥0∞}
    (hk : AEMeasurable k μ) (hg : AEMeasurable g μ) :
    (∫⁻ z, k z * g z ∂μ) ^ 2 ≤ (∫⁻ z, k z ∂μ) * ∫⁻ z, k z * g z ^ 2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hk.pow_const (1 / 2 : ℝ)) ((hk.pow_const (1 / 2 : ℝ)).mul hg)
  have h2 (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h3 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, ← mul_assoc, h2, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h3] at h1
  refine (pow_le_pow_left h1 2).trans (le_of_eq ?_)
  have h4 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by rw [sq, h2]
  rw [mul_pow, h4, h4]
  simp

/-- `∫ (∫ k(z) |w(x+z) - w(x)| dz)² dx ≤ ∫ k · ∫ |z|² k(z) dz · A` for a weight `k ≥ 0`. -/
theorem lintegral_sq_lintegral_weight_diff_le (hwA : IsGradConst w A)
    (hw : AEStronglyMeasurable w) {k : Pos d → ℝ≥0∞} (hk : AEMeasurable k) :
    ∫⁻ x, (∫⁻ z, k z * ‖w (x + z) - w x‖ₑ) ^ 2 ≤
      (∫⁻ z, k z) * ((∫⁻ z, ‖z‖ₑ ^ 2 * k z) * A) := by
  have hm := (aestronglyMeasurable_diff_prod hw).eNorm.pow_const 2
  calc _ ≤ ∫⁻ x, (∫⁻ z, k z) * ∫⁻ z, k z * ‖w (x + z) - w x‖ₑ ^ 2 := by
        refine lintegral_mono fun x => sq_lintegral_mul_le hk ?_
        have h1 : AEStronglyMeasurable fun z => w (x + z) :=
          hw.comp_measurePreserving (measurePreserving_add_left volume x)
        exact (h1.sub aestronglyMeasurable_const).eNorm
    _ = (∫⁻ z, k z) * ∫⁻ x, ∫⁻ z, k z * ‖w (x + z) - w x‖ₑ ^ 2 :=
        lintegral_const_mul'' _ (hk.comp_snd.mul hm).lintegral_prod_right'
    _ ≤ _ := by
        gcongr
        exact lintegral_lintegral_weight_diff_le hwA hw hk

end Joint

end Kinetic

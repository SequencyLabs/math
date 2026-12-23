/-
Kinetic energy at prescribed density: the commutator bound.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Difference
public import Kinetic.Core.Weight

/-!
# The commutator bound (`notes/proof/LOWER.md`, Lemma 4)

Let `K` be a measurable Hermitian kernel on `E × E` with `|K(x,y)| ≤ k(x-y)` and
`∫ k T₁ ≤ M < ∞`.  Let `|e| ≤ 1`, `a(x) = G(e·x + r)` and `ω(x) = ϖ(e·x + r)`.  Then for `ψ ∈ L²`
the double integral `Z = ∬ a(x) conj ψ(x) K(x,y) ψ(y)` converges absolutely
(`integrable_commutator`), and `2 |Im Z| ≤ M ∫ ω |ψ|²` (`two_mul_abs_im_commutator_le`).  The
dominating function `k` need not be even.

Proof: `2i Im Z = ∬ (a(x) - a(y)) conj ψ(x) K(x,y) ψ(y)` by the exchange of `x` and `y`, and
`|a(x) - a(y)| ≤ T₁(x-y) ω(x)^{1/2} ω(y)^{1/2}` (`abs_slowG_sub_le_polyT`).  Both steps use
`lintegral_sub_mul_fst`, `lintegral_sub_mul_snd` and `2st ≤ s² + t²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Kinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `∬ g(x-y) F(x) dx dy = ∫ g ∫ F`. -/
theorem lintegral_sub_mul_fst {g F : E → ℝ≥0∞} (hg : Measurable g) (hF : Measurable F) :
    ∫⁻ p : E × E, g (p.1 - p.2) * F p.1 ∂(volume.prod volume) = (∫⁻ z, g z) * ∫⁻ x, F x := by
  rw [lintegral_prod _ (by fun_prop)]
  simp only
  have h (x : E) : ∫⁻ y, g (x - y) * F x = (∫⁻ z, g z) * F x := by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self g x]
  simp_rw [h]
  rw [lintegral_const_mul _ hF]

/-- `∬ g(x-y) F(y) dx dy = ∫ g ∫ F`. -/
theorem lintegral_sub_mul_snd {g F : E → ℝ≥0∞} (hg : Measurable g) (hF : Measurable F) :
    ∫⁻ p : E × E, g (p.1 - p.2) * F p.2 ∂(volume.prod volume) = (∫⁻ z, g z) * ∫⁻ x, F x := by
  rw [lintegral_prod_symm _ (by fun_prop)]
  simp only
  have h (y : E) : ∫⁻ x, g (x - y) * F y = (∫⁻ z, g z) * F y := by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_right_eq_self g y]
  simp_rw [h]
  rw [lintegral_const_mul _ hF]

/-- `2 ∬ g(x-y) f(x) f(y) dx dy ≤ 2 ∫ g ∫ f²`. -/
theorem lintegral_sub_mul_mul_le {g f : E → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ p : E × E, g (p.1 - p.2) * (f p.1 * f p.2) ∂(volume.prod volume) ≤
      (∫⁻ z, g z) * ∫⁻ x, f x ^ 2 := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  refine (ENNReal.mul_le_mul_iff_right h2 ENNReal.ofNat_ne_top).1 ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  calc _ ≤ ∫⁻ p : E × E, (g (p.1 - p.2) * f p.1 ^ 2 + g (p.1 - p.2) * f p.2 ^ 2)
        ∂(volume.prod volume) := lintegral_mono fun p => by
          simp only
          rw [← mul_add, mul_left_comm]
          gcongr
          exact ennreal_two_mul_le _ _
    _ = 2 * ((∫⁻ z, g z) * ∫⁻ x, f x ^ 2) := by
          rw [lintegral_add_left (by fun_prop), lintegral_sub_mul_fst hg (hf.pow_const 2),
            lintegral_sub_mul_snd hg (hf.pow_const 2), two_mul]

section Commutator

variable {κ : ℕ} {k : E → ℝ} {M : ℝ} {K : E → E → ℂ} {e : E}

/-- **Absolute convergence** of `∬ a(x) conj ψ(x) K(x,y) ψ(y) dx dy` for bounded measurable `a`. -/
theorem integrable_commutator (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hM : ∫⁻ z, ENNReal.ofReal (k z * polyT (κ + 1) z) ≤ ENNReal.ofReal M)
    (hK : Measurable fun p : E × E => K p.1 p.2) (hKk : ∀ x y, ‖K x y‖ ≤ k (x - y))
    {a : E → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A)
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E => (a p.1 : ℂ) * conj (ψ p.1) * (K p.1 p.2 * ψ p.2))
      (volume.prod volume) := by
  have hψ : Measurable ψ := (Lp.stronglyMeasurable ψ).measurable
  have hg : Measurable fun z => ENNReal.ofReal (k z * polyT (κ + 1) z) :=
    (hk.mul (continuous_polyT _).measurable).ennreal_ofReal
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ p : E × E, ‖(a p.1 : ℂ) * conj (ψ p.1) * (K p.1 p.2 * ψ p.2)‖ₑ
      ∂(volume.prod volume) ≤ ∫⁻ p : E × E, ENNReal.ofReal A *
        (ENNReal.ofReal (k (p.1 - p.2) * polyT (κ + 1) (p.1 - p.2)) * (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ))
          ∂(volume.prod volume) := lintegral_mono fun p => by
    have e1 : ‖(a p.1 : ℂ)‖ₑ ≤ ENNReal.ofReal A := by
      rw [← ofReal_norm, Complex.norm_real]
      exact ENNReal.ofReal_le_ofReal (hA _)
    have e2 : ‖K p.1 p.2‖ₑ ≤ ENNReal.ofReal (k (p.1 - p.2) * polyT (κ + 1) (p.1 - p.2)) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hKk _ _).trans
        (le_mul_of_one_le_right (hk0 _) (one_le_polyT _ _)))
    have e3 : ‖conj (ψ p.1)‖ₑ = ‖ψ p.1‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
    simp only [eNorm_mul, e3]
    calc _ = ‖(a p.1 : ℂ)‖ₑ * (‖K p.1 p.2‖ₑ * (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ)) := by ring
      _ ≤ _ := by gcongr
  have hm : Measurable fun p : E × E =>
      ENNReal.ofReal (k (p.1 - p.2) * polyT (κ + 1) (p.1 - p.2)) * (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) :=
    (hg.comp (measurable_fst.sub measurable_snd)).mul
      ((hψ.comp measurable_fst).eNorm.mul (hψ.comp measurable_snd).eNorm)
  refine h1.trans_lt ?_
  rw [lintegral_const_mul _ hm]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_sub_mul_mul_le hg hψ.eNorm).trans_lt (ENNReal.mul_lt_top
      (hM.trans_lt ENNReal.ofReal_lt_top) ?_))
  rw [← lp_enorm_sq]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- **Lemma 4.**  `2 |Im ∫ a(x) conj ψ(x) ∫ K(x,y) ψ(y) dy dx| ≤ M ∫ ω |ψ|²` with
`a(x) = G(e·x + r)`, `ω(x) = ϖ(e·x + r)`. -/
theorem two_mul_abs_im_commutator_le (hκ : 1 ≤ κ) (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hM0 : 0 ≤ M) (hM : ∫⁻ z, ENNReal.ofReal (k z * polyT (κ + 1) z) ≤ ENNReal.ofReal M)
    (hK : Measurable fun p : E × E => K p.1 p.2) (hKk : ∀ x y, ‖K x y‖ ≤ k (x - y))
    (hKc : ∀ x y, K y x = conj (K x y)) (he : ‖e‖ ≤ 1) (r : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    2 * |(∫ x, (slowG κ (inner ℝ e x + r) : ℂ) * conj (ψ x) * ∫ y, K x y * ψ y).im| ≤
      M * ∫ x, slowW κ (inner ℝ e x + r) * ‖ψ x‖ ^ 2 := by
  have hψ : Measurable ψ := (Lp.stronglyMeasurable ψ).measurable
  have hg : Measurable fun z => ENNReal.ofReal (k z * polyT (κ + 1) z) :=
    (hk.mul (continuous_polyT _).measurable).ennreal_ofReal
  set a : E → ℝ := fun x => slowG κ (inner ℝ e x + r) with ha
  set ω : E → ℝ := fun x => slowW κ (inner ℝ e x + r) with hω
  have hin : Continuous fun x : E => (inner ℝ e x + r : ℝ) := by fun_prop
  have ham : Measurable a := ((continuous_slowG hκ).comp hin).measurable
  have hωm : Measurable ω := ((continuous_slowW κ).comp hin).measurable
  have hω0 : ∀ x, 0 ≤ ω x := fun x => (slowW_pos κ _).le
  set F : E × E → ℂ := fun p => (a p.1 : ℂ) * conj (ψ p.1) * (K p.1 p.2 * ψ p.2) with hF
  have hFi : Integrable F (volume.prod volume) :=
    integrable_commutator hk hk0 hM hK hKk ham (fun x => abs_slowG_le hκ _) ψ
  set Z : ℂ := ∫ x, (a x : ℂ) * conj (ψ x) * ∫ y, K x y * ψ y with hZ
  have hZ1 : Z = ∫ p, F p ∂(volume.prod volume) := by
    rw [integral_prod _ hFi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hF]
    rw [integral_const_mul]
  have hZ2 : conj Z = ∫ p : E × E, conj (F p.swap) ∂(volume.prod volume) := by
    rw [hZ1, ← integral_conj, ← integral_prod_swap]
  have hZ3 : Z - conj Z = ∫ p : E × E, ((a p.1 - a p.2 : ℝ) : ℂ) * conj (ψ p.1) *
      (K p.1 p.2 * ψ p.2) ∂(volume.prod volume) := by
    have hFs : Integrable (fun p : E × E => conj (F p.swap)) (volume.prod volume) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hFi.swap)
    rw [hZ2, hZ1, ← integral_sub hFi hFs]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hF, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, Complex.ofReal_sub]
    rw [hKc p.1 p.2, Complex.conj_conj]
    ring
  set f : E → ℝ≥0∞ := fun x => ENNReal.ofReal √(ω x) * ‖ψ x‖ₑ with hf
  have hfm : Measurable f := hωm.sqrt.ennreal_ofReal.mul hψ.eNorm
  have hf2 : ∀ x, f x ^ 2 = ENNReal.ofReal (ω x * ‖ψ x‖ ^ 2) := fun x => by
    rw [hf, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hω0 x),
      ENNReal.ofReal_mul (hω0 x), ofReal_norm_sq]
  have hωi : Integrable fun x => ω x * ‖ψ x‖ ^ 2 :=
    ((Lp.memLp ψ).integrable_norm_pow two_ne_zero).bdd_mul (c := 1) hωm.aestronglyMeasurable
      (.of_forall fun x => by simpa [Real.norm_eq_abs] using abs_slowW_le κ _)
  have key : ‖Z - conj Z‖ₑ ≤ ENNReal.ofReal (M * ∫ x, ω x * ‖ψ x‖ ^ 2) := by
    rw [hZ3]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc _ ≤ ∫⁻ p : E × E, ENNReal.ofReal (k (p.1 - p.2) * polyT (κ + 1) (p.1 - p.2)) *
          (f p.1 * f p.2) ∂(volume.prod volume) := lintegral_mono fun p => ?_
      _ ≤ _ := lintegral_sub_mul_mul_le hg hfm
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (∫ x, ω x * ‖ψ x‖ ^ 2) := by
          gcongr
          rw [ofReal_integral_eq_lintegral_ofReal hωi
            (.of_forall fun x => mul_nonneg (hω0 x) (sq_nonneg _))]
          exact (lintegral_congr hf2).le
      _ = _ := (ENNReal.ofReal_mul hM0).symm
    have e1 : |a p.1 - a p.2| ≤ polyT (κ + 1) (p.1 - p.2) * (√(ω p.1) * √(ω p.2)) := by
      refine (abs_slowG_sub_le_polyT hκ he (z := p.1 - p.2)
        (by rw [inner_sub_right]; ring)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (polyT_pos _ _).le
      rw [← Real.sqrt_mul (hω0 _)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min (slowW_pos κ _).le (slowW_pos κ _).le) (hω0 _)
    simp only [hf]
    rw [← ofReal_norm, ← ofReal_norm (ψ p.1), ← ofReal_norm (ψ p.2),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (polyT_pos _ _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    calc _ ≤ polyT (κ + 1) (p.1 - p.2) * (√(ω p.1) * √(ω p.2)) * ‖ψ p.1‖ *
          (k (p.1 - p.2) * ‖ψ p.2‖) := by
          have := hk0 (p.1 - p.2)
          have := (polyT_pos (κ + 1) (p.1 - p.2)).le
          gcongr
          exact hKk _ _
      _ = _ := by ring
  have h5 : ‖Z - conj Z‖ = 2 * |Z.im| := by
    rw [Complex.sub_conj]
    simp
  have h6 : 0 ≤ M * ∫ x, ω x * ‖ψ x‖ ^ 2 :=
    mul_nonneg hM0 (integral_nonneg fun x => mul_nonneg (hω0 x) (sq_nonneg _))
  rw [← h5]
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff h6] at key

end Commutator

end Kinetic

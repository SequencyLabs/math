module

public import Kinetic.Core.Bessel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Partial inner products on a product space

For `Φ ∈ L²(X × Y)` and `e ∈ L²(Y)` let `pin Φ e x = ∫ conj(e(y)) Φ(x,y) dy`.

* `memLp_pin`: `pin Φ e ∈ L²(X)`;
* `tsum_enorm_pin`: `∑_k |pin Φ b_k x|² = ∫ |Φ(x,y)|² dy` for an orthonormal basis `(b_k)`;
* `integral_pin`: `∫ conj(h) pin Φ e = conj ∫ conj(…)`, Fubini's theorem;
* `tsum_enorm_inner_pin`: `∑_k |⟨h, pin Φ b_k⟩|² = ∫ |∫ conj(h(x)) Φ(x,y) dx|² dy`;
* `exchange_nonneg`: `∫∫∫ conj(h(a) p(b,z)) h(b) p(a,z) da db dz ≥ 0`.

They are used for the one-particle density matrix of an antisymmetric function.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

namespace NextOrder.OneTheorem

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {κ : Measure Z}

/-- `∫ |f|² < ∞` in `[0,∞]`. -/
theorem lintegral_sq_lt_top {f : X → ℂ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  have h := (Kinetic.lp_enorm_sq (hf.toLp f)).symm
  rw [lintegral_congr_ae (g := fun x => ‖f x‖ₑ ^ 2) (hf.coeFn_toLp.mono fun x hx => by
    simp only [hx])] at h
  rw [h]
  exact ENNReal.pow_lt_top eNorm_lt_top

theorem memLp_two_iff {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  refine ⟨lintegral_sq_lt_top, fun h => ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [eNorm_pow, eNorm_norm]

/-- `∫ |f|²` in `[0,∞]` and as a real number. -/
theorem lintegral_sq_eq {f : X → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (.of_forall fun x => sq_nonneg _)]
  exact lintegral_congr fun x => (Kinetic.ofReal_norm_sq _).symm

theorem inner_toLp {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

theorem enorm_toLp_sq {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Kinetic.lp_enorm_sq]
  exact lintegral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

theorem integrable_conj_mul {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ :=
  hf.star.integrable_mul hg

/-- `(x,y) ↦ h(x) e(y)` is square integrable. -/
theorem memLp_tensor {h : X → ℂ} {e : Y → ℂ} (hh : MemLp h 2 μ) (he : MemLp e 2 ν) :
    MemLp (fun w : X × Y => h w.1 * e w.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun w : X × Y => h w.1 * e w.2) (μ.prod ν) :=
    hh.aestronglyMeasurable.comp_fst.mul he.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_mul, mul_pow]
  have h1 := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  exact h1.mul_prod ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he)

/-! ## The partial inner product -/

variable [SFinite ν]

/-- `∫ conj(e(y)) Φ(x,y) dy`. -/
noncomputable def pin (ν : Measure Y) (Φ : X × Y → ℂ) (e : Y → ℂ) (x : X) : ℂ :=
  ∫ y, conj (e y) * Φ (x, y) ∂ν

theorem aestronglyMeasurable_pin {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {e : Y → ℂ}
    (he : MemLp e 2 ν) : AEStronglyMeasurable (pin ν Φ e) μ :=
  AEStronglyMeasurable.integral_prod_right' (f := fun w : X × Y => conj (e w.2) * Φ w)
    (he.star.aestronglyMeasurable.comp_snd.mul hΦ.aestronglyMeasurable)

/-- Almost every section of `Φ` is square integrable. -/
theorem ae_memLp_section {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => Φ (x, y)) 2 ν := by
  have h1 := lintegral_sq_lt_top hΦ
  have hm : AEMeasurable (fun w => ‖Φ w‖ₑ ^ 2) (μ.prod ν) :=
    hΦ.aestronglyMeasurable.eNorm.pow_const 2
  rw [lintegral_prod _ hm] at h1
  filter_upwards [ae_lt_top' hm.lintegral_prod_right' h1.ne,
    hΦ.aestronglyMeasurable.prodMk_left] with x h2 h3
  exact (memLp_two_iff h3).2 h2

/-- `|pin Φ e x|² ≤ ∫|e|² ∫|Φ(x,y)|² dy` for almost every `x`. -/
theorem enorm_pin_sq_le {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {e : Y → ℂ}
    (he : MemLp e 2 ν) :
    ∀ᵐ x ∂μ, ‖pin ν Φ e x‖ₑ ^ 2 ≤ (∫⁻ y, ‖e y‖ₑ ^ 2 ∂ν) * ∫⁻ y, ‖Φ (x, y)‖ₑ ^ 2 ∂ν := by
  filter_upwards [ae_memLp_section hΦ] with x hx
  rw [← enorm_toLp_sq he, ← enorm_toLp_sq hx, pin, ← inner_toLp he hx, ← mul_pow]
  exact pow_le_pow_left (eNorm_inner_le_eNorm _ _) 2

theorem lintegral_pin_sq_le {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {e : Y → ℂ}
    (he : MemLp e 2 ν) :
    ∫⁻ x, ‖pin ν Φ e x‖ₑ ^ 2 ∂μ ≤
      (∫⁻ y, ‖e y‖ₑ ^ 2 ∂ν) * ∫⁻ w, ‖Φ w‖ₑ ^ 2 ∂μ.prod ν := by
  have hm : AEMeasurable (fun w => ‖Φ w‖ₑ ^ 2) (μ.prod ν) :=
    hΦ.aestronglyMeasurable.eNorm.pow_const 2
  rw [lintegral_prod _ hm, ← lintegral_const_mul' _ _ (lintegral_sq_lt_top he).ne]
  exact lintegral_mono_ae (enorm_pin_sq_le hΦ he)

theorem memLp_pin {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {e : Y → ℂ} (he : MemLp e 2 ν) :
    MemLp (pin ν Φ e) 2 μ :=
  (memLp_two_iff (aestronglyMeasurable_pin hΦ he)).2 ((lintegral_pin_sq_le hΦ he).trans_lt
    (ENNReal.mul_lt_top (lintegral_sq_lt_top he) (lintegral_sq_lt_top hΦ)))

/-- **Parseval's identity** in the second variable. -/
theorem tsum_enorm_pin {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    ∀ᵐ x ∂μ, ∑' k, ‖pin ν Φ (b k) x‖ₑ ^ 2 = ∫⁻ y, ‖Φ (x, y)‖ₑ ^ 2 ∂ν := by
  filter_upwards [ae_memLp_section hΦ] with x hx
  rw [← enorm_toLp_sq hx, ← b.tsum_eNorm_inner_sq]
  refine tsum_congr fun k => ?_
  rw [pin, ← inner_toLp (Lp.memLp (b k)) hx, Lp.toLp_coeFn]

variable [SFinite μ]

/-- **Fubini's theorem**: `∫ conj(h) pin Φ e = ∫ conj(e) pin' Φ h`, where `pin'` integrates over the
first variable. -/
theorem integral_pin {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {h : X → ℂ} {e : Y → ℂ}
    (hh : MemLp h 2 μ) (he : MemLp e 2 ν) :
    ∫ x, conj (h x) * pin ν Φ e x ∂μ = ∫ y, conj (e y) * pin μ (Φ ∘ Prod.swap) h y ∂ν := by
  have h1 := integrable_conj_mul (memLp_tensor hh he) hΦ
  calc ∫ x, conj (h x) * pin ν Φ e x ∂μ
      = ∫ x, ∫ y, conj (h x * e y) * Φ (x, y) ∂ν ∂μ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [pin]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [map_mul]; ring
    _ = ∫ y, ∫ x, conj (h x * e y) * Φ (x, y) ∂μ ∂ν := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [pin]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [map_mul, Function.comp_apply, Prod.swap_prod_mk]; ring

theorem memLp_swap {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) :
    MemLp (Φ ∘ Prod.swap) 2 (ν.prod μ) :=
  hΦ.comp_measurePreserving Measure.measurePreserving_swap

/-- The sum over the basis of the squares of `⟨h, pin Φ b_k⟩`. -/
theorem tsum_enorm_inner_pin {Φ : X × Y → ℂ} (hΦ : MemLp Φ 2 (μ.prod ν)) {h : X → ℂ}
    (hh : MemLp h 2 μ) {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    ∑' k, ‖∫ x, conj (h x) * pin ν Φ (b k) x ∂μ‖ₑ ^ 2 =
      ∫⁻ y, ‖pin μ (Φ ∘ Prod.swap) h y‖ₑ ^ 2 ∂ν := by
  have hc := memLp_pin (memLp_swap hΦ) hh
  rw [← enorm_toLp_sq hc, ← b.tsum_eNorm_inner_sq]
  refine tsum_congr fun k => ?_
  rw [integral_pin hΦ hh (Lp.memLp (b k)), ← inner_toLp (Lp.memLp (b k)) hc, Lp.toLp_coeFn]

/-! ## The exchange term -/

variable [SFinite κ]

/-- **The exchange term is nonnegative**: for `U(a,b,z) = h(a) p(b,z)`
`∫ conj(U(a,b,z)) U(b,a,z) = ∫ |∫ conj(h(a)) p(a,z) da|² dz ≥ 0`. -/
theorem exchange_nonneg {h : X → ℂ} {p : X × Z → ℂ} (hh : MemLp h 2 μ)
    (hp : MemLp p 2 (μ.prod κ)) :
    0 ≤ (∫ w : X × (X × Z), conj (h w.1 * p w.2) * (h w.2.1 * p (w.1, w.2.2))
      ∂μ.prod (μ.prod κ)).re := by
  have e1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × X) × Z ≃ᵐ X × (X × Z))
      ((μ.prod μ).prod κ) (μ.prod (μ.prod κ)) := measurePreserving_prodAssoc μ μ κ
  have hU : MemLp (fun w : (X × X) × Z => h w.1.1 * p (w.1.2, w.2)) 2 ((μ.prod μ).prod κ) :=
    (memLp_tensor hh hp).comp_measurePreserving e1
  have hs : MeasurePreserving (fun w : (X × X) × Z => (w.1.swap, w.2)) ((μ.prod μ).prod κ)
      ((μ.prod μ).prod κ) := Measure.measurePreserving_swap.prod (MeasurePreserving.id κ)
  have hV : MemLp (fun w : (X × X) × Z => h w.1.2 * p (w.1.1, w.2)) 2 ((μ.prod μ).prod κ) :=
    hU.comp_measurePreserving hs
  have h1 := integrable_conj_mul hU hV
  rw [← e1.integral_comp']
  have h2 : ∫ w : (X × X) × Z, conj (h w.1.1 * p (w.1.2, w.2)) * (h w.1.2 * p (w.1.1, w.2))
      ∂(μ.prod μ).prod κ = ∫ z, ((‖∫ a, conj (h a) * p (a, z) ∂μ‖ ^ 2 : ℝ) : ℂ) ∂κ := by
    rw [integral_prod_symm _ h1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    calc ∫ w : X × X, conj (h w.1 * p (w.2, z)) * (h w.2 * p (w.1, z)) ∂μ.prod μ
        = ∫ w : X × X, (conj (h w.1) * p (w.1, z)) * conj (conj (h w.2) * p (w.2, z))
            ∂μ.prod μ := by
          refine integral_congr_ae (.of_forall fun w => ?_)
          simp only [map_mul, Complex.conj_conj]; ring
      _ = (∫ a, conj (h a) * p (a, z) ∂μ) * ∫ a, conj (conj (h a) * p (a, z)) ∂μ :=
          integral_prod_mul (fun a => conj (h a) * p (a, z)) fun a =>
            conj (conj (h a) * p (a, z))
      _ = _ := by
          rw [integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change 0 ≤ (∫ w : (X × X) × Z, conj (h w.1.1 * p (w.1.2, w.2)) * (h w.1.2 * p (w.1.1, w.2))
    ∂(μ.prod μ).prod κ).re
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun z => by positivity

/-- An inequality in a Hilbert space, for the Pauli principle.  If `‖ψ‖ = 1`, `⟨f_i, ψ⟩ = s_i`,
`‖f_i‖² = t s_i` and `Re ⟨f_i, f_j⟩ ≤ 0` for `i ≠ j`, then `t ∑ s_i ≤ t²`. -/
theorem mul_sum_le_of_inner {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {ψ : H} {f : ι → H} {s : ι → ℝ} {t : ℝ} (h0 : ‖ψ‖ = 1)
    (h1 : ∀ i, inner ℂ (f i) ψ = (s i : ℂ)) (h2 : ∀ i, ‖f i‖ ^ 2 = t * s i)
    (h3 : ∀ i j, i ≠ j → (inner ℂ (f i) (f j)).re ≤ 0) : t * ∑ i, s i ≤ t ^ 2 := by
  classical
  have a1 : inner ℂ (∑ i, f i) ψ = ((∑ i, s i : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => h1 i
  have a2 : ‖∑ i, f i‖ ^ 2 ≤ t * ∑ i, s i := by
    have b1 : ‖∑ i, f i‖ ^ 2 = ∑ i, ∑ j, (inner ℂ (f i) (f j)).re := by
      rw [← @inner_self_eq_norm_sq ℂ, sum_inner]
      simp only [inner_sum]
      simp
    rw [b1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j, (inner ℂ (f i) (f j)).re ≤ ∑ j, if i = j then t * s i else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · subst h
            rw [← h2 i, ← @inner_self_eq_norm_sq ℂ]; exact le_rfl
          · exact h3 i j h
      _ = _ := by simp
  have a3 : 0 ≤ ‖(t : ℂ) • ψ - ∑ i, f i‖ ^ 2 := sq_nonneg _
  rw [@norm_sub_sq ℂ, norm_smul, h0, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inner_smul_left, ← inner_conj_symm, a1] at a3
  have a4 : RCLike.re (conj (t : ℂ) * conj ((∑ i, s i : ℝ) : ℂ)) = t * ∑ i, s i := by
    rw [Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
  rw [a4] at a3
  linarith

end NextOrder.OneTheorem

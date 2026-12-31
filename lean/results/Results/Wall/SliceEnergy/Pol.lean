import Results.Wall.Fields
import Results.Wall.Slices.Grad

/-! Package A27, part 2: the field integrated against a function of the position, polarised. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn)

noncomputable section

namespace Results.Wall.SliceE

variable {n : ℕ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A combination of two `L²` functions. -/
theorem memLp_add_smul {F G : E3 → E} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (c : ℂ) :
    MemLp (fun x => F x + c • G x) 2 volume :=
  hF.add (hG.const_smul c)

/-- The integral against a square integrable coefficient is linear. -/
theorem integral_smul_add_smul {θ : E3 → ℂ} (hθ : MemLp θ 2 volume) {F G : E3 → E}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (c : ℂ) :
    ∫ x, θ x • (F x + c • G x) = (∫ x, θ x • F x) + c • ∫ x, θ x • G x := by
  have i1 : Integrable fun x => θ x • F x := SlicesAux.integrable_smul_two hθ hF
  have i2 : Integrable fun x => θ x • G x := SlicesAux.integrable_smul_two hθ hG
  have i3 : Integrable fun x => c • (θ x • G x) := i2.smul c
  rw [← integral_smul, ← integral_add i1 i3]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [smul_add, smul_comm]

end Generic

/-- The field of a combination is the combination of the fields. -/
theorem fld_add_smul (Ψ Θ : Sec (n + 1)) (c : ℂ) (σ : Fin 2) :
    ∀ᵐ x, fld (Ψ + c • Θ) x σ = fld Ψ x σ + c • fld Θ x σ := by
  have hΨ := isFld_fld Ψ
  have hΘ := isFld_fld Θ
  have h : IsFld (Ψ + c • Θ) fun x σ => fld Ψ x σ + c • fld Θ x σ := by
    refine ⟨fun σ => memLp_add_smul (hΨ.memLp σ) (hΘ.memLp σ) c, fun f => ?_⟩
    have hcoef : ∀ τ : Fin 2, MemLp (fun x => conj ((f x) τ)) 2 volume := fun τ =>
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp'
        ((EuclideanSpace.proj (𝕜 := ℂ) τ).comp_memLp' (Lp.memLp f))
    have hsplit := fun τ : Fin 2 =>
      integral_smul_add_smul (hcoef τ) (hΨ.memLp τ) (hΘ.memLp τ) c
    rw [map_add, map_smul, hΨ.ann_eq f, hΘ.ann_eq f, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun τ _ => hsplit τ).symm
  exact (h.ae_eq σ).mono fun x hx => hx.symm

/-- Polarisation of `‖·‖²`. -/
theorem norm_add_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) :
    ‖a + b‖ ^ 2 - ‖a + (-1 : ℂ) • b‖ ^ 2 = 4 * (inner ℂ a b : ℂ).re := by
  rw [neg_one_smul, ← sub_eq_add_neg, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    RCLike.re_to_complex]
  ring

/-- `χ ⟨a(x)Ψ, a(x)Θ⟩` is integrable. -/
theorem integrable_weight_inner {χ : E3 → ℝ} (hm : Measurable χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C) {u v : E3 → Sec n} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable fun x => χ x * (inner ℂ (u x) (v x) : ℂ).re := by
  have h : Integrable fun x => (inner ℂ (u x) (v x) : ℂ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x a b
    rw [a, b]
  exact h.re.bdd_mul (c := C) hm.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))

/-- The components of a combination. -/
theorem wf_add_smul (Ψ Θ : Sec n) (c : ℂ) (s : Spin n) :
    ∀ᵐ x, wf (Ψ + c • Θ) s x = wf Ψ s x + c * wf Θ s x := by
  filter_upwards [Lp.coeFn_add ((Ψ : D69N.L2Spin n) s) (c • (Θ : D69N.L2Spin n) s),
    Lp.coeFn_smul c ((Θ : D69N.L2Spin n) s)] with x h1 h2
  change ((Ψ : D69N.L2Spin n) s + c • (Θ : D69N.L2Spin n) s : Lp ℂ 2 _) x = _
  rw [h1, Pi.add_apply, h2]
  rfl

/-- `Σ_σ ∫ χ(x) Re⟨a(x)Ψ, a(x)Θ⟩ dx = Σ_s ∫ (Σ_i χ(x_i)) Re(conj Ψ · Θ)`. -/
theorem sum_integral_fld_inner (Ψ Θ : Sec (n + 1)) {χ : E3 → ℝ} (hm : Measurable χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C) :
    ∑ σ, ∫ x, χ x * (inner ℂ (fld Ψ x σ) (fld Θ x σ) : ℂ).re
      = ∑ s, ∫ z, (∑ i, χ (z i)) * (conj (wf Ψ s z) * wf Θ s z).re := by
  have hW : Measurable fun z : Pos (n + 1) => ∑ i, χ (z i) :=
    Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  have hWb : ∀ z : Pos (n + 1), |∑ i, χ (z i)| ≤ (n + 1 : ℕ) * C := fun z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hC (z i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ∀ c : ℂ, ∀ σ : Fin 2, Integrable fun x => χ x * ‖fld Ψ x σ + c • fld Θ x σ‖ ^ 2 := by
    intro c σ
    have h : MemLp (fun x => fld Ψ x σ + c • fld Θ x σ) 2 volume :=
      memLp_add_smul ((isFld_fld Ψ).memLp σ) ((isFld_fld Θ).memLp σ) c
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).bdd_mul (c := C)
      hm.aestronglyMeasurable (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))
  have hL : ∀ c : ℂ, ∑ σ, ∫ x, χ x * ‖fld Ψ x σ + c • fld Θ x σ‖ ^ 2
      = avg (fun z => ∑ i, χ (z i)) (wf (Ψ + c • Θ)) := by
    intro c
    rw [← integral_fld_sq (Ψ + c • Θ) hm hC]
    refine Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
    filter_upwards [fld_add_smul Ψ Θ c σ] with x hx
    rw [hx]
  have hwf : ∀ (Ξ : Sec (n + 1)) (s : Spin (n + 1)), MemLp (wf Ξ s) 2 volume := fun Ξ s =>
    Lp.memLp ((Ξ : D69N.L2Spin (n + 1)) s)
  have hint : ∀ (Ξ : Sec (n + 1)) (s : Spin (n + 1)),
      Integrable fun z => (∑ i, χ (z i)) * ‖wf Ξ s z‖ ^ 2 := fun Ξ s =>
    ((memLp_two_iff_integrable_sq_norm (hwf Ξ s).aestronglyMeasurable).1 (hwf Ξ s)).bdd_mul
      hW.aestronglyMeasurable (.of_forall fun z => (Real.norm_eq_abs _).le.trans (hWb z))
  have key : ∑ σ, ∫ x, 4 * (χ x * (inner ℂ (fld Ψ x σ) (fld Θ x σ) : ℂ).re)
      = ∑ s, ∫ z, 4 * ((∑ i, χ (z i)) * (conj (wf Ψ s z) * wf Θ s z).re) := by
    have e1 : ∀ σ : Fin 2, ∫ x, 4 * (χ x * (inner ℂ (fld Ψ x σ) (fld Θ x σ) : ℂ).re)
        = (∫ x, χ x * ‖fld Ψ x σ + (1 : ℂ) • fld Θ x σ‖ ^ 2)
          - ∫ x, χ x * ‖fld Ψ x σ + (-1 : ℂ) • fld Θ x σ‖ ^ 2 := by
      intro σ
      rw [← integral_sub (hsq 1 σ) (hsq (-1) σ)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [← mul_sub, one_smul, norm_add_sq_sub]
      ring
    have e2 : ∀ s : Spin (n + 1),
        ∫ z, 4 * ((∑ i, χ (z i)) * (conj (wf Ψ s z) * wf Θ s z).re)
          = (∫ z, (∑ i, χ (z i)) * ‖wf (Ψ + (1 : ℂ) • Θ) s z‖ ^ 2)
            - ∫ z, (∑ i, χ (z i)) * ‖wf (Ψ + (-1 : ℂ) • Θ) s z‖ ^ 2 := by
      intro s
      rw [← integral_sub (hint _ s) (hint _ s)]
      refine integral_congr_ae ?_
      filter_upwards [wf_add_smul Ψ Θ 1 s, wf_add_smul Ψ Θ (-1) s] with z a b
      rw [a, b, one_mul, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_congr rfl fun s _ => e2 s,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, hL, hL]
    rfl
  simp only [integral_const_mul, ← Finset.mul_sum] at key
  linarith

end Results.Wall.SliceE

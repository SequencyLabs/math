import Results.Wall.SmoothStep.Slab

/-! Adjoint, composition and weak derivatives of the operators `ten χ θ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.SS

variable {n : ℕ} {χ θ χ' θ' : E3 → ℂ} {F G H V : Pos (n + 1) → ℂ}

/-- An a.e. property in the spectators holds a.e. in all variables. -/
theorem ae_tail {Q : Pos n → Prop} (h : ∀ᵐ w, Q w) : ∀ᵐ z : Pos (n + 1), Q (Fin.tail z) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0)
  have h2 : ∀ᵐ p : E3 × Pos n, Q p.2 := by
    have : ∀ᵐ p ∂((volume : Measure E3).prod (volume : Measure (Pos n))), Q p.2 :=
      Measure.quasiMeasurePreserving_snd.ae h
    exact this
  have h3 := hm.quasiMeasurePreserving.ae h2
  filter_upwards [h3] with z hz
  have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0 z).2 = Fin.tail z := by
    funext k
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
  rwa [e] at hz

/-- Replacing `x` is consing `x` on the tail. -/
theorem update_cons_tail (z : Pos (n + 1)) (x : E3) :
    Function.update z 0 x = Fin.cons x (Fin.tail z) := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  rw [Fin.update_cons_zero]

/-- `xint` sees only the tail of `z`. -/
theorem xint_tail (θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) (z : Pos (n + 1)) :
    xint θ G z = ∫ x, θ x * G (Fin.cons x (Fin.tail z)) := by
  simp only [xint, update_cons_tail]

/-- `xint` does not depend on `x`. -/
theorem xfree_xint (θ : E3 → ℂ) (G : Pos (n + 1) → ℂ) : XFree (xint θ G) := by
  intro z x
  simp only [xint, Function.update_idem]

/-- `x`-independent factors pass through `ten`. -/
theorem ten_mul (hF : XFree F) (G : Pos (n + 1) → ℂ) (z : Pos (n + 1)) :
    ten χ θ (fun y => F y * G y) z = F z * ten χ θ G z := by
  have e : ∀ x, F (Function.update z 0 x) = F z := hF z
  simp only [ten, xint, e]
  rw [show (∫ x, θ x * (F z * G (Function.update z 0 x)))
      = F z * ∫ x, θ x * G (Function.update z 0 x) from by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)]
  ring

/-- Composition of two such operators; no integrability is needed. -/
theorem ten_ten (χ θ χ' θ' : E3 → ℂ) (G : Pos (n + 1) → ℂ) (z : Pos (n + 1)) :
    ten χ θ (ten χ' θ' G) z = (∫ x, θ x * χ' x) * ten χ θ' G z := by
  have e : xint θ (ten χ' θ' G) z = (∫ x, θ x * χ' x) * xint θ' G z := by
    rw [show (∫ x, θ x * χ' x) * xint θ' G z = ∫ x, θ x * χ' x * xint θ' G z from
      (integral_mul_const _ _).symm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ten, xfree_xint θ' G z x, Function.update_self, mul_assoc]
  simp only [ten] at e ⊢
  rw [e]
  ring

/-- `ten χ θ G` is measurable. -/
theorem aesm_ten (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    (hG : AEStronglyMeasurable G volume) : AEStronglyMeasurable (ten χ θ G) volume := by
  refine aesm_of_cons ?_
  simp only [ten_cons]
  exact hχ.aestronglyMeasurable.comp_fst.mul
    (aesm_xint hθ.aestronglyMeasurable hG).comp_snd

/-- `ten` only depends on the almost everywhere class. -/
theorem xint_congr (h : G =ᵐ[volume] H) : ∀ᵐ z, xint θ G z = xint θ H z := by
  have h1 : ∀ᵐ p ∂((volume : Measure E3).prod (volume : Measure (Pos n))),
      G (Fin.cons p.1 p.2) = H (Fin.cons p.1 p.2) := mp_cons.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ w : Pos n, ∀ᵐ x : E3, G (Fin.cons x w) = H (Fin.cons x w) := by
    have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure (Pos n)))
      (ν := (volume : Measure E3))).quasiMeasurePreserving.ae h1
    exact Measure.ae_ae_of_ae_prod h3
  filter_upwards [ae_tail h2] with z hz
  rw [xint_tail, xint_tail]
  refine integral_congr_ae ?_
  filter_upwards [hz] with x hx
  rw [hx]

/-- `ten` respects a.e. equality. -/
theorem ten_congr (h : G =ᵐ[volume] H) : ten χ θ G =ᵐ[volume] ten χ θ H := by
  filter_upwards [xint_congr (θ := θ) h] with z hz
  simp only [ten, hz]

/-- The sections of an `L²` function are `L²`. -/
theorem ae_memLp_section (hG : MemLp G 2 volume) :
    ∀ᵐ w : Pos n, MemLp (fun x => G (Fin.cons x w)) 2 volume := by
  have hi : Integrable (fun p : E3 × Pos n => ‖G (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume) := integrable_cons.2 (sq_int hG)
  filter_upwards [hi.prod_left_ae, (aesm_cons hG.aestronglyMeasurable).prod_swap.prodMk_left]
    with w h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- Splitting `G = P + R` on the support of `θ`. -/
theorem ten_split {P R : Pos (n + 1) → ℂ} (hθ : MemLp θ 2 volume) (hG : MemLp G 2 volume)
    (hR : MemLp R 2 volume) (h : ∀ z, θ (z 0) ≠ 0 → G z = P z + R z) :
    ∀ᵐ z, ten χ θ G z = ten χ θ P z + ten χ θ R z := by
  filter_upwards [ae_tail ((ae_memLp_section hG).and (ae_memLp_section hR))] with z hz
  have i1 : Integrable (fun x => θ x * G (Fin.cons x (Fin.tail z))) :=
    MemLp.integrable_mul (p := 2) (q := 2) hθ hz.1
  have i2 : Integrable (fun x => θ x * R (Fin.cons x (Fin.tail z))) :=
    MemLp.integrable_mul (p := 2) (q := 2) hθ hz.2
  have e : ∀ x, θ x * P (Fin.cons x (Fin.tail z))
      = θ x * G (Fin.cons x (Fin.tail z)) - θ x * R (Fin.cons x (Fin.tail z)) := by
    intro x
    by_cases hx : θ x = 0
    · simp [hx]
    · rw [h (Fin.cons x (Fin.tail z)) (by simpa using hx)]
      ring
  simp only [ten, xint_tail, e]
  rw [integral_sub i1 i2]
  ring

/-- A weighted `L²` bound for `ten`. -/
theorem wten (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    (hG : AEStronglyMeasurable G volume) (hV : AEStronglyMeasurable V volume) (hx : XFree V)
    (hi : Integrable (fun z => ‖V z‖ * ‖G z‖ ^ 2)) :
    Integrable (fun z => ‖V z‖ * ‖ten χ θ G z‖ ^ 2) := by
  have hV0 : ∀ (x : E3) (w : Pos n), V (Fin.cons x w) = V (Fin.cons 0 w) := by
    intro x w
    have := hx (Fin.cons 0 w) x
    rwa [Fin.update_cons_zero] at this
  have hVm : AEStronglyMeasurable (fun w : Pos n => V (Fin.cons 0 w)) volume := by
    have h := (aesm_cons hV).prod_swap.norm
    have h2 : AEStronglyMeasurable (fun p : Pos n × E3 => V (Fin.cons p.2 p.1))
        (volume.prod volume) := (aesm_cons hV).prod_swap
    have h3 : AEStronglyMeasurable (fun p : Pos n × E3 => V (Fin.cons 0 p.1))
        (volume.prod volume) :=
      h2.congr (Eventually.of_forall fun p => hV0 p.2 p.1)
    have h4 := h3.prodMk_right
    obtain ⟨x, hx⟩ := h4.exists
    exact hx
  have hi' : Integrable (fun p : E3 × Pos n => ‖V (Fin.cons 0 p.2)‖ * ‖G (Fin.cons p.1 p.2)‖ ^ 2)
      (volume.prod volume) := by
    have := integrable_cons.2 hi
    simpa only [hV0] using this
  have hX := xint_sq (V := fun w => ‖V (Fin.cons 0 w)‖) hθ hG hVm.norm
    (fun _ => norm_nonneg _) hi'
  refine integrable_cons.1 ?_
  have hp := (sq_int hχ).mul_prod hX.1
  refine hp.congr (Eventually.of_forall fun p => ?_)
  simp only [ten_cons, hV0 p.1, norm_mul, mul_pow]
  ring

/-- `conj a * V * b` is integrable if `‖V‖‖a‖²` and `‖V‖‖b‖²` are. -/
theorem int_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b V : α → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hV : AEStronglyMeasurable V μ) (hia : Integrable (fun z => ‖V z‖ * ‖a z‖ ^ 2) μ)
    (hib : Integrable (fun z => ‖V z‖ * ‖b z‖ ^ 2) μ) :
    Integrable (fun z => conj (a z) * V z * b z) μ := by
  refine ((hia.add hib).mono' ((ha.star.mul hV).mul hb) (Eventually.of_forall fun z => ?_))
  simp only [norm_mul, RCLike.norm_conj, Pi.add_apply]
  have h := two_mul_le_add_sq ‖a z‖ ‖b z‖
  have hv := norm_nonneg (V z)
  have h' := mul_le_mul_of_nonneg_left h hv
  have h0 : 0 ≤ ‖V z‖ * (‖a z‖ * ‖b z‖) := by positivity
  nlinarith

/-- Conjugation keeps `L²`. -/
theorem memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ := hf.star

/-- The adjoint of `ten χ θ` is `ten (conj θ) (conj χ)`, also with an `x`-free weight. -/
theorem adj (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume)
    (hV : AEStronglyMeasurable V volume) (hx : XFree V)
    (hiF : Integrable (fun z => ‖V z‖ * ‖F z‖ ^ 2))
    (hiG : Integrable (fun z => ‖V z‖ * ‖G z‖ ^ 2)) :
    ∫ z, conj (F z) * V z * ten χ θ G z
      = ∫ z, conj (ten (fun x => conj (θ x)) (fun x => conj (χ x)) F z) * V z * G z := by
  have hχ' := memLp_conj hχ
  have hθ' := memLp_conj hθ
  have i1 := integrable_cons.2 (int_weight hF (aesm_ten hχ hθ hG) hV hiF
    (wten hχ hθ hG hV hx hiG))
  have i2 := integrable_cons.2 (int_weight (aesm_ten hθ' hχ' hF) hG hV
    (wten hθ' hχ' hF hV hx hiF) hiG)
  have hV0 : ∀ (x : E3) (w : Pos n), V (Fin.cons x w) = V (Fin.cons 0 w) := by
    intro x w
    have := hx (Fin.cons 0 w) x
    rwa [Fin.update_cons_zero] at this
  rw [int_cons, int_cons (fun z => conj (ten _ _ F z) * V z * G z), integral_prod_symm _ i1,
    integral_prod_symm _ i2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  set Y : ℂ := ∫ x, χ x * conj (F (Fin.cons x w)) with hY
  set X : ℂ := ∫ x, θ x * G (Fin.cons x w) with hX
  have l : (∫ x, conj (F (Fin.cons x w)) * V (Fin.cons x w) * ten χ θ G (Fin.cons x w))
      = V (Fin.cons 0 w) * X * Y := by
    rw [hY, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ten_cons, hV0 x, ← hX]
    ring
  have r : (∫ x, conj (ten (fun x => conj (θ x)) (fun x => conj (χ x)) F (Fin.cons x w))
      * V (Fin.cons x w) * G (Fin.cons x w)) = V (Fin.cons 0 w) * Y * X := by
    rw [hX, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : conj (ten (fun x => conj (θ x)) (fun x => conj (χ x)) F (Fin.cons x w))
        = θ x * Y := by
      rw [ten_cons, map_mul, Complex.conj_conj, ← integral_conj, hY]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      simp only [map_mul, Complex.conj_conj]
    simp only [e, hV0 x]
    ring
  dsimp only
  rw [l, r]
  ring

/-- `adj` without weight. -/
theorem adj1 (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    ∫ z, conj (F z) * ten χ θ G z
      = ∫ z, conj (ten (fun x => conj (θ x)) (fun x => conj (χ x)) F z) * G z := by
  have h := adj (V := fun _ => 1) hχ hθ hF.aestronglyMeasurable hG.aestronglyMeasurable
    aestronglyMeasurable_const (fun _ _ => rfl) (by simpa using sq_int hF)
    (by simpa using sq_int hG)
  simpa only [mul_one] using h

end Results.Wall.SS

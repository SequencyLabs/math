import Results.Wall.Slices
import Results.Wall.TwoKin.Abstract

/-! Package A14: the kinetic energy read off the field of the gradient. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoKinAux

/-- The norm on `Sec n` as an integral of the representative. -/
theorem norm_sq_wf {n : ℕ} (a : Sec n) : ‖a‖ ^ 2 = ∑ s, ∫ x, ‖wf a s x‖ ^ 2 := by
  rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := D69N.norm_toLp_sq (Lp.memLp ((a : L2Spin n) s))
  rwa [Lp.toLp_coeFn] at h

/-- Representatives of a sum. -/
theorem wf_add {n : ℕ} (a b : Sec n) (s : Spin n) :
    ∀ᵐ y, wf (a + b) s y = wf a s y + wf b s y :=
  Lp.coeFn_add ((a : L2Spin n) s) ((b : L2Spin n) s)

/-- Representatives of a difference. -/
theorem wf_sub {n : ℕ} (a b : Sec n) (s : Spin n) :
    ∀ᵐ y, wf (a - b) s y = wf a s y - wf b s y :=
  Lp.coeFn_sub ((a : L2Spin n) s) ((b : L2Spin n) s)

/-- Fubini for the splitting off of the first electron. -/
theorem integral_cons {n : ℕ} {f : Pos (n + 1) → ℝ} (hf : Integrable f) :
    Integrable (fun x : E3 => ∫ y : Pos n, f (Fin.cons x y)) ∧
      ∫ x : E3, ∫ y : Pos n, f (Fin.cons x y) = ∫ z, f z := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : ∀ p : E3 × Pos n,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm p
        = Fin.cons p.1 p.2 := by
    intro p
    change Fin.insertNth (α := fun _ => E3) 0 p.1 p.2 = _
    rw [Fin.insertNth_zero']
  have hi : Integrable (fun p : E3 × Pos n => f (Fin.cons p.1 p.2)) (volume.prod volume) := by
    have h := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
    simp only [Function.comp_def, e] at h
    exact h
  refine ⟨hi.integral_prod_left, ?_⟩
  have h := mp.integral_comp' f
  simp only [e] at h
  rw [← h]
  exact (integral_prod _ hi).symm

/-- The sum over the spins of `n + 1` electrons. -/
theorem sum_cons {n : ℕ} (f : Spin (n + 1) → ℝ) :
    ∑ σ : Fin 2, ∑ s : Spin n, f (Fin.cons σ s) = ∑ s, f s := by
  rw [← Fintype.sum_prod_type']
  exact (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp f

/-- `H` is the field of the gradient of `Φ` in the first electron, along the coordinate `a`. -/
def IsGrad {n : ℕ} (Φ : H1State (n + 1)) (a : Fin 3) (H : E3 → Fin 2 → Sec n) : Prop :=
  ∀ σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (H x σ) s y
    = (Real.sqrt ((n : ℝ) + 1) : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y)

/-- The `L²` norm of the field of the gradient. -/
theorem integral_field {n : ℕ} (Φ : H1State (n + 1)) (a : Fin 3) {H : E3 → Fin 2 → Sec n}
    (hm : ∀ σ, MemLp (fun x => H x σ) 2 volume) (h : IsGrad Φ a H) :
    ∑ σ, ∫ x, ‖H x σ‖ ^ 2 = ((n : ℝ) + 1) * ∑ s, ∫ z, ‖Φ.grad 0 a s z‖ ^ 2 := by
  have _ := hm
  have gi : ∀ t : Spin (n + 1), Integrable fun z => ‖Φ.grad 0 a t z‖ ^ 2 := fun t =>
    (memLp_two_iff_integrable_sq_norm (Φ.grad_memLp 0 a t).aestronglyMeasurable).1
      (Φ.grad_memLp 0 a t)
  have key : ∀ σ, ∀ᵐ x : E3, ‖H x σ‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ y : Pos n,
          ‖Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y)‖ ^ 2 := by
    intro σ
    filter_upwards [ae_all_iff.2 fun s => h σ s] with x hx
    rw [norm_sq_wf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hx s] with y hy
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have e : ∀ σ : Fin 2, ∫ x, ‖H x σ‖ ^ 2
      = ((n : ℝ) + 1) * ∑ s : Spin n, ∫ z, ‖Φ.grad 0 a (Fin.cons σ s) z‖ ^ 2 := by
    intro σ
    rw [integral_congr_ae (key σ), integral_const_mul,
      integral_finsetSum _ fun s _ => (integral_cons (gi (Fin.cons σ s))).1]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => (integral_cons (gi (Fin.cons σ s))).2)
  simp only [e]
  rw [← Finset.mul_sum, sum_cons (fun t => ∫ z, ‖Φ.grad 0 a t z‖ ^ 2)]

/-- The kinetic energy is the sum of the `L²` norms of the three fields of the gradient. -/
theorem kinetic_field {n : ℕ} (Φ : H1State (n + 1)) {H : Fin 3 → E3 → Fin 2 → Sec n}
    (hm : ∀ a σ, MemLp (fun x => H a x σ) 2 volume) (h : ∀ a, IsGrad Φ a (H a)) :
    Φ.kinetic = ∑ a, ∑ σ, ∫ x, ‖H a x σ‖ ^ 2 := by
  have e : Φ.kinetic = kinOn Set.univ Φ := by
    simp only [H1State.kinetic, kinOn, Set.indicator_univ, one_mul]
  rw [e, kinOn_eq_first Φ MeasurableSet.univ,
    Finset.sum_congr rfl fun a _ => integral_field Φ a (hm a) (h a), ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [Set.indicator_univ, one_mul]

/-- Polarization: the mixed kinetic term of two states is that of their gradient fields. -/
theorem mixed_field {n : ℕ} (P M : H1State (n + 1)) {G H : Fin 3 → E3 → Fin 2 → Sec n}
    (hG : ∀ a σ, MemLp (fun x => G a x σ) 2 volume)
    (hH : ∀ a σ, MemLp (fun x => H a x σ) 2 volume)
    (gG : ∀ a, IsGrad P a (G a)) (gH : ∀ a, IsGrad M a (H a)) :
    (∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (P.grad j a s x) * M.grad j a s x : ℂ).re
      = ∑ a, ∑ σ, ∫ x, (⟪G a x σ, H a x σ⟫_ℂ).re := by
  have gA : ∀ a, IsGrad (P.add M) a (fun x σ => G a x σ + H a x σ) := by
    intro a σ s
    filter_upwards [gG a σ s, gH a σ s] with x h1 h2
    filter_upwards [h1, h2, wf_add (G a x σ) (H a x σ) s] with y e1 e2 e3
    rw [e3, e1, e2, D69N.H1State.add_grad, mul_add]
  have gS : ∀ a, IsGrad (P.add (M.smul (-1))) a (fun x σ => G a x σ - H a x σ) := by
    intro a σ s
    filter_upwards [gG a σ s, gH a σ s] with x h1 h2
    filter_upwards [h1, h2, wf_sub (G a x σ) (H a x σ) s] with y e1 e2 e3
    rw [e3, e1, e2, D69N.H1State.add_grad, D69N.H1State.smul_grad]
    ring
  have kA := kinetic_field (P.add M) (H := fun a x σ => G a x σ + H a x σ)
    (fun a σ => (hG a σ).add (hH a σ)) gA
  have kS := kinetic_field (P.add (M.smul (-1))) (H := fun a x σ => G a x σ - H a x σ)
    (fun a σ => (hG a σ).sub (hH a σ)) gS
  have sq : ∀ {u : E3 → Sec n}, MemLp u 2 volume → Integrable fun x => ‖u x‖ ^ 2 := fun hu =>
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have pt : ∀ u v : Sec n, ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (⟪u, v⟫_ℂ).re := by
    intro u v
    have h1 := norm_add_sq (𝕜 := ℂ) u v
    have h2 := norm_sub_sq (𝕜 := ℂ) u v
    have h3 : RCLike.re (⟪u, v⟫_ℂ) = (⟪u, v⟫_ℂ).re := rfl
    rw [h1, h2, h3]
    ring
  have field : (P.add M).kinetic - (P.add (M.smul (-1))).kinetic
      = 4 * ∑ a, ∑ σ, ∫ x, (⟪G a x σ, H a x σ⟫_ℂ).re := by
    rw [kA, kS, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have i1 : Integrable fun x => ‖G a x σ + H a x σ‖ ^ 2 := sq ((hG a σ).add (hH a σ))
    have i2 : Integrable fun x => ‖G a x σ - H a x σ‖ ^ 2 := sq ((hG a σ).sub (hH a σ))
    rw [← integral_sub i1 i2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => pt _ _)
  have scal : (P.add M).kinetic - (P.add (M.smul (-1))).kinetic
      = 4 * (∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (P.grad j a s x) * M.grad j a s x : ℂ).re := by
    simp only [H1State.kinetic, Complex.re_sum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have i1 : Integrable fun x => ‖(P.add M).grad j a s x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm
        ((P.add M).grad_memLp j a s).aestronglyMeasurable).1 ((P.add M).grad_memLp j a s)
    have i2 : Integrable fun x => ‖(P.add (M.smul (-1))).grad j a s x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm
        ((P.add (M.smul (-1))).grad_memLp j a s).aestronglyMeasurable).1
        ((P.add (M.smul (-1))).grad_memLp j a s)
    have i3 : Integrable fun x => starRingEnd ℂ (P.grad j a s x) * M.grad j a s x :=
      (P.grad_memLp j a s).star.integrable_mul (M.grad_memLp j a s)
    have i4 : ∫ x, (starRingEnd ℂ (P.grad j a s x) * M.grad j a s x).re
        = (∫ x, starRingEnd ℂ (P.grad j a s x) * M.grad j a s x).re := integral_re i3
    rw [← integral_sub i1 i2, ← i4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [D69N.H1State.add_grad, D69N.H1State.smul_grad, neg_one_mul, ← sub_eq_add_neg,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

end Results.Wall.TwoKinAux

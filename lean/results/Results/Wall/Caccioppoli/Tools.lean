import Results.Wall.Regularity

/-! Package A40, helpers: integration by parts for weak derivatives and the energy identity of one
variable with a cut-off. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos IsTestFunction partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.Cacc

variable {m : ℕ}

/-- `∫ F_k H_k` converges if both factors converge in `L²`. -/
theorem tendsto_integral_mul_mul {F H : ℕ → Pos m → ℂ} {f h : Pos m → ℂ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hH : ∀ n, MemLp (H n) 2 volume) (hf : MemLp f 2 volume)
    (hh : MemLp h 2 volume) (h1 : Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (H n - h) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * H n x) atTop (𝓝 (∫ x, f x * h x)) := by
  have key : ∀ (u v : Pos m → ℂ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume),
      ∫ x, u x * v x = inner ℂ (hu.star.toLp _) (hv.toLp v) := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.star.coeFn_toLp, hv.coeFn_toLp] with x e1 e2
    rw [e1, e2, RCLike.inner_apply, Pi.star_apply, RCLike.star_def, Complex.conj_conj, mul_comm]
  have hL : Tendsto (fun n => (hF n).star.toLp _) atTop (𝓝 (hf.star.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine h1.congr fun n => ?_
    have e : star (F n) - star f = star (F n - f) := (star_sub _ _).symm
    rw [e, eLpNorm_star]
  have hR : Tendsto (fun n => (hH n).toLp (H n)) atTop (𝓝 (hh.toLp h)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h2
  rw [key f h hf hh]
  exact (hL.inner hR).congr fun n => (key _ _ (hF n) (hH n)).symm

/-- Integration by parts for two functions with weak derivatives in `L²`. -/
theorem weak_ibp {f f' g g' : Pos m → ℂ} {j : Fin m} {a : Fin 3} (hf : MemLp f 2 volume)
    (hf' : MemLp f' 2 volume) (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (w1 : HasWeakPartial f f' j a) (w2 : HasWeakPartial g g' j a) :
    ∫ x, f' x * g x = -∫ x, f x * g' x := by
  have lf : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have lg : LocallyIntegrable g volume := hg.locallyIntegrable one_le_two
  have df : ∀ k, partialDeriv (D69N.mollify k f) j a = D69N.mollify k f' := fun k =>
    D69N.partialDeriv_mollify_of_hasWeakPartial k lf w1
  have dg : ∀ k, partialDeriv (D69N.mollify k g) j a = D69N.mollify k g' := fun k =>
    D69N.partialDeriv_mollify_of_hasWeakPartial k lg w2
  have smooth : ∀ k, ∫ x, D69N.mollify k f' x * D69N.mollify k g x
      = -∫ x, D69N.mollify k f x * D69N.mollify k g' x := by
    intro k
    set F : Pos m → ℂ := fun x => conj (D69N.mollify k f x) with hF
    have sF : ContDiff ℝ ∞ F :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (D69N.mollify_contDiff k lf)
    have dF : partialDeriv F j a = fun x => conj (D69N.mollify k f' x) := by
      funext x
      have h1 : HasFDerivAt F ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (fderiv ℝ (D69N.mollify k f) x)) x :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
          (((D69N.mollify_contDiff k lf).differentiable (by simp)) x).hasFDerivAt
      rw [← df k]
      unfold partialDeriv
      rw [h1.fderiv]
      rfl
    have H := Reg.ibp (j := j) (a := a) sF (D69N.mollify_contDiff k lg)
      (D69N.mollify_memLp k hf).star (D69N.mollify_memLp k hg)
      (by rw [dF]; exact (D69N.mollify_memLp k hf').star)
      (by rw [dg k]; exact D69N.mollify_memLp k hg')
    rw [dg k, dF] at H
    simp only [hF, Complex.conj_conj] at H
    rw [H, neg_neg]
  have A := tendsto_integral_mul_mul (fun k => D69N.mollify_memLp k hf')
    (fun k => D69N.mollify_memLp k hg) hf' hg (D69N.tendsto_eLpNorm_mollify_sub hf')
    (D69N.tendsto_eLpNorm_mollify_sub hg)
  have B := tendsto_integral_mul_mul (fun k => D69N.mollify_memLp k hf)
    (fun k => D69N.mollify_memLp k hg') hf hg' (D69N.tendsto_eLpNorm_mollify_sub hf)
    (D69N.tendsto_eLpNorm_mollify_sub hg')
  exact tendsto_nhds_unique A (B.neg.congr fun k => (smooth k).symm)

/-- The conjugate of a weak derivative. -/
theorem weak_conj {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3} (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => conj (f x)) (fun x => conj (g x)) j a := by
  intro φ hφ
  have sφ : ContDiff ℝ ∞ fun x => conj (φ x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hφ.1
  have htest : IsTestFunction fun x => conj (φ x) :=
    ⟨sφ, hφ.2.comp_left (map_zero (starRingEnd ℂ))⟩
  have d : ∀ x, partialDeriv (fun x => conj (φ x)) j a x = conj (partialDeriv φ j a x) := by
    intro x
    have h1 : HasFDerivAt (fun x => conj (φ x))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        ((hφ.1.differentiable (by simp)) x).hasFDerivAt
    unfold partialDeriv
    rw [h1.fderiv]
    rfl
  have H := h _ htest
  simp only [d] at H
  have e1 : ∫ x, conj (f x) * partialDeriv φ j a x
      = conj (∫ x, f x * conj (partialDeriv φ j a x)) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  have e2 : ∫ x, conj (g x) * φ x = conj (∫ x, g x * conj (φ x)) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  rw [e1, e2, H, map_neg]

/-- The pointwise algebra behind the identity of one variable. -/
theorem sq_identity (t p : ℝ) (u d : ℂ) :
    ‖(t : ℂ) * d + (p : ℂ) * u‖ ^ 2 - p ^ 2 * ‖u‖ ^ 2
      = (d * conj ((t : ℂ) * ((t : ℂ) * d + (p : ℂ) * u) + (p : ℂ) * ((t : ℂ) * u))).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]
  ring

/-- `∫ |∂(ϖu)|² = ∫ |∂ϖ|²|u|² + Re ∫ ϖ² ū (-∂²u)` for one variable. -/
theorem one_var (U : H2Fun m) {F : Pos m → ℝ} (hF : SmoothBdd F) (j : Fin m) (a : Fin 3) :
    Integrable (fun z => ((F z : ℂ) * ((F z : ℂ) * conj (U.u z))) * U.dd j a j a z) ∧
    Integrable (fun z => pd F j a z ^ 2 * ‖U.u z‖ ^ 2) ∧
    (∫ z, ‖(F z : ℂ) * U.d j a z + (pd F j a z : ℂ) * U.u z‖ ^ 2)
      = (∫ z, pd F j a z ^ 2 * ‖U.u z‖ ^ 2)
        - (∫ z, ((F z : ℂ) * ((F z : ℂ) * conj (U.u z))) * U.dd j a j a z).re := by
  set V := Reg.mulH2 U F hF with hV
  set Y := Reg.mulH2 V F hF with hY
  have eY : ∀ z, Y.u z = (F z : ℂ) * ((F z : ℂ) * U.u z) := fun z => rfl
  have eV : ∀ z, V.d j a z = (F z : ℂ) * U.d j a z + (pd F j a z : ℂ) * U.u z := fun z => rfl
  have eYd : ∀ z, Y.d j a z = (F z : ℂ) * ((F z : ℂ) * U.d j a z + (pd F j a z : ℂ) * U.u z)
      + (pd F j a z : ℂ) * ((F z : ℂ) * U.u z) := fun z => rfl
  have gm : MemLp (fun z => conj (Y.u z)) 2 volume := Y.u_memLp.star
  have gm' : MemLp (fun z => conj (Y.d j a z)) 2 volume := (Y.d_memLp j a).star
  have eg : ∀ z, conj (Y.u z) = (F z : ℂ) * ((F z : ℂ) * conj (U.u z)) := by
    intro z
    rw [eY]
    simp only [map_mul, Complex.conj_ofReal]
  have i0 : Integrable fun z => U.dd j a j a z * conj (Y.u z) :=
    (U.dd_memLp j a j a).integrable_mul gm
  have i1 : Integrable fun z => ((F z : ℂ) * ((F z : ℂ) * conj (U.u z))) * U.dd j a j a z :=
    i0.congr (ae_of_all _ fun z => by simp only [eg]; ring)
  obtain ⟨C, hC⟩ := Reg.bdd_pd hF
  have mp : MemLp (fun z => (pd F j a z : ℂ) * U.u z) 2 volume :=
    Reg.memLp_real_mul (Reg.contDiff_pd hF.1 j a).continuous (hC j a) U.u_memLp
  have i2 : Integrable fun z => pd F j a z ^ 2 * ‖U.u z‖ ^ 2 := by
    refine ((memLp_two_iff_integrable_sq_norm mp.aestronglyMeasurable).1 mp).congr
      (ae_of_all _ fun z => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨i1, i2, ?_⟩
  have I := weak_ibp (U.d_memLp j a) (U.dd_memLp j a j a) gm gm' (U.weak2 j a j a)
    (weak_conj (Y.weak j a))
  have e1 : ∫ z, ((F z : ℂ) * ((F z : ℂ) * conj (U.u z))) * U.dd j a j a z
      = ∫ z, U.dd j a j a z * conj (Y.u z) :=
    integral_congr_ae (ae_of_all _ fun z => by simp only [eg]; ring)
  rw [e1, I, Complex.neg_re, sub_neg_eq_add]
  have i3 : Integrable fun z => U.d j a z * conj (Y.d j a z) := (U.d_memLp j a).integrable_mul gm'
  have i4 : Integrable fun z => ‖(F z : ℂ) * U.d j a z + (pd F j a z : ℂ) * U.u z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (V.d_memLp j a).aestronglyMeasurable).1 (V.d_memLp j a)
  have e2 : (∫ z, U.d j a z * conj (Y.d j a z)).re = ∫ z, (U.d j a z * conj (Y.d j a z)).re :=
    (integral_re i3).symm
  have i5 : Integrable fun z => (U.d j a z * conj (Y.d j a z)).re := i3.re
  rw [e2, ← integral_add i2 i5]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [eYd, ← sq_identity]
  ring

end Results.Wall.Cacc

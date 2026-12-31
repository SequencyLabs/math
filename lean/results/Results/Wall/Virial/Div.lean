import Results.Wall.Virial.Kin

/-! Package A42, helpers: integration by parts against `|u|²`, and the common part of the two
potential identities. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Vir

variable {m : ℕ}

/-- The derivative of `u` along `v`, from the weak derivatives. -/
def dalong (W : H2Fun m) (v : Pos m) (z : Pos m) : ℂ :=
  ∑ l : Ix m, (v l.1 l.2 : ℂ) * W.d l.1 l.2 z

/-- The derivative along `v` is in `L²`. -/
theorem memLp_dalong (W : H2Fun m) (v : Pos m) : MemLp (dalong W v) 2 volume :=
  memLp_finsetSum _ fun l _ => (W.d_memLp l.1 l.2).const_mul _

/-- Along a unit vector one gets the weak partial derivative. -/
theorem dalong_ev (W : H2Fun m) (l : Ix m) (z : Pos m) : dalong W (ev l) z = W.d l.1 l.2 z := by
  unfold dalong
  rw [Finset.sum_eq_single l]
  · simp [ev]
  · intro k _ hk
    have h : ev l k.1 k.2 = 0 := by
      unfold ev
      by_cases h1 : k.1 = l.1
      · have h2 : k.2 ≠ l.2 := fun h2 => hk (Prod.ext h1 h2)
        rw [h1, Pi.single_eq_same]
        simp [h2]
      · rw [Pi.single_eq_of_ne h1]
        simp
    simp [h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A bounded continuous coefficient times a product of two `L²` functions is integrable. -/
theorem integrable_coeff_mul {c : Pos m → ℝ} (hc : Continuous c) {C : ℝ} (hC : ∀ z, ‖c z‖ ≤ C)
    {f g : Pos m → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun z => c z * (f z * starRingEnd ℂ (g z)).re := by
  have hg' : MemLp (fun z => starRingEnd ℂ (g z)) 2 volume := MemLp.star hg
  exact (hf.integrable_mul hg').re.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hC)

/-- A bounded continuous coefficient times `|u|²` is integrable. -/
theorem integrable_coeff_sq {c : Pos m → ℝ} (hc : Continuous c) {C : ℝ} (hC : ∀ z, ‖c z‖ ≤ C)
    {u : Pos m → ℂ} (hu : MemLp u 2 volume) : Integrable fun z => c z * ‖u z‖ ^ 2 :=
  ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).bdd_mul
    hc.aestronglyMeasurable (ae_of_all _ hC)

/-- `z z̄ = |z|²`, real part. -/
theorem re_mul_conj_self (w : ℂ) : (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `∫ V ∂_v |u|² = -∫ (∂_v V) |u|²` for `u ∈ H²` and bounded `C¹` coefficients. -/
theorem ibp_sq (W : H2Fun m) (v : Pos m) {V : Pos m → ℝ} (hV : ContDiff ℝ 1 V) {C C' : ℝ}
    (hC : ∀ z, ‖V z‖ ≤ C) (hC' : ∀ z, ‖Dv v V z‖ ≤ C') :
    ∫ z, V z * (2 * (dalong W v z * starRingEnd ℂ (W.u z)).re)
      = -∫ z, Dv v V z * ‖W.u z‖ ^ 2 := by
  obtain ⟨φ, hφ, h0, h1, _⟩ := exists_approx W
  have cV : Continuous V := hV.continuous
  have cV' : Continuous (Dv v V) :=
    (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : LT 2 (fun n => Dv v (φ n)) (dalong W v) := by
    have h := LT.sum (p := 2) (Finset.univ : Finset (Ix m)) one_le_two
      (F := fun l n z => (v l.1 l.2 : ℂ) * Dv (ev l) (φ n) z)
      (f := fun l z => (v l.1 l.2 : ℂ) * W.d l.1 l.2 z)
      (fun l _ => (h1 l).coeff (c := fun _ => v l.1 l.2) continuous_const
        (C := ‖v l.1 l.2‖) (fun _ => le_rfl))
    have e : (fun n => Dv v (φ n))
        = fun n z => ∑ l : Ix m, (v l.1 l.2 : ℂ) * Dv (ev l) (φ n) z := by
      funext n z
      simp only [Dv]
      rw [fderiv_eq_sum]
      exact Finset.sum_congr rfl fun l _ => Complex.real_smul
    rw [e]
    exact h
  have tA := (hd.mul h0.conj).coeff cV hC
  have tB := (h0.mul h0.conj).coeff cV' hC'
  have iA := memLp_one_iff_integrable.1 tA.2.1
  have iB := memLp_one_iff_integrable.1 tB.2.1
  have key : ∀ n, 2 * (∫ z, (V z : ℂ) * (Dv v (φ n) z * starRingEnd ℂ (φ n z))).re
      = -(∫ z, ((Dv v V z : ℝ) : ℂ) * (φ n z * starRingEnd ℂ (φ n z))).re := by
    intro n
    have jA := memLp_one_iff_integrable.1 (tA.1 n)
    have jB := memLp_one_iff_integrable.1 (tB.1 n)
    have rA := integral_re jA
    have rB := integral_re jB
    simp only [RCLike.re_to_complex] at rA rB
    rw [← rA, ← rB, ← integral_const_mul, eq_neg_iff_add_eq_zero]
    have i1 : Integrable fun z =>
        2 * ((V z : ℂ) * (Dv v (φ n) z * starRingEnd ℂ (φ n z))).re := jA.re.const_mul 2
    have i2 : Integrable fun z =>
        (((Dv v V z : ℝ) : ℂ) * (φ n z * starRingEnd ℂ (φ n z))).re := jB.re
    rw [← integral_add i1 i2]
    set p : Pos m → ℝ := fun z => (φ n z).re with hp
    set q : Pos m → ℝ := fun z => (φ n z).im with hq
    have sp : ContDiff ℝ ∞ p := Complex.reCLM.contDiff.comp (hφ n).1
    have sq : ContDiff ℝ ∞ q := Complex.imCLM.contDiff.comp (hφ n).1
    have cp : HasCompactSupport p := (hφ n).2.comp_left Complex.zero_re
    have cq : HasCompactSupport q := (hφ n).2.comp_left Complex.zero_im
    have dφ : Differentiable ℝ (φ n) := (hφ n).1.differentiable (by simp)
    have s1 : ContDiff ℝ 1 fun z => V z * (p z ^ 2 + q z ^ 2) :=
      hV.mul (((sp.of_le (by exact_mod_cast le_top)).pow 2).add
        ((sq.of_le (by exact_mod_cast le_top)).pow 2))
    have c2 : HasCompactSupport fun z => p z ^ 2 + q z ^ 2 := by
      have a : HasCompactSupport fun z => p z ^ 2 := cp.comp_left (g := fun t : ℝ => t ^ 2)
        (by norm_num)
      have b : HasCompactSupport fun z => q z ^ 2 := cq.comp_left (g := fun t : ℝ => t ^ 2)
        (by norm_num)
      exact a.add b
    have c1 : HasCompactSupport fun z => V z * (p z ^ 2 + q z ^ 2) := c2.mul_left
    have e : ∀ z, 2 * ((V z : ℂ) * (Dv v (φ n) z * starRingEnd ℂ (φ n z))).re
        + (((Dv v V z : ℝ) : ℂ) * (φ n z * starRingEnd ℂ (φ n z))).re
        = Dv v (fun y => V y * (p y ^ 2 + q y ^ 2)) z := by
      intro z
      have dp : DifferentiableAt ℝ p z := (sp.differentiable (by simp)) z
      have dq : DifferentiableAt ℝ q z := (sq.differentiable (by simp)) z
      have dV : DifferentiableAt ℝ V z := (hV.differentiable one_ne_zero) z
      have dp2 : DifferentiableAt ℝ (fun y => p y ^ 2) z := diff_sq dp
      have dq2 : DifferentiableAt ℝ (fun y => q y ^ 2) z := diff_sq dq
      have dpq : DifferentiableAt ℝ (fun y => p y ^ 2 + q y ^ 2) z := dp2.add dq2
      have p1 : Dv v p z = (Dv v (φ n) z).re := dv_clm Complex.reCLM (dφ z) _
      have q1 : Dv v q z = (Dv v (φ n) z).im := dv_clm Complex.imCLM (dφ z) _
      rw [dv_mul dV dpq, dv_add dp2 dq2, dv_sq dp, dv_sq dq, p1, q1]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hp, hq]
      ring
    simp only [e]
    exact integral_dv_eq_zero s1 c1 v
  have lim1 := ((Complex.continuous_re.tendsto _).comp tA.integral).const_mul 2
  have lim2 := ((Complex.continuous_re.tendsto _).comp tB.integral).neg
  have h := tendsto_nhds_unique (lim1.congr key) lim2
  have rA := integral_re iA
  have rB := integral_re iB
  simp only [RCLike.re_to_complex] at rA rB
  rw [← rA, ← rB, ← integral_const_mul] at h
  have eA : ∀ z, 2 * ((V z : ℂ) * (dalong W v z * starRingEnd ℂ (W.u z))).re
      = V z * (2 * (dalong W v z * starRingEnd ℂ (W.u z)).re) := by
    intro z
    rw [Complex.re_ofReal_mul]; ring
  have eB : ∀ z, (((Dv v V z : ℝ) : ℂ) * (W.u z * starRingEnd ℂ (W.u z))).re
      = Dv v V z * ‖W.u z‖ ^ 2 := by
    intro z
    rw [Complex.re_ofReal_mul, re_mul_conj_self]
  simp only [eA, eB] at h
  exact h

/-- The identity for a potential `U` with derivatives `U'`, given the integrations by parts. -/
theorem virial_core (W : H2Fun m) (X : Ix m → Pos m → ℝ) (U : Pos m → ℝ) (U' : Ix m → Pos m → ℝ)
    (ia : ∀ l, Integrable fun z => U z * X l z
      * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re))
    (ib : ∀ l, Integrable fun z => U' l z * X l z * ‖W.u z‖ ^ 2)
    (ic : ∀ l, Integrable fun z => U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2)
    (h : ∀ l, ∫ z, U z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re)
      = -∫ z, (U' l z * X l z * ‖W.u z‖ ^ 2 + U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2)) :
    2 * (∫ z, ((U z : ℂ) * W.u z * starRingEnd ℂ
        (2 * (∑ l, (X l z : ℂ) * W.d l.1 l.2 z) + (dvc X z : ℂ) * W.u z)).re)
      = -(2 * ∫ z, (∑ l, X l z * U' l z) * ‖W.u z‖ ^ 2) := by
  have e : ∀ z, ((U z : ℂ) * W.u z * starRingEnd ℂ
        (2 * (∑ l, (X l z : ℂ) * W.d l.1 l.2 z) + (dvc X z : ℂ) * W.u z)).re
      = (∑ l, U z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re))
        + ∑ l, U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2 := by
    intro z
    have a : (∑ l, U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2) = U z * dvc X z * ‖W.u z‖ ^ 2 := by
      unfold dvc
      rw [Finset.mul_sum, Finset.sum_mul]
    have b : (∑ l, U z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re))
        = U z * (2 * ∑ l, X l z * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have c : (∑ l, X l z * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re)
        = (W.u z).re * (∑ l, X l z * (W.d l.1 l.2 z).re)
          + (W.u z).im * (∑ l, X l z * (W.d l.1 l.2 z).im) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have s1 : (∑ l, (X l z : ℂ) * W.d l.1 l.2 z).re = ∑ l, X l z * (W.d l.1 l.2 z).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => Complex.re_ofReal_mul _ _
    have s2 : (∑ l, (X l z : ℂ) * W.d l.1 l.2 z).im = ∑ l, X l z * (W.d l.1 l.2 z).im := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun l _ => Complex.im_ofReal_mul _ _
    rw [a, b, c, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, add_zero, s1, s2]
    ring
  have sa := integrable_finsetSum (Finset.univ : Finset (Ix m)) fun l _ => ia l
  have sc := integrable_finsetSum (Finset.univ : Finset (Ix m)) fun l _ => ic l
  have eb : ∀ z, (∑ l, X l z * U' l z) * ‖W.u z‖ ^ 2
      = ∑ l, U' l z * X l z * ‖W.u z‖ ^ 2 := by
    intro z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e, eb]
  rw [integral_add sa sc, integral_finsetSum _ fun l _ => ia l,
    integral_finsetSum _ fun l _ => ic l, integral_finsetSum _ fun l _ => ib l,
    ← Finset.sum_add_distrib]
  have each : ∀ l, (∫ z, U z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re))
        + (∫ z, U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2)
      = -∫ z, U' l z * X l z * ‖W.u z‖ ^ 2 := by
    intro l
    rw [h l, integral_add (ib l) (ic l)]
    ring
  rw [Finset.sum_congr rfl fun l _ => each l, Finset.sum_neg_distrib]
  ring

/-- The identity for a bounded smooth potential. -/
theorem smooth_core (W : H2Fun m) {B : Pos m → ℝ} {X : Ix m → Pos m → ℝ} (hB : Bd 3 B)
    (hX : ∀ l, Bd 3 (X l)) :
    2 * (∫ z, ((B z : ℂ) * W.u z * starRingEnd ℂ
        (2 * (∑ l, (X l z : ℂ) * W.d l.1 l.2 z) + (dvc X z : ℂ) * W.u z)).re)
      = -(2 * ∫ z, (∑ l, X l z * Dv (ev l) B z) * ‖W.u z‖ ^ 2) := by
  have hV : ∀ l, Bd 3 fun z => B z * X l z := fun l => hB.mul (hX l)
  have cb : ∀ l, Bd 2 fun z => Dv (ev l) B z * X l z := fun l =>
    (hB.dv (ev l)).mul ((hX l).mono (by norm_num))
  have cc : ∀ l, Bd 2 fun z => B z * Dv (ev l) (X l) z := fun l =>
    (hB.mono (by norm_num)).mul ((hX l).dv (ev l))
  have ib : ∀ l, Integrable fun z => Dv (ev l) B z * X l z * ‖W.u z‖ ^ 2 := by
    intro l
    obtain ⟨C, hC⟩ := (cb l).bound
    exact integrable_coeff_sq (cb l).continuous hC W.u_memLp
  have ic : ∀ l, Integrable fun z => B z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2 := by
    intro l
    obtain ⟨C, hC⟩ := (cc l).bound
    exact integrable_coeff_sq (cc l).continuous hC W.u_memLp
  refine virial_core W X B (fun l z => Dv (ev l) B z) (fun l => ?_) ib ic (fun l => ?_)
  · obtain ⟨C, hC⟩ := (hV l).bound
    have h := (integrable_coeff_mul (hV l).continuous hC (W.d_memLp l.1 l.2) W.u_memLp).const_mul 2
    exact h.congr (ae_of_all _ fun z => by ring)
  · obtain ⟨C, hC⟩ := (hV l).bound
    obtain ⟨C', hC'⟩ := ((hV l).dv (ev l)).bound
    have h := ibp_sq W (ev l) (V := fun z => B z * X l z)
      ((hV l).1.of_le (by exact_mod_cast le_top)) hC hC'
    simp only [dalong_ev] at h
    rw [h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : Dv (ev l) (fun y => B y * X l y) z
        = B z * Dv (ev l) (X l) z + X l z * Dv (ev l) B z := dv_mul (hB.diff z) ((hX l).diff z)
    simp only [e]
    ring

end Results.Wall.Vir

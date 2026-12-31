import Results.Wall.Virial.Pointwise

/-! Package A42, helpers: the commutator identity for the kinetic part. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Vir

variable {m : ℕ}

/-! ### Coordinates -/

/-- A point is the sum of its coordinates times the unit vectors. -/
theorem sum_ev (v : Pos m) : ∑ l : Ix m, v l.1 l.2 • ev l = v := by
  have h : ∀ j : Fin m, ∑ a : Fin 3, v j a • ev (j, a) = Pi.single j (v j) := by
    intro j
    have e : v j = ∑ a : Fin 3, v j a • EuclideanSpace.single a (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v j)
      simpa using this.symm
    conv_rhs => rw [e]
    have s := map_sum (AddMonoidHom.single (fun _ : Fin m => E3) j)
      (fun a => v j a • EuclideanSpace.single a (1 : ℝ)) Finset.univ
    simp only [AddMonoidHom.single_apply] at s
    rw [s]
    exact Finset.sum_congr rfl fun a _ => (Pi.single_smul j (v j a) _).symm
  rw [Fintype.sum_prod_type]
  simp only [h]
  exact Finset.univ_sum_single v

/-- A derivative along `v` in coordinates. -/
theorem fderiv_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Pos m → F)
    (z v : Pos m) : fderiv ℝ f z v = ∑ l : Ix m, v l.1 l.2 • Dv (ev l) f z := by
  conv_lhs => rw [← sum_ev v]
  simp [Dv, map_sum]

/-- The coordinate `l` as a continuous linear map. -/
def coord (l : Ix m) : Pos m →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) l.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) l.1)

/-- The components of a vector field. -/
def comps (X : Pos m → Pos m) (l : Ix m) (z : Pos m) : ℝ := X z l.1 l.2

/-- The components of a bounded smooth field are bounded smooth. -/
theorem bd_comps {X : Pos m → Pos m} (hX : SmoothBdd X) (l : Ix m) : Bd 3 (comps X l) := by
  have h : Bd 3 X := hX
  exact h.clm (coord l)

/-- A linear map commutes with a directional derivative. -/
theorem dv_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Pos m → E} {z : Pos m}
    (hf : DifferentiableAt ℝ f z) (v : Pos m) : Dv v (fun y => L (f y)) z = L (Dv v f z) := by
  simp only [Dv]
  have h := L.hasFDerivAt.comp z hf.hasFDerivAt
  rw [show (fun y => L (f y)) = L ∘ f from rfl, h.fderiv]
  rfl

/-- The divergence is the sum of the derivatives of the components. -/
theorem dvg_eq {X : Pos m → Pos m} (hX : SmoothBdd X) (z : Pos m) : dvg X z = dvc (comps X) z := by
  unfold dvg dvc
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have h : Bd 3 X := hX
  exact (dv_clm (coord (j, a)) (h.diff z) (ev (j, a))).symm

/-- Multiplication by a `Bd` coefficient keeps convergence. -/
theorem LT.bd {k : ℕ} {c : Pos m → ℝ} (hc : Bd k c) {p : ℝ≥0∞} {F : ℕ → Pos m → ℂ}
    {f : Pos m → ℂ} (hF : LT p F f) :
    LT p (fun n z => (c z : ℂ) * F n z) (fun z => (c z : ℂ) * f z) := by
  obtain ⟨C, hC⟩ := hc.bound
  exact hF.coeff hc.continuous hC

/-! ### The two sides for complex functions -/

variable (G X : Ix m → Pos m → ℝ)

/-- The left-hand side, for a jet `(u, d, dd)`. -/
def lc (u : Pos m → ℂ) (d dd : Ix m → Pos m → ℂ) (z : Pos m) : ℂ :=
  (∑ i, ((-Dv (ev i) (G i) z : ℝ) * d i z + (-G i z : ℝ) * dd i z))
    * starRingEnd ℂ ((∑ l, (2 * X l z : ℝ) * d l z) + (dvc X z : ℝ) * u z)

/-- The right-hand side, for a jet `(u, d)`. -/
def rc (u : Pos m → ℂ) (d : Ix m → Pos m → ℂ) (z : Pos m) : ℂ :=
  (∑ i, ∑ l, (4 * (G i z * Dv (ev i) (X l) z) : ℝ) * (starRingEnd ℂ (d i z) * d l z))
    + (∑ i, (-(2 * ∑ l, X l z * Dv (ev l) (G i) z) : ℝ) * (d i z * starRingEnd ℂ (d i z)))
    + (-(∑ i, Dv (ev i) (fun y => G i y * Dv (ev i) (dvc X) y) z) : ℝ)
        * (u z * starRingEnd ℂ (u z))

variable {G X}

/-- The left side converges in `L¹`. -/
theorem lc_tendsto (hG : ∀ i, Bd 3 (G i)) (hX : ∀ l, Bd 3 (X l))
    {U : ℕ → Pos m → ℂ} {u : Pos m → ℂ} {D DD : Ix m → ℕ → Pos m → ℂ} {d dd : Ix m → Pos m → ℂ}
    (hu : LT 2 U u) (hd : ∀ i, LT 2 (D i) (d i)) (hdd : ∀ i, LT 2 (DD i) (dd i)) :
    LT 1 (fun n => lc G X (U n) (fun i => D i n) (fun i => DD i n)) (lc G X u d dd) := by
  have hD : Bd 2 (dvc X) := Bd.sum _ fun l _ => (hX l).dv _
  refine LT.mul (LT.sum _ one_le_two fun i _ => ?_) (LT.conj ?_)
  · have c1 : Bd 2 fun z => -Dv (ev i) (G i) z :=
      ((hG i).dv (ev i)).clm (-ContinuousLinearMap.id ℝ ℝ)
    have c2 : Bd 3 fun z => -G i z := (hG i).clm (-ContinuousLinearMap.id ℝ ℝ)
    exact ((hd i).bd c1).add one_le_two ((hdd i).bd c2)
  · refine (LT.sum _ one_le_two fun l _ => ?_).add one_le_two (hu.bd hD)
    have c : Bd 3 fun z => 2 * X l z := (hX l).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    exact (hd l).bd c

/-- The right side converges in `L¹`. -/
theorem rc_tendsto (hG : ∀ i, Bd 3 (G i)) (hX : ∀ l, Bd 3 (X l))
    {U : ℕ → Pos m → ℂ} {u : Pos m → ℂ} {D : Ix m → ℕ → Pos m → ℂ} {d : Ix m → Pos m → ℂ}
    (hu : LT 2 U u) (hd : ∀ i, LT 2 (D i) (d i)) :
    LT 1 (fun n => rc G X (U n) (fun i => D i n)) (rc G X u d) := by
  have hD : Bd 2 (dvc X) := Bd.sum _ fun l _ => (hX l).dv _
  refine (LT.add le_rfl (LT.add le_rfl ?_ ?_) ?_)
  · refine LT.sum _ le_rfl fun i _ => LT.sum _ le_rfl fun l _ => ?_
    have c : Bd 2 fun z => 4 * (G i z * Dv (ev i) (X l) z) :=
      (((hG i).mono (by norm_num)).mul ((hX l).dv (ev i))).clm
        ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    exact ((hd i).conj.mul (hd l)).bd c
  · refine LT.sum _ le_rfl fun i _ => ?_
    have c0 : Bd 2 fun z => ∑ l, X l z * Dv (ev l) (G i) z :=
      Bd.sum _ fun l _ => ((hX l).mono (by norm_num)).mul ((hG i).dv (ev l))
    have c : Bd 2 fun z => -(2 * ∑ l, X l z * Dv (ev l) (G i) z) :=
      c0.clm (-((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
    exact ((hd i).mul (hd i).conj).bd c
  · have c0 : Bd 0 fun z => ∑ i, Dv (ev i) (fun y => G i y * Dv (ev i) (dvc X) y) z :=
      Bd.sum _ fun i _ => (((hG i).mono (by norm_num)).mul (hD.dv (ev i))).dv (ev i)
    have c : Bd 0 fun z => -(∑ i, Dv (ev i) (fun y => G i y * Dv (ev i) (dvc X) y) z) :=
      c0.clm (-ContinuousLinearMap.id ℝ ℝ)
    exact (hu.mul hu.conj).bd c

/-- The identity for a test function. -/
theorem lc_rc_test (hG : ∀ i, Bd 3 (G i)) (hX : ∀ l, Bd 3 (X l)) {φ : Pos m → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hL : Integrable (lc G X φ (fun i => Dv (ev i) φ) fun i => Dv (ev i) (Dv (ev i) φ)))
    (hR : Integrable (rc G X φ fun i => Dv (ev i) φ)) :
    ∫ z, 2 * (lc G X φ (fun i => Dv (ev i) φ) (fun i => Dv (ev i) (Dv (ev i) φ)) z).re
      = ∫ z, (rc G X φ (fun i => Dv (ev i) φ) z).re := by
  set p : Pos m → ℝ := fun z => (φ z).re with hp
  set q : Pos m → ℝ := fun z => (φ z).im with hq
  have sp : ContDiff ℝ ∞ p := Complex.reCLM.contDiff.comp hφ
  have sq : ContDiff ℝ ∞ q := Complex.imCLM.contDiff.comp hφ
  have cp : HasCompactSupport p := hc.comp_left Complex.zero_re
  have cq : HasCompactSupport q := hc.comp_left Complex.zero_im
  have dφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have dφ1 : ∀ i : Ix m, Differentiable ℝ (Dv (ev i) φ) := fun i =>
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := ev i))).differentiable (by simp)
  have p1 : ∀ (i : Ix m) z, Dv (ev i) p z = (Dv (ev i) φ z).re :=
    fun i z => dv_clm Complex.reCLM (dφ z) _
  have q1 : ∀ (i : Ix m) z, Dv (ev i) q z = (Dv (ev i) φ z).im :=
    fun i z => dv_clm Complex.imCLM (dφ z) _
  have p2 : ∀ (i : Ix m) z, Dv (ev i) (Dv (ev i) p) z = (Dv (ev i) (Dv (ev i) φ) z).re := by
    intro i z
    rw [show Dv (ev i) p = fun y => Complex.reCLM (Dv (ev i) φ y) from funext (p1 i)]
    exact dv_clm Complex.reCLM (dφ1 i z) _
  have q2 : ∀ (i : Ix m) z, Dv (ev i) (Dv (ev i) q) z = (Dv (ev i) (Dv (ev i) φ) z).im := by
    intro i z
    rw [show Dv (ev i) q = fun y => Complex.imCLM (Dv (ev i) φ y) from funext (q1 i)]
    exact dv_clm Complex.imCLM (dφ1 i z) _
  have eL : ∀ z, 2 * (lc G X φ (fun i => Dv (ev i) φ) (fun i => Dv (ev i) (Dv (ev i) φ)) z).re
      = lfun G X p z + lfun G X q z := by
    intro z
    simp only [lc, lfun, vfun, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_sum,
      Complex.im_sum, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, p1, p2, q1, q2]
    have a1 : ∀ f g : Ix m → ℝ, ∑ i, (-Dv (ev i) (G i) z * f i + -G i z * g i)
        = -∑ i, (Dv (ev i) (G i) z * f i + G i z * g i) := by
      intro f g
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have a2 : ∀ f : Ix m → ℝ, ∑ i, 2 * X i z * f i = 2 * ∑ i, X i z * f i := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [a1, a2]
    simp only [hp, hq]
    ring
  have eR : ∀ z, (rc G X φ (fun i => Dv (ev i) φ) z).re = rfun G X p z + rfun G X q z := by
    intro z
    simp only [rc, rfun, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_sum,
      Complex.add_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, p1, q1]
    have a1 : ∑ i, ∑ l, 4 * (G i z * Dv (ev i) (X l) z)
          * ((Dv (ev i) φ z).re * (Dv (ev l) φ z).re
            - -(Dv (ev i) φ z).im * (Dv (ev l) φ z).im)
        = 4 * (∑ i, ∑ l, G i z * Dv (ev i) (X l) z
              * ((Dv (ev i) φ z).re * (Dv (ev l) φ z).re))
          + 4 * ∑ i, ∑ l, G i z * Dv (ev i) (X l) z
              * ((Dv (ev i) φ z).im * (Dv (ev l) φ z).im) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have a2 : ∀ S f g : Ix m → ℝ, ∑ i, -(2 * S i) * (f i * f i - g i * -g i)
        = -(2 * ∑ i, S i * f i ^ 2) - 2 * ∑ i, S i * g i ^ 2 := by
      intro S f g
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [a1, a2 (fun i => ∑ l, X l z * Dv (ev l) (G i) z) (fun i => (Dv (ev i) φ z).re)
      (fun i => (Dv (ev i) φ z).im)]
    simp only [hp, hq]
    ring
  have iL : Integrable fun z => 2 * (lc G X φ (fun i => Dv (ev i) φ)
      (fun i => Dv (ev i) (Dv (ev i) φ)) z).re := hL.re.const_mul 2
  have iR : Integrable fun z => (rc G X φ (fun i => Dv (ev i) φ) z).re := hR.re
  rw [← sub_eq_zero, ← integral_sub iL iR]
  have e : ∀ z, 2 * (lc G X φ (fun i => Dv (ev i) φ) (fun i => Dv (ev i) (Dv (ev i) φ)) z).re
        - (rc G X φ (fun i => Dv (ev i) φ) z).re
      = ∑ i, Dv (ev i) (fun y => ffun G X p i y + ffun G X q i y) z := by
    intro z
    have d : ∀ {r : Pos m → ℝ}, ContDiff ℝ ∞ r → ∀ i, DifferentiableAt ℝ (ffun G X r i) z :=
      fun hr i => ((contDiff_ffun (fun i => (hG i).1) (fun l => (hX l).1) hr i).differentiable
        (by simp)) z
    rw [eL, eR, Finset.sum_congr rfl fun i _ => dv_add (v := ev i) (d sp i) (d sq i),
      Finset.sum_add_distrib, ← lfun_sub_rfun (fun i => (hG i).1) (fun l => (hX l).1) sp,
      ← lfun_sub_rfun (fun i => (hG i).1) (fun l => (hX l).1) sq]
    ring
  simp only [e]
  refine integral_sum_dv_eq_zero (fun i => ?_) (fun i => ?_) ev
  · exact ((contDiff_ffun (fun i => (hG i).1) (fun l => (hX l).1) sp i).add
      (contDiff_ffun (fun i => (hG i).1) (fun l => (hX l).1) sq i)).of_le
      (by exact_mod_cast le_top)
  · exact (hasCompactSupport_ffun cp i).add (hasCompactSupport_ffun cq i)

/-- The identity for an `H²` function. -/
theorem lc_rc (hG : ∀ i, Bd 3 (G i)) (hX : ∀ l, Bd 3 (X l)) (W : H2Fun m) :
    2 * (∫ z, (lc G X W.u (fun i => W.d i.1 i.2) (fun i => W.dd i.1 i.2 i.1 i.2) z).re)
      = ∫ z, (rc G X W.u (fun i => W.d i.1 i.2) z).re := by
  obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_approx W
  have tL := lc_tendsto hG hX h0 h1 (fun i => h2 i i)
  have tR := rc_tendsto hG hX h0 h1
  have iL : Integrable (lc G X W.u (fun i => W.d i.1 i.2) fun i => W.dd i.1 i.2 i.1 i.2) :=
    memLp_one_iff_integrable.1 tL.2.1
  have iR : Integrable (rc G X W.u fun i => W.d i.1 i.2) := memLp_one_iff_integrable.1 tR.2.1
  have key : ∀ n, 2 * (∫ z, lc G X (φ n) (fun i => Dv (ev i) (φ n))
        (fun i => Dv (ev i) (Dv (ev i) (φ n))) z).re
      = (∫ z, rc G X (φ n) (fun i => Dv (ev i) (φ n)) z).re := by
    intro n
    have jL := memLp_one_iff_integrable.1 (tL.1 n)
    have jR := memLp_one_iff_integrable.1 (tR.1 n)
    have h := lc_rc_test hG hX (hφ n).1 (hφ n).2 jL jR
    have rL := integral_re jL
    have rR := integral_re jR
    simp only [RCLike.re_to_complex] at rL rR
    rw [integral_const_mul, rL, rR] at h
    exact h
  have lim1 := ((Complex.continuous_re.tendsto _).comp tL.integral).const_mul 2
  have lim2 := (Complex.continuous_re.tendsto _).comp tR.integral
  have h := tendsto_nhds_unique (lim1.congr key) lim2
  have rL := integral_re iL
  have rR := integral_re iR
  simp only [RCLike.re_to_complex] at rL rR
  rw [rL, rR]
  exact h

end Results.Wall.Vir

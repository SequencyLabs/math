module

public import NextOrder.OneTheorem.Stub.A2
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.Short.CellEnergy

/-!
# The weighted equation `div(a∇z) = r` on the torus (Lemma 14, solution)

Node N17; `notes/onetheorem/PROOF.md`, Section 9.

* `F1.integral_pd`, `F1.ibp`, `F1.energy`: integration by parts on the cell, and
  `∫ a ∇z·∇w = -∫ r w` for a solution `z`;
* `F1.div_ground`: `div(g²∇(v/g)) = g Δv - v Δg`, formula (9.3a);
* `F1.eq_const_of_energy`: if `∫ a|∇w|² = 0`, then `w` is constant;
* `exists_solution`: with `g = a^{1/2}` and `u = -Δg/g` the equation is `(-Δ-u)v = -r/g`,
  `v = gz`. The kernel of `-Δ-u` on the torus consists of the multiples of `g`, and `r/g` is
  orthogonal to `g`; so the expansion into the eigenfunctions solves the equation (`Eig.solve`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F1

/-! ## Integration by parts on the cell -/

theorem isBounded_tcell (d : ℕ) (ℓ : ℝ) : Bornology.IsBounded (tcell d ℓ) :=
  Loc.isBounded_geomCell ℓ

theorem intT {ℓ : ℝ} {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (tcell d ℓ) :=
  Op.Cell.integrableOn_of_isBounded hF (isBounded_tcell d ℓ)

theorem smooth_pd {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (j : Fin d) : ContDiff ℝ ∞ (pd j U) :=
  Op.Cell.contDiff_pd hU j

theorem per_pd {ℓ : ℝ} {U : Pos d → ℝ} (hp : Geom.Invariant U (.periodic ℓ)) (j : Fin d) :
    Geom.Invariant (pd j U) (.periodic ℓ) := fun k x => by
  have h1 : fderiv ℝ U (x + latticeVec ℓ k) = fderiv ℝ U x := by
    rw [← fderiv_comp_add_right]
    congr 1; funext y; exact hp k y
  simp only [pd, h1]

theorem pd_mul {u v : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Fin d)
    (x : Pos d) : pd j (fun y => u y * v y) x = u x * pd j v x + v x * pd j u x := by
  have h : HasFDerivAt (fun y => u y * v y) _ x :=
    ((hu.differentiable (by simp)) x).hasFDerivAt.mul ((hv.differentiable (by simp)) x).hasFDerivAt
  rw [pd, h.fderiv]
  rfl

theorem integral_pd {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hp : Geom.Invariant F (.periodic ℓ)) (j : Fin d) : ∫ x in tcell d ℓ, pd j F x = 0 :=
  Op.Cell.integral_fderiv_eq_zero (isTiling_statementCell (d := d) hℓ) (isBounded_tcell d ℓ)
    (fun a x => hp a x) (hF.of_le (by simp)) (eb j)

theorem per_mul {ℓ : ℝ} {u v : Pos d → ℝ} (hu : Geom.Invariant u (.periodic ℓ))
    (hv : Geom.Invariant v (.periodic ℓ)) :
    Geom.Invariant (fun x => u x * v x) (.periodic ℓ) := fun k x => by
  simp only [hu k x, hv k x]

/-- Integration by parts. -/
theorem ibp {ℓ : ℝ} (hℓ : 0 < ℓ) {u v : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hup : Geom.Invariant u (.periodic ℓ)) (hvp : Geom.Invariant v (.periodic ℓ)) (j : Fin d) :
    ∫ x in tcell d ℓ, u x * pd j v x = -∫ x in tcell d ℓ, v x * pd j u x := by
  have h := integral_pd hℓ (hu.mul hv) (per_mul hup hvp) j
  simp only [pd_mul hu hv] at h
  have i1 : IntegrableOn (fun x => u x * pd j v x) (tcell d ℓ) :=
    intT (hu.continuous.mul (smooth_pd hv j).continuous)
  have i2 : IntegrableOn (fun x => v x * pd j u x) (tcell d ℓ) :=
    intT (hv.continuous.mul (smooth_pd hu j).continuous)
  rw [integral_add i1 i2] at h
  linarith

/-- `∫ a ∇z·∇w = -∫ r w` if `div(a∇z) = r`. -/
theorem energy {ℓ : ℝ} (hℓ : 0 < ℓ) {a r z w : Pos d → ℝ} (ha : ContDiff ℝ ∞ a)
    (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) (hap : Geom.Invariant a (.periodic ℓ))
    (hzp : Geom.Invariant z (.periodic ℓ)) (hwp : Geom.Invariant w (.periodic ℓ))
    (h : ∀ x, ∑ i, pd i (fun y => a y * pd i z y) x = r x) :
    ∫ x in tcell d ℓ, a x * ∑ i, pd i z x * pd i w x = -∫ x in tcell d ℓ, r x * w x := by
  have hs : ∀ i, ContDiff ℝ ∞ fun y => a y * pd i z y := fun i => ha.mul (smooth_pd hz i)
  have e1 : ∀ x, a x * ∑ i, pd i z x * pd i w x = ∑ i, a x * pd i z x * pd i w x := fun x => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, r x * w x = ∑ i, w x * pd i (fun y => a y * pd i z y) x := fun x => by
    rw [← h x, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have i1 : ∀ i, IntegrableOn (fun x => a x * pd i z x * pd i w x) (tcell d ℓ) := fun i =>
    intT ((hs i).continuous.mul (smooth_pd hw i).continuous)
  have i2 : ∀ i, IntegrableOn (fun x => w x * pd i (fun y => a y * pd i z y) x) (tcell d ℓ) :=
    fun i => intT (hw.continuous.mul (smooth_pd (hs i) i).continuous)
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp hℓ (hs i) hw (per_mul hap (per_pd hzp i)) hwp i

/-- If the integral of a continuous periodic function `≥ 0` over the cell vanishes, then the
function vanishes. -/
theorem eq_zero_of_integral {ℓ : ℝ} (hℓ : 0 < ℓ) {G : Pos d → ℝ} (hG : Continuous G)
    (hp : Geom.Invariant G (.periodic ℓ)) (h0 : ∀ x, 0 ≤ G x) (h : ∫ x in tcell d ℓ, G x = 0)
    (y : Pos d) : G y = 0 := by
  have hT := isTiling_statementCell (d := d) hℓ
  set c : Pos d := WithLp.toLp 2 fun _ => ℓ / 2 with hc
  have h1 : ∫ x in tcell d ℓ, G (x + (y - c)) = 0 := by
    rw [Op.Cell.setIntegral_translate hT (isBounded_tcell d ℓ) (fun a x => hp a x) hG, h]
  have hG' : Continuous fun x => G (x + (y - c)) := by fun_prop
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => h0 _) (intT hG')).1 h1
  set U : Set (Pos d) := {x | ∀ i, x i ∈ Ioo 0 ℓ} with hU
  have hUo : IsOpen U := by
    rw [hU, show {x : Pos d | ∀ i, x i ∈ Ioo 0 ℓ} = ⋂ i, (fun x : Pos d => x i) ⁻¹' Ioo 0 ℓ by
      ext x; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hUs : U ⊆ tcell d ℓ := fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  have h3 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hUs h2) hUo
    hG'.continuousOn continuousOn_const
  have h4 := h3 (x := c) fun i => by
    simp only [hc]; exact ⟨by positivity, by linarith⟩
  simpa using h4

/-- If the energy of `w` vanishes, then `w` is constant. -/
theorem eq_const_of_energy {ℓ : ℝ} (hℓ : 0 < ℓ) {a w : Pos d → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha0 : ∀ x, 0 < a x) (hw : ContDiff ℝ ∞ w) (hap : Geom.Invariant a (.periodic ℓ))
    (hwp : Geom.Invariant w (.periodic ℓ))
    (h : ∀ x, ∑ i, pd i (fun y => a y * pd i w y) x = 0) (x : Pos d) : w x = w 0 := by
  have h1 := energy hℓ ha hw hw hap hwp hwp h
  simp only [zero_mul, integral_zero, neg_zero] at h1
  have h2 := eq_zero_of_integral hℓ (ha.continuous.mul (continuous_finsetSum _ fun i _ =>
    (smooth_pd hw i).continuous.mul (smooth_pd hw i).continuous))
    (fun k x => by
      have h3 : ∀ i, pd i w (x + latticeVec ℓ k) = pd i w x := fun i => per_pd hwp i k x
      simp only [Pi.mul_apply, hap k x, h3])
    (fun x => mul_nonneg (ha0 x).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) h1
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hw.differentiable (by simp)) (fun y => ?_) x 0
  have h3 := (mul_eq_zero.1 (h2 y)).resolve_left (ha0 y).ne'
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h3
  have h5 : ∀ i, fderiv ℝ w y (eb i) = 0 := fun i => mul_self_eq_zero.1 (h4 i (Finset.mem_univ i))
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
  simpa using h5 i

/-- `div(g²∇(v/g)) = g Δv - v Δg`, formula (9.3a). -/
theorem div_ground {g v : Pos d → ℝ} (hg : ContDiff ℝ ∞ g) (hv : ContDiff ℝ ∞ v)
    (hg0 : ∀ x, 0 < g x) (x : Pos d) :
    ∑ i, pd i (fun y => g y ^ 2 * pd i (fun y => v y / g y) y) x =
      g x * lapl v x - v x * lapl g x := by
  have hq : ContDiff ℝ ∞ fun y => v y / g y := hv.div hg fun x => (hg0 x).ne'
  have h1 : ∀ i y, g y ^ 2 * pd i (fun y => v y / g y) y = g y * pd i v y - v y * pd i g y :=
    fun i y => by
      have h2 := pd_mul hq hg i y
      have h3 : (fun y => v y / g y * g y) = v := by
        funext y; exact div_mul_cancel₀ _ (hg0 y).ne'
      rw [h3] at h2
      rw [h2]
      have := (hg0 y).ne'
      field_simp
      ring
  have h4 : ∀ i, pd i (fun y => g y * pd i v y - v y * pd i g y) x =
      g x * pd i (pd i v) x - v x * pd i (pd i g) x := fun i => by
    have h5 : pd i (fun y => g y * pd i v y - v y * pd i g y) x =
        pd i (fun y => g y * pd i v y) x - pd i (fun y => v y * pd i g y) x := by
      have h6 := (((hg.mul (smooth_pd hv i)).differentiable (by simp)) x).hasFDerivAt.sub
        (((hv.mul (smooth_pd hg i)).differentiable (by simp)) x).hasFDerivAt
      have h7 : HasFDerivAt (fun y => g y * pd i v y - v y * pd i g y) _ x := h6
      rw [pd, h7.fderiv]
      rfl
    rw [h5, pd_mul hg (smooth_pd hv i), pd_mul hv (smooth_pd hg i)]
    ring
  simp only [h1, h4, Finset.sum_sub_distrib, lapl, Finset.mul_sum]

/-- The Laplacian of Mathlib in coordinates. -/
theorem lapl_eq {v : Pos d → ℝ} (hv : ContDiff ℝ ∞ v) (x : Pos d) : lapl v x = Δ v x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (pd i v) _ x := h1.clm_apply (hasFDerivAt_const (eb i) x)
  rw [pd, h2.fderiv, iteratedFDeriv_two_apply]
  simp

theorem lapl_re {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (x : Pos d) :
    lapl (fun y => (φ y).re) x = (Δ φ x).re := by
  have h1 : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  rw [lapl_eq h1]
  exact ((hφ.contDiffAt (x := x)).of_le (by simp)).laplacian_CLM_comp_left (l := Complex.reCLM)

theorem lapl_im {φ : Pos d → ℂ} (hφ : ContDiff ℝ ∞ φ) (x : Pos d) :
    lapl (fun y => (φ y).im) x = (Δ φ x).im := by
  have h1 : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  rw [lapl_eq h1]
  exact ((hφ.contDiffAt (x := x)).of_le (by simp)).laplacian_CLM_comp_left (l := Complex.imCLM)

theorem smooth_lapl {g : Pos d → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lapl g) :=
  ContDiff.sum fun i _ => smooth_pd (smooth_pd hg i) i

theorem per_lapl {ℓ : ℝ} {g : Pos d → ℝ} (hg : Geom.Invariant g (.periodic ℓ)) :
    Geom.Invariant (lapl g) (.periodic ℓ) := fun k x => by
  simp only [lapl, per_pd (per_pd hg _) _ k x]

end F1

/-- **The equation `div(a∇z) = r`** with a positive smooth periodic `a` has a smooth periodic
solution, if `r` is smooth and periodic with integral `0`. -/
theorem exists_solution (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) {a r : Pos d → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x, 0 < a x) (hap : Geom.Invariant a (.periodic ℓ))
    (hr : ContDiff ℝ ∞ r) (hrp : Geom.Invariant r (.periodic ℓ))
    (hr0 : ∫ x in tcell d ℓ, r x = 0) : ∃ z : Pos d → ℝ, ContDiff ℝ ∞ z ∧
      Geom.Invariant z (.periodic ℓ) ∧ ∀ x, ∑ i, pd i (fun y => a y * pd i z y) x = r x := by
  set g : Pos d → ℝ := fun x => √(a x) with hgdef
  have hg : ContDiff ℝ ∞ g := ha.sqrt fun x => (ha0 x).ne'
  have hg0 : ∀ x, 0 < g x := fun x => Real.sqrt_pos.2 (ha0 x)
  have hgp : Geom.Invariant g (.periodic ℓ) := fun k x => by simp only [hgdef, hap k x]
  have hga : ∀ x, a x = g x ^ 2 := fun x => (Real.sq_sqrt (ha0 x).le).symm
  set u : Pos d → ℝ := fun x => -(lapl g x / g x) with hu
  have hus : ContDiff ℝ ∞ u := ((F1.smooth_lapl hg).div hg fun x => (hg0 x).ne').neg
  have hup : Geom.Invariant u (.periodic ℓ) := fun k x => by
    simp only [hu, F1.per_lapl hgp k x, hgp k x]
  obtain ⟨e, φ, hE⟩ := n3 d hd ℓ 1 hℓ one_pos u hus hup
  -- the equation for a function `v` with real values
  have key : ∀ (v : Pos d → ℝ), ContDiff ℝ ∞ v → ∀ x,
      ∑ i, pd i (fun y => a y * pd i (fun y => v y / g y) y) x =
        -(g x * (-lapl v x - u x * v x)) := fun v hv x => by
    simp only [hga]
    rw [F1.div_ground hg hv hg0]
    have := (hg0 x).ne'
    simp only [hu]
    field_simp
    ring
  -- the kernel
  have ker : ∀ v : Pos d → ℝ, ContDiff ℝ ∞ v → Geom.Invariant v (.periodic ℓ) →
      (∀ x, -lapl v x - u x * v x = 0) → ∃ c : ℝ, ∀ x, v x = c * g x := fun v hv hvp h => by
    refine ⟨v 0 / g 0, fun x => ?_⟩
    have h0 : ContDiff ℝ ∞ fun y => v y / g y := hv.div hg fun x => (hg0 x).ne'
    have h1 := F1.eq_const_of_energy hℓ ha ha0 h0 hap
      (fun k x => by simp only [hvp k x, hgp k x]) (fun x => by rw [key v hv x, h x]; simp) x
    rw [← h1, div_mul_cancel₀ _ (hg0 x).ne']
  set F : Pos d → ℂ := fun x => ((-(r x / g x) : ℝ) : ℂ) with hF
  have hFs : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp (hr.div hg fun x => (hg0 x).ne').neg
  have hK : ∀ (w : Pos d → ℂ), ContDiff ℝ ∞ w → ∀ x,
      (Kop 1 u w x).re = -lapl (fun y => (w y).re) x - u x * (w x).re ∧
      (Kop 1 u w x).im = -lapl (fun y => (w y).im) x - u x * (w x).im := fun w hw x => by
    rw [F1.lapl_re hw, F1.lapl_im hw]
    simp [Kop]
  obtain ⟨v, hv, hvp, hve⟩ := hE.solve hd hℓ one_pos hus hup hFs
    (fun k x => by simp only [hF, hrp k x, hgp k x]) fun i hi => by
      have h1 : ∀ x, Kop 1 u (φ i) x = 0 := fun x => by
        have := hE.eig i x
        rw [Kop, this, hi]; simp
      have h2 := hE.smooth i
      obtain ⟨c₁, h3⟩ := ker (fun y => (φ i y).re) (Complex.reCLM.contDiff.comp h2)
        (fun k x => by simp only [hE.per i k x]) fun x => by
          rw [← (hK _ h2 x).1, h1 x, Complex.zero_re]
      obtain ⟨c₂, h4⟩ := ker (fun y => (φ i y).im) (Complex.imCLM.contDiff.comp h2)
        (fun k x => by simp only [hE.per i k x]) fun x => by
          rw [← (hK _ h2 x).2, h1 x, Complex.zero_im]
      have h5 : ∀ x, conj (φ i x) * F x = -(conj (⟨c₁, c₂⟩ : ℂ)) * (r x : ℂ) := fun x => by
        have h6 : φ i x = (⟨c₁, c₂⟩ : ℂ) * (g x : ℂ) := by
          apply Complex.ext
          · simpa using h3 x
          · simpa using h4 x
        have h7 : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hg0 x).ne'
        rw [h6, hF, map_mul, Complex.conj_ofReal]
        push_cast
        field_simp
      rw [ec]
      simp only [h5]
      rw [integral_const_mul, integral_complex_ofReal, hr0]
      simp
  have hvr : ContDiff ℝ ∞ fun y => (v y).re := Complex.reCLM.contDiff.comp hv
  refine ⟨fun x => (v x).re / g x, hvr.div hg fun x => (hg0 x).ne',
    fun k x => by simp only [hvp k x, hgp k x], fun x => ?_⟩
  rw [key _ hvr x, ← (hK v hv x).1, hve x, hF, Complex.ofReal_re]
  have := (hg0 x).ne'
  field_simp

end NextOrder.OneTheorem.Upper

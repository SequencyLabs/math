module

public import NextOrder.Dynamics.Compare
public import NextOrder.OneTheorem.DefsMoser
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The flow of Moser's vector field (Lemma 16)

Node N20; `notes/onetheorem/PROOF.md`, Section 9.  Let `div(fZ) = r` and `|r| ≤ f/2`.  With
`s = sin²t` the interpolation `f_s = f + (1-s)r` becomes

`f_t = f + cos²(t) r ≥ f/2`,   and the field   `V_t = sin(2t) (f/f_t) Z`

satisfies `∂_t f_t + div(f_t V_t) = -sin(2t) r + sin(2t) div(fZ) = 0` for *all* times `t`.  So no
cut-off function in `t` is needed.  The time runs from `0`, `f_0 = f + r`, to `π/2`, `f_{π/2} = f`.

* `F4.TFlow`, `F4.exists_tflow`: the flow `ψ_t` of a smooth bounded field that depends on time, from
  the flow of the field `(1, V)` on `ℝ × E`; the inverse maps `φ_t`;
* `F4.hasDerivAt_det`: `M' = B M` implies `(det M)' = tr(B) det M`;
* `F4.Data.conservation`: `f_t(ψ_t) det Dψ_t = f + r`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

universe u

namespace NextOrder.OneTheorem.Upper.F4

/-! ## 1. The flow of a field that depends on time -/

section general

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ψ_t` is the flow of the field `V_t` from time `0` to time `t`, and `φ_t` is its inverse. -/
structure TFlow (V : ℝ → E → E) (ψ φ : ℝ → E → E) : Prop where
  zero : ∀ y, ψ 0 y = y
  smooth : ContDiff ℝ ∞ fun q : ℝ × E => ψ q.1 q.2
  smooth' : ∀ t, ContDiff ℝ ∞ (φ t)
  deriv : ∀ t y, HasDerivAt (fun s => ψ s y) (V t (ψ t y)) t
  deriv_fderiv : ∀ t y, HasDerivAt (fun s => fderiv ℝ (ψ s) y)
    ((fderiv ℝ (V t) (ψ t y)).comp (fderiv ℝ (ψ t) y)) t
  left : ∀ t y, φ t (ψ t y) = y
  right : ∀ t x, ψ t (φ t x) = x
  translate : ∀ a, (∀ t x, V t (x + a) = V t x) → ∀ t y, ψ t (y + a) = ψ t y + a

/-- The autonomous field `(1, V)` on `ℝ × E`. -/
def autoField (V : ℝ → E → E) (p : ℝ × E) : ℝ × E := (1, V p.1 p.2)

theorem contDiff_autoField {V : ℝ → E → E} (hV : ContDiff ℝ ∞ fun q : ℝ × E => V q.1 q.2) :
    ContDiff ℝ ∞ (autoField V) := contDiff_const.prodMk hV

theorem fderiv_autoField {V : ℝ → E → E} (hV : ContDiff ℝ ∞ fun q : ℝ × E => V q.1 q.2)
    (t : ℝ) (x a : E) : fderiv ℝ (autoField V) (t, x) (0, a) = (0, fderiv ℝ (V t) x a) := by
  have h1 : HasFDerivAt (fun q : ℝ × E => V q.1 q.2) _ (t, x) :=
    ((hV.differentiable (by simp)) (t, x)).hasFDerivAt
  have h2 : HasFDerivAt (V t) _ x :=
    HasFDerivAt.comp (g := fun q : ℝ × E => V q.1 q.2) x h1 (hasFDerivAt_prodMk_right t x)
  have h3 : HasFDerivAt (autoField V) _ (t, x) := (hasFDerivAt_const (1 : ℝ) (t, x)).prodMk h1
  rw [h3.fderiv, h2.fderiv]
  simp

variable [FiniteDimensional ℝ E]

/-- **The flow of a smooth bounded field that depends on time.** -/
theorem exists_tflow {V : ℝ → E → E} (hV : ContDiff ℝ ∞ fun q : ℝ × E => V q.1 q.2) (B : ℝ)
    (hB : ∀ t x, ‖V t x‖ ≤ B) : ∃ ψ φ, TFlow V ψ φ := by
  have hv := contDiff_autoField hV
  have hv1 : ContDiff ℝ 1 (autoField V) := hv.of_le (by simp)
  have hv2 : ContDiff ℝ 2 (autoField V) := hv.of_le (by simp)
  have ap : Dyn.APriori (autoField V) := Dyn.APriori.of_bounded (max 1 B) fun p => by
    rw [autoField, Prod.norm_def]
    exact max_le_max (by simp) (hB _ _)
  choose γ hγ0 hγ using Dyn.exists_integralCurve hv1 ap
  let Φ : ℝ → ℝ × E → ℝ × E := fun t z => γ z t
  have hΦ : Dyn.IsGlobalFlow (autoField V) Φ := Dyn.IsGlobalFlow.of_isIntegralCurve hv1 ap hγ0 hγ
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × E) => Φ q.1 q.2 := Dyn.contDiff_flow hΦ hv
  have h1 : ∀ t z, (Φ t z).1 = z.1 + t := fun t z => by
    have h2 : ∀ s, HasDerivAt (fun s => (Φ s z).1 - s) 0 s := fun s => by
      have := (hasFDerivAt_fst.comp_hasDerivAt s (hΦ.hasDerivAt s z)).sub (hasDerivAt_id s)
      exact this.congr_deriv (by simp [autoField])
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) t 0
    simp only [hΦ.zero, sub_zero] at h3
    linarith
  have h2 : ∀ t y, Φ t (0, y) = (t, (Φ t (0, y)).2) := fun t y =>
    Prod.ext (by simp [h1]) rfl
  have h3 : ∀ t x, Φ (-t) (t, x) = (0, (Φ (-t) (t, x)).2) := fun t x =>
    Prod.ext (by simp [h1]) rfl
  have hcv : ∀ t y, HasDerivAt (fun s => (Φ s (0, y)).2) (V t (Φ t (0, y)).2) t := fun t y => by
    have h4 := hasFDerivAt_snd.comp_hasDerivAt t (hΦ.hasDerivAt t (0, y))
    refine h4.congr_deriv ?_
    rw [h2 t y]
    simp [autoField]
  have hin : ∀ y : E, HasFDerivAt (fun y : E => ((0 : ℝ), y)) (.inr ℝ ℝ E) y := fun y =>
    hasFDerivAt_prodMk_right 0 y
  have hD : ∀ t y, HasFDerivAt (fun y => (Φ t (0, y)).2)
      ((ContinuousLinearMap.snd ℝ ℝ E).comp ((fderiv ℝ (Φ t) (0, y)).comp (.inr ℝ ℝ E))) y :=
    fun t y => hasFDerivAt_snd.comp y
      (HasFDerivAt.comp (g := Φ t) y (Dyn.differentiableAt_flow hΦ hv1 t (0, y)).hasFDerivAt
        (hin y))
  have hD1 : ∀ t y, HasFDerivAt (fun y => (Φ t (0, y)).1)
      ((ContinuousLinearMap.fst ℝ ℝ E).comp ((fderiv ℝ (Φ t) (0, y)).comp (.inr ℝ ℝ E))) y :=
    fun t y => hasFDerivAt_fst.comp y
      (HasFDerivAt.comp (g := Φ t) y (Dyn.differentiableAt_flow hΦ hv1 t (0, y)).hasFDerivAt
        (hin y))
  refine ⟨fun t y => (Φ t (0, y)).2, fun t x => (Φ (-t) (t, x)).2, ?_, ?_, ?_, hcv, ?_, ?_, ?_, ?_⟩
  · intro y; simp only [hΦ.zero]
  · exact contDiff_snd.comp (hs.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  · intro t
    exact contDiff_snd.comp (hs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  · intro t y
    have h4 := Dyn.hasDerivAt_fderiv_flow hΦ hv2 t (0, y)
    let L : ((ℝ × E) →L[ℝ] (ℝ × E)) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E (.snd ℝ ℝ E)).comp
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) (ℝ × E)).flip (.inr ℝ ℝ E))
    have h5 := L.hasFDerivAt.comp_hasDerivAt t h4
    have e1 : ∀ s, fderiv ℝ (fun y => (Φ s (0, y)).2) y = L (fderiv ℝ (Φ s) (0, y)) := fun s =>
      (hD s y).fderiv
    have e2 : (fun s => fderiv ℝ (fun y => (Φ s (0, y)).2) y) =
        L ∘ fun s => fderiv ℝ (Φ s) (0, y) := funext e1
    rw [e2]
    refine h5.congr_deriv ?_
    rw [e1]
    refine ContinuousLinearMap.ext fun a => ?_
    have e3 : fderiv ℝ (Φ t) (0, y) (0, a) = (0, (fderiv ℝ (Φ t) (0, y) (0, a)).2) := by
      refine Prod.ext ?_ rfl
      have h6 : HasFDerivAt (fun y => (Φ t (0, y)).1) (0 : E →L[ℝ] ℝ) y := by
        simp only [h1]; exact hasFDerivAt_const _ _
      simpa using congrArg (fun L : E →L[ℝ] ℝ => L a) ((hD1 t y).unique h6)
    change ((fderiv ℝ (autoField V) (Φ t (0, y))) (fderiv ℝ (Φ t) (0, y) (0, a))).2 =
      fderiv ℝ (V t) (Φ t (0, y)).2 (fderiv ℝ (Φ t) (0, y) (0, a)).2
    rw [e3, h2 t y, fderiv_autoField hV]
  · intro t y
    rw [← h2, ← hΦ.add, neg_add_cancel, hΦ.zero]
  · intro t x
    rw [← h3, ← hΦ.add, add_neg_cancel, hΦ.zero]
  · intro a ha t y
    have h4 : IsIntegralCurve (fun s => Φ s (0, y) + (0, a)) (fun _ => autoField V) := fun s => by
      refine ((hΦ.hasDerivAt s (0, y)).add_const _).congr_deriv ?_
      simp [autoField, ha]
    have h5 := Dyn.integralCurve_unique hv1 (hγ (0, y + a)) h4 (by simp [hΦ.zero, hγ0])
    simpa using congrArg Prod.snd (congrFun h5 t)

/-! ## 2. The derivative of a determinant -/

theorem differentiable_det : Differentiable ℝ fun A : E →L[ℝ] E => A.det := by
  let b := Module.finBasis ℝ E
  have h1 : (fun A : E →L[ℝ] E => A.det) = fun A => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, b.equivFunL (A (b i)) (σ i) := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]; rfl
  rw [h1]
  refine Differentiable.fun_sum fun σ _ => (Differentiable.const_mul ?_ _)
  refine (contDiff_prod (n := 1) fun i _ => ?_).differentiable one_ne_zero
  have h2 : ContDiff ℝ 1 fun A : E →L[ℝ] E => b.equivFunL (A (b i)) :=
    b.equivFunL.contDiff.comp (ContinuousLinearMap.apply ℝ E (b i)).contDiff
  exact contDiff_pi.1 h2 (σ i)

/-- `d/ds det(1 + sB) = tr B` at `s = 0`. -/
theorem hasDerivAt_det_one_add (B : E →L[ℝ] E) :
    HasDerivAt (fun s : ℝ => (1 + s • B : E →L[ℝ] E).det) (LinearMap.trace ℝ E B) 0 := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (B : E →ₗ[ℝ] E)
  let P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det
  have h1 : (fun s : ℝ => (1 + s • B : E →L[ℝ] E).det) = fun s => P.eval s := by
    funext s
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have h2 : P.eval s = (Polynomial.evalRingHom s) P := rfl
    rw [h2, RingHom.map_det]
    congr 1
    have h3 : ((1 + s • B : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + s • (B : E →ₗ[ℝ] E) := rfl
    rw [h3, map_add, map_smul, LinearMap.toMatrix_one]
    ext i j
    simp [M, Matrix.one_apply, apply_ite]
    ring
  rw [h1, LinearMap.trace_eq_matrix_trace ℝ b, ← Matrix.derivative_det_one_add_X_smul]
  exact P.hasDerivAt 0

/-- **The derivative of a determinant**: `M' = B M` implies `(det M)' = tr(B) det M`. -/
theorem hasDerivAt_det {M : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {t : ℝ}
    (h : HasDerivAt M (B.comp (M t)) t) :
    HasDerivAt (fun s => (M s).det) (LinearMap.trace ℝ E B * (M t).det) t := by
  have h1 := (differentiable_det (E := E) (M t)).hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt (l := fun A : E →L[ℝ] E => A.det) t h1 h
  refine h2.congr_deriv ?_
  have h3 : HasDerivAt (fun s : ℝ => M t + s • B.comp (M t)) (B.comp (M t)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (B.comp (M t))).const_add (M t)
  have h4 : HasFDerivAt (fun A : E →L[ℝ] E => A.det) (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (M t))
      (M t + (0 : ℝ) • B.comp (M t)) := by rw [zero_smul, add_zero]; exact h1
  have h5 := HasFDerivAt.comp_hasDerivAt (l := fun A : E →L[ℝ] E => A.det) (0 : ℝ) h4 h3
  refine h5.unique (((hasDerivAt_det_one_add B).mul_const _).congr_of_eventuallyEq
    (.of_forall fun s => ?_))
  have h6 : M t + s • B.comp (M t) = (1 + s • B).comp (M t) := by
    ext a; simp
  change (M t + s • B.comp (M t)).det = _
  rw [h6]
  exact LinearMap.det_comp _ _

end general

/-! ## 3. Moser's field -/

variable {d : ℕ}

/-- The data of Moser's method: `f > 0`, `|r| ≤ f/2`, `div(fZ) = r`. -/
structure Data (f r : Pos d → ℝ) (Z : Pos d → Pos d) : Prop where
  hf : ContDiff ℝ ∞ f
  hr : ContDiff ℝ ∞ r
  hZ : ContDiff ℝ ∞ Z
  pos : ∀ x, 0 < f x
  small : ∀ x, |r x| ≤ f x / 2
  div : ∀ x, ∑ j, pd j (fun y => f y * Z y j) x = r x

/-- `f_t = f + cos²(t) r`. -/
noncomputable def ft (f r : Pos d → ℝ) (t : ℝ) (x : Pos d) : ℝ := f x + Real.cos t ^ 2 * r x

/-- `V_t = sin(2t) (f/f_t) Z`. -/
noncomputable def fld (f r : Pos d → ℝ) (Z : Pos d → Pos d) (t : ℝ) (x : Pos d) : Pos d :=
  (Real.sin (2 * t) * (f x / ft f r t x)) • Z x

variable {f r : Pos d → ℝ} {Z : Pos d → Pos d}

theorem Data.half_le (D : Data f r Z) (t : ℝ) (x : Pos d) : f x / 2 ≤ ft f r t x := by
  have h1 := D.small x
  have h2 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
  have h3 : |Real.cos t ^ 2 * r x| ≤ 1 * (f x / 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; gcongr
  have := neg_abs_le (Real.cos t ^ 2 * r x)
  rw [ft]; linarith

theorem Data.ft_pos (D : Data f r Z) (t : ℝ) (x : Pos d) : 0 < ft f r t x :=
  (half_pos (D.pos x)).trans_le (D.half_le t x)

theorem Data.contDiff_ft (D : Data f r Z) : ContDiff ℝ ∞ fun q : ℝ × Pos d => ft f r q.1 q.2 :=
  (D.hf.comp contDiff_snd).add
    (((Real.contDiff_cos.comp contDiff_fst).pow 2).mul (D.hr.comp contDiff_snd))

theorem Data.contDiff_fld (D : Data f r Z) :
    ContDiff ℝ ∞ fun q : ℝ × Pos d => fld f r Z q.1 q.2 :=
  ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    ((D.hf.comp contDiff_snd).div D.contDiff_ft fun q => (D.ft_pos q.1 q.2).ne')).smul
    (D.hZ.comp contDiff_snd)

theorem Data.contDiff_ft_x (D : Data f r Z) (t : ℝ) : ContDiff ℝ ∞ (ft f r t) :=
  D.hf.add (contDiff_const.mul D.hr)

theorem Data.contDiff_fld_x (D : Data f r Z) (t : ℝ) : ContDiff ℝ ∞ (fld f r Z t) :=
  ((contDiff_const.mul (D.hf.div (D.contDiff_ft_x t) fun x => (D.ft_pos t x).ne'))).smul D.hZ

/-- `f/f_t ≤ 2`, so `|V_t| ≤ 2|Z|`. -/
theorem Data.norm_fld_le (D : Data f r Z) (t : ℝ) (x : Pos d) : ‖fld f r Z t x‖ ≤ 2 * ‖Z x‖ := by
  have h1 := D.half_le t x
  have h2 := D.ft_pos t x
  have h3 : f x / ft f r t x ≤ 2 := by rw [div_le_iff₀ h2]; linarith
  have h4 : 0 ≤ f x / ft f r t x := (div_pos (D.pos x) h2).le
  rw [fld, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h4]
  have := Real.abs_sin_le_one (2 * t)
  calc |Real.sin (2 * t)| * (f x / ft f r t x) * ‖Z x‖ ≤ 1 * 2 * ‖Z x‖ := by gcongr
    _ = _ := by ring

theorem trace_eq_sum (B : Pos d →L[ℝ] Pos d) :
    LinearMap.trace ℝ (Pos d) B = ∑ j, B (eb j) j := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [eb]

/-- The coordinate `x ↦ x_j`. -/
noncomputable def coL (j : Fin d) : Pos d →L[ℝ] ℝ := EuclideanSpace.proj j

/-- `∇f_t · V_t + f_t div V_t = sin(2t) r`. -/
theorem Data.div_fld (D : Data f r Z) (t : ℝ) (x : Pos d) :
    fderiv ℝ (ft f r t) x (fld f r Z t x) +
      ft f r t x * LinearMap.trace ℝ (Pos d) (fderiv ℝ (fld f r Z t) x) =
      Real.sin (2 * t) * r x := by
  have h1 : HasFDerivAt (ft f r t) _ x :=
    ((D.contDiff_ft_x t).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fld f r Z t) _ x :=
    ((D.contDiff_fld_x t).differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ j, HasFDerivAt (fun y => fld f r Z t y j)
      ((coL j).comp (fderiv ℝ (fld f r Z t) x)) x := fun j => (coL j).hasFDerivAt.comp x h2
  have h4 : ∀ j, Differentiable ℝ (fun y => f y * Z y j) := fun j =>
    (D.hf.differentiable (by simp)).mul
      ((coL j).differentiable.comp (D.hZ.differentiable (by simp)))
  have h5 : ∀ j, (fun y => ft f r t y * fld f r Z t y j) =
      fun y => Real.sin (2 * t) * (f y * Z y j) := fun j => by
    funext y
    have := (D.ft_pos t y).ne'
    simp only [fld, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [← D.div x, Finset.mul_sum, trace_eq_sum]
  have h6 : ∀ j, Real.sin (2 * t) * pd j (fun y => f y * Z y j) x =
      ft f r t x * fderiv ℝ (fld f r Z t) x (eb j) j +
        fld f r Z t x j * fderiv ℝ (ft f r t) x (eb j) := fun j => by
    have h7 := (h1.mul (h3 j)).fderiv
    have h8 := ((h4 j x).hasFDerivAt.const_mul (Real.sin (2 * t))).fderiv
    rw [← h5 j] at h8
    have h9 := congrArg (fun L : Pos d →L[ℝ] ℝ => L (eb j)) (h8.symm.trans h7)
    simpa [pd, coL] using h9
  rw [Finset.sum_congr rfl fun j _ => h6 j, Finset.sum_add_distrib, Finset.mul_sum, add_comm]
  congr 1
  have h7 : fld f r Z t x = ∑ j, fld f r Z t x j • eb j := by
    have := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (fld f r Z t x)).symm
    simpa [eb] using this
  conv_lhs => rw [h7]
  simp

theorem Data.hasDerivAt_ft (D : Data f r Z) {γ : ℝ → Pos d} {γ' : Pos d} {t : ℝ}
    (h : HasDerivAt γ γ' t) : HasDerivAt (fun s => ft f r s (γ s))
      (fderiv ℝ (ft f r t) (γ t) γ' - Real.sin (2 * t) * r (γ t)) t := by
  have h1 := HasFDerivAt.comp_hasDerivAt (l := f) t
    ((D.hf.differentiable (by simp)) (γ t)).hasFDerivAt h
  have h2 := HasFDerivAt.comp_hasDerivAt (l := r) t
    ((D.hr.differentiable (by simp)) (γ t)).hasFDerivAt h
  have h3 := h1.add (((Real.hasDerivAt_cos t).pow 2).mul h2)
  have h4 : HasFDerivAt (ft f r t) _ (γ t) :=
    ((D.hf.differentiable (by simp)) (γ t)).hasFDerivAt.add
      (((D.hr.differentiable (by simp)) (γ t)).hasFDerivAt.const_mul (Real.cos t ^ 2))
  refine h3.congr_deriv ?_
  rw [h4.fderiv, Real.sin_two_mul]
  simp
  ring

/-- **The mass is conserved**: `f_t(ψ_t) det Dψ_t = f + r`. -/
theorem Data.conservation (D : Data f r Z) {ψ φ : ℝ → Pos d → Pos d}
    (F : TFlow (fld f r Z) ψ φ) (t : ℝ) (y : Pos d) :
    ft f r t (ψ t y) * (fderiv ℝ (ψ t) y).det = f y + r y := by
  have h1 : ∀ s, HasDerivAt (fun s => ft f r s (ψ s y) * (fderiv ℝ (ψ s) y).det) 0 s := fun s => by
    refine ((D.hasDerivAt_ft (F.deriv s y)).mul (hasDerivAt_det (F.deriv_fderiv s y))).congr_deriv
      ?_
    have := D.div_fld s (ψ s y)
    linear_combination (fderiv ℝ (ψ s) y).det * this
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  have h3 : fderiv ℝ (ψ 0) y = 1 := by
    have : ψ 0 = id := funext F.zero
    rw [this, fderiv_id]; rfl
  have h4 : (1 : Pos d →L[ℝ] Pos d).det = 1 := LinearMap.det_id
  simp only [h3, h4, F.zero] at h2
  rw [h2]; simp [ft]

end NextOrder.OneTheorem.Upper.F4

module

public import NextOrder.OneTheorem.Stub.F5
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.Short.CellEnergy

/-!
# The terms of the energy after the map (Lemma 17)

Package F6; `notes/onetheorem/PROOF.md`, Section 10.

* `F6.taylor2`, `F6.exists_det_bound`: Taylor's formula with a remainder of second order for a
  function and for `B ↦ det(1 - B)`;
* `F6.exists_Q_bound`: `|f(x-w) det(1-Dw) - f + div(fw)| ≤ C f (|Dw|² + s⁻²|w|²)`;
* `F6.integral_div`, `F6.integral_kinD`: integration by parts on the cell, and
  `∫ h^{d+2} ∑|∇u_i|² = h^d ∑ E_i + ∫ U g` for eigenfunctions of `-h²Δ - U`;
* `F6.cs`: the inequality of Cauchy and Schwarz on the cell.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.F6

variable {d : ℕ}

/-! ## Taylor's formula -/

/-- Taylor's formula with a bound for the remainder of second order. -/
theorem taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (x y : E) {M : ℝ}
    (hM : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M) :
    |F y - F x - fderiv ℝ F x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ = ‖iteratedFDeriv ℝ 2 F z‖ := fun z => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (left_mem_segment ℝ x y))
  have h3 : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ M * ‖y - x‖ := fun z hz => by
    refine ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (h1.differentiable (by simp)) u) (fun u hu => by rw [h2]; exact hM u hu)
      (left_mem_segment ℝ x y) hz).trans ?_
    gcongr
    obtain ⟨t, ht, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h4 := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => (hF.differentiable (by simp)) u) h3 (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at h4
  linarith [h4, sq ‖y - x‖]

/-- The determinant on `Pos d` in terms of the matrix. -/
theorem det_eq (B : Pos d →L[ℝ] Pos d) :
    B.det = Matrix.det (Matrix.of fun i j => (B (eb j)) i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  congr 1

theorem contDiff_det : ContDiff ℝ ∞ fun B : Pos d →L[ℝ] Pos d => (1 - B).det := by
  have h1 : (fun B : Pos d →L[ℝ] Pos d => (1 - B).det) = fun B => ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℝ) * ∏ i, ((1 - B) (eb i)) (σ i) := by
    funext B
    rw [det_eq, Matrix.det_apply']
    simp
  rw [h1]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  have h2 : ContDiff ℝ ∞ fun B : Pos d →L[ℝ] Pos d => (1 - B) (eb i) :=
    (contDiff_const.sub contDiff_id).clm_apply contDiff_const
  exact (contDiff_piLp_apply (p := 2)).comp h2

/-- `det(1 - tB) = 1 - t tr B + O(t²)`. -/
theorem fderiv_det_zero (B : Pos d →L[ℝ] Pos d) :
    fderiv ℝ (fun B : Pos d →L[ℝ] Pos d => (1 - B).det) 0 B = -∑ i, (B (eb i)) i := by
  have h1 : HasDerivAt (fun t : ℝ => t • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
  have h2 := (((contDiff_det (d := d)).differentiable (by simp)) ((0 : ℝ) • B)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) h1
  rw [show (0 : ℝ) • B = 0 from zero_smul ℝ B] at h2
  set M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (B (eb j)) i with hM
  have h3 : (fun B : Pos d →L[ℝ] Pos d => (1 - B).det) ∘ (fun t : ℝ => t • B) = fun t : ℝ =>
      1 + M.trace * (-t) + (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
        M.map Polynomial.C)).divX.divX.eval (-t) * (-t) ^ 2 := by
    funext t
    rw [← Matrix.det_one_add_smul, Function.comp_apply, det_eq]
    congr 1
    ext i j
    simp [hM, Matrix.one_apply, eb, sub_eq_add_neg]
  rw [h3] at h2
  set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have h4 : HasDerivAt (fun t : ℝ => 1 + M.trace * (-t) + P.eval (-t) * (-t) ^ 2) (-M.trace) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h6 : HasDerivAt (fun t : ℝ => P.eval (-t)) (P.derivative.eval (-0) * -1) 0 :=
      (P.hasDerivAt (-0)).comp (0 : ℝ) h5
    refine (((h5.const_mul M.trace).const_add 1).add (h6.mul (h5.pow 2))).congr_deriv ?_
    simp
  rw [h2.unique h4, Matrix.trace]
  rfl

/-- `det(1 - B) = 1 - tr B + O(|B|²)`. -/
theorem exists_det_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Pos d →L[ℝ] Pos d, ‖B‖ ≤ 1 →
    |(1 - B).det - 1 + ∑ i, (B (eb i)) i| ≤ C * ‖B‖ ^ 2 := by
  have hF := contDiff_det (d := d)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos d →L[ℝ] Pos d) 1).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := 2) (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun B hB => ?_⟩
  have h1 := taylor2 (hF.of_le (by simp)) 0 B (M := max C 0) fun z hz =>
    (hC z ((convex_closedBall _ _).segment_subset (by simp) (by simpa using hB) hz)).trans
      (le_max_left _ _)
  have h2 : (1 : Pos d →L[ℝ] Pos d).det = 1 := by
    rw [ContinuousLinearMap.det]; exact LinearMap.det_id
  simp only [sub_zero, fderiv_det_zero, h2, sub_neg_eq_add] at h1
  exact h1

/-- `|tr B| ≤ d |B|`. -/
theorem abs_trace_le (B : Pos d →L[ℝ] Pos d) : |∑ i, (B (eb i)) i| ≤ d * ‖B‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => ‖B‖) fun i _ => ?_).trans (by simp))
  have h1 : |(B (eb i)) i| ≤ ‖B (eb i)‖ := by simpa using PiLp.norm_apply_le (B (eb i)) i
  exact h1.trans ((B.le_opNorm _).trans (by simp))

/-- `div(fw) = ∇f·w + f div w`. -/
theorem div_mul {f : Pos d → ℝ} {w : Pos d → Pos d} (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w)
    (x : Pos d) : ∑ i, pd i (fun y => f y * w y i) x =
      fderiv ℝ f x (w x) + f x * ∑ i, (fderiv ℝ w x (eb i)) i := by
  have h1 : ∀ i, pd i (fun y => f y * w y i) x =
      f x * (fderiv ℝ w x (eb i)) i + w x i * fderiv ℝ f x (eb i) := fun i => by
    have h2 : HasFDerivAt (fun y => w y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ w x))
        x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          ((hw.differentiable (by simp)) x).hasFDerivAt
    have h3 : HasFDerivAt (fun y => f y * w y i) _ x :=
      ((hf.differentiable (by simp)) x).hasFDerivAt.mul h2
    rw [pd, h3.fderiv]
    simp
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
  congr 1
  have h3 : w x = ∑ i, w x i • eb i := by
    ext j; simp [Finset.sum_apply, Pi.single_apply, eb]
  conv_rhs => rw [h3, map_sum]
  simp

/-- `div w = tr Dw`. -/
theorem div_eq {w : Pos d → Pos d} (hw : ContDiff ℝ 1 w) (x : Pos d) :
    ∑ i, pd i (fun y => w y i) x = ∑ i, (fderiv ℝ w x (eb i)) i := by
  have h1 := div_mul (f := fun _ => 1) contDiff_const hw x
  simpa using h1

/-- **The remainder `Q_w`** of Lemma 17:
`|f(x-w) det(1-Dw) - f + div(fw)| ≤ C K f (|Dw|² + s⁻²|w|²)`. -/
theorem exists_Q_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Pos d → ℝ) (w : Pos d → Pos d) (x : Pos d)
    (K s : ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 w → 1 ≤ K → 0 < s → 0 < f x →
    ‖fderiv ℝ f x‖ ≤ K * f x / s →
    (∀ z ∈ segment ℝ x (x - w x), ‖iteratedFDeriv ℝ 2 f z‖ ≤ K * f x / s ^ 2) →
    ‖w x‖ ≤ s → ‖fderiv ℝ w x‖ ≤ 1 →
    |f (x - w x) * (1 - fderiv ℝ w x).det - f x + ∑ i, pd i (fun y => f y * w y i) x| ≤
      C * K * (f x * (‖fderiv ℝ w x‖ ^ 2 + s⁻¹ ^ 2 * ‖w x‖ ^ 2)) := by
  obtain ⟨C, hC, hdet⟩ := exists_det_bound d
  refine ⟨3 * C + 2 * d + 1, by positivity, fun f w x K s hf hw hK hs hfx h1 h2 h3 h4 => ?_⟩
  rw [div_mul (hf.of_le (by norm_num)) hw]
  have t1 := hdet _ h4
  have t2 := abs_trace_le (fderiv ℝ w x)
  have t3 := taylor2 hf x (x - w x) h2
  rw [show x - w x - x = -w x by abel, map_neg, norm_neg, sub_neg_eq_add] at t3
  set u : ℝ := s⁻¹ * ‖w x‖ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, inv_mul_le_iff₀ hs]; linarith
  have t4 : |fderiv ℝ f x (w x)| ≤ K * f x * u := by
    refine ((fderiv ℝ f x).le_opNorm (w x)).trans ?_
    calc ‖fderiv ℝ f x‖ * ‖w x‖ ≤ K * f x / s * ‖w x‖ := by gcongr
      _ = _ := by rw [hu]; ring
  have t5 : K * f x / s ^ 2 * ‖w x‖ ^ 2 = K * f x * u ^ 2 := by rw [hu]; field_simp
  rw [t5] at t3
  rw [← mul_pow, ← hu]
  set b := ‖fderiv ℝ w x‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  set T := ∑ i, (fderiv ℝ w x (eb i)) i with hT
  set D := (1 - fderiv ℝ w x).det with hD
  set a := f (x - w x) - f x + fderiv ℝ f x (w x) with ha
  set g := fderiv ℝ f x (w x) with hg
  have e : f (x - w x) * D - f x + (g + f x * T) =
      a * (1 + (D - 1 + T) - T) + f x * (D - 1 + T) - g * (D - 1 + T) + g * T := by rw [ha]; ring
  rw [e]
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hKf : 0 < K * f x := by positivity
  have hKf1 : f x ≤ K * f x := by nlinarith
  have s1 : |1 + (D - 1 + T) - T| ≤ 1 + C + d := by
    calc |1 + (D - 1 + T) - T| ≤ |1 + (D - 1 + T)| + |T| := abs_sub _ _
      _ ≤ |1| + |D - 1 + T| + |T| := by gcongr; exact abs_add_le _ _
      _ ≤ 1 + C * b ^ 2 + d * b := by rw [abs_one]; gcongr
      _ ≤ 1 + C * 1 + d * 1 := by gcongr
      _ = _ := by ring
  calc _ ≤ |a| * |1 + (D - 1 + T) - T| + f x * |D - 1 + T| + |g| * |D - 1 + T| + |g| * |T| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul g T]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul g]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hfx]
    _ ≤ K * f x * u ^ 2 * (1 + C + d) + K * f x * (C * b ^ 2) + K * f x * 1 * (C * b ^ 2) +
        K * f x * u * (d * b) := by
        gcongr
        exact t4.trans (by gcongr)
    _ = K * f x * ((1 + C + d) * u ^ 2 + 2 * C * b ^ 2 + d * (u * b)) := by ring
    _ ≤ K * f x * ((1 + C + d) * u ^ 2 + 2 * C * b ^ 2 + d * (u ^ 2 + b ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (u - b), sq_nonneg (u + b)]
    _ ≤ K * f x * ((3 * C + 2 * d + 1) * u ^ 2 + (3 * C + 2 * d + 1) * b ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hKf.le
        nlinarith [sq_nonneg u, sq_nonneg b, mul_nonneg hC (sq_nonneg u),
          mul_nonneg hC (sq_nonneg b),
          mul_nonneg hd0 (sq_nonneg u), mul_nonneg hd0 (sq_nonneg b)]
    _ = _ := by ring

/-! ## Integrals over the cell -/

theorem isBounded_tcell (d : ℕ) (ℓ : ℝ) : Bornology.IsBounded (tcell d ℓ) :=
  Loc.isBounded_geomCell ℓ

theorem intT {ℓ : ℝ} {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (tcell d ℓ) :=
  Op.Cell.integrableOn_of_isBounded hF (isBounded_tcell d ℓ)

theorem mono_cell {ℓ : ℝ} {F G : Pos d → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, F x ≤ G x) : ∫ x in tcell d ℓ, F x ≤ ∫ x in tcell d ℓ, G x :=
  setIntegral_mono (intT hF) (intT hG) h

/-- **The inequality of Cauchy and Schwarz** on the cell. -/
theorem cs {ℓ : ℝ} {F G : Pos d → ℝ} (hF : Continuous F) (hG : Continuous G) :
    ∫ x in tcell d ℓ, |F x * G x| ≤
      √(∫ x in tcell d ℓ, F x ^ 2) * √(∫ x in tcell d ℓ, G x ^ 2) := by
  have hm : ∀ {F : Pos d → ℝ}, Continuous F →
      MemLp F (ENNReal.ofReal 2) (volume.restrict (tcell d ℓ)) := fun {F} hF => by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 (intT (hF.pow 2))
  have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (tcell d ℓ))
    Real.HolderConjugate.two_two (hm hF) (hm hG)
  simpa [abs_mul, Real.sqrt_eq_rpow] using h1

theorem per_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : ℝ} {f : Pos d → E}
    (hf : Geom.Invariant f (.periodic ℓ)) : Geom.Invariant (fderiv ℝ f) (.periodic ℓ) := by
  intro k x
  rw [← fderiv_comp_add_right]
  congr 1
  funext y
  exact hf k y

theorem per_pd {ℓ : ℝ} {f : Pos d → ℝ} (hf : Geom.Invariant f (.periodic ℓ)) (i : Fin d) :
    Geom.Invariant (pd i f) (.periodic ℓ) := fun k x => by
  rw [pd, per_fderiv hf k x, pd]

theorem per_lapl {ℓ : ℝ} {f : Pos d → ℝ} (hf : Geom.Invariant f (.periodic ℓ)) :
    Geom.Invariant (lapl f) (.periodic ℓ) := fun k x => by
  simp only [lapl, per_pd (per_pd hf _) _ k x]

/-- `∫ div(fw) = 0` over the cell. -/
theorem integral_div {ℓ : ℝ} (hℓ : 0 < ℓ) {f : Pos d → ℝ} {w : Pos d → Pos d}
    (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w) (hfp : Geom.Invariant f (.periodic ℓ))
    (hwp : Geom.Invariant w (.periodic ℓ)) :
    ∫ x in tcell d ℓ, ∑ i, pd i (fun y => f y * w y i) x = 0 := by
  have hc : ∀ i, ContDiff ℝ 1 fun y => f y * w y i := fun i =>
    hf.mul ((contDiff_piLp_apply (p := 2)).comp hw)
  simp only [pd]
  rw [integral_finsetSum _ fun i _ => intT
    (((hc i).continuous_fderiv (by simp)).clm_apply continuous_const)]
  exact Finset.sum_eq_zero fun i _ => Op.Cell.integral_fderiv_eq_zero
    (isTiling_statementCell (d := d) hℓ) (isBounded_tcell d ℓ)
    (fun a x => by
      have h1 : f (x + latt ℓ a) = f x := hfp a x
      have h2 : w (x + latt ℓ a) = w x := hwp a x
      rw [h1, h2]) (hc i) (eb i)

theorem cont_div {f : Pos d → ℝ} {w : Pos d → Pos d} (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w) :
    Continuous fun x => ∑ i, pd i (fun y => f y * w y i) x :=
  continuous_finsetSum _ fun i _ => ((hf.mul ((contDiff_piLp_apply (p := 2)).comp hw)
    ).continuous_fderiv (by simp)).clm_apply continuous_const

/-- `∫ f ∇U·w = -∫ U div(fw)`. -/
theorem integral_ibp {ℓ : ℝ} (hℓ : 0 < ℓ) {f U : Pos d → ℝ} {w : Pos d → Pos d}
    (hf : ContDiff ℝ 1 f) (hU : ContDiff ℝ 1 U) (hw : ContDiff ℝ 1 w)
    (hfp : Geom.Invariant f (.periodic ℓ)) (hUp : Geom.Invariant U (.periodic ℓ))
    (hwp : Geom.Invariant w (.periodic ℓ)) :
    ∫ x in tcell d ℓ, f x * fderiv ℝ U x (w x) =
      -∫ x in tcell d ℓ, U x * ∑ i, pd i (fun y => f y * w y i) x := by
  have hUf : ContDiff ℝ 1 fun y => U y * f y := hU.mul hf
  have h1 := integral_div hℓ hUf hw (fun k x => by simp only [hUp k x, hfp k x]) hwp
  have h2 : ∀ x, ∑ i, pd i (fun y => U y * f y * w y i) x =
      f x * fderiv ℝ U x (w x) + U x * ∑ i, pd i (fun y => f y * w y i) x := fun x => by
    have h3 : HasFDerivAt (fun y => U y * f y) _ x :=
      ((hU.differentiable (by simp)) x).hasFDerivAt.mul
        ((hf.differentiable (by simp)) x).hasFDerivAt
    rw [div_mul hUf hw, div_mul hf hw, h3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have c1 : Continuous fun x => f x * fderiv ℝ U x (w x) :=
    hf.continuous.mul ((hU.continuous_fderiv (by simp)).clm_apply hw.continuous)
  have c2 : Continuous fun x => U x * ∑ i, pd i (fun y => f y * w y i) x :=
    hU.continuous.mul (cont_div hf hw)
  simp_rw [h2] at h1
  rw [integral_add (intT c1) (intT c2)] at h1
  linarith

/-- The Laplacian in coordinates. -/
theorem laplacian_eq {u : Pos d → ℂ} (hu : ContDiff ℝ ∞ u) (x : Pos d) :
    Δ u x = ∑ a, fderiv ℝ (fun y => fderiv ℝ u y (eb a)) x (eb a) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply
    (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x)
    (differentiableAt_const _)]
  simp [eb]

/-- `h² ∫ |∇u|² = ∫ (U + E) |u|²` for an eigenfunction. -/
theorem integral_grad_sq {ℓ h : ℝ} (hℓ : 0 < ℓ) {U : Pos d → ℝ} (hU : Continuous U)
    {u : Pos d → ℂ} {E : ℝ} (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (he : ∀ x, -(h ^ 2 : ℂ) * Δ u x - U x * u x = E * u x) :
    h ^ 2 * ∫ x in tcell d ℓ, ∑ a, ‖fderiv ℝ u x (eb a)‖ ^ 2 =
      ∫ x in tcell d ℓ, (U x + E) * ‖u x‖ ^ 2 := by
  have hD : ∀ a, ContDiff ℝ ∞ fun y => fderiv ℝ u y (eb a) := fun a =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hF : ∀ a : Fin d, ContDiff ℝ 1 fun y => ⟪u y, fderiv ℝ u y (eb a)⟫_ℝ := fun a =>
    (hu.inner ℝ (hD a)).of_le (by simp)
  have h1 : ∀ a x, fderiv ℝ (fun y => ⟪u y, fderiv ℝ u y (eb a)⟫_ℝ) x (eb a) =
      ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (eb a)) x (eb a)⟫_ℝ +
        ‖fderiv ℝ u x (eb a)‖ ^ 2 := fun a x => by
    rw [fderiv_inner_apply ℝ ((hu.differentiable (by simp)) x)
      (((hD a).differentiable (by simp)) x), real_inner_self_eq_norm_sq]
  have h2 : ∫ x in tcell d ℓ, ∑ a, (⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (eb a)) x (eb a)⟫_ℝ +
      ‖fderiv ℝ u x (eb a)‖ ^ 2) = 0 := by
    simp_rw [← h1]
    rw [integral_finsetSum _ fun a _ => intT
      (((hF a).continuous_fderiv (by simp)).clm_apply continuous_const)]
    exact Finset.sum_eq_zero fun a _ => Op.Cell.integral_fderiv_eq_zero
      (isTiling_statementCell (d := d) hℓ) (isBounded_tcell d ℓ)
      (fun b x => by
        have h1 : u (x + latt ℓ b) = u x := hup b x
        have h2 : fderiv ℝ u (x + latt ℓ b) = fderiv ℝ u x := per_fderiv hup b x
        rw [h1, h2]) (hF a) (eb a)
  have h3 : ∀ x, h ^ 2 * ∑ a, (⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (eb a)) x (eb a)⟫_ℝ +
      ‖fderiv ℝ u x (eb a)‖ ^ 2) =
      h ^ 2 * (∑ a, ‖fderiv ℝ u x (eb a)‖ ^ 2) - (U x + E) * ‖u x‖ ^ 2 := fun x => by
    rw [Finset.sum_add_distrib, ← inner_sum, ← laplacian_eq hu]
    have h4 : ((h ^ 2 : ℝ) : ℂ) * Δ u x = ((-(U x + E) : ℝ) : ℂ) * u x := by
      push_cast
      linear_combination -(he x)
    have h5 : h ^ 2 * ⟪u x, Δ u x⟫_ℝ = -(U x + E) * ‖u x‖ ^ 2 := by
      rw [← real_inner_smul_right, ← real_inner_self_eq_norm_sq, ← real_inner_smul_right]
      exact congrArg (fun z => ⟪u x, z⟫_ℝ) (by simpa only [Complex.real_smul] using h4)
    linear_combination h5
  have hc1 : Continuous fun x => ∑ a, ‖fderiv ℝ u x (eb a)‖ ^ 2 :=
    continuous_finsetSum _ fun a _ => (hD a).continuous.norm.pow 2
  have hc2 : Continuous fun x => (U x + E) * ‖u x‖ ^ 2 :=
    (hU.add continuous_const).mul (hu.continuous.norm.pow 2)
  have h4 := congrArg (h ^ 2 * ·) h2
  simp only [mul_zero] at h4
  rw [← integral_const_mul] at h4
  simp_rw [h3] at h4
  rw [integral_sub (intT (hc1.const_mul _)) (intT hc2), integral_const_mul] at h4
  linarith

theorem cont_kinD {h : ℝ} {n : ℕ} {u : Fin n → Pos d → ℂ} (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    Continuous (kinD h u) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun _ _ =>
    ((((hu i).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2))

/-- **The kinetic energy of eigenfunctions**: `∫ h^{d+2} ∑|∇u_i|² = h^d ∑ E_i + ∫ U g`. -/
theorem integral_kinD {ℓ h : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {U g : Pos d → ℝ} (hU : Continuous U)
    {u : Fin n → Pos d → ℂ} {E : Fin n → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hup : ∀ i, Geom.Invariant (u i) (.periodic ℓ))
    (h1 : ∀ i, ∫ x in tcell d ℓ, ‖u i x‖ ^ 2 = 1)
    (he : ∀ i x, -(h ^ 2 : ℂ) * Δ (u i) x - U x * u i x = E i * u i x)
    (hg : ∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) :
    ∫ x in tcell d ℓ, kinD h u x = h ^ d * ∑ i, E i + ∫ x in tcell d ℓ, U x * g x := by
  have c1 : ∀ i, Continuous fun x => ∑ a, ‖fderiv ℝ (u i) x (eb a)‖ ^ 2 := fun i =>
    continuous_finsetSum _ fun _ _ =>
      (((hu i).continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  have c2 : ∀ i, Continuous fun x => U x * ‖u i x‖ ^ 2 := fun i =>
    hU.mul ((hu i).continuous.norm.pow 2)
  have c3 : ∀ i, Continuous fun x => E i * ‖u i x‖ ^ 2 := fun i =>
    continuous_const.mul ((hu i).continuous.norm.pow 2)
  have h2 : ∀ i, h ^ 2 * ∫ x in tcell d ℓ, ∑ a, ‖fderiv ℝ (u i) x (eb a)‖ ^ 2 =
      (∫ x in tcell d ℓ, U x * ‖u i x‖ ^ 2) + E i := fun i => by
    rw [integral_grad_sq hℓ hU (hu i) (hup i) (he i)]
    simp_rw [add_mul]
    rw [integral_add (intT (c2 i)) (intT (c3 i)),
      integral_const_mul, h1, mul_one]
  simp only [kinD]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => intT (c1 i), pow_add, mul_assoc,
    Finset.mul_sum, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, mul_add, add_comm]
  congr 1
  rw [← integral_finsetSum _ fun i _ => intT (c2 i), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← hg x, ← Finset.mul_sum]
  ring

/-! ## The energy -/

/-- `|Δf| ≤ d |D²f|`. -/
theorem abs_lapl_le {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Pos d) :
    |lapl f x| ≤ d * ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => ‖iteratedFDeriv ℝ 2 f x‖) fun i _ => ?_).trans (by simp))
  have h1 : pd i (pd i f) x = iteratedFDeriv ℝ 2 f x ![eb i, eb i] := by
    rw [iteratedFDeriv_two_apply, pd]
    change fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i) = _
    rw [fderiv_clm_apply (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x)
      (differentiableAt_const _)]
    simp
  rw [h1, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (by simp [Fin.prod_univ_two, eb])

set_option maxHeartbeats 800000 in
/-- **Lemma 17 with weights as hypotheses.** `s` is the local length, `W` the size of the potential,
`κ` the local Planck constant.  All terms of first order in `w` have cancelled, except those with
second derivatives of the densities. -/
theorem exists_energy_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h ℓ K : ℝ) (n : ℕ) (f g U s W κ : Pos d → ℝ) (u : Fin n → Pos d → ℂ)
    (E : Fin n → ℝ) (w φ' : Pos d → Pos d), 0 < h → 0 < ℓ → 1 ≤ K →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ U → Continuous s → Continuous W →
    Continuous κ → (∀ x, 0 < f x ∧ 0 < g x) → (∀ x, 0 < s x ∧ 0 < W x ∧ 0 ≤ κ x) →
    Geom.Invariant f (.periodic ℓ) → Geom.Invariant g (.periodic ℓ) →
    Geom.Invariant U (.periodic ℓ) → (∀ i, ContDiff ℝ ∞ (u i)) →
    (∀ i, Geom.Invariant (u i) (.periodic ℓ)) →
    (∀ i, ∫ x in tcell d ℓ, ‖u i x‖ ^ 2 = 1) →
    (∀ i x, -(h ^ 2 : ℂ) * Δ (u i) x - U x * u i x = E i * u i x) →
    (∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) → TMap ℓ w φ' →
    (∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = g y) → (∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4) →
    -- the weights
    (∀ x, ‖w x‖ ≤ s x) → (∀ x, ‖fderiv ℝ f x‖ ≤ K * f x / s x) →
    (∀ x, ∀ z ∈ segment ℝ x (x - w x), ‖iteratedFDeriv ℝ 2 f z‖ ≤ K * f x / s x ^ 2) →
    (∀ x, |U x| ≤ K * W x ∧ ‖fderiv ℝ U x‖ ≤ K * W x / s x) →
    (∀ x, kinD h u x ≤ K * (f x * W x)) →
    (∀ x, |h ^ 2 * lapl g x| ≤ K * (h ^ 2 * (f x * (s x)⁻¹ ^ 2) + f x * W x * κ x)) →
    ETT h ℓ n (vT f g φ' u) ≤ h ^ d * ∑ i, E i + (∫ x in tcell d ℓ, U x * f x) +
      C * K ^ 2 * ((∫ x in tcell d ℓ, f x * W x * (‖fderiv ℝ w x‖ ^ 2 + (s x)⁻¹ ^ 2 * ‖w x‖ ^ 2)) +
        (∫ x in tcell d ℓ, (g x - f x) ^ 2 * W x / f x) +
        (∫ x in tcell d ℓ, |f x * W x * κ x * ‖fderiv ℝ w x‖|) +
        h ^ 2 * ∫ x in tcell d ℓ, |f x * (s x)⁻¹ ^ 2 * ‖fderiv ℝ w x‖|) := by
  obtain ⟨C₁, hC₁, H1⟩ := exists_Q_bound d
  obtain ⟨C₂, hC₂, H2⟩ := transport_energy d
  refine ⟨C₁ + 1 + d + C₂ + C₂ * d, by positivity, ?_⟩
  intro h ℓ K n f g U s W κ u E w φ' hh hℓ hK hf hg hU cs' cW cκ hpos hw0 hfp hgp hUp hu hup hn he
    hgu hT hdet hw1 hws k1 k2 k3 k4 k5
  have hww : ContDiff ℝ ∞ w := hT.smooth
  have hw' : ContDiff ℝ 1 w := hww.of_le (by simp)
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hU' : ContDiff ℝ 1 U := hU.of_le (by simp)
  have hE := H2 h ℓ n f g U u E w φ' hh hℓ hf hg hU hpos hfp hgp hUp hu hup he hgu hT hdet hw1
  have hkin := integral_kinD hℓ hU.continuous hu hup hn he hgu
  have hibp := integral_ibp hℓ hf' hU' hw' hfp hUp hT.per
  -- continuity
  have cf := hf.continuous
  have cg := hg.continuous
  have cU := hU.continuous
  have cw := hww.continuous
  have cDw : Continuous fun x => ‖fderiv ℝ w x‖ := (hww.continuous_fderiv (by simp)).norm
  have cs1 : Continuous fun x => (s x)⁻¹ := cs'.inv₀ fun x => (hw0 x).1.ne'
  have cdU : Continuous fun x => fderiv ℝ U x (w x) :=
    (hU'.continuous_fderiv (by simp)).clm_apply cw
  have clg : Continuous (lapl g) := Op.Cell.continuous_lapl hg
  have clf : Continuous fun x => |lapl f (x - w x)| :=
    ((Op.Cell.continuous_lapl hf).comp (continuous_id.sub cw)).abs
  have ck : Continuous (kinD h u) := cont_kinD hu
  have cdiv : Continuous fun x => ∑ i, pd i (fun y => w y i) x := by
    have := cont_div (f := fun _ => 1) contDiff_const hw'
    simpa using this
  have cdf : Continuous fun x => ∑ i, pd i (fun y => f y * w y i) x := cont_div hf' hw'
  have cfi : Continuous fun x => (g x - f x) ^ 2 * W x / f x :=
    (((cg.sub cf).pow 2).mul cW).div cf fun x => (hpos x).1.ne'
  -- the terms of the right side
  set A1 : Pos d → ℝ := fun x => f x * W x * (‖fderiv ℝ w x‖ ^ 2 + (s x)⁻¹ ^ 2 * ‖w x‖ ^ 2) with hA1
  set A2 : Pos d → ℝ := fun x => (g x - f x) ^ 2 * W x / f x with hA2
  set A3 : Pos d → ℝ := fun x => |f x * W x * κ x * ‖fderiv ℝ w x‖| with hA3
  set A4 : Pos d → ℝ := fun x => |f x * (s x)⁻¹ ^ 2 * ‖fderiv ℝ w x‖| with hA4
  have cA1 : Continuous A1 := by fun_prop
  have cA3 : Continuous A3 := by fun_prop
  have cA4 : Continuous A4 := by fun_prop
  set T1 : Pos d → ℝ := fun x => U x * g x with hT1
  set T2 : Pos d → ℝ := fun x => U x * f x with hT2
  set T3 : Pos d → ℝ := fun x => U x * ∑ i, pd i (fun y => f y * w y i) x with hT3
  set T4 : Pos d → ℝ := fun x => (g x - f x) * fderiv ℝ U x (w x) with hT4
  set T5 : Pos d → ℝ := fun x => lapl g x * ∑ i, pd i (fun y => w y i) x with hT5
  set T6 : Pos d → ℝ := fun x => kinD h u x * ‖fderiv ℝ w x‖ ^ 2 with hT6
  set T7 : Pos d → ℝ := fun x => |lapl f (x - w x)| * ‖fderiv ℝ w x‖ with hT7
  have cT1 : Continuous T1 := cU.mul cg
  have cT2 : Continuous T2 := cU.mul cf
  have cT3 : Continuous T3 := cU.mul cdf
  have cT4 : Continuous T4 := (cg.sub cf).mul cdU
  have cT5 : Continuous T5 := clg.mul cdiv
  have cT6 : Continuous T6 := ck.mul (cDw.pow 2)
  have cT7 : Continuous T7 := clf.mul cDw
  have cT8 : Continuous fun x => f x * fderiv ℝ U x (w x) := cf.mul cdU
  -- the bound of the integrand
  have key : ∀ x, T1 x - T2 x + T3 x - T4 x + h ^ 2 / 2 * T5 x + C₂ * T6 x + C₂ * h ^ 2 * T7 x ≤
      (C₁ + 1 + d + C₂ + C₂ * d) * K ^ 2 * (A1 x + A2 x + A3 x + h ^ 2 * A4 x) := fun x => by
    obtain ⟨fx, -⟩ := hpos x
    obtain ⟨sx, Wx, κx⟩ := hw0 x
    have hd0 : (0 : ℝ) ≤ d := by positivity
    set b := ‖fderiv ℝ w x‖ with hb
    have hb0 : 0 ≤ b := norm_nonneg _
    set v := (s x)⁻¹ * ‖w x‖ with hv
    have hv0 : 0 ≤ v := by positivity
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have fW : 0 < f x * W x := by positivity
    have e1 : A1 x = f x * W x * (b ^ 2 + v ^ 2) := by simp only [hA1, hv, mul_pow, ← hb]
    have e3 : A3 x = f x * W x * κ x * b := by
      simp only [hA3, ← hb]; exact abs_of_nonneg (by positivity)
    have e4 : A4 x = f x * (s x)⁻¹ ^ 2 * b := by
      simp only [hA4, ← hb]; exact abs_of_nonneg (by positivity)
    have n2 : 0 ≤ A2 x := by simp only [hA2]; positivity
    -- the term with `Q_w`
    have b1 : T1 x - T2 x + T3 x ≤ C₁ * K ^ 2 * A1 x := by
      have q1 := H1 f w x K (s x) (hf.of_le (by simp)) hw' hK sx fx (k1 x) (k2 x) (hws x)
        ((hw1 x).trans (by norm_num))
      rw [hdet x, ← hb, ← mul_pow, ← hv] at q1
      calc T1 x - T2 x + T3 x = U x * (g x - f x + ∑ i, pd i (fun y => f y * w y i) x) := by
            simp only [hT1, hT2, hT3]; ring
        _ ≤ |U x| * |g x - f x + ∑ i, pd i (fun y => f y * w y i) x| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (K * W x) * (C₁ * K * (f x * (b ^ 2 + v ^ 2))) :=
            mul_le_mul (k3 x).1 q1 (abs_nonneg _) (by positivity)
        _ = _ := by rw [e1]; ring
    have b2 : -T4 x ≤ K ^ 2 * A1 x + K ^ 2 * A2 x := by
      have q1 : |fderiv ℝ U x (w x)| ≤ K * W x * v := by
        refine ((fderiv ℝ U x).le_opNorm (w x)).trans ?_
        calc ‖fderiv ℝ U x‖ * ‖w x‖ ≤ K * W x / s x * ‖w x‖ := by gcongr; exact (k3 x).2
          _ = _ := by rw [hv]; ring
      have q2 : A2 x = f x * W x * ((g x - f x) / f x) ^ 2 := by simp only [hA2]; field_simp
      calc -T4 x ≤ |g x - f x| * |fderiv ℝ U x (w x)| := by
            rw [← abs_mul]; exact neg_le_abs _
        _ ≤ |g x - f x| * (K * W x * v) := by gcongr
        _ = K * (f x * W x * (|(g x - f x) / f x| * v)) := by
            rw [abs_div, abs_of_pos fx]; field_simp
        _ ≤ K ^ 2 * (f x * W x * (((g x - f x) / f x) ^ 2 + (b ^ 2 + v ^ 2))) := by
            gcongr
            rw [← sq_abs ((g x - f x) / f x)]
            nlinarith [sq_nonneg (|(g x - f x) / f x| - v), sq_nonneg (|(g x - f x) / f x| + v),
              sq_nonneg b]
        _ = _ := by rw [e1, q2]; ring
    have b3 : h ^ 2 / 2 * T5 x ≤ d * K ^ 2 * A3 x + d * K ^ 2 * (h ^ 2 * A4 x) := by
      have q1 : |∑ i, pd i (fun y => w y i) x| ≤ d * b := by
        rw [div_eq hw']; exact abs_trace_le _
      have q2 : 0 ≤ h ^ 2 * (f x * (s x)⁻¹ ^ 2) + f x * W x * κ x := by positivity
      calc h ^ 2 / 2 * T5 x = 1 / 2 * (h ^ 2 * lapl g x * ∑ i, pd i (fun y => w y i) x) := by
            simp only [hT5]; ring
        _ ≤ 1 / 2 * (|h ^ 2 * lapl g x| * |∑ i, pd i (fun y => w y i) x|) := by
            rw [← abs_mul]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        _ ≤ 1 / 2 * (K * (h ^ 2 * (f x * (s x)⁻¹ ^ 2) + f x * W x * κ x) * (d * b)) := by
            gcongr; exact k5 x
        _ ≤ 1 * (K ^ 2 * (h ^ 2 * (f x * (s x)⁻¹ ^ 2) + f x * W x * κ x) * (d * b)) := by
            gcongr; norm_num
        _ = _ := by rw [e3, e4]; ring
    have b4 : C₂ * T6 x ≤ C₂ * K ^ 2 * A1 x := by
      calc C₂ * T6 x ≤ C₂ * (K ^ 2 * (f x * W x) * (b ^ 2 + v ^ 2)) := by
            simp only [hT6, ← hb]
            have q1 : kinD h u x ≤ K ^ 2 * (f x * W x) := (k4 x).trans (by gcongr)
            have q2 : b ^ 2 ≤ b ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
            gcongr
        _ = _ := by rw [e1]; ring
    have b5 : C₂ * h ^ 2 * T7 x ≤ C₂ * d * K ^ 2 * (h ^ 2 * A4 x) := by
      have q1 : |lapl f (x - w x)| ≤ d * (K ^ 2 * f x / s x ^ 2) :=
        (abs_lapl_le hf _).trans (by
          gcongr
          refine (k2 x _ (right_mem_segment ℝ x (x - w x))).trans ?_
          gcongr)
      calc C₂ * h ^ 2 * T7 x ≤ C₂ * h ^ 2 * (d * (K ^ 2 * f x / s x ^ 2) * b) := by
            simp only [hT7, ← hb]; gcongr
        _ = _ := by rw [e4]; field_simp
    have n1 : 0 ≤ A1 x := by rw [e1]; positivity
    have n3 : 0 ≤ A3 x := by rw [e3]; positivity
    have n4 : 0 ≤ h ^ 2 * A4 x := by rw [e4]; positivity
    have m : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ p * K ^ 2 * q := fun hp hq => by positivity
    linarith [b1, b2, b3, b4, b5, m hd0 n1, m hd0 n2, m zero_le_one n3, m zero_le_one n4,
      m hC₁ n2, m hC₁ n3, m hC₁ n4, m hC₂ n2, m hC₂ n3, m hC₂ n4, m (mul_nonneg hC₂ hd0) n1,
      m (mul_nonneg hC₂ hd0) n2, m (mul_nonneg hC₂ hd0) n3]
  have hint := mono_cell (ℓ := ℓ) (by fun_prop) (by fun_prop) key
  rw [integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_sub (intT (by fun_prop)) (intT (by fun_prop)),
    integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_sub (intT (by fun_prop)) (intT (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_add (intT (by fun_prop)) (intT (by fun_prop)),
    integral_add (intT (by fun_prop)) (intT (by fun_prop)), integral_const_mul] at hint
  have hs8 : ∫ x in tcell d ℓ, g x * fderiv ℝ U x (w x) =
      (∫ x in tcell d ℓ, f x * fderiv ℝ U x (w x)) + ∫ x in tcell d ℓ, T4 x := by
    rw [← integral_add (intT cT8) (intT cT4)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hT4]; ring
  rw [hs8, hibp, hkin] at hE
  linarith

end NextOrder.OneTheorem.Upper.F6

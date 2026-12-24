module

public import NextOrder.OneTheorem.Stub.E1

/-!
# Pull-back of orbitals from the torus to `ℝ^d` (Lemma 2, algebraic part)

Source: `notes/onetheorem/PROOF.md`, Section 5.2.

* `E4.isWeakGradient_of_contDiff_one`: the classical gradient of a `C¹` function is its weak
  gradient, for functions with values in any normed space;
* `E4.semiTDet_le_of_orbitals`: `n` orthonormal `C¹` functions with the density `h^{-d}ρ` and an
  integrable bound for their energy density give a bound for `T_{S,h}(ρ)`;
* `E4.orb`: the functions `(ρ/f(F))^{1/2} v_i(F)`; `E4.integral_orb`, `E4.dens_orb`: they are
  orthonormal and have the density `h^{-d}ρ`.  That `F` is injective is not used;
* `E4.kin_orb_le`: the bound of their energy density that follows from (5.7).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.OneTheorem.Upper.E4

variable {d n : ℕ}

/-! ## Weak gradients of `C¹` functions -/

/-- The classical gradient of a `C¹` function in `H¹` is its weak gradient. -/
theorem isWeakGradient_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pos d → E} (hf : ContDiff ℝ 1 f) (h2 : MemLp f 2 volume)
    (h3 : ∀ j, MemLp (fun x => fderiv ℝ f x (eb j)) 2 volume) :
    Kinetic.IsWeakGradient f fun j x => fderiv ℝ f x (eb j) where
  memLp := h2
  memLp_grad := h3
  integral_eq j φ hφ hφc := by
    have h1 := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := eb j))
    have h2 := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := eb j))
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((h1.smul hf.continuous).integrable_of_hasCompactSupport ((hφc.fderiv_apply ℝ _).smul_right))
      ((hφ.continuous.smul h2).integrable_of_hasCompactSupport hφc.smul_right)
      ((hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hφc.smul_right)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable one_ne_zero x)

/-- `n` orthonormal `C¹` functions with the density `h^{-d}ρ` bound `T_{S,h}(ρ)`. -/
theorem semiTDet_le_of_orbitals {h : ℝ} (hh : 0 < h) {ρ : Pos d → ℝ} {ψ : Fin n → Pos d → ℂ}
    (h1 : ∀ i, ContDiff ℝ 1 (ψ i)) (h2 : ∀ i, MemLp (ψ i) 2 volume)
    (ho : ∀ i j, ∫ x, conj (ψ i x) * ψ j x = if i = j then 1 else 0)
    (hd : ∀ x, h ^ d * ∑ i, ‖ψ i x‖ ^ 2 = ρ x) {K : Pos d → ℝ} (hK : Integrable K)
    (hE : ∀ x, h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 ≤ K x) :
    semiTDet .whole h ρ ≤ ∫ x, K x := by
  have hp : 0 < h ^ (d + 2) := by positivity
  have hp' : 0 < h ^ d := by positivity
  have hc : ∀ i a, Continuous fun x => fderiv ℝ (ψ i) x (eb a) := fun i a =>
    ((h1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : ∀ i a, Integrable fun x => ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 := fun i a => by
    refine (hK.const_mul (h ^ (d + 2))⁻¹).mono' ((hc i a).norm.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
    refine (mul_le_mul_of_nonneg_left ?_ hp.le).trans (hE x)
    calc ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 ≤ ∑ a, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ a, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : ∀ i a, MemLp (fun x => fderiv ℝ (ψ i) x (eb a)) 2 volume := fun i a =>
    (memLp_two_iff_integrable_sq_norm (hc i a).aestronglyMeasurable).2 (i1 i a)
  -- the orbitals with values in `ℂ¹`
  set L := (Loc.coordOne.symm : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1)).toLinearIsometry with hL
  have hLn : ∀ z, ‖L z‖ = ‖z‖ := L.norm_map
  have hL0 : ∀ z, L z 0 = z := fun z => Loc.coordOne.apply_symm_apply z
  have g1 : ∀ i, Kinetic.IsWeakGradient (fun x => L (ψ i x))
      fun a x => L (fderiv ℝ (ψ i) x (eb a)) := fun i =>
    (isWeakGradient_of_contDiff_one (h1 i) (h2 i) (h3 i)).comp_isometry L
  let u : Fin n → OneBody d 1 := fun i => (g1 i).memLp.toLp
  have hu : ∀ i, (u i : Pos d → _) =ᵐ[volume] fun x => L (ψ i x) := fun i =>
    (g1 i).memLp.coeFn_toLp
  have hdet : IsDeterminant u (mult (h ^ d)⁻¹ ρ) := by
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      rw [L2.inner_def, ← ho i j]
      refine integral_congr_ae ?_
      filter_upwards [hu i, hu j] with x a1 a2
      rw [a1, a2, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, hL0, hL0, mul_comm]
    · filter_upwards [ae_all_iff.2 hu] with x a1
      simp only [a1, hLn]
      rw [mult, ← hd x, inv_mul_cancel_left₀ hp'.ne']
  have e1 : ∀ i, dirichlet (u i) =
      ENNReal.ofReal (∑ a, ∫ x, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2) := fun i => by
    rw [Kinetic.dirichlet_congr (hu i), Kinetic.dirichlet_eq (g1 i),
      ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (i1 i a) (.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← Kinetic.ofReal_norm_sq, hLn]
  have e2 : (kineticDetE .whole (mult (h ^ d)⁻¹ ρ)).toReal ≤
      ∑ i, ∑ a, ∫ x, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 := by
    have a0 : ∀ i, 0 ≤ ∑ a, ∫ x, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 := fun i =>
      Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
    refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun i _ => a0 i) ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => a0 i]
    simp only [← e1]
    exact iInf_le_of_le n (iInf₂_le u hdet)
  calc semiTDet .whole h ρ ≤ h ^ (d + 2) * ∑ i, ∑ a, ∫ x, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left e2 hp.le
    _ = ∫ x, h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (ψ i) x (eb a)‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
          i1 i a]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun a _ => i1 i a).symm
    _ ≤ _ := integral_mono ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
        i1 i a).const_mul _) hK hE

/-! ## The orbitals -/

/-- The pulled back orbital `(ρ/f(F))^{1/2} v(F)`. -/
def orb (ρ f : Pos d → ℝ) (F : Pos d → Pos d) (v : Pos d → ℂ) (x : Pos d) : ℂ :=
  ((√(ρ x / f (F x)) : ℝ) : ℂ) * v (F x)

variable {ρ f : Pos d → ℝ} {F : Pos d → Pos d}

theorem contDiff_amp (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) :
    ContDiff ℝ 1 fun x => √(ρ x / f (F x)) :=
  (hρ.div (hf.comp hF) fun _ => (hf0 _).ne').sqrt fun x => (div_pos (hρ0 x) (hf0 _)).ne'

theorem contDiff_orb (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) {v : Pos d → ℂ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (orb ρ f F v) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_amp hρ hf hF hρ0 hf0)).mul (hv.comp hF)

theorem norm_orb_sq (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) (v : Pos d → ℂ) (x : Pos d) :
    ‖orb ρ f F v x‖ ^ 2 = ρ x / f (F x) * ‖v (F x)‖ ^ 2 := by
  rw [orb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_pos (hρ0 x) (hf0 _)).le]

/-- `h^d` times the density of the orbitals is `ρ`. -/
theorem dens_orb (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) {h : ℝ} {v : Fin n → Pos d → ℂ}
    (hv : ∀ x, h ^ d * ∑ i, ‖v i x‖ ^ 2 = f x) (x : Pos d) :
    h ^ d * ∑ i, ‖orb ρ f F (v i) x‖ ^ 2 = ρ x := by
  simp only [norm_orb_sq hρ0 hf0]
  rw [← Finset.mul_sum, mul_left_comm, hv, div_mul_cancel₀ _ (hf0 _).ne']

/-- The scalar products of the orbitals are those of the functions on the torus. -/
theorem integral_orb (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) (hf : Continuous f) {ℓ : ℝ}
    (hfp : Geom.Invariant f (.periodic ℓ))
    (map : ∀ G : Pos d → ℂ, Continuous G → Geom.Invariant G (.periodic ℓ) →
      ∫ x, G (F x) * ρ x = ∫ y in tcell d ℓ, G y * f y)
    {v w : Pos d → ℂ} (hv : Continuous v) (hw : Continuous w)
    (hvp : Geom.Invariant v (.periodic ℓ)) (hwp : Geom.Invariant w (.periodic ℓ)) :
    ∫ x, conj (orb ρ f F v x) * orb ρ f F w x = ∫ y in tcell d ℓ, conj (v y) * w y := by
  have hf1 : ∀ y, (f y : ℂ) ≠ 0 := fun y => by exact_mod_cast (hf0 y).ne'
  have h1 := map (fun y => conj (v y) * w y / f y)
    (((Complex.continuous_conj.comp hv).mul hw).div (Complex.continuous_ofReal.comp hf) hf1)
    fun k y => by
      have a1 := hvp k y
      have a2 := hwp k y
      have a3 := hfp k y
      simp only [a1, a2, a3]
  have e1 : ∀ x, conj (orb ρ f F v x) * orb ρ f F w x =
      conj (v (F x)) * w (F x) / f (F x) * ρ x := fun x => by
    have h2 : ((√(ρ x / f (F x)) : ℝ) : ℂ) * ((√(ρ x / f (F x)) : ℝ) : ℂ) = ρ x / f (F x) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos (hρ0 x) (hf0 _)).le,
        Complex.ofReal_div]
    rw [orb, orb, map_mul, Complex.conj_ofReal]
    calc _ = ((√(ρ x / f (F x)) : ℝ) : ℂ) * ((√(ρ x / f (F x)) : ℝ) : ℂ) *
          (conj (v (F x)) * w (F x)) := by ring
      _ = _ := by rw [h2]; ring
  rw [integral_congr_ae (.of_forall e1), h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact div_mul_cancel₀ _ (hf1 y)

/-! ## The energy density -/

/-- `|Lu|² ≤ |u|² ∑_b |L e_b|²`. -/
theorem norm_apply_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Pos d →L[ℝ] E) (u : Pos d) : ‖L u‖ ^ 2 ≤ ‖u‖ ^ 2 * ∑ b, ‖L (eb b)‖ ^ 2 := by
  have e1 : u = ∑ b, u b • eb b := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ‖L u‖ ≤ ∑ b, |u b| * ‖L (eb b)‖ := by
    conv_lhs => rw [e1, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- **From (5.7)**, in one direction `e`: the mixed terms are `∑ Re conj(v_i) ∂v_i = h^{-d}∂f/2`. -/
theorem dir_orb_le (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) {h : ℝ} {v : Fin n → Pos d → ℂ}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (hd : ∀ x, h ^ d * ∑ i, ‖v i x‖ ^ 2 = f x) (x e : Pos d) :
    h ^ d * ∑ i, ‖fderiv ℝ (orb ρ f F (v i)) x e‖ ^ 2 ≤ (fderiv ℝ ρ x e) ^ 2 / (4 * ρ x) +
      ρ x / f (F x) * (h ^ d * ∑ i, ‖fderiv ℝ (v i) (F x) (fderiv ℝ F x e)‖ ^ 2) := by
  set b : Pos d → ℝ := fun x => √(ρ x / f (F x)) with hb
  set y := F x with hy
  set u := fderiv ℝ F x e with hu
  have hr := hρ0 x
  have hfy := hf0 y
  have hbC : ContDiff ℝ 1 b := contDiff_amp hρ hf hF hρ0 hf0
  have db : HasFDerivAt b (fderiv ℝ b x) x := (hbC.differentiable one_ne_zero x).hasFDerivAt
  have dF : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable one_ne_zero x).hasFDerivAt
  have df : HasFDerivAt f (fderiv ℝ f y) (F x) := (hf.differentiable one_ne_zero y).hasFDerivAt
  have dv : ∀ i, HasFDerivAt (v i) (fderiv ℝ (v i) y) (F x) := fun i =>
    ((hv i).differentiable one_ne_zero y).hasFDerivAt
  have hb0 : 0 < b x := Real.sqrt_pos.2 (div_pos hr hfy)
  have hb2 : ∀ x, b x ^ 2 * f (F x) = ρ x := fun x => by
    rw [hb, Real.sq_sqrt (div_pos (hρ0 x) (hf0 _)).le, div_mul_cancel₀ _ (hf0 _).ne']
  -- the derivative of the orbitals
  have e1 : ∀ i, fderiv ℝ (orb ρ f F (v i)) x e =
      fderiv ℝ b x e • v i y + b x • fderiv ℝ (v i) y u := fun i => by
    have h1 : HasFDerivAt (fun x => b x • v i (F x)) _ x := db.smul ((dv i).comp x dF)
    have h2 : orb ρ f F (v i) = fun x => b x • v i (F x) := by
      funext x; rw [orb, Complex.real_smul]
    rw [h2, h1.fderiv, add_comm]
    rfl
  -- the derivative of the density of the `v_i`
  have e2 : h ^ d * ∑ i, 2 * inner ℝ (v i y) (fderiv ℝ (v i) y u) = fderiv ℝ f y u := by
    have dv' : ∀ i, HasFDerivAt (v i) (fderiv ℝ (v i) y) y := dv
    have h1 : HasFDerivAt (fun x => h ^ d * ∑ i, ‖v i x‖ ^ 2) _ y :=
      (HasFDerivAt.fun_sum fun i _ => (dv' i).norm_sq).const_mul (h ^ d)
    have h2 : (fun x => h ^ d * ∑ i, ‖v i x‖ ^ 2) = f := funext hd
    rw [h2] at h1
    rw [h1.fderiv, smul_apply, sum_apply, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
    norm_num
  -- the derivative of `b² f(F) = ρ`
  have e3 : 2 * b x * fderiv ℝ b x e * f y + b x ^ 2 * fderiv ℝ f y u = fderiv ℝ ρ x e := by
    have h1 : HasFDerivAt (fun x => b x ^ 2 * f (F x)) _ x := (db.pow 2).mul (df.comp x dF)
    have h2 : (fun x => b x ^ 2 * f (F x)) = ρ := funext hb2
    rw [h2] at h1
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, nsmul_eq_mul]
    simp only [hy, hu]
    push_cast
    ring
  set β := fderiv ℝ b x e
  set φ := fderiv ℝ f y u
  set r := fderiv ℝ ρ x e
  set T := h ^ d * ∑ i, ‖fderiv ℝ (v i) y u‖ ^ 2 with hT
  have e4 : h ^ d * ∑ i, ‖fderiv ℝ (orb ρ f F (v i)) x e‖ ^ 2 =
      β ^ 2 * f y + β * b x * φ + b x ^ 2 * T := by
    have h1 : ∀ i, ‖fderiv ℝ (orb ρ f F (v i)) x e‖ ^ 2 = β ^ 2 * ‖v i y‖ ^ 2 +
        β * b x * (2 * inner ℝ (v i y) (fderiv ℝ (v i) y u)) +
          b x ^ 2 * ‖fderiv ℝ (v i) y u‖ ^ 2 := fun i => by
      rw [e1, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hd y, ← e2, hT]
    simp only [← Finset.mul_sum]
    ring
  have e5 : ρ x / f y = b x ^ 2 := by
    rw [← hb2 x]; exact mul_div_cancel_right₀ _ hfy.ne'
  rw [e4, e5, add_le_add_iff_right, le_div_iff₀ (by positivity)]
  have e6 : (β ^ 2 * f y + β * b x * φ) * (4 * ρ x) = r ^ 2 - (b x ^ 2 * φ) ^ 2 := by
    rw [← hb2 x, ← e3]; ring
  rw [e6]
  linarith [sq_nonneg (b x ^ 2 * φ)]

/-- **From (5.7)**: the energy density of the orbitals on `ℝ^d`. -/
theorem kin_orb_le (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hρ0 : ∀ x, 0 < ρ x) (hf0 : ∀ x, 0 < f x) {h : ℝ} (hh : 0 < h) {v : Fin n → Pos d → ℂ}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (hd : ∀ x, h ^ d * ∑ i, ‖v i x‖ ^ 2 = f x) (x : Pos d) :
    h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (orb ρ f F (v i)) x (eb a)‖ ^ 2 ≤
      d * (h ^ 2 * (‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)) + ρ x / f (F x) * ‖fderiv ℝ F x‖ ^ 2 *
        (h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (v i) (F x) (eb a)‖ ^ 2)) := by
  have hr := hρ0 x
  have hq := div_pos hr (hf0 (F x))
  have hn : ∀ a : Fin d, ‖(eb a : Pos d)‖ = 1 := fun a => by simp
  have key : ∀ a : Fin d, h ^ d * ∑ i, ‖fderiv ℝ (orb ρ f F (v i)) x (eb a)‖ ^ 2 ≤
      ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) + ρ x / f (F x) * ‖fderiv ℝ F x‖ ^ 2 *
        (h ^ d * ∑ i, ∑ a, ‖fderiv ℝ (v i) (F x) (eb a)‖ ^ 2) := fun a => by
    refine (dir_orb_le hρ hf hF hρ0 hf0 hv hd x (eb a)).trans (add_le_add ?_ ?_)
    · gcongr ?_ / _
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa [hn] using (fderiv ℝ ρ x).le_opNorm (eb a)
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hq.le
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ h ^ d)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (norm_apply_sq_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [hn] using (fderiv ℝ F x).le_opNorm (eb a)
  calc _ = h ^ 2 * ∑ a, h ^ d * ∑ i, ‖fderiv ℝ (orb ρ f F (v i)) x (eb a)‖ ^ 2 := by
        rw [Finset.sum_comm, ← Finset.mul_sum]; ring
    _ ≤ h ^ 2 * ∑ _a : Fin d, (‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) +
          ρ x / f (F x) * ‖fderiv ℝ F x‖ ^ 2 *
            (h ^ d * ∑ i, ∑ a, ‖fderiv ℝ (v i) (F x) (eb a)‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => key a) (sq_nonneg h)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end NextOrder.OneTheorem.Upper.E4

module

public import NextOrder.OneTheorem.Moser.TorusChange
public import NextOrder.Short.CellEnergy

/-!
# Orbitals after a change of variables

Package F5; `notes/onetheorem/PROOF.md`, (5.7) and (10.2).  The functions `u_1..u_n` are smooth and
periodic with `h^d ∑ |u_i|² = g > 0`; `v_i = q u_i(φ')` with `q = (f/g(φ'))^{1/2}`, and
`f(ψ) det Dψ = g`, `ψ = id - w`, `φ' = ψ^{-1}`.

* `F5.integral_pull`: `∫ (f/g(φ')) K(φ') dx = ∫ K dy` on the torus;
* `F5.mul_fderiv_phi`, `F5.norm_fderiv_phi`: `(1 - Dw(φ')) Dφ' = 1`, `|Dφ'| ≤ 4/3`;
* `F5.kinD_vT`: the exact formula for the density of the kinetic energy,
  `t_v = q² h^{d+2} ∑ |Dφ'^T ∇u_i(φ')|² + h² (q ∇q·∇G + |∇q|² G)`, `G = g(φ')`;
* `F5.cross_sq`: the second term is `h² (|∇f|²/(4f) - q²|∇G|²/(4G))`;
* `transport_orb`: the `v_i` are orthonormal, `h^d ∑ |v_i|² = f`, and the bound of `t_v`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F5

variable {ℓ : ℝ} {w φ' : Pos d → Pos d} {f g : Pos d → ℝ}

/-! ## Integrals on the cell, periodic functions -/

theorem isBounded_tcell (d : ℕ) (ℓ : ℝ) : Bornology.IsBounded (tcell d ℓ) :=
  Loc.isBounded_geomCell ℓ

theorem intT {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (tcell d ℓ) :=
  Op.Cell.integrableOn_of_isBounded hF (isBounded_tcell d ℓ)

theorem per_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pos d → E}
    (hf : Geom.Invariant f (.periodic ℓ)) : Geom.Invariant (fderiv ℝ f) (.periodic ℓ) := by
  intro k x
  rw [← fderiv_comp_add_right]
  congr 1; funext y; exact hf k y

/-- The change of variables with the weight `f/g(φ') = 1/det(1-Dw(φ'))`. -/
theorem integral_pull (hℓ : 0 < ℓ) (hT : TMap ℓ w φ') (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) (hfp : Geom.Invariant f (.periodic ℓ))
    (hgp : Geom.Invariant g (.periodic ℓ))
    (hfg : ∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = g y) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Pos d → E} (hK : Continuous K) (hKp : Geom.Invariant K (.periodic ℓ)) :
    ∫ x in tcell d ℓ, (f x / g (φ' x)) • K (φ' x) = ∫ y in tcell d ℓ, K y := by
  have hc := hT.smooth'.continuous
  have h1 := hT.integral_comp hℓ
    (fun y => pos_of_mul_pos_right (by rw [hfg]; exact (hpos y).2) (hpos _).1.le)
    (G := fun x => (f x / g (φ' x)) • K (φ' x))
    ((hf.div (hg.comp hc) fun x => (hpos _).2.ne').smul (hK.comp hc))
    (fun k x => by simp only [per_phi hT, hfp k, hgp k, hKp k])
  rw [← h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h2 : (1 - fderiv ℝ w y).det * (f (y - w y) / g y) = 1 := by
    rw [mul_div_assoc', mul_comm, hfg, div_self (hpos y).2.ne']
  simp only [hT.left, smul_smul, h2, one_smul]

/-! ## The derivative of the inverse map -/

theorem mul_fderiv_phi (hT : TMap ℓ w φ') (x : Pos d) :
    (1 - fderiv ℝ w (φ' x)) * fderiv ℝ φ' x = 1 := by
  have h1 := (hasFDerivAt_psi hT (φ' x)).comp x
    ((hT.smooth'.differentiable (by simp)) x).hasFDerivAt
  have h2 : (fun y => y - w y) ∘ φ' = id := funext hT.right
  rw [h2] at h1
  exact h1.unique (hasFDerivAt_id x)

/-- `Dφ' = 1 + Dw(φ') Dφ'`. -/
theorem fderiv_phi_eq (hT : TMap ℓ w φ') (x : Pos d) :
    fderiv ℝ φ' x = 1 + fderiv ℝ w (φ' x) * fderiv ℝ φ' x := by
  have h1 := mul_fderiv_phi hT x
  rw [sub_mul, one_mul] at h1
  exact sub_eq_iff_eq_add.1 h1

theorem norm_fderiv_phi (hT : TMap ℓ w φ') (hw : ∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4) (x : Pos d) :
    ‖fderiv ℝ φ' x‖ ≤ 4 / 3 := by
  have h1 : ‖fderiv ℝ φ' x‖ ≤ 1 + 1 / 4 * ‖fderiv ℝ φ' x‖ := by
    conv_lhs => rw [fderiv_phi_eq hT x]
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _))
  linarith

/-- The norm of a linear map is at most the norm of its matrix. -/
theorem opNorm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Pos d →L[ℝ] E) :
    ‖L‖ ^ 2 ≤ ∑ a, ‖L (eb a)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖L (eb a)‖ ^ 2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  have h1 : L x = ∑ a, x a • L (eb a) := by
    conv_lhs => rw [show x = ∑ a, x a • eb a by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  rw [h1, EuclideanSpace.norm_eq, mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖x a‖) fun a => ‖L (eb a)‖

/-! ## The density of the kinetic energy after the map -/

/-- The function `q = (f/g(φ'))^{1/2}`. -/
noncomputable def qF (f g : Pos d → ℝ) (φ' : Pos d → Pos d) (x : Pos d) : ℝ := √(f x / g (φ' x))

theorem qF_pos (hpos : ∀ x, 0 < f x ∧ 0 < g x) (x : Pos d) : 0 < qF f g φ' x :=
  Real.sqrt_pos.2 (div_pos (hpos _).1 (hpos _).2)

theorem qF_sq (hpos : ∀ x, 0 < f x ∧ 0 < g x) (x : Pos d) : qF f g φ' x ^ 2 = f x / g (φ' x) :=
  Real.sq_sqrt (div_pos (hpos _).1 (hpos _).2).le

theorem contDiff_qF (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ')
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) : ContDiff ℝ ∞ (qF f g φ') :=
  (hf.div (hg.comp hφ) fun _ => (hpos _).2.ne').sqrt fun _ => (div_pos (hpos _).1 (hpos _).2).ne'

theorem vT_eq {n : ℕ} (u : Fin n → Pos d → ℂ) (i : Fin n) :
    vT f g φ' u i = fun x => qF f g φ' x • u i (φ' x) := by
  funext x; rw [Complex.real_smul]; rfl

/-- `f = q² g(φ')`, differentiated. -/
theorem fderiv_f (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ')
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) (x e : Pos d) :
    fderiv ℝ f x e = 2 * qF f g φ' x * fderiv ℝ (qF f g φ') x e * g (φ' x) +
      qF f g φ' x ^ 2 * fderiv ℝ (g ∘ φ') x e := by
  have h1 : f = fun x => qF f g φ' x ^ 2 * (g ∘ φ') x := by
    funext x
    rw [qF_sq hpos, Function.comp_apply, div_mul_cancel₀ _ (hpos _).2.ne']
  have h2 := (((contDiff_qF hf hg hφ hpos).differentiable (by simp)) x).hasFDerivAt
  have h3 := (((hg.comp hφ).differentiable (by simp)) x).hasFDerivAt
  have h4 : HasFDerivAt (fun x => qF f g φ' x ^ 2 * (g ∘ φ') x) _ x := (h2.pow 2).mul h3
  conv_lhs => rw [h1]
  rw [HasFDerivAt.fderiv h4]
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- `h^d ∑ 2 Re conj(u_i) ∂u_i = ∂g`. -/
theorem fderiv_dens {h : ℝ} {n : ℕ} {u : Fin n → Pos d → ℂ} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hg : ∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) (y e : Pos d) :
    fderiv ℝ g y e = h ^ d * ∑ i, 2 * ⟪u i y, fderiv ℝ (u i) y e⟫_ℝ := by
  have h1 : g = fun x => h ^ d * ∑ i, ‖u i x‖ ^ 2 := funext fun x => (hg x).symm
  have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hu i).differentiable (by simp)) y).hasFDerivAt.norm_sq).const_mul (h ^ d)
  conv_lhs => rw [h1]
  rw [HasFDerivAt.fderiv h2]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The density of the kinetic energy after the map**, an exact formula. -/
theorem kinD_vT {h : ℝ} {n : ℕ} {u : Fin n → Pos d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ') (hpos : ∀ x, 0 < f x ∧ 0 < g x)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hug : ∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) (x : Pos d) :
    kinD h (vT f g φ' u) x = f x / g (φ' x) * (h ^ (d + 2) *
        ∑ i, ∑ a, ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x (eb a))‖ ^ 2) +
      h ^ 2 * ∑ a, (qF f g φ' x * fderiv ℝ (qF f g φ') x (eb a) * fderiv ℝ (g ∘ φ') x (eb a) +
        fderiv ℝ (qF f g φ') x (eb a) ^ 2 * g (φ' x)) := by
  set q := qF f g φ' with hq
  have hdq := (((contDiff_qF hf hg hφ hpos).differentiable (by simp)) x).hasFDerivAt
  have hdφ := ((hφ.differentiable (by simp)) x).hasFDerivAt
  have h1 : ∀ i e, fderiv ℝ (vT f g φ' u i) x e =
      q x • fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x e) + fderiv ℝ q x e • u i (φ' x) := fun i e => by
    have h2 := hdq.smul ((((hu i).differentiable (by simp)) (φ' x)).hasFDerivAt.comp x hdφ)
    rw [vT_eq]
    have h3 : fderiv ℝ (fun x => qF f g φ' x • u i (φ' x)) x = _ := HasFDerivAt.fderiv h2
    rw [h3]
    simp [hq]
  have h2 : ∀ i e, ‖fderiv ℝ (vT f g φ' u i) x e‖ ^ 2 =
      q x ^ 2 * ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x e)‖ ^ 2 +
      (q x * fderiv ℝ q x e * (2 * ⟪u i (φ' x), fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x e)⟫_ℝ) +
        fderiv ℝ q x e ^ 2 * ‖u i (φ' x)‖ ^ 2) := fun i e => by
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm]
    ring
  have h3 : ∀ e, fderiv ℝ (g ∘ φ') x e =
      h ^ d * ∑ i, 2 * ⟪u i (φ' x), fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x e)⟫_ℝ := fun e => by
    rw [← fderiv_dens hu hug,
      (((hg.differentiable (by simp)) (φ' x)).hasFDerivAt.comp x hdφ).fderiv]
    rfl
  rw [← qF_sq hpos, ← hq]
  simp only [kinD, h2, h3, ← hug (φ' x), Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring

/-- The second term of `kinD_vT` is `|∇f|²/(4f) - q²|∇g(φ')|²/(4g(φ'))`, times `h²`. -/
theorem cross_sq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ')
    (hpos : ∀ x, 0 < f x ∧ 0 < g x) (x e : Pos d) :
    qF f g φ' x * fderiv ℝ (qF f g φ') x e * fderiv ℝ (g ∘ φ') x e +
      fderiv ℝ (qF f g φ') x e ^ 2 * g (φ' x) = fderiv ℝ f x e ^ 2 / (4 * f x) -
        qF f g φ' x ^ 2 * fderiv ℝ (g ∘ φ') x e ^ 2 / (4 * g (φ' x)) := by
  have h1 : f x = qF f g φ' x ^ 2 * g (φ' x) := by
    rw [qF_sq hpos, div_mul_cancel₀ _ (hpos _).2.ne']
  have h2 := (qF_pos (φ' := φ') hpos x).ne'
  have h3 := (hpos (φ' x)).2.ne'
  rw [fderiv_f hf hg hφ hpos x e, h1]
  field_simp
  ring

/-- The first term of `kinD_vT` is at most `C h^{d+2} ∑ |∇u_i(φ')|²`. -/
theorem sum_sq_le {n : ℕ} {u : Fin n → Pos d → ℂ} (hT : TMap ℓ w φ')
    (hw : ∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x (eb a))‖ ^ 2 ≤
      2 * d * kinD h u (φ' x) := by
  have h1 : ∀ i, ∑ a : Fin d, ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x (eb a))‖ ^ 2 ≤
      2 * d * ∑ a, ‖fderiv ℝ (u i) (φ' x) (eb a)‖ ^ 2 := fun i => by
    have h2 : ∀ a : Fin d, ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x (eb a))‖ ^ 2 ≤
        2 * ∑ a, ‖fderiv ℝ (u i) (φ' x) (eb a)‖ ^ 2 := fun a => by
      have h3 : ‖fderiv ℝ φ' x (eb a)‖ ≤ 4 / 3 := by
        have := (fderiv ℝ φ' x).le_of_opNorm_le (norm_fderiv_phi hT hw x) (eb a)
        simpa [eb] using this
      have h4 : ‖fderiv ℝ (u i) (φ' x) (fderiv ℝ φ' x (eb a))‖ ≤
          ‖fderiv ℝ (u i) (φ' x)‖ * (4 / 3) :=
        ((fderiv ℝ (u i) (φ' x)).le_opNorm _).trans (by gcongr)
      have h5 := opNorm_sq_le (fderiv ℝ (u i) (φ' x))
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      nlinarith [sq_nonneg ‖fderiv ℝ (u i) (φ' x)‖]
    refine (Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
    simp
    ring
  calc _ ≤ h ^ (d + 2) * ∑ i, 2 * d * ∑ a, ‖fderiv ℝ (u i) (φ' x) (eb a)‖ ^ 2 := by
        gcongr with i _; exact h1 i
    _ = _ := by rw [← Finset.mul_sum, kinD]; ring

end F5

open F5

/-- **The orbitals after the map** are smooth, periodic and orthonormal with the density `h^{-d}
f`; and a bound for their kinetic energy density. -/
theorem transport_orb (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h ℓ : ℝ) (n : ℕ) (f g : Pos d → ℝ)
    (u : Fin n → Pos d → ℂ) (w φ' : Pos d → Pos d), 0 < h → 0 < ℓ → ContDiff ℝ ∞ f →
    ContDiff ℝ ∞ g → (∀ x, 0 < f x ∧ 0 < g x) → Geom.Invariant f (.periodic ℓ) →
    Geom.Invariant g (.periodic ℓ) → (∀ i, ContDiff ℝ ∞ (u i)) →
    (∀ i, Geom.Invariant (u i) (.periodic ℓ)) →
    (∀ i i', ∫ x in tcell d ℓ, conj (u i x) * u i' x = if i = i' then 1 else 0) →
    (∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x) → TMap ℓ w φ' →
    (∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = g y) → (∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4) →
    (∀ i, ContDiff ℝ ∞ (vT f g φ' u i)) ∧ (∀ i, Geom.Invariant (vT f g φ' u i) (.periodic ℓ)) ∧
    (∀ i i', ∫ x in tcell d ℓ, conj (vT f g φ' u i x) * vT f g φ' u i' x =
      if i = i' then 1 else 0) ∧
    (∀ x, h ^ d * ∑ i, ‖vT f g φ' u i x‖ ^ 2 = f x) ∧
    ∀ x, kinD h (vT f g φ' u) x ≤
      h ^ 2 * (‖fderiv ℝ f x‖ ^ 2 / (4 * f x)) + C * (f x / g (φ' x)) * kinD h u (φ' x) := by
  refine ⟨2 * d, by positivity, fun h ℓ n f g u w φ' hh hℓ hf hg hpos hfp hgp hu hup horth hug hT
    hfg hw => ⟨fun i => ?_, fun i k x => ?_, fun i i' => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [vT_eq]
    exact (contDiff_qF hf hg hT.smooth' hpos).smul ((hu i).comp hT.smooth')
  · simp only [vT, per_phi hT, hfp k, hgp k, hup i k]
  · rw [← horth i i', ← integral_pull hℓ hT hf.continuous hg.continuous hpos hfp hgp hfg
      (K := fun x => conj (u i x) * u i' x)
      ((Complex.continuous_conj.comp (hu i).continuous).mul (hu i').continuous)
      (fun k x => by simp only [hup i k, hup i' k])]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [vT_eq, ← qF_sq hpos, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · have h1 : ∀ i, ‖vT f g φ' u i x‖ ^ 2 = f x / g (φ' x) * ‖u i (φ' x)‖ ^ 2 := fun i => by
      rw [vT_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, qF_sq hpos]
    simp only [h1, ← Finset.mul_sum]
    rw [mul_left_comm, hug, div_mul_cancel₀ _ (hpos _).2.ne']
  · rw [kinD_vT hf hg hT.smooth' hpos hu hug]
    have h1 := mul_le_mul_of_nonneg_left (sum_sq_le (u := u) hT hw hh x)
      (div_pos (hpos x).1 (hpos (φ' x)).2).le
    have h2 : ∑ a, (qF f g φ' x * fderiv ℝ (qF f g φ') x (eb a) * fderiv ℝ (g ∘ φ') x (eb a) +
        fderiv ℝ (qF f g φ') x (eb a) ^ 2 * g (φ' x)) ≤ ‖fderiv ℝ f x‖ ^ 2 / (4 * f x) := by
      rw [← Op.norm_gradient, ← Op.Cell.sum_pd_sq, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [cross_sq hf hg hT.smooth' hpos]
      refine sub_le_self _ ?_
      have := (hpos (φ' x)).2
      positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    linarith

end NextOrder.OneTheorem.Upper

/-
D69N formalization, the route to `WitnessHartree`: node H4 of `BLUEPRINT.md`, the gap of the
hydrogen atom.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.HydrogenGapAux
public import D69N.Route.HydrogenGapAuxH1
public import D69N.Route.OperatorCore

/-!
# Node H4: the gap of hydrogen

`H4_HydrogenGap_holds`: `½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖² - ⅜ |⟨φ, f⟩|²` for `f ∈ H¹(ℝ³)`, where
`φ(x) = π^{-1/2} e^{-|x|}`; in other words `h + ½ ≥ ⅜ (1 - |φ⟩⟨φ|)`, `h = -½Δ - 1/|x|`.

## Proof

Let `a` be the form of `h + ½` (`HydrogenGap.atomForm`).

* `a ≥ 0` by the Coulomb inequality `∫ |f|²/|x| ≤ ‖f‖ ‖∇f‖` (`atomForm_nonneg`).
* `a(f,f) ≥ ⅜ ‖f‖²` for `f` odd in one coordinate, by H1 (`odd_bound`).
* If `u` is even in all coordinates and `(h + ½) u = g ∈ L²`, then `⅜ a(u,u) ≤ ‖g‖²`
  (`operator_bound`).  For `u ∈ C_c^∞` this is H2, with H1 for the functions `F_a = ∂_a u + x̂_a u`,
  which are odd in `x_a` (`test_bound`); in general it follows by the approximation H3
  (`exists_core`).
* `a(f,f) = 0` only for multiples of `φ` (`kernel`): then `(h + ½) f = 0`, and H2, H3 give
  `∇f = -x̂ f`.

`FormGap.gap_of_parity` (`D69N/Route/HydrogenGapAux.lean`) concludes from these facts.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace HydrogenGap

/-! ## The form of `h + ½` -/

/-- The form `a(f,g) = ½ ⟨∇f, ∇g⟩ - ∫ conj(f) g/|x| + ½ ⟨f, g⟩` of `h + ½`. -/
noncomputable def atomForm : ScalarSpace 1 →L⋆[ℂ] ScalarSpace 1 →L[ℂ] ℂ :=
  ScalarSpace.labForm (fun _ => {0}) ∅ (1 / 2)

theorem labPot_atom (x : Pos 1) : labPot (fun _ => {0}) ∅ (1 / 2) x = atomPot x + 1 / 2 := by
  simp [labPot, atomPot]

theorem integrable_atomPot_conj_mul (f g : H1Fun 1) :
    Integrable fun x => (atomPot x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  refine ((ScalarSpace.isWeight_attraction (N := 1) 0 0).integrable_conj_mul f g).neg.congr
    (.of_forall fun x => ?_)
  simp [atomPot]

theorem integrable_atomPot_mul_sq (f : H1Fun 1) :
    Integrable fun x => atomPot x * ‖f.ψ x‖ ^ 2 := by
  refine (ScalarSpace.attraction_le f 0 0).1.neg.congr (.of_forall fun x => ?_)
  simp [atomPot]

/-- `a(f,g) = ½ ⟨∇f, ∇g⟩ + ∫ V conj(f) g + ½ ⟨f, g⟩` with `V = -1/|x|`. -/
theorem atomForm_toS (f g : H1Fun 1) : atomForm f.toS g.toS =
    1 / 2 * (∑ j, ∑ b, ∫ x, conj (f.grad j b x) * g.grad j b x)
      + (∫ x, (atomPot x : ℂ) * (conj (f.ψ x) * g.ψ x)) + 1 / 2 * f.ovl g := by
  have h := integrable_conj_mul f.ψ_memLp g.ψ_memLp
  have e : ∀ x, (labPot (fun _ => {0}) ∅ (1 / 2) x : ℂ) * (conj (f.ψ x) * g.ψ x)
      = (atomPot x : ℂ) * (conj (f.ψ x) * g.ψ x) + 1 / 2 * (conj (f.ψ x) * g.ψ x) := fun x => by
    rw [labPot_atom]
    push_cast
    ring
  rw [atomForm, ScalarSpace.labForm_toS]
  simp only [e]
  rw [integral_add (integrable_atomPot_conj_mul f g) (h.const_mul _), integral_const_mul,
    H1Fun.ovl, add_assoc]

/-- `a(f,f) = sform V f + ½ ‖f‖²` with `V = -1/|x|`. -/
theorem atomForm_self (f : H1Fun 1) :
    (atomForm f.toS f.toS).re = sform atomPot f + 1 / 2 * f.nSq := by
  have h := (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  rw [atomForm, ScalarSpace.labForm_self, Complex.ofReal_re]
  simp only [sform, labPot_atom, add_mul]
  rw [integral_add (integrable_atomPot_mul_sq f) (h.const_mul _), integral_const_mul, H1Fun.nSq,
    add_assoc]

/-- `∫ V |f|² = -∫ |f|²/|x| ≥ -‖f‖ ‖∇f‖`, hence `a ≥ 0`. -/
theorem atomForm_nonneg (u : ScalarSpace 1) : 0 ≤ (atomForm u u).re := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  have h1 := (ScalarSpace.attraction_le f 0 0).2
  have h2 : ∫ x, atomPot x * ‖f.ψ x‖ ^ 2 = -∫ x : Pos 1, 1 / ‖x 0 - 0‖ * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp [atomPot])
  have h3 := two_mul_le_add_sq (Real.sqrt f.nSq) (Real.sqrt (ScalarSpace.kinOf f 0))
  rw [Real.sq_sqrt (ScalarSpace.nSq_nonneg f), Real.sq_sqrt (ScalarSpace.kinOf_nonneg f 0)] at h3
  have h4 : ∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2 = ScalarSpace.kinOf f 0 := by
    rw [Fin.sum_univ_one, ScalarSpace.kinOf]
  rw [atomForm_self, sform, h2, h4]
  linarith

theorem atomForm_hermitian (u v : ScalarSpace 1) : atomForm u v = conj (atomForm v u) :=
  ScalarSpace.labForm_hermitian _ _ _ u v

theorem atomForm_garding : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u : ScalarSpace 1,
    c * ‖u‖ ^ 2 ≤ (atomForm u u).re + C * ‖scalarIncl 1 u‖ ^ 2 :=
  ⟨1 / 4, by norm_num, _, ScalarSpace.labForm_garding _ _ _⟩

theorem atomForm_reflS (a : Fin 3) (u v : ScalarSpace 1) :
    atomForm (reflS a u) (reflS a v) = atomForm u v :=
  labForm_reflS _ _ _ a (fun x => by rw [labPot_atom, labPot_atom, atomPot, atomPot,
    OddCoulomb.norm_refl_apply]) u v

/-- The bound for odd functions (H1). -/
theorem odd_bound (a : Fin 3) (u : ScalarSpace 1) (h : reflS a u = -u) :
    3 / 8 * ‖scalarIncl 1 u‖ ^ 2 ≤ (atomForm u u).re := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  have h1 := H1_OddCoulomb_holds f a (ae_odd_of_reflS_eq_neg h)
  rw [atomForm_self, ScalarSpace.norm_incl_toS_sq]
  linarith

/-! ## The quadratic bound on the operator domain -/

/-- `hOp u + ½ u` is in `L²` for a test function `u`. -/
theorem memLp_hOp {u : Pos 1 → ℂ} (hu : IsTestFunction u) :
    MemLp (fun x => hOp u x + 1 / 2 * u x) 2 volume := by
  have h1 := OperatorCore.memLp_atomPot_mul (H1Fun.ofTest u hu)
  have h2 : MemLp (fun x => ∑ a, partialDeriv (partialDeriv u 0 a) 0 a x) 2 volume :=
    memLp_finsetSum _ fun a _ => ((hu.partialDeriv 0 a).partialDeriv 0 a).memLp_two
  exact ((h2.const_mul (-(1 / 2))).add h1).add (hu.memLp_two.const_mul (1 / 2))

/-- The bound for even test functions, from the Bochner identity (H2) and the bound for the odd
functions `F_a = ∂_a u + x̂_a u` (H1): `⅜ Re ⟨u, (h + ½) u⟩ ≤ ‖(h + ½) u‖²`. -/
theorem test_bound {u : Pos 1 → ℂ} (hu : IsTestFunction u)
    (heven : ∀ a x, u (refl a x) = u x) :
    3 / 8 * (∫ x, conj (u x) * (hOp u x + 1 / 2 * u x)).re
      ≤ ∫ x, ‖hOp u x + 1 / 2 * u x‖ ^ 2 := by
  obtain ⟨F, hF, h1, h2⟩ := H2_Bochner_holds u hu
  -- `F_a` is odd in `x_a`
  have hodd : ∀ a x, (F a).ψ (refl a x) = -(F a).ψ x := fun a x => by
    have h3 := partialDeriv_comp_refl (hu.1.differentiable (by simp)) a 0 a x
    simp only [heven, sgn, ite_true] at h3
    have h4 : (refl a x) 0 a = -x 0 a := by simp [refl]; ring
    rw [hF, hF, heven, OddCoulomb.norm_refl_apply, h4, h3]
    push_cast
    ring
  have h3 : ∀ a, -(1 / 8) * (F a).nSq ≤ 1 / 2 * (∑ b, ∫ x, ‖(F a).grad 0 b x‖ ^ 2)
      - ∫ x, ‖(F a).ψ x‖ ^ 2 / ‖x 0‖ := fun a => by
    have h4 := H1_OddCoulomb_holds (F a) a (.of_forall (hodd a))
    have h5 : ∫ x, atomPot x * ‖(F a).ψ x‖ ^ 2 = -∫ x, ‖(F a).ψ x‖ ^ 2 / ‖x 0‖ := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [atomPot]
      ring
    rw [sform, h5, Fin.sum_univ_one] at h4
    linarith
  -- `|x̂·F|² ≤ |F|²`
  have hi : ∀ a, Integrable fun x : Pos 1 => ‖(F a).ψ x‖ ^ 2 / ‖x 0‖ := fun a => by
    refine (integrable_atomPot_mul_sq (F a)).neg.congr (.of_forall fun x => ?_)
    simp only [atomPot, Pi.neg_apply]
    ring
  have h4 : ∫ x, ‖∑ a, ((x 0 a / ‖x 0‖ : ℝ) : ℂ) * (F a).ψ x‖ ^ 2 / ‖x 0‖
      ≤ ∑ a, ∫ x, ‖(F a).ψ x‖ ^ 2 / ‖x 0‖ := by
    rw [← integral_finsetSum _ fun a _ => hi a]
    refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
      (integrable_finsetSum _ fun a _ => hi a) (.of_forall fun x => ?_)
    simp only
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have h5 : ∑ a, (x 0 a / ‖x 0‖) ^ 2 ≤ 1 := by
      simp only [div_pow, ← Finset.sum_div, CoulombSmooth.sum_sq_coord]
      exact div_self_le_one _
    calc ‖∑ a, ((x 0 a / ‖x 0‖ : ℝ) : ℂ) * (F a).ψ x‖ ^ 2
        ≤ (∑ a, |x 0 a / ‖x 0‖| * ‖(F a).ψ x‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ a, |x 0 a / ‖x 0‖| ^ 2) * ∑ a, ‖(F a).ψ x‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * ∑ a, ‖(F a).ψ x‖ ^ 2 := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := one_mul _
  have h5 : ∫ x, ‖2 * hOp u x + u x‖ ^ 2 = 4 * ∫ x, ‖hOp u x + 1 / 2 * u x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h6 : 2 * hOp u x + u x = 2 * (hOp u x + 1 / 2 * u x) := by ring
    simp only [h6, norm_mul, mul_pow, Complex.norm_ofNat]
    norm_num
  have h6 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
  rw [h5] at h1
  linarith

/-- **Approximation on the operator domain** (H3).  If `(h + ½) f = g` weakly, there are test
functions `u_m → f`, `∇u_m → ∇f`, `(h + ½) u_m → g` in `L²`, even in the coordinates in which `f`
is even. -/
theorem exists_core {f : H1Fun 1} {g : Lp ℂ 2 (volume : Measure (Pos 1))}
    (h : ∀ v, atomForm f.toS v = inner ℂ g (scalarIncl 1 v)) :
    ∃ U : ℕ → Pos 1 → ℂ, ∃ hU : ∀ m, IsTestFunction (U m),
      Filter.Tendsto (fun m => (hU m).memLp_two.toLp (U m)) Filter.atTop
        (nhds (scalarIncl 1 f.toS)) ∧
      (∀ a, Filter.Tendsto (fun m => eLpNorm (partialDeriv (U m) 0 a - f.grad 0 a) 2 volume)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun m => (memLp_hOp (hU m)).toLp _) Filter.atTop (nhds g) ∧
      ∀ a, (∀ᵐ x, f.ψ (refl a x) = f.ψ x) → ∀ m x, U m (refl a x) = U m x := by
  have hG : MemLp (fun x => g x - 1 / 2 * f.ψ x) 2 volume :=
    (Lp.memLp g).sub (f.ψ_memLp.const_mul _)
  have hw : WeakEq atomPot f fun x => g x - 1 / 2 * f.ψ x := fun φ hφ => by
    have h1 := h (H1Fun.ofTest φ hφ).toS
    rw [atomForm_hermitian, atomForm_toS] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [Complex.conj_conj, inner_conj_symm] at h2
    have h3 : inner ℂ (scalarIncl 1 (H1Fun.ofTest φ hφ).toS) g = ∫ x, conj (φ x) * g x := by
      conv_lhs => rw [← Lp.toLp_coeFn g (Lp.memLp g)]
      exact inner_toLp hφ.memLp_two (Lp.memLp g)
    have h4 : ∫ x, conj (φ x) * (g x - 1 / 2 * f.ψ x)
        = (∫ x, conj (φ x) * g x) - 1 / 2 * ∫ x, conj (φ x) * f.ψ x := by
      rw [← integral_const_mul, ← integral_sub (integrable_conj_mul hφ.memLp_two (Lp.memLp g))
        ((integrable_conj_mul hφ.memLp_two f.ψ_memLp).const_mul _)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [h4, ← h3, ← h2]
    simp only [H1Fun.ovl, H1Fun.ofTest]
    ring
  obtain ⟨U, hU, l1, l2, l3, h4⟩ := OperatorCore.H3_core f _ hG hw
  refine ⟨U, hU, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ f.ψ_memLp).2 l1, l2, ?_, h4⟩
  have h5 : g = (Lp.memLp g).toLp g := (Lp.toLp_coeFn g (Lp.memLp g)).symm
  rw [h5]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ (Lp.memLp g)).2 ?_
  have l4 := ENNReal.Tendsto.const_mul (a := ‖(1 / 2 : ℂ)‖ₑ) l1 (.inr eNorm_ne_top)
  rw [mul_zero] at l4
  simp only [← eLpNorm_const_smul] at l4
  refine (OperatorCore.tendsto_add l3 l4).congr fun m => ?_
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `⟨u, (h + ½) u⟩` as an inner product in `L²`. -/
theorem inner_toLp_hOp {u : Pos 1 → ℂ} (hu : IsTestFunction u) :
    inner ℂ (hu.memLp_two.toLp u) ((memLp_hOp hu).toLp _)
      = ∫ x, conj (u x) * (hOp u x + 1 / 2 * u x) :=
  inner_toLp hu.memLp_two (memLp_hOp hu)

/-- **The quadratic bound on the operator domain**: `⅜ a(u,u) ≤ ‖g‖²` if `u` is even in all
coordinates and `(h + ½) u = g`. -/
theorem operator_bound (u : ScalarSpace 1) (g : Lp ℂ 2 (volume : Measure (Pos 1)))
    (heven : ∀ a, reflS a u = u) (h : ∀ v, atomForm u v = inner ℂ g (scalarIncl 1 v)) :
    3 / 8 * (atomForm u u).re ≤ ‖g‖ ^ 2 := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  obtain ⟨U, hU, l1, -, l3, h4⟩ := exists_core h
  have l5 := ((Complex.continuous_re.tendsto _).comp (l1.inner (𝕜 := ℂ) l3)).const_mul (3 / 8)
  have h5 : (atomForm f.toS f.toS).re = (inner ℂ (scalarIncl 1 f.toS) g : ℂ).re := by
    rw [h, ← inner_conj_symm, Complex.conj_re]
  rw [h5]
  refine le_of_tendsto_of_tendsto' l5 (l3.norm.pow 2) fun m => ?_
  rw [norm_toLp_sq, Function.comp_apply, inner_toLp_hOp (hU m)]
  exact test_bound (hU m) fun a => h4 a ((reflS_eq_self_iff a f).1 (heven a)) m

/-! ## The kernel -/

/-- The normalised ground state `φ(x) = π^{-1/2} e^{-|x|}` as an element of `H¹`. -/
noncomputable def hydFun : H1Fun 1 where
  ψ := fun x => ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * hydrogenTrial 1 0 x
  grad := fun _ b x => ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * hydrogenTrialGrad 1 0 b x
  ψ_memLp := (hydrogenTrial_memLp one_pos 0).const_mul _
  grad_memLp := fun _ b => (hydrogenTrialGrad_memLp one_pos 0 b).const_mul _
  weak := fun j b => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact StateOps.hasWeakPartial_const_mul _ (hydrogenTrial_hasWeakPartial one_pos 0 b)

theorem hydFun_ψ (x : Pos 1) : hydFun.ψ x = (hyd (x 0) : ℂ) := by
  simp only [hydFun, hydrogenTrial, hyd, one_mul, sub_zero]
  push_cast
  ring

theorem norm_hydConst_sq : ‖((1 / Real.sqrt Real.pi : ℝ) : ℂ)‖ ^ 2 = 1 / Real.pi := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt Real.pi_pos.le]

theorem hydFun_nSq : hydFun.nSq = 1 := by
  simp only [H1Fun.nSq, hydFun, StateOps.norm_mul_sq, integral_const_mul, norm_hydConst_sq,
    integral_hydrogenTrial_sq one_pos]
  field_simp

/-- `a(φ,φ) = 0`. -/
theorem atomForm_hydFun : (atomForm hydFun.toS hydFun.toS).re = 0 := by
  have h1 : ∫ x, atomPot x * ‖hydFun.ψ x‖ ^ 2 = -1 := by
    have h2 := integral_hydrogenTrial_sq_div one_pos 0
    have h3 : ∀ x, atomPot x * ‖hydFun.ψ x‖ ^ 2
        = -(1 / Real.pi) * (‖hydrogenTrial 1 0 x‖ ^ 2 / ‖x 0 - 0‖) := fun x => by
      rw [hydFun, StateOps.norm_mul_sq, norm_hydConst_sq, atomPot, sub_zero]
      ring
    simp only [h3]
    rw [integral_const_mul, h2]
    field_simp
  have h4 : ∑ j, ∑ a, ∫ x, ‖hydFun.grad j a x‖ ^ 2 = 1 := by
    simp only [hydFun, StateOps.norm_mul_sq, integral_const_mul, norm_hydConst_sq,
      Fin.sum_univ_one, ← Finset.mul_sum, integral_hydrogenTrialGrad_sq one_pos]
    field_simp
  rw [atomForm_self, hydFun_nSq, sform, h1, h4]
  norm_num

theorem norm_hydFun : ‖scalarIncl 1 hydFun.toS‖ = 1 := by
  have h := ScalarSpace.norm_incl_toS_sq hydFun
  rw [hydFun_nSq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem reflS_hydFun (a : Fin 3) : reflS a hydFun.toS = hydFun.toS :=
  (reflS_eq_self_iff a hydFun).2 (.of_forall fun x => by
    rw [hydFun_ψ, hydFun_ψ, hyd, hyd, OddCoulomb.norm_refl_apply])

/-- **The kernel of `h + ½`** is spanned by `φ`.  If `a(f,f) = 0`, then `(h + ½) f = 0`; for the
approximating test functions `‖∇u_m + x̂ u_m‖² = 2 Re ⟨u_m, (h + ½) u_m⟩ → 0`, so `∇f = -x̂ f`. -/
theorem kernel (u : ScalarSpace 1) (hu : (atomForm u u).re = 0) : ∃ c : ℂ, u = c • hydFun.toS := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  have h0 := FormGap.apply_eq_zero (V := ScalarSpace 1) (a := atomForm) atomForm_hermitian
    atomForm_nonneg hu
  obtain ⟨U, hU, l1, l2, l3, -⟩ := exists_core (f := f) (g := 0) fun v => by
    rw [h0, inner_zero_left]
  -- `‖∇u_m + x̂ u_m‖ → 0`
  have l4 : Filter.Tendsto (fun m => 2 * (∫ x, conj (U m x) * (hOp (U m) x + 1 / 2 * U m x)).re)
      Filter.atTop (nhds 0) := by
    have l5 := ((Complex.continuous_re.tendsto _).comp (l1.inner (𝕜 := ℂ) l3)).const_mul 2
    simp only [inner_zero_right, Complex.zero_re, mul_zero] at l5
    refine l5.congr fun m => ?_
    rw [Function.comp_apply, inner_toLp_hOp (hU m)]
  have hgrad : ∀ a, ∀ᵐ x, f.grad 0 a x = -(Bochner.uhat a x * f.ψ x) := fun a => by
    have hum : AEStronglyMeasurable (Bochner.uhat a) volume := (Bochner.dom_uhat a).meas_lim
    have hu1 : ∀ x, ‖Bochner.uhat a x‖ ≤ 1 := fun x => by
      rw [Bochner.uhat, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le (x 0) a) (norm_nonneg _)
    have hmem : ∀ {w : Pos 1 → ℂ}, MemLp w 2 volume →
        MemLp (fun x => Bochner.uhat a x * w x) 2 volume := fun hw =>
      hw.of_le (hum.mul hw.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hu1 x))
    have m1 : ∀ m, MemLp (fun x => partialDeriv (U m) 0 a x + Bochner.uhat a x * U m x) 2 volume :=
      fun m => ((hU m).partialDeriv 0 a).memLp_two.add (hmem (hU m).memLp_two)
    have m2 : MemLp (fun x => f.grad 0 a x + Bochner.uhat a x * f.ψ x) 2 volume :=
      (f.grad_memLp 0 a).add (hmem f.ψ_memLp)
    have l1' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ f.ψ_memLp).1 l1
    have l6 : Filter.Tendsto
        (fun m => eLpNorm (fun x => Bochner.uhat a x * (U m - f.ψ) x) 2 volume) Filter.atTop
        (nhds 0) :=
      OperatorCore.tendsto_of_le_mul 1
        (fun m => hum.mul ((hU m).memLp_two.sub f.ψ_memLp).aestronglyMeasurable)
        (fun m x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hu1 x) (norm_nonneg _)) l1'
    have l7 := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub m1 m2
      ((OperatorCore.tendsto_add (l2 a) l6).congr fun m => by
        congr 1
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        ring)
    have l8 : Filter.Tendsto
        (fun m => ∫ x, ‖partialDeriv (U m) 0 a x + Bochner.uhat a x * U m x‖ ^ 2) Filter.atTop
        (nhds 0) := by
      refine squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) (fun m => ?_) l4
      obtain ⟨F, hF, -, h2⟩ := H2_Bochner_holds (U m) (hU m)
      rw [← h2]
      have h3 : ∫ x, ‖partialDeriv (U m) 0 a x + Bochner.uhat a x * U m x‖ ^ 2 = (F a).nSq := by
        simp only [H1Fun.nSq, hF, Bochner.uhat]
      rw [h3]
      exact Finset.single_le_sum (fun b _ => ScalarSpace.nSq_nonneg (F b)) (Finset.mem_univ a)
    have h1 := tendsto_nhds_unique l7 l8
    rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2)] at h1
    filter_upwards [h1] with x hx
    have h2 : ‖f.grad 0 a x + Bochner.uhat a x * f.ψ x‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 hx
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h2)
  obtain ⟨c, hc⟩ := ae_eq_exp_of_grad hgrad
  refine ⟨c * Real.sqrt Real.pi, scalarIncl_injective 1 ?_⟩
  rw [map_smul, ScalarSpace.incl_toS, ScalarSpace.incl_toS]
  refine Eq.trans ?_ (MemLp.toLp_const_smul _ hydFun.ψ_memLp)
  refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
  filter_upwards [hc] with x hx
  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [Pi.smul_apply, hydFun_ψ, hx, hyd, smul_eq_mul]
  push_cast
  field_simp

end HydrogenGap

/-! ## The node -/

open HydrogenGap in
/-- **H4, gap of hydrogen.**  With `h = -½Δ - 1/|x|` on `H¹(ℝ³)` and `φ(x) = π^{-1/2} e^{-|x|}`,

`½ ‖∇f‖² - ∫ |f|²/|x| ≥ -⅛ ‖f‖² - ⅜ |⟨φ, f⟩|²`   for every `f ∈ H¹(ℝ³)`,

that is `h + ½ ≥ ⅜ (1 - |φ⟩⟨φ|)`. -/
theorem H4_HydrogenGap_holds : H4_HydrogenGap := by
  intro f
  have h0 := @FormGap.gap_of_parity (Lp ℂ 2 (volume : Measure (Pos 1))) (ScalarSpace 1) _ _ _ _
    (scalarIncl 1)
  have h : 3 / 8 * (‖scalarIncl 1 f.toS‖ ^ 2
      - ‖(inner ℂ (scalarIncl 1 hydFun.toS) (scalarIncl 1 f.toS) : ℂ)‖ ^ 2)
        ≤ (atomForm f.toS f.toS).re :=
    h0 atomForm_hermitian atomForm_nonneg atomForm_garding (scalarIncl_injective 1) (R := reflS)
      atomForm_reflS inner_reflS reflS_reflS reflS_comm (γ := 3 / 8) (by norm_num) operator_bound
      odd_bound atomForm_hydFun norm_hydFun reflS_hydFun kernel f.toS
  have h1 : hydFun.ovl f = ∫ x : Pos 1, (hyd (x 0) : ℂ) * f.ψ x := by
    simp only [H1Fun.ovl, hydFun_ψ, Complex.conj_ofReal]
  rw [ScalarSpace.inner_incl_toS, h1, ScalarSpace.norm_incl_toS_sq, atomForm_self] at h
  linarith

end D69N

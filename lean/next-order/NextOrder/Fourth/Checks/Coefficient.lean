module

public import NextOrder.Fourth.Statement
public import NextOrder.AtomicUnits

/-!
# The formal coefficient `T₄`: its form, its values, its scaling

Proofs of the facts about `hodgesCoeff` that `FourthAuxiliary` lists:

* `laplacianAgrees`: `lap` is Mathlib's Laplacian;
* `hodgesThree`: Hodges' formula for `d = 3`, with the constant `1/(450 c_TF)`;
* `hodgesVanishes`: `T₄ = 0` for `d = 2` and for constant densities, `T₄ ≥ 0` for `d = 3`;
* `hodgesFinite`: the integral converges for periodic densities, and for Gaussians if `d ≥ 3`;
* `hodgesGaussian`: `T₄(e^{-|x|²}) = (1/5)(3π)^{3/2}(6π²)^{-2/3}` for `d = 3`;
* `hodgesScaling`, `hodgesCoeff_mult`: `T₄(cρ) = c^{1-2/d} T₄(ρ)`;
* `hodgesAtomic`: the coefficient in atomic units.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology

namespace NextOrder.Fourth.Checks

open Kinetic (Pos)

variable {d : ℕ}

theorem two_le_inf : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)

/-- `lap` is Mathlib's Laplacian. -/
theorem laplacianAgrees : LaplacianAgrees := fun d f x => by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [lap]

/-! ### Multiples -/

theorem lap_mult {ρ : Pos d → ℝ} (h : ContDiff ℝ ∞ ρ) (c : ℝ) (x : Pos d) :
    lap (mult c ρ) x = c * lap ρ x := by
  have e : mult c ρ = fun y => c • ρ y := rfl
  simp only [lap, e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (h.contDiffAt.of_le two_le_inf)]
  simp

theorem gradient_mult {ρ : Pos d → ℝ} (h : ContDiff ℝ ∞ ρ) (c : ℝ) (x : Pos d) :
    gradient (mult c ρ) x = c • gradient ρ x := by
  have e : fderiv ℝ (mult c ρ) x = c • fderiv ℝ ρ x :=
    ((h.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv
  simp [gradient, e]

theorem hodgesDensity_mult {ρ : Pos d → ℝ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) {c : ℝ}
    (hc : 0 < c) (x : Pos d) :
    hodgesDensity (mult c ρ) x = c ^ (1 - 2 / d : ℝ) * hodgesDensity ρ x := by
  have hx := h0 x
  have e1 : lap (mult c ρ) x / mult c ρ x = lap ρ x / ρ x := by
    rw [lap_mult h, mult, mul_div_mul_left _ _ hc.ne']
  have e2 : ‖gradient (mult c ρ) x‖ / mult c ρ x = ‖gradient ρ x‖ / ρ x := by
    rw [gradient_mult h, norm_smul, Real.norm_of_nonneg hc.le, mult, mul_div_mul_left _ _ hc.ne']
  rw [hodgesDensity, e1, e2, hodgesDensity, mult, Real.mul_rpow hc.le hx.le, mul_assoc]

/-- `T₄(cρ) = c^{1-2/d} T₄(ρ)` for `c > 0`. -/
theorem hodgesCoeff_mult (g : Geom) {ρ : Pos d → ℝ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x)
    {c : ℝ} (hc : 0 < c) :
    hodgesCoeff g (mult c ρ) = c ^ (1 - 2 / d : ℝ) * hodgesCoeff g ρ := by
  simp only [hodgesCoeff, hodgesDensity_mult h h0 hc, integral_const_mul]
  ring

/-- `h^{d+2} T₄(h^{-d}ρ) = h⁴ T₄(ρ)`. -/
theorem hodgesScaling : HodgesScaling := fun d hd g ρ h0 h1 h hh => by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [hodgesCoeff_mult g h1 h0 (by positivity), ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast h d, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le, ← Real.rpow_natCast h,
    ← Real.rpow_add hh, ← Real.rpow_natCast h]
  congr 1
  push_cast
  field_simp
  ring

/-! ### Values -/

/-- Hodges' formula for `d = 3`. -/
theorem hodgesThree : HodgesThree := by
  refine ⟨Kinetic.tfConst_three, fun g ρ h0 => ?_⟩
  have h1 : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  have h2 : (0 : ℝ) < (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h1 _
  have e1 : L0 3 ^ (2 / (3 : ℕ) : ℝ) = ((6 * Real.pi ^ 2) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [AtomicUnits.L0_three, one_div, Real.inv_rpow h1.le]; norm_num
  rw [hodgesCoeff, e1, Kinetic.tfConst_three]
  congr 1
  · push_cast
    field_simp
    norm_num
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := h0 x
  simp only [hodgesDensity]
  rw [show (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 by norm_num]
  congr 1
  push_cast
  field_simp
  ring

/-- `T₄ = 0` for `d = 2` and for constants; `T₄ ≥ 0` for `d = 3`. -/
theorem hodgesVanishes : HodgesVanishes := by
  refine ⟨fun g ρ => by simp [hodgesCoeff], fun d g c => ?_, fun g ρ h0 => ?_⟩
  · have e1 (x : Pos d) : lap (fun _ => c) x = 0 := by simp [lap, iteratedFDeriv_const_of_ne]
    have e2 (x : Pos d) : gradient (fun _ : Pos d => c) x = 0 := by simp [gradient]
    simp [hodgesCoeff, hodgesDensity, e1, e2]
  · have hL := Dyn.L0_pos 3
    refine mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le _))
      (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (h0 x).le _) ?_)
    push_cast
    nlinarith [sq_nonneg (lap ρ x / ρ x - 9 / 16 * (‖gradient ρ x‖ / ρ x) ^ 2),
      sq_nonneg ((‖gradient ρ x‖ / ρ x) ^ 2)]

/-- The coefficient in atomic units is `T₄(ρ/2)`. -/
theorem hodgesAtomic : HodgesAtomic := fun ρ h0 h1 => by
  rw [hodgesCoeff_mult .whole h1 h0 (by norm_num), hodgesThree.2 .whole ρ h0, Atomic.hodgesAtomic,
    Kinetic.tfConst_three, Geom.cell, Measure.restrict_univ, ← mul_assoc]
  have h2 : (0 : ℝ) < (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  congr 1
  · rw [show 6 * Real.pi ^ 2 = 2 * (3 * Real.pi ^ 2) by ring,
      Real.mul_rpow (x := 2) (y := 3 * Real.pi ^ 2) (by norm_num) (by positivity),
      show (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 by norm_num, one_div 2, Real.inv_rpow (by norm_num)]
    have e : (2 : ℝ) ^ (1 / 3 : ℝ) * 2 ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have h3 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    generalize (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) = A at h2 ⊢
    generalize (2 : ℝ) ^ (1 / 3 : ℝ) = p at e h3 ⊢
    generalize (2 : ℝ) ^ (2 / 3 : ℝ) = q at e h4 ⊢
    field_simp
    linear_combination 1350 * e
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := h0 x
  simp only
  congr 1
  field_simp

/-! ### The integral converges -/

theorem continuous_hodgesDensity {ρ : Pos d → ℝ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 0 < ρ x) :
    Continuous (hodgesDensity ρ) := by
  have h1 : Continuous (lap ρ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have := h.continuous_iteratedFDeriv (m := 2) two_le_inf
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pos d) ℝ _).continuous.comp this
  have h2 : Continuous fun x => ‖gradient ρ x‖ := by
    simp only [Dyn.norm_gradient]
    exact (h.continuous_fderiv (by simp)).norm
  have h3 := h.continuous
  have h4 : ∀ x, ρ x ≠ 0 := fun x => (h0 x).ne'
  unfold hodgesDensity
  exact (h3.rpow_const fun x => .inl (h4 x)).mul
    ((((h1.div h3 h4).pow 2).sub (((h1.div h3 h4).const_mul _).mul ((h2.div h3 h4).pow 2))).add
      (((h2.div h3 h4).pow 4).const_mul _))

theorem isBounded_cell (d : ℕ) (Λ : ℝ) : Bornology.IsBounded (Geom.cell d (.periodic Λ)) :=
  Loc.isBounded_geomCell Λ

theorem integrableOn_cell {Λ : ℝ} {f : Pos d → ℝ} (hf : Continuous f) :
    IntegrableOn f (Geom.cell d (.periodic Λ)) :=
  (hf.continuousOn.integrableOn_compact (isBounded_cell d Λ).isCompact_closure).mono_set
    subset_closure

/-! ### The Gaussian -/

theorem fderiv_gauss (a : ℝ) (x : Pos d) :
    fderiv ℝ (gaussDensity d a) x = (-2 * a * gaussDensity d a x) • innerSL ℝ x := by
  have h4 : fderiv ℝ (gaussDensity d a) x =
      gaussDensity d a x • ((-a) • ((2 : ℕ) • innerSL ℝ x)) :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-a)).exp).fderiv
  rw [h4]
  ext y
  simp
  ring

/-- `|∇ρ|/ρ = 2a|x|` for `ρ = e^{-a|x|²}`. -/
theorem norm_gradient_gauss {a : ℝ} (ha : 0 < a) (x : Pos d) :
    ‖gradient (gaussDensity d a) x‖ / gaussDensity d a x = 2 * a * ‖x‖ := by
  have h0 : 0 < gaussDensity d a x := Real.exp_pos _
  rw [Dyn.norm_gradient, fderiv_gauss, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
  rw [show -2 * a * gaussDensity d a x = -(2 * a * gaussDensity d a x) by ring, abs_neg,
    abs_of_pos (by positivity)]
  field_simp

/-- `Δρ/ρ = 4a²|x|² - 2ad` for `ρ = e^{-a|x|²}`. -/
theorem lap_gauss (a : ℝ) (x : Pos d) :
    lap (gaussDensity d a) x / gaussDensity d a x = 4 * a ^ 2 * ‖x‖ ^ 2 - 2 * a * d := by
  have h0 : 0 < gaussDensity d a x := Real.exp_pos _
  have h1 (v : Pos d) : iteratedFDeriv ℝ 2 (gaussDensity d a) x ![v, v] =
      gaussDensity d a x * (4 * a ^ 2 * inner ℝ x v ^ 2 - 2 * a * ‖v‖ ^ 2) := by
    rw [iteratedFDeriv_two_apply]
    have e : fderiv ℝ (gaussDensity d a) = fun y =>
        (-2 * a * gaussDensity d a y) • innerSL ℝ y := funext (fderiv_gauss a)
    have h2 : HasFDerivAt (gaussDensity d a) ((-2 * a * gaussDensity d a x) • innerSL ℝ x) x := by
      rw [← fderiv_gauss]
      exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-a)).exp).differentiableAt
        |>.hasFDerivAt
    have h3 := (h2.const_mul (-2 * a)).smul (innerSL ℝ : Pos d →L[ℝ] _).hasFDerivAt (x := x)
    rw [e, show fderiv ℝ (fun y : Pos d => (-2 * a * gaussDensity d a y) • innerSL ℝ y) x = _ from
      h3.fderiv]
    have h4 : (innerSL ℝ v) v = ‖v‖ ^ 2 := by simp
    have h5 : (innerSL ℝ x) v = inner ℝ x v := rfl
    simp [h4, h5]
    ring
  simp only [lap, h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [EuclideanSpace.inner_single_right, PiLp.norm_single]
  rw [EuclideanSpace.norm_sq_eq]
  simp
  field_simp

/-- `∫_{ℝ³} |x|^{2k} e^{-b|x|²}`. -/
theorem integral_moment {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x : Pos 3, ‖x‖ ^ (2 * k) * Real.exp (-b * ‖x‖ ^ 2) =
      2 * Real.pi * b ^ (-(k + 3 / 2) : ℝ) * Real.Gamma (k + 3 / 2) := by
  have h := integral_fun_norm_addHaar (volume : Measure (Pos 3))
    fun y : ℝ => y ^ (2 * k) * Real.exp (-b * y ^ 2)
  rw [h]
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * k + 2) (b := b) (by norm_num)
    (by have : (0 : ℝ) ≤ k := by positivity
        linarith) hb
  have e : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (Pos 3) - 1) •
      (y ^ (2 * k) * Real.exp (-b * y ^ 2)) =
      ∫ y in Ioi (0 : ℝ), y ^ (2 * k + 2 : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [Real.rpow_two, show (2 * k + 2 : ℝ) = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring
  rw [e, h1, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three]
  rw [show (2 * k + 2 + 1 : ℝ) / 2 = k + 3 / 2 by ring,
    show -(2 * k + 2 + 1 : ℝ) / 2 = -(k + 3 / 2) by ring]
  have h3 : (ENNReal.ofReal (1 : ℝ) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)).toReal =
      Real.pi * 4 / 3 := by
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [h3]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem integrable_moment {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun x : Pos d => ‖x‖ ^ (2 * k) * Real.exp (-b * ‖x‖ ^ 2) := by
  have h1 := (Kinetic.Consequences.integrable_gaussian d (half_pos hb)).const_mul
    ((k.factorial : ℝ) * (2 / b) ^ k)
  refine h1.mono' (by fun_prop) (.of_forall fun x => ?_)
  have h2 := Real.pow_div_factorial_le_exp (b / 2 * ‖x‖ ^ 2) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ‖x‖ ^ (2 * k) = (2 / b) ^ k * (b / 2 * ‖x‖ ^ 2) ^ k := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
  have h4 : Real.exp (-b * ‖x‖ ^ 2) =
      Real.exp (-(b / 2) * ‖x‖ ^ 2) * (Real.exp (b / 2 * ‖x‖ ^ 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have h5 := Real.exp_pos (b / 2 * ‖x‖ ^ 2)
  rw [Real.norm_of_nonneg (by positivity), h3, h4]
  calc _ ≤ (2 / b) ^ k * (Real.exp (b / 2 * ‖x‖ ^ 2) * k.factorial) *
        (Real.exp (-(b / 2) * ‖x‖ ^ 2) * (Real.exp (b / 2 * ‖x‖ ^ 2))⁻¹) := by gcongr
    _ = _ := by field_simp

theorem hodgesDensity_gauss (x : Pos 3) : hodgesDensity (gaussDensity 3 1) x =
    10 / 3 * (‖x‖ ^ (2 * 2) * Real.exp (-(1 / 3) * ‖x‖ ^ 2)) -
      21 * (‖x‖ ^ (2 * 1) * Real.exp (-(1 / 3) * ‖x‖ ^ 2)) +
      36 * (‖x‖ ^ (2 * 0) * Real.exp (-(1 / 3) * ‖x‖ ^ 2)) := by
  rw [hodgesDensity, lap_gauss, norm_gradient_gauss one_pos, gaussDensity, ← Real.exp_mul,
    show -1 * ‖x‖ ^ 2 * (1 - 2 / (3 : ℕ)) = -(1 / 3) * ‖x‖ ^ 2 by push_cast; ring]
  push_cast
  ring

/-- The integrand of `T₄` for `e^{-a|x|²}` is a polynomial in `|x|²` times `e^{-a(1-2/d)|x|²}`. -/
theorem hodgesDensity_gauss_eq {a : ℝ} (ha : 0 < a) : ∃ c₀ c₁ c₂ : ℝ, ∀ x : Pos d,
    hodgesDensity (gaussDensity d a) x =
      c₂ * (‖x‖ ^ (2 * 2) * Real.exp (-(a * (1 - 2 / d)) * ‖x‖ ^ 2)) +
      c₁ * (‖x‖ ^ (2 * 1) * Real.exp (-(a * (1 - 2 / d)) * ‖x‖ ^ 2)) +
      c₀ * (‖x‖ ^ (2 * 0) * Real.exp (-(a * (1 - 2 / d)) * ‖x‖ ^ 2)) := by
  refine ⟨4 * a ^ 2 * d ^ 2, 8 * a ^ 3 * d * (((d : ℝ) + 6) / (2 * (d + 1))) - 16 * a ^ 3 * d,
    16 * a ^ 4 * (1 - ((d : ℝ) + 6) / (2 * (d + 1)) + 1 / d), fun x => ?_⟩
  rw [hodgesDensity, lap_gauss, norm_gradient_gauss ha, gaussDensity, ← Real.exp_mul,
    show -a * ‖x‖ ^ 2 * (1 - 2 / d) = -(a * (1 - 2 / d)) * ‖x‖ ^ 2 by ring]
  ring

/-- The integral in `T₄` converges for periodic densities, and for Gaussians if `d ≥ 3`. -/
theorem hodgesFinite : HodgesFinite := by
  refine ⟨fun d Λ ρ h => integrableOn_cell (continuous_hodgesDensity h.smooth h.pos),
    fun d hd a ha => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < a * (1 - 2 / d) := by
    have : (2 : ℝ) / d < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_pos ha (by linarith)
  obtain ⟨c₀, c₁, c₂, h⟩ := hodgesDensity_gauss_eq (d := d) ha
  rw [show hodgesDensity (gaussDensity d a) = _ from funext h]
  exact (((integrable_moment hb 2).const_mul _).add ((integrable_moment hb 1).const_mul _)).add
    ((integrable_moment hb 0).const_mul _)

/-- The value for `e^{-|x|²}`, `d = 3`. -/
theorem hodgesGaussian : HodgesGaussian := by
  have hb : (0 : ℝ) < 1 / 3 := by norm_num
  have h1 : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  have e1 : L0 3 ^ (2 / (3 : ℕ) : ℝ) = (6 * Real.pi ^ 2) ^ (-(2 / 3) : ℝ) := by
    rw [AtomicUnits.L0_three, one_div, Real.inv_rpow h1.le, Real.rpow_neg h1.le]; norm_num
  have i0 := (integrable_moment (d := 3) hb 0).const_mul 36
  have i1 := (integrable_moment (d := 3) hb 1).const_mul 21
  have i2 := (integrable_moment (d := 3) hb 2).const_mul (10 / 3)
  have g0 : Real.Gamma ((0 : ℕ) + 3 / 2) = √Real.pi / 2 := by
    rw [show ((0 : ℕ) + 3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have g1 : Real.Gamma ((1 : ℕ) + 3 / 2) = 3 / 4 * √Real.pi := by
    rw [show ((1 : ℕ) + 3 / 2 : ℝ) = ((0 : ℕ) + 3 / 2) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), g0]; norm_num; ring
  have g2 : Real.Gamma ((2 : ℕ) + 3 / 2) = 15 / 8 * √Real.pi := by
    rw [show ((2 : ℕ) + 3 / 2 : ℝ) = ((1 : ℕ) + 3 / 2) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), g1]; norm_num; ring
  have p (k : ℕ) : (1 / 3 : ℝ) ^ (-(k + 3 / 2) : ℝ) = 3 ^ k * 3 ^ (3 / 2 : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
      Real.rpow_add (by norm_num), Real.rpow_natCast]
  have e2 : (3 * Real.pi) ^ (3 / 2 : ℝ) = 3 ^ (3 / 2 : ℝ) * (Real.pi * √Real.pi) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [HodgesGaussian, hodgesCoeff, e1, Geom.cell, Measure.restrict_univ,
    integral_congr_ae (.of_forall hodgesDensity_gauss)]
  have i3 := i2.sub i1
  simp only [Pi.sub_def] at i3
  rw [integral_add i3 i0, integral_sub i2 i1]
  simp only [integral_const_mul]
  rw [integral_moment hb 0, integral_moment hb 1, integral_moment hb 2, p, p, p, g0, g1, g2, e2]
  push_cast
  ring

end NextOrder.Fourth.Checks

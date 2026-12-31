import Results.Wall.Virial.Div

/-! Package A42, helpers: Hardy's inequality for an affine map onto `ℝ³`, and the identity for a
Coulomb potential. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Vir

variable {m : ℕ} (L : Pos m →L[ℝ] E3) (b : E3)

/-- The zero set of a surjective affine map onto `ℝ³` is a null set. -/
theorem ae_ne_zero (hL : Function.Surjective L) : ∀ᵐ z : Pos m, L z + b ≠ 0 := by
  obtain ⟨z0, hz0⟩ := hL (-b)
  have hK : LinearMap.ker (L : Pos m →ₗ[ℝ] E3) ≠ ⊤ := by
    intro h
    obtain ⟨z, hz⟩ := hL (EuclideanSpace.single 0 1)
    have : z ∈ LinearMap.ker (L : Pos m →ₗ[ℝ] E3) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    have e : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = 0 := hz.symm.trans this
    have := congrArg norm e
    simp at this
  have h0 := Measure.addHaar_submodule (volume : Measure (Pos m)) _ hK
  rw [ae_iff]
  have e : {z : Pos m | ¬L z + b ≠ 0}
      = (fun z => -z0 + z) ⁻¹' (LinearMap.ker (L : Pos m →ₗ[ℝ] E3) : Set (Pos m)) := by
    ext z
    simp [LinearMap.mem_ker, map_add, map_neg, hz0]
    rw [add_comm]
  rw [e, measure_preimage_add]
  exact h0

/-- `(|Lz + b|² + e²)^{1/2}`. -/
def rho (e : ℝ) (z : Pos m) : ℝ := Real.sqrt (‖L z + b‖ ^ 2 + e ^ 2)

/-- `|Lz + b|²+ e²` is smooth. -/
theorem contDiff_sq (e : ℝ) : ContDiff ℝ ∞ fun z : Pos m => ‖L z + b‖ ^ 2 + e ^ 2 :=
  ((L.contDiff.add contDiff_const).norm_sq ℝ).add contDiff_const

/-- The derivative of `1 / rho` where it is defined. -/
theorem hasFDerivAt_rho_inv (e : ℝ) {z : Pos m} (h : ‖L z + b‖ ^ 2 + e ^ 2 ≠ 0) :
    HasFDerivAt (fun y => (rho L b e y)⁻¹)
      ((-((rho L b e z) ^ 3)⁻¹) • (innerSL ℝ (L z + b)).comp L) z := by
  have h1 : HasFDerivAt (fun y : Pos m => L y + b) L z := L.hasFDerivAt.add_const b
  have h2 := (h1.norm_sq.add_const (e ^ 2)).sqrt h
  have h3 := (hasDerivAt_inv (x := rho L b e z) (by
    unfold rho
    rw [Real.sqrt_ne_zero (by positivity)]
    exact h)).comp_hasFDerivAt z h2
  refine h3.congr_fderiv ?_
  have h4 : rho L b e z ≠ 0 := by
    unfold rho
    rw [Real.sqrt_ne_zero (by positivity)]
    exact h
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  unfold rho at h4 ⊢
  field_simp
  ring

/-- `1 / rho` is smooth for `e ≠ 0`. -/
theorem contDiff_rho_inv {e : ℝ} (he : e ≠ 0) : ContDiff ℝ ∞ fun z => (rho L b e z)⁻¹ := by
  have h : ∀ z : Pos m, ‖L z + b‖ ^ 2 + e ^ 2 ≠ 0 := fun z => by
    have : 0 < e ^ 2 := by positivity
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) this).ne'
  refine ((contDiff_sq L b e).sqrt h).inv fun z => ?_
  rw [Real.sqrt_ne_zero (by positivity)]
  exact h z

/-- `|Lz + b| ≤ rho`. -/
theorem norm_le_rho (e : ℝ) (z : Pos m) : ‖L z + b‖ ≤ rho L b e z := by
  refine Real.le_sqrt_of_sq_le ?_
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `|e| ≤ rho`. -/
theorem abs_le_rho (e : ℝ) (z : Pos m) : |e| ≤ rho L b e z := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `rho ≥ 0`. -/
theorem rho_nonneg (e : ℝ) (z : Pos m) : 0 ≤ rho L b e z := Real.sqrt_nonneg _

/-- `rho ^ 2`. -/
theorem rho_sq (e : ℝ) (z : Pos m) : rho L b e z ^ 2 = ‖L z + b‖ ^ 2 + e ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Hardy's inequality, regularised. -/
theorem hardy_reg (W : H2Fun m) (v : Fin 3 → Pos m)
    (hv : ∀ a, L (v a) = EuclideanSpace.single a 1) {e : ℝ} (he : 0 < e) :
    Integrable (fun z => ‖W.u z‖ ^ 2 / rho L b e z ^ 2) ∧
      ∫ z, ‖W.u z‖ ^ 2 / rho L b e z ^ 2
        ≤ 4 * ∑ a, ∫ z, ‖dalong W (v a) z‖ ^ 2 := by
  set h : Pos m → ℝ := fun z => ‖L z + b‖ ^ 2 + e ^ 2 with hh
  have h0 : ∀ z, 0 < h z := fun z => by
    have : 0 < e ^ 2 := by positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) this
  have he2 : ∀ z, e ^ 2 ≤ h z := fun z => le_add_of_nonneg_left (sq_nonneg _)
  have er : ∀ z, rho L b e z ^ 2 = h z := fun z => rho_sq L b e z
  simp only [er]
  set r : Fin 3 → Pos m → ℝ := fun a z => (L z + b) a with hr
  set V : Fin 3 → Pos m → ℝ := fun a z => r a z / h z with hV
  have sr : ∀ a, ContDiff ℝ ∞ (r a) := fun a =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) a).contDiff.comp (L.contDiff.add contDiff_const)
  have sV : ∀ a, ContDiff ℝ 1 (V a) := fun a =>
    ((sr a).div (contDiff_sq L b e) fun z => (h0 z).ne').of_le (by exact_mod_cast le_top)
  have rn : ∀ a z, |r a z| ≤ ‖L z + b‖ := fun a z => by
    simpa [hr, Real.norm_eq_abs] using PiLp.norm_apply_le (L z + b) a
  have rsq : ∀ a z, r a z ^ 2 ≤ h z := fun a z => by
    have : r a z ^ 2 ≤ ‖L z + b‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (rn a z) 2
    exact this.trans (le_add_of_nonneg_right (sq_nonneg _))
  have dV : ∀ a z, Dv (v a) (V a) z = 1 / h z - 2 * r a z ^ 2 / h z ^ 2 := by
    intro a z
    have d1 : HasFDerivAt (fun y : Pos m => L y + b) L z := L.hasFDerivAt.add_const b
    have d2 : HasFDerivAt (r a) ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) a).comp L) z :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) a).hasFDerivAt.comp z d1
    have d3 : HasFDerivAt h (2 • (innerSL ℝ (L z + b)).comp L) z :=
      d1.norm_sq.add_const (e ^ 2)
    have d4 := d2.mul ((hasDerivAt_inv (h0 z).ne').comp_hasFDerivAt z d3)
    have eV : V a = r a * (Inv.inv ∘ h) := by funext y; simp [hV, div_eq_mul_inv]
    have i : inner ℝ (L z + b) (EuclideanSpace.single a (1 : ℝ)) = r a z := by
      rw [EuclideanSpace.inner_single_right]
      simp [hr]
    unfold Dv
    rw [eV, d4.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hv, innerSL_apply_apply, i,
      PiLp.proj_apply, PiLp.single_apply, ite_true, smul_eq_mul, nsmul_eq_mul, Function.comp_apply,
      Nat.cast_ofNat]
    have := (h0 z).ne'
    field_simp
    ring
  have bV : ∀ a z, ‖V a z‖ ≤ (e ^ 2 + 1) / e ^ 2 := by
    intro a z
    have h1 : |r a z| ≤ h z + 1 := by
      have := rsq a z
      nlinarith [sq_abs (r a z), abs_nonneg (r a z), sq_nonneg (|r a z| - 1)]
    have e2 : 0 < e ^ 2 := by positivity
    rw [hV, Real.norm_eq_abs, abs_div, abs_of_pos (h0 z), div_le_div_iff₀ (h0 z) e2]
    have := he2 z
    nlinarith
  have bdV : ∀ a z, ‖Dv (v a) (V a) z‖ ≤ 3 / e ^ 2 := by
    intro a z
    have e2 : 0 < e ^ 2 := by positivity
    have a1 : 1 / h z ≤ 1 / e ^ 2 := one_div_le_one_div_of_le e2 (he2 z)
    have a2 : 2 * r a z ^ 2 / h z ^ 2 ≤ 2 / e ^ 2 := by
      have : 2 * r a z ^ 2 / h z ^ 2 ≤ 2 / h z := by
        rw [div_le_div_iff₀ (pow_pos (h0 z) 2) (h0 z)]
        have := mul_le_mul_of_nonneg_right (rsq a z) (h0 z).le
        nlinarith
      exact this.trans (div_le_div_of_nonneg_left (by norm_num) e2 (he2 z))
    have a3 : 0 ≤ 1 / h z := (one_div_pos.2 (h0 z)).le
    have a4 : 0 ≤ 2 * r a z ^ 2 / h z ^ 2 := by positivity
    rw [dV, Real.norm_eq_abs, abs_le]
    have : 3 / e ^ 2 = 1 / e ^ 2 + 2 / e ^ 2 := by ring
    have : (0 : ℝ) ≤ 1 / e ^ 2 := by positivity
    have : (0 : ℝ) ≤ 2 / e ^ 2 := by positivity
    constructor <;> linarith
  have mu := W.u_memLp
  have md := fun a => memLp_dalong W (v a)
  have iu : ∀ {c : Pos m → ℝ}, Continuous c → ∀ {C : ℝ}, (∀ z, ‖c z‖ ≤ C) →
      Integrable fun z => c z * ‖W.u z‖ ^ 2 := fun hc _ hC => integrable_coeff_sq hc hC mu
  have cdV : ∀ a, Continuous (Dv (v a) (V a)) := fun a =>
    ((sV a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun z => ‖W.u z‖ ^ 2 / h z := by
    have e2 : 0 < e ^ 2 := by positivity
    have := iu (c := fun z => (h z)⁻¹) ((contDiff_sq L b e).continuous.inv₀ fun z => (h0 z).ne')
      (C := (e ^ 2)⁻¹) fun z => by
        rw [norm_inv, Real.norm_of_nonneg (h0 z).le]
        exact inv_anti₀ e2 (he2 z)
    exact this.congr (ae_of_all _ fun z => by simp only [div_eq_inv_mul])
  refine ⟨i1, ?_⟩
  have iA : ∀ a, Integrable fun z => V a z
      * (2 * (dalong W (v a) z * starRingEnd ℂ (W.u z)).re) := by
    intro a
    have := (integrable_coeff_mul (sV a).continuous (bV a) (md a) mu).const_mul 2
    exact this.congr (ae_of_all _ fun z => by ring)
  have iB : ∀ a, Integrable fun z => Dv (v a) (V a) z * ‖W.u z‖ ^ 2 := fun a =>
    iu (cdV a) (bdV a)
  have idq : ∀ a, Integrable fun z => ‖dalong W (v a) z‖ ^ 2 := fun a =>
    (memLp_two_iff_integrable_sq_norm (md a).aestronglyMeasurable).1 (md a)
  have ibp := fun a => ibp_sq W (v a) (sV a) (bV a) (bdV a)
  have s1 : ∫ z, ‖W.u z‖ ^ 2 / h z ≤ ∑ a, ∫ z, Dv (v a) (V a) z * ‖W.u z‖ ^ 2 := by
    rw [← integral_finsetSum _ fun a _ => iB a]
    refine integral_mono i1 (integrable_finsetSum _ fun a _ => iB a) fun z => ?_
    simp only [← Finset.sum_mul]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have n : ∑ a, r a z ^ 2 = ‖L z + b‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    have t : ∑ a, Dv (v a) (V a) z = 3 / h z - 2 * ‖L z + b‖ ^ 2 / h z ^ 2 := by
      rw [← n]
      simp only [dV, Fin.sum_univ_three]
      ring
    have le : ‖L z + b‖ ^ 2 ≤ h z := le_add_of_nonneg_right (sq_nonneg _)
    have : 2 * ‖L z + b‖ ^ 2 / h z ^ 2 ≤ 2 / h z := by
      rw [div_le_div_iff₀ (pow_pos (h0 z) 2) (h0 z)]
      have := mul_le_mul_of_nonneg_right le (h0 z).le
      nlinarith
    have k : 3 / h z - 2 / h z = (h z)⁻¹ := by ring
    rw [t]
    linarith
  have s2 : ∑ a, ∫ z, Dv (v a) (V a) z * ‖W.u z‖ ^ 2
      ≤ (1 / 2) * (∫ z, ‖W.u z‖ ^ 2 / h z) + 2 * ∑ a, ∫ z, ‖dalong W (v a) z‖ ^ 2 := by
    have e1 : ∀ a, ∫ z, Dv (v a) (V a) z * ‖W.u z‖ ^ 2
        = ∫ z, -(V a z * (2 * (dalong W (v a) z * starRingEnd ℂ (W.u z)).re)) := by
      intro a
      rw [integral_neg, ibp a, neg_neg]
    simp only [e1]
    have iN : ∀ a, Integrable fun z =>
        -(V a z * (2 * (dalong W (v a) z * starRingEnd ℂ (W.u z)).re)) := fun a => (iA a).neg
    have iS : Integrable fun z => ∑ a, ‖dalong W (v a) z‖ ^ 2 :=
      integrable_finsetSum _ fun a _ => idq a
    rw [← integral_finsetSum _ fun a _ => iN a, ← integral_finsetSum _ fun a _ => idq a,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (iS.const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => iN a)
      ((i1.const_mul _).add (iS.const_mul _)) fun z => ?_
    have one : ∀ a, -(V a z * (2 * (dalong W (v a) z * starRingEnd ℂ (W.u z)).re))
        ≤ (1 / 2) * (V a z ^ 2 * ‖W.u z‖ ^ 2) + 2 * ‖dalong W (v a) z‖ ^ 2 := by
      intro a
      have k : |(dalong W (v a) z * starRingEnd ℂ (W.u z)).re|
          ≤ ‖dalong W (v a) z‖ * ‖W.u z‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      have k2 : -(V a z * (2 * (dalong W (v a) z * starRingEnd ℂ (W.u z)).re))
          ≤ 2 * (|V a z| * ‖W.u z‖) * ‖dalong W (v a) z‖ := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul_of_nonneg_left k (abs_nonneg (V a z))
        nlinarith
      nlinarith [sq_nonneg (|V a z| * ‖W.u z‖ - 2 * ‖dalong W (v a) z‖), sq_abs (V a z)]
    have vs : ∑ a, V a z ^ 2 ≤ (h z)⁻¹ := by
      have n : ∑ a, r a z ^ 2 = ‖L z + b‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      simp only [hV, div_pow]
      rw [← Finset.sum_div, n, inv_eq_one_div, div_le_div_iff₀ (pow_pos (h0 z) 2) (h0 z)]
      have le : ‖L z + b‖ ^ 2 ≤ h z := le_add_of_nonneg_right (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right le (h0 z).le
      nlinarith
    refine (Finset.sum_le_sum fun a _ => one a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right vs (sq_nonneg _)
  have := s1.trans s2
  linarith

/-- `|u| / |Lz + b|` is in `L²` for `u ∈ H²`. -/
theorem memLp_hardy_affine (W : H2Fun m) (hL : Function.Surjective L) :
    MemLp (fun z => ‖W.u z‖ * ‖L z + b‖⁻¹) 2 volume := by
  choose v hv using fun a : Fin 3 => hL (EuclideanSpace.single a 1)
  have m1 : AEStronglyMeasurable (fun z => ‖W.u z‖ * ‖L z + b‖⁻¹) volume := by
    have c : Measurable fun z : Pos m => ‖L z + b‖⁻¹ :=
      ((L.continuous.add continuous_const).norm.measurable).inv
    exact W.u_memLp.aestronglyMeasurable.norm.mul c.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm m1]
  set F : ℕ → Pos m → ℝ := fun n z => ‖W.u z‖ ^ 2 / rho L b (1 / ((n : ℝ) + 1)) z ^ 2 with hF
  set f : Pos m → ℝ := fun z => ‖‖W.u z‖ * ‖L z + b‖⁻¹‖ ^ 2 with hf
  have eps : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have reg := fun n : ℕ => hardy_reg L b W v hv (eps n)
  have iF : ∀ n, Integrable (F n) volume := fun n => (reg n).1
  have F0 : ∀ n, 0 ≤ᵐ[volume] F n := fun n =>
    ae_of_all _ fun z => div_nonneg (sq_nonneg ‖W.u z‖) (sq_nonneg _)
  have FK : ∀ n, ∫ z, F n z ≤ 4 * ∑ a : Fin 3, ∫ z, ‖dalong W (v a) z‖ ^ 2 := fun n => (reg n).2
  have mf : AEStronglyMeasurable f volume := m1.norm.pow 2
  have f0 : 0 ≤ᵐ[volume] f := ae_of_all _ fun z => sq_nonneg _
  have lim : ∀ᵐ z, f z = 0 ∨ Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [ae_ne_zero L b hL] with z hz
    right
    have e : f z = ‖W.u z‖ ^ 2 / ‖L z + b‖ ^ 2 := by
      change ‖‖W.u z‖ * ‖L z + b‖⁻¹‖ ^ 2 = _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))),
        mul_pow, inv_pow, div_eq_mul_inv]
    have eF : (fun n => F n z)
        = fun n : ℕ => ‖W.u z‖ ^ 2 / (‖L z + b‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := by
      funext n
      change ‖W.u z‖ ^ 2 / rho L b (1 / ((n : ℝ) + 1)) z ^ 2 = _
      rw [rho_sq]
    rw [e, eF]
    have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_add (‖L z + b‖ ^ 2)
    have e2 : ‖L z + b‖ ^ 2 + (0 : ℝ) ^ 2 = ‖L z + b‖ ^ 2 := by ring
    rw [e2] at t
    exact tendsto_const_nhds.div t (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))
  exact (D69N.integrable_and_integral_le_of_ae_tendsto iF F0 FK mf f0 lim).1

/-- The identity for a Coulomb potential. -/
theorem pot_core (W : H2Fun m) {B : Pos m → ℝ} {X : Ix m → Pos m → ℝ} (hB : Bd 3 B)
    (hX : ∀ l, Bd 3 (X l)) (hL : Function.Surjective L) :
    2 * (∫ z, (((B z * cou (L z + b) : ℝ) : ℂ) * W.u z * starRingEnd ℂ
        (2 * (∑ l, (X l z : ℂ) * W.d l.1 l.2 z) + (dvc X z : ℂ) * W.u z)).re)
      = -(2 * ∫ z, (∑ l, X l z * Dv (ev l) (fun y => B y * cou (L y + b)) z)
          * ‖W.u z‖ ^ 2) := by
  set U : Pos m → ℝ := fun z => B z * cou (L z + b) with hU
  set U' : Ix m → Pos m → ℝ := fun l z => Dv (ev l) B z * ‖L z + b‖⁻¹
    - B z * (inner ℝ (L z + b) (L (ev l)) * (‖L z + b‖ ^ 3)⁻¹) with hU'
  have eU : ∀ z, U z = B z * ‖L z + b‖⁻¹ := fun z => by simp [hU, cou]
  -- the derivative of the potential away from the pole
  have dU : ∀ l z, L z + b ≠ 0 → Dv (ev l) U z = U' l z := by
    intro l z hz
    have e0 : ∀ y, rho L b 0 y = ‖L y + b‖ := fun y => by
      unfold rho
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have hz' : ‖L z + b‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
      rw [zero_pow two_ne_zero, add_zero]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
    have e1 : U = B * fun y => (rho L b 0 y)⁻¹ := by
      funext y
      simp [eU, e0]
    have d := (hB.diff z).hasFDerivAt.mul (hasFDerivAt_rho_inv L b 0 hz')
    unfold Dv
    rw [e1, d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, e0, hU', Dv]
    ring
  have hz := ae_ne_zero L b hL
  have mu := W.u_memLp
  have hardy := memLp_hardy_affine L b W hL
  -- majorants
  have mnu : MemLp (fun z => ‖W.u z‖) 2 volume := mu.norm
  have k1 : Integrable fun z => ‖W.u z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹) := mnu.integrable_mul hardy
  have k2 : Integrable fun z => (‖W.u z‖ * ‖L z + b‖⁻¹) * (‖W.u z‖ * ‖L z + b‖⁻¹) :=
    hardy.integrable_mul hardy
  have k3 : ∀ l : Ix m, Integrable fun z => ‖W.d l.1 l.2 z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹) :=
    fun l => (W.d_memLp l.1 l.2).norm.integrable_mul hardy
  have mr : AEStronglyMeasurable (fun z => ‖L z + b‖⁻¹) volume :=
    (((L.continuous.add continuous_const).norm.measurable).inv).aestronglyMeasurable
  have mB : AEStronglyMeasurable B volume := hB.continuous.aestronglyMeasurable
  have mU : AEStronglyMeasurable U volume := by
    have : AEStronglyMeasurable (fun z => B z * ‖L z + b‖⁻¹) volume := mB.mul mr
    exact this.congr (ae_of_all _ fun z => (eU z).symm)
  have mX : ∀ l, AEStronglyMeasurable (X l) volume := fun l =>
    (hX l).continuous.aestronglyMeasurable
  have mP : ∀ l : Ix m, AEStronglyMeasurable
      (fun z => 2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re) volume := by
    intro l
    have hc : MemLp (fun z => starRingEnd ℂ (W.u z)) 2 volume := MemLp.star mu
    exact (((W.d_memLp l.1 l.2).integrable_mul hc).re.const_mul 2).aestronglyMeasurable
  have msq : AEStronglyMeasurable (fun z => ‖W.u z‖ ^ 2) volume :=
    mu.aestronglyMeasurable.norm.pow 2
  have mU' : ∀ l, AEStronglyMeasurable (U' l) volume := by
    intro l
    have a : AEStronglyMeasurable (Dv (ev l) B) volume :=
      (hB.dv (k := 2) (ev l)).continuous.aestronglyMeasurable
    have c : AEStronglyMeasurable (fun z => inner ℝ (L z + b) (L (ev l))) volume :=
      ((L.continuous.add continuous_const).inner continuous_const).aestronglyMeasurable
    have e : AEStronglyMeasurable (fun z => (‖L z + b‖ ^ 3)⁻¹) volume :=
      ((((L.continuous.add continuous_const).norm.pow 3).measurable).inv).aestronglyMeasurable
    exact (a.mul mr).sub (mB.mul (c.mul e))
  -- bounds of the coefficients
  obtain ⟨CB, hCB⟩ := hB.bound
  have CB0 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0)
  have data : ∀ l : Ix m, ∃ CX CX' CB' : ℝ, 0 ≤ CX ∧ 0 ≤ CX' ∧ 0 ≤ CB' ∧ (∀ z, |X l z| ≤ CX) ∧
      (∀ z, |Dv (ev l) (X l) z| ≤ CX') ∧ ∀ z, |Dv (ev l) B z| ≤ CB' := by
    intro l
    obtain ⟨a, ha⟩ := (hX l).bound
    obtain ⟨c, hc⟩ := ((hX l).dv (k := 2) (ev l)).bound
    obtain ⟨d, hd⟩ := (hB.dv (k := 2) (ev l)).bound
    exact ⟨a, c, d, (norm_nonneg _).trans (ha 0), (norm_nonneg _).trans (hc 0),
      (norm_nonneg _).trans (hd 0), ha, hc, hd⟩
  choose CX CX' CB' CX0 CX'0 CB'0 hCX hCX' hCB' using data
  have norm_ev : ∀ l : Ix m, ‖L (ev l)‖ ≤ ‖L‖ := fun l => by
    refine (L.le_opNorm _).trans ?_
    rw [show ‖ev l‖ = 1 from Reg.norm_basis l.1 l.2, mul_one]
  have rinv : ∀ z : Pos m, 0 ≤ ‖L z + b‖⁻¹ := fun z => inv_nonneg.2 (norm_nonneg _)
  -- the three kinds of bounds, uniform in the regularisation
  have boundA : ∀ (l : Ix m) z (s : ℝ), 0 ≤ s → s ≤ ‖L z + b‖⁻¹ →
      ‖B z * s * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re)‖
        ≤ CB * CX l * 2 * (‖W.d l.1 l.2 z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹)) := by
    intro l z s s0 s1
    have k : |(W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re| ≤ ‖W.d l.1 l.2 z‖ * ‖W.u z‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have b1 : |B z| ≤ CB := hCB z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg s0]
    have c1 : |B z| * s * |X l z| ≤ CB * ‖L z + b‖⁻¹ * CX l :=
      mul_le_mul (mul_le_mul b1 s1 s0 CB0) (hCX l z) (abs_nonneg _) (mul_nonneg CB0 (rinv z))
    refine (mul_le_mul c1 (mul_le_mul_of_nonneg_left k zero_le_two)
      (mul_nonneg zero_le_two (abs_nonneg _))
      (mul_nonneg (mul_nonneg CB0 (rinv z)) (CX0 l))).trans_eq ?_
    ring
  have boundC : ∀ (l : Ix m) z (s : ℝ), 0 ≤ s → s ≤ ‖L z + b‖⁻¹ →
      ‖B z * s * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2‖
        ≤ CB * CX' l * (‖W.u z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹)) := by
    intro l z s s0 s1
    have b1 : |B z| ≤ CB := hCB z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg s0,
      abs_of_nonneg (sq_nonneg ‖W.u z‖)]
    have c1 : |B z| * s * |Dv (ev l) (X l) z| ≤ CB * ‖L z + b‖⁻¹ * CX' l :=
      mul_le_mul (mul_le_mul b1 s1 s0 CB0) (hCX' l z) (abs_nonneg _) (mul_nonneg CB0 (rinv z))
    refine (mul_le_mul_of_nonneg_right c1 (sq_nonneg _)).trans_eq ?_
    ring
  have boundB : ∀ (l : Ix m) z (s t : ℝ), 0 ≤ s → s ≤ ‖L z + b‖⁻¹ → 0 ≤ t →
      t ≤ (‖L z + b‖ ^ 3)⁻¹ → L z + b ≠ 0 →
      ‖(Dv (ev l) B z * s - B z * (inner ℝ (L z + b) (L (ev l)) * t)) * X l z * ‖W.u z‖ ^ 2‖
        ≤ CB' l * CX l * (‖W.u z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹))
          + CB * ‖L‖ * CX l * ((‖W.u z‖ * ‖L z + b‖⁻¹) * (‖W.u z‖ * ‖L z + b‖⁻¹)) := by
    intro l z s t s0 s1 t0 t1 hr
    have rp : 0 < ‖L z + b‖ := norm_pos_iff.2 hr
    have b1 : |B z| ≤ CB := hCB z
    have i1 : |inner ℝ (L z + b) (L (ev l))| ≤ ‖L z + b‖ * ‖L‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_ev l) (norm_nonneg _))
    have i2 : |inner ℝ (L z + b) (L (ev l)) * t| ≤ ‖L‖ * (‖L z + b‖⁻¹) ^ 2 := by
      rw [abs_mul, abs_of_nonneg t0]
      refine (mul_le_mul i1 t1 t0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
      field_simp
    have a1 : |Dv (ev l) B z * s| ≤ CB' l * ‖L z + b‖⁻¹ := by
      rw [abs_mul, abs_of_nonneg s0]
      exact mul_le_mul (hCB' l z) s1 s0 (CB'0 l)
    have a2 : |B z * (inner ℝ (L z + b) (L (ev l)) * t)|
        ≤ CB * (‖L‖ * (‖L z + b‖⁻¹) ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul b1 i2 (abs_nonneg _) CB0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖W.u z‖)]
    have c1 : |Dv (ev l) B z * s - B z * (inner ℝ (L z + b) (L (ev l)) * t)| * |X l z|
        ≤ (CB' l * ‖L z + b‖⁻¹ + CB * (‖L‖ * (‖L z + b‖⁻¹) ^ 2)) * CX l :=
      mul_le_mul ((abs_sub _ _).trans (add_le_add a1 a2)) (hCX l z) (abs_nonneg _)
        (add_nonneg (mul_nonneg (CB'0 l) (rinv z))
          (mul_nonneg CB0 (mul_nonneg (norm_nonneg _) (sq_nonneg _))))
    refine (mul_le_mul_of_nonneg_right c1 (sq_nonneg _)).trans_eq ?_
    ring
  have gA : ∀ l : Ix m, Integrable fun z =>
      CB * CX l * 2 * (‖W.d l.1 l.2 z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹)) := fun l => (k3 l).const_mul _
  have gC : ∀ l : Ix m, Integrable fun z =>
      CB * CX' l * (‖W.u z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹)) := fun l => k1.const_mul _
  have gB : ∀ l : Ix m, Integrable fun z =>
      CB' l * CX l * (‖W.u z‖ * (‖W.u z‖ * ‖L z + b‖⁻¹))
        + CB * ‖L‖ * CX l * ((‖W.u z‖ * ‖L z + b‖⁻¹) * (‖W.u z‖ * ‖L z + b‖⁻¹)) :=
    fun l => (k1.const_mul _).add (k2.const_mul _)
  have ia : ∀ l : Ix m, Integrable fun z => U z * X l z
      * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re) := by
    intro l
    refine (gA l).mono' ((mU.mul (mX l)).mul (mP l)) (ae_of_all _ fun z => ?_)
    rw [eU]
    exact boundA l z _ (rinv z) le_rfl
  have ic : ∀ l : Ix m, Integrable fun z => U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2 := by
    intro l
    refine (gC l).mono' ((mU.mul
      ((hX l).dv (k := 2) (ev l)).continuous.aestronglyMeasurable).mul msq)
      (ae_of_all _ fun z => ?_)
    rw [eU]
    exact boundC l z _ (rinv z) le_rfl
  have ib : ∀ l : Ix m, Integrable fun z => U' l z * X l z * ‖W.u z‖ ^ 2 := by
    intro l
    refine (gB l).mono' (((mU' l).mul (mX l)).mul msq) ?_
    filter_upwards [hz] with z hr
    exact boundB l z _ _ (rinv z) le_rfl (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)) le_rfl hr
  have main := virial_core W X U U' ia ib ic (fun l => ?_)
  · rw [main]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hz] with z hr
    have e : ∀ l, U' l z = Dv (ev l) U z := fun l => (dU l z hr).symm
    simp only [e]
  -- the integration by parts, by regularisation
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  set s : ℕ → Pos m → ℝ := fun n z => (rho L b (e n) z)⁻¹ with hs
  set t : ℕ → Pos m → ℝ := fun n z => (rho L b (e n) z ^ 3)⁻¹ with ht
  have s0 : ∀ n z, 0 ≤ s n z := fun n z => inv_nonneg.2 (rho_nonneg _ _ _ _)
  have t0 : ∀ n z, 0 ≤ t n z := fun n z => inv_nonneg.2 (pow_nonneg (rho_nonneg _ _ _ _) _)
  have s1 : ∀ n z, L z + b ≠ 0 → s n z ≤ ‖L z + b‖⁻¹ := fun n z hr =>
    inv_anti₀ (norm_pos_iff.2 hr) (norm_le_rho L b _ z)
  have t1 : ∀ n z, L z + b ≠ 0 → t n z ≤ (‖L z + b‖ ^ 3)⁻¹ := fun n z hr =>
    inv_anti₀ (pow_pos (norm_pos_iff.2 hr) 3)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_rho L b _ z) 3)
  have ss : ∀ n z, s n z ≤ (e n)⁻¹ := fun n z =>
    inv_anti₀ (e0 n) ((le_abs_self _).trans (abs_le_rho L b _ z))
  have ss3 : ∀ n z, ‖L z + b‖ * t n z ≤ ((e n)⁻¹) ^ 2 := by
    intro n z
    have rp : 0 < rho L b (e n) z := lt_of_lt_of_le (e0 n)
      ((le_abs_self _).trans (abs_le_rho L b _ z))
    have a : ‖L z + b‖ * t n z ≤ rho L b (e n) z * t n z :=
      mul_le_mul_of_nonneg_right (norm_le_rho L b _ z) (t0 n z)
    have c : rho L b (e n) z * t n z = (s n z) ^ 2 := by
      simp only [hs, ht]
      field_simp
    exact a.trans (c.le.trans (pow_le_pow_left₀ (s0 n z) (ss n z) 2))
  have sU : ∀ n l, ContDiff ℝ ∞ fun z => B z * s n z * X l z := fun n l =>
    (hB.1.mul (contDiff_rho_inv L b (e0 n).ne')).mul (hX l).1
  have dUn : ∀ n l z, Dv (ev l) (fun y => B y * s n y * X l y) z
      = (Dv (ev l) B z * s n z - B z * (inner ℝ (L z + b) (L (ev l)) * t n z)) * X l z
        + B z * s n z * Dv (ev l) (X l) z := by
    intro n l z
    have pos : ‖L z + b‖ ^ 2 + (e n) ^ 2 ≠ 0 := by
      have : 0 < (e n) ^ 2 := pow_pos (e0 n) 2
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) this).ne'
    have d := ((hB.diff z).hasFDerivAt.mul (hasFDerivAt_rho_inv L b (e n) pos)).mul
      ((hX l).diff z).hasFDerivAt
    have ef : (fun y => B y * s n y * X l y)
        = (B * fun y => (rho L b (e n) y)⁻¹) * X l := rfl
    unfold Dv
    rw [ef, d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, Pi.mul_apply, hs, ht]
    ring
  have bV : ∀ n z, ‖B z * s n z * X l z‖ ≤ CB * (e n)⁻¹ * CX l := by
    intro n z
    have b1 : |B z| ≤ CB := hCB z
    have en : 0 ≤ (e n)⁻¹ := inv_nonneg.2 (e0 n).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (s0 n z)]
    exact mul_le_mul (mul_le_mul b1 (ss n z) (s0 n z) CB0) (hCX l z) (abs_nonneg _)
      (mul_nonneg CB0 en)
  have bdV : ∀ n z, ‖Dv (ev l) (fun y => B y * s n y * X l y) z‖
      ≤ (CB' l * (e n)⁻¹ + CB * (‖L‖ * ((e n)⁻¹) ^ 2)) * CX l + CB * (e n)⁻¹ * CX' l := by
    intro n z
    have en : 0 ≤ (e n)⁻¹ := inv_nonneg.2 (e0 n).le
    have b1 : |B z| ≤ CB := hCB z
    have a1 : |Dv (ev l) B z * s n z| ≤ CB' l * (e n)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (s0 n z)]
      exact mul_le_mul (hCB' l z) (ss n z) (s0 n z) (CB'0 l)
    have a2 : |B z * (inner ℝ (L z + b) (L (ev l)) * t n z)| ≤ CB * (‖L‖ * ((e n)⁻¹) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (t0 n z)]
      refine mul_le_mul b1 ?_ (mul_nonneg (abs_nonneg _) (t0 n z)) CB0
      have i1 : |inner ℝ (L z + b) (L (ev l))| ≤ ‖L‖ * ‖L z + b‖ := by
        rw [mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_ev l) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_right i1 (t0 n z)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ss3 n z) (norm_nonneg _)
    have a3 : |B z * s n z * Dv (ev l) (X l) z| ≤ CB * (e n)⁻¹ * CX' l := by
      rw [abs_mul, abs_mul, abs_of_nonneg (s0 n z)]
      exact mul_le_mul (mul_le_mul b1 (ss n z) (s0 n z) CB0) (hCX' l z) (abs_nonneg _)
        (mul_nonneg CB0 en)
    rw [dUn, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ a3)
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add a1 a2)) (hCX l z) (abs_nonneg _)
      (add_nonneg (mul_nonneg (CB'0 l) en)
        (mul_nonneg CB0 (mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  have key : ∀ n, ∫ z, B z * s n z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re)
      = -∫ z, ((Dv (ev l) B z * s n z - B z * (inner ℝ (L z + b) (L (ev l)) * t n z)) * X l z
            * ‖W.u z‖ ^ 2 + B z * s n z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2) := by
    intro n
    have h := ibp_sq W (ev l) (V := fun z => B z * s n z * X l z)
      ((sU n l).of_le (by exact_mod_cast le_top)) (bV n) (bdV n)
    simp only [dalong_ev] at h
    rw [h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dUn]
    ring
  -- limits
  have ms : ∀ n, AEStronglyMeasurable (s n) volume := fun n =>
    (contDiff_rho_inv L b (e0 n).ne').continuous.aestronglyMeasurable
  have mt : ∀ n, AEStronglyMeasurable (t n) volume := by
    intro n
    have : t n = fun z => (s n z) ^ 3 := by funext z; simp only [hs, ht, inv_pow]
    rw [this]
    exact (ms n).pow 3
  have lrho : ∀ z, Tendsto (fun n => rho L b (e n) z) atTop (𝓝 ‖L z + b‖) := by
    intro z
    have a := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_add (‖L z + b‖ ^ 2)
    rw [zero_pow two_ne_zero, add_zero] at a
    have c := a.sqrt
    rwa [Real.sqrt_sq (norm_nonneg _)] at c
  have ls : ∀ z, L z + b ≠ 0 → Tendsto (fun n => s n z) atTop (𝓝 ‖L z + b‖⁻¹) := fun z hr =>
    (lrho z).inv₀ (norm_ne_zero_iff.2 hr)
  have lt' : ∀ z, L z + b ≠ 0 → Tendsto (fun n => t n z) atTop (𝓝 (‖L z + b‖ ^ 3)⁻¹) :=
    fun z hr => ((lrho z).pow 3).inv₀ (pow_ne_zero 3 (norm_ne_zero_iff.2 hr))
  have limA : Tendsto (fun n => ∫ z, B z * s n z * X l z
        * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re)) atTop
      (𝓝 (∫ z, U z * X l z * (2 * (W.d l.1 l.2 z * starRingEnd ℂ (W.u z)).re))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((mB.mul (ms n)).mul (mX l)).mul (mP l)) (gA l) (fun n => ?_) ?_
    · filter_upwards [hz] with z hr
      exact boundA l z _ (s0 n z) (s1 n z hr)
    · filter_upwards [hz] with z hr
      rw [eU]
      exact (((ls z hr).const_mul _).mul_const _).mul_const _
  have limB : Tendsto (fun n => ∫ z,
        ((Dv (ev l) B z * s n z - B z * (inner ℝ (L z + b) (L (ev l)) * t n z)) * X l z
          * ‖W.u z‖ ^ 2 + B z * s n z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2)) atTop
      (𝓝 (∫ z, (U' l z * X l z * ‖W.u z‖ ^ 2 + U z * Dv (ev l) (X l) z * ‖W.u z‖ ^ 2))) := by
    have a : AEStronglyMeasurable (Dv (ev l) B) volume :=
      (hB.dv (k := 2) (ev l)).continuous.aestronglyMeasurable
    have c : AEStronglyMeasurable (fun z => inner ℝ (L z + b) (L (ev l))) volume :=
      ((L.continuous.add continuous_const).inner continuous_const).aestronglyMeasurable
    have d : AEStronglyMeasurable (Dv (ev l) (X l)) volume :=
      ((hX l).dv (k := 2) (ev l)).continuous.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((((a.mul (ms n)).sub (mB.mul (c.mul (mt n)))).mul (mX l)).mul msq).add
        (((mB.mul (ms n)).mul d).mul msq)) ((gB l).add (gC l)) (fun n => ?_) ?_
    · filter_upwards [hz] with z hr
      exact (norm_add_le _ _).trans (add_le_add
        (boundB l z _ _ (s0 n z) (s1 n z hr) (t0 n z) (t1 n z hr) hr)
        (boundC l z _ (s0 n z) (s1 n z hr)))
    · filter_upwards [hz] with z hr
      rw [eU]
      refine Tendsto.add ?_ ((((ls z hr).const_mul _).mul_const _).mul_const _)
      exact ((((ls z hr).const_mul _).sub (((lt' z hr).const_mul _).const_mul _)).mul_const
        _).mul_const _
  exact tendsto_nhds_unique (limA.congr key) limB.neg

end Results.Wall.Vir

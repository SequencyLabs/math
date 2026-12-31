import Results.DiluteGas.Defs
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian densities on `(ℝ³)^N` in an orthonormal basis, and their moments. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Gauss

/-- Index of the coordinates. -/
abbrev Ix (N : ℕ) : Type := Fin N × Fin 3

/-- An orthonormal basis of the coordinate space. -/
abbrev Basis (N : ℕ) : Type := OrthonormalBasis (Ix N) ℝ (EuclideanSpace ℝ (Ix N))

variable {N : ℕ} (b : Basis N)

/-- The coordinates of `x` in the basis `b`. -/
def coord (k : Ix N) (x : Pos N) : ℝ := ∑ p : Ix N, b k p * x p.1 p.2

/-- The configuration with coordinates `y`. -/
def xOf (y : Ix N → ℝ) : Pos N := fun j => WithLp.toLp 2 fun a => ∑ k, y k * b k (j, a)

theorem xOf_apply (y : Ix N → ℝ) (j : Fin N) (a : Fin 3) :
    xOf b y j a = ∑ k, y k * b k (j, a) := rfl

/-- Flattening as a measurable equivalence. -/
def flat (N : ℕ) : Pos N ≃ᵐ (Ix N → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin N => (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm

theorem flat_apply (x : Pos N) (p : Ix N) : flat N x p = x p.1 p.2 := rfl

theorem measurePreserving_flat : MeasurePreserving (flat N) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin N => (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm) :=
    measurePreserving_pi (fun _ : Fin N => (volume : Measure E3))
      (fun _ : Fin N => (volume : Measure (Fin 3 → ℝ))) fun _ => PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm := by
    refine ⟨(MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm.measurable, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : Ix N => (volume : Measure ℝ)) fun s hs => ?_).symm.trans
      (volume_pi (α := fun _ : Ix N => ℝ)).symm
    rw [MeasurableEquiv.map_apply]
    have e : (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm ⁻¹' Set.univ.pi s
        = Set.univ.pi fun j => Set.univ.pi fun a => s (j, a) := by
      ext f
      simp [Set.mem_pi, Function.uncurry]
    rw [e, volume_pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun j _ => volume_pi_pi _
  exact h1.trans h2

/-- The coordinates in `b` as a measurable equivalence. -/
def chart : Pos N ≃ᵐ (Ix N → ℝ) :=
  (flat N).trans <| (MeasurableEquiv.toLp 2 (Ix N → ℝ)).trans <|
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Ix N → ℝ)).symm

theorem chart_apply (x : Pos N) (k : Ix N) : chart b x k = coord b k x := by
  change b.repr (WithLp.toLp 2 (flat N x)) k = _
  rw [b.repr_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [flat_apply, mul_comm]

theorem measurePreserving_chart : MeasurePreserving (chart b) :=
  measurePreserving_flat.trans <| (PiLp.volume_preserving_toLp (Ix N)).trans <|
    b.repr.measurePreserving.trans (PiLp.volume_preserving_ofLp (Ix N))

theorem sum_basis_mul (p q : Ix N) : ∑ k, b k p * b k q = if p = q then 1 else 0 := by
  have h := b.sum_inner_mul_inner (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    Pi.single_apply, eq_comm] using h

theorem sum_basis_mul' (k l : Ix N) : ∑ p, b k p * b l p = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 b.orthonormal k l
  rw [PiLp.inner_apply] at h
  simpa [mul_comm] using h

/-- Parseval for the rows: `∑_p (∑_k c_k b_k p)² = ∑_k c_k²`. -/
theorem sum_sq_comb (c : Ix N → ℝ) : ∑ p, (∑ k, c k * b k p) ^ 2 = ∑ k, c k ^ 2 := by
  calc ∑ p, (∑ k, c k * b k p) ^ 2 = ∑ p, ∑ k, ∑ l, c k * c l * (b k p * b l p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, c k * c l * ∑ p, b k p * b l p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    _ = ∑ k, c k ^ 2 := by
        simp [sum_basis_mul', sq]

theorem xOf_chart (x : Pos N) : xOf b (chart b x) = x := by
  funext j
  ext a
  rw [xOf_apply]
  simp only [chart_apply, coord, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ p : Ix N, ∑ k, b k p * x p.1 p.2 * b k (j, a)
      = x p.1 p.2 * if p = (j, a) then 1 else 0 := fun p => by
    rw [← sum_basis_mul b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp [this]

theorem chart_symm (y : Ix N → ℝ) : (chart b).symm y = xOf b y := by
  conv_rhs => rw [← (chart b).apply_symm_apply y]
  rw [xOf_chart]

/-! ## The density -/

variable (v : Ix N → ℝ)

/-- The square root of the Gaussian density with variance `v k` in the direction `b k`. -/
def phi (x : Pos N) : ℝ :=
  (∏ k, √(√(2 * Real.pi * v k))⁻¹) * Real.exp (-∑ k, coord b k x ^ 2 / (4 * v k))

/-- The product Gaussian measure in the coordinates. -/
def gam : Measure (Ix N → ℝ) := Measure.pi fun k => gaussianReal 0 (v k).toNNReal

instance : IsProbabilityMeasure (gam v) := by unfold gam; infer_instance

variable {v}

theorem phi_pos (hv : ∀ k, 0 < v k) (x : Pos N) : 0 < phi b v x := by
  refine mul_pos (Finset.prod_pos fun k _ => ?_) (Real.exp_pos _)
  have := hv k
  positivity

theorem contDiff_coord (k : Ix N) : ContDiff ℝ ∞ (coord b k) :=
  ContDiff.sum fun p _ => contDiff_const.mul <|
    (contDiff_piLp_apply 2 (𝕜 := ℝ) (i := p.2)).comp
      (contDiff_apply ℝ (fun _ : Fin N => E3) p.1)

theorem contDiff_phi : ContDiff ℝ ∞ (phi b v) :=
  contDiff_const.mul <| (ContDiff.sum fun k _ =>
    ((contDiff_coord b k).pow 2).div_const _).neg.exp

theorem phi_sq (hv : ∀ k, 0 < v k) (x : Pos N) :
    phi b v x ^ 2 = ∏ k, gaussianPDFReal 0 (v k).toNNReal (coord b k x) := by
  have h : Real.exp (-∑ k, coord b k x ^ 2 / (4 * v k)) ^ 2
      = ∏ k, Real.exp (-(coord b k x - 0) ^ 2 / (2 * v k)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hv k).ne'
    field_simp
    ring
  rw [phi, mul_pow, ← Finset.prod_pow, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gaussianPDFReal, Real.coe_toNNReal _ (hv k).le, Real.sq_sqrt (by positivity)]

theorem gam_eq_withDensity (hv : ∀ k, 0 < v k) :
    gam v = volume.withDensity
      fun y => ENNReal.ofReal (∏ k, gaussianPDFReal 0 (v k).toNNReal (y k)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hint : Integrable fun y : Ix N → ℝ => ∏ k, gaussianPDFReal 0 (v k).toNNReal (y k) :=
    Integrable.fintype_prod_dep fun k => integrable_gaussianPDFReal _ _
  have h0 : ∀ y : Ix N → ℝ, 0 ≤ ∏ k, gaussianPDFReal 0 (v k).toNNReal (y k) := fun y =>
    Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _
  have hind : (Set.univ.pi s).indicator
      (fun y : Ix N → ℝ => ∏ k, gaussianPDFReal 0 (v k).toNNReal (y k))
      = fun y => ∏ k, (s k).indicator (gaussianPDFReal 0 (v k).toNNReal) (y k) := by
    funext y
    by_cases h : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun k _ =>
        (Set.indicator_of_mem (h k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ h0), ← integral_indicator hS, hind,
    integral_fintype_prod_volume_eq_prod
      (f := fun k => (s k).indicator (gaussianPDFReal 0 (v k).toNNReal)),
    ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg fun t =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [integral_indicator (hs k), gaussianReal_apply_eq_integral]
  exact (Real.toNNReal_pos.2 (hv k)).ne'

theorem integrable_mul_phi_sq (hv : ∀ k, 0 < v k) (F : Pos N → ℝ) :
    Integrable (fun x => F x * phi b v x ^ 2) ↔ Integrable (fun y => F (xOf b y)) (gam v) := by
  rw [gam_eq_withDensity hv, integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← (measurePreserving_chart b).integrable_comp_emb (chart b).measurableEmbedding]
  refine iff_of_eq (congrArg (fun f => Integrable f volume) (funext fun x => ?_))
  have h0 : 0 ≤ ∏ k, gaussianPDFReal 0 (v k).toNNReal (chart b x k) :=
    Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _
  simp only [chart_apply] at h0
  simp only [Function.comp_apply, xOf_chart, phi_sq b hv, chart_apply, ENNReal.toReal_ofReal h0]

theorem integral_mul_phi_sq (hv : ∀ k, 0 < v k) (F : Pos N → ℝ) :
    ∫ x, F x * phi b v x ^ 2 = ∫ y, F (xOf b y) ∂gam v := by
  rw [gam_eq_withDensity hv, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← (measurePreserving_chart b).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ ∏ k, gaussianPDFReal 0 (v k).toNNReal (chart b x k) :=
    Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _
  simp only [chart_apply] at h0
  simp only [xOf_chart, phi_sq b hv, chart_apply, smul_eq_mul, ENNReal.toReal_ofReal h0, mul_comm]

/-! ## Moments in the coordinates -/

theorem measurePreserving_eval_gam (k : Ix N) :
    MeasurePreserving (fun y : Ix N → ℝ => y k) (gam v) (gaussianReal 0 (v k).toNNReal) :=
  measurePreserving_eval (fun k => gaussianReal 0 (v k).toNNReal) k

theorem memLp_eval (k : Ix N) (p : ℝ≥0) : MemLp (fun y : Ix N → ℝ => y k) p (gam v) :=
  (memLp_id_gaussianReal p).comp_measurePreserving (measurePreserving_eval_gam k)

theorem integrable_eval (k : Ix N) : Integrable (fun y : Ix N → ℝ => y k) (gam v) :=
  memLp_one_iff_integrable.1 (by simpa using memLp_eval (v := v) k 1)

theorem integrable_eval_sq (k : Ix N) : Integrable (fun y : Ix N → ℝ => y k ^ 2) (gam v) :=
  (by simpa using memLp_eval (v := v) k 2 : MemLp (fun y : Ix N → ℝ => y k) 2 (gam v)).integrable_sq

theorem integral_eval (k : Ix N) : ∫ y, y k ∂gam v = 0 := by
  have h := (measurePreserving_eval_gam (v := v) k)
  have := integral_map h.measurable.aemeasurable (μ := gam v) (f := fun t : ℝ => t)
    (by fun_prop)
  rw [h.map_eq, integral_id_gaussianReal] at this
  exact this.symm

theorem integral_eval_sq (hv : ∀ k, 0 < v k) (k : Ix N) : ∫ y, y k ^ 2 ∂gam v = v k := by
  have h := (measurePreserving_eval_gam (v := v) k)
  have := integral_map h.measurable.aemeasurable (μ := gam v) (f := fun t : ℝ => t ^ 2)
    (by fun_prop)
  rw [h.map_eq] at this
  rw [← this]
  have h2 := variance_of_integral_eq_zero (X := fun t : ℝ => t)
    (μ := gaussianReal 0 (v k).toNNReal) aemeasurable_id' integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ (hv k).le] at h2
  exact h2.symm

theorem integrable_sum_eval_sq (l : Ix N → ℝ) :
    Integrable (fun y : Ix N → ℝ => ∑ k, l k * y k ^ 2) (gam v) :=
  integrable_finsetSum _ fun k _ => (integrable_eval_sq k).const_mul _

theorem integral_sum_eval_sq (hv : ∀ k, 0 < v k) (l : Ix N → ℝ) :
    ∫ y, ∑ k, l k * y k ^ 2 ∂gam v = ∑ k, l k * v k := by
  rw [integral_finsetSum _ fun k _ => (integrable_eval_sq k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_eval_sq hv]

theorem integrable_comb (c : Ix N → ℝ) :
    Integrable (fun y : Ix N → ℝ => ∑ k, c k * y k) (gam v) :=
  integrable_finsetSum _ fun k _ => (integrable_eval k).const_mul _

theorem integral_comb (c : Ix N → ℝ) : ∫ y, ∑ k, c k * y k ∂gam v = 0 := by
  rw [integral_finsetSum _ fun k _ => (integrable_eval k).const_mul _]
  simp [integral_const_mul, integral_eval]

theorem integrable_exp_comb (c : Ix N → ℝ) :
    Integrable (fun y : Ix N → ℝ => Real.exp (∑ k, c k * y k)) (gam v) := by
  simp only [Real.exp_sum]
  exact Integrable.fintype_prod_dep (f := fun k t => Real.exp (c k * t))
    fun k => integrable_exp_mul_gaussianReal (c k)

theorem integral_exp_comb (hv : ∀ k, 0 < v k) (c : Ix N → ℝ) :
    ∫ y, Real.exp (∑ k, c k * y k) ∂gam v = Real.exp ((∑ k, c k ^ 2 * v k) / 2) := by
  simp only [Real.exp_sum, Finset.sum_div]
  rw [gam, integral_fintype_prod_eq_prod (f := fun k t => Real.exp (c k * t))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (v k).toNNReal)) (c k)
  simp only [mgf, id_eq] at h
  rw [h, Real.coe_toNNReal _ (hv k).le]
  congr 1
  ring

theorem even_pow_le_exp (w : ℝ) (m : ℕ) :
    w ^ (2 * m) ≤ (2 * m).factorial * (Real.exp w + Real.exp (-w)) := by
  have h := Real.pow_div_factorial_le_exp _ (abs_nonneg w) (2 * m)
  rw [(even_two_mul m).pow_abs, div_le_iff₀ (by positivity)] at h
  rw [mul_comm ((2 * m).factorial : ℝ)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases abs_cases w with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Even moments of a linear combination whose variance is at most `τ`. -/
theorem moment_comb (hv : ∀ k, 0 < v k) (c : Ix N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hc : ∑ k, c k ^ 2 * v k ≤ τ) (m : ℕ) :
    Integrable (fun y : Ix N → ℝ => (∑ k, c k * y k) ^ (2 * m)) (gam v) ∧
      ∫ y, (∑ k, c k * y k) ^ (2 * m) ∂gam v
        ≤ (2 * m).factorial * (2 * Real.exp (1 / 2)) * τ ^ m := by
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hτ
  have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ.le
  set c' : Ix N → ℝ := fun k => s⁻¹ * c k with hc'
  have hw : ∀ y : Ix N → ℝ, ∑ k, c' k * y k = s⁻¹ * ∑ k, c k * y k := fun y => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have hn : ∀ y : Ix N → ℝ, ∑ k, -c' k * y k = -∑ k, c' k * y k := fun y => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => neg_mul _ _
  have hvar : (∑ k, c' k ^ 2 * v k) / 2 ≤ 1 / 2 := by
    have : ∑ k, c' k ^ 2 * v k = τ⁻¹ * ∑ k, c k ^ 2 * v k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc', ← hs2]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hτ.le)
    rw [inv_mul_cancel₀ hτ.ne'] at this
    linarith
  have hbound : ∀ y : Ix N → ℝ, (∑ k, c k * y k) ^ (2 * m)
      ≤ (2 * m).factorial * τ ^ m *
        (Real.exp (∑ k, c' k * y k) + Real.exp (∑ k, -c' k * y k)) := fun y => by
    have e : (∑ k, c k * y k) ^ (2 * m) = τ ^ m * (∑ k, c' k * y k) ^ (2 * m) := by
      rw [hw, ← hs2, ← pow_mul, ← mul_pow, mul_inv_cancel_left₀ hs0.ne']
    rw [e, hn, mul_comm ((2 * m).factorial : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (even_pow_le_exp _ _) (pow_nonneg hτ.le _)
  have hint : Integrable (fun y : Ix N → ℝ => (2 * m).factorial * τ ^ m *
      (Real.exp (∑ k, c' k * y k) + Real.exp (∑ k, -c' k * y k))) (gam v) :=
    ((integrable_exp_comb c').add (integrable_exp_comb _)).const_mul _
  have hI : Integrable (fun y : Ix N → ℝ => (∑ k, c k * y k) ^ (2 * m)) (gam v) := by
    have hcont : Continuous fun y : Ix N → ℝ => (∑ k, c k * y k) ^ (2 * m) := by fun_prop
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)]
    exact hbound y
  refine ⟨hI, (integral_mono hI hint hbound).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_exp_comb c') (integrable_exp_comb _),
    integral_exp_comb hv, integral_exp_comb hv]
  simp only [neg_sq]
  have h := Real.exp_le_exp.2 hvar
  calc (2 * m).factorial * τ ^ m *
        (Real.exp ((∑ k, c' k ^ 2 * v k) / 2) + Real.exp ((∑ k, c' k ^ 2 * v k) / 2))
      ≤ (2 * m).factorial * τ ^ m * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
        have := pow_nonneg hτ.le m
        exact mul_le_mul_of_nonneg_left (add_le_add h h) (by positivity)
    _ = (2 * m).factorial * (2 * Real.exp (1 / 2)) * τ ^ m := by ring

/-! ## Consequences on `(ℝ³)^N` -/

/-- The constant of the pair moments up to order `12`. -/
def Cmom : ℝ := 3 ^ 7 * (12 : ℕ).factorial * (2 * Real.exp (1 / 2))

theorem Cmom_pos : 0 < Cmom := by unfold Cmom; positivity

theorem integral_phi_sq (hv : ∀ k, 0 < v k) : ∫ x, phi b v x ^ 2 = 1 := by
  have := integral_mul_phi_sq b hv fun _ => 1
  simpa using this

theorem integrable_phi_sq (hv : ∀ k, 0 < v k) : Integrable fun x => phi b v x ^ 2 := by
  have := (integrable_mul_phi_sq b hv fun _ => 1).2 (integrable_const 1)
  simpa using this

theorem integrable_coord_phi_sq (hv : ∀ k, 0 < v k) (j : Fin N) (a : Fin 3) :
    Integrable (fun x : Pos N => x j a * phi b v x ^ 2) ∧
      ∫ x : Pos N, x j a * phi b v x ^ 2 = 0 := by
  have e : ∀ y : Ix N → ℝ, xOf b y j a = ∑ k, b k (j, a) * y k := fun y => by
    rw [xOf_apply]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨(integrable_mul_phi_sq b hv fun x => x j a).2 ?_, ?_⟩
  · simpa only [e] using integrable_comb _
  · rw [integral_mul_phi_sq b hv fun x => x j a]
    simpa only [e] using integral_comb _

/-- Even moments of a relative coordinate. -/
theorem pair_moment (hv : ∀ k, 0 < v k) {τ : ℝ} (hτv : ∀ k, 2 * v k ≤ τ) {i j : Fin N}
    (hij : i ≠ j) {m : ℕ} (hm : m ≤ 6) :
    Integrable (fun x : Pos N => ‖x i - x j‖ ^ (2 * m) * phi b v x ^ 2) ∧
      ∫ x : Pos N, ‖x i - x j‖ ^ (2 * m) * phi b v x ^ 2 ≤ Cmom * τ ^ m := by
  have hτ : 0 < τ := lt_of_lt_of_le (by have := hv (i, 0); linarith) (hτv (i, 0))
  set c : Fin 3 → Ix N → ℝ := fun a k => b k (i, a) - b k (j, a) with hc
  have hvar : ∀ a, ∑ k, c a k ^ 2 * v k ≤ τ := fun a => by
    have h2 : ∑ k, c a k ^ 2 = 2 := by
      have : ∀ k, c a k ^ 2 = b k (i, a) * b k (i, a) - 2 * (b k (i, a) * b k (j, a))
          + b k (j, a) * b k (j, a) := fun k => by simp only [hc]; ring
      have hne : ((i, a) : Ix N) ≠ (j, a) := by simp [hij]
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_basis_mul, ite_true, ite_eq_right hne]
      norm_num
    calc ∑ k, c a k ^ 2 * v k ≤ ∑ k, c a k ^ 2 * (τ / 2) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (by have := hτv k; linarith) (sq_nonneg _)
      _ = τ := by rw [← Finset.sum_mul, h2]; ring
  have hnorm : ∀ y : Ix N → ℝ, ‖xOf b y i - xOf b y j‖ ^ 2 = ∑ a, (∑ k, c a k * y k) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    rw [PiLp.sub_apply, xOf_apply, xOf_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hc]; ring
  have hbound : ∀ y : Ix N → ℝ, ‖xOf b y i - xOf b y j‖ ^ (2 * m)
      ≤ 3 ^ m * ∑ a, (∑ k, c a k * y k) ^ (2 * m) := by
    intro y
    rw [pow_mul, hnorm]
    simp only [pow_mul _ 2 m]
    set f : Fin 3 → ℝ := fun a => (∑ k, c a k * y k) ^ 2
    have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
    obtain ⟨a₀, -, h₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have h1 : ∑ a, f a ≤ 3 * f a₀ := by
      have := Finset.sum_le_card_nsmul Finset.univ f (f a₀) h₀
      simpa using this
    calc (∑ a, f a) ^ m ≤ (3 * f a₀) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => hf a) h1 m
      _ = 3 ^ m * f a₀ ^ m := mul_pow _ _ _
      _ ≤ 3 ^ m * ∑ a, f a ^ m := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (f := fun a => f a ^ m) (fun a _ => pow_nonneg (hf a) _)
            (Finset.mem_univ a₀)
  have hI : Integrable (fun y => 3 ^ m * ∑ a, (∑ k, c a k * y k) ^ (2 * m)) (gam v) :=
    (integrable_finsetSum _ fun a _ => (moment_comb hv (c a) hτ (hvar a) m).1).const_mul _
  have hcont : Continuous fun y : Ix N → ℝ => ‖xOf b y i - xOf b y j‖ ^ (2 * m) := by
    unfold xOf; fun_prop
  have hI' : Integrable (fun y => ‖xOf b y i - xOf b y j‖ ^ (2 * m)) (gam v) := by
    refine hI.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound y
  refine ⟨(integrable_mul_phi_sq b hv fun x => ‖x i - x j‖ ^ (2 * m)).2 hI', ?_⟩
  rw [integral_mul_phi_sq b hv fun x => ‖x i - x j‖ ^ (2 * m)]
  refine (integral_mono hI' hI hbound).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (moment_comb hv (c a) hτ (hvar a) m).1]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => (moment_comb hv (c a) hτ (hvar a) m).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have h3 : (3 : ℝ) ^ m * 3 ≤ 3 ^ 7 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hf : ((2 * m).factorial : ℝ) ≤ (12 : ℕ).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : 2 * m ≤ 12)
  have := pow_nonneg hτ.le m
  calc (3 : ℝ) ^ m * ((3 : ℕ) * ((2 * m).factorial * (2 * Real.exp (1 / 2)) * τ ^ m))
      = (3 ^ m * 3) * (2 * m).factorial * (2 * Real.exp (1 / 2)) * τ ^ m := by push_cast; ring
    _ ≤ Cmom * τ ^ m := by unfold Cmom; gcongr

/-! ## The kinetic energy -/

theorem coord_unit (k p : Ix N) : coord b k (unit p) = b k p := by
  have h : ∀ q : Ix N, unit p q.1 q.2 = if q = p then 1 else 0 := by
    rintro ⟨j, a⟩
    obtain ⟨i, c⟩ := p
    by_cases h : j = i
    · subst h
      simp [unit]
    · simp [unit, h]
  simp [coord, h]

/-- The coordinate `coord b k` as a continuous linear map. -/
def coordL (k : Ix N) : Pos N →L[ℝ] ℝ :=
  ∑ p : Ix N, b k p • ((EuclideanSpace.proj p.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) p.1))

theorem coordL_apply (k : Ix N) (x : Pos N) : coordL b k x = coord b k x := by
  simp [coordL, coord]

theorem hasFDerivAt_coord (k : Ix N) (x : Pos N) : HasFDerivAt (coord b k) (coordL b k) x :=
  (coordL b k).hasFDerivAt.congr_of_eventuallyEq
    (.of_forall fun y => (coordL_apply b k y).symm)

theorem fderiv_phi (x : Pos N) (p : Ix N) :
    fderiv ℝ (phi b v) x (unit p)
      = -(phi b v x * ∑ k, coord b k x / (2 * v k) * b k p) := by
  have h : HasFDerivAt (fun x => ∑ k, coord b k x ^ 2 * (4 * v k)⁻¹)
      (∑ k, (4 * v k)⁻¹ • ((2 * coord b k x) • coordL b k)) x :=
    HasFDerivAt.fun_sum fun k _ =>
      (((hasFDerivAt_coord b k x).pow 2).mul_const (4 * v k)⁻¹).congr_fderiv (by simp)
  have h' := (h.fun_neg.exp).const_mul (∏ k, √(√(2 * Real.pi * v k))⁻¹)
  have e : phi b v = fun x => (∏ k, √(√(2 * Real.pi * v k))⁻¹) *
      Real.exp (-∑ k, coord b k x ^ 2 * (4 * v k)⁻¹) := by
    funext x
    simp only [phi, div_eq_mul_inv]
  rw [e, h'.fderiv]
  simp only [smul_apply, neg_apply, sum_apply, coordL_apply, coord_unit, smul_eq_mul]
  have : ∑ k, (4 * v k)⁻¹ * (2 * coord b k x * b k p)
      = ∑ k, coord b k x / (2 * v k) * b k p :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  ring

theorem partialDeriv_phi (x : Pos N) (j : Fin N) (a : Fin 3) :
    partialDeriv (fun x => (phi b v x : ℂ)) j a x
      = ((fderiv ℝ (phi b v) x (unit (j, a)) : ℝ) : ℂ) := by
  have h := ((contDiff_phi b (v := v)).differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun x => (phi b v x : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (phi b v) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h
  rw [partialDeriv, h'.fderiv]
  rfl

/-- The sum of the squares of the first derivatives. -/
theorem sum_sq_fderiv_phi (x : Pos N) :
    ∑ p : Ix N, (fderiv ℝ (phi b v) x (unit p)) ^ 2
      = (∑ k, (4 * v k ^ 2)⁻¹ * coord b k x ^ 2) * phi b v x ^ 2 := by
  simp only [fderiv_phi, neg_sq, mul_pow]
  rw [← Finset.mul_sum, sum_sq_comb b fun k => coord b k x / (2 * v k), mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem integrable_sq_fderiv_phi (hv : ∀ k, 0 < v k) (p : Ix N) :
    Integrable fun x => (fderiv ℝ (phi b v) x (unit p)) ^ 2 := by
  have h : Integrable fun x =>
      (∑ k, (4 * v k ^ 2)⁻¹ * coord b k x ^ 2) * phi b v x ^ 2 := by
    refine (integrable_mul_phi_sq b hv _).2 ?_
    have e : ∀ (y : Ix N → ℝ) k, coord b k (xOf b y) = y k := fun y k => by
      rw [← chart_apply, ← chart_symm, MeasurableEquiv.apply_symm_apply]
    simpa only [e] using integrable_sum_eval_sq _
  refine h.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (((contDiff_phi b (v := v)).continuous_fderiv (by simp)).clm_apply
      continuous_const |>.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← sum_sq_fderiv_phi]
    exact Finset.single_le_sum (f := fun p => (fderiv ℝ (phi b v) x (unit p)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

theorem memLp_partialDeriv_phi (hv : ∀ k, 0 < v k) (j : Fin N) (a : Fin 3) :
    MemLp (partialDeriv (fun x => (phi b v x : ℂ)) j a) 2 := by
  have e : partialDeriv (fun x => (phi b v x : ℂ)) j a
      = fun x => ((fderiv ℝ (phi b v) x (unit (j, a)) : ℝ) : ℂ) :=
    funext fun x => partialDeriv_phi b x j a
  rw [e, memLp_two_iff_integrable_sq_norm]
  · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      integrable_sq_fderiv_phi b hv (j, a)
  · exact (Complex.continuous_ofReal.comp
      (((contDiff_phi b (v := v)).continuous_fderiv (by simp)).clm_apply
        continuous_const)).aestronglyMeasurable

theorem kinS_phi (hv : ∀ k, 0 < v k) :
    kinS Finset.univ (fun x => (phi b v x : ℂ)) = ∑ k, 1 / (4 * v k) := by
  have e : ∀ (y : Ix N → ℝ) k, coord b k (xOf b y) = y k := fun y k => by
    rw [← chart_apply, ← chart_symm, MeasurableEquiv.apply_symm_apply]
  have h1 : kinS Finset.univ (fun x => (phi b v x : ℂ))
      = ∑ p : Ix N, ∫ x, (fderiv ℝ (phi b v) x (unit p)) ^ 2 := by
    rw [kinS, Fintype.sum_prod_type]
    simp only [partialDeriv_phi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, ← integral_finsetSum _ fun p _ => integrable_sq_fderiv_phi b hv p]
  simp only [sum_sq_fderiv_phi]
  rw [integral_mul_phi_sq b hv fun x => ∑ k, (4 * v k ^ 2)⁻¹ * coord b k x ^ 2]
  simp only [e]
  rw [integral_sum_eval_sq hv]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (hv k).ne'
  field_simp

end Results.DiluteGas.Gauss

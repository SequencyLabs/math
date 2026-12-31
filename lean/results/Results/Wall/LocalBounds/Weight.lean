import Results.Wall.Defs

/-! The weight `exp(-√(1+|x-z|²))`, small cubes and averaging over the positions of a cube. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.LocalBounds

/-- The weight centred at `z`. -/
def wgt (z x : E3) : ℝ := Real.exp (-Real.sqrt (1 + ‖x - z‖ ^ 2))

/-- The weight is positive. -/
theorem wgt_pos (z x : E3) : 0 < wgt z x := Real.exp_pos _

/-- The weight is at most one. -/
theorem wgt_le_one (z x : E3) : wgt z x ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _))

/-- The weight is smooth. -/
theorem wgt_contDiff (z : E3) : ContDiff ℝ ∞ (wgt z) := by
  unfold wgt
  refine ContDiff.exp (ContDiff.neg (ContDiff.sqrt ?_ fun x => ?_))
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  · positivity

/-- The derivative of the weight. -/
theorem fderiv_wgt (z x v : E3) :
    fderiv ℝ (wgt z) x v
      = -(wgt z x * (Real.sqrt (1 + ‖x - z‖ ^ 2))⁻¹ * inner ℝ (x - z) v) := by
  have h1 : HasFDerivAt (fun y : E3 => 1 + ‖y - z‖ ^ 2)
      (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ E3)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).const_add 1
  have hne : (1 + ‖x - z‖ ^ 2) ≠ 0 := by positivity
  have h2 := ((h1.sqrt hne).neg).exp
  have h3 : HasFDerivAt (wgt z) _ x := h2
  rw [h3.fderiv]
  simp only [Pi.neg_apply, ContinuousLinearMap.comp_id, smul_apply, neg_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  unfold wgt
  field_simp

/-- The derivative of the weight is at most the weight. -/
theorem norm_fderiv_wgt_le (z x : E3) : ‖fderiv ℝ (wgt z) x‖ ≤ wgt z x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (wgt_pos z x).le fun v => ?_
  rw [fderiv_wgt, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (wgt_pos z x).le, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 0 < Real.sqrt (1 + ‖x - z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : ‖x - z‖ ≤ Real.sqrt (1 + ‖x - z‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h := norm_inner_le_norm (𝕜 := ℝ) (x - z) v
  calc wgt z x * (Real.sqrt (1 + ‖x - z‖ ^ 2))⁻¹ * ‖inner ℝ (x - z) v‖
      ≤ wgt z x * (Real.sqrt (1 + ‖x - z‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖x - z‖ ^ 2) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wgt_pos z x).le (inv_nonneg.2 hs.le))
        exact h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    _ = wgt z x * ‖v‖ := by field_simp

/-- The squares of the three partial derivatives of the weight add up to at most its square. -/
theorem sum_fderiv_wgt_sq_le (z x : E3) :
    ∑ a : Fin 3, (fderiv ℝ (wgt z) x (EuclideanSpace.single a 1)) ^ 2 ≤ wgt z x ^ 2 := by
  have hs : 0 < 1 + ‖x - z‖ ^ 2 := by positivity
  have h : ∀ a : Fin 3, (fderiv ℝ (wgt z) x (EuclideanSpace.single a 1)) ^ 2
      = wgt z x ^ 2 * (1 + ‖x - z‖ ^ 2)⁻¹ * ((x - z) a) ^ 2 := by
    intro a
    rw [fderiv_wgt, EuclideanSpace.inner_single_right]
    rw [neg_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le]
    simp
  have hn : ∑ a : Fin 3, ((x - z) a) ^ 2 = ‖x - z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, hn, mul_assoc]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [inv_mul_le_iff₀ hs]
  linarith

/-- The weight changes by at most the factor `exp |x - y|`. -/
theorem wgt_le_exp_mul (z x y : E3) : wgt z x ≤ Real.exp ‖x - y‖ * wgt z y := by
  unfold wgt
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have key : Real.sqrt (1 + ‖y - z‖ ^ 2) ≤ Real.sqrt (1 + ‖x - z‖ ^ 2) + ‖x - y‖ := by
    have ht : ‖y - z‖ ≤ ‖x - z‖ + ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y x z
      rw [norm_sub_rev y x] at this
      linarith
    have hs : ‖x - z‖ ≤ Real.sqrt (1 + ‖x - z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h0 := Real.sqrt_nonneg (1 + ‖x - z‖ ^ 2)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖x - z‖ ^ 2 by positivity)
    refine Real.sqrt_le_iff.2 ⟨add_nonneg h0 (norm_nonneg _), ?_⟩
    have h1 : ‖y - z‖ ^ 2 ≤ (‖x - z‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - z)]
  linarith

/-- A lower bound for the weight near its centre. -/
theorem le_wgt {z x : E3} {r : ℝ} (h : ‖x - z‖ ≤ r) : Real.exp (-(1 + r)) ≤ wgt z x := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h0 : 0 ≤ r := (norm_nonneg _).trans h
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith [norm_nonneg (x - z)]

/-- The square of the weight is integrable. -/
theorem integrable_wgt_sq (z : E3) : Integrable fun x => wgt z x ^ 2 := by
  have h0 : Integrable fun x : E3 => wgt 0 x ^ 2 := by
    have hi : Integrable fun x : E3 => 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) :=
      (integrable_one_add_norm (μ := (volume : Measure E3)) (r := 4)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul 16
    refine hi.mono' ((wgt_contDiff 0).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have ht := norm_nonneg x
    have h1 : wgt 0 x ^ 2 ≤ Real.exp (-(2 * ‖x‖)) := by
      unfold wgt
      rw [sq, ← Real.exp_add, sub_zero]
      refine Real.exp_le_exp.2 ?_
      have : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have h2 : 1 + ‖x‖ ≤ 2 * Real.exp (‖x‖ / 2) := by
      have := Real.add_one_le_exp (‖x‖ / 2)
      linarith
    have h3 : (1 + ‖x‖) ^ 4 ≤ 16 * Real.exp (2 * ‖x‖) := by
      have h := pow_le_pow_left₀ (by positivity) h2 4
      rw [mul_pow, ← Real.exp_natCast_mul] at h
      have e : ((4 : ℕ) : ℝ) * (‖x‖ / 2) = 2 * ‖x‖ := by push_cast; ring
      rw [e] at h
      norm_num at h ⊢
      exact h
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity),
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine h1.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀
      (Real.exp_pos _)]
    linarith
  have h := h0.comp_sub_right z
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [wgt, sub_zero]

/-- The integral of the square of the weight does not depend on the centre. -/
theorem integral_wgt_sq (z : E3) : ∫ x, wgt z x ^ 2 = ∫ x, wgt 0 x ^ 2 := by
  rw [← integral_sub_right_eq_self (fun x => wgt 0 x ^ 2) z]
  simp only [wgt, sub_zero]

attribute [irreducible] wgt

/-! ### Cubes -/

/-- The vector with all coordinates `t`. -/
def vec (t : ℝ) : E3 := WithLp.toLp 2 fun _ => t

/-- Coordinates of `vec t`. -/
theorem vec_apply (t : ℝ) (a : Fin 3) : vec t a = t := rfl

/-- A cube is measurable. -/
theorem measurableSet_cell (s : ℝ) (q : E3) : MeasurableSet (cell s q) := by
  have h : cell s q = ⋂ a : Fin 3, (fun y : E3 => y a) ⁻¹' Set.Ioo (q a) (q a + s) := by
    ext y
    simp [cell, Set.mem_Ioo]
  rw [h]
  refine MeasurableSet.iInter fun a => measurableSet_Ioo.preimage ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable

/-- The volume of a cube. -/
theorem volume_cell {s : ℝ} (hs : 0 ≤ s) (q : E3) :
    volume (cell s q) = ENNReal.ofReal (s ^ 3) := by
  have h : cell s q = (WithLp.ofLp (p := 2)) ⁻¹'
      (Set.univ.pi fun a : Fin 3 => Set.Ioo (q a) (q a + s)) := by
    ext y
    simp [cell, Set.mem_Ioo, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioo, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

/-- The real volume of a cube. -/
theorem volume_real_cell {s : ℝ} (hs : 0 ≤ s) (q : E3) : volume.real (cell s q) = s ^ 3 := by
  rw [Measure.real, volume_cell hs, ENNReal.toReal_ofReal (pow_nonneg hs 3)]

/-- A cube has finite volume. -/
theorem volume_cell_ne_top (s : ℝ) (q : E3) : volume (cell s q) ≠ ⊤ := by
  by_cases hs : 0 ≤ s
  · rw [volume_cell hs]
    exact ENNReal.ofReal_ne_top
  · have : cell s q = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have := hy 0
      linarith
    simp [this]

/-- Points of a cube are close to its corner. -/
theorem norm_sub_le_of_mem_cell {s : ℝ} (hs : 0 ≤ s) {q x : E3} (hx : x ∈ cell s q) :
    ‖x - q‖ ≤ 2 * s := by
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ a : Fin 3, ((x - q) a) ^ 2 ≤ s ^ 2 := by
    intro a
    have := hx a
    rw [PiLp.sub_apply]
    exact pow_le_pow_left₀ (by linarith [this.1]) (by linarith [this.2]) 2
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith

/-- `x` is in the cube with corner `q` iff `q` is in the cube with corner `x - (s, s, s)`. -/
theorem mem_cell_swap {s : ℝ} {q x : E3} : x ∈ cell s q ↔ q ∈ cell s (x - vec s) := by
  refine forall_congr' fun a => ?_
  rw [PiLp.sub_apply, vec_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Averaging over the corner of a cube -/

/-- The set of pairs (corner, point of the cube) is measurable. -/
theorem measurableSet_pairs (s : ℝ) : MeasurableSet {p : E3 × E3 | p.2 ∈ cell s p.1} := by
  have h : {p : E3 × E3 | p.2 ∈ cell s p.1}
      = ⋂ a : Fin 3, {p : E3 × E3 | p.1 a < p.2 a} ∩ {p : E3 × E3 | p.2 a < p.1 a + s} := by
    ext p
    simp [cell]
  rw [h]
  have hm : ∀ a : Fin 3, Measurable fun y : E3 => y a := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
  refine MeasurableSet.iInter fun a => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt ((hm a).comp measurable_fst) ((hm a).comp measurable_snd)
  · exact measurableSet_lt ((hm a).comp measurable_snd)
      (((hm a).comp measurable_fst).add_const s)

/-- Fubini for a weight on the corners: the integral over the corners of the weighted integral over
the cube is the integral of the function times the weight of the corners that see the point. -/
theorem integral_corner {s : ℝ} {w f : E3 → ℝ} (hw : Integrable w) (hf : Integrable f) :
    Integrable (fun q => w q * ∫ x in cell s q, f x) ∧
      Integrable (fun x => f x * ∫ q in cell s (x - vec s), w q) ∧
      ∫ q, w q * ∫ x in cell s q, f x = ∫ x, f x * ∫ q in cell s (x - vec s), w q := by
  have hF : Integrable (fun p : E3 × E3 =>
      ({p : E3 × E3 | p.2 ∈ cell s p.1}).indicator (fun p => w p.1 * f p.2) p)
      (volume.prod volume) :=
    (hw.mul_prod hf).indicator (measurableSet_pairs s)
  have h1 : ∀ q, (∫ x, ({p : E3 × E3 | p.2 ∈ cell s p.1}).indicator
      (fun p => w p.1 * f p.2) (q, x)) = w q * ∫ x in cell s q, f x := by
    intro q
    rw [← integral_const_mul, ← integral_indicator (measurableSet_cell s q)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ cell s q <;> simp [Set.indicator, h]
  have h2 : ∀ x, (∫ q, ({p : E3 × E3 | p.2 ∈ cell s p.1}).indicator
      (fun p => w p.1 * f p.2) (q, x)) = f x * ∫ q in cell s (x - vec s), w q := by
    intro x
    rw [← integral_const_mul, ← integral_indicator (measurableSet_cell s _)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have e : x ∈ cell s q ↔ q ∈ cell s (x - vec s) := mem_cell_swap
    by_cases h : x ∈ cell s q
    · simp only [Set.indicator, Set.mem_ofPred_eq, if_pos h, if_pos (e.1 h)]
      ring
    · simp only [Set.indicator, Set.mem_ofPred_eq, if_neg h, if_neg (mt e.2 h)]
  refine ⟨hF.integral_prod_left.congr (Eventually.of_forall h1),
    hF.integral_prod_right.congr (Eventually.of_forall h2), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall h1),
    ← integral_congr_ae (Eventually.of_forall h2)]
  exact integral_integral_swap hF

/-- A weighted mass is controlled by the largest mass of a unit cube. -/
theorem integral_wgt_sq_mul_le {f : E3 → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : ∀ q, ∫ x in cell 1 q, f x ≤ M) (z : E3) :
    ∫ x, wgt z x ^ 2 * f x ≤ Real.exp 4 * (∫ x, wgt 0 x ^ 2) * M := by
  obtain ⟨i1, i2, e⟩ := integral_corner (s := 1) (integrable_wgt_sq z) hf
  have hlow : ∀ x, Real.exp (-4) * wgt z x ^ 2 ≤ ∫ q in cell 1 (x - vec 1), wgt z q ^ 2 := by
    intro x
    have hc : ∀ q ∈ cell 1 (x - vec 1), Real.exp (-4) * wgt z x ^ 2 ≤ wgt z q ^ 2 := by
      intro q hq
      have hn : ‖x - q‖ ≤ 2 := by
        have := norm_sub_le_of_mem_cell zero_le_one (mem_cell_swap.2 hq)
        simpa using this
      have h1 : wgt z x ≤ Real.exp 2 * wgt z q :=
        (wgt_le_exp_mul z x q).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hn) (wgt_pos z q).le)
      have h2 := pow_le_pow_left₀ (wgt_pos z x).le h1 2
      rw [mul_pow, ← Real.exp_natCast_mul] at h2
      norm_num at h2
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h2
    have h := setIntegral_ge_of_const_le_real (measurableSet_cell 1 (x - vec 1))
      (volume_cell_ne_top 1 _) hc (integrable_wgt_sq z).integrableOn
    rwa [volume_real_cell zero_le_one, one_pow, mul_one] at h
  have hwf : Integrable fun x => wgt z x ^ 2 * f x := by
    refine hf.bdd_mul (c := 1) ((wgt_contDiff z).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (wgt_pos z x).le (wgt_le_one z x)
  have A : Real.exp (-4) * ∫ x, wgt z x ^ 2 * f x
      ≤ ∫ q, wgt z q ^ 2 * ∫ x in cell 1 q, f x := by
    rw [e, ← integral_const_mul]
    refine integral_mono (hwf.const_mul _) i2 fun x => ?_
    have := mul_le_mul_of_nonneg_left (hlow x) (h0 x)
    nlinarith
  have B : ∫ q, wgt z q ^ 2 * ∫ x in cell 1 q, f x ≤ (∫ x, wgt 0 x ^ 2) * M := by
    rw [← integral_wgt_sq z, ← integral_mul_const]
    exact integral_mono i1 ((integrable_wgt_sq z).mul_const M) fun q =>
      mul_le_mul_of_nonneg_left (hM q) (sq_nonneg _)
  have C := A.trans B
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at C
  rwa [mul_assoc]

/-- **From small cubes to unit cubes.**  If every cube of side `s` has
`∫ f ≤ 4 + c ∫ g` over it, then every unit cube has a bound with the integral of `g` over a
slightly larger cube. -/
theorem cube_from_small {f g : E3 → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) {s c : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hc : 0 ≤ c)
    (h : ∀ q, ∫ x in cell s q, f x ≤ 4 + c * ∫ x in cell s q, g x) (q : E3) :
    ∫ x in cell 1 q, f x ≤ 32 / s ^ 3 + c * ∫ x in cell (1 + 2 * s) (q - vec s), g x := by
  set S := cell (1 + s) (q - vec s) with hS
  set B := cell (1 + 2 * s) (q - vec s) with hB
  have hs3 : (0 : ℝ) < s ^ 3 := pow_pos hs 3
  have hw : Integrable (S.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff (measurableSet_cell _ _)).2
      (integrableOn_const (volume_cell_ne_top _ _))
  obtain ⟨i1, i2, ef⟩ := integral_corner (s := s) hw hf
  obtain ⟨j1, j2, eg⟩ := integral_corner (s := s) hw hg
  have inner_eq : ∀ x, (∫ y in cell s (x - vec s), S.indicator (fun _ => (1 : ℝ)) y)
      = volume.real (cell s (x - vec s) ∩ S) := by
    intro x
    rw [setIntegral_indicator (measurableSet_cell _ _), setIntegral_const, smul_eq_mul, mul_one]
  have A : s ^ 3 * ∫ x in cell 1 q, f x
      ≤ ∫ x, f x * ∫ y in cell s (x - vec s), S.indicator (fun _ => (1 : ℝ)) y := by
    rw [← integral_const_mul, ← integral_indicator (measurableSet_cell _ _)]
    refine integral_mono ((hf.const_mul _).indicator (measurableSet_cell _ _)) i2 fun x => ?_
    rw [inner_eq]
    by_cases hx : x ∈ cell 1 q
    · have hsub : cell s (x - vec s) ⊆ S := by
        intro y hy a
        have h1 := hy a
        have h2 := hx a
        rw [PiLp.sub_apply, vec_apply] at h1 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [Set.indicator_of_mem hx, Set.inter_eq_left.2 hsub, volume_real_cell hs.le]
      exact (mul_comm _ _).le
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (hf0 x) measureReal_nonneg
  have Bg : ∫ x, g x * ∫ y in cell s (x - vec s), S.indicator (fun _ => (1 : ℝ)) y
      ≤ s ^ 3 * ∫ x in B, g x := by
    rw [← integral_const_mul, ← integral_indicator (measurableSet_cell _ _)]
    refine integral_mono j2 ((hg.const_mul _).indicator (measurableSet_cell _ _)) fun x => ?_
    rw [inner_eq]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, mul_comm (s ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (hg0 x)
      rw [← volume_real_cell hs.le (x - vec s)]
      exact measureReal_mono Set.inter_subset_left (volume_cell_ne_top _ _)
    · have hempty : cell s (x - vec s) ∩ S = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy => hx fun a => ?_
        have h1 := hy.1 a
        have h2 := hy.2 a
        rw [PiLp.sub_apply, vec_apply] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [hempty, Set.indicator_of_notMem hx]
      simp
  have C : ∫ y, S.indicator (fun _ => (1 : ℝ)) y * ∫ x in cell s y, f x
      ≤ 4 * volume.real S + c * ∫ y, S.indicator (fun _ => (1 : ℝ)) y * ∫ x in cell s y, g x := by
    have e1 : 4 * volume.real S = ∫ y, 4 * S.indicator (fun _ => (1 : ℝ)) y := by
      rw [integral_const_mul, integral_indicator_const _ (measurableSet_cell _ _), smul_eq_mul,
        mul_one]
    rw [e1, ← integral_const_mul c, ← integral_add (hw.const_mul 4) (j1.const_mul c)]
    refine integral_mono i1 ((hw.const_mul 4).add (j1.const_mul c)) fun y => ?_
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, one_mul, mul_one]
      exact h y
    · simp [Set.indicator_of_notMem hy]
  have hvol : volume.real S ≤ 8 := by
    rw [hS, volume_real_cell (by linarith)]
    have : (1 + s) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  have D : s ^ 3 * ∫ x in cell 1 q, f x ≤ 32 + c * (s ^ 3 * ∫ x in B, g x) := by
    refine A.trans (ef.symm.le.trans (C.trans ?_))
    refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left (eg.le.trans Bg) hc)
  have hgoal : 32 / s ^ 3 + c * ∫ x in B, g x = (32 + c * (s ^ 3 * ∫ x in B, g x)) / s ^ 3 := by
    field_simp
  rw [hgoal, le_div_iff₀ hs3, mul_comm]
  exact D

end Results.Wall.LocalBounds

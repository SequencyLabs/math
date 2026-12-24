module

public import NextOrder.OneTheorem.Moser.WeightedEquation
public import NextOrder.OneTheorem.Stub.F2

/-!
# Hardy's inequality along rays; the energy bound (Lemma 14)

Node N17; `notes/onetheorem/PROOF.md`, Section 9.

* `F1.ray_bound`: a function that vanishes near `0` is at most the integral of its derivative along
  the ray, `|w(x)| ≤ ∫_1^∞ |x||Dw(x/t)| t⁻² dt`;
* `F1.hardy`: `∫_Q |r||w| ≤ ∫ |y||Dw(y)| (∫_{t ≥ 1, ty ∈ Q} |r(ty)| t^{d-1} dt) dy`, by Tonelli's
  theorem and the substitution `x = ty`. No polar coordinates and no average over the radius are
  used;
* `F1.energy_le`: `∫ a|∇z|² ≤ K NN(r)²` for `div(a∇z) = r`, under the hypotheses on the weights that
  are used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F1

/-! ## Rays -/

/-- A function that vanishes near `0` is at most the integral of its derivative along the ray. -/
theorem ray_bound {w : Pos d → ℝ} (hw : ContDiff ℝ 1 w) {R₁ : ℝ} (hR : 0 < R₁)
    (h0 : ∀ x, ‖x‖ < R₁ → w x = 0) (x : Pos d) : ENNReal.ofReal |w x| ≤
      ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) := by
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 < T ∧ ‖T⁻¹ • x‖ < R₁ := by
    refine ⟨2 + ‖x‖ / R₁, by have : 0 ≤ ‖x‖ / R₁ := by positivity
                             linarith, ?_⟩
    have h2 : 0 < 2 + ‖x‖ / R₁ := by positivity
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_lt_iff₀ h2, add_mul,
      div_mul_cancel₀ _ hR.ne']
    linarith
  have hpos : ∀ t ∈ Icc 1 T, (0 : ℝ) < t := fun t ht => by linarith [ht.1]
  have hder : ∀ t ∈ Icc 1 T, HasDerivAt (fun t : ℝ => w (t⁻¹ • x))
      (fderiv ℝ w (t⁻¹ • x) (-(t ^ 2)⁻¹ • x)) t := fun t ht =>
    ((hw.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_inv (hpos t ht).ne').smul_const x)
  have hcd : ContDiffOn ℝ 1 (fun t : ℝ => w (t⁻¹ • x)) (Icc 1 T) :=
    hw.comp_contDiffOn ((contDiffOn_id.inv fun t ht => (hpos t ht).ne').smul contDiffOn_const)
  have h1 := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hT1.le
  rw [h0 _ hT, inv_one, one_smul, zero_sub, eNorm_neg, Real.eNorm_eq_ofReal_abs] at h1
  refine h1.trans ?_
  rw [← restrict_Ioc_eq_restrict_Icc]
  calc ∫⁻ t in Ioc 1 T, ‖deriv (fun t : ℝ => w (t⁻¹ • x)) t‖ₑ
      ≤ ∫⁻ t in Ioc 1 T, ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [(hder t ⟨ht.1.le, ht.2⟩).deriv, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        refine ((fderiv ℝ w (t⁻¹ • x)).le_opNorm _).trans (le_of_eq ?_)
        rw [norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg (by linarith [ht.1])]
        ring
    _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self

theorem lintegral_smul {t : ℝ} (ht : 0 < t) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ENNReal.ofReal (t ^ d) * ∫⁻ y, F (t • y) := by
  have h1 := Measure.map_addHaar_smul (volume : Measure (Pos d)) ht.ne'
  have h2 : ∫⁻ y, F (t • y) = ∫⁻ x, F x ∂(Measure.map (t • ·) (volume : Measure (Pos d))) :=
    (lintegral_map hF (measurable_const_smul t)).symm
  rw [h2, h1, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have h3 : t ^ d * |(t ^ Module.finrank ℝ (Pos d))⁻¹| = 1 := by
    rw [show Module.finrank ℝ (Pos d) = d by simp, abs_of_pos (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  rw [h3, ENNReal.ofReal_one, one_mul]

/-- **Hardy's inequality along rays**, in the form before the inequality of Cauchy and Schwarz. -/
theorem hardy (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : ContDiff ℝ 1 w) {R₁ : ℝ} (hR : 0 < R₁)
    (h0 : ∀ x, ‖x‖ < R₁ → w x = 0) {H : Pos d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x * ENNReal.ofReal |w x| ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖) *
      ∫⁻ t in Ioi (1 : ℝ), H (t • y) * ENNReal.ofReal (t ^ (d - 1)) := by
  have hD : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hDm : Measurable fun y => ‖fderiv ℝ w y‖ := hD.norm.measurable
  have m1 : Measurable fun p : Pos d × ℝ => H p.1 *
      ENNReal.ofReal (‖p.1‖ * ‖fderiv ℝ w (p.2⁻¹ • p.1)‖ * p.2⁻¹ ^ 2) := by
    refine (hH.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_fst.norm.mul (hDm.comp (measurable_snd.inv.smul measurable_fst))).mul
      (measurable_snd.inv.pow_const 2)
  have m2 : Measurable fun p : ℝ × Pos d => ENNReal.ofReal (‖p.2‖ * ‖fderiv ℝ w p.2‖) *
      (H (p.1 • p.2) * ENNReal.ofReal (p.1 ^ (d - 1))) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_snd.norm.mul (hDm.comp measurable_snd))).mul ?_
    exact (hH.comp (measurable_fst.smul measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
  calc ∫⁻ x, H x * ENNReal.ofReal |w x|
      ≤ ∫⁻ x, ∫⁻ t in Ioi (1 : ℝ),
          H x * ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) := by
        refine lintegral_mono fun x => ?_
        have m3 : Measurable fun t : ℝ =>
            ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) :=
          ENNReal.measurable_ofReal.comp ((measurable_const.mul
            (hDm.comp (measurable_id.inv.smul measurable_const))).mul
              (measurable_id.inv.pow_const 2))
        rw [lintegral_const_mul _ m3]
        gcongr
        exact ray_bound hw hR h0 x
    _ = ∫⁻ t in Ioi (1 : ℝ), ∫⁻ x,
          H x * ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ t in Ioi (1 : ℝ), ∫⁻ y, ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖) *
          (H (t • y) * ENNReal.ofReal (t ^ (d - 1))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := by linarith [mem_Ioi.1 ht]
        have m3 : Measurable fun x : Pos d =>
            H x * ENNReal.ofReal (‖x‖ * ‖fderiv ℝ w (t⁻¹ • x)‖ * t⁻¹ ^ 2) :=
          m1.comp (measurable_id.prodMk (measurable_const (a := t)))
        rw [lintegral_smul ht0 m3,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        simp only [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (‖y‖ * _)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        field_simp
        ring
    _ = ∫⁻ y, ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖) *
          (H (t • y) * ENNReal.ofReal (t ^ (d - 1))) :=
        lintegral_lintegral_swap m2.aemeasurable
    _ = _ := lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The integral along the ray in terms of `rayMass`. -/
theorem lintegral_ray {ℓ : ℝ} (hℓ : 0 < ℓ) {r : Pos d → ℝ} (hr : Continuous r) {y : Pos d}
    (hy : y ≠ 0) : ∫⁻ t in Ioi (1 : ℝ), (centredCell d ℓ).indicator
      (fun x => ENNReal.ofReal |r x|) (t • y) * ENNReal.ofReal (t ^ (d - 1)) =
        ENNReal.ofReal (rayMass ℓ r y * (‖y‖ ^ d)⁻¹) := by
  have hQ := (isTiling_centredCell (d := d) hℓ).measurableSet
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set S : Set ℝ := {t : ℝ | 1 ≤ t ∧ t • y ∈ centredCell d ℓ} with hS
  have hm : Measurable fun t : ℝ => t • y := measurable_id.smul_const y
  have hSm : MeasurableSet S := measurableSet_Ici.inter (hm hQ)
  obtain ⟨ρ, hρ⟩ := (Fourth.Rods.R10.isBounded_centredCell d ℓ).subset_closedBall 0
  have hSs : S ⊆ Icc 1 (ρ / ‖y‖) := fun t ht => by
    refine ⟨ht.1, (le_div_iff₀ hy0).2 ?_⟩
    have := hρ ht.2
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])] at this
  have hc : Continuous fun t : ℝ => |r (t • y)| * t ^ (d - 1) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => |r (t • y)| * t ^ (d - 1)) S :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSs
  have h1 : rayMass ℓ r y * (‖y‖ ^ d)⁻¹ = ∫ t in S, |r (t • y)| * t ^ (d - 1) := by
    rw [rayMass, mul_comm, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [h1, ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' hSm).2 (.of_forall fun t ht =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [ht.1]) _))), restrict_Ioi_eq_restrict_Ici,
    show S = (fun t : ℝ => t • y) ⁻¹' centredCell d ℓ ∩ Ici 1 by ext t; simp [hS, and_comm],
    ← setLIntegral_indicator (hm hQ)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t • y ∈ centredCell d ℓ
  · rw [indicator_of_mem ht, indicator_of_mem
        (show t ∈ (fun t : ℝ => t • y) ⁻¹' centredCell d ℓ from ht),
      ENNReal.ofReal_mul (abs_nonneg _)]
  · rw [indicator_of_notMem ht, indicator_of_notMem
      (show t ∉ (fun t : ℝ => t • y) ⁻¹' centredCell d ℓ from ht), zero_mul]

/-- The centred cell is star-shaped, so rays that start outside do not meet it. -/
theorem mem_cell_of_smul {ℓ : ℝ} (hℓ : 0 < ℓ) {y : Pos d} {t : ℝ} (ht : 1 ≤ t)
    (h : t • y ∈ centredCell d ℓ) : y ∈ centredCell d ℓ := fun i => by
  have h1 := h i
  simp only [PiLp.smul_apply, smul_eq_mul, mem_Ico] at h1 ⊢
  constructor
  · by_contra h2
    push Not at h2
    nlinarith [h1.1]
  · by_contra h2
    push Not at h2
    nlinarith [h1.2]

/-- Young's inequality with a weight. -/
theorem young_ray {n p q D m κ : ℝ} (hp : 0 < p) (hq : 0 < q) (hκ : 0 < κ) :
    n * D * (m * p⁻¹) ≤ κ * (q * n ^ 2 * p⁻¹ * D ^ 2) + κ⁻¹ * (m ^ 2 * q⁻¹ * p⁻¹) := by
  have h1 : κ * (q * n ^ 2 * p⁻¹ * D ^ 2) + κ⁻¹ * (m ^ 2 * q⁻¹ * p⁻¹) - n * D * (m * p⁻¹) =
      ((κ * q * n * D - m) ^ 2 + κ * q * n * D * m) * (κ⁻¹ * q⁻¹ * p⁻¹) := by
    field_simp
    ring
  have h2 : ((κ * q * n * D - m) ^ 2 + κ * q * n * D * m) * (κ⁻¹ * q⁻¹ * p⁻¹) ≥ 0 := by
    refine mul_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg (κ * q * n * D - m / 2), sq_nonneg m]
  linarith

theorem young2 {a b κ : ℝ} (hκ : 0 < κ) : |a| * |b| ≤ κ * b ^ 2 + κ⁻¹ * a ^ 2 := by
  have := young_ray (n := 1) (p := 1) (q := 1) (D := |b|) (m := |a|) one_pos one_pos hκ
  simp only [one_mul, inv_one, mul_one, one_pow, sq_abs] at this
  linarith

/-- A cut-off function: `0` for `|x| ≤ r₀ + 1`, `1` for `|x| ≥ r₀ + 2`. -/
theorem exists_cut (d : ℕ) {r₀ : ℝ} (hr₀ : 1 ≤ r₀) : ∃ (η : Pos d → ℝ) (C : ℝ), ContDiff ℝ ∞ η ∧
    0 ≤ C ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x, ‖x‖ < r₀ + 1 → η x = 0) ∧
    (∀ x, x ∉ BR d (r₀ + 2) → η x = 1 ∧ fderiv ℝ η x = 0) ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ C := by
  let b : ContDiffBump (0 : Pos d) := ⟨r₀ + 1, r₀ + 2, by linarith, by linarith⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hd : ∀ x, fderiv ℝ (fun x => 1 - b x) x = -fderiv ℝ b x := fun x => by
    rw [fderiv_const_sub]
  obtain ⟨C, hC⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨fun x => 1 - b x, max C 0, contDiff_const.sub hb, le_max_right _ _,
    fun x => ⟨by linarith [b.le_one (x := x)], by linarith [b.nonneg (x := x)]⟩, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · dsimp only
    rw [b.one_of_mem_closedBall (by simpa [b] using hx.le), sub_self]
  · have h1 : b x = 0 := b.zero_of_le_dist (by simpa [b] using hx)
    refine ⟨by dsimp only; rw [h1, sub_zero], ?_⟩
    rw [hd, neg_eq_zero]
    have h2 : IsLocalMin b x := .of_forall fun y => by rw [h1]; exact b.nonneg
    exact h2.fderiv_eq_zero
  · rw [hd, norm_neg]
    exact (hC x).trans (le_max_left _ _)

theorem norm_grad (z : Pos d → ℝ) (x : Pos d) : ‖gradient z x‖ = ‖fderiv ℝ z x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- **The energy bound** `∫ a|∇z|² ≤ K NN(r)²` for a solution of `div(a∇z) = r`, with the
hypotheses on the weights `q₁ = M^{ups}` and `q₂ = M^{-ups+2δ} j^d` that are used. -/
theorem energy_le (hd : 1 ≤ d) {r₀ : ℝ} (hr₀ : 1 ≤ r₀) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ : ℝ) (a q₁ q₂ r z : Pos d → ℝ), 0 < ℓ →
      BR d (r₀ + 2) ⊆ centredCell d ℓ → ContDiff ℝ ∞ a → (∀ x, 0 < a x) →
      Geom.Invariant a (.periodic ℓ) → (∀ x, 0 < q₁ x) →
      (∀ x ∈ BR d (r₀ + 2), b ≤ a x ∧ a x ≤ C ∧ b ≤ q₂ x) →
      (∀ x ∈ centredCell d ℓ, r₀ < ‖x‖ → q₁ x * ‖x‖ ^ 2 * (‖x‖ ^ d)⁻¹ ≤ C * a x) →
      ContDiff ℝ ∞ r → Geom.Invariant r (.periodic ℓ) → ContDiff ℝ ∞ z →
      Geom.Invariant z (.periodic ℓ) → (∀ x, ∑ i, pd i (fun y => a y * pd i z y) x = r x) →
      ENNReal.ofReal (∫ x in tcell d ℓ, a x * ‖gradient z x‖ ^ 2) ≤ ENNReal.ofReal K *
        ((∫⁻ x in centredCell d ℓ ∩ {x | r₀ < ‖x‖},
            ENNReal.ofReal (rayMass ℓ r x ^ 2 * (q₁ x)⁻¹ * (‖x‖ ^ d)⁻¹)) +
          ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (r x ^ 2 * q₂ x)) := by
  obtain ⟨Ap, hAp, hP⟩ := poincare_ball d
  obtain ⟨η, Cη, hη, hCη, hη01, hη0, hη1, hηd⟩ := exists_cut d hr₀
  set R : ℝ := r₀ + 2 with hR
  have hR0 : 0 < R := by linarith
  -- `∫_B ζ² ≤ P I`, and the factor `K₁` in front of the small number `κ`
  set P : ℝ := Ap * R ^ 2 * b⁻¹ with hPdef
  have hP0 : 0 ≤ P := by positivity
  set K₁ : ℝ := 2 * C + 2 * C ^ 2 * Cη ^ 2 * P + P + 1 with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set κ : ℝ := (2 * K₁)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨2 * (κ⁻¹ * (1 + b⁻¹)), by positivity, fun ℓ a q₁ q₂ r z hℓ hBQ ha ha0 hap hq₁ hB hq hr hrp
    hz hzp heq => ?_⟩
  set Q := centredCell d ℓ with hQdef
  have hQm : MeasurableSet Q := (isTiling_centredCell (d := d) hℓ).measurableSet
  have hBm : MeasurableSet (BR d R) := measurableSet_ball
  obtain ⟨z₀, hz₀⟩ := hP 0 R hR0 z (hz.of_le (by simp))
  set ζ : Pos d → ℝ := fun x => z x - z₀ with hζ
  have hζs : ContDiff ℝ ∞ ζ := hz.sub contDiff_const
  have hζd : ∀ x, fderiv ℝ ζ x = fderiv ℝ z x := fun x => fderiv_sub_const z₀
  have hzD : Continuous fun x => ‖fderiv ℝ z x‖ := (hz.continuous_fderiv (by simp)).norm
  set I : ℝ := ∫ x in Q, a x * ‖fderiv ℝ z x‖ ^ 2 with hI
  have cI : Continuous fun x => a x * ‖fderiv ℝ z x‖ ^ 2 := ha.continuous.mul (hzD.pow 2)
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg (ha0 x).le (sq_nonneg _)
  have pI : Geom.Invariant (fun x => a x * ‖fderiv ℝ z x‖ ^ 2) (.periodic ℓ) := fun k x => by
    have h1 : fderiv ℝ z (x + latticeVec ℓ k) = fderiv ℝ z x := by
      rw [← fderiv_comp_add_right]
      congr 1; funext y; exact hzp k y
    simp only [hap k x, h1]
  have eI : ∫ x in tcell d ℓ, a x * ‖gradient z x‖ ^ 2 = I := by
    simp only [norm_grad]
    exact integral_two_cells hℓ cI pI
  rw [eI]
  -- the energy identity
  have e1 : I = -∫ x in Q, r x * ζ x := by
    have h1 := energy hℓ ha hz hζs hap hzp (fun k x => by simp only [hζ, hzp k x]) heq
    have h2 : ∀ x, ∑ i, pd i z x * pd i ζ x = ‖fderiv ℝ z x‖ ^ 2 := fun x => by
      rw [← norm_grad, ← Op.Cell.sum_pd_sq]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, pd, pd, hζd]
    simp only [h2] at h1
    have c1 : Continuous fun x => r x * ζ x := hr.continuous.mul hζs.continuous
    rw [integral_two_cells hℓ cI pI, integral_two_cells hℓ c1
      (fun k x => by simp only [hζ, hrp k x, hzp k x])] at h1
    exact h1
  -- Poincaré's inequality on the ball
  have cζ : Continuous fun x => ζ x ^ 2 := hζs.continuous.pow 2
  have hBζ : ∫ x in BR d R, ζ x ^ 2 ≤ P * I := by
    have h1 : ∫ x in BR d R, ‖fderiv ℝ z x‖ ^ 2 ≤ b⁻¹ * I := by
      calc ∫ x in BR d R, ‖fderiv ℝ z x‖ ^ 2
          ≤ ∫ x in BR d R, b⁻¹ * (a x * ‖fderiv ℝ z x‖ ^ 2) := by
            refine setIntegral_mono_on (intB (hzD.pow 2)) (intB (continuous_const.mul cI)) hBm
              fun x hx => ?_
            rw [← mul_assoc]
            refine le_mul_of_one_le_left (sq_nonneg _) ?_
            rw [inv_mul_eq_div, one_le_div hb]
            exact (hB x hx).1
        _ = b⁻¹ * ∫ x in BR d R, a x * ‖fderiv ℝ z x‖ ^ 2 := integral_const_mul _ _
        _ ≤ b⁻¹ * I := by
            gcongr
            exact setIntegral_mono_set (intCell cI)
              (.of_forall fun x => mul_nonneg (ha0 x).le (sq_nonneg _)) (.of_forall hBQ)
    calc ∫ x in BR d R, ζ x ^ 2 ≤ Ap * R ^ 2 * ∫ x in BR d R, ‖fderiv ℝ z x‖ ^ 2 := hz₀
      _ ≤ Ap * R ^ 2 * (b⁻¹ * I) := by gcongr
      _ = P * I := by rw [hPdef]; ring
  have lBζ : ∀ c : ℝ, 0 ≤ c → ∫⁻ x in BR d R, ENNReal.ofReal (c * ζ x ^ 2) ≤
      ENNReal.ofReal (c * (P * I)) := fun c hc => by
    have c1 : Continuous fun x => c * ζ x ^ 2 := continuous_const.mul cζ
    rw [← ofReal_integral_eq_lintegral_ofReal (intB c1)
      (.of_forall fun x => by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  set N₁ := ∫⁻ x in Q ∩ {x | r₀ < ‖x‖},
    ENNReal.ofReal (rayMass ℓ r x ^ 2 * (q₁ x)⁻¹ * (‖x‖ ^ d)⁻¹) with hN₁
  set N₂ := ∫⁻ x in Q, ENNReal.ofReal (r x ^ 2 * q₂ x) with hN₂
  -- the part near `0`
  have T2 : ∫⁻ x in BR d R, ENNReal.ofReal (|r x| * |ζ x|) ≤
      ENNReal.ofReal (κ * (P * I)) + ENNReal.ofReal (κ⁻¹ * b⁻¹) * N₂ := by
    calc ∫⁻ x in BR d R, ENNReal.ofReal (|r x| * |ζ x|)
        ≤ ∫⁻ x in BR d R, (ENNReal.ofReal (κ * ζ x ^ 2) +
            ENNReal.ofReal (κ⁻¹ * b⁻¹) * ENNReal.ofReal (r x ^ 2 * q₂ x)) := by
          refine setLIntegral_mono' hBm fun x hx => ?_
          have h1 := (hB x hx).2.2
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hb.le.trans h1)))]
          refine ENNReal.ofReal_le_ofReal ((young2 hκ0).trans ?_)
          have h2 : r x ^ 2 ≤ b⁻¹ * (r x ^ 2 * q₂ x) := by
            rw [inv_mul_eq_div, le_div_iff₀ hb]
            gcongr
          have h3 : κ⁻¹ * r x ^ 2 ≤ κ⁻¹ * (b⁻¹ * (r x ^ 2 * q₂ x)) := by gcongr
          linarith
      _ = (∫⁻ x in BR d R, ENNReal.ofReal (κ * ζ x ^ 2)) + ENNReal.ofReal (κ⁻¹ * b⁻¹) *
            ∫⁻ x in BR d R, ENNReal.ofReal (r x ^ 2 * q₂ x) := by
          have m1 : Measurable fun x => ENNReal.ofReal (κ * ζ x ^ 2) :=
            ENNReal.measurable_ofReal.comp (continuous_const.mul cζ).measurable
          rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
          · exact lBζ κ hκ0.le
          · exact lintegral_mono_set hBQ
  -- the part outside
  set w : Pos d → ℝ := fun x => η x * ζ x with hw
  have hws : ContDiff ℝ ∞ w := hη.mul hζs
  have hwd : ∀ x, fderiv ℝ w x = η x • fderiv ℝ z x + ζ x • fderiv ℝ η x := fun x => by
    have h : HasFDerivAt w _ x := ((hη.differentiable (by simp)) x).hasFDerivAt.mul
      ((hζs.differentiable (by simp)) x).hasFDerivAt
    rw [h.fderiv, hζd]
  have hw0 : ∀ x, ‖x‖ < r₀ + 1 → w x = 0 := fun x hx => by simp only [hw, hη0 x hx, zero_mul]
  have hwd0 : ∀ x, ‖x‖ ≤ r₀ → fderiv ℝ w x = 0 := fun x hx => by
    have h1 : w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖x‖ < r₀ + 1 by linarith)] with y hy
      exact hw0 y hy
    rw [h1.fderiv_eq, fderiv_const_apply]
  have hwb : ∀ x ∈ Q, r₀ < ‖x‖ → q₁ x * ‖x‖ ^ 2 * (‖x‖ ^ d)⁻¹ * ‖fderiv ℝ w x‖ ^ 2 ≤
      2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2) +
        (BR d R).indicator (fun x => 2 * C ^ 2 * Cη ^ 2 * ζ x ^ 2) x := fun x hx hx0 => by
    have h1 := hq x hx hx0
    have h2 : 0 ≤ q₁ x * ‖x‖ ^ 2 * (‖x‖ ^ d)⁻¹ := by have := hq₁ x; positivity
    by_cases hxB : x ∈ BR d R
    · rw [indicator_of_mem hxB]
      have h3 : ‖fderiv ℝ w x‖ ≤ ‖fderiv ℝ z x‖ + Cη * |ζ x| := by
        rw [hwd]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hη01 x).1, Real.norm_eq_abs, mul_comm Cη]
        gcongr
        · exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
        · exact hηd x
      have h4 : ‖fderiv ℝ w x‖ ^ 2 ≤ 2 * ‖fderiv ℝ z x‖ ^ 2 + 2 * Cη ^ 2 * ζ x ^ 2 := by
        calc ‖fderiv ℝ w x‖ ^ 2 ≤ (‖fderiv ℝ z x‖ + Cη * |ζ x|) ^ 2 := by gcongr
          _ ≤ 2 * ‖fderiv ℝ z x‖ ^ 2 + 2 * (Cη * |ζ x|) ^ 2 := by
              nlinarith [sq_nonneg (‖fderiv ℝ z x‖ - Cη * |ζ x|)]
          _ = _ := by rw [mul_pow, sq_abs]; ring
      have h5 := ha0 x
      calc _ ≤ C * a x * (2 * ‖fderiv ℝ z x‖ ^ 2 + 2 * Cη ^ 2 * ζ x ^ 2) := by gcongr
        _ = 2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2) + a x * (2 * C * Cη ^ 2 * ζ x ^ 2) := by ring
        _ ≤ 2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2) + C * (2 * C * Cη ^ 2 * ζ x ^ 2) := by
            gcongr
            exact (hB x hxB).2.1
        _ = _ := by ring
    · rw [indicator_of_notMem hxB, add_zero, hwd, (hη1 x hxB).1, (hη1 x hxB).2, smul_zero,
        add_zero, one_smul]
      have h5 := ha0 x
      calc _ ≤ C * a x * ‖fderiv ℝ z x‖ ^ 2 := by gcongr
        _ ≤ 2 * (C * a x * ‖fderiv ℝ z x‖ ^ 2) := by
            have : 0 ≤ C * a x * ‖fderiv ℝ z x‖ ^ 2 := by positivity
            linarith
        _ = _ := by ring
  have T1 : ∫⁻ x in Q, ENNReal.ofReal (|r x| * |w x|) ≤
      ENNReal.ofReal (κ * (2 * C * I)) + ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * (P * I)) +
        ENNReal.ofReal κ⁻¹ * N₁ := by
    have hH : Measurable (Q.indicator fun x => ENNReal.ofReal |r x|) :=
      (ENNReal.measurable_ofReal.comp hr.continuous.abs.measurable).indicator hQm
    have hQ' : MeasurableSet (Q ∩ {x : Pos d | r₀ < ‖x‖}) :=
      hQm.inter (measurableSet_lt measurable_const measurable_norm)
    have mE : Measurable fun x => ENNReal.ofReal (κ * (2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_const.mul cI)).measurable
    have mB : Measurable ((BR d R).indicator fun x =>
        ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * ζ x ^ 2)) :=
      (ENNReal.measurable_ofReal.comp (continuous_const.mul cζ).measurable).indicator hBm
    calc ∫⁻ x in Q, ENNReal.ofReal (|r x| * |w x|)
        = ∫⁻ x, Q.indicator (fun x => ENNReal.ofReal |r x|) x * ENNReal.ofReal |w x| := by
          rw [← lintegral_indicator hQm]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ Q
          · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_mul (abs_nonneg _)]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖) * ∫⁻ t in Ioi (1 : ℝ),
            Q.indicator (fun x => ENNReal.ofReal |r x|) (t • y) * ENNReal.ofReal (t ^ (d - 1)) :=
          hardy hd (hws.of_le (by simp)) (by linarith : 0 < r₀ + 1) hw0 hH
      _ ≤ ∫⁻ y, (Q ∩ {x : Pos d | r₀ < ‖x‖}).indicator (fun y =>
            ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖ * (rayMass ℓ r y * (‖y‖ ^ d)⁻¹))) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : r₀ < ‖y‖
          · by_cases hyQ : y ∈ Q
            · rw [indicator_of_mem (show y ∈ Q ∩ {x : Pos d | r₀ < ‖x‖} from ⟨hyQ, hy⟩),
                lintegral_ray hℓ hr.continuous
                (norm_pos_iff.1 (by linarith)), ← ENNReal.ofReal_mul (by positivity)]
            · have h1 : ∫⁻ t in Ioi (1 : ℝ), Q.indicator (fun x => ENNReal.ofReal |r x|) (t • y) *
                  ENNReal.ofReal (t ^ (d - 1)) = 0 := by
                rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => ?_,
                  lintegral_zero]
                rw [indicator_of_notMem fun h => hyQ (mem_cell_of_smul hℓ (mem_Ioi.1 ht).le h),
                  zero_mul]
              rw [h1, mul_zero]
              exact zero_le
          · rw [hwd0 y (not_lt.1 hy), norm_zero, mul_zero, ENNReal.ofReal_zero, zero_mul]
            exact zero_le
      _ = ∫⁻ y in Q ∩ {x : Pos d | r₀ < ‖x‖},
            ENNReal.ofReal (‖y‖ * ‖fderiv ℝ w y‖ * (rayMass ℓ r y * (‖y‖ ^ d)⁻¹)) :=
          lintegral_indicator hQ' _
      _ ≤ ∫⁻ y in Q ∩ {x : Pos d | r₀ < ‖x‖},
            (ENNReal.ofReal (κ * (2 * C * (a y * ‖fderiv ℝ z y‖ ^ 2))) +
            (BR d R).indicator (fun x =>
              ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * ζ x ^ 2)) y +
            ENNReal.ofReal κ⁻¹ *
              ENNReal.ofReal (rayMass ℓ r y ^ 2 * (q₁ y)⁻¹ * (‖y‖ ^ d)⁻¹)) := by
          refine setLIntegral_mono' hQ' fun y hy => ?_
          have hy0 : 0 < ‖y‖ := by linarith [hy.2.out]
          have h1 := young_ray (n := ‖y‖) (D := ‖fderiv ℝ w y‖) (m := rayMass ℓ r y)
            (pow_pos hy0 d) (hq₁ y) hκ0
          have h2 := mul_le_mul_of_nonneg_left (hwb y hy.1 hy.2) hκ0.le
          have h3 : ENNReal.ofReal (κ * (BR d R).indicator
              (fun x => 2 * C ^ 2 * Cη ^ 2 * ζ x ^ 2) y) = (BR d R).indicator (fun x =>
              ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * ζ x ^ 2)) y := by
            by_cases hyB : y ∈ BR d R
            · rw [indicator_of_mem hyB, indicator_of_mem hyB]; congr 1; ring
            · rw [indicator_of_notMem hyB, indicator_of_notMem hyB, mul_zero, ENNReal.ofReal_zero]
          rw [← h3, ← ENNReal.ofReal_mul (by positivity)]
          refine (ENNReal.ofReal_le_ofReal (h1.trans (add_le_add h2 le_rfl))).trans ?_
          rw [mul_add]
          exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
      _ = (∫⁻ y in Q ∩ {x : Pos d | r₀ < ‖x‖},
              ENNReal.ofReal (κ * (2 * C * (a y * ‖fderiv ℝ z y‖ ^ 2)))) +
            (∫⁻ y in Q ∩ {x : Pos d | r₀ < ‖x‖}, (BR d R).indicator (fun x =>
              ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * ζ x ^ 2)) y) +
            ENNReal.ofReal κ⁻¹ * N₁ := by
          have mEB : Measurable fun x => ENNReal.ofReal (κ * (2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2))) +
            (BR d R).indicator (fun x =>
              ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * ζ x ^ 2)) x := mE.add mB
          rw [lintegral_add_left mEB, lintegral_add_left mE,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
          · refine (lintegral_mono_set inter_subset_left).trans (le_of_eq ?_)
            have c1 : Continuous fun x => κ * (2 * C * (a x * ‖fderiv ℝ z x‖ ^ 2)) :=
              continuous_const.mul (continuous_const.mul cI)
            rw [← ofReal_integral_eq_lintegral_ofReal (intCell c1) (.of_forall fun x => by
              have := (ha0 x).le
              positivity), integral_const_mul, integral_const_mul]
          · refine (setLIntegral_le_lintegral _ _).trans ?_
            rw [lintegral_indicator hBm]
            exact lBζ _ (by positivity)
  -- the sum
  have hsum : ENNReal.ofReal I ≤ ENNReal.ofReal (I / 2) +
      ENNReal.ofReal (κ⁻¹ * (1 + b⁻¹)) * (N₁ + N₂) := by
    have h1 : ENNReal.ofReal I ≤ ∫⁻ x in Q, ENNReal.ofReal (|r x| * |ζ x|) := by
      have c1 : Continuous fun x => |r x| * |ζ x| := hr.continuous.abs.mul hζs.continuous.abs
      rw [← ofReal_integral_eq_lintegral_ofReal (intCell c1) (.of_forall fun x => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e1, ← integral_neg]
      refine setIntegral_mono (intCell (hr.continuous.mul hζs.continuous).neg) (intCell c1)
        fun x => ?_
      rw [← abs_mul]
      exact neg_le_abs _
    have h2 : ∫⁻ x in Q, ENNReal.ofReal (|r x| * |ζ x|) ≤
        (∫⁻ x in Q, ENNReal.ofReal (|r x| * |w x|)) +
          ∫⁻ x in BR d R, ENNReal.ofReal (|r x| * |ζ x|) := by
      have m1 : Measurable fun x => ENNReal.ofReal (|r x| * |w x|) :=
        ENNReal.measurable_ofReal.comp (hr.continuous.abs.mul hws.continuous.abs).measurable
      calc _ ≤ ∫⁻ x in Q, (ENNReal.ofReal (|r x| * |w x|) +
            (BR d R).indicator (fun x => ENNReal.ofReal (|r x| * |ζ x|)) x) := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ BR d R
            · rw [indicator_of_mem hx]
              exact le_add_self
            · rw [indicator_of_notMem hx, add_zero]
              simp only [hw, (hη1 x hx).1, one_mul, le_refl]
        _ = (∫⁻ x in Q, ENNReal.ofReal (|r x| * |w x|)) +
            ∫⁻ x in Q, (BR d R).indicator (fun x => ENNReal.ofReal (|r x| * |ζ x|)) x :=
            lintegral_add_left m1 _
        _ ≤ _ := by
            refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
            exact lintegral_indicator hBm _
    refine (h1.trans (h2.trans (add_le_add T1 T2))).trans ?_
    have h3 : ENNReal.ofReal (κ * (2 * C * I)) +
        ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * (P * I)) + ENNReal.ofReal (κ * (P * I)) ≤
          ENNReal.ofReal (I / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : κ * K₁ = 1 / 2 := by rw [hκ]; field_simp
      calc _ = κ * (K₁ - 1) * I := by rw [hK₁]; ring
        _ ≤ κ * K₁ * I := by gcongr; linarith
        _ = _ := by rw [h4]; ring
    have h5 : ENNReal.ofReal κ⁻¹ * N₁ ≤ ENNReal.ofReal (κ⁻¹ * (1 + b⁻¹)) * N₁ := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by linarith [inv_pos.2 hb])
    have h6 : ENNReal.ofReal (κ⁻¹ * b⁻¹) * N₂ ≤ ENNReal.ofReal (κ⁻¹ * (1 + b⁻¹)) * N₂ := by
      gcongr
      linarith
    calc _ = ENNReal.ofReal (κ * (2 * C * I)) +
          ENNReal.ofReal (κ * (2 * C ^ 2 * Cη ^ 2) * (P * I)) + ENNReal.ofReal (κ * (P * I)) +
          (ENNReal.ofReal κ⁻¹ * N₁ + ENNReal.ofReal (κ⁻¹ * b⁻¹) * N₂) := by abel
      _ ≤ _ := by
          rw [mul_add]
          exact add_le_add h3 (add_le_add h5 h6)
  have h7 : ENNReal.ofReal I = ENNReal.ofReal (I / 2) + ENNReal.ofReal (I / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h8 : ENNReal.ofReal (I / 2) ≤ ENNReal.ofReal (κ⁻¹ * (1 + b⁻¹)) * (N₁ + N₂) := by
    rw [h7] at hsum
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hsum
  calc ENNReal.ofReal I = 2 * ENNReal.ofReal (I / 2) := by rw [h7, two_mul]
    _ ≤ 2 * (ENNReal.ofReal (κ⁻¹ * (1 + b⁻¹)) * (N₁ + N₂)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp

end F1

end NextOrder.OneTheorem.Upper

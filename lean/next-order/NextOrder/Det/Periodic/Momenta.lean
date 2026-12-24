module

public import NextOrder.Det.Periodic.Characters

/-!
# A piecewise affine map of the momentum (Step 3)

`y ↦ ⌊y⌋ + q (1 + {y})` maps each unit interval `[k,k+1)` onto `[k+q,k+2q)`.  The map `sig i₀ ε q`
of `ℝ^d` acts in this way on the coordinate `i₀`, on the scale `ε`.  For `0 < q ≤ 1/2`:

* it moves no point by more than `ε` (`norm_sig_sub_le`);
* it commutes with the translations by vectors whose coordinate `i₀` is a multiple of `ε`
  (`sig_add`);
* its image is `slab i₀ ε q`, where the fractional part of `ζ i₀ / ε` lies in `[q,2q)`, and
  `q ∫ F(σ(ζ)) dζ = ∫_{slab} F` (`lintegral_sig`).

For `q = 1/2, 1/4, 1/8, …` the slabs are disjoint and cover `ℝ^d` up to a null set (`tsum_slab`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.PerDet

open Loc (L2 latt)

variable {d : ℕ}

/-- `⌊y⌋ + q (1 + {y})`. -/
def sg (q y : ℝ) : ℝ := ⌊y⌋ + q * (1 + Int.fract y)

theorem measurable_sg (q : ℝ) : Measurable (sg q) := by unfold sg; fun_prop

theorem sg_add_int (q y : ℝ) (n : ℤ) : sg q (y + n) = sg q y + n := by
  simp only [sg, Int.floor_add_intCast, Int.fract_add_intCast]; push_cast; ring

theorem abs_sg_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (y : ℝ) : |sg q y - y| ≤ 1 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have h2 : (⌊y⌋ : ℝ) = y - Int.fract y := (Int.self_sub_fract y).symm
  rw [sg, h2, abs_le]
  constructor <;> nlinarith

/-- The map of the momenta. -/
def sig (i₀ : Fin d) (ε q : ℝ) (ζ : Pos d) : Pos d :=
  WithLp.toLp 2 (Function.update ζ.ofLp i₀ (ε * sg q (ζ i₀ / ε)))

variable (i₀ : Fin d) {ε q : ℝ}

theorem sig_same (ε q : ℝ) (ζ : Pos d) : sig i₀ ε q ζ i₀ = ε * sg q (ζ i₀ / ε) := by simp [sig]

theorem sig_ne (ε q : ℝ) (ζ : Pos d) {i : Fin d} (hi : i ≠ i₀) : sig i₀ ε q ζ i = ζ i := by
  simp [sig, hi]

theorem measurable_sig (ε q : ℝ) : Measurable (sig i₀ ε q) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  by_cases hi : i = i₀
  · subst hi
    simp only [Function.update_self]
    exact measurable_const.mul ((measurable_sg q).comp
      ((by fun_prop : Measurable fun ζ : Pos d => ζ i / ε)))
  · simp only [Function.update_of_ne hi]
    fun_prop

/-- Translations by vectors whose coordinate `i₀` is a multiple of `ε`. -/
theorem sig_add {b : Pos d} (hε : 0 < ε) (q : ℝ) {n : ℤ} (hb : b i₀ = ε * n) (ζ : Pos d) :
    sig i₀ ε q (ζ + b) = sig i₀ ε q ζ + b := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    rw [sig_same, PiLp.add_apply, PiLp.add_apply, sig_same, hb, add_div,
      mul_div_cancel_left₀ _ hε.ne', sg_add_int]
    ring
  · rw [sig_ne _ _ _ _ hi, PiLp.add_apply, PiLp.add_apply, sig_ne _ _ _ _ hi]

theorem norm_sig_sub_le (hε : 0 < ε) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (ζ : Pos d) :
    ‖sig i₀ ε q ζ - ζ‖ ≤ ε := by
  have e : sig i₀ ε q ζ - ζ = EuclideanSpace.single i₀ (ε * (sg q (ζ i₀ / ε) - ζ i₀ / ε)) := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      rw [PiLp.sub_apply, sig_same, PiLp.single_apply, ite_eq_left rfl]
      field_simp
    · rw [PiLp.sub_apply, sig_ne _ _ _ _ hi, PiLp.single_apply, ite_eq_right hi, sub_self]
  rw [e, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  exact mul_le_of_le_one_right hε.le (abs_sg_sub_le hq0 hq _)

/-- The image of `sig`. -/
def slab (i₀ : Fin d) (ε q : ℝ) : Set (Pos d) := {ζ | Int.fract (ζ i₀ / ε) ∈ Ico q (2 * q)}

theorem measurableSet_slab (ε q : ℝ) : MeasurableSet (slab i₀ ε q) :=
  (measurable_fract.comp (by fun_prop : Measurable fun ζ : Pos d => ζ i₀ / ε)) measurableSet_Ico

/-- An affine map that contracts one coordinate by the factor `q`. -/
theorem lintegral_scale (hq0 : 0 < q) (c : Pos d) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal q *
        ∫⁻ ζ : Pos d, F (WithLp.toLp 2 (fun i => (if i = i₀ then q else 1) * ζ i) + c)
      = ∫⁻ ζ, F ζ := by
  classical
  set D : Fin d → ℝ := fun i => if i = i₀ then q else 1 with hD
  have hdet : (Matrix.diagonal D).det = q := by
    rw [Matrix.det_diagonal, hD, Finset.prod_ite_eq' Finset.univ i₀ fun _ => q]; simp
  have hm := Real.smul_map_diagonal_volume_pi (D := D) (by rw [hdet]; exact hq0.ne')
  rw [hdet, abs_of_pos hq0] at hm
  have hP := PiLp.volume_preserving_toLp (Fin d)
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun x => F (WithLp.toLp 2 x + c) with hG
  have mG : Measurable G := hF.comp ((PiLp.continuous_toLp 2 _).measurable.add_const c)
  have mD : Measurable (Matrix.diagonal D).mulVecLin :=
    (LinearMap.continuous_on_pi _).measurable
  have e1 : ∫⁻ ζ : Pos d, F (WithLp.toLp 2 (fun i => D i * ζ i) + c) =
      ∫⁻ x, G ((Matrix.diagonal D).mulVecLin x) := by
    have m1 : Measurable fun ζ : Pos d => F (WithLp.toLp 2 (fun i => D i * ζ i) + c) :=
      hF.comp (((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.2 fun i => by fun_prop)).add_const c)
    rw [← hP.lintegral_comp m1]
    refine lintegral_congr fun x => ?_
    simp only [hG]
    congr 3
    funext i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  rw [e1, ← lintegral_map mG mD, ← smul_eq_mul, ← lintegral_smul_measure]
  change ∫⁻ x, G x ∂(ENNReal.ofReal q • Measure.map (Matrix.diagonal D).mulVecLin volume) = _
  rw [hm, ← lintegral_add_right_eq_self F c]
  exact hP.lintegral_comp (hF.comp (measurable_id.add_const c))

/-- **Change of variables.** -/
theorem lintegral_sig (hε : 0 < ε) (hq0 : 0 < q) (hq : q ≤ 1 / 2) {F : Pos d → ℝ≥0∞}
    (hF : Measurable F) :
    ENNReal.ofReal q * ∫⁻ ζ, F (sig i₀ ε q ζ) = ∫⁻ ζ in slab i₀ ε q, F ζ := by
  have my : Measurable fun ζ : Pos d => ζ i₀ / ε := by fun_prop
  let St : ℤ → Set (Pos d) := fun k => {ζ | ⌊ζ i₀ / ε⌋ = k}
  let Sr : ℤ → Set (Pos d) := fun k => {ζ | ζ i₀ / ε ∈ Ico (k + q) (k + 2 * q)}
  have mt (k : ℤ) : MeasurableSet (St k) :=
    (Int.measurable_floor.comp my) (measurableSet_singleton k)
  have mr (k : ℤ) : MeasurableSet (Sr k) := my measurableSet_Ico
  let c : ℤ → Pos d := fun k => EuclideanSpace.single i₀ (ε * (k + q - q * k))
  let T : Pos d → Pos d := fun ζ => WithLp.toLp 2 (fun i => (if i = i₀ then q else 1) * ζ i)
  have Ti (k : ℤ) (ζ : Pos d) : (T ζ + c k) i₀ / ε = k + q * (1 + (ζ i₀ / ε - k)) := by
    simp only [T, c, PiLp.add_apply, PiLp.single_apply, ite_true]
    field_simp; ring
  have hT (k : ℤ) (ζ : Pos d) (h : ζ ∈ St k) : sig i₀ ε q ζ = T ζ + c k := by
    have h' : ⌊ζ i₀ / ε⌋ = k := h
    ext i
    by_cases hi : i = i₀
    · subst hi
      have h2 := Ti k ζ
      rw [div_eq_iff hε.ne'] at h2
      rw [h2, sig_same, sg, Int.fract, h']; ring
    · rw [sig_ne _ _ _ _ hi]
      simp [T, c, hi]
  have iff (k : ℤ) (ζ : Pos d) : ζ ∈ St k ↔ T ζ + c k ∈ Sr k := by
    change ⌊ζ i₀ / ε⌋ = k ↔ (T ζ + c k) i₀ / ε ∈ Ico ((k : ℝ) + q) (k + 2 * q)
    rw [Ti, Int.floor_eq_iff, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra h3; nlinarith
      · by_contra h3; nlinarith
  have e1 : ∫⁻ ζ, F (sig i₀ ε q ζ) = ∑' k, ∫⁻ ζ, (Sr k).indicator F (T ζ + c k) := by
    have p1 (ζ : Pos d) : F (sig i₀ ε q ζ) = ∑' k, (Sr k).indicator F (T ζ + c k) := by
      rw [tsum_eq_single ⌊ζ i₀ / ε⌋]
      · rw [indicator_of_mem ((iff _ ζ).1 rfl), hT _ ζ rfl]
      · intro k hk
        exact indicator_of_notMem (fun h => hk ((iff k ζ).2 h).symm) _
    simp_rw [p1]
    refine lintegral_tsum fun k => ?_
    exact ((hF.indicator (mr k)).comp (((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun i => by fun_prop)).add_const (c k))).aemeasurable
  have e2 (k : ℤ) : ENNReal.ofReal q * ∫⁻ ζ, (Sr k).indicator F (T ζ + c k) =
      ∫⁻ ζ, (Sr k).indicator F ζ := lintegral_scale i₀ hq0 (c k) (hF.indicator (mr k))
  rw [e1, ← ENNReal.tsum_mul_left]
  simp_rw [e2]
  rw [← lintegral_tsum fun k => (hF.indicator (mr k)).aemeasurable,
    ← lintegral_indicator (measurableSet_slab i₀ ε q)]
  refine lintegral_congr fun ζ => ?_
  have fl (k : ℤ) (h : ζ ∈ Sr k) : ⌊ζ i₀ / ε⌋ = k := by
    have h1 : ζ i₀ / ε ∈ Ico ((k : ℝ) + q) (k + 2 * q) := h
    exact Int.floor_eq_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [tsum_eq_single ⌊ζ i₀ / ε⌋ fun k hk => indicator_of_notMem (fun h => hk (fl k h).symm) _]
  have : ζ ∈ Sr ⌊ζ i₀ / ε⌋ ↔ ζ ∈ slab i₀ ε q := by
    change ζ i₀ / ε ∈ Ico ((⌊ζ i₀ / ε⌋ : ℝ) + q) (⌊ζ i₀ / ε⌋ + 2 * q) ↔
      Int.fract (ζ i₀ / ε) ∈ Ico q (2 * q)
    rw [Int.fract, mem_Ico, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : ζ ∈ slab i₀ ε q
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))]

/-- The slabs with `q = 2^{-(l+1)}` cover almost everything exactly once. -/
theorem tsum_slab (hε : 0 < ε) (F : Pos d → ℝ≥0∞) :
    ∑' l : ℕ, ∫⁻ ζ in slab i₀ ε ((2 : ℝ)⁻¹ ^ (l + 1)), F ζ = ∫⁻ ζ, F ζ := by
  have dis : Pairwise (Function.onFun Disjoint fun l : ℕ =>
      slab (d := d) i₀ ε ((2 : ℝ)⁻¹ ^ (l + 1))) := by
    have key : ∀ m n : ℕ, m < n → Disjoint (slab (d := d) i₀ ε ((2 : ℝ)⁻¹ ^ (m + 1)))
        (slab i₀ ε ((2 : ℝ)⁻¹ ^ (n + 1))) := fun m n hmn => by
      refine Set.disjoint_left.2 fun ζ h1 h2 => ?_
      have a1 : (2 : ℝ)⁻¹ ^ (m + 1) ≤ Int.fract (ζ i₀ / ε) := h1.1
      have a2 : Int.fract (ζ i₀ / ε) < 2 * (2 : ℝ)⁻¹ ^ (n + 1) := h2.2
      have a3 : 2 * (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
        have : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
        rw [pow_succ]; linarith
      linarith
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  rw [← lintegral_iUnion (fun l => measurableSet_slab i₀ ε _) dis,
    ← setLIntegral_univ (μ := volume) F]
  refine setLIntegral_congr (eventuallyEqSet_univ.2 ?_)
  have hn : ∀ᵐ ζ : Pos d, ∀ k : ℤ, ζ i₀ ≠ ε * k := by
    rw [ae_all_iff]
    intro k
    have h1 : ∀ᵐ x : Fin d → ℝ, x i₀ ≠ ε * k :=
      Measure.ae_eval_ne (μ := fun _ : Fin d => (volume : Measure ℝ)) i₀ (ε * k)
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h1
  filter_upwards [hn] with ζ hζ
  set f := Int.fract (ζ i₀ / ε) with hf
  have f0 : 0 < f := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => hζ ⌊ζ i₀ / ε⌋ ?_
    have h2 := Int.self_sub_fract (ζ i₀ / ε)
    rw [← hf, ← h, sub_zero, div_eq_iff hε.ne'] at h2
    exact h2.trans (mul_comm _ _)
  have f1 : f < 1 := Int.fract_lt_one _
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow f0 (one_lt_two (α := ℝ))
  have n0 : n < 0 := by
    by_contra h
    exact absurd (one_le_zpow₀ (one_le_two (α := ℝ)) (not_lt.1 h)) (not_le.2 (hn1.trans_lt f1))
  obtain ⟨l, hl⟩ : ∃ l : ℕ, n = -((l + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
  refine mem_iUnion.2 ⟨l, ?_⟩
  have e : (2 : ℝ) ^ n = (2 : ℝ)⁻¹ ^ (l + 1) := by rw [hl, zpow_neg, zpow_natCast, inv_pow]
  rw [zpow_add_one₀ two_ne_zero] at hn2
  exact ⟨e ▸ hn1, by rw [← e, mul_comm]; exact hn2⟩

end NextOrder.PerDet

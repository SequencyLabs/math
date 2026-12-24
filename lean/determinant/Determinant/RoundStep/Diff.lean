/-
The test for the differences of the relative error at two points.
-/
module

public import Determinant.RoundStep.Form
public import Determinant.Rounding.Test
public import Determinant.Slack.States

/-!
# The difference test

For a translation `z` let `dfun z f x = √ρ(x+z) √ρ(x) (f(x+z) - f(x))² / max (φ(x+z)) (φ(x))`, where
`φ = rph` is the relative slack plus `N^(-2/3)`.  The test `testC` has the value `κ dfun z e`, where
`e` is the relative error of the density.  The right side of the rounding lemma, summed over the
translations `t e_j`, is at most `8 κ t² kp (T(slack) + ∫ |∇√ρ|²)`.

`sum_dform_le` bounds the same form for every matrix `M` by `t² C ‖M‖²`, where `C` depends on the
state but not on `t`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix
open Kinetic.Textbook

namespace Determinant.RoundStep

open Rounding

variable {d n m N : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-! ## Integrals of differences -/

/-- `|t|²` in `[0, ∞]`. -/
theorem enorm_sq_eq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Integration of a pointwise bound by squared differences, summed over the directions. -/
theorem sum_lintegral_diff_le (hρ : Admissible ρ G) {U : Rd d → Vec m} (hU : MemLp U 2 volume)
    (hE : energy U ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) {t : ℝ} {f : Fin d → Rd d → ℝ}
    (h : ∀ j x, f j x ≤ a * (‖U (x + t • ev j) - U x‖ ^ 2 +
      (√(ρ (x + t • ev j)) - √(ρ x)) ^ 2)) :
    ∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ≤
      ENNReal.ofReal (t ^ 2 * (a * ((energy U).toReal + ∑ j, ∫ x, G j x ^ 2))) := by
  have hs := hρ.sqrt_memLp
  have h1 (j : Fin d) : ∫⁻ x, ENNReal.ofReal (f j x) ≤ ENNReal.ofReal a *
      (Kinetic.diffSq U (t • ev j) + Kinetic.diffSq (fun x => √(ρ x)) (t • ev j)) := by
    unfold Kinetic.diffSq
    rw [← lintegral_add_left' (Kinetic.aemeasurable_diff hU.aestronglyMeasurable _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ha]
    refine ENNReal.ofReal_le_ofReal ((h j x).trans_eq ?_)
    rw [Real.norm_eq_abs, sq_abs]
  have hp := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    integral_nonneg (μ := (volume : Measure (Rd d))) fun x => sq_nonneg (G j x)
  calc _ ≤ ∑ j, ENNReal.ofReal a *
        (Kinetic.diffSq U (t • ev j) + Kinetic.diffSq (fun x => √(ρ x)) (t • ev j)) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ENNReal.ofReal a * (∑ j, Kinetic.diffSq U (t • ev j) +
        ∑ j, Kinetic.diffSq (fun x => √(ρ x)) (t • ev j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal a * (‖t‖ₑ ^ 2 * energy U +
        ‖t‖ₑ ^ 2 * ENNReal.ofReal (∑ j, ∫ x, G j x ^ 2)) := by
        gcongr
        · exact sum_diffSq_le_energy hU t
        · refine (sum_diffSq_le_dirichlet hs t).trans ?_
          gcongr
          exact admissible_dirichlet_sqrt_le hρ
    _ = _ := by
        rw [← mul_add, ← ENNReal.ofReal_toReal hE, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hp, enorm_sq_eq,
          ← ENNReal.ofReal_mul (sq_nonneg t), ← ENNReal.ofReal_mul ha]
        congr 1
        ring

/-- A bound of lower integrals gives a bound of integrals. -/
theorem sum_integral_le_of_lintegral {ι : Type*} [Fintype ι] {f : ι → Rd d → ℝ}
    (h0 : ∀ j x, 0 ≤ f j x) (hm : ∀ j, Measurable (f j)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ≤ ENNReal.ofReal a) : ∑ j, ∫ x, f j x ≤ a := by
  have h1 (j : ι) : ∫ x, f j x = (∫⁻ x, ENNReal.ofReal (f j x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall (h0 j)) (hm j).aestronglyMeasurable
  have h2 : ∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  simp_rw [h1]
  rw [← ENNReal.toReal_sum fun j _ => ENNReal.sum_ne_top.1 h2 j (Finset.mem_univ j)]
  exact ENNReal.toReal_le_of_le_ofReal ha h

/-! ## The difference form -/

/-- The weight `√ρ(x+z) √ρ(x) / max (φ(x+z)) (φ(x))`. -/
def dwt (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (z x : Rd d) : ℝ :=
  √(ρ (x + z)) * √(ρ x) / max (rph N ρ lam W (x + z)) (rph N ρ lam W x)

/-- `√ρ(x+z) √ρ(x) (f(x+z) - f(x))² / max (φ(x+z)) (φ(x))`. -/
def dfun (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (z : Rd d) (f : Rd d → ℝ)
    (x : Rd d) : ℝ := dwt N ρ lam W z x * (f (x + z) - f x) ^ 2

/-- The integral of `dfun` for the form of the matrix `M`, in `[0, ∞]`. -/
def dform (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n)
    (M : Matrix (Fin n) (Fin n) ℝ) (z : Rd d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (dfun N ρ lam W z (qf ρ lam W M) x)

/-- The maximum of `φ` at two points is positive. -/
theorem max_pos (h : PosState ρ W lam) (hN : 1 ≤ N) (z x : Rd d) :
    0 < max (rph N ρ lam W (x + z)) (rph N ρ lam W x) := lt_max_of_lt_right (h.rph_pos hN x)

/-- The weight is not negative. -/
theorem dwt_nonneg (h : PosState ρ W lam) (hN : 1 ≤ N) (z x : Rd d) :
    0 ≤ dwt N ρ lam W z x :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (max_pos h hN z x).le

/-- `dfun` is not negative. -/
theorem dfun_nonneg (h : PosState ρ W lam) (hN : 1 ≤ N) (z : Rd d) (f : Rd d → ℝ) (x : Rd d) :
    0 ≤ dfun N ρ lam W z f x := mul_nonneg (dwt_nonneg h hN z x) (sq_nonneg _)

/-- The weight is measurable. -/
theorem measurable_dwt (h : PosState ρ W lam) (z : Rd d) : Measurable (dwt N ρ lam W z) := by
  have h1 : Measurable fun x : Rd d => x + z := measurable_add_const z
  have h2 := h.measurable_rph N
  exact ((h.measurable.sqrt.comp h1).mul h.measurable.sqrt).div ((h2.comp h1).max h2)

/-- `dfun` is measurable for a measurable `f`. -/
theorem measurable_dfun (h : PosState ρ W lam) (z : Rd d) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable (dfun N ρ lam W z f) :=
  (measurable_dwt h z).mul (((hf.comp (measurable_add_const z)).sub hf).pow_const 2)

/-- `√ρ(x+z) √ρ(x) ≤ ρ(x+z) + ρ(x)`, divided by the maximum of `φ`. -/
theorem dwt_le (h : PosState ρ W lam) (hN : 1 ≤ N) (z x : Rd d) :
    dwt N ρ lam W z x ≤ ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ * (ρ (x + z) + ρ x) := by
  have ha := PosState.rpow_pos hN
  have h1 : √(ρ (x + z)) * √(ρ x) ≤ ρ (x + z) + ρ x := by
    have h2 := Real.sq_sqrt (h.nonneg (x + z))
    have h3 := Real.sq_sqrt (h.nonneg x)
    nlinarith [sq_nonneg (√(ρ (x + z)) - √(ρ x)), sq_nonneg (√(ρ (x + z))), sq_nonneg (√(ρ x))]
  rw [dwt, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ ha ((h.rpow_le_rph N x).trans (le_max_right _ _))) h1
    (by positivity) (inv_pos.2 ha).le

/-- The difference form of a sum of matrices. -/
theorem dform_le_add (h : PosState ρ W lam) (hN : 1 ≤ N) (M M' : Matrix (Fin n) (Fin n) ℝ)
    (z : Rd d) : dform N ρ lam W M z ≤
      2 * dform N ρ lam W M' z + 2 * dform N ρ lam W (M - M') z := by
  have hq (x : Rd d) : qf ρ lam W M x = qf ρ lam W M' x + qf ρ lam W (M - M') x := by
    rw [qf, qf, qf, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hm (M : Matrix (Fin n) (Fin n) ℝ) := measurable_dfun (N := N) h z (h.measurable_qf M)
  unfold dform
  rw [← lintegral_const_mul _ (hm M').ennreal_ofReal, ← lintegral_const_mul _
    (hm (M - M')).ennreal_ofReal, ← lintegral_add_left ((hm M').ennreal_ofReal.const_mul 2)]
  refine lintegral_mono fun x => ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two (dfun_nonneg h hN z _ x))
      (mul_nonneg zero_le_two (dfun_nonneg h hN z _ x))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := dwt_nonneg h hN z x
  simp only [dfun, hq]
  nlinarith [mul_nonneg h3 (sq_nonneg ((qf ρ lam W M' (x + z) - qf ρ lam W M' x) -
    (qf ρ lam W (M - M') (x + z) - qf ρ lam W (M - M') x)))]

/-! ## The bound for every matrix -/

/-- `∑ lam_i⁻¹ ≥ 1`, because there is at least one component and `lam_i ≤ 1`. -/
theorem one_le_sum_inv (h : PosState ρ W lam) : 1 ≤ ∑ i, (lam i)⁻¹ := by
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := h.one_le
    simp only [frac, Finset.univ_eq_empty, Finset.sum_empty] at h1
    linarith
  exact ((one_le_inv₀ (h.pos i)).2 (h.state.le_one i)).trans
    (Finset.single_le_sum (f := fun k => (lam k)⁻¹) (fun k _ => (inv_pos.2 (h.pos k)).le)
      (Finset.mem_univ i))

/-- `√ρ √ρ' |nv - nv'|²` is bounded by squared differences. -/
theorem mul_nv_sub_le (h : PosState ρ W lam) (x y : Rd d) :
    √(ρ x) * √(ρ y) * ((nv ρ lam W x - nv ρ lam W y) ⬝ᵥ (nv ρ lam W x - nv ρ lam W y)) ≤
      2 * (∑ i, (lam i)⁻¹) * (‖unc lam W x - unc lam W y‖ ^ 2 + (√(ρ x) - √(ρ y)) ^ 2) := by
  set c := ∑ i, (lam i)⁻¹ with hc
  have hc1 : 1 ≤ c := one_le_sum_inv h
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hs0 : 0 < √c := Real.sqrt_pos.2 hc0
  have hs1 : √c ^ 2 = c := Real.sq_sqrt hc0.le
  have hw (x : Rd d) : ‖(√c)⁻¹ • unc lam W x‖ ≤ √(ρ x) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hs1, inv_mul_le_iff₀ hc0,
      ← h.norm_sq x]
    exact norm_unc_sq_le h.pos x
  have h1 := mul_norm_quot_sub_sq_le (hw x) (hw y)
  have h2 : (nv ρ lam W x - nv ρ lam W y) ⬝ᵥ (nv ρ lam W x - nv ρ lam W y) =
      ‖(√(ρ x))⁻¹ • unc lam W x - (√(ρ y))⁻¹ • unc lam W y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have h3 : ‖(√(ρ x))⁻¹ • (√c)⁻¹ • unc lam W x - (√(ρ y))⁻¹ • (√c)⁻¹ • unc lam W y‖ ^ 2 =
      c⁻¹ * ‖(√(ρ x))⁻¹ • unc lam W x - (√(ρ y))⁻¹ • unc lam W y‖ ^ 2 := by
    rw [smul_comm, smul_comm (√(ρ y))⁻¹, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, hs1]
  have h4 : ‖(√c)⁻¹ • unc lam W x - (√c)⁻¹ • unc lam W y‖ ^ 2 =
      c⁻¹ * ‖unc lam W x - unc lam W y‖ ^ 2 := by
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hs1]
  rw [h3, h4] at h1
  rw [h2]
  have h5 : c * (√(ρ x) * √(ρ y) * (c⁻¹ *
      ‖(√(ρ x))⁻¹ • unc lam W x - (√(ρ y))⁻¹ • unc lam W y‖ ^ 2)) =
      √(ρ x) * √(ρ y) * ‖(√(ρ x))⁻¹ • unc lam W x - (√(ρ y))⁻¹ • unc lam W y‖ ^ 2 := by
    field_simp
  have h6 : c * (2 * (c⁻¹ * ‖unc lam W x - unc lam W y‖ ^ 2 + (√(ρ x) - √(ρ y)) ^ 2)) =
      2 * (‖unc lam W x - unc lam W y‖ ^ 2 + c * (√(ρ x) - √(ρ y)) ^ 2) := by
    field_simp
  have h7 := mul_le_mul_of_nonneg_left h1 hc0.le
  rw [h5, h6] at h7
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg ‖unc lam W x - unc lam W y‖)]

/-- The length of the sum of two normalized vectors is bounded. -/
theorem nv_add_dot_le (h : PosState ρ W lam) (x y : Rd d) :
    (nv ρ lam W x + nv ρ lam W y) ⬝ᵥ (nv ρ lam W x + nv ρ lam W y) ≤ 4 * ∑ i, (lam i)⁻¹ := by
  have h1 := h.nv_dot_le x
  have h2 := h.nv_dot_le y
  have h3 : 0 ≤ (nv ρ lam W x - nv ρ lam W y) ⬝ᵥ (nv ρ lam W x - nv ρ lam W y) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h3 ⊢
  linarith

/-- The length of the difference of two normalized vectors is bounded. -/
theorem nv_sub_dot_le (h : PosState ρ W lam) (x y : Rd d) :
    (nv ρ lam W x - nv ρ lam W y) ⬝ᵥ (nv ρ lam W x - nv ρ lam W y) ≤ 4 * ∑ i, (lam i)⁻¹ := by
  have h1 := h.nv_dot_le x
  have h2 := h.nv_dot_le y
  have h3 : 0 ≤ (nv ρ lam W x + nv ρ lam W y) ⬝ᵥ (nv ρ lam W x + nv ρ lam W y) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h3 ⊢
  linarith

/-- **The difference form of any symmetric matrix**, with a constant independent of `t`. -/
theorem sum_dform_le (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (hE : energy W ≠ ⊤) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M → ∀ t : ℝ,
      ∑ j, dform N ρ lam W M (t • ev j) ≤ ENNReal.ofReal (t ^ 2 * (fro M * C)) := by
  have hWL := memLp_of_norm_sq_le hρ h.state.measurable zero_le_one fun x => by
    rw [h.norm_sq x, one_mul]
  set c := ∑ i, (lam i)⁻¹ with hc
  have hc1 : 1 ≤ c := one_le_sum_inv h
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have ha := PosState.rpow_pos hN
  set a := ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ with haa
  have ha0 : 0 < a := inv_pos.2 ha
  have hp := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    integral_nonneg (μ := (volume : Measure (Rd d))) fun x => sq_nonneg (G j x)
  have hE' : energy (unc lam W) ≠ ⊤ := energy_scale_ne_top hWL hE _
  refine ⟨a * (4 * c) * (2 * c) * ((energy (unc lam W)).toReal + ∑ j, ∫ x, G j x ^ 2),
    mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg hp), fun M hM t => ?_⟩
  have hf := fro_nonneg M
  refine (sum_lintegral_diff_le hρ (memLp_unc hWL) hE' (a := fro M * (a * (4 * c) * (2 * c)))
    (by positivity) (t := t) fun j x => ?_).trans_eq ?_
  · set z := t • ev j
    have h1 : (qf ρ lam W M (x + z) - qf ρ lam W M x) ^ 2 ≤
        fro M * (((nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ
          (nv ρ lam W (x + z) - nv ρ lam W x)) * (4 * c)) := by
      rw [qf, qf, ← dot_sub_add hM]
      refine (sq_dot_le M _ _).trans (mul_le_mul_of_nonneg_left ?_ hf)
      exact mul_le_mul_of_nonneg_left (nv_add_dot_le h _ _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have h2 : dwt N ρ lam W z x ≤ a * (√(ρ (x + z)) * √(ρ x)) := by
      rw [dwt, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ ha ((h.rpow_le_rph N x).trans (le_max_right _ _))) (by positivity)
    have h3 := mul_nv_sub_le h (x + z) x
    have h4 : 0 ≤ (nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ
          (nv ρ lam W (x + z) - nv ρ lam W x) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    calc dfun N ρ lam W z (qf ρ lam W M) x
        ≤ a * (√(ρ (x + z)) * √(ρ x)) * (fro M * (((nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ
          (nv ρ lam W (x + z) - nv ρ lam W x)) * (4 * c))) :=
          mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
      _ = fro M * (a * (4 * c)) * (√(ρ (x + z)) * √(ρ x) *
          ((nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ (nv ρ lam W (x + z) - nv ρ lam W x))) := by
          ring
      _ ≤ fro M * (a * (4 * c)) * (2 * c * (‖unc lam W (x + z) - unc lam W x‖ ^ 2 +
          (√(ρ (x + z)) - √(ρ x)) ^ 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · congr 1
    ring

/-! ## The test -/

/-- The test with the value `κ dfun z e`. -/
def testC (N : ℕ) (ρ : Rd d → ℝ) (lam : Fin n → ℝ) (W : Rd d → Vec n) (κ : ℝ) (z : Rd d) :
    Test (Rd d) n where
  c x := κ * dwt N ρ lam W z x
  y x := nv ρ lam W (x + z) - nv ρ lam W x
  y' x := nv ρ lam W (x + z) + nv ρ lam W x
  r := 1

/-- The difference test satisfies the conditions of the rounding lemma. -/
theorem testC_adm (hN : 1 ≤ N) (hi : Integrable ρ) (h : PosState ρ W lam) {κ : ℝ} (hκ : 0 ≤ κ)
    (z : Rd d) : (testC N ρ lam W κ z).Adm volume := by
  have hv := h.measurable_nv
  have hv' : Measurable fun x => nv ρ lam W (x + z) := hv.comp (measurable_add_const z)
  have hc := (measurable_dwt (N := N) h z).const_mul κ
  have hy := hv'.sub hv
  have hy' := hv'.add hv
  refine ⟨hc, hy, hy', fun x => mul_nonneg hκ (dwt_nonneg h hN z x), le_rfl, by simp [testC], ?_⟩
  set c := ∑ i, (lam i)⁻¹ with hcc
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_sum_inv h)
  set a := ((N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ with haa
  have ha0 : 0 < a := inv_pos.2 (PosState.rpow_pos hN)
  have h1 : Integrable fun x => κ * (a * (ρ (x + z) + ρ x)) * (4 * c * (4 * c)) :=
    ((((hi.comp_add_right z).add hi).const_mul a).const_mul κ).mul_const _
  refine h1.mono' (hc.mul (((PosState.measurable_dot hy hy).mul
    (PosState.measurable_dot hy' hy')).pow_const 1)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h2 : 0 ≤ (nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ (nv ρ lam W (x + z) - nv ρ lam W x) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h3 : 0 ≤ (nv ρ lam W (x + z) + nv ρ lam W x) ⬝ᵥ (nv ρ lam W (x + z) + nv ρ lam W x) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h4 := dwt_nonneg h hN z x
  have h5 : 0 ≤ ρ (x + z) + ρ x := add_nonneg (h.nonneg _) (h.nonneg _)
  rw [Real.norm_eq_abs]
  change |κ * dwt N ρ lam W z x * (((nv ρ lam W (x + z) - nv ρ lam W x) ⬝ᵥ
    (nv ρ lam W (x + z) - nv ρ lam W x)) * ((nv ρ lam W (x + z) + nv ρ lam W x) ⬝ᵥ
      (nv ρ lam W (x + z) + nv ρ lam W x))) ^ 1| ≤ _
  rw [pow_one, abs_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (dwt_le h hN z x) hκ)
    (mul_le_mul (nv_sub_dot_le h _ _) (nv_add_dot_le h _ _) h3 (by positivity))
    (by positivity) (by positivity)

/-- The integrand of the value of the test. -/
theorem testC_val_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (κ : ℝ) (z x : Rd d) :
    (testC N ρ lam W κ z).c x * ((testC N ρ lam W κ z).val M x ^ 2) ^ (testC N ρ lam W κ z).r =
      κ * dfun N ρ lam W z (qf ρ lam W M) x := by
  simp only [testC, pow_one, Test.val, dot_sub_add hM]
  rw [mul_assoc]
  rfl

/-- `dfun` is integrable for the form of a matrix. -/
theorem integrable_dfun (hN : 1 ≤ N) (hi : Integrable ρ) (h : PosState ρ W lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (z : Rd d) :
    Integrable (dfun N ρ lam W z (qf ρ lam W M)) := by
  refine ((testC_adm hN hi h zero_le_one z).moment.const_mul (fro M)).mono'
    (measurable_dfun h z (h.measurable_qf M)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (dfun_nonneg h hN z _ x)]
  simp only [testC, pow_one, one_mul]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (dwt_nonneg h hN z x)
  rw [qf, qf, ← dot_sub_add hM]
  exact sq_dot_le M _ _

/-- The difference form is the integral of `dfun`. -/
theorem dform_eq (hN : 1 ≤ N) (hi : Integrable ρ) (h : PosState ρ W lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (z : Rd d) :
    dform N ρ lam W M z = ENNReal.ofReal (∫ x, dfun N ρ lam W z (qf ρ lam W M) x) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_dfun hN hi h hM z)
    (.of_forall (dfun_nonneg h hN z _))).symm

/-- The integrand of the right side of the rounding lemma. -/
theorem testC_slack_le (hN : 1 ≤ N) (h : PosState ρ W lam) {κ : ℝ} (hκ : 0 ≤ κ) (z x : Rd d) :
    0 ≤ (testC N ρ lam W κ z).c x * ((testC N ρ lam W κ z).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testC N ρ lam W κ z).r ∧
    (testC N ρ lam W κ z).c x * ((testC N ρ lam W κ z).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testC N ρ lam W κ z).r ≤
      κ * (8 * kp lam) * (‖slack lam W (x + z) - slack lam W x‖ ^ 2 +
        (√(ρ (x + z)) - √(ρ x)) ^ 2) := by
  have h0 : ∑ i, lam i * (1 - lam i) = frac lam := rfl
  have hk := h.kp_pos
  have hw := dwt_nonneg h hN z x
  have h1 := mul_norm_quot_sub_sq_le (h.norm_slack_le (x + z)) (h.norm_slack_le x)
  have h2 := h.nv_sub_dot_slack (x + z) x
  have h3 := h.nv_add_dot_slack_le (x + z) x
  have h4 : 0 ≤ (nv ρ lam W (x + z) + nv ρ lam W x) ⬝ᵥ
      (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
        (nv ρ lam W (x + z) + nv ρ lam W x) := by
    rw [dot_slack h.state.nonneg h.state.le_one
      (w := (√(ρ (x + z)))⁻¹ • slack lam W (x + z) + (√(ρ x))⁻¹ • slack lam W x) fun i => by
        rw [Pi.add_apply, mul_add, h.sqrt_mul_nv_slack, h.sqrt_mul_nv_slack, PiLp.add_apply]]
    exact sq_nonneg _
  have he : (testC N ρ lam W κ z).c x *
      ((testC N ρ lam W κ z).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testC N ρ lam W κ z).r =
      κ * dwt N ρ lam W z x *
        (‖(√(ρ (x + z)))⁻¹ • slack lam W (x + z) - (√(ρ x))⁻¹ • slack lam W x‖ ^ 2 *
          ((nv ρ lam W (x + z) + nv ρ lam W x) ⬝ᵥ
            (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
              (nv ρ lam W (x + z) + nv ρ lam W x)) * kp lam ^ 2) := by
    rw [h0, h.kp_sq, ← h2]
    simp only [testC, pow_one, Test.slackVal]
    rw [div_eq_mul_inv]
  rw [he]
  set q := ‖(√(ρ (x + z)))⁻¹ • slack lam W (x + z) - (√(ρ x))⁻¹ • slack lam W x‖ ^ 2
  set p := (nv ρ lam W (x + z) + nv ρ lam W x) ⬝ᵥ
    (Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal lam) *ᵥ
      (nv ρ lam W (x + z) + nv ρ lam W x)
  have hq : 0 ≤ q := sq_nonneg _
  refine ⟨by positivity, ?_⟩
  set f := max (rph N ρ lam W (x + z)) (rph N ρ lam W x) with hf
  have hf0 : 0 < f := max_pos h hN z x
  have h5 : kp lam * p ≤ 4 * f := by
    have h6 : rk ρ lam W (x + z) ≤ f := (PosState.rk_le_rph hN _).trans (le_max_left _ _)
    have h7 : rk ρ lam W x ≤ f := (PosState.rk_le_rph hN _).trans (le_max_right _ _)
    rw [PosState.rk_eq] at h6 h7
    have h8 := mul_le_mul_of_nonneg_left h3 hk.le
    linarith
  have h9 : dwt N ρ lam W z x * f = √(ρ (x + z)) * √(ρ x) := div_mul_cancel₀ _ hf0.ne'
  calc κ * dwt N ρ lam W z x * (q * p * kp lam ^ 2)
      = κ * kp lam * (dwt N ρ lam W z x * q) * (kp lam * p) := by ring
    _ ≤ κ * kp lam * (dwt N ρ lam W z x * q) * (4 * f) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = κ * (4 * kp lam) * (dwt N ρ lam W z x * f * q) := by ring
    _ = κ * (4 * kp lam) * (√(ρ (x + z)) * √(ρ x) * q) := by rw [h9]
    _ ≤ κ * (4 * kp lam) * (2 * (‖slack lam W (x + z) - slack lam W x‖ ^ 2 +
        (√(ρ (x + z)) - √(ρ x)) ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **The right side of the rounding lemma**, summed over the directions. -/
theorem testC_slack (hN : 1 ≤ N) (hρ : Admissible ρ G) (h : PosState ρ W lam)
    (hE : energy W ≠ ⊤) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    ∑ j, ∫ x, (testC N ρ lam W κ (t • ev j)).c x *
      ((testC N ρ lam W κ (t • ev j)).slackVal (Matrix.diagonal lam) x /
        ∑ i, lam i * (1 - lam i)) ^ (testC N ρ lam W κ (t • ev j)).r ≤
      t ^ 2 * (κ * (8 * kp lam) * ((energy (slack lam W)).toReal + ∑ j, ∫ x, G j x ^ 2)) := by
  have hWL := memLp_of_norm_sq_le hρ h.state.measurable zero_le_one fun x => by
    rw [h.norm_sq x, one_mul]
  have hsL : MemLp (slack lam W) 2 volume :=
    memLp_of_norm_sq_le hρ h.measurable_slack zero_le_one fun x => by
      rw [one_mul]
      exact h.norm_slack_sq_le x
  have hsE : energy (slack lam W) ≠ ⊤ := energy_scale_ne_top hWL hE _
  have hk := h.kp_pos
  have hp := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    integral_nonneg (μ := (volume : Measure (Rd d))) fun x => sq_nonneg (G j x)
  have hT := ENNReal.toReal_nonneg (a := energy (slack lam W))
  refine sum_integral_le_of_lintegral (fun j x => (testC_slack_le hN h hκ _ x).1) (fun j => ?_)
    (by positivity) (sum_lintegral_diff_le hρ hsL hsE (by positivity) fun j x =>
      (testC_slack_le hN h hκ _ x).2)
  have hA := testC_adm (N := N) hN (admissible_integrable hρ) h hκ (t • ev j)
  refine hA.c_meas.mul (((Measurable.mul ?_ ?_).div_const _).pow_const _)
  · exact PosState.measurable_dot_mulVec hA.y_meas hA.y_meas _
  · exact PosState.measurable_dot_mulVec hA.y'_meas hA.y'_meas _

end Determinant.RoundStep

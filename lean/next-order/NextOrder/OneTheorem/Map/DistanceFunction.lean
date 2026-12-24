module

public import NextOrder.OneTheorem.DefsTorus
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.Class.Potential

/-!
# Sums over the translates of a function, and the distance function on the torus

* `E6.pz ℓ u x = ∑_a u(x + ℓa)` for a function `u` that vanishes unless all `|x_i| < s`, `s ≤ ℓ`:
  near the centred cell the sum has at most `3^d` terms (`pz_eq`, `pz_contDiff`,
  `iteratedFDeriv_pz`, `integral_pz`).
* `E6.exists_dist`: the function `j = (1 + ℓ²G(x/ℓ))^{1/2}` of Section 5.1 of `PROOF.md`, where `G`
  is smooth, `ℤ^d`-periodic, `G = |y|²` for `|y| ≤ 1/8`, and `|y|²/4 ≤ G ≤ |y|²` on the centred
  cell.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E6

variable {d : ℕ}

/-! ## 1. Sums over translates -/

/-- `∑_a u(x + ℓa)`. -/
def pz (ℓ : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ := ∑' a : Fin d → ℤ, u (x + latticeVec ℓ a)

/-- The indices `a` with `|a_i| ≤ 1` for all `i`. -/
def box (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1) 1

theorem card_box (d : ℕ) : (box d).card = 3 ^ d := by simp [box]

theorem lv_apply (ℓ : ℝ) (a : Fin d → ℤ) (i : Fin d) : latticeVec ℓ a i = ℓ * a i := rfl

theorem lv_add (ℓ : ℝ) (a b : Fin d → ℤ) :
    (latticeVec ℓ (a + b) : Pos d) = latticeVec ℓ a + latticeVec ℓ b :=
  (latt (d := d) ℓ).map_add a b

theorem lv_zero (ℓ : ℝ) : (latticeVec ℓ 0 : Pos d) = 0 := (latt (d := d) ℓ).map_zero

theorem pz_per (ℓ : ℝ) (u : Pos d → ℝ) : Geom.Invariant (pz ℓ u) (.periodic ℓ) := fun k x => by
  rw [pz, pz, ← (Equiv.addLeft k).tsum_eq fun a => u (x + latticeVec ℓ a)]
  refine tsum_congr fun a => ?_
  rw [Equiv.coe_addLeft, lv_add, add_assoc]

variable {ℓ s : ℝ} {u : Pos d → ℝ}

theorem eq_zero_of (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s) {x : Pos d} {i : Fin d} (hi : s ≤ |x i|) :
    u x = 0 := by
  by_contra h
  exact absurd (hu x h i) (not_lt.2 hi)

theorem one_le_abs {a : Fin d → ℤ} (ha : a ≠ 0) : ∃ i, (1 : ℝ) ≤ |(a i : ℝ)| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  refine ⟨i, ?_⟩
  have : (1 : ℤ) ≤ |a i| := Int.one_le_abs hi
  exact_mod_cast this

/-- A translate by `ℓa`, `a ≠ 0`, has a coordinate of modulus `≥ ℓ - |x_i|`. -/
theorem far (hℓ : 0 < ℓ) {x : Pos d} {b : ℝ} (hx : ∀ i, |x i| ≤ b) {a : Fin d → ℤ} (ha : a ≠ 0) :
    ∃ i, ℓ - b ≤ |(x + latticeVec ℓ a) i| := by
  obtain ⟨i, hi⟩ := one_le_abs ha
  refine ⟨i, ?_⟩
  rw [PiLp.add_apply, lv_apply]
  have h1 : ℓ ≤ |ℓ * (a i : ℝ)| := by rw [abs_mul, abs_of_pos hℓ]; nlinarith
  have h2 := abs_sub_abs_le_abs_sub (ℓ * (a i : ℝ)) (-x i)
  rw [abs_neg, sub_neg_eq_add, add_comm (ℓ * (a i : ℝ))] at h2
  linarith [hx i]

theorem mem_box (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s) {x : Pos d}
    (hx : ∀ i, |x i| < ℓ) {a : Fin d → ℤ} (h : u (x + latticeVec ℓ a) ≠ 0) : a ∈ box d := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 := hu _ h i
  rw [PiLp.add_apply, lv_apply] at h1
  have h2 := hx i
  rw [abs_lt] at h1 h2
  have h3 : ((a i : ℤ) : ℝ) < 2 := by
    by_contra h4
    nlinarith [not_lt.1 h4]
  have h5 : (-2 : ℝ) < ((a i : ℤ) : ℝ) := by
    by_contra h4
    nlinarith [not_lt.1 h4]
  have h6 : a i < 2 := by exact_mod_cast h3
  have h7 : -2 < a i := by exact_mod_cast h5
  rw [Finset.mem_Icc]
  omega

/-- Near the centred cell the sum is finite. -/
theorem pz_eq (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s) {x : Pos d}
    (hx : ∀ i, |x i| < ℓ) : pz ℓ u x = ∑ a ∈ box d, u (x + latticeVec ℓ a) :=
  tsum_eq_sum fun _ ha => by_contra fun h => ha (mem_box hℓ hs hu hx h)

/-- In the middle of the cell there is one term only. -/
theorem pz_eq_self (hℓ : 0 < ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s) {x : Pos d}
    (hx : ∀ i, |x i| ≤ ℓ - s) : pz ℓ u x = u x := by
  rw [pz, tsum_eq_single 0 fun a ha => ?_, lv_zero, add_zero]
  obtain ⟨i, hi⟩ := far hℓ hx ha
  exact eq_zero_of hu (by linarith : s ≤ |(x + latticeVec ℓ a) i|)

theorem isOpen_abs (b : ℝ) : IsOpen {x : Pos d | ∀ i, |x i| < b} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem abs_le_of_mem {x : Pos d} (hx : x ∈ centredCell d ℓ) (i : Fin d) : |x i| ≤ ℓ / 2 := by
  have := hx i
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

/-- Every point has a translate in the centred cell. -/
theorem exists_mem (hℓ : 0 < ℓ) (x : Pos d) : ∃ a, x + latticeVec ℓ a ∈ centredCell d ℓ :=
  (isTiling_centredCell (d := d) hℓ).existsUnique x |>.exists

/-- A periodic property has to be checked in the centred cell only. -/
theorem forall_of_cell (hℓ : 0 < ℓ) {p : Pos d → Prop}
    (hp : ∀ (a : Fin d → ℤ) x, p (x + latticeVec ℓ a) → p x) (h : ∀ x ∈ centredCell d ℓ, p x)
    (x : Pos d) : p x := by
  obtain ⟨a, ha⟩ := exists_mem hℓ x
  exact hp a x (h _ ha)

theorem pz_contDiff (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s)
    (hc : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (pz ℓ u) := by
  rw [contDiff_iff_contDiffAt]
  refine forall_of_cell hℓ (fun a x hx => ?_) fun x hx => ?_
  · have h1 : pz ℓ u = fun y => pz ℓ u (y + latticeVec ℓ a) := funext fun y => (pz_per ℓ u a y).symm
    rw [h1]
    exact ContDiffAt.comp (g := pz ℓ u) (f := fun y => y + latticeVec ℓ a) x hx
      (contDiffAt_id.add contDiffAt_const)
  · have h1 : pz ℓ u =ᶠ[𝓝 x] fun y => ∑ a ∈ box d, u (y + latticeVec ℓ a) := by
      filter_upwards [(isOpen_abs ℓ).mem_nhds
        (fun i => (abs_le_of_mem hx i).trans_lt (half_lt_self hℓ))] with y hy
      exact pz_eq hℓ hs hu hy
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    exact (ContDiff.sum fun a _ => hc.comp (contDiff_id.add contDiff_const)).contDiffAt

theorem iteratedFDeriv_congr' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Pos d → F} {x : Pos d} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have h1 : f =ᶠ[𝓝[univ] x] g := by rwa [nhdsWithin_univ]
  simpa only [iteratedFDerivWithin_univ] using
    h1.iteratedFDerivWithin_eq (𝕜 := ℝ) h.eq_of_nhds n

theorem iteratedFDeriv_pz (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s)
    (hc : ContDiff ℝ ∞ u) (n : ℕ) {x : Pos d} (hx : ∀ i, |x i| < ℓ) :
    iteratedFDeriv ℝ n (pz ℓ u) x = ∑ a ∈ box d, iteratedFDeriv ℝ n u (x + latticeVec ℓ a) := by
  have h1 : pz ℓ u =ᶠ[𝓝 x] fun y => ∑ a ∈ box d, u (y + latticeVec ℓ a) := by
    filter_upwards [(isOpen_abs ℓ).mem_nhds hx] with y hy
    exact pz_eq hℓ hs hu hy
  have hc' : ∀ a ∈ box d, ContDiff ℝ n fun y => u (y + latticeVec ℓ a) := fun a _ =>
    (hc.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_congr' h1, iteratedFDeriv_sum hc', Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => iteratedFDeriv_comp_add_right n _ x

/-- The integral over the cell is the integral over the whole space. -/
theorem integral_pz (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (hu : ∀ x, u x ≠ 0 → ∀ i, |x i| < s)
    (hc : Continuous u) (h0 : ∀ x, 0 ≤ u x) :
    ∫ x in centredCell d ℓ, pz ℓ u x = ∫ x, u x := by
  have hT := isTiling_iff_loc.1 (isTiling_centredCell (d := d) hℓ)
  have := hT.countable
  have hx1 : ∀ x ∈ centredCell d ℓ, ∀ i, |x i| < ℓ := fun x hx i =>
    (abs_le_of_mem hx i).trans_lt (half_lt_self hℓ)
  have hsum : ∀ x ∈ centredCell d ℓ, Summable fun a : Fin d → ℤ => u (x + latticeVec ℓ a) :=
    fun x hx => summable_of_ne_finset_zero (s := box d) fun _ ha =>
      by_contra fun h => ha (mem_box hℓ hs hu (hx1 x hx) h)
  have hm : ∀ a : Fin d → ℤ, Measurable fun x => ENNReal.ofReal (u (x + latticeVec ℓ a)) :=
    fun a => (ENNReal.continuous_ofReal.comp
      (hc.comp (continuous_id.add continuous_const))).measurable
  have h1 : ∫⁻ x, ENNReal.ofReal (u x) = ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (pz ℓ u x) := by
    rw [hT.lintegral_eq]
    simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← lintegral_tsum fun a => (hm a).aemeasurable]
    refine setLIntegral_congr_fun hT.measurableSet fun x hx => ?_
    exact (ENNReal.ofReal_tsum_of_nonneg (fun a => h0 _) (hsum x hx)).symm
  have h2 : AEStronglyMeasurable (pz ℓ u) (volume.restrict (centredCell d ℓ)) := by
    have h3 : ContinuousOn (pz ℓ u) {x | ∀ i, |x i| < ℓ} := by
      have : Continuous fun y => ∑ a ∈ box d, u (y + latticeVec ℓ a) := by fun_prop
      exact this.continuousOn.congr fun y hy => pz_eq hℓ hs hu hy
    exact (h3.aestronglyMeasurable (isOpen_abs ℓ).measurableSet).mono_set
      (show centredCell d ℓ ⊆ {x | ∀ i, |x i| < ℓ} from hx1)
  have h5 : ∀ x, 0 ≤ pz ℓ u x := fun x => tsum_nonneg fun a => h0 _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h5) h2,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hc.aestronglyMeasurable, h1]

/-! ## 2. The periodic function `G` -/

/-- `∑_i (sin(πy_i)/π)²`. -/
def sinS (y : Pos d) : ℝ := ∑ i, (Real.sin (Real.pi * y i) / Real.pi) ^ 2

theorem sinS_contDiff : ContDiff ℝ ∞ (sinS (d := d)) := by
  unfold sinS
  refine ContDiff.sum fun i _ => ?_
  have h : ContDiff ℝ ∞ fun y : Pos d => y i := by fun_prop
  exact (((Real.contDiff_sin.comp (contDiff_const.mul h))).div_const _).pow 2

theorem sinS_per : Geom.Invariant (sinS (d := d)) (.periodic 1) := fun k y => by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.add_apply, lv_apply, one_mul, mul_add, mul_comm Real.pi (k i : ℝ),
    Real.sin_add_int_mul_pi, div_pow, div_pow, mul_pow]
  rcases Int.even_or_odd (k i) with h | h
  · rw [h.neg_one_zpow]; ring
  · rw [h.neg_one_zpow]; ring

theorem sinS_nonneg (y : Pos d) : 0 ≤ sinS y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sinS_le (y : Pos d) : sinS y ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  refine (Real.abs_sin_le_abs).trans ?_
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_comm]

theorem le_sinS {y : Pos d} (hy : ∀ i, |y i| ≤ 1 / 2) : ‖y‖ ^ 2 / 4 ≤ sinS y := by
  rw [EuclideanSpace.norm_sq_eq, sinS, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := Real.pi_pos
  have h1 : 2 / Real.pi * |Real.pi * y i| ≤ |Real.sin (Real.pi * y i)| := by
    refine Real.mul_abs_le_abs_sin ?_
    rw [abs_mul, abs_of_pos hp]
    nlinarith [hy i]
  have h2 : |y i| / 2 ≤ |Real.sin (Real.pi * y i) / Real.pi| := by
    rw [abs_div, abs_of_pos hp, le_div_iff₀ hp]
    rw [abs_mul, abs_of_pos hp] at h1
    have h3 : 2 / Real.pi * (Real.pi * |y i|) = 2 * |y i| := by field_simp
    nlinarith [Real.pi_le_four, abs_nonneg (y i)]
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_abs, div_pow] at h4
  rw [Real.norm_eq_abs]
  linarith

/-- The function `G` with `G(y) = |y|²` near `0`. -/
theorem exists_G (d : ℕ) : ∃ G : Pos d → ℝ, ContDiff ℝ ∞ G ∧ Geom.Invariant G (.periodic 1) ∧
    (∀ y, ‖y‖ ≤ 1 / 8 → G y = ‖y‖ ^ 2) ∧ (∀ y, 0 ≤ G y) ∧
    ∀ y ∈ centredCell d 1, ‖y‖ ^ 2 / 4 ≤ G y ∧ G y ≤ ‖y‖ ^ 2 := by
  let χ : ContDiffBump (0 : Pos d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let Ψ : Pos d → ℝ := fun y => χ y * (‖y‖ ^ 2 - sinS y)
  have hab : ∀ (y : Pos d) i, |y i| ≤ ‖y‖ := fun y i => by simpa using PiLp.norm_apply_le y i
  have hΨs : ∀ y, Ψ y ≠ 0 → ∀ i, |y i| < 1 / 4 := fun y hy i => by
    by_contra h
    refine hy ?_
    have h1 : (1 / 4 : ℝ) ≤ dist y 0 := by rw [dist_zero_right]; linarith [hab y i]
    have h2 : χ y = 0 := χ.zero_of_le_dist h1
    simp only [Ψ, h2, zero_mul]
  have hΨc : ContDiff ℝ ∞ Ψ := χ.contDiff.mul ((contDiff_norm_sq ℝ).sub sinS_contDiff)
  have hΨ0 : ∀ y, 0 ≤ Ψ y := fun y => mul_nonneg χ.nonneg (by linarith [sinS_le y])
  have hself : ∀ y ∈ centredCell d 1, pz 1 Ψ y = Ψ y := fun y hy =>
    pz_eq_self one_pos hΨs fun i => (abs_le_of_mem hy i).trans (by norm_num)
  have hcell : ∀ y : Pos d, ‖y‖ ≤ 1 / 8 → y ∈ centredCell d 1 := fun y hy i => by
    have := (hab y i).trans hy
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨fun y => sinS y + pz 1 Ψ y,
    sinS_contDiff.add (pz_contDiff one_pos (by norm_num) hΨs hΨc), fun k y => ?_, fun y hy => ?_,
    fun y => add_nonneg (sinS_nonneg y) (tsum_nonneg fun a => hΨ0 _), fun y hy => ?_⟩
  · simp only [sinS_per k y, pz_per 1 Ψ k y]
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
    simp only [hself y (hcell y hy), Ψ, h1]
    ring
  · simp only [hself y hy]
    have h1 := le_sinS fun i => (abs_le_of_mem hy i)
    have h2 := sinS_le y
    have h3 : χ y ≤ 1 := χ.le_one
    have h4 := hΨ0 y
    refine ⟨by linarith, ?_⟩
    have h5 : Ψ y ≤ 1 * (‖y‖ ^ 2 - sinS y) := mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith

/-- `|∇G| ≤ C G^{1/2}` for `G ≥ 0`. -/
theorem fderiv_G {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (hp : Geom.Invariant G (.periodic 1))
    (h0 : ∀ y, 0 ≤ G y) (h00 : G 0 = 0) (hl : ∀ y ∈ centredCell d 1, ‖y‖ ^ 2 / 4 ≤ G y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ 1 G y‖ ≤ C * √(G y) := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv one_pos hG hp 2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨2 * C, by positivity, forall_of_cell one_pos (fun a x hx => ?_) fun y hy => ?_⟩
  · rwa [hp.iteratedFDeriv 1 a x, hp a x] at hx
  · rw [norm_iteratedFDeriv_one]
    have hd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_cast)
    have h1 : fderiv ℝ G 0 = 0 :=
      IsLocalMin.fderiv_eq_zero (.of_forall fun y => by rw [h00]; exact h0 y)
    have h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C := fun x => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hC x
    have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ G)
      (fun x _ => hd.differentiable one_ne_zero x) (fun x _ => h2 x) (mem_univ 0) (mem_univ y)
    rw [h1, sub_zero, sub_zero] at h3
    have h4 : ‖y‖ ≤ 2 * √(G y) := by
      have h5 : ‖y‖ / 2 ≤ √(G y) := Real.le_sqrt_of_sq_le (by rw [div_pow]; linarith [hl y hy])
      linarith
    nlinarith

/-! ## 3. The distance function -/

/-- **Square roots.**  If `λ = q(x)^{1/2}` and `|D^i q| ≤ λ²(K/λ)^i` for `1 ≤ i ≤ n`, then
`|D^n q^{1/2}| ≤ C λ(K/λ)^n`. -/
theorem exists_sqrt_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Pos d → ℝ), ContDiff ℝ ∞ q →
    (∀ y, 0 < q y) → ∀ (x : Pos d) (K : ℝ),
    (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i q x‖ ≤ q x * (K * (√(q x))⁻¹) ^ i) →
    ‖iteratedFDeriv ℝ n (fun y => √(q y)) x‖ ≤ C * √(q x) * (K * (√(q x))⁻¹) ^ n := by
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) 1‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨n.factorial * S, by positivity, fun q hq h0 x K hK => ?_⟩
  set l := √(q x) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (h0 x)
  have hl2 : l ^ 2 = q x := Real.sq_sqrt (h0 x).le
  set p : Pos d → ℝ := fun y => (q x)⁻¹ * q y with hp
  have hpc : ContDiff ℝ ∞ p := contDiff_const.mul hq
  have hp1 : p x = 1 := inv_mul_cancel₀ (h0 x).ne'
  have hsc : ∀ {g : Pos d → ℝ}, ContDiff ℝ ∞ g → ∀ (c : ℝ) (i : ℕ),
      ‖iteratedFDeriv ℝ i (fun y => c * g y) x‖ = |c| * ‖iteratedFDeriv ℝ i g x‖ := by
    intro g hg c i
    have h1 : ContDiff ℝ i g := hg.of_le (by exact_mod_cast le_top)
    have := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (h1.contDiffAt (x := x))
    simp only [smul_eq_mul] at this
    rw [this, norm_smul, Real.norm_eq_abs]
  have hpp : ∀ y, 0 < p y := fun y => mul_pos (inv_pos.2 (h0 x)) (h0 y)
  have hsq : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun t ht =>
    (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt
  have h2 : ‖iteratedFDerivWithin ℝ n (Real.sqrt ∘ p) univ x‖ ≤
      n.factorial * S * (K * l⁻¹) ^ n := by
    refine norm_iteratedFDerivWithin_comp_le (N := ∞) hsq hpc.contDiffOn (by exact_mod_cast le_top)
      isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ (fun y _ => hpp y) (mem_univ x) (fun i hi => ?_)
      fun i h1 hi => ?_
    · rw [hp1]
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    · rw [iteratedFDerivWithin_univ, hsc hq, abs_of_pos (inv_pos.2 (h0 x)),
        inv_mul_le_iff₀ (h0 x)]
      exact hK i h1 hi
  rw [iteratedFDerivWithin_univ] at h2
  have h3 : (fun y => √(q y)) = fun y => l * (Real.sqrt ∘ p) y := by
    funext y
    simp only [Function.comp, hp]
    rw [Real.sqrt_mul (inv_nonneg.2 (h0 x).le), Real.sqrt_inv, ← hl, mul_inv_cancel_left₀ hl0.ne']
  rw [h3, hsc (g := Real.sqrt ∘ p) (hpc.sqrt fun y => (hpp y).ne'), abs_of_pos hl0]
  calc l * _ ≤ l * (n.factorial * S * (K * l⁻¹) ^ n) := mul_le_mul_of_nonneg_left h2 hl0.le
    _ = _ := by ring

theorem jb_sq (x : Pos d) : jb x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- **The distance function on the torus of side `ℓ ≥ 1`**: `j = ⟨x⟩` for `|x| ≤ ℓ/8`, `⟨x⟩/2 ≤ j ≤
⟨x⟩` in the centred cell, and `|D^n j| ≤ B_n j^{1-n}`, with constants that do not depend on
`ℓ`. -/
theorem exists_dist (d : ℕ) : ∃ (C : ℝ) (B : ℕ → ℝ), 1 ≤ C ∧ (∀ n, 0 ≤ B n) ∧ ∀ ℓ : ℝ, 1 ≤ ℓ →
    ∃ j : Pos d → ℝ, ContDiff ℝ ∞ j ∧ Geom.Invariant j (.periodic ℓ) ∧ (∀ x, 0 < j x) ∧
      (∀ x, ‖x‖ ≤ ℓ / 8 → j x = jb x) ∧
      (∀ x ∈ centredCell d ℓ, jb x ≤ 2 * j x ∧ j x ≤ jb x) ∧ (∀ x, j x ≤ C * ℓ) ∧
      ∀ n x, ‖iteratedFDeriv ℝ n j x‖ ≤ B n * j x * (j x)⁻¹ ^ n := by
  obtain ⟨G, hG, hGp, hG1, hG0, hG2⟩ := exists_G d
  obtain ⟨C₁, hC₁0, hC₁⟩ := fderiv_G hG hGp hG0 (by simpa using hG1 0 (by simp))
    fun y hy => (hG2 y hy).1
  choose D hD using fun n => exists_bound_iteratedFDeriv one_pos hG hGp n
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, G y ≤ M := Dyn.bddAbove_of_periodic one_pos hG.continuous hGp
  have hM0 : 0 ≤ M := (hG0 0).trans (hM 0)
  choose S hS0 hS using exists_sqrt_bound (d := d)
  set C : ℝ := √(1 + M) with hC
  have hC1 : 1 ≤ C := Real.one_le_sqrt.2 (by linarith)
  set K : ℕ → ℝ := fun n => C * (1 + C₁ + ∑ i ∈ Finset.range (n + 1), |D i|) with hK
  have hKs : ∀ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), |D i| := fun n =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK0 : ∀ n, 0 ≤ K n := fun n => by have := hKs n; positivity
  refine ⟨C, fun n => S n * K n ^ n, hC1, fun n => mul_nonneg (hS0 n) (pow_nonneg (hK0 n) n),
    fun ℓ hℓ => ?_⟩
  have hℓ0 : 0 < ℓ := by linarith
  set q : Pos d → ℝ := fun x => 1 + ℓ ^ 2 * G (ℓ⁻¹ • x) with hq
  have hqc : ContDiff ℝ ∞ q :=
    contDiff_const.add (contDiff_const.mul (hG.comp (contDiff_const_smul ℓ⁻¹)))
  have hq0 : ∀ x, 0 < q x := fun x => by have := hG0 (ℓ⁻¹ • x); positivity
  have hqp : ∀ (k : Fin d → ℤ) x, q (x + latticeVec ℓ k) = q x := fun k x => by
    have e : ℓ⁻¹ • (x + latticeVec ℓ k) = ℓ⁻¹ • x + latticeVec 1 k := by
      ext i
      simp only [PiLp.smul_apply, PiLp.add_apply, lv_apply, smul_eq_mul]
      field_simp
    simp only [hq, e, hGp k]
  have hns : ∀ x : Pos d, ℓ ^ 2 * ‖ℓ⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ0.le)]; field_simp
  have hcell : ∀ x ∈ centredCell d ℓ, ℓ⁻¹ • x ∈ centredCell d 1 := fun x hx i => by
    have := hx i
    rw [PiLp.smul_apply, smul_eq_mul]
    constructor
    · rw [← div_eq_inv_mul, le_div_iff₀ hℓ0]; linarith [this.1]
    · rw [← div_eq_inv_mul, div_lt_iff₀ hℓ0]; linarith [this.2]
  have hjC : ∀ x, √(q x) ≤ C * ℓ := fun x => by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hC, Real.sq_sqrt (by positivity)]
    have := hM (ℓ⁻¹ • x)
    simp only [hq]
    nlinarith [pow_le_pow_left₀ zero_le_one hℓ 2, sq_nonneg ℓ]
  refine ⟨fun x => √(q x), hqc.sqrt fun x => (hq0 x).ne', fun k x => by simp only [hqp k x],
    fun x => Real.sqrt_pos.2 (hq0 x), fun x hx => ?_, fun x hx => ?_, hjC, fun n x => ?_⟩
  · have h1 : ‖ℓ⁻¹ • x‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ0.le), ← div_eq_inv_mul, div_le_iff₀ hℓ0]
      linarith
    simp only [hq, jb, hG1 _ h1, hns]
  · obtain ⟨h1, h2⟩ := hG2 _ (hcell x hx)
    have h3 := hns x
    have h4 : ‖x‖ ^ 2 / 4 ≤ ℓ ^ 2 * G (ℓ⁻¹ • x) := by nlinarith [sq_nonneg ℓ]
    have h5 : ℓ ^ 2 * G (ℓ⁻¹ • x) ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ℓ]
    constructor
    · rw [jb, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (hq0 x).le]
      simp only [hq]; linarith
    · exact Real.sqrt_le_sqrt (by simp only [hq]; linarith)
  · set l := √(q x) with hl
    have hl0 : 0 < l := Real.sqrt_pos.2 (hq0 x)
    have hl2 : l ^ 2 = q x := Real.sq_sqrt (hq0 x).le
    refine (hS n q hqc hq0 x (K n) fun i h1 hi => ?_).trans (le_of_eq ?_)
    swap
    · rw [← hl, mul_pow]; ring
    rw [← hl]
    have hder : ‖iteratedFDeriv ℝ i q x‖ =
        ℓ ^ 2 * (ℓ⁻¹ ^ i * ‖iteratedFDeriv ℝ i G (ℓ⁻¹ • x)‖) := by
      have c1 : ContDiff ℝ i G := hG.of_le (by exact_mod_cast le_top)
      have c2 : ContDiff ℝ i fun y => G (ℓ⁻¹ • y) := c1.comp (contDiff_const_smul _)
      have c3 : ContDiff ℝ i fun y : Pos d => ℓ ^ 2 * G (ℓ⁻¹ • y) := contDiff_const.mul c2
      have e1 : iteratedFDeriv ℝ i q x =
          iteratedFDeriv ℝ i (fun y : Pos d => ℓ ^ 2 * G (ℓ⁻¹ • y)) x := by
        rw [hq, fun_iteratedFDeriv_add_apply contDiff_const.contDiffAt c3.contDiffAt,
          iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_add]
      have e2 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := ℓ ^ 2) (c2.contDiffAt (x := x))
      simp only [smul_eq_mul] at e2
      rw [e1, e2, norm_smul, iteratedFDeriv_comp_const_smul _ c1, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [hder, ← hl2]
    have hli : ℓ⁻¹ ≤ C * l⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hl0, inv_mul_le_iff₀ hℓ0, mul_comm ℓ]
      exact hjC x
    set T : ℝ := 1 + C₁ + ∑ i ∈ Finset.range (n + 1), |D i| with hT
    have hT1 : 1 ≤ T := by have := hKs n; linarith
    have hKn : K n = C * T := rfl
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain rfl : i = 1 := by omega
      have h2 := hC₁ (ℓ⁻¹ • x)
      have h3 : ℓ * √(G (ℓ⁻¹ • x)) ≤ l := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (hG0 _)]
        simp only [hq]; linarith
      have h4 : C₁ ≤ K n := by
        have := hKs n
        rw [hKn]; nlinarith
      calc ℓ ^ 2 * (ℓ⁻¹ ^ 1 * ‖iteratedFDeriv ℝ 1 G (ℓ⁻¹ • x)‖)
          ≤ ℓ ^ 2 * (ℓ⁻¹ ^ 1 * (C₁ * √(G (ℓ⁻¹ • x)))) := by gcongr
        _ = C₁ * (ℓ * √(G (ℓ⁻¹ • x))) := by field_simp
        _ ≤ K n * l := by gcongr
        _ = _ := by field_simp
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      have h2 : ‖iteratedFDeriv ℝ (k + 2) G (ℓ⁻¹ • x)‖ ≤ T := by
        have h3 := Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega : k + 2 < n + 1))
        exact (hD (k + 2) _).trans ((le_abs_self _).trans (h3.trans (by linarith)))
      calc ℓ ^ 2 * (ℓ⁻¹ ^ (k + 2) * ‖iteratedFDeriv ℝ (k + 2) G (ℓ⁻¹ • x)‖)
          ≤ ℓ ^ 2 * (ℓ⁻¹ ^ (k + 2) * T) := by gcongr
        _ = (ℓ * ℓ⁻¹) ^ 2 * (ℓ⁻¹ ^ k * T) := by ring
        _ = ℓ⁻¹ ^ k * T := by rw [mul_inv_cancel₀ hℓ0.ne', one_pow, one_mul]
        _ ≤ (C * l⁻¹) ^ k * (C ^ 2 * T ^ (k + 2)) := by
            have h5 : T ≤ C ^ 2 * T ^ (k + 2) :=
              (le_self_pow₀ hT1 (by omega)).trans
                (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC1))
            gcongr
        _ = (l * l⁻¹) ^ 2 * ((C * l⁻¹) ^ k * (C ^ 2 * T ^ (k + 2))) := by
            rw [mul_inv_cancel₀ hl0.ne', one_pow, one_mul]
        _ = _ := by
            rw [hKn]
            generalize l⁻¹ = m
            ring_nf

end NextOrder.OneTheorem.Upper.E6

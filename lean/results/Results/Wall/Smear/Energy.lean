import Results.Wall.Smear.Density

/-! The potential `u` of finitely many smeared charges and its Dirichlet integral. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.Sm

variable (σ : Smear)

/-- The unit vectors. -/
def ev (a : Fin 3) : E3 := EuclideanSpace.single a 1

/-- Joint integrability for `g = ς * u₀`. -/
theorem integrable_triple (x : E3) : Integrable
    (fun p : E3 × E3 => σ.ς p.2 * σ.ς (p.1 - p.2) * (1 / ‖x - p.1‖)) (volume.prod volume) := by
  have h1 := σ.smooth.continuous.measurable
  have hm : Measurable fun p : E3 × E3 => σ.ς p.2 * σ.ς (p.1 - p.2) * (1 / ‖x - p.1‖) :=
    ((h1.comp measurable_snd).mul (h1.comp (measurable_fst.sub measurable_snd))).mul
      (measurable_const.div (measurable_const.sub measurable_fst).norm)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun z => ?_, ?_⟩
  · have hc : Continuous fun t => σ.ς t * σ.ς (z - t) :=
      σ.smooth.continuous.mul (σ.smooth.continuous.comp (continuous_const.sub continuous_id))
    have hs : HasCompactSupport fun t => σ.ς t * σ.ς (z - t) := (rad_vs σ).compact.mul_right
    have hi : Integrable fun t => σ.ς t * σ.ς (z - t) := hc.integrable_of_hasCompactSupport hs
    exact hi.mul_const (1 / ‖x - z‖)
  · refine ((rad_s σ).pot_integrable x).congr (.of_forall fun z => ?_)
    have hnn : ∀ t, ‖σ.ς t * σ.ς (z - t) * (1 / ‖x - z‖)‖
        = σ.ς t * σ.ς (z - t) * (1 / ‖x - z‖) := fun t =>
      Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (vs_nonneg σ _) (vs_nonneg σ _)) (by positivity))
    simp only [hnn]
    rw [integral_mul_const]
    rfl

/-- `g(x) = ∫ ς(t) u₀(x - t)` where `u₀` is the potential of `ς`. -/
theorem g_eq_conv (x : E3) : σ.g x = ∫ t, σ.ς t * pot σ.ς (x - t) := by
  have hg : ∀ z, ∫ t, σ.ς t * σ.ς (z - t) * (1 / ‖x - z‖) = σ.s z * (1 / ‖x - z‖) :=
    fun z => integral_mul_const _ _
  have h1 : σ.g x = ∫ z, ∫ t, σ.ς t * σ.ς (z - t) * (1 / ‖x - z‖) := by
    simp only [hg]; rfl
  rw [h1, integral_integral_swap (integrable_triple σ x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, pot, ← integral_sub_right_eq_self
    (fun y => σ.ς y * (1 / ‖x - t - y‖)) t]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [show x - t - (z - t) = x - z by abel]

/-- The potential of `ς` outside its support. -/
theorem u0_far {x : E3} (hx : σ.η / 2 ≤ ‖x‖) : pot σ.ς x = 1 / ‖x‖ := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos σ.η0) hx)
  have ht : tail σ.ς ‖x‖ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht : ‖x‖ < t := ht
    rw [(rad_vs σ).prof_zero (le_trans (le_of_lt (lt_of_le_of_lt hx ht)) (le_abs_self t)),
      zero_mul]
  rw [(rad_vs σ).newton h0, ht, sub_zero, σ.int]

/-- The derivative of the potential of `ς` outside its support. -/
theorem du0_far {x : E3} (hx : σ.η / 2 ≤ ‖x‖) (v : E3) :
    |fderiv ℝ (pot σ.ς) x v| ≤ ‖v‖ / ‖x‖ ^ 2 := by
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (half_pos σ.η0) hx
  have h0 : x ≠ 0 := norm_pos_iff.1 hp
  have hi : inner₀ σ.ς ‖x‖ = 1 := by
    have : ∫ t in Ioi ‖x‖, prof σ.ς t * (4 * Real.pi * t ^ 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have ht : ‖x‖ < t := ht
      rw [(rad_vs σ).prof_zero (le_trans (le_of_lt (lt_of_le_of_lt hx ht)) (le_abs_self t)),
        zero_mul]
    rw [inner₀, this, σ.int, sub_zero]
  rw [(rad_vs σ).fderiv_pot h0, hi, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (pow_pos hp 3)]
  calc 1 / ‖x‖ ^ 3 * |inner ℝ x v| ≤ 1 / ‖x‖ ^ 3 * (‖x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)
    _ = ‖v‖ / ‖x‖ ^ 2 := by field_simp

/-- The sum of the second derivatives of the potential of `ς`. -/
theorem u0_lap (z : E3) :
    ∑ a, fderiv ℝ (fun y => fderiv ℝ (pot σ.ς) y (ev a)) z (ev a) = -(4 * Real.pi) * σ.ς z := by
  rw [← (rad_vs σ).laplacian_pot z,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (pot σ.ς)
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ (pot σ.ς)) z :=
    (((rad_vs σ).pot_smooth.fderiv_right (m := 1) (by norm_cast)).differentiable
      one_ne_zero).differentiableAt
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp [ev, EuclideanSpace.basisFun_apply]

section
variable {m : ℕ} (w : Fin m → ℝ) (c : Fin m → E3)

/-- The potential of the smeared charges. -/
def upot (x : E3) : ℝ := ∑ i, w i * pot σ.ς (x - c i)

/-- Its partial derivatives. -/
def dpot (a : Fin 3) (x : E3) : ℝ := ∑ i, w i * fderiv ℝ (pot σ.ς) (x - c i) (ev a)

/-- The smeared charge density. -/
def chg (x : E3) : ℝ := ∑ i, w i * σ.ς (x - c i)

/-- The potential is smooth. -/
theorem upot_smooth : ContDiff ℝ ∞ (upot σ w c) :=
  ContDiff.sum fun _ _ => contDiff_const.mul
    ((rad_vs σ).pot_smooth.comp (contDiff_id.sub contDiff_const))

/-- The partial derivatives are smooth. -/
theorem dpot_smooth (a : Fin 3) : ContDiff ℝ ∞ (dpot σ w c a) := by
  have h : ContDiff ℝ ∞ (fun y => fderiv ℝ (pot σ.ς) y (ev a)) :=
    ((rad_vs σ).pot_smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  exact ContDiff.sum fun _ _ => contDiff_const.mul (h.comp (contDiff_id.sub contDiff_const))

/-- The partial derivatives of the potential. -/
theorem fderiv_upot (a : Fin 3) (x : E3) : fderiv ℝ (upot σ w c) x (ev a) = dpot σ w c a x := by
  have h : ∀ i, HasFDerivAt (fun x => w i * pot σ.ς (x - c i))
      (w i • fderiv ℝ (pot σ.ς) (x - c i)) x := fun i => by
    have hd : DifferentiableAt ℝ (pot σ.ς) (x - c i) :=
      ((rad_vs σ).pot_smooth.differentiable (by norm_num)).differentiableAt
    exact (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (c i))).const_mul (w i)
  have := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i
  unfold upot
  rw [this.fderiv]
  simp [dpot]

/-- The Laplacian of the potential. -/
theorem sum_fderiv_dpot (x : E3) :
    ∑ a, fderiv ℝ (dpot σ w c a) x (ev a) = -(4 * Real.pi) * chg σ w c x := by
  have h : ∀ a, fderiv ℝ (dpot σ w c a) x (ev a)
      = ∑ i, w i * fderiv ℝ (fun y => fderiv ℝ (pot σ.ς) y (ev a)) (x - c i) (ev a) := by
    intro a
    have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ (pot σ.ς) y (ev a)) :=
      ((rad_vs σ).pot_smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have h1 : ∀ i, HasFDerivAt (fun x => w i * fderiv ℝ (pot σ.ς) (x - c i) (ev a))
        (w i • fderiv ℝ (fun y => fderiv ℝ (pot σ.ς) y (ev a)) (x - c i)) x := fun i => by
      have hd := (hs.differentiable (by norm_num) (x - c i)).hasFDerivAt
      exact (hd.comp x ((hasFDerivAt_id x).sub_const (c i))).const_mul (w i)
    have := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i
    unfold dpot
    rw [this.fderiv]
    simp
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, u0_lap, chg]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The charge density is continuous with compact support. -/
theorem chg_cont : Continuous (chg σ w c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (σ.smooth.continuous.comp (by fun_prop))

/-- The charge density has compact support. -/
theorem chg_compact : HasCompactSupport (chg σ w c) := by
  have h : ∀ i, HasCompactSupport fun x => w i * σ.ς (x - c i) := fun i =>
    ((rad_vs σ).compact.comp_homeomorph (Homeomorph.subRight (c i))).mul_left
  have : ∀ s : Finset (Fin m), HasCompactSupport fun x => ∑ i ∈ s, w i * σ.ς (x - c i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.intro isCompact_empty fun _ _ => rfl
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (h i).add ih
  exact this Finset.univ

/-- The self-energy of the smeared charges. -/
theorem integral_chg_upot :
    ∫ x, chg σ w c x * upot σ w c x = ∑ i, ∑ j, w i * w j * σ.g (c i - c j) := by
  have hint : ∀ i j, Integrable fun x => w i * w j * (σ.ς (x - c i) * pot σ.ς (x - c j)) := by
    intro i j
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport
      ((σ.smooth.continuous.comp (by fun_prop)).mul
        ((rad_vs σ).pot_smooth.continuous.comp (by fun_prop))) ?_
    exact ((rad_vs σ).compact.comp_homeomorph (Homeomorph.subRight (c i))).mul_right
  have e : (fun x => chg σ w c x * upot σ w c x)
      = fun x => ∑ i, ∑ j, w i * w j * (σ.ς (x - c i) * pot σ.ς (x - c j)) := by
    funext x
    rw [chg, upot, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  have h1 : ∫ x, σ.ς (x - c i) * pot σ.ς (x - c j) = σ.g (c j - c i) := by
    rw [g_eq_conv, ← integral_sub_right_eq_self
      (fun t => σ.ς t * pot σ.ς (c j - c i - t)) (c i)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← pot_neg σ.radial (x - c j), show -(x - c j) = c j - c i - (x - c i) by abel]
  have h2 : σ.g (c j - c i) = σ.g (c i - c j) := by
    rw [← neg_sub]
    exact pot_neg (s_radial σ) _
  rw [h1, h2]

end

end Results.Wall.Sm

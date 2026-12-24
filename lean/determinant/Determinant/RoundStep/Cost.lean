/-
The price of mixing two fields with an angle that depends on the relative error.
-/
module

public import Determinant.Join.Pair
public import Determinant.RoundStep.Diff
public import Determinant.RoundStep.Static

/-!
# The cost of the angle

For a field `f` with `|f| ≤ √ρ` the energies of `cos(θ) f` and `sin(θ) f` add up to at most the
energy of `f` plus a multiple of the allowed error, where `θ = mixAngle` depends on the relative
error `e` and on the relative slack.  The differences of the angle are controlled for a sequence of
translations only, and this is enough for the energy of the pair `(cos(θ) f, sin(θ) f)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Matrix Topology
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n m N : ℕ} {ρ : Rd d → ℝ} {G : Fin d → Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- The angle at two points. -/
theorem angle_two_point (h : PosState ρ W lam) (hN : 1 ≤ N) (e : Rd d → ℝ) (z x : Rd d) :
    √(ρ (x + z)) * √(ρ x) *
        (mixAngle N e (rk ρ lam W) (x + z) - mixAngle N e (rk ρ lam W) x) ^ 2 ≤
      32 * dfun N ρ lam W z e x + 256 * kp lam * (‖slack lam W (x + z) - slack lam W x‖ ^ 2 +
        (√(ρ (x + z)) - √(ρ x)) ^ 2) := by
  have h1 := mul_ang_sub_sq_le (h.norm_slack_le (x + z)) (h.norm_slack_le x) h.kp_pos.le
    (PosState.rpow_pos hN) (e (x + z)) (e x)
  rw [Real.sq_sqrt (h.nonneg _), Real.sq_sqrt (h.nonneg _)] at h1
  refine h1.trans_eq ?_
  rw [dfun, dwt, div_mul_eq_mul_div]
  rfl

/-- **The cost of the angle.** -/
theorem cost_le (hd : 2 ≤ d) (hN : 1 ≤ N) (hD : IsData N ρ G) (h : PosState ρ W lam)
    (hE : energy W ≠ ⊤) {A K : ℝ} (hK : 0 ≤ K)
    (hS : kp lam * (energy (slack lam W)).toReal ≤ A * errJ N ρ G)
    {e : Rd d → ℝ} (he : Measurable e)
    (hdiff : ∃ᶠ t : ℝ in 𝓝[≠] 0, ∑ j, ∫⁻ x, ENNReal.ofReal (dfun N ρ lam W (t • ev j) e x) ≤
      ENNReal.ofReal (t ^ 2 * (K * errJ N ρ G)))
    {f : Rd d → Vec m} (hf : MemLp f 2 volume) (hfρ : ∀ x, ‖f x‖ ≤ √(ρ x)) :
    energy (fun x => Real.cos (mixAngle N e (rk ρ lam W) x) • f x) +
      energy (fun x => Real.sin (mixAngle N e (rk ρ lam W) x) • f x) ≤
        energy f + ENNReal.ofReal ((32 * K + 256 * (A + 1)) * errJ N ρ G) := by
  have hρ := hD.admissible
  have hJ : 0 < errJ N ρ G := errJ_pos hd hN hD
  set J := errJ N ρ G with hJdef
  set θ := mixAngle N e (rk ρ lam W) with hθ
  have hθm : Measurable θ := measurable_ang he (h.measurable_rk.add_const _)
  have hWL := memLp_of_norm_sq_le hρ h.state.measurable zero_le_one fun x => by
    rw [h.norm_sq x, one_mul]
  have hsL : MemLp (slack lam W) 2 volume :=
    memLp_of_norm_sq_le hρ h.measurable_slack zero_le_one fun x => by
      rw [one_mul]
      exact h.norm_slack_sq_le x
  have hsE : energy (slack lam W) ≠ ⊤ := energy_scale_ne_top hWL hE _
  have hmul {u : Rd d → ℝ} (hu : Measurable u) (hu1 : ∀ x, |u x| ≤ 1) :
      MemLp (fun x => u x • f x) 2 volume :=
    MemLp.mono hf (hu.aestronglyMeasurable.smul hf.aestronglyMeasurable) (.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu1 x))
  have hc : MemLp (fun x => Real.cos (θ x) • f x) 2 volume :=
    hmul (Real.measurable_cos.comp hθm) fun x => Real.abs_cos_le_one _
  have hs : MemLp (fun x => Real.sin (θ x) • f x) 2 volume :=
    hmul (Real.measurable_sin.comp hθm) fun x => Real.abs_sin_le_one _
  have hk := h.kp_pos
  have hP : kp lam * ∑ j, ∫ x, G j x ^ 2 ≤ J :=
    (mul_le_of_le_one_left (grad_nonneg G) h.kp_le_one).trans (grad_le_errJ hd hN hD)
  rw [← energy_joinF]
  refine energy_le_of_frequently (memLp_joinF hc hs) (hdiff.mono fun t ht => ?_)
  have h1 (j : Fin d) : Kinetic.diffSq (joinF (fun x => Real.cos (θ x) • f x)
      fun x => Real.sin (θ x) • f x) (t • ev j) ≤ Kinetic.diffSq f (t • ev j) +
        (ENNReal.ofReal 32 * (∫⁻ x, ENNReal.ofReal (dfun N ρ lam W (t • ev j) e x)) +
          ∫⁻ x, ENNReal.ofReal (256 * kp lam *
            (‖slack lam W (x + t • ev j) - slack lam W x‖ ^ 2 +
              (√(ρ (x + t • ev j)) - √(ρ x)) ^ 2))) := by
    have hz : Measurable fun x : Rd d => x + t • ev j := measurable_add_const _
    have hm1 := (measurable_dfun (N := N) h (t • ev j) he).ennreal_ofReal
    have hq : ∀ x, 0 ≤ 256 * kp lam * (‖slack lam W (x + t • ev j) - slack lam W x‖ ^ 2 +
        (√(ρ (x + t • ev j)) - √(ρ x)) ^ 2) := fun x => by positivity
    rw [diffSq_joinF hc.aestronglyMeasurable]
    unfold Kinetic.diffSq
    rw [← lintegral_add_left' (Kinetic.aemeasurable_diff hc.aestronglyMeasurable _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hm1.const_mul _),
      ← lintegral_add_left' (Kinetic.aemeasurable_diff hf.aestronglyMeasurable _)]
    refine lintegral_mono fun x => ?_
    have h2 := dfun_nonneg h hN (t • ev j) e x
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (hq x),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity) (hq x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := rotate_sub_sq_le (f (x + t • ev j)) (f x) (θ (x + t • ev j)) (θ x)
    have h4 := angle_two_point h hN e (t • ev j) x
    have h5 : (θ (x + t • ev j) - θ x) ^ 2 * (‖f (x + t • ev j)‖ * ‖f x‖) ≤
        √(ρ (x + t • ev j)) * √(ρ x) * (θ (x + t • ev j) - θ x) ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hfρ _) (hfρ _) (norm_nonneg _)
        (Real.sqrt_nonneg _)) (sq_nonneg _)
    linarith
  have h2 := sum_lintegral_diff_le hρ hsL hsE (a := 256 * kp lam) (by positivity) (t := t)
    fun j x => le_rfl
  have hEs := ENNReal.toReal_nonneg (a := energy (slack lam W))
  have hP0 := grad_nonneg G
  calc _ ≤ ∑ j, (Kinetic.diffSq f (t • ev j) +
        (ENNReal.ofReal 32 * (∫⁻ x, ENNReal.ofReal (dfun N ρ lam W (t • ev j) e x)) +
          ∫⁻ x, ENNReal.ofReal (256 * kp lam *
            (‖slack lam W (x + t • ev j) - slack lam W x‖ ^ 2 +
              (√(ρ (x + t • ev j)) - √(ρ x)) ^ 2)))) := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ j, Kinetic.diffSq f (t • ev j) +
        (ENNReal.ofReal 32 * ∑ j, (∫⁻ x, ENNReal.ofReal (dfun N ρ lam W (t • ev j) e x)) +
          ∑ j, ∫⁻ x, ENNReal.ofReal (256 * kp lam *
            (‖slack lam W (x + t • ev j) - slack lam W x‖ ^ 2 +
              (√(ρ (x + t • ev j)) - √(ρ x)) ^ 2))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ‖t‖ₑ ^ 2 * energy f + (ENNReal.ofReal 32 * ENNReal.ofReal (t ^ 2 * (K * J)) +
        ENNReal.ofReal (t ^ 2 * (256 * kp lam *
          ((energy (slack lam W)).toReal + ∑ j, ∫ x, G j x ^ 2)))) := by
        gcongr
        exact sum_diffSq_le_energy hf t
    _ ≤ ‖t‖ₑ ^ 2 * energy f + ENNReal.ofReal (t ^ 2 * ((32 * K + 256 * (A + 1)) * J)) := by
        gcongr
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 256 * kp lam * ((energy (slack lam W)).toReal + ∑ j, ∫ x, G j x ^ 2) ≤
            256 * ((A + 1) * J) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
        linarith
    _ = _ := by
        rw [enorm_sq_eq, ENNReal.ofReal_mul (sq_nonneg t), ← mul_add]

end Determinant.RoundStep

/-
D69N formalization, the route to `WitnessHartree`: node M2a, second part: smooth trial states near
a compactly supported state in `H¹`.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.CoreDensity
public import D69N.Route.NeutralCellAuxFrame

/-!
# M2a, second part: trial states in `C_c^∞`

`M2a.exists_trial`: let `J` be a normalised antisymmetric state in `H¹` that lives in the closed
ball of radius `b/2` and has `form_Y(J) ≤ e`.  For `ε > 0` there is a normalised antisymmetric state
`f ∈ C_c^∞` in the closed ball of radius `b` with `form_Y(f) ≤ e + ε` and
`|⟨∑_j F(x_j)⟩_f - ⟨∑_j F(x_j)⟩_J| ≤ ε` for all measurable `F` with `|F| ≤ 1`.

Proof: A10, and normalisation.  The estimate of the densities is uniform in `F` because
`∑_s ∫ | |J_m|² - |J|² | → 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter

namespace D69N.M2a

open A9

variable {k : ℕ}

/-! ## Multiples of a state -/

/-- `form_Y(c f) = c² form_Y(f)` for a real number `c`. -/
theorem formOn_mulW_const (Y : Finset E3) (S : Finset (Fin k)) (c : ℝ) {f : Wavefn k}
    (hf : Smooth f) : formOn Y S (mulW (fun _ => c) f) = c ^ 2 * formOn Y S f := by
  have h1 : ∀ s j a x, ‖partialDeriv (mulW (fun _ => c) f s) j a x‖ ^ 2
      = c ^ 2 * ‖partialDeriv (f s) j a x‖ ^ 2 := fun s j a x => by
    have hd : DifferentiableAt ℝ (f s) x := (hf s).1.differentiable (by simp) x
    have e : partialDeriv (mulW (fun _ => c) f s) j a x = (c : ℂ) * partialDeriv (f s) j a x := by
      change fderiv ℝ (fun x => (c : ℂ) * f s x) x _ = _
      rw [fderiv_const_mul hd]
      rfl
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : mean (mulW (fun _ => c) f) (coulOn Y S) = c ^ 2 * mean f (coulOn Y S) := by
    simp only [mean, norm_mulW_sq, Finset.mul_sum, ← integral_const_mul]
    exact Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => by ring)
  have h3 : kinOn S (mulW (fun _ => c) f) = c ^ 2 * kinOn S f := by
    simp only [kinOn, h1, integral_const_mul, Finset.mul_sum]
  rw [formOn, formOn, h2, h3]
  ring

theorem nSq_mulW_const (c : ℝ) (f : Wavefn k) : nSq (mulW (fun _ => c) f) = c ^ 2 * nSq f := by
  simp only [nSq, norm_mulW_sq, integral_const_mul, Finset.mul_sum]

theorem mean_mulW_const (c : ℝ) (f : Wavefn k) (H : Pos k → ℝ) :
    mean (mulW (fun _ => c) f) H = c ^ 2 * mean f H := by
  simp only [mean, norm_mulW_sq, Finset.mul_sum, ← integral_const_mul]
  exact Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => by ring)

/-! ## The distance of two densities -/

/-- `∑_s ∫ | |f_s|² - |g_s|² |`. -/
noncomputable def densDist (f g : Wavefn k) : ℝ := ∑ s, ∫ x, |‖f s x‖ ^ 2 - ‖g s x‖ ^ 2|

/-- Means of bounded functions differ by at most `M` times the distance of the densities. -/
theorem abs_mean_sub_mean_le {f g : Wavefn k} (hf : L2 f) (hg : L2 g) {X : Pos k → ℝ} {M : ℝ}
    (hX : Measurable X) (hM : ∀ x, |X x| ≤ M) : |mean f X - mean g X| ≤ M * densDist f g := by
  rw [mean, mean, densDist, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← integral_sub (integrable_mul_sq hX ⟨M, hM⟩ hf s) (integrable_mul_sq hX ⟨M, hM⟩ hg s),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((((integrable_sq hf s).sub (integrable_sq hg s)).abs).const_mul M) (.of_forall fun x => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

/-- `∑_s ∫ | |f|² - |g|² | ≤ (1 + 1/θ) ‖f - g‖² + θ ‖g‖²`. -/
theorem densDist_le {f g : Wavefn k} (hf : L2 f) (hg : L2 g) {θ : ℝ} (hθ : 0 < θ) :
    densDist f g ≤ (1 + 1 / θ) * (∑ s, ∫ x, ‖f s x - g s x‖ ^ 2) + θ * nSq g := by
  rw [densDist, nSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have i1 : Integrable fun x => ‖f s x - g s x‖ ^ 2 :=
    ((memLp_two_iff _).1 ((hf s).sub (hg s))).2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) ((integrable_sq hg s).const_mul _)]
  refine integral_mono ((integrable_sq hf s).sub (integrable_sq hg s)).abs
    ((i1.const_mul _).add ((integrable_sq hg s).const_mul _)) fun x => ?_
  have h1 := norm_sub_norm_le (f s x) (g s x)
  have h2 := norm_sub_norm_le (g s x) (f s x)
  rw [norm_sub_rev] at h2
  set p := ‖f s x‖
  set q := ‖g s x‖
  set d := ‖f s x - g s x‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have h3 : 2 * (d * q) ≤ 1 / θ * d ^ 2 + θ * q ^ 2 := by
    have : 1 / θ * d ^ 2 + θ * q ^ 2 - 2 * (d * q) = (d - θ * q) ^ 2 / θ := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (d - θ * q)) hθ.le
    linarith
  change |p ^ 2 - q ^ 2| ≤ (1 + 1 / θ) * d ^ 2 + θ * q ^ 2
  rw [abs_le]
  constructor <;> nlinarith

/-- If `f_m → g` in `L²`, then the densities converge in `L¹`. -/
theorem tendsto_densDist {f : ℕ → Wavefn k} {g : Wavefn k} (hf : ∀ m, L2 (f m)) (hg : L2 g)
    (h : ∀ s, Tendsto (fun m => eLpNorm (f m s - g s) 2 volume) atTop (nhds 0)) :
    Tendsto (fun m => densDist (f m) g) atTop (nhds 0) := by
  have h1 : Tendsto (fun m => ∑ s, ∫ x, ‖f m s x - g s x‖ ^ 2) atTop (nhds 0) := by
    have h2 : ∀ s, Tendsto (fun m => ∫ x, ‖(f m s - g s) x‖ ^ 2) atTop (nhds 0) := fun s => by
      have h3 := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (μ := volume)
        (u := fun m => f m s - g s) (v := 0) (fun m => (hf m s).sub (hg s)) MemLp.zero
        (by simpa only [sub_zero] using h s)
      simpa using h3
    simpa using tendsto_finsetSum Finset.univ fun s _ => h2 s
  have hn : 0 ≤ nSq g := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h0 : ∀ m, 0 ≤ densDist (f m) g := fun m =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  set θ : ℝ := ε / (2 * (nSq g + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have h4 : θ * nSq g < ε / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h5 := (h1.const_mul (1 + 1 / θ)).eventually (gt_mem_nhds
    (show (1 + 1 / θ) * 0 < ε / 2 by rw [mul_zero]; positivity))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h5
  refine ⟨m₀, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  linarith [densDist_le (hf m) hg hθ0, hm₀ m hm.le]

/-! ## Trial states -/

/-- **Trial states.**  Let `J` be a normalised antisymmetric state in `H¹` that lives in the closed
ball of radius `b/2` about `y`, with `form_Y(J) ≤ e`.  For `ε > 0` there is a normalised
antisymmetric `f ∈ C_c^∞` in the closed ball of radius `b` with `form_Y(f) ≤ e + ε` whose density is
`ε`-close to that of `J`. -/
theorem exists_trial {J : Spin k → H1Fun k} (ha : Antisymm fun s => (J s).ψ) {b : ℝ}
    (hb : 0 < b) {y : E3}
    (hsupp : SuppIn (Metric.closedBall y (b / 2)) Finset.univ fun s => (J s).ψ)
    (h1 : (nSq fun s => (J s).ψ) = 1) {Y : Finset E3} {e : ℝ}
    (he : ∑ s, sform (coulOn Y Finset.univ) (J s) ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Wavefn k, Smooth f ∧ Antisymm f ∧ nSq f = 1 ∧
      SuppIn (Metric.closedBall y b) Finset.univ f ∧ formOn Y Finset.univ f ≤ e + ε ∧
      ∀ F : E3 → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
        |(mean f fun x => ∑ j, F (x j)) - mean (fun s => (J s).ψ) fun x => ∑ j, F (x j)| ≤ ε := by
  obtain ⟨Jm, hs, hanti, hsup, hlim, -, hform⟩ := A10_CoreDensity_holds k J
  have hJ : L2 fun s => (J s).ψ := fun s => (J s).ψ_memLp
  have hJm : ∀ m, L2 (Jm m) := fun m s => (hs m s).memLp_two
  have hd := tendsto_densDist hJm hJ hlim
  have hNd : ∀ m, |nSq (Jm m) - 1| ≤ densDist (Jm m) fun s => (J s).ψ := fun m => by
    have h := abs_mean_sub_mean_le (hJm m) hJ (X := fun _ => 1) (M := 1) measurable_const (by simp)
    simp only [mean, one_mul] at h
    rw [← h1]
    exact h
  have hN : Tendsto (fun m => nSq (Jm m)) atTop (nhds 1) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun m => by rw [Real.dist_eq]; exact hNd m) hd)
  have hF : Tendsto (fun m => (nSq (Jm m))⁻¹ * formOn Y Finset.univ (Jm m)) atTop
      (nhds (∑ s, sform (coulOn Y Finset.univ) (J s))) := by
    have h2 := (hN.inv₀ one_ne_zero).mul (hform Y Finset.univ)
    have e1 : (1 : ℝ)⁻¹ * (1 / 2 * (∑ s, ∑ j, ∑ a, ∫ x, ‖(J s).grad j a x‖ ^ 2)
        + ∑ s, ∫ x, coulOn Y Finset.univ x * ‖(J s).ψ x‖ ^ 2)
        = ∑ s, sform (coulOn Y Finset.univ) (J s) := by
      simp only [sform, Finset.sum_add_distrib, ← Finset.mul_sum, inv_one, one_mul]
    rwa [e1] at h2
  have hk : (0 : ℝ) < 4 * (k + 1) := by positivity
  have hmin : 0 < min (1 / 2) (ε / (4 * ((k : ℝ) + 1))) := lt_min one_half_pos (div_pos hε hk)
  have ev1 := hsup Finset.univ _ (b / 2) (half_pos hb) hsupp
  have ev2 := hF.eventually (gt_mem_nhds (lt_of_le_of_lt he (lt_add_of_pos_right e hε)))
  have ev3 := hd.eventually (gt_mem_nhds hmin)
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((ev1.and ev2).and ev3).exists
  have hd1 := hm3.le.trans (min_le_left _ _)
  have hd2 := hm3.le.trans (min_le_right _ _)
  set d := densDist (Jm m) fun s => (J s).ψ with hdd
  set N := nSq (Jm m) with hNN
  have hN1 : |N - 1| ≤ d := hNd m
  have hN2 : 1 / 2 ≤ N := by linarith [(abs_le.1 hN1).1]
  have hN0 : 0 < N := by linarith
  have hc : ((Real.sqrt N)⁻¹) ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN0.le]
  refine ⟨mulW (fun _ => (Real.sqrt N)⁻¹) (Jm m), fun s => ?_, fun π hπ s x => ?_, ?_,
    fun s x hx j hj => ?_, ?_, fun F hFm hF1 => ?_⟩
  · exact ⟨contDiff_const.mul (hs m s).1, (hs m s).2.mul_left⟩
  · rw [mulW, mulW, hanti Finset.univ ha m π hπ]
    ring
  · rw [nSq_mulW_const, hc, ← hNN, inv_mul_cancel₀ hN0.ne']
  · have h2 : Jm m s x ≠ 0 := fun h => hx (by rw [mulW, h, mul_zero])
    have h3 := hm1 s x h2 j hj
    rwa [cthickening_closedBall (half_pos hb).le (half_pos hb).le, add_halves] at h3
  · rw [formOn_mulW_const _ _ _ (hs m), hc]
    exact hm2.le
  · have hXm : Measurable fun x : Pos k => ∑ j, F (x j) :=
      Finset.measurable_sum _ fun j _ => hFm.comp (measurable_pi_apply j)
    have hXk : ∀ x : Pos k, |∑ j, F (x j)| ≤ k := fun x =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hF1 (x j)).trans
        (by simp))
    have h2 := abs_mean_sub_mean_le (hJm m) hJ hXm hXk
    have h3 := abs_mean_le hJ hXk
    rw [h1, mul_one] at h3
    rw [mean_mulW_const, hc]
    rw [← hdd] at h2
    set a := mean (Jm m) fun x => ∑ j, F (x j)
    set a₀ := mean (fun s => (J s).ψ) fun x => ∑ j, F (x j)
    have h4 : N⁻¹ * a - a₀ = N⁻¹ * ((a - a₀) - a₀ * (N - 1)) := by
      field_simp
      ring
    have h5 : |(a - a₀) - a₀ * (N - 1)| ≤ 2 * (k * d) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul h3 hN1 (abs_nonneg _) (Nat.cast_nonneg k)
      linarith
    have h6 : N⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hN0 two_pos]
      linarith
    have hd0 : 0 ≤ d := (abs_nonneg _).trans hN1
    have h7 : d * (4 * (k + 1)) ≤ ε := (le_div_iff₀ hk).1 hd2
    rw [h4, abs_mul, abs_of_pos (inv_pos.2 hN0)]
    calc N⁻¹ * |(a - a₀) - a₀ * (N - 1)| ≤ 2 * (2 * (k * d)) :=
          mul_le_mul h6 h5 (abs_nonneg _) two_pos.le
      _ ≤ ε := by nlinarith

end D69N.M2a

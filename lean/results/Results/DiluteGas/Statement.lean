import D69N.Foundations.Slater
import D69N.Foundations.CoulombWeak
import D69N.Route.Newton
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Order.Filter.AtTopBot.Basic
import Results.DiluteGas.Definitions

/-!
# The dilute electron gas: checks of the definitions

The definitions and the propositions `Target` and `FiniteTarget` are in `Definitions.lean`.  This file
proves that the definitions mean what they should.  It is not a step of the proof.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Asymptotics
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `Target` in the usual notation: for each `q` the remainder is `o(ρ^(3/2))` as `ρ ↓ 0`. -/
theorem Target.isLittleO (h : Target) :
    ∃ eCl σ : ℝ, 0 < σ ∧ ∀ q : ℕ, 1 ≤ q → ∃ e : ℝ → ℝ,
      (∀ ρ, 0 < ρ → Tendsto (fun N : ℕ => groundEnergy q N ρ / (N / ρ)) atTop (𝓝 (e ρ))) ∧
      (fun ρ => e ρ - (eCl * ρ ^ (4 / 3 : ℝ) + σ * ρ ^ (3 / 2 : ℝ)))
        =o[𝓝[>] 0] fun ρ => ρ ^ (3 / 2 : ℝ) := by
  obtain ⟨eCl, σ, e, hσ, -, -, he, hr⟩ := h
  refine ⟨eCl, σ, (Real.sqrt_pos.2 (by positivity)).trans_le hσ, fun q hq => ⟨e q, he q hq, ?_⟩⟩
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨ρ₀, hρ₀, hb⟩ := hr ε hε
  filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
  exact hb q hq ρ hρ.1 hρ.2

/-! ## Checks of the definitions -/

theorem radius_nonneg (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ radius N ρ := by
  unfold radius; positivity

theorem radius_pos {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius N ρ := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold radius; positivity

theorem radius_cube (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : radius N ρ ^ 3 = 3 * N / (4 * Real.pi * ρ) := by
  unfold radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The ball has volume `N/ρ`, so the background charge `ρ |Ω| = N` neutralizes the electrons. -/
theorem volume_droplet (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : volume.real (droplet N ρ) = N / ρ := by
  rw [Measure.real, droplet, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (radius_nonneg N hρ), radius_cube N hρ,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem integrableOn_inv_dist (r : ℝ) (x : E3) :
    IntegrableOn (fun y : E3 => 1 / ‖x - y‖) (Metric.ball 0 r) := by
  have h := D69N.K8.integrable_ballFun r x
  rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  refine h.congr (.of_forall fun y => ?_)
  simp [D69N.K8.ballFun, Set.indicator, Metric.mem_ball]

/-- The potential of a uniformly charged ball is quadratic in the closed ball. -/
theorem integral_inv_dist {r : ℝ} (hr : 0 < r) {x : E3} (hx : ‖x‖ ≤ r) :
    ∫ y in Metric.ball (0 : E3) r, 1 / ‖x - y‖ = 2 * Real.pi * r ^ 2 - 2 * Real.pi / 3 * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | h0
  · have h := integral_fun_norm_addHaar (volume : Measure E3)
      (fun t : ℝ => (Set.Iio r).indicator (fun t => 1 / t) t)
    have e : ∫ y in Metric.ball (0 : E3) r, 1 / ‖0 - y‖
        = ∫ y : E3, (Set.Iio r).indicator (fun t => 1 / t) ‖y‖ := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp [Set.indicator, Metric.mem_ball]
    rw [e, h, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three]
    have e2 : ∫ t in Set.Ioi (0 : ℝ), t ^ (3 - 1) • (Set.Iio r).indicator (fun t => 1 / t) t
        = ∫ t in (0 : ℝ)..r, t := by
      rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, smul_eq_mul]
      by_cases h1 : 0 < t <;> by_cases h2 : t < r <;> simp [h1, h2]
      field_simp
    rw [e2, integral_id]
    simp [ENNReal.toReal_ofReal, show (0 : ℝ) ≤ Real.pi * 4 / 3 by positivity]
    ring
  · have h := D69N.K8.integral_ballFun h0 hr
    have e : ∫ y in Metric.ball (0 : E3) r, 1 / ‖x - y‖ = ∫ z, D69N.K8.ballFun r x z := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp [D69N.K8.ballFun, Set.indicator, Metric.mem_ball]
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 h0
    rw [e, h, abs_of_nonpos (by linarith)]
    field_simp
    ring

/-- On the closed ball the Jellium potential at density one is `confined N` plus a constant. -/
theorem potential_eq_confined {N : ℕ} (hN : 1 ≤ N) :
    ∃ c, ∀ x : Pos N, (∀ i, ‖x i‖ ≤ radius N 1) → potential N 1 x = confined N x + c := by
  refine ⟨-(N * (2 * Real.pi * radius N 1 ^ 2))
    + 1 ^ 2 / 2 * ∫ y in droplet N 1, ∫ z in droplet N 1, 1 / ‖y - z‖, fun x hx => ?_⟩
  have h : ∀ i, ∫ y in droplet N 1, 1 / ‖x i - y‖
      = 2 * Real.pi * radius N 1 ^ 2 - 2 * Real.pi / 3 * ‖x i‖ ^ 2 := fun i =>
    integral_inv_dist (radius_pos hN one_pos) (hx i)
  have h' : ∑ i, ∫ y in droplet N 1, 1 / ‖x i - y‖
      = N * (2 * Real.pi * radius N 1 ^ 2) - 2 * Real.pi / 3 * ∑ i, ‖x i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [potential, h', confined]
  ring

theorem confined_contDiffAt {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    ContDiffAt ℝ 2 (confined N) x := by
  unfold confined
  refine ContDiffAt.add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_)
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      (contDiff_apply ℝ (fun _ : Fin N => E3) i).contDiffAt.norm_sq ℝ))
  have hij : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne (Finset.mem_filter.1 hj).2.ne)
  exact contDiffAt_const.div
    (((contDiff_apply ℝ (fun _ : Fin N => E3) i).contDiffAt.sub
      (contDiff_apply ℝ (fun _ : Fin N => E3) j).contDiffAt).norm ℝ hij)
    (norm_ne_zero_iff.2 hij)

/-- The Hessian is symmetric at distinct points, so `cfc` in `zeroPoint` is the usual function of a
symmetric matrix. -/
theorem hessian_isHermitian {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    (hessian N x).IsHermitian := by
  have h := confined_contDiffAt hx
  have hs : IsSymmSndFDerivAt ℝ (confined N) x := h.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (confined N)) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ p r, hessian N x p r = fderiv ℝ (fderiv ℝ (confined N)) x (unit p) (unit r) := by
    intro p r
    simp only [hessian, Matrix.of_apply]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  ext p r
  rw [Matrix.conjTranspose_apply, star_trivial, e, e]
  exact hs _ _

/-- One particle: `W(x) = (2π/3)|x|²`, and the ground state energy of the oscillator
`-Δ + (2π/3)|x|²` is `3 √(2π/3)`. -/
theorem zeroPoint_one (x : Pos 1) : zeroPoint 1 x = 3 * √(2 * Real.pi / 3) := by
  have hc : confined 1 = fun x : Pos 1 => 2 * Real.pi / 3 * ‖x 0‖ ^ 2 := by
    funext y
    have : (Finset.univ.filter fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
    rw [confined, Fin.sum_univ_one, Fin.sum_univ_one, this, Finset.sum_empty, zero_add]
  have h1 : ∀ (y v : Pos 1), fderiv ℝ (confined 1) y v
      = 2 * Real.pi / 3 * (2 * inner ℝ (y 0) (v 0)) := by
    intro y v
    have hp : HasFDerivAt (fun x : Pos 1 => x 0) (ContinuousLinearMap.proj 0 : Pos 1 →L[ℝ] E3) y :=
      hasFDerivAt_apply 0 y
    rw [hc, ((hp.norm_sq).const_mul (2 * Real.pi / 3)).fderiv]
    simp
  have h2 : hessian 1 x = algebraMap ℝ _ (4 * Real.pi / 3) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have hl : (fun y : Pos 1 => fderiv ℝ (confined 1) y (unit (0, b)))
        = fun y => 4 * Real.pi / 3 * y 0 b := by
      funext y
      rw [h1]
      simp [unit, EuclideanSpace.inner_single_right]
      ring
    have hd : HasFDerivAt (fun y : Pos 1 => 4 * Real.pi / 3 * y 0 b)
        ((4 * Real.pi / 3) • ((EuclideanSpace.proj b : E3 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj 0 : Pos 1 →L[ℝ] E3))) x :=
      (((EuclideanSpace.proj b : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj 0 : Pos 1 →L[ℝ] E3)).hasFDerivAt).const_mul _
    rw [hessian, Matrix.of_apply, hl, hd.fderiv, Matrix.algebraMap_matrix_apply]
    simp [unit, Prod.ext_iff, eq_comm]
  rw [zeroPoint, h2, cfc_algebraMap, Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal]
  have : (4 * Real.pi / 3) ⊔ 0 = 4 * Real.pi / 3 := max_eq_left (by positivity)
  have h3 : 4 * Real.pi / 3 / 2 = 2 * Real.pi / 3 := by ring
  rw [this, h3]
  simp

theorem background_le (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hN : 1 ≤ N) {x : E3}
    (hx : ‖x‖ ≤ radius N ρ) :
    ∫ y in droplet N ρ, 1 / ‖x - y‖ ≤ 2 * Real.pi * radius N ρ ^ 2 := by
  rw [droplet, integral_inv_dist (radius_pos hN hρ) hx]
  have : 0 ≤ 2 * Real.pi / 3 * ‖x‖ ^ 2 := by positivity
  linarith

/-- The potential is bounded below on the closed ball. -/
theorem le_potential {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Pos N} (hx : ∀ i, ‖x i‖ ≤ radius N ρ) :
    -(ρ * (N * (2 * Real.pi * radius N ρ ^ 2))) ≤ potential N ρ x := by
  have h1 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖ := by positivity
  have h2 : 0 ≤ ∫ y in droplet N ρ, ∫ z in droplet N ρ, 1 / ‖y - z‖ :=
    integral_nonneg fun y => integral_nonneg fun z => by positivity
  have h3 : ∑ i : Fin N, ∫ y in droplet N ρ, 1 / ‖x i - y‖
      ≤ N * (2 * Real.pi * radius N ρ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => background_le N hρ (Fin.pos i) (hx i)).trans ?_
    simp
  have h4 := mul_le_mul_of_nonneg_left h3 hρ.le
  have h5 : 0 ≤ ρ ^ 2 / 2 * ∫ y in droplet N ρ, ∫ z in droplet N ρ, 1 / ‖y - z‖ := by positivity
  rw [potential]
  linarith

/-- `N` points on a segment inside the ball. -/
def site (N : ℕ) (r : ℝ) (i : Fin N) : E3 := EuclideanSpace.single 0 (r / (N + 1) * (i : ℕ))

theorem norm_site {N : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin N) :
    ‖site N r i‖ + r / (N + 1) ≤ r := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have : ‖site N r i‖ = r / (N + 1) * (i : ℕ) := by
    simp only [site, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [this]
  calc r / (N + 1) * (i : ℕ) + r / (N + 1) = r / (N + 1) * ((i : ℕ) + 1) := by ring
    _ ≤ r / (N + 1) * (N + 1) := by
        have : ((i : ℕ) : ℝ) + 1 ≤ N + 1 := by linarith
        gcongr
    _ = r := by field_simp

theorem le_dist_site {N : ℕ} {r : ℝ} (hr : 0 < r) {i j : Fin N} (hij : i ≠ j) :
    r / (N + 1) ≤ dist (site N r i) (site N r j) := by
  have h : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
    exact_mod_cast h1
  rw [site, site, PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < r / (N + 1))]
  exact le_mul_of_one_le_right (by positivity) h

/-- The classical energy is the greatest lower bound of a nonempty set bounded below. -/
theorem isGLB_classicalEnergy (N : ℕ) :
    IsGLB (potential N 1 '' configurations N) (classicalEnergy N) := by
  refine isGLB_csInf ?_ ⟨-(1 * (N * (2 * Real.pi * radius N 1 ^ 2))), ?_⟩
  · refine Set.Nonempty.image _ ⟨site N (radius N 1), fun i j h => ?_, fun i => ?_⟩
    · by_contra hij
      have hr := radius_pos (Fin.pos i) one_pos
      have := le_dist_site hr hij
      rw [h, dist_self] at this
      exact absurd this (not_le.2 (by positivity))
    · have hr := radius_pos (Fin.pos i) one_pos
      have := norm_site hr i
      have : 0 < radius N 1 / (N + 1) := by positivity
      linarith
  · rintro _ ⟨x, hx, rfl⟩
    exact le_potential one_pos hx.2

/-- For every number `q ≥ 1` of spin states there is a trial function. -/
theorem nonempty_trial {q N : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Trial q N ρ) := by
  have hd : ∀ i : Fin N, 0 < radius N ρ / (N + 1) := fun i => by
    have := radius_pos (Fin.pos i) hρ
    positivity
  let f : ∀ i : Fin N, ContDiffBump (site N (radius N ρ) i) := fun i =>
    ⟨radius N ρ / (N + 1) / 3, radius N ρ / (N + 1) / 2, by linarith [hd i], by linarith [hd i]⟩
  set φ : Fin N → E3 → ℝ := fun i => f i with hφdef
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => (f i).contDiff
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (f i).hasCompactSupport
  have h1 : D69N.slater φ (site N (radius N ρ)) = 1 := by
    have h : (Matrix.of fun i j : Fin N => φ i (site N (radius N ρ) j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        exact (f i).one_of_mem_closedBall (Metric.mem_closedBall_self (f i).rIn_pos.le)
      · refine (f i).zero_of_le_dist ?_
        have h := le_dist_site (radius_pos (Fin.pos i) hρ) (Ne.symm hij)
        have h' : (f i).rOut = radius N ρ / (N + 1) / 2 := rfl
        linarith [hd i]
    rw [D69N.slater, h, Matrix.det_one]
  have hI : 0 < ∫ x, D69N.slater φ x ^ 2 :=
    D69N.integral_slater_sq_pos hφ hφc (x₀ := site N (radius N ρ)) (by rw [h1]; exact one_ne_zero)
  set I : ℝ := ∫ x, D69N.slater φ x ^ 2
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hK : 0 < (Fintype.card (Fin N → Fin q) : ℝ) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card (Fin N → Fin q) : ℝ)
  set c : ℝ := 1 / √(K * I)
  have hc : c ^ 2 = 1 / (K * I) := by
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hK hI).le]
  refine ⟨⟨fun _ x => ((c * D69N.slater φ x : ℝ) : ℂ), fun _ => ?_, fun _ => ?_, fun π _ x => ?_, ?_⟩⟩
  · exact D69N.isTestFunction_ofReal (contDiff_const.mul (D69N.slater_contDiff φ hφ))
      (D69N.slater_hasCompactSupport' φ hφc).mul_left
  · have hcl : IsClosed {x : Pos N | ∀ j, ∃ i, x j ∈ tsupport (φ i)} := by
      have : {x : Pos N | ∀ j, ∃ i, x j ∈ tsupport (φ i)}
          = Set.univ.pi fun _ => ⋃ i, tsupport (φ i) := by
        ext x; simp
      rw [this]
      exact isClosed_set_pi fun _ _ => isClosed_iUnion_of_finite fun i => isClosed_tsupport _
    have hsub : tsupport (fun x : Pos N => ((c * D69N.slater φ x : ℝ) : ℂ))
        ⊆ {x : Pos N | ∀ j, ∃ i, x j ∈ tsupport (φ i)} := by
      refine closure_minimal (fun x hx j => ?_) hcl
      have hx' : D69N.slater φ x ≠ 0 := fun h => hx (by simp [h])
      obtain ⟨i, hi⟩ := D69N.exists_ne_zero_of_slater_ne_zero hx' j
      exact ⟨i, subset_tsupport _ hi⟩
    intro x hx j
    obtain ⟨i, hi⟩ := hsub hx j
    rw [hφdef, (f i).tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hi
    have h' : (f i).rOut = radius N ρ / (N + 1) / 2 := rfl
    have h2 := norm_site (radius_pos (Fin.pos i) hρ) i
    have h3 : ‖x j‖ ≤ ‖x j - site N (radius N ρ) i‖ + ‖site N (radius N ρ) i‖ := by
      simpa using norm_add_le (x j - site N (radius N ρ) i) (site N (radius N ρ) i)
    rw [droplet, mem_ball_zero_iff]
    linarith [hd i]
  · simp only [D69N.slater_comp_perm]
    push_cast
    ring
  · have h : ∀ x : Pos N, ‖((c * D69N.slater φ x : ℝ) : ℂ)‖ ^ 2 = c ^ 2 * D69N.slater φ x ^ 2 :=
      fun x => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp only [h, integral_const_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change K * (c ^ 2 * I) = 1
    rw [hc]
    field_simp

theorem Trial.norm_lt {q N : ℕ} {ρ : ℝ} (Ψ : Trial q N ρ) {s : Fin N → Fin q} {x : Pos N}
    (hx : Ψ.ψ s x ≠ 0) (i : Fin N) : ‖x i‖ < radius N ρ :=
  mem_ball_zero_iff.1 (Ψ.support s (subset_tsupport _ hx) i)

theorem Trial.integrable_sq {q N : ℕ} {ρ : ℝ} (Ψ : Trial q N ρ) (s : Fin N → Fin q) :
    Integrable fun x => ‖Ψ.ψ s x‖ ^ 2 := by
  have hc : Continuous fun x => ‖Ψ.ψ s x‖ ^ 2 := (Ψ.smooth s).1.continuous.norm.pow 2
  exact hc.integrable_of_hasCompactSupport
    ((Ψ.smooth s).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

/-- The Coulomb energy of a trial function is an absolutely convergent integral. -/
theorem Trial.integrable_potential {q N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (Ψ : Trial q N ρ)
    (s : Fin N → Fin q) : Integrable fun x => potential N ρ x * ‖Ψ.ψ s x‖ ^ 2 := by
  have hc : Continuous (Ψ.ψ s) := (Ψ.smooth s).1.continuous
  have hsq := Ψ.integrable_sq s
  have hpair : ∀ i j : Fin N, i ≠ j → Integrable fun x : Pos N => ‖Ψ.ψ s x‖ ^ 2 / ‖x i - x j‖ :=
    fun i j hij => by
      have hd : ∀ a, Continuous (partialDeriv (Ψ.ψ s) i a) := fun a =>
        ((Ψ.smooth s).1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdc : ∀ a, HasCompactSupport (partialDeriv (Ψ.ψ s) i a) := fun a =>
        (Ψ.smooth s).2.fderiv_apply (𝕜 := ℝ) _
      exact (D69N.coulomb_pair_le_of_hasWeakPartial (Ψ.ψ s) (partialDeriv (Ψ.ψ s) i) i j hij
        (hc.memLp_of_hasCompactSupport (Ψ.smooth s).2)
        (fun a => (hd a).memLp_of_hasCompactSupport (hdc a))
        (fun a => D69N.hasWeakPartial_of_contDiff ((Ψ.smooth s).1.of_le (by simp)) i a)).1
  have hq : Integrable fun x : Pos N => (∑ i, ‖x i‖ ^ 2) * ‖Ψ.ψ s x‖ ^ 2 :=
    (by fun_prop : Continuous fun x : Pos N => (∑ i, ‖x i‖ ^ 2) * ‖Ψ.ψ s x‖ ^ 2)
      |>.integrable_of_hasCompactSupport
      ((Ψ.smooth s).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  set c : ℝ := -(ρ * (N * (2 * Real.pi * radius N ρ ^ 2)))
    + ρ ^ 2 / 2 * ∫ y in droplet N ρ, ∫ z in droplet N ρ, 1 / ‖y - z‖
  have hsum : Integrable fun x : Pos N =>
      (∑ i : Fin N, ∑ j : Fin N with i < j, ‖Ψ.ψ s x‖ ^ 2 / ‖x i - x j‖)
        + ρ * (2 * Real.pi / 3) * ((∑ i, ‖x i‖ ^ 2) * ‖Ψ.ψ s x‖ ^ 2) + c * ‖Ψ.ψ s x‖ ^ 2 :=
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      hpair i j (Finset.mem_filter.1 hj).2.ne).add (hq.const_mul _)).add (hsq.const_mul _)
  refine hsum.congr (.of_forall fun x => ?_)
  rcases eq_or_ne (Ψ.ψ s x) 0 with h0 | h0
  · simp [h0]
  have h' : ∑ i, ∫ y in droplet N ρ, 1 / ‖x i - y‖
      = N * (2 * Real.pi * radius N ρ ^ 2) - 2 * Real.pi / 3 * ∑ i, ‖x i‖ ^ 2 := by
    have h : ∀ i, ∫ y in droplet N ρ, 1 / ‖x i - y‖
        = 2 * Real.pi * radius N ρ ^ 2 - 2 * Real.pi / 3 * ‖x i‖ ^ 2 := fun i =>
      integral_inv_dist (radius_pos (Fin.pos i) hρ) (Ψ.norm_lt h0 i).le
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ i : Fin N, ∑ j : Fin N with i < j, ‖Ψ.ψ s x‖ ^ 2 / ‖x i - x j‖
      = (∑ i : Fin N, ∑ j : Fin N with i < j, 1 / ‖x i - x j‖) * ‖Ψ.ψ s x‖ ^ 2 := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2, potential, h', c]
  ring

/-- The ground state energy is the greatest lower bound of a nonempty set bounded below. -/
theorem isGLB_groundEnergy {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGLB (Set.range (Trial.energy (q := q) (N := N) (ρ := ρ))) (groundEnergy q N ρ) := by
  have := nonempty_trial (N := N) hq hρ
  refine isGLB_csInf (Set.range_nonempty _) ⟨-(ρ * (N * (2 * Real.pi * radius N ρ ^ 2))), ?_⟩
  rintro _ ⟨Ψ, rfl⟩
  set c : ℝ := -(ρ * (N * (2 * Real.pi * radius N ρ ^ 2)))
  calc c = ∑ s, ∫ x, c * ‖Ψ.ψ s x‖ ^ 2 := by
        simp only [integral_const_mul, ← Finset.mul_sum, Ψ.normalized, mul_one]
    _ ≤ Ψ.energy := Finset.sum_le_sum fun s _ => by
        refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
          integral_nonneg fun x => by positivity) ?_
        refine integral_mono ((Ψ.integrable_sq s).const_mul c) (Ψ.integrable_potential hρ s) fun x => ?_
        rcases eq_or_ne (Ψ.ψ s x) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right (le_potential hρ fun i => (Ψ.norm_lt h0 i).le)
            (by positivity)

end Results.DiluteGas

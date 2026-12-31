import Results.Wall.Defs

/-! Taylor estimates for bounded holomorphic functions on a disc (package A53). -/

set_option autoImplicit false

open Metric Filter Topology
open scoped ContDiff Nat

namespace Results.Wall.AmpCross

variable {Ψ : ℂ → ℂ} {R M : ℝ}

/-- Cauchy's estimate on half the radius. -/
theorem coeff_bound (hR : 0 < R) (hd : DifferentiableOn ℂ Ψ (ball 0 R))
    (hM : ∀ t ∈ ball (0 : ℂ) R, ‖Ψ t‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k Ψ 0‖ ≤ k ! * M / (R / 2) ^ k := by
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by linarith) ?_
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))
  refine DifferentiableOn.diffContOnCl (hd.mono ?_)
  exact closure_ball_subset_closedBall.trans hsub

/-- The Taylor remainder of order `m` on a quarter of the radius. -/
theorem taylor_bound (hR : 0 < R) (hd : DifferentiableOn ℂ Ψ (ball 0 R))
    (hM : ∀ t ∈ ball (0 : ℂ) R, ‖Ψ t‖ ≤ M) {t : ℂ} (ht : ‖t‖ ≤ R / 4) (m : ℕ) :
    ‖Ψ t - ∑ k ∈ Finset.range m, (k ! : ℂ)⁻¹ * t ^ k * iteratedDeriv k Ψ 0‖
      ≤ 2 * M * (2 * ‖t‖ / R) ^ m := by
  set q := 2 * ‖t‖ / R with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hR]; linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  have htb : t ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  set a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * t ^ k * iteratedDeriv k Ψ 0 with ha
  have hs : HasSum a (Ψ t) := by
    have := Complex.hasSum_taylorSeries_on_ball hd htb
    simpa [ha, mul_assoc] using this
  have hak : ∀ k, ‖a k‖ ≤ M * q ^ k := by
    intro k
    have h1 := coeff_bound hR hd hM k
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    calc ‖a k‖ = (k ! : ℝ)⁻¹ * ‖t‖ ^ k * ‖iteratedDeriv k Ψ 0‖ := by
          simp [ha]
      _ ≤ (k ! : ℝ)⁻¹ * ‖t‖ ^ k * (k ! * M / (R / 2) ^ k) := by gcongr
      _ = M * q ^ k := by
          rw [hq, div_pow, div_pow, mul_pow]
          field_simp
  have htail := (hasSum_nat_add_iff' m).2 hs
  have hgeo : HasSum (fun k => M * q ^ (k + m)) (M * q ^ m * (1 - q)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (M * q ^ m)
    refine this.congr_fun (fun k => ?_)
    rw [pow_add]; ring
  have := htail.norm_le_of_bounded hgeo (fun k => hak (k + m))
  refine this.trans ?_
  have h2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc M * q ^ m * (1 - q)⁻¹ ≤ M * q ^ m * 2 := by gcongr
    _ = 2 * M * q ^ m := by ring

/-- Real derivatives at `0` of the restriction of `Ψ` to the real axis are the complex ones. -/
theorem iteratedDeriv_real (hR : 0 < R) (hd : DifferentiableOn ℂ Ψ (ball 0 R)) {g : ℝ → ℂ}
    (h : ∀ t : ℝ, |t| < R → g t = Ψ t) (k : ℕ) : iteratedDeriv k g 0 = iteratedDeriv k Ψ 0 := by
  have hopen : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have ha : AnalyticOnNhd ℂ Ψ (ball 0 R) := hd.analyticOnNhd isOpen_ball
  have key : ∀ k, ∀ t : ℝ, |t| < R → iteratedDeriv k g t = iteratedDeriv k Ψ t := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro t ht
      have htb : (t : ℂ) ∈ ball (0 : ℂ) R := by
        simpa using ht
      have he : iteratedDeriv k g =ᶠ[𝓝 t] fun s : ℝ => iteratedDeriv k Ψ s :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) ih
      have hdk : DifferentiableAt ℂ (iteratedDeriv k Ψ) t := by
        rw [iteratedDeriv_eq_iterate]
        exact (ha.iterated_deriv k t htb).differentiableAt
      rw [iteratedDeriv_succ, iteratedDeriv_succ, he.deriv_eq]
      exact hdk.hasDerivAt.comp_ofReal.deriv
  simpa using key k 0 (by simpa using hR)

/-- The restriction of `Ψ` to the real axis is smooth at `0`. -/
theorem contDiffAt_real (hR : 0 < R) (hd : DifferentiableOn ℂ Ψ (ball 0 R)) {g : ℝ → ℂ}
    (h : ∀ t : ℝ, |t| < R → g t = Ψ t) (n : ℕ) : ContDiffAt ℝ n g 0 := by
  have hopen : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have ha : AnalyticOnNhd ℂ Ψ (ball 0 R) := hd.analyticOnNhd isOpen_ball
  have h1 : ContDiffAt ℂ n Ψ ((0 : ℝ) : ℂ) := by
    simpa using (ha 0 (mem_ball_self hR)).contDiffAt
  have h2 : ContDiffAt ℝ n (fun s : ℝ => Ψ s) 0 :=
    (h1.restrict_scalars ℝ).comp (0 : ℝ) Complex.ofRealCLM.contDiff.contDiffAt
  refine h2.congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hR)) h

end Results.Wall.AmpCross

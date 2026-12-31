/-
D69N formalization, node C5 (`C5_MomentReduction`), first part: moments of the density of the dimer
with constants that do not depend on the distance of the protons.  Input: T1 (proved).
-/
module

public import D69N.Route.DipoleLawAuxDimer
public import D69N.Route.Tails

/-!
# C5, first part: uniform moments of the dimer

* `integral_pow_mul_le`: exponential tails bound all moments by numbers that depend only on the
  constant of the tail and on the order.
* `tail_uniform`: T1 for the dimer, with one constant for all distances `L`.
* `sd L x`: the sum over the two electrons of the distance to the nearest proton.
* `moment_uniform`: `∫ (1 + sd)⁴ |f|² ≤ M`, `M` absolute.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace D69N

namespace C5

/-! ## Moments from exponential tails -/

/-- If the integral of the density `ρ ≥ 0` over `{g > a}` is at most `C e^{-a/C}` for all `a ≥ 0`,
then `∫ gⁿ⁺¹ ρ ≤ (n + 1) ∫₀^∞ C tⁿ e^{-t/C} dt`. -/
theorem integral_pow_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ρ g : α → ℝ} (hρ : Integrable ρ μ) (hρ0 : ∀ x, 0 ≤ ρ x) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 < C)
    (h : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < g x}, ρ x ∂μ ≤ C * Real.exp (-a / C)) (n : ℕ) :
    ∫ x, g x ^ (n + 1) * ρ x ∂μ
      ≤ ((n + 1 : ℕ) : ℝ) * ∫ t in Ioi (0 : ℝ), C * (t ^ n * Real.exp (-(1 / C * t))) := by
  have hρm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) μ := hρ.1.aemeasurable.ennreal_ofReal
  set ν : Measure α := μ.withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hg0) hg.aemeasurable hp
  have hset : ∀ t : ℝ, MeasurableSet {x | t < g x} := fun t => measurableSet_lt measurable_const hg
  have hI : IntegrableOn (fun t : ℝ => C * (t ^ n * Real.exp (-(1 / C * t)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_Ioi n (by positivity : 0 < 1 / C)).const_mul C
  have hF0 : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) → 0 ≤ C * (t ^ n * Real.exp (-(1 / C * t))) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    positivity
  have hle : ∫⁻ x, ENNReal.ofReal (g x ^ ((n + 1 : ℕ) : ℝ)) ∂ν
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ)
        * ∫ t in Ioi (0 : ℝ), C * (t ^ n * Real.exp (-(1 / C * t)))) := by
    rw [hlc, ENNReal.ofReal_mul hp.le, ofReal_integral_eq_lintegral_ofReal hI
      (ae_restrict_of_forall_mem measurableSet_Ioi hF0)]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ν {x | t < g x} ≤ ENNReal.ofReal (C * Real.exp (-t / C)) := by
      rw [hν, withDensity_apply _ (hset t),
        ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (ae_of_all _ hρ0)]
      exact ENNReal.ofReal_le_ofReal (h t ht0.le)
    calc ν {x | t < g x} * ENNReal.ofReal (t ^ (((n + 1 : ℕ) : ℝ) - 1))
        ≤ ENNReal.ofReal (C * Real.exp (-t / C))
            * ENNReal.ofReal (t ^ (((n + 1 : ℕ) : ℝ) - 1)) := by gcongr
      _ = ENNReal.ofReal (C * (t ^ n * Real.exp (-(1 / C * t)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast,
            show -t / C = -(1 / C * t) by ring]
          ring
  rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hρm
    ((hg.pow_const _).ennreal_ofReal.aemeasurable)] at hle
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (pow_nonneg (hg0 x) _) (hρ0 x))
    ((hg.pow_const _).aestronglyMeasurable.mul hρ.1)]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hp.le (setIntegral_nonneg measurableSet_Ioi hF0)) ?_
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hle
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ0 x), Real.rpow_natCast, mul_comm]

/-! ## Uniform tails of the dimer -/

/-- A larger constant weakens `C e^{-a/C}`. -/
theorem exp_mul_mono {C K b : ℝ} (hC : 0 < C) (hCK : C ≤ K) (hb : 0 ≤ b) :
    C * Real.exp (-b / C) ≤ K * Real.exp (-b / K) := by
  refine mul_le_mul hCK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC.le.trans hCK)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hb hC hCK

/-- The ground state of a dimer unit is normalised, and it is a ground state. -/
theorem isGround {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}
    (h : IsDimerUnit L g c u f) : IsGround (dimer L) (u 0) := by
  refine ⟨?_, h.good.ground 0⟩
  have h2 := h.good.frame.2 0 0
  rw [ovl_self, ite_eq_left rfl] at h2
  exact_mod_cast h2

/-- T1 for the dimer in terms of `f`, with one constant for all dimer units. -/
theorem tail_uniform : ∃ C : ℝ, 0 < C ∧ ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
    IsDimerUnit L g c u f → ∀ a : ℝ, 0 ≤ a →
      ∫ x in {x : Pos 2 | ∃ j, ∀ y ∈ dimer L, a < ‖x j - y‖}, ‖f.ψ x‖ ^ 2
        ≤ C * Real.exp (-a / C) := by
  obtain ⟨C, hC, hT⟩ := T1_Tails_holds 2 (465 / 1000) two_pos (by norm_num)
  refine ⟨2 * C, by positivity, fun L g c u f hD a ha => ?_⟩
  have hm := hD.good.margin 1 (465 / 1000) ⟨by norm_num, le_rfl⟩
  have hc := hD.good.margin_pos
  have hE : 465 / 1000 ≤ gsE (2 - 1) (dimer L) - gsE 2 (dimer L) := by
    have h1 : |((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)| = 1 := by norm_num
    rw [h1] at hm
    push_cast at hm
    linarith
  have h1 := hT (dimer L) hD.good.card_eq hE (u 0) (isGround hD).1 (hD.good.ground 0) a ha
  have h2 : ∫ x in {x : Pos 2 | ∃ j, ∀ y ∈ dimer L, a < ‖x j - y‖}, ‖(u 0).ψ ![1, 0] x‖ ^ 2
      ≤ C * Real.exp (-a / C) :=
    (Finset.single_le_sum (f := fun s : Spin 2 =>
      ∫ x in {x : Pos 2 | ∃ j, ∀ y ∈ dimer L, a < ‖x j - y‖}, ‖(u 0).ψ s x‖ ^ 2)
      (fun s _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ ![1, 0])).trans h1
  have h3 : ∀ x, ‖f.ψ x‖ ^ 2 = 2 * ‖(u 0).ψ ![1, 0] x‖ ^ 2 := fun x => by
    rw [hD.comp x, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt two_pos.le]
  simp only [h3, integral_const_mul]
  have h4 : Real.exp (-a / C) ≤ Real.exp (-a / (2 * C)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha hC (by linarith)
  calc _ ≤ 2 * (C * Real.exp (-a / C)) := by gcongr
    _ ≤ 2 * (C * Real.exp (-a / (2 * C))) := by gcongr
    _ = _ := by ring

/-- The sum over the electrons of the distance to the nearest proton of the dimer. -/
noncomputable def sd (L : ℝ) (x : Pos 2) : ℝ :=
  min ‖x 0‖ ‖x 0 - ax L‖ + min ‖x 1‖ ‖x 1 - ax L‖

theorem sd_nonneg (L : ℝ) (x : Pos 2) : 0 ≤ sd L x :=
  add_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) (le_min (norm_nonneg _) (norm_nonneg _))

theorem continuous_sd (L : ℝ) : Continuous (sd L) := by
  unfold sd
  fun_prop

/-- **Uniform fourth moment of the dimer**: `∫ (1 + sd)⁴ |f|² ≤ M` with an absolute constant. -/
theorem moment_uniform : ∃ M : ℝ, 0 < M ∧ ∀ (L g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2),
    IsDimerUnit L g c u f → Integrable (fun x => (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2) ∧
      ∫ x, (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2 ≤ M := by
  obtain ⟨C, hC, hT⟩ := tail_uniform
  set K : ℝ := ((3 + 1 : ℕ) : ℝ)
    * ∫ t in Ioi (0 : ℝ), 2 * C * (t ^ 3 * Real.exp (-(1 / (2 * C) * t))) with hK
  have hC2 : 0 < 2 * C := by positivity
  have hK0 : 0 ≤ K := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht0 : (0 : ℝ) < t := ht
      positivity)
  refine ⟨8 * (1 + K), by positivity, fun L g c u f hD => ?_⟩
  have hsq := C10.integrable_sq f
  have htail : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < sd L x}, ‖f.ψ x‖ ^ 2
      ≤ 2 * C * Real.exp (-a / (2 * C)) := fun a ha => by
    have h1 := hT L g c u f hD (a / 2) (by linarith)
    have h2 : C * Real.exp (-(a / 2) / C) ≤ 2 * C * Real.exp (-a / (2 * C)) := by
      rw [show -(a / 2) / C = -a / (2 * C) by field_simp]
      nlinarith [mul_pos hC (Real.exp_pos (-a / (2 * C)))]
    refine (setIntegral_mono_set hsq.integrableOn (ae_of_all _ fun x => sq_nonneg _)
      (ae_of_all _ fun x hx => ?_)).trans (h1.trans h2)
    have hx1 : a < sd L x := hx
    have hj : ∃ j, a / 2 < min ‖x j‖ ‖x j - ax L‖ := by
      by_contra hj
      push Not at hj
      have h0 := hj 0
      have h1 := hj 1
      rw [sd] at hx1
      linarith
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [sub_zero]
      exact (lt_min_iff.1 hj).1
    · rw [Finset.mem_singleton.1 hy]
      exact (lt_min_iff.1 hj).2
  have hi := C10.integrable_pow_mul_of_tail hsq (fun x => sq_nonneg _) (continuous_sd L).measurable
    (sd_nonneg L) hC2 htail 4
  have hm := integral_pow_mul_le hsq (fun x => sq_nonneg _) (continuous_sd L).measurable
    (sd_nonneg L) hC2 htail 3
  have hi8 : Integrable fun x => 8 * (‖f.ψ x‖ ^ 2 + sd L x ^ 4 * ‖f.ψ x‖ ^ 2) :=
    (hsq.add hi).const_mul 8
  have hle : ∀ x, (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2
      ≤ 8 * (‖f.ψ x‖ ^ 2 + sd L x ^ 4 * ‖f.ψ x‖ ^ 2) := fun x => by
    have h1 := add_pow_le zero_le_one (sd_nonneg L x) 4
    norm_num at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f.ψ x‖)]
  have h0 : ∀ x, 0 ≤ (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2 := fun x => by positivity
  have hint : Integrable fun x => (1 + sd L x) ^ 4 * ‖f.ψ x‖ ^ 2 := by
    refine hi8.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_const.add (continuous_sd L)).pow 4).aestronglyMeasurable.mul hsq.1
    · rw [Real.norm_of_nonneg (h0 x)]
      exact hle x
  refine ⟨hint, (integral_mono hint hi8 hle).trans ?_⟩
  have hn : ∫ x, ‖f.ψ x‖ ^ 2 = 1 := hD.norm
  rw [integral_const_mul, integral_add hsq hi, hn]
  gcongr

end C5

end D69N

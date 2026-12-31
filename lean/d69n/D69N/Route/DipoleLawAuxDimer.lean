/-
D69N formalization, node C10 (`C10_DipoleLaw`), second part: moments and symmetry of the density of
the dimer.  Input: T1, as a visible hypothesis.
-/
module

public import D69N.Route.StatementsStage2
public import D69N.Route.Moments
public import D69N.Route.OddCoulomb
public import D69N.Route.CertTable
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# C10, second part: the density `|f|²` of the dimer

* `integrable_pow_mul_of_tail`: exponential tails give all moments (layer cake formula).
* `IsDimerUnit.integrable_wt2`: `∫ (1 + |x₁| + |x₂|)^n |f|² < ∞` for all `n`, by T1.
* `IsDimerUnit.integral_dipole`: `∫ ((x₁)₃ + (x₂)₃ - L) |f|² = 0`, by the reflection of the dimer.
* `IsDimerUnit.qDim_eq`: `q(L) = - ∫ (𝒯(x₁) + 𝒯(x₂) - L²) |f|²`, moments about `0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace D69N

namespace C10

/-! ## Moments from exponential tails -/

/-- If the integral of the density `ρ ≥ 0` over `{g > a}` is at most `C e^{-a/C}` for all `a ≥ 0`,
then all moments `∫ gⁿ ρ` of `g ≥ 0` are finite. -/
theorem integrable_pow_mul_of_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ρ g : α → ℝ} (hρ : Integrable ρ μ) (hρ0 : ∀ x, 0 ≤ ρ x) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 < C)
    (h : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < g x}, ρ x ∂μ ≤ C * Real.exp (-a / C)) (n : ℕ) :
    Integrable (fun x => g x ^ n * ρ x) μ := by
  rcases n with _ | n
  · simpa using hρ
  have hρm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) μ := hρ.1.aemeasurable.ennreal_ofReal
  set ν : Measure α := μ.withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hg0) hg.aemeasurable hp
  have hset : ∀ t : ℝ, MeasurableSet {x | t < g x} := fun t => measurableSet_lt measurable_const hg
  have hfin : ∫⁻ x, ENNReal.ofReal (g x ^ ((n + 1 : ℕ) : ℝ)) ∂ν < ⊤ := by
    rw [hlc]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hI : IntegrableOn (fun t : ℝ => C * (t ^ n * Real.exp (-(1 / C * t)))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_Ioi n (by positivity : 0 < 1 / C)).const_mul C
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) hI.lintegral_lt_top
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
    ((hg.pow_const _).ennreal_ofReal.aemeasurable)] at hfin
  refine ⟨((hg.pow_const _).aestronglyMeasurable).mul hρ.1, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ0 x), Real.rpow_natCast,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hg0 x) _) (hρ0 x)), mul_comm]

/-! ## The dimer -/

/-- The weight `1 + |x₁| + |x₂|`. -/
noncomputable def wt2 (y : Pos 2) : ℝ := 1 + ‖y 0‖ + ‖y 1‖

theorem one_le_wt2 (y : Pos 2) : 1 ≤ wt2 y := by
  have h0 := norm_nonneg (y 0)
  have h1 := norm_nonneg (y 1)
  rw [wt2]
  linarith

theorem continuous_wt2 : Continuous wt2 := by
  unfold wt2
  fun_prop

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

/-- `|f|²` is integrable. -/
theorem integrable_sq (f : H1Fun 2) : Integrable fun x => ‖f.ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp

/-- T1 for the dimer, in terms of `f`. -/
theorem tail_dimer (hT : T1_Tails) (hD : IsDimerUnit L g c u f) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 ≤ a → ∫ x in {x : Pos 2 | ∃ j, ∀ y ∈ dimer L, a < ‖x j - y‖}, ‖f.ψ x‖ ^ 2
      ≤ C * Real.exp (-a / C) := by
  obtain ⟨C, hC, hT⟩ := hT 2 (465 / 1000) two_pos (by norm_num)
  have hm := hD.good.margin 1 (465 / 1000) ⟨by norm_num, le_rfl⟩
  have hc := hD.good.margin_pos
  have hE : 465 / 1000 ≤ gsE (2 - 1) (dimer L) - gsE 2 (dimer L) := by
    have h1 : |((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)| = 1 := by norm_num
    rw [h1] at hm
    push_cast at hm
    linarith
  have hn : (u 0).normSq = 1 := by
    have h2 := hD.good.frame.2 0 0
    rw [ovl_self, ite_eq_left rfl] at h2
    exact_mod_cast h2
  have hT := hT (dimer L) hD.good.card_eq hE (u 0) hn (hD.good.ground 0)
  refine ⟨2 * C, by positivity, fun a ha => ?_⟩
  have h1 := hT a ha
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

/-- The density of the dimer has all moments. -/
theorem integrable_wt2 (hT : T1_Tails) (hD : IsDimerUnit L g c u f) (n : ℕ) :
    Integrable fun x => wt2 x ^ n * ‖f.ψ x‖ ^ 2 := by
  obtain ⟨C, hC, ht⟩ := tail_dimer hT hD
  have hL := hD.pos
  have hsq := integrable_sq f
  have hgm : Measurable fun x : Pos 2 => max 0 ((‖x 0‖ + ‖x 1‖) / 2 - L) := by fun_prop
  have hmom := integrable_pow_mul_of_tail hsq (fun x => sq_nonneg _) hgm (fun x => le_max_left _ _)
    hC (fun a ha => by
      refine (setIntegral_mono_set hsq.integrableOn (ae_of_all _ fun x => sq_nonneg _)
        (ae_of_all _ fun x hx => ?_)).trans (ht a ha)
      have hx1 : a < (‖x 0‖ + ‖x 1‖) / 2 - L := by
        have hx' : a < max 0 ((‖x 0‖ + ‖x 1‖) / 2 - L) := hx
        rcases lt_max_iff.1 hx' with h | h
        · exact absurd ha h.not_ge
        · exact h
      have hj : ∃ j, a + L < ‖x j‖ := by
        by_contra hj
        push Not at hj
        linarith [hj 0, hj 1]
      obtain ⟨j, hj⟩ := hj
      refine ⟨j, fun y hy => ?_⟩
      have hyL : ‖y‖ ≤ L := by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · simpa using hL.le
        · rw [Finset.mem_singleton.1 hy, norm_ax, abs_of_pos hL]
      linarith [norm_sub_norm_le (x j) y]) n
  refine ((hsq.add hmom).const_mul ((2 + 2 * L) ^ n * 2 ^ n)).mono'
    ((continuous_wt2.pow n).aestronglyMeasurable.mul hsq.1) (ae_of_all _ fun x => ?_)
  have hw := one_le_wt2 x
  rw [Real.norm_of_nonneg (by positivity)]
  set G : ℝ := max 0 ((‖x 0‖ + ‖x 1‖) / 2 - L) with hG
  have hG0 : 0 ≤ G := le_max_left _ _
  have hG1 : (‖x 0‖ + ‖x 1‖) / 2 - L ≤ G := le_max_right _ _
  have h1 : wt2 x ≤ (2 + 2 * L) * (1 + G) := by
    rw [wt2]
    nlinarith [mul_nonneg hL.le hG0]
  have h2 : (1 + G) ^ n ≤ 2 ^ n * (1 + G ^ n) := by
    refine (add_pow_le zero_le_one hG0 n).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · omega
  calc wt2 x ^ n * ‖f.ψ x‖ ^ 2 ≤ ((2 + 2 * L) ^ n * (2 ^ n * (1 + G ^ n))) * ‖f.ψ x‖ ^ 2 := by
        gcongr
        calc wt2 x ^ n ≤ ((2 + 2 * L) * (1 + G)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
          _ = (2 + 2 * L) ^ n * (1 + G) ^ n := mul_pow _ _ _
          _ ≤ _ := by gcongr
    _ = (2 + 2 * L) ^ n * 2 ^ n * (‖f.ψ x‖ ^ 2 + G ^ n * ‖f.ψ x‖ ^ 2) := by ring

/-- The density may be multiplied by functions of polynomial growth. -/
theorem integrable_growth (hT : T1_Tails) (hD : IsDimerUnit L g c u f) {G : Pos 2 → ℝ}
    (hG : Continuous G) {K : ℝ} {n : ℕ} (hK : ∀ x, |G x| ≤ K * wt2 x ^ n) :
    Integrable fun x => G x * ‖f.ψ x‖ ^ 2 := by
  refine ((integrable_wt2 hT hD n).const_mul K).mono'
    (hG.aestronglyMeasurable.mul (integrable_sq f).1) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)

/-! ## Symmetry -/

/-- The reflection of the dimer that exchanges its protons, applied to both electrons. -/
noncomputable def flip (L : ℝ) (x : Pos 2) : Pos 2 := fun j => ax L + OddCoulomb.reflIsom 2 (x j)

theorem flip_apply (L : ℝ) (x : Pos 2) (j : Fin 2) : flip L x j 2 = L - x j 2 := by
  rw [flip, PiLp.add_apply, CertTable.reflIsom_self]
  simp [ax]
  ring

theorem flip_flip (L : ℝ) (x : Pos 2) : flip L (flip L x) = x := by
  funext j
  rw [flip, flip, OddCoulomb.reflIsom_apply, OddCoulomb.reflIsom_apply]
  ext i
  fin_cases i <;> simp [ax]
  ring

theorem measurePreserving_flip (L : ℝ) : MeasurePreserving (flip L) := by
  refine volume_preserving_pi (α' := fun _ : Fin 2 => E3) (β' := fun _ : Fin 2 => E3)
    (f := fun _ y => ax L + OddCoulomb.reflIsom 2 y) fun _ => ?_
  exact (measurePreserving_add_left volume (ax L)).comp (OddCoulomb.reflIsom 2).measurePreserving

/-- `f` is invariant under the reflection of the dimer. -/
theorem flip_invariant (hD : IsDimerUnit L g c u f) : ∀ᵐ x, f.ψ (flip L x) = f.ψ x := by
  refine hD.invariant (OddCoulomb.reflIsom 2) (ax L) ?_
  have h : ax L + OddCoulomb.reflIsom 2 (ax L) = 0 := by
    rw [OddCoulomb.reflIsom_apply]
    ext i
    fin_cases i <;> simp [ax]
    ring
  rw [dimer, Finset.image_insert, Finset.image_singleton, h, map_zero, add_zero, Finset.pair_comm]

/-- The electrons of the dimer have the dipole of its protons:
`∫ ((x₁)₃ + (x₂)₃ - L) |f|² = 0`. -/
theorem integral_dipole (hD : IsDimerUnit L g c u f) :
    ∫ x : Pos 2, (x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2 = 0 := by
  have hmp := measurePreserving_flip L
  have h1 := hmp.integral_comp
    (MeasurableEquiv.ofInvolutive (flip L) (flip_flip L) hmp.measurable).measurableEmbedding
    fun x : Pos 2 => (x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2
  have h2 : ∫ x : Pos 2, (flip L x 0 2 + flip L x 1 2 - L) * ‖f.ψ (flip L x)‖ ^ 2
      = ∫ x : Pos 2, -((x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [flip_invariant hD] with x hx
    rw [hx, flip_apply, flip_apply]
    ring
  rw [h2, integral_neg] at h1
  linarith

theorem abs_coord_le (y : Pos 2) (j : Fin 2) (i : Fin 3) : |y j i| ≤ wt2 y := by
  have h : |y j i| ≤ ‖y j‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y j) i
  have h0 := norm_nonneg (y 0)
  have h1 := norm_nonneg (y 1)
  rw [wt2]
  fin_cases j
  · change |y 0 i| ≤ ‖y 0‖ at h
    change |y 0 i| ≤ _
    linarith
  · change |y 1 i| ≤ ‖y 1‖ at h
    change |y 1 i| ≤ _
    linarith

theorem abs_coord_mul_le (y : Pos 2) (j : Fin 2) (i i' : Fin 3) :
    |y j i * y j i'| ≤ wt2 y ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (abs_coord_le y j i) (abs_coord_le y j i') (abs_nonneg _)
    (zero_le_one.trans (one_le_wt2 y))

/-- The function `𝒯(x₁) + 𝒯(x₂) - L²`. -/
noncomputable def quadD (L : ℝ) (y : Pos 2) : ℝ := quad (y 0) + quad (y 1) - L ^ 2

theorem continuous_quadD (L : ℝ) : Continuous (quadD L) := by
  unfold quadD quad
  fun_prop

theorem abs_quadD_le (L : ℝ) (y : Pos 2) : |quadD L y| ≤ (4 + L ^ 2) * wt2 y ^ 2 := by
  have h : ∀ j i, y j i ^ 2 ≤ wt2 y ^ 2 := fun j i => by
    have := (abs_le.1 (abs_coord_mul_le y j i i)).2
    rwa [← sq] at this
  have hw : 1 ≤ wt2 y ^ 2 := one_le_pow₀ (one_le_wt2 y)
  rw [quadD, quad, quad, abs_le]
  constructor <;> nlinarith [h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, sq_nonneg (y 0 0),
    sq_nonneg (y 0 1), sq_nonneg (y 0 2), sq_nonneg (y 1 0), sq_nonneg (y 1 1), sq_nonneg (y 1 2),
    sq_nonneg L]

/-- The quadrupole moment of the dimer from moments about the proton at `0`. -/
theorem qDim_eq (hT : T1_Tails) (hD : IsDimerUnit L g c u f) :
    qDim L (u 0).ψ = -∫ x, quadD L x * ‖f.ψ x‖ ^ 2 := by
  have hL := hD.pos
  have h : (0 : E3) ≠ ax L := fun h => hL.ne' (by
    simpa [ax] using congrArg (fun v : E3 => v 2) h.symm)
  have hsq := integrable_sq f
  have i1 : Integrable fun x => quadD L x * ‖f.ψ x‖ ^ 2 :=
    integrable_growth hT hD (continuous_quadD L) (abs_quadD_le L)
  have i2 : Integrable fun x : Pos 2 => (x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2 := by
    refine integrable_growth hT hD (by fun_prop) (K := 2 + L) (n := 1) fun x => ?_
    have h0 := abs_le.1 (abs_coord_le x 0 2)
    have h1 := abs_le.1 (abs_coord_le x 1 2)
    have hw := one_le_wt2 x
    rw [abs_le, pow_one]
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hn : ∫ x, ‖f.ψ x‖ ^ 2 = 1 := hD.norm
  have e : ∀ x : Pos 2, (∑ j, quad (x j - ax (L / 2))) * ‖f.ψ x‖ ^ 2
      = quadD L x * ‖f.ψ x‖ ^ 2 - L * ((x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2)
        + L ^ 2 / 2 * ‖f.ψ x‖ ^ 2 := fun x => by
    rw [Fin.sum_univ_two]
    simp [quad, quadD, ax]
    ring
  have i3 : Integrable fun x : Pos 2 => quadD L x * ‖f.ψ x‖ ^ 2
      - L * ((x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2) := i1.sub (i2.const_mul L)
  rw [qDim, quadMoment, hD.mean_eq, dimer, Finset.sum_pair h]
  simp only [e]
  rw [integral_add i3 (hsq.const_mul _), integral_sub i1 (i2.const_mul L), integral_const_mul,
    integral_const_mul, integral_dipole hD, hn]
  simp [quad, ax]
  ring

end C10

end D69N

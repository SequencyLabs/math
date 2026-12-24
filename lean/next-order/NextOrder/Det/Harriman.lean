module

public import NextOrder.Det.Definitions
public import Kinetic.Core.Bessel
public import Mathlib.Probability.CDF

/-!
# Harriman's theorem

`harriman : Harriman`: every `ρ ≥ 0` on `ℝ^d`, `d ≥ 1`, with `∫ ρ = n` is the density of a
determinant of `n` orbitals.

Proof.  Let `F` be the distribution function of the first coordinate for the probability measure
`(ρ/n) dx`, and `s(x) = F(x_1)`.  This measure gives no mass to hyperplanes, so `F` is continuous,
and `s` takes `(ρ/n) dx` to the uniform measure on `[0,1]` (`map_cdf`).  So the functions
`√(ρ/n) e^{2πi k s}`, `k = 0, …, n-1`, are orthonormal: their scalar products are
`∫_0^1 e^{2πi (l-k) t} dt`.  The sum of their squares is `ρ`.

The theorem says nothing about the kinetic energy.  `HarrimanProof.exists_orbitals_form` contains
the form of the orbitals, for any number of spin states; the bound of their energy is in
`NextOrder/Det/Energy.lean`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos OneBody)
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace HarrimanProof

/-- The distribution function takes a probability measure without atoms to the uniform measure. -/
theorem map_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∀ x, μ {x} = 0) :
    μ.map (ProbabilityTheory.cdf μ) = volume.restrict (Icc (0 : ℝ) 1) := by
  set F := ProbabilityTheory.cdf μ with hF
  have hm : Monotone F := ProbabilityTheory.monotone_cdf μ
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro a
    have h1 := F.measure_singleton a
    rw [ProbabilityTheory.measure_cdf μ, h0 a] at h1
    have h2 : F a ≤ Function.leftLim F a := by
      have := ENNReal.ofReal_eq_zero.1 h1.symm; linarith
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · exact hm.continuousWithinAt_Iio_iff_leftLim_eq.2 (le_antisymm (hm.leftLim_le le_rfl) h2)
    · exact (F.right_continuous a).mono Ioi_subset_Ici_self
  have p1 : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have e1 : F ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd (ProbabilityTheory.cdf_nonneg μ x) (not_le.2 (lt_of_le_of_lt hx ht))
    have e2 : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd hx.2.1 (not_le.2 (lt_of_le_of_lt hx.1 ht))
    rw [e1, e2]; simp
  rcases le_or_gt 1 t with ht1 | ht1
  · have e1 : F ⁻¹' Iic t = univ :=
      eq_univ_of_forall fun x => (ProbabilityTheory.cdf_le_one μ x).trans ht1
    have e2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
      inter_eq_right.2 fun x hx => hx.2.trans ht1
    rw [e1, e2]; simp
  have e2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans ht1.le⟩
  rw [e2, Real.volume_Icc, sub_zero]
  rcases (F ⁻¹' Iic t).eq_empty_or_nonempty with he | hne
  · -- then `t = 0`
    have h2 : t = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) ht
      obtain ⟨x, hx⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (gt_mem_nhds h)).exists
      exact (he ▸ (show x ∈ F ⁻¹' Iic t from hx.le) : x ∈ (∅ : Set ℝ))
    rw [he, h2]; simp
  have hb : BddAbove (F ⁻¹' Iic t) := by
    obtain ⟨x, hx⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists
    exact ⟨x, fun y hy => le_of_not_gt fun h => absurd (hm h.le) (not_le.2 (lt_of_le_of_lt hy hx))⟩
  set b := sSup (F ⁻¹' Iic t) with hbd
  have b1 : F b ≤ t := (isClosed_Iic.preimage hc).csSup_mem hne hb
  have b2 : F b = t := by
    refine le_antisymm b1 (not_lt.1 fun h => ?_)
    have h3 : ∀ᶠ x in 𝓝[>] b, F x < t :=
      (hc.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h3.and self_mem_nhdsWithin).exists
    exact absurd (le_csSup hb (show x ∈ F ⁻¹' Iic t from hx1.le)) (not_le.2 hx2)
  have e1 : F ⁻¹' Iic t = Iic b := by
    ext x
    exact ⟨fun h => le_csSup hb h, fun h => (hm h).trans b1⟩
  rw [e1, ← ProbabilityTheory.ofReal_cdf μ b]
  exact congrArg ENNReal.ofReal b2

/-- `∫_0^1 e^{2πimt} dt = 0` for an integer `m ≠ 0`. -/
theorem integral_exp_int {m : ℤ} (hm : m ≠ 0) :
    ∫ t in Icc (0 : ℝ) 1, cexp (2 * Real.pi * I * m * t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : (2 * Real.pi * I * m : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hm]
  rw [integral_exp_mul_complex hc]
  have : cexp (2 * Real.pi * I * m * (1 : ℝ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
  rw [this]; simp

/-- The function `r(x) e^{2πi k F(x_j)}` in the spin state `σ`. -/
def wave {q : ℕ} (σ : Fin q) (j : Fin d) (F : ℝ → ℝ) (r : Pos d → ℝ) (k : ℕ) (x : Pos d) :
    EuclideanSpace ℂ (Fin q) :=
  EuclideanSpace.single σ (((r x : ℝ) : ℂ) * cexp (2 * Real.pi * I * k * F (x j)))

/-- The part of the mass of `f` in the half space `x_j ≤ t`. -/
def massBelow (j : Fin d) (f : Pos d → ℝ) (t : ℝ) : ℝ := ∫ x in {x : Pos d | x j ≤ t}, f x

/-- The construction, for measurable `ρ ≥ 0`, `n ≥ 1` and any number `q ≥ 1` of spin states, with
the form of the orbitals: they are `√(ρ/n) e^{2πi k F(x_1)}`, `k = 0, …, n-1`, all in the same spin
state, where `F(t)` is the mass of `ρ/n` in the half space `x_1 ≤ t`. -/
theorem exists_orbitals_form (hd : 1 ≤ d) {q : ℕ} (σ : Fin q) {ρ : Pos d → ℝ} (h0 : ∀ x, 0 ≤ ρ x)
    (hm : Measurable ρ) {n : ℕ} (hn : 0 < n) (hρ : ∫⁻ x, ENNReal.ofReal (ρ x) = n) :
    ∃ u : Fin n → OneBody d q, Orthonormal ℂ u ∧ (∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) ∧
      ∀ k, u k =ᵐ[volume] wave σ ⟨0, hd⟩ (massBelow ⟨0, hd⟩ fun x => ρ x / n)
        (fun x => √(ρ x / n)) k := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the probability measure `ρ/n` and its marginal
  set p : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x / n) with hp
  have mp : Measurable p := (hm.div_const _).ennreal_ofReal
  set ν : Measure (Pos d) := volume.withDensity p with hν
  have pν : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ .univ, Measure.restrict_univ, hp]
    simp_rw [ENNReal.ofReal_div_of_pos hn0]
    rw [show (fun x => ENNReal.ofReal (ρ x) / ENNReal.ofReal (n : ℝ)) =
      fun x => ENNReal.ofReal (ρ x) * (ENNReal.ofReal (n : ℝ))⁻¹ from rfl,
      lintegral_mul_const _ hm.ennreal_ofReal, hρ, ENNReal.ofReal_natCast]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (by finiteness)⟩
  have m₀ : Measurable fun x : Pos d => x i₀ := by fun_prop
  set μ : Measure ℝ := ν.map fun x => x i₀ with hμ
  have pμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff m₀.aemeasurable).2 inferInstance
  have atom : ∀ a, μ {a} = 0 := fun a => by
    rw [hμ, Measure.map_apply m₀ (measurableSet_singleton a)]
    refine withDensity_absolutelyContinuous _ _ ?_
    have h1 : ∀ᵐ x : Fin d → ℝ, x i₀ ≠ a :=
      Measure.ae_eval_ne (μ := fun _ : Fin d => (volume : Measure ℝ)) i₀ a
    have h2 := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h1
    rw [ae_iff] at h2
    simp only [ne_eq, not_not] at h2
    exact h2
  set F := ProbabilityTheory.cdf μ
  have mF : Measurable F := (ProbabilityTheory.monotone_cdf μ).measurable
  set s : Pos d → ℝ := fun x => F (x i₀) with hs
  have ms : Measurable s := mF.comp m₀
  have push : ν.map s = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [← map_cdf atom, hμ, Measure.map_map mF m₀]; rfl
  have hF : massBelow i₀ (fun x => ρ x / n) = F := funext fun t => by
    have e1 : (fun x : Pos d => x i₀) ⁻¹' Iic t = {x | x i₀ ≤ t} := rfl
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hμ,
      Measure.map_apply m₀ measurableSet_Iic, hν,
      withDensity_apply _ (m₀ measurableSet_Iic), e1, massBelow,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => div_nonneg (h0 x) hn0.le)
        (hm.div_const _).aestronglyMeasurable]
  -- the orbitals
  let v : Fin n → Pos d → EuclideanSpace ℂ (Fin q) := fun k x =>
    EuclideanSpace.single σ (((√(ρ x / n) : ℝ) : ℂ) * cexp (2 * Real.pi * I * k * s x))
  have nv (k : Fin n) (x : Pos d) : ‖v k x‖ = √(ρ x / n) := by
    have h1 : ‖cexp (2 * Real.pi * I * k * s x)‖ = 1 := by
      rw [show (2 * Real.pi * I * k * s x : ℂ) = ((2 * Real.pi * k * s x : ℝ) : ℂ) * I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [v]
    rw [PiLp.norm_single, norm_mul, h1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hq (x : Pos d) : 0 ≤ ρ x / n := div_nonneg (h0 x) hn0.le
  have mv (k : Fin n) : Measurable (v k) := by
    have h1 : Measurable fun x => (((√(ρ x / n) : ℝ) : ℂ) * cexp (2 * Real.pi * I * k * s x)) := by
      fun_prop
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    by_cases hi : i = σ
    · subst hi; simpa using h1
    · simp [hi]
  have iρ : Integrable fun x => ρ x / n := by
    refine Integrable.div_const ⟨hm.aestronglyMeasurable, ?_⟩ _
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0), hρ]; finiteness
  have Lv (k : Fin n) : MemLp (v k) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (mv k).aestronglyMeasurable]
    refine iρ.congr (.of_forall fun x => ?_)
    simp only [nv, Real.sq_sqrt (hq x)]
  refine ⟨fun k => (Lv k).toLp (v k), ?_, ?_, fun k => ?_⟩
  · rw [orthonormal_iff_ite]
    intro k l
    have e1 : ⟪(Lv k).toLp (v k), (Lv l).toLp (v l)⟫_ℂ =
        ∫ x, ((ρ x / n : ℝ) : ℂ) * cexp (2 * Real.pi * I * ((l : ℤ) - (k : ℤ) : ℤ) * s x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lv k).coeFn_toLp, (Lv l).coeFn_toLp] with x a1 a2
      rw [a1, a2]
      simp only [v]
      rw [EuclideanSpace.inner_single_left]
      simp only [PiLp.single_apply, ite_true, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, map_ofNat, map_natCast]
      have h1 : ((ρ x / n : ℝ) : ℂ) = ((√(ρ x / n) : ℝ) : ℂ) * ((√(ρ x / n) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq x)]
      rw [h1, mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have e2 : ∫ x, ((ρ x / n : ℝ) : ℂ) * cexp (2 * Real.pi * I * ((l : ℤ) - (k : ℤ) : ℤ) * s x) =
        ∫ t in Icc (0 : ℝ) 1, cexp (2 * Real.pi * I * ((l : ℤ) - (k : ℤ) : ℤ) * t) := by
      rw [← push, integral_map ms.aemeasurable (by fun_prop), hν,
        integral_withDensity_eq_integral_toReal_smul mp (.of_forall fun x => by
          simp only [hp]; finiteness)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hp]
      rw [ENNReal.toReal_ofReal (hq x), Complex.real_smul]
    rw [e1, e2]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [ite_eq_right hkl]
      refine integral_exp_int ?_
      have : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
      omega
  · have h1 : ∀ᵐ x, ∀ k, (Lv k).toLp (v k) x = v k x := ae_all_iff.2 fun k => (Lv k).coeFn_toLp
    filter_upwards [h1] with x hx
    simp only [hx, nv, Real.sq_sqrt (hq x), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · rw [hF]; exact (Lv k).coeFn_toLp

end HarrimanProof

/-- A density of a determinant of `n` orbitals is measurable, nonnegative, and has the integral
`n`. -/
theorem IsDeterminant.mass {n : ℕ} {u : Fin n → OneBody d 1} {ρ : Pos d → ℝ}
    (hu : IsDeterminant u ρ) :
    AEMeasurable ρ ∧ (∀ᵐ x, 0 ≤ ρ x) ∧ ∫⁻ x, ENNReal.ofReal (ρ x) = n := by
  have hm (i : Fin n) : AEMeasurable (fun x => ‖u i x‖ₑ ^ 2) :=
    (Lp.aestronglyMeasurable (u i)).eNorm.pow_const 2
  refine ⟨?_, ?_, ?_⟩
  · refine AEMeasurable.congr (f := fun x => ∑ i, ‖u i x‖ ^ 2) ?_ hu.2
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (Lp.aestronglyMeasurable (u i)).norm.aemeasurable.pow_const 2
  · filter_upwards [hu.2] with x hx
    rw [← hx]; positivity
  · calc ∫⁻ x, ENNReal.ofReal (ρ x) = ∫⁻ x, ∑ i, ‖u i x‖ₑ ^ 2 := by
          refine lintegral_congr_ae ?_
          filter_upwards [hu.2] with x hx
          rw [← hx, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          exact Finset.sum_congr rfl fun i _ => Kinetic.ofReal_norm_sq _
      _ = ∑ i, ‖u i‖ₑ ^ 2 := by
          rw [lintegral_finsetSum' _ fun i _ => hm i]
          exact Finset.sum_congr rfl fun i _ => (Kinetic.lp_enorm_sq (u i)).symm
      _ = n := by
          have h1 (i : Fin n) : ‖u i‖ₑ ^ 2 = 1 := by
            rw [← Kinetic.ofReal_norm_sq, hu.1.1 i]; simp
          simp [h1]

/-- Densities that agree almost everywhere have the same determinants. -/
theorem IsDeterminant.congr {n : ℕ} {u : Fin n → OneBody d 1} {ρ ρ' : Pos d → ℝ}
    (hu : IsDeterminant u ρ) (h : ρ =ᵐ[volume] ρ') : IsDeterminant u ρ' :=
  ⟨hu.1, by filter_upwards [hu.2, h] with x h1 h2; rw [h1, h2]⟩

/-- **Harriman's theorem.** -/
theorem harriman : Harriman := fun d hd ρ n => by
  refine ⟨fun ⟨u, hu⟩ => hu.mass, fun ⟨hm, h0, hρ⟩ => ?_⟩
  -- a measurable, nonnegative representative
  set r : Pos d → ℝ := fun x => max (hm.mk ρ x) 0
  have mr : Measurable r := hm.measurable_mk.max measurable_const
  have er : r =ᵐ[volume] ρ := by
    filter_upwards [hm.ae_eq_mk, h0] with x h1 h2
    simp only [r]
    rw [← h1, max_eq_left h2]
  have hr : ∫⁻ x, ENNReal.ofReal (r x) = n := by
    rw [← hρ]
    exact lintegral_congr_ae (er.mono fun x hx => congrArg ENNReal.ofReal hx)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∀ᵐ x, ENNReal.ofReal (r x) = 0 := by
      have := (lintegral_eq_zero_iff mr.ennreal_ofReal).1 (by rw [hr, Nat.cast_zero])
      exact this
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    filter_upwards [h1, er] with x h2 h3
    rw [Finset.univ_eq_empty, Finset.sum_empty, ← h3]
    exact le_antisymm (le_max_right _ _) (ENNReal.ofReal_eq_zero.1 h2)
  · obtain ⟨u, h1, h2, -⟩ := HarrimanProof.exists_orbitals_form hd (0 : Fin 1) (ρ := r)
      (fun x => le_max_right _ _) mr hn hr
    exact ⟨u, IsDeterminant.congr ⟨h1, h2⟩ er⟩

end NextOrder

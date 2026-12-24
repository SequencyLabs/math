module

public import NextOrder.Fourth.Plain.Energies
public import NextOrder.Fourth.Results.Main

/-!
# Proofs of the statements in `NextOrder/Fourth/Plain/Definitions.lean`

Each statement of that file is derived from `fourthTargets` and `fourthAuxiliary`.

* `gaussianDensities`, `gaussianElectrons` (Theorem G), `parallelRods`, `discs` (Theorem R),
  `oneCoordinate` (Theorem E);
* `electrons_real`: the first part of `GaussianElectrons` for real `N`;
* `existsUnique_isWell`: there is exactly one function `w` as in Theorem R;
* `isEnergy_nonempty`, `isEnergyPerCell_nonempty`: the infima are not over the empty set;
* `not_bigO`, `gauss_not_bigO`: the error is not `O(e(h))` for any function `e(h) = o(h^{5/2})`.

The proofs were written by the reviewer of the meaning (`reviews/FOURTH-MEANING.md`, appendix).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal Real
open Kinetic (Pos IsH1Density)

namespace NextOrder.Fourth.Plain

variable {d : ℕ}

variable {a : ℝ}

theorem bulk_gauss (hd : 2 ≤ d) (ha : 0 < a) : energyB .whole (gaussDensity d a) =
    4 * π * (d / (d + 2)) ^ (1 + d / 2 : ℝ) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) *
      (π / a) ^ (d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hp := Real.pi_pos
  rw [NextOrder.energyB_eq_bulkR (NextOrder.inClass_gauss hd ha), NextOrder.bulkR, Geom.cell,
    Measure.restrict_univ, tf_closed d (by omega)]
  have e (x : E d) : gaussDensity d a x ^ (1 + 2 / d : ℝ) =
      Real.exp (-(a * (1 + 2 / d)) * ‖x‖ ^ 2) := by
    rw [gaussDensity, ← Real.exp_mul]; congr 1; ring
  simp_rw [e]
  rw [int_gauss d (by positivity), show π / (a * (1 + 2 / d)) = d / (d + 2) * (π / a) by field_simp,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
  ring

theorem grad_gauss (hd : 2 ≤ d) (ha : 0 < a) : NextOrder.expectedCoeff d *
    energyP .whole (gaussDensity d a) = (d - 2) / 6 * a * (π / a) ^ (d / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by positivity
  rw [NextOrder.energyP_eq_gradR (NextOrder.inClass_gauss hd ha), NextOrder.gradR, Geom.cell,
    Measure.restrict_univ]
  have e (x : E d) : ‖fderiv ℝ (gaussDensity d a) x‖ ^ 2 / (4 * gaussDensity d a x) =
      a ^ 2 * (‖x‖ ^ 2 * Real.exp (-a * ‖x‖ ^ 2)) := by
    have h0 : 0 < gaussDensity d a x := Real.exp_pos _
    rw [Checks.fderiv_gauss, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, mul_pow, sq_abs]
    change _ = a ^ 2 * (‖x‖ ^ 2 * gaussDensity d a x)
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, int_gauss_two d (by omega) ha, NextOrder.expectedCoeff]
  field_simp
  ring

theorem gaussN_eq (hd : 1 ≤ d) {N : ℝ} (hN : 0 < N) : gaussN d a N = slow (gaussDensity d a) N := by
  funext x
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [gaussN, slow, gaussDensity, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul hN.le,
    show (-(1 / d) * (2 : ℕ) : ℝ) = -(2 / d) by push_cast; ring, Real.rpow_neg hN.le]
  congr 1; field_simp

/-- `errG` is `T - B - β P` for `ρ_N`. -/
theorem errG_eq (hd : 2 ≤ d) (ha : 0 < a) {N : ℝ} (hN : 0 < N) : errG d a N =
    energyT (slowGeom d .whole N) (slow (gaussDensity d a) N) -
      (energyB (slowGeom d .whole N) (slow (gaussDensity d a) N) +
        NextOrder.expectedCoeff d * energyP (slowGeom d .whole N) (slow (gaussDensity d a) N)) := by
  have hc := NextOrder.inClass_gauss hd ha
  obtain ⟨-, h2, h3, -⟩ := NextOrder.scalingRelations d hd .whole _ (.inr hc) N hN
  rw [h2, h3, bulk_gauss hd ha, mul_left_comm (NextOrder.expectedCoeff d), grad_gauss hd ha, errG,
    gaussN_eq (by omega) hN]
  have h4 : energyT .whole (slow (gaussDensity d a) N) = T 1 1 (slow (gaussDensity d a) N) :=
    T_one (by omega) (hc.slow (by omega) hN).isH1Density
  rw [show slowGeom d .whole N = .whole from rfl, h4]
  ring

/-! ## Asymptotics -/

theorem not_small {l : Set ℝ} {f : ℝ → ℝ} {s s' : ℝ} (hs : s' < s) (h : Large l f s) (c : ℝ) :
    ¬ Small l (fun N => f N - c * N ^ s') s' := by
  intro H
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨N₁, h1⟩ := H 1 one_pos
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.2 hs)).eventually_gt_atTop
    ((|c| + 1) / b))
  obtain ⟨N, hN, h3, h4⟩ := h (max 1 (max N₁ N₂))
  have h0 : 0 < N := one_pos.trans_le ((le_max_left _ _).trans h3)
  have h5 := h1 N hN (((le_max_left _ _).trans (le_max_right _ _)).trans h3)
  have h6 := h2 N (((le_max_right _ _).trans (le_max_right _ _)).trans h3)
  have h7 := (abs_le.1 h5).2
  have p : 0 < N ^ s' := Real.rpow_pos_of_pos h0 _
  rw [div_lt_iff₀ hb, Real.rpow_sub h0, div_mul_eq_mul_div, lt_div_iff₀ p] at h6
  have h8 : c * N ^ s' ≤ |c| * N ^ s' := by gcongr; exact le_abs_self c
  nlinarith

theorem exp_lt {d : ℕ} (hd : 2 ≤ d) : (1 - 4 / d : ℝ) < 1 - 5 / (2 * d) := by
  have : (0 : ℝ) < d := by positivity
  have h : (5 : ℝ) / (2 * d) < 4 / d := by rw [div_lt_div_iff₀ (by positivity) this]; nlinarith
  linarith

/-- **Theorem G.** -/
theorem gaussianDensities : GaussianDensities := fun d hd a ha => by
  obtain ⟨h1, h2, -⟩ := fourthTargets
  have hc := NextOrder.inClass_gauss hd ha
  have hd0 : (0 : ℝ) < d := by positivity
  have L : Large univ (errG d a) (1 - 5 / (2 * d)) := by
    obtain ⟨c, h3, h4⟩ := (Checks.pos_limsupOrder_iff_inN hd hc).1 (h1 d hd a ha)
    refine ⟨c, h3, fun N₀ => ?_⟩
    obtain ⟨N, h5, h6⟩ := (h4.and_eventually (eventually_ge_atTop (max 1 N₀))).exists
    refine ⟨N, mem_univ _, (le_max_right _ _).trans h6, ?_⟩
    rw [errG_eq hd ha (one_pos.trans_le ((le_max_left _ _).trans h6)), ← div_div]
    exact h5
  refine ⟨fun N hN => ?_, fun ε hε => ?_, L, not_small (exp_lt hd) L, fun hπ => ?_⟩
  · have e : gaussN d a N = fun x => Real.exp (-(a / N ^ (2 / d : ℝ)) * ‖x‖ ^ 2) := by
      funext x; rw [gaussN]; congr 1; ring
    have hp : 0 < N ^ (2 / d : ℝ) := Real.rpow_pos_of_pos hN _
    rw [e, int_gauss d (by positivity),
      show π / (a / N ^ (2 / d : ℝ)) = N ^ (2 / d : ℝ) * (π / a) by field_simp,
      Real.mul_rpow hp.le (by positivity), ← Real.rpow_mul hN.le,
      show (2 / d : ℝ) * (d / 2) = 1 by field_simp, Real.rpow_one]
  · have h3 := (h2 d hd a ha).1
    set P := energyP .whole (gaussDensity d a) with hP
    have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
    obtain ⟨N₀, h4⟩ := eventually_atTop.1 (h3.def (div_pos hε (by positivity : 0 < P + 1)))
    refine ⟨max 1 N₀, fun N _ hN => ?_⟩
    have hN0 : 0 < N := one_pos.trans_le ((le_max_left _ _).trans hN)
    have h5 := h4 N ((le_max_right _ _).trans hN)
    obtain ⟨-, -, h6, -⟩ := NextOrder.scalingRelations d hd .whole _ (.inr hc) N hN0
    rw [errG_eq hd ha hN0, ← sub_sub, h6]
    have p : 0 < N ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h6, abs_of_nonneg (mul_nonneg p.le hP0)] at h5
    refine h5.trans ?_
    calc _ = ε * N ^ (1 - 2 / d : ℝ) * (P / (P + 1)) := by ring
      _ ≤ ε * N ^ (1 - 2 / d : ℝ) * 1 := by
        gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  · have h3 := fourthAuxiliary.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd _ hc (5 / 2) 1
      (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith) one_pos (h1 d hd a ha)
    obtain ⟨c, h4, h5⟩ := Checks.pos_limsup_iff.1 h3
    have L' : Large ints (errG d a) (1 - 5 / (2 * d)) := by
      refine ⟨c, h4, fun N₀ => ?_⟩
      obtain ⟨n, h6, h7⟩ := (h5.and_eventually (eventually_ge_atTop (max 1 ⌈N₀⌉₊))).exists
      have hn : 0 < (n : ℝ) := by
        have : 1 ≤ n := (le_max_left _ _).trans h7
        positivity
      refine ⟨n, ⟨n, rfl⟩,
        (Nat.le_ceil N₀).trans (by exact_mod_cast (le_max_right _ _).trans h7), ?_⟩
      rw [div_one] at h6
      have p : 0 < ((n : ℝ) ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ) := by positivity
      rw [errG_eq hd ha hn, Checks.rest_inN hd hc hn]
      rw [le_div_iff₀ p] at h6
      have e : (n : ℝ) ^ (1 - 5 / (2 * d) : ℝ) = n * ((n : ℝ) ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_mul hn.le]
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn]
        congr 1; field_simp; ring
      rw [e]
      calc _ = n * (c * ((n : ℝ) ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    exact ⟨L', not_small (exp_lt hd) L'⟩

/-! ## Atomic units -/

open NextOrder.Fourth.Atomic (restN gaussian scaled bulkInt gradInt)

theorem electrons_eq {N : ℝ} (hN : 0 < N) : electrons a N = scaled (gaussian a) N := by
  funext x
  rw [electrons, scaled, gaussian, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul hN.le,
    show (1 / 3 * (2 : ℕ) : ℝ) = 2 / 3 by norm_num]
  congr 2; field_simp

theorem reg_gauss (ha : 0 < a) : NextOrder.AtomicUnits.Regular (gaussian a) :=
  (NextOrder.AtomicUnits.gaussian_expected ha).1.regular

theorem gaussian_mult (a : ℝ) : gaussian a = mult ((a / π) ^ (3 / 2 : ℝ)) (gaussDensity 3 a) := rfl

theorem bulkInt_gauss (ha : 0 < a) : bulkInt (gaussian a) = a / π * (3 / 5) ^ (3 / 2 : ℝ) := by
  have hp := Real.pi_pos
  have q : 0 < a / π := by positivity
  have e (x : E 3) : gaussian a x ^ (5 / 3 : ℝ) =
      (a / π) ^ (5 / 2 : ℝ) * Real.exp (-(5 / 3 * a) * ‖x‖ ^ 2) := by
    rw [gaussian, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul q.le,
      ← Real.exp_mul]
    norm_num; left; ring
  rw [bulkInt]
  simp_rw [e]
  rw [integral_const_mul, int_gauss 3 (by positivity), show π / (5 / 3 * a) = 3 / 5 * (a / π)⁻¹ by
    field_simp, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow q.le,
    show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add q, Real.rpow_one,
    show ((3 : ℕ) / 2 : ℝ) = 3 / 2 by norm_num]
  have := Real.rpow_pos_of_pos q (3 / 2)
  field_simp

theorem gradInt_gauss (ha : 0 < a) : gradInt (gaussian a) = 6 * a := by
  have hp := Real.pi_pos
  have q : 0 < a / π := by positivity
  have h1 := NextOrder.AtomicUnits.energyP_eq (reg_gauss ha)
  rw [← Checks.Atomic.gradInt_eq] at h1
  have h2 := NextOrder.gradR (univ : Set (E 3)) (gaussian a)
  have e (x : E 3) : ‖gradient (gaussian a) x‖ ^ 2 / gaussian a x =
      4 * a ^ 2 * (a / π) ^ (3 / 2 : ℝ) * (‖x‖ ^ 2 * Real.exp (-a * ‖x‖ ^ 2)) := by
    have h0 : 0 < gaussDensity 3 a x := Real.exp_pos _
    have q2 := Real.rpow_pos_of_pos q (3 / 2)
    rw [gaussian_mult, Checks.gradient_mult (NextOrder.inClass_gauss (by norm_num) ha).smooth,
      norm_smul, NextOrder.Dyn.norm_gradient, Checks.fderiv_gauss, norm_smul, innerSL_apply_norm,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mult]
    change _ = _ * (‖x‖ ^ 2 * gaussDensity 3 a x)
    field_simp
    ring
  rw [gradInt]
  simp_rw [e]
  rw [integral_const_mul, int_gauss_two 3 (by norm_num) ha,
    show ((3 : ℕ) / 2 : ℝ) = 3 / 2 by norm_num, show π / a = (a / π)⁻¹ by field_simp,
    Real.inv_rpow q.le]
  have := Real.rpow_pos_of_pos q (3 / 2)
  push_cast
  field_simp
  ring

theorem errA_eq (ha : 0 < a) {N : ℝ} (hN : 0 < N) : errA a N = restN (gaussian a) N := by
  rw [errA, restN, bulkInt_gauss ha, gradInt_gauss ha, electrons_eq hN, ← T_two]
  · rw [NextOrder.Fourth.Atomic.cTF]; ring
  · exact ((reg_gauss ha).scaled hN).isH1Density

/-- **Theorem G for `N` electrons.** -/
theorem gaussianElectrons : GaussianElectrons := fun a ha => by
  obtain ⟨-, -, H, -⟩ := fourthTargets
  obtain ⟨⟨h1, -, -⟩, h2, h3, -, h4⟩ := H a ha
  obtain ⟨c, hc, h5⟩ := Checks.pos_limsup_iff.1 h4
  have L : Large ints (errA a) (1 / 6) := by
    refine ⟨c, hc, fun N₀ => ?_⟩
    obtain ⟨n, h6, h7⟩ := (h5.and_eventually (eventually_ge_atTop (max 1 ⌈N₀⌉₊))).exists
    have hn : 0 < (n : ℝ) := by
      have : 1 ≤ n := (le_max_left _ _).trans h7
      positivity
    refine ⟨n, ⟨n, rfl⟩, (Nat.le_ceil N₀).trans (by exact_mod_cast (le_max_right _ _).trans h7), ?_⟩
    rwa [errA_eq ha hn, ← le_div_iff₀ (Real.rpow_pos_of_pos hn _)]
  refine ⟨fun N hN => ?_, fun ε hε => ?_, L, not_small (by norm_num) L⟩
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [electrons_eq hN', Checks.Atomic.scaled_eq, NextOrder.AtomicUnits.integral_scaled _ hN', h1,
      mul_one]
  · obtain ⟨N₀, h6⟩ := eventually_atTop.1 (h2.def hε)
    refine ⟨max 1 N₀, fun N _ hN => ?_⟩
    have hN0 : 0 < N := one_pos.trans_le ((le_max_left _ _).trans hN)
    have h7 := h6 N ((le_max_right _ _).trans hN)
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← errA_eq ha hN0] at h7

/-- **The first two terms are right in atomic units for real `N`**, not only for whole numbers.
This is the first part of `GaussianElectrons` with `Small univ` in place of `Small ints`. -/
theorem electrons_real {a : ℝ} (ha : 0 < a) : Small univ (errA a) (1 / 3) := fun ε hε => by
  obtain ⟨N₀, h6⟩ := eventually_atTop.1 ((fourthTargets.2.2.1 a ha).2.1.def hε)
  refine ⟨max 1 N₀, fun N _ hN => ?_⟩
  have hN0 : 0 < N := one_pos.trans_le ((le_max_left _ _).trans hN)
  have h7 := h6 N ((le_max_right _ _).trans hN)
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← errA_eq ha hN0] at h7

/-! ## Rods -/

theorem well_eq {w : ℝ → ℝ → ℝ} (h : IsWell w) : w = rodWell := by
  funext s t
  have H := Checks.rodsExplicit
  by_cases hc : ∃ m n : ℤ, (s - 6 * m) ^ 2 + (t - 6 * n) ^ 2 < 1
  · obtain ⟨m, n, hmn⟩ := hc
    rw [h.1 m n s t hmn, H.1 m n s t hmn, neg_div]
  · push Not at hc
    rw [h.2 s t hc, H.2.1 s t hc]

/-- **`IsWell` is satisfied by exactly one function**, so `ParallelRods` and `Discs` are not
empty. -/
theorem existsUnique_isWell : ∃! w, IsWell w :=
  ⟨rodWell, ⟨fun m n s t h => by rw [Checks.rodsExplicit.1 m n s t h, neg_div],
    Checks.rodsExplicit.2.1⟩, fun _ h => well_eq h⟩

theorem errR_eq {ρ : E 3 → ℝ} (hρ : InClass (.periodic 6) ρ) {h : ℝ} (hh : 0 < h) :
    errR ρ h = rest (.periodic 6) ρ h := by
  have h1 := hρ.mult (N := (h ^ 3)⁻¹) (by positivity)
  have e : (fun x => ρ x / h ^ 3) = mult (h ^ 3)⁻¹ ρ := by
    funext x; rw [mult, div_eq_inv_mul]
  rw [errR, rest, semiT, (Tcell_eq (by norm_num) h1).1, e, NextOrder.energyB_eq_bulkR hρ,
    NextOrder.energyP_eq_gradR hρ, NextOrder.bulkR, NextOrder.gradR, Checks.hodgesThree.1,
    NextOrder.expectedCoeff]
  have e2 : ∫ x in Geom.cell 3 (.periodic 6), ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) =
      1 / 4 * ∫ x in cell 3 6, ‖gradient ρ x‖ ^ 2 / ρ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := (hρ.pos x).ne'
    simp only [NextOrder.Dyn.norm_gradient]
    field_simp
  rw [e2, show (1 + 2 / (3 : ℕ) : ℝ) = 5 / 3 by norm_num]
  change _ - 3 / 5 * (6 * π ^ 2) ^ (2 / 3 : ℝ) * (∫ x in cell 3 6, ρ x ^ (5 / 3 : ℝ)) - _ =
    _ - (3 / 5 * (6 * π ^ 2) ^ (2 / 3 : ℝ) * (∫ x in cell 3 6, ρ x ^ (5 / 3 : ℝ)) + _)
  push_cast
  ring

theorem ev_iff {p : ℝ → Prop} :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), p h) ↔ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → p h := by
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff]
  exact exists_congr fun b => and_congr_right fun _ =>
    ⟨fun H h h1 h2 => H ⟨h1, h2⟩, fun H h h1 => H h h1.1 h1.2⟩

/-- **Theorem R, parallel rods.** -/
theorem parallelRods : ParallelRods := fun w hw α hα ρ hρ => by
  obtain rfl := well_eq hw
  obtain rfl : ρ = rodDensity α := funext hρ
  obtain ⟨-, -, -, -, H, -⟩ := fourthTargets
  obtain ⟨hc, h1, h2, h3⟩ := H α hα
  refine ⟨fun ε hε => ?_, ?_, fun c h4 => h3 c ?_⟩
  · have h5 := ((Checks.secondOrderMeans 3 (by norm_num) _ _ hc).1 h1).def hε
    obtain ⟨h₀, h6, h7⟩ := ev_iff.1 h5
    refine ⟨h₀, h6, fun h hh hh2 => ?_⟩
    have := h7 h hh hh2
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← errR_eq hc hh] at this
  · obtain ⟨c, h5, h6⟩ := Checks.pos_limsup_iff.1 h2
    refine ⟨c, h5, fun h₀ hh₀ => ?_⟩
    obtain ⟨h, h7, h8⟩ := (h6.and_eventually (Ioo_mem_nhdsGT hh₀)).exists
    refine ⟨h, h8.1, h8.2, ?_⟩
    rwa [errR_eq hc h8.1, ← le_div_iff₀ (Real.rpow_pos_of_pos h8.1 _)]
  · refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨h₀, h6, h7⟩ := h4 ε hε
    refine ev_iff.2 ⟨h₀, h6, fun h hh hh2 => ?_⟩
    have := h7 h hh hh2
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← errR_eq hc hh]

/-! ## One variable -/

/-- **Theorem E.** -/
theorem oneCoordinate : OneCoordinate := fun d hd Λ r i hΛ hr h0 hper => by
  obtain ⟨-, -, -, -, -, H⟩ := fourthTargets
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set ρ : E (n + 1) → ℝ := fun x => r (x i) with hρ
  have hc : InClass (.periodic Λ) ρ := by
    refine ⟨hr.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff, fun x => h0 _, hΛ, fun k x => ?_⟩
    have p : Function.Periodic r Λ := hper
    simp only [hρ, NextOrder.latticeVec, PiLp.add_apply]
    rw [mul_comm]
    exact p.int_mul (k i) (x i)
  obtain ⟨C, h1⟩ := (H (n + 1) hd Λ ρ hc ⟨i, r, fun _ => rfl⟩).bound
  obtain ⟨h₀, h2, h3⟩ := ev_iff.1 h1
  refine ⟨C, h₀, h2, fun h hh hh2 => ?_⟩
  have h4 := h3 h hh hh2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
  refine le_of_eq_of_le (congrArg _ ?_) h4
  have h5 := hc.mult (N := (h ^ (n + 1))⁻¹) (by positivity)
  have e : (fun x : E (n + 1) => r (x i) / h ^ (n + 1)) = mult (h ^ (n + 1))⁻¹ ρ := by
    funext x; rw [mult, div_eq_inv_mul]
  have two : ContDiff ℝ 2 r := hr.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have b : energyB (.periodic Λ) ρ = Kinetic.tfConst (n + 1) *
      (Λ ^ n * ∫ s in (0 : ℝ)..Λ, r s ^ (1 + 2 / (n + 1 : ℕ) : ℝ)) := by
    rw [NextOrder.energyB_eq_bulkR hc, NextOrder.bulkR]
    congr 1
    exact OV.integral_cell_coord hΛ i fun s => r s ^ (1 + 2 / (n + 1 : ℕ) : ℝ)
  have p : energyP (.periodic Λ) ρ = 1 / 4 * (Λ ^ n * ∫ s in (0 : ℝ)..Λ, deriv r s ^ 2 / r s) := by
    rw [NextOrder.energyP_eq_gradR hc, NextOrder.gradR, ← OV.integral_cell_coord hΛ i,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h6 := (OV.norm_gradient_one (ρ := ρ) two (i := i) (fun _ => rfl) x).2
    have := (h0 (x i)).ne'
    simp only [h6, iteratedDeriv_one, sq_abs]
    change _ / (4 * r (x i)) = _
    field_simp
  have q : ∫ x in Geom.cell (n + 1) (.periodic Λ), hodgesDensity ρ x = Λ ^ n *
      ∫ s in (0 : ℝ)..Λ, r s ^ (1 - 2 / (n + 1 : ℕ) : ℝ) * ((deriv (deriv r) s / r s) ^ 2 -
        ((n + 1 : ℕ) + 6) / (2 * ((n + 1 : ℕ) + 1)) *
          (deriv (deriv r) s * deriv r s ^ 2 / r s ^ 3) +
          1 / (n + 1 : ℕ) * (deriv r s ^ 4 / r s ^ 4)) := by
    rw [← OV.integral_cell_coord hΛ i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h6 := (OV.norm_gradient_one (ρ := ρ) two (i := i) (fun _ => rfl) x).1
    have h7 := OV.lap_one (ρ := ρ) two (i := i) (fun _ => rfl) x
    have := (h0 (x i)).ne'
    have e2 : iteratedDeriv 2 r (x i) = deriv (deriv r) (x i) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [hodgesDensity, h6, h7, e2, iteratedDeriv_one, div_pow]
    rw [show |deriv r (x i)| ^ 4 = deriv r (x i) ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs], sq_abs]
    change r (x i) ^ _ * ((_ / r (x i) ^ 2) - _ * (_ / r (x i)) * (_ / r (x i) ^ 2) +
      _ * (_ / r (x i) ^ 4)) = _
    congr 1
    field_simp
  rw [semiT, (Tcell_eq hd h5).1, ← e, b, p, hodgesCoeff, q, tf_closed _ (by omega),
    L0_closed _ (by omega), NextOrder.expectedCoeff, Nat.add_sub_cancel]
  have hg : 0 < Real.Gamma (1 + (n + 1 : ℕ) / 2 : ℝ) ^ (2 / (n + 1 : ℕ) : ℝ) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  field_simp
  ring


/-! ## Discs -/

/-- **Theorem R, discs in the plane.** -/
theorem discs : Discs := fun w hw α hα ρ hρ => by
  obtain rfl := well_eq hw
  obtain rfl : ρ = discDensity α := funext hρ
  obtain ⟨-, -, -, H, -⟩ := fourthTargets
  obtain ⟨hc, h2⟩ := H α hα
  obtain ⟨c, h5, h6⟩ := Checks.pos_limsup_iff.1 h2
  refine ⟨c, h5, fun h₀ hh₀ => ?_⟩
  obtain ⟨h, h7, h8⟩ := (h6.and_eventually (Ioo_mem_nhdsGT hh₀)).exists
  refine ⟨h, h8.1, h8.2, ?_⟩
  have hh : 0 < h := h8.1
  have h1 := hc.mult (N := (h ^ 2)⁻¹) (by positivity)
  have e : (fun x => discDensity α x / h ^ 2) = mult (h ^ 2)⁻¹ (discDensity α) := by
    funext x; rw [mult, div_eq_inv_mul]
  have b : energyB (.periodic 6) (discDensity α) =
      2 * π * ∫ x in cell 2 6, discDensity α x ^ 2 := by
    rw [NextOrder.energyB_eq_bulkR hc, NextOrder.bulkR, tf_closed 2 (by norm_num)]
    have g : Real.Gamma (1 + (2 : ℕ) / 2 : ℝ) = 1 := by
      rw [show (1 + (2 : ℕ) / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [g, Real.one_rpow]
    have e3 (x : E 2) : discDensity α x ^ (1 + 2 / (2 : ℕ) : ℝ) = discDensity α x ^ 2 := by
      rw [show (1 + 2 / (2 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [e3]
    change _ * (∫ x in cell 2 6, discDensity α x ^ 2) = _
    push_cast; ring
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hh _), rest, semiT, (Tcell_eq le_rfl h1).1, ← e, b,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, NextOrder.expectedCoeff] at h7
  norm_num at h7
  linarith

/-! ## "Not `O` of anything smaller" -/

/-- If the limsup of the order `κ` is positive, then the error is not `O(e(h))` for any function
`e(h) = o(h^κ)`. -/
theorem not_bigO {g : Geom} {ρ : E d → ℝ} {κ : ℝ} (H : 0 < limsupOrder g ρ κ) {e : ℝ → ℝ}
    (he : e =o[𝓝[>] 0] fun h : ℝ => h ^ κ) : ¬ rest g ρ =O[𝓝[>] 0] e := fun h => by
  obtain ⟨c, hc, h1⟩ := Checks.pos_limsup_iff.1 H
  have h2 := (h.trans_isLittleO he).def (half_pos hc)
  obtain ⟨x, ⟨h3, h4⟩, h5 : 0 < x⟩ :=
    ((h1.and_eventually h2).and_eventually self_mem_nhdsWithin).exists
  have p := Real.rpow_pos_of_pos h5 κ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg p.le] at h4
  rw [le_div_iff₀ p] at h3
  have := le_abs_self (rest g ρ x)
  nlinarith

/-- For Gaussian densities the error after two terms is not `O(e(h))` for any function
`e(h) = o(h^{5/2})`. -/
theorem gauss_not_bigO {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {e : ℝ → ℝ}
    (he : e =o[𝓝[>] 0] fun h : ℝ => h ^ (5 / 2 : ℝ)) :
    ¬ rest .whole (gaussDensity d a) =O[𝓝[>] 0] e := not_bigO (fourthTargets.1 d hd a ha) he

/-! ## The infima are not over the empty set -/

/-- The energies of the densities in `GaussianDensities` and `GaussianElectrons`. -/
theorem isEnergy_nonempty (hd : 2 ≤ d) (ha : 0 < a) {N : ℝ} (hN : 0 < N) :
    {t | IsEnergy 1 1 (gaussN d a N) t}.Nonempty ∧
      {t | IsEnergy 2 (1 / 2) (electrons a N) t}.Nonempty := by
  constructor
  · rw [gaussN_eq (by omega) hN]
    exact (T_eq (by omega) le_rfl one_pos
      ((inClass_gauss hd ha).slow (by omega) hN).isH1Density).2
  · rw [electrons_eq hN]
    exact (T_eq (by norm_num) one_le_two (by norm_num) ((reg_gauss ha).scaled hN).isH1Density).2

/-- The energies per cell of all smooth positive periodic densities, among them those in
`ParallelRods`, `Discs` and `OneCoordinate`. -/
theorem isEnergyPerCell_nonempty (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) {ρ : E d → ℝ}
    (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x) (h3 : ∀ (k : Fin d → ℤ) x, ρ (x + lat Λ k) = ρ x) :
    {t | IsEnergyPerCell Λ ρ t}.Nonempty :=
  (Tcell_eq hd ⟨h1, h2, hΛ, h3⟩).2

end NextOrder.Fourth.Plain

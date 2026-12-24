module

public import NextOrder.OneTheorem.Plain.Links

/-!
# Proofs of the statements in `NextOrder/OneTheorem/Plain/Definitions.lean`

`mainWhole`, `better`, `alwaysOrbitals`, `members`, `gaussians`, `fishEye3`, `expansionWhole`,
`electrons`, `fishElectrons`.  They are derived from the theorems in
`NextOrder/OneTheorem/Results/Main.lean`, from the facts in `oneAuxiliary`, and for `T` of Gaussian
densities from Theorem G of Part III.  `mainPeriodic` is in `Periodic.lean`.

The proofs are those of the reviewer of `reviews/ONE-MEANING.md` (appendix, parts C, D and F).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet IsH1Density)
open scoped ContDiff Real ENNReal

namespace NextOrder.OneTheorem.Plain

variable {d : ℕ}

/-! ## Whole space -/

theorem pow_facts (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L) :
    (L ^ d) ^ (-(1 / d) : ℝ) = L⁻¹ ∧ (L ^ d) ^ (1 - 2 / d : ℝ) = L ^ (d - 2) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, show (d : ℝ) * -(1 / d) = -1 by field_simp,
      Real.rpow_neg_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_natCast, Nat.cast_sub hd]
    congr 1; field_simp; push_cast; ring

/-- All facts on the density `ρ(·/L)`. -/
theorem setup (hd : 2 ≤ d) {ρ : E d → ℝ} (h : NextOrder.OneTheorem.ClassD ρ) {n : ℕ} {L : ℝ}
    (hL : 0 < L) (hn : L ^ d * ∫ x, ρ x = n) :
    slow ρ (L ^ d) = (fun x => ρ (L⁻¹ • x)) ∧ InClass .whole (slow ρ (L ^ d)) ∧
    ∫⁻ x, ENNReal.ofReal (slow ρ (L ^ d) x) = n ∧ kineticDetE .whole (slow ρ (L ^ d)) ≠ ⊤ ∧
    kineticPureE (slow ρ (L ^ d)) ≠ ⊤ := by
  have hρ := h.inClass
  have hN : 0 < L ^ d := by positivity
  have h1 : ∫⁻ x, ENNReal.ofReal (slow ρ (L ^ d) x) = n := by
    rw [lintegral_slow (by omega) hρ.isH1Density.integrable (fun x => (hρ.pos x).le) hN, hn,
      ENNReal.ofReal_natCast]
  have h2 : kineticDetE .whole (slow ρ (L ^ d)) ≠ ⊤ :=
    ((theoremOne.2.1 d hd ρ h).1 _ hN ⟨n, h1⟩).2
  refine ⟨?_, hρ.slow (by omega) hN, h1, h2, ne_top_of_le_ne_top h2 (pureBetween d _).2⟩
  funext x; rw [slow, (pow_facts hd hL).1]

theorem mainWhole : MainWhole := fun d hd ρ h' => by
  have h := (classD_iff ρ).1 h'
  have hρ := h.inClass
  have hM := hρ.mass_pos
  refine ⟨hρ.isH1Density.integrable, hM, fun ε hε => ?_⟩
  obtain ⟨N₀, h0, h1⟩ := (eventually_detAtTop .whole ρ _).1
    ((theoremOne.2.1 d hd ρ h).2.1.def hε)
  refine ⟨⌈N₀ * ∫ x, ρ x⌉₊, fun n hn L hL e σ hσ => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := setup hd h hL e
  obtain rfl : σ = slow ρ (L ^ d) := by rw [a1]; exact funext hσ
  have hN : N₀ ≤ L ^ d := by
    have := (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).2 hn)
    rw [← e] at this
    exact le_of_mul_le_mul_right this hM
  have b := h1 _ hN ⟨n, a3⟩
  rw [(pow_facts hd hL).2, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at b
  obtain ⟨c1, c2⟩ := TS_eq a3 a4
  obtain ⟨c3, c4⟩ := TP_eq (fun x => (a2.pos x).le) a2.isH1Density.integrable a3 a5
  obtain ⟨c5, c6⟩ := TM_eq (by omega) a2.isH1Density
  obtain ⟨p1, p2⟩ := pureBetween d (slow ρ (L ^ d))
  refine ⟨⟨c2, c4, c6⟩, ?_, ?_, ?_⟩
  · rw [← c5, ← c3]; exact ENNReal.toReal_mono a5 p1
  · rw [← c3, ← c1]; exact ENNReal.toReal_mono a4 p2
  · rw [← c1, ← c5]; have := (abs_le.1 b).2
    change energyTDet .whole _ - energyT .whole _ ≤ _ at this
    linarith

theorem mixed_nonneg {ρ : E d → ℝ} {t : ℝ} (h : Mixed ρ t) : 0 ≤ t := by
  obtain ⟨c, u, D, h1, -, -, -, h5⟩ := h
  exact h5.nonneg fun i => mul_nonneg (h1 i).1
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem better : Better := fun d hd ρ h ε hε => by
  obtain ⟨-, hM, H⟩ := mainWhole d hd ρ h
  obtain ⟨n₀, h1⟩ := H (ε / 2) (half_pos hε)
  refine ⟨n₀, fun n hn L hL e => ?_⟩
  obtain ⟨⟨h2, -, -⟩, h3, h4, h5⟩ := h1 n hn L hL e _ fun _ => rfl
  have hp : 0 < ε / 2 * L ^ (d - 2) := by positivity
  obtain ⟨s, hs, h6⟩ := exists_lt_of_csInf_lt (s := {s | Slater n (fun x => ρ (L⁻¹ • x)) s}) h2
    (lt_add_of_pos_right (TS n _) hp)
  refine ⟨s, hs, fun t ht => ?_⟩
  have h7 : TM (fun x => ρ (L⁻¹ • x)) ≤ t := csInf_le ⟨0, fun _ => mixed_nonneg⟩ ht
  linarith

theorem alwaysOrbitals : AlwaysOrbitals := fun d hd ρ h' n hn => by
  have h := (classD_iff ρ).1 h'
  have hM := h.inClass.mass_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(n / ∫ x, ρ x) ^ (1 / d : ℝ), by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ (by positivity), Real.rpow_one, div_mul_cancel₀ _ hM.ne']
  · obtain ⟨a1, a2, a3, a4, -⟩ := setup hd h (L := (n / ∫ x, ρ x) ^ (1 / d : ℝ)) (n := n)
      (by positivity) (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
          inv_mul_cancel₀ (by positivity), Real.rpow_one, div_mul_cancel₀ _ hM.ne'])
    rw [a1] at a3 a4
    exact (TS_eq a3 a4).2

theorem members : Members := fun d hd => by
  obtain ⟨h1, -, -, h2, -⟩ := classDExamples d (by omega)
  have h3 : ∀ s : ℝ, (ClassD fun x : E d => (1 + ‖x‖ ^ 2) ^ (-s)) ↔ (d : ℝ) / 2 < s :=
    fun s => (classD_iff _).trans (h2 s)
  refine ⟨fun a ha => (classD_iff _).2 ?_, h3, ?_⟩
  · have := h1 a ha
    have e : (fun x : E d => Real.exp (-(a * ‖x‖ ^ 2))) = gaussDensity d a := by
      funext x; rw [gaussDensity, neg_mul]
    rwa [e]
  · have := (h3 d).2 (by have : (0 : ℝ) < d := by positivity
                         linarith)
    have e : (fun x : E d => ((1 + ‖x‖ ^ 2) ^ d)⁻¹) = fun x => (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) := by
      funext x; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rwa [e]

/-- Particle numbers `n → ∞`, for a statement about `detAtTop`. -/
theorem ev_nat (hd : 2 ≤ d) {ρ : E d → ℝ} (h : NextOrder.OneTheorem.ClassD ρ) {p : ℝ → Prop}
    (H : ∀ᶠ N in detAtTop .whole ρ, p N) : ∀ᶠ n : ℕ in atTop, p (n / ∫ x, ρ x) := by
  rw [(particleNumbers d (by omega) ρ h.inClass).1] at H
  exact H

theorem gaussians : Gaussians := fun d hd ε hε => by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by positivity
  have h : NextOrder.OneTheorem.ClassD (gaussDensity d π) :=
    (classDExamples d hd1).1 π Real.pi_pos
  have hρ := h.inClass
  have hm : ∫ x, gaussDensity d π x = 1 := Det.Plain.mass_pi hd1
  have h1 := gaussianAndPowerDet d hd |>.1 π Real.pi_pos
  set P := energyP .whole (gaussDensity d π) with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have h2 := ev_nat hd h (h1.def (div_pos hε (by positivity : 0 < P + 1)))
  obtain ⟨N₁, h3⟩ := (NextOrder.Fourth.Plain.gaussianDensities d hd π Real.pi_pos).2.1 ε hε
  obtain ⟨n₀, h4⟩ := eventually_atTop.1 h2
  refine ⟨max (max n₀ 1) ⌈N₁⌉₊, fun n hn σ hσ e he => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have eσ : σ = slow (gaussDensity d π) n := by
    rw [← NextOrder.Fourth.Plain.gaussN_eq hd1 hN]; exact funext hσ
  set L : ℝ := (n : ℝ) ^ (1 / d : ℝ) with hLdef
  have hL : 0 < L := by positivity
  have eL : L ^ d = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hd0.ne', Real.rpow_one]
  obtain ⟨-, a2, a3, a4, a5⟩ := setup hd h hL (n := n) (by rw [hm, mul_one, eL])
  rw [eL, ← eσ] at a2 a3 a4 a5
  obtain ⟨c1, c2⟩ := TS_eq a3 a4
  obtain ⟨c3, c4⟩ := TP_eq (fun x => (a2.pos x).le) a2.isH1Density.integrable a3 a5
  have c5 : energyT .whole σ = NextOrder.Fourth.Plain.T 1 1 σ :=
    NextOrder.Fourth.Plain.T_one hd1 a2.isH1Density
  obtain ⟨p1, p2⟩ := pureBetween d σ
  have q1 : energyT .whole σ ≤ energyTPure σ := ENNReal.toReal_mono a5 p1
  have q2 : energyTPure σ ≤ energyTDet .whole σ := ENNReal.toReal_mono a4 p2
  -- the value
  have hs : 0 ≤ (n : ℝ) ^ (1 - 2 / d : ℝ) := by positivity
  have u1 := h4 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  rw [hm, div_one] at u1
  obtain ⟨-, b1, b2⟩ := scaling_whole hd1 (gaussDensity d π) hN
  change ‖energyTDet .whole (slow (gaussDensity d π) n) - energyB .whole (slow (gaussDensity d π) n)
    - expectedCoeff d * energyP .whole (slow (gaussDensity d π) n)‖ ≤
      _ * ‖energyP .whole (slow (gaussDensity d π) n)‖ at u1
  rw [b1, b2, NextOrder.Fourth.Plain.bulk_gauss hd Real.pi_pos, mul_left_comm (expectedCoeff d),
    NextOrder.Fourth.Plain.grad_gauss hd Real.pi_pos, div_self Real.pi_ne_zero, Real.one_rpow,
    ← eσ, ← hP, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hs hP0)] at u1
  have u2 : |energyTDet .whole σ - e| ≤ ε * (n : ℝ) ^ (1 - 2 / d : ℝ) := by
    have k1 : ε / (P + 1) * ((n : ℝ) ^ (1 - 2 / d : ℝ) * P) ≤ ε * (n : ℝ) ^ (1 - 2 / d : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le hs]
    refine le_trans (le_of_eq ?_) (u1.trans k1)
    rw [he]; congr 1; ring
  have u3 := h3 n (mem_univ _)
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn))
  rw [NextOrder.Fourth.Plain.errG, NextOrder.Fourth.Plain.gaussN_eq hd1 hN, ← eσ, ← c5,
    div_self Real.pi_ne_zero, Real.one_rpow] at u3
  have u4 : |energyT .whole σ - e| ≤ ε * (n : ℝ) ^ (1 - 2 / d : ℝ) := by
    refine le_trans (le_of_eq ?_) u3
    rw [he]; congr 1; ring
  refine ⟨?_, c2, by rwa [← c1], ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (a2.pos x).le)
      a2.isH1Density.integrable.aestronglyMeasurable, a3]; simp
  · rw [← c3, abs_le]
    rw [abs_le] at u2 u4
    constructor <;> linarith

theorem c_three :
    4 * π * (3 : ℕ) / ((3 : ℕ) + 2) * Real.Gamma (1 + (3 : ℕ) / 2) ^ (2 / (3 : ℕ) : ℝ) =
      3 / 5 * (6 * π ^ 2) ^ (2 / 3 : ℝ) := by
  have hp := Real.pi_pos
  have g : Real.Gamma (1 + (3 : ℕ) / 2) = 3 / 4 * √π := by
    rw [show (1 + ((3 : ℕ) : ℝ) / 2) = (1 / 2 + 1) + 1 by push_cast; norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have e1 : (6 * π ^ 2) = (4 * π) ^ (3 / 2 : ℝ) * (3 / 4 * √π) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have := Real.mul_self_sqrt hp.le
    linear_combination (-(6 * π)) * this
  have e2 : (6 * π ^ 2) ^ (2 / 3 : ℝ) = 4 * π * (3 / 4 * √π) ^ (2 / 3 : ℝ) := by
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [g, e2, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  ring

theorem mass_three : ∫ x : E 3, powerDensity 3 3 x = π ^ 2 / 4 := by
  have h := Atomic.powerAtomicNat.1
  have e : Atomic.powerThree = fun x : E 3 => 4 / π ^ 2 * powerDensity 3 3 x := by
    funext x; rfl
  rw [e, integral_const_mul] at h
  have := Real.pi_pos
  field_simp at h ⊢
  linarith

/-- The quotient of the project is `quot3`. -/
theorem ratio_eq {n : ℕ} (hn : 1 ≤ n) :
    ratioDet .whole (powerDensity 3 3) (n / ∫ x : E 3, powerDensity 3 3 x) = quot3 n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have h : NextOrder.OneTheorem.ClassD (powerDensity 3 3) :=
    ((classDExamples 3 (by norm_num)).2.2.2.1 3).2 (by norm_num)
  set L : ℝ := (4 * n / π ^ 2) ^ (1 / 3 : ℝ) with hLdef
  have hL : 0 < L := by positivity
  have eL : L ^ 3 = n / ∫ x : E 3, powerDensity 3 3 x := by
    rw [mass_three, hLdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp
  obtain ⟨a1, a2, a3, a4, -⟩ := setup (by norm_num) h hL (n := n) (by
    rw [eL, div_mul_cancel₀ _ (by rw [mass_three]; positivity)])
  have eσ : slow (powerDensity 3 3) (L ^ 3) =
      fun x : E 3 => ((1 + ‖x‖ ^ 2 / L ^ 2) ^ 3)⁻¹ := by
    rw [a1]; funext x
    rw [powerDensity, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, inv_pow, inv_mul_eq_div]
  rw [← eL, ratioDet]
  change (energyTDet .whole _ - energyB .whole _) / energyP .whole _ = _
  rw [(TS_eq a3 a4).1, energyB_eq_bulkR a2, energyP_eq_gradR a2, bulkR, gradR,
    NextOrder.Fourth.Plain.tf_closed 3 (by norm_num), eσ, c_three]
  simp only [Geom.cell, Measure.restrict_univ]
  rw [quot3, ← hLdef]
  norm_num

theorem fishEye3 : FishEye3 := by
  have h : NextOrder.OneTheorem.ClassD (powerDensity 3 3) :=
    ((classDExamples 3 (by norm_num)).2.2.2.1 3).2 (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      ratioDet .whole (powerDensity 3 3) (n / ∫ x : E 3, powerDensity 3 3 x) = quot3 n :=
    (eventually_ge_atTop 1).mono fun n => ratio_eq
  constructor
  · obtain ⟨C, hC⟩ := (limitPointsWholeDet 3 (by norm_num) _ h).1
    refine ⟨C, ?_⟩
    filter_upwards [ev_nat (by norm_num) h hC, hev] with n h1 h2
    rwa [← h2]
  · intro l
    have h1 := (fishEyeDet 3 (by norm_num)).1
    have h2 : l ∈ LimitPointsDet .whole (powerDensity 3 3) ↔ MapClusterPt l atTop quot3 := by
      change MapClusterPt l (detAtTop .whole (powerDensity 3 3)) _ ↔ _
      rw [(particleNumbers 3 (by norm_num) _ h.inClass).1, MapClusterPt, Filter.map_map]
      exact iff_of_eq (congrArg (ClusterPt l) (Filter.map_congr hev))
    have h3 : l ∈ LimitPointsDet .whole (powerDensity 3 3) ↔ 7 / 135 ≤ l ∧ l ≤ 31 / 135 := by
      have : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [this] at h1
      rw [h1, mem_Icc, expectedCoeff, qCoeff]
      norm_num
    rw [← h3, h2]
    constructor
    · rintro ⟨v, hv, h4⟩
      exact h4.mapClusterPt.of_comp hv.tendsto_atTop
    · intro h4
      exact MapClusterPt.tendsto_subseq h4

/-! ## The expansion with the closed orbits -/

theorem expansionWhole : ExpansionWhole := fun d hd ρ h' W hW Φ hΦ μ hμ => by
  subst hW
  have h := (classD_iff ρ).1 h'
  have hρ := h.inClass
  have hM := hρ.mass_pos
  have hR : Plain.Regular ρ := Plain.regular_iff.2 hρ
  refine ⟨fun t ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨V, h1, h2, -⟩ := ((Plain.expansion d hd).1 ρ hR Φ hΦ μ hμ).1 t ht
    exact ⟨V, h1, h2⟩
  obtain rfl := Plain.eq_flow hd hρ hΦ
  obtain ⟨-, e1, -⟩ := theoremOne.2.2 d hd .whole ρ h
  obtain ⟨-, e2, -⟩ := pureStates d hd ρ h
  have e3 := (theoremOne.2.2 d hd .whole ρ h).1
  obtain ⟨N₁, h01, h1⟩ := (eventually_detAtTop .whole ρ _).1 (e1.def hε)
  obtain ⟨N₂, h02, h2⟩ := (eventually_detAtTop .whole ρ _).1 (e2.def hε)
  obtain ⟨N₃, h3⟩ := eventually_atTop.1 (e3.def hε)
  refine ⟨⌈max N₁ (max N₂ N₃) * ∫ x, ρ x⌉₊, fun n hn L hL e V hV hmax E hE => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := setup hd h hL e
  have hN : max N₁ (max N₂ N₃) ≤ L ^ d := by
    have := (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).2 hn)
    rw [← e] at this
    exact le_of_mul_le_mul_right this hM
  have b1 := h1 _ ((le_max_left _ _).trans hN) ⟨n, a3⟩
  have b2 := h2 _ (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ⟨n, a3⟩
  have b3 := h3 _ (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hV' : IsTrial .whole (NextOrder.potential ρ) V := ⟨trivial, hV⟩
  have k1 : Plain.J univ (Plain.potential ρ) (flow (Plain.potential ρ)) μ L⁻¹ V =
      mh .whole (NextOrder.potential ρ) L⁻¹ :=
    (Plain.J_eq_mh (g := .whole) hd hρ hμ (inv_pos.2 hL) hV').2 (by
      rw [← Plain.trial_whole]; exact hmax)
  have k2 : energyB .whole (slow ρ (L ^ d)) = L ^ d * Plain.B univ ρ := by
    rw [(scaling_whole (by omega) ρ (by positivity)).2.1, Plain.energyB_eq hρ]; rfl
  have k3 : energyP .whole ρ = Plain.P univ ρ := Plain.energyP_eq hρ
  have k4 : E = energyB .whole (slow ρ (L ^ d)) + L ^ (d - 2) *
      (expectedCoeff d * energyP .whole ρ + mh .whole (NextOrder.potential ρ) L⁻¹) := by
    rw [hE, k1, k2, k3]; rfl
  have hp : 0 ≤ L ^ (d - 2) := by positivity
  simp only [slowGeom, Geom.dilate, (pow_facts hd hL).1, (pow_facts hd hL).2, Real.norm_eq_abs,
    abs_of_nonneg hp] at b1 b2 b3
  rw [← k4] at b1 b2 b3
  rw [← a1, ← (TS_eq a3 a4).1, ← (TM_eq (by omega) a2.isH1Density).1,
    ← (TP_eq (fun x => (a2.pos x).le) a2.isH1Density.integrable a3 a5).1]
  exact ⟨b1, b2, b3⟩

/-! ## Electrons with spin -/

theorem spin_iff {n : ℕ} {ρ : E 3 → ℝ} {s : ℝ} :
    SpinSlater n ρ s ↔ Det.Plain.IsDetEnergy 2 (1 / 2) n ρ s := by
  constructor
  · rintro ⟨u, D, h1, h2, h3, h4, h5⟩
    refine ⟨u, D, h1, ?_, h3, ?_, ?_⟩
    · simpa only [NextOrder.Fourth.Plain.inner_sum] using h2
    · simpa only [NextOrder.Fourth.Plain.norm_sum] using h4
    · simpa only [NextOrder.Fourth.Plain.norm_sum] using h5
  · rintro ⟨u, D, h1, h2, h3, h4, h5⟩
    refine ⟨u, D, h1, ?_, h3, ?_, ?_⟩
    · simpa only [NextOrder.Fourth.Plain.inner_sum] using h2
    · simpa only [NextOrder.Fourth.Plain.norm_sum] using h4
    · simpa only [NextOrder.Fourth.Plain.norm_sum] using h5

theorem TKS_eq {n : ℕ} {ρ : E 3 → ℝ} (hn : ∫⁻ x, ENNReal.ofReal (ρ x) = n)
    (hf : Fourth.Atomic.TSInf ρ ≠ ⊤) :
    Fourth.Atomic.TS ρ = TKS n ρ ∧ {s | SpinSlater n ρ s}.Nonempty := by
  have key : ∀ m t, Det.Plain.IsDetEnergy 2 (1 / 2) m ρ t → m = n := fun m t ht => by
    obtain ⟨u, hu, -⟩ := Det.Plain.link.1 ht
    exact_mod_cast (NextOrder.Fourth.Det.spin_count hu).symm.trans hn
  have e : {t | ∃ m, Det.Plain.IsDetEnergy 2 (1 / 2) m ρ t} = {s | SpinSlater n ρ s} := by
    ext t
    constructor
    · rintro ⟨m, hm⟩; obtain rfl := key m t hm; exact spin_iff.2 hm
    · intro h; exact ⟨n, spin_iff.1 h⟩
  refine ⟨by rw [← Det.Plain.TD_two, Det.Plain.TD, e, TKS], ?_⟩
  rw [← e]
  by_contra hc
  refine hf (iInf_eq_top.2 fun m => iInf₂_eq_top.2 fun u hu => ?_)
  by_contra h8
  rw [← Finset.mul_sum] at h8
  have h9 : ∑ i, dirichlet (u i) ≠ ⊤ := fun h => h8 (by rw [h]; exact ENNReal.mul_top (by simp))
  exact hc ⟨_, m, Det.Plain.link.2 ⟨u, hu, h9, rfl⟩⟩

theorem spin_setup {ρ : E 3 → ℝ} (h : NextOrder.OneTheorem.ClassD ρ) {n : ℕ} {L : ℝ} (hL : 0 < L)
    (e : L ^ 3 * ∫ x, ρ x = n) : Fourth.Atomic.scaled ρ (L ^ 3) = (fun x => ρ (L⁻¹ • x)) ∧
    ((L : ℝ) ^ 3) ^ (1 / 3 : ℝ) = L ∧ ∫ x, Fourth.Atomic.scaled ρ (L ^ 3) x = n ∧
    ∫⁻ x, ENNReal.ofReal (Fourth.Atomic.scaled ρ (L ^ 3) x) = n ∧
    Fourth.Atomic.TSInf (Fourth.Atomic.scaled ρ (L ^ 3)) ≠ ⊤ := by
  have p : ((L : ℝ) ^ 3) ^ (1 / 3 : ℝ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  have a1 : Fourth.Atomic.scaled ρ (L ^ 3) = fun x => ρ (L⁻¹ • x) := by
    funext x; rw [Fourth.Atomic.scaled, p]
  obtain ⟨b1, b2, b3, -, -⟩ := setup (d := 3) (by norm_num) h hL e
  have a2 : ∫⁻ x, ENNReal.ofReal (Fourth.Atomic.scaled ρ (L ^ 3) x) = n := by
    rw [a1, ← b1]; exact b3
  have a3 : ∫ x, Fourth.Atomic.scaled ρ (L ^ 3) x = n := by
    have hi := b2.isH1Density.integrable
    have hp := b2.pos
    rw [b1] at hi hp
    rw [a1] at a2 ⊢
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hp x).le) hi.aestronglyMeasurable,
      a2]
    simp
  exact ⟨a1, p, a3, a2, ((Atomic.expansionAtomicDet ρ h).1.2.1 _ (by positivity) ⟨n, a3⟩).2⟩

theorem electrons : Electrons := fun ρ h' W hW Φ hΦ μ hμ ε hε => by
  have h := (classD_iff ρ).1 h'
  have hM := h.inClass.mass_pos
  have hh : NextOrder.OneTheorem.ClassD (mult (1 / 2) ρ) := h.mult (by norm_num)
  have hW' : W = NextOrder.potential (mult (1 / 2) ρ) := hW
  subst hW
  obtain rfl := Plain.eq_flow (by norm_num) hh.inClass hΦ
  have H := (Atomic.expansionAtomicDet ρ h).2.def hε
  rw [Atomic.natAtTop, eventually_inf_principal, eventually_atTop] at H
  obtain ⟨N₀, H⟩ := H
  refine ⟨⌈N₀ * ∫ x, ρ x⌉₊, fun n hn L hL e => ?_⟩
  obtain ⟨a1, p, a3, a2, hf⟩ := spin_setup h hL e
  obtain ⟨c1, c2⟩ := TKS_eq a2 hf
  rw [a1] at c1 c2
  refine ⟨c2, fun V hV hmax => ?_⟩
  have hN : N₀ ≤ L ^ 3 := by
    have := (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).2 hn)
    rw [← e] at this
    exact le_of_mul_le_mul_right this hM
  have b := H _ hN ⟨n, a3⟩
  have q : ((L : ℝ) ^ 3) ^ (-(1 / 3) : ℝ) = L⁻¹ := by rw [Real.rpow_neg (by positivity), p]
  rw [p, q, a1, c1, Real.norm_eq_abs, Real.norm_of_nonneg hL.le] at b
  have hV' : IsTrial .whole (NextOrder.potential (mult (1 / 2) ρ)) V := ⟨trivial, hV⟩
  have k1 := (Plain.J_eq_mh (g := .whole) (by norm_num) hh.inClass hμ (inv_pos.2 hL) hV').2 (by
      rw [← Plain.trial_whole]; exact hmax)
  have k2 : mh .whole (NextOrder.potential (mult (1 / 2) ρ)) L⁻¹ = _ := k1.symm
  rw [k2] at b
  refine le_trans (le_of_eq ?_) b
  congr 1
  rw [sub_sub]
  rfl

theorem fishElectrons : FishElectrons := by
  obtain ⟨m1, ⟨C, hC⟩, h2, -⟩ := Atomic.powerAtomicNat
  have eρ : Atomic.powerThree = fun x : E 3 => 4 / π ^ 2 * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
    funext x
    rw [Atomic.powerThree, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h : NextOrder.OneTheorem.ClassD Atomic.powerThree := by
    have h1 := ((classDExamples 3 (by norm_num)).2.2.2.1 3).2 (by norm_num)
    exact h1.mult (c := 4 / π ^ 2) (by have := Real.pi_pos; positivity)
  have key : ∀ n : ℕ, 1 ≤ n → Atomic.coefficientDet Atomic.powerThree n = coeffE n := fun n hn => by
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    have eL : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
    obtain ⟨a1, p, a3, a2, hf⟩ := spin_setup h (L := (n : ℝ) ^ (1 / 3 : ℝ)) (n := n) (by positivity)
      (by rw [m1, mul_one, eL])
    have c1 := (TKS_eq a2 hf).1
    rw [a1] at c1
    rw [eL] at a1
    rw [Atomic.coefficientDet, a1, c1, coeffE, ← eρ]
    rfl
  have hev : (fun n : ℕ => Atomic.coefficientDet Atomic.powerThree n) =ᶠ[atTop] coeffE :=
    (eventually_ge_atTop 1).mono fun n => key n
  constructor
  · refine ⟨C, ?_⟩
    filter_upwards [hC, hev] with n h3 h4
    rwa [← h4]
  · intro l
    have h3 : MapClusterPt l atTop coeffE ↔ 7 / 1080 ≤ l ∧ l ≤ 31 / 1080 := by
      have h4 := Set.ext_iff.1 h2 l
      rw [mem_Icc, show (7 / 15 * (1 / 72) : ℝ) = 7 / 1080 by norm_num,
        show (31 / 15 * (1 / 72) : ℝ) = 31 / 1080 by norm_num] at h4
      rw [← h4]
      exact iff_of_eq (congrArg (ClusterPt l) (Filter.map_congr hev)).symm
    rw [← h3]
    exact ⟨fun ⟨v, hv, h4⟩ => h4.mapClusterPt.of_comp hv.tendsto_atTop, MapClusterPt.tendsto_subseq⟩

end NextOrder.OneTheorem.Plain

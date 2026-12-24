module

public import NextOrder.Det.Plain.Definitions
public import NextOrder.Det.Fourth
public import NextOrder.Fourth.Plain.Theorems

/-!
# Proofs of the statements in `NextOrder/Det/Plain/Definitions.lean`

Each statement of that file is derived from `detWholeTargets` and `fourthDetTargets`.

* `detFinite`, `detPowerFails`, `detGaussian`, `detElectrons`: the four results;
* `TD_eq`, `TD_one`, `TD_two`: the lowest energies are those of the project (`energyTDet`,
  `Atomic.TS`), for every function `ρ`.

The proofs were written by the reviewer of the statements (`reviews/DET-LINKS.md`, appendix).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Real

namespace NextOrder.Det.Plain

open NextOrder.Fourth NextOrder.Fourth.Plain
open Kinetic (Pos OneBody dirichlet IsH1Density)
open NextOrder.Plain (dirichlet_eq_ofReal toReal_eq_sInf)

variable {d : ℕ}

/-- The same energies in the language of the project. -/
theorem link {q : ℕ} {κ : ℝ} {n : ℕ} {ρ : E d → ℝ} {t : ℝ} : IsDetEnergy q κ n ρ t ↔
    ∃ u : Fin n → OneBody d q, (Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) ∧
      ∑ i, dirichlet (u i) ≠ ⊤ ∧ t = κ * (∑ i, dirichlet (u i)).toReal := by
  have hnn (G : Fin d → E d → EuclideanSpace ℂ (Fin q)) : 0 ≤ ∑ k, ∫ x, ‖G k x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  constructor
  · rintro ⟨ψ, D, hψ, ho, hD, hdens, rfl⟩
    simp only [norm_sum] at hdens
    simp only [inner_sum] at ho
    let u : Fin n → OneBody d q := fun i => (hψ i).toLp
    have hu : ∀ i, (u i : E d → _) =ᵐ[volume] ψ i := fun i => (hψ i).coeFn_toLp
    have e (i : Fin n) : dirichlet (u i) = ENNReal.ofReal (∑ k, ∫ x, ‖D i k x‖ ^ 2) := by
      rw [Kinetic.dirichlet_congr (hu i)]
      exact dirichlet_eq_ofReal ((weakGrad_iff (hψ i)).2 (hD i))
    refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      rw [L2.inner_def, ← ho i j]
      refine integral_congr_ae ?_
      filter_upwards [hu i, hu j] with x h1 h2
      rw [h1, h2]
    · filter_upwards [hdens, ae_all_iff.2 hu] with x hx h1
      simpa only [h1] using hx
    · simp only [e]; exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
    · simp only [e, norm_sum]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnn _)]
  · rintro ⟨u, ⟨ho, hdens⟩, hf, rfl⟩
    have hG (i : Fin n) : ∃ G, Kinetic.IsWeakGradient (u i : E d → _) G :=
      Kinetic.dirichlet_lt_top_iff.1 (ENNReal.sum_ne_top.1 hf i (Finset.mem_univ i)).lt_top
    choose G hG using hG
    refine ⟨fun i => u i, G, fun i => Lp.memLp _, fun i j => ?_,
      fun i => (weakGrad_iff (Lp.memLp _)).1 (hG i), ?_, ?_⟩
    · simp only [inner_sum]
      rw [← L2.inner_def, orthonormal_iff_ite.1 ho i j]
    · simpa only [norm_sum] using hdens
    · simp only [norm_sum, fun i => dirichlet_eq_ofReal (hG i)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnn _)]

/-- `TD` is the infimum of the project, for every function `ρ` (also if there is no determinant). -/
theorem TD_eq {q : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (ρ : E d → ℝ) : TD q κ ρ = κ *
    (⨅ (n : ℕ) (u : Fin n → OneBody d q)
      (_ : Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x), ∑ i, dirichlet (u i)).toReal := by
  set I := ⨅ (n : ℕ) (u : Fin n → OneBody d q)
      (_ : Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x), ∑ i, dirichlet (u i) with hI
  have key : I.toReal = TD q 1 ρ := by
    by_cases h : I = ⊤
    · have : {t | ∃ n, IsDetEnergy q 1 n ρ t} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ⟨n, ht⟩ => ?_
        obtain ⟨u, hu, hf, -⟩ := link.1 ht
        exact hf (top_le_iff.1 (h ▸ iInf_le_of_le n (iInf₂_le u hu)))
      rw [h, TD, this, Real.sInf_empty]; rfl
    · refine (toReal_eq_sInf (fun t ht => ?_) fun ε hε => ?_).1
      · obtain ⟨n, ht⟩ := ht
        obtain ⟨u, hu, hf, rfl⟩ := link.1 ht
        rw [one_mul]; exact ENNReal.toReal_mono hf (iInf_le_of_le n (iInf₂_le u hu))
      · have h1 : I < I + ENNReal.ofReal ε := ENNReal.lt_add_right h (by simpa using hε)
        nth_rw 1 [hI] at h1
        simp only [iInf_lt_iff] at h1
        obtain ⟨n, u, hu, h2⟩ := h1
        refine ⟨_, ⟨n, link.2 ⟨u, hu, h2.ne_top, rfl⟩⟩, ?_⟩
        have h3 := (ENNReal.toReal_lt_toReal h2.ne_top (by finiteness)).2 h2
        rwa [ENNReal.toReal_add h (by finiteness), ENNReal.toReal_ofReal hε.le, ← one_mul
          (∑ i, dirichlet (u i)).toReal] at h3
  rw [key, TD, TD, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hκ]
  congr 1
  ext t
  simp only [mem_smul_set, mem_ofPred_eq, IsDetEnergy, smul_eq_mul]
  constructor
  · rintro ⟨n, ψ, D, h1, h2, h3, h4, rfl⟩
    exact ⟨_, ⟨n, ψ, D, h1, h2, h3, h4, rfl⟩, by rw [one_mul]⟩
  · rintro ⟨-, ⟨n, ψ, D, h1, h2, h3, h4, rfl⟩, rfl⟩
    exact ⟨n, ψ, D, h1, h2, h3, h4, by rw [one_mul]⟩

theorem TD_one (ρ : E d → ℝ) : TD 1 1 ρ = energyTDet .whole ρ := by
  rw [TD_eq zero_le_one, one_mul]; rfl

theorem TD_two (ρ : E 3 → ℝ) : TD 2 (1 / 2) ρ = NextOrder.Fourth.Atomic.TS ρ := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  rw [TD_eq (by norm_num), NextOrder.Fourth.Atomic.TS, NextOrder.Fourth.Atomic.TSInf]
  simp only [← Finset.mul_sum, ← ENNReal.mul_iInf_of_ne h2 (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤),
    NextOrder.Fourth.Atomic.IsSpinDeterminant]
  rw [ENNReal.toReal_mul]; norm_num

/-! ## The proofs, from `detWholeTargets` and `fourthDetTargets` -/

/-- **When there are determinants of finite energy.** -/
theorem detFinite : DetFinite := fun d hd ρ => by
  obtain ⟨H1, H2, -⟩ := detWholeTargets
  have h1 (n : ℕ) (t : ℝ) (h : IsDetEnergy 1 1 n ρ t) : IsH1Density ρ ∧ 0 ≤ t ∧
      ∫⁻ x, ENNReal.ofReal (ρ x) = n := by
    obtain ⟨u, hu, hf, rfl⟩ := link.1 h
    have hu' : IsDeterminant u ρ := hu
    refine ⟨((H2 d hd ρ).1.1 (ne_top_of_le_ne_top hf (iInf_le_of_le n (iInf₂_le u hu)))).1,
      by rw [one_mul]; exact ENNReal.toReal_nonneg, hu'.mass.2.2⟩
  refine ⟨⟨fun ⟨n, t, h⟩ => ?_, fun ⟨h0, ⟨h2, G, hG⟩, hn⟩ => ?_⟩, fun n t h => ?_,
    fun n G h0 h2 hG hn => ?_⟩
  · obtain ⟨⟨h2, G, hG⟩, -, h4⟩ := h1 n t h
    exact ⟨h2, ⟨hG.memLp, G, (weakGrad_iff hG.memLp).1 hG⟩, n, h4⟩
  · have hf := (H2 d hd ρ).1.2 ⟨⟨h0, G, (weakGrad_iff h2).2 hG⟩, hn⟩
    by_contra hc
    refine hf (iInf_eq_top.2 fun n => iInf₂_eq_top.2 fun u hu => ?_)
    by_contra h3
    exact hc ⟨n, _, link.2 ⟨u, hu, h3, rfl⟩⟩
  · obtain ⟨h2, h3, h4⟩ := h1 n t h
    refine ⟨h3, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae h2.nonneg h2.integrable.aestronglyMeasurable, h4]
    simp
  · have hW := (weakGrad_iff h2).2 hG
    have h3 : IsH1Density ρ := ⟨h0, G, hW⟩
    have h4 : ∫⁻ x, ENNReal.ofReal (ρ x) = n := by
      rw [← ofReal_integral_eq_lintegral_ofReal h3.integrable h0, hn, ENNReal.ofReal_natCast]
    have h5 := H1 d hd ρ n h3.aemeasurable h0 h4
    have e : gradE .whole ρ = ENNReal.ofReal (∑ k, ∫ x, G k x ^ 2) := by
      refine (dirichlet_eq_ofReal hW).trans ?_
      simp only [Real.norm_eq_abs, sq_abs]
    rw [e, ← ENNReal.ofReal_mul (by positivity)] at h5
    rw [TD_one]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _)) h5

theorem powN_eq (hd : 1 ≤ d) {N : ℝ} (hN : 0 < N) : powN d N = slow (powerDensity d d) N := by
  funext x
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [powN, slow, powerDensity, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul hN.le,
    show (-(1 / d) * (2 : ℕ) : ℝ) = -(2 / d) by push_cast; ring, Real.rpow_neg hN.le]
  congr 2; field_simp

/-- **The second term fails for determinants.** -/
theorem detPowerFails : DetPowerFails := fun d hd => by
  obtain ⟨-, H2, -, -, H5, -, H7⟩ := detWholeTargets
  obtain ⟨hρ, -, h1⟩ := (H7 d hd).1
  have hd1 : 1 ≤ d := by omega
  have e1 : powN d 1 = powerDensity d d := by
    rw [powN_eq hd1 one_pos]; funext x; simp [slow]
  have hM : 0 < ∫ x, powN d 1 x := by rw [e1]; exact hρ.mass_pos
  refine ⟨hM, ?_⟩
  obtain ⟨c, hc, h2⟩ := (H5 d hd _ hρ).1.2 h1
  refine ⟨c - expectedCoeff d, sub_pos.2 hc, fun n₀ => ?_⟩
  obtain ⟨n, h3, h4⟩ := (h2.and_eventually (eventually_ge_atTop (max 1 n₀))).exists
  refine ⟨n, (le_max_right _ _).trans h4, fun N hN => ?_⟩
  have hn : 1 ≤ n := (le_max_left _ _).trans h4
  have hN0 : 0 < N := hN ▸ div_pos (by exact_mod_cast hn) hM
  rw [powN_eq hd1 hN0]
  rw [e1] at hN
  rw [← hN] at h3
  have hs : InClass .whole (slow (powerDensity d d) N) := hρ.slow hd1 hN0
  obtain ⟨v, hv⟩ := (particleNumbers d hd1 _ hρ).2 n hn
  rw [← hN] at hv
  have hf := ((H2 d hd1 _).1).2 ⟨hs.isH1Density, n, hv.mass.2.2⟩
  have hu (m : ℕ) (u : Fin m → OneBody d 1) (hu : IsDeterminant u (slow (powerDensity d d) N)) :
      m = n := by exact_mod_cast hu.mass.2.2.symm.trans hv.mass.2.2
  constructor
  · by_contra hc'
    refine hf (iInf_eq_top.2 fun m => iInf₂_eq_top.2 fun u hu' => ?_)
    obtain rfl := hu m u hu'
    by_contra h5
    exact hc' ⟨_, link.2 ⟨u, hu', h5, rfl⟩⟩
  · intro m t ht
    obtain ⟨u, hu', hf', rfl⟩ := link.1 ht
    obtain rfl := hu m u hu'
    refine ⟨rfl, ?_⟩
    have h5 := (h3 u hu').le
    rw [ENNReal.ofReal_le_iff_le_toReal hf', NextOrder.energyB_eq_bulkR hs,
      NextOrder.energyP_eq_gradR hs, NextOrder.bulkR, NextOrder.gradR, tf_closed d hd1] at h5
    simp only [Geom.cell, Measure.restrict_univ] at h5
    rw [one_mul]
    convert h5 using 2
    rw [expectedCoeff]; ring

theorem mass_pi (_hd : 1 ≤ d) : ∫ x : E d, gaussDensity d π x = 1 := by
  simp only [gaussDensity]
  rw [int_gauss d Real.pi_pos, div_self Real.pi_ne_zero, Real.one_rpow]

/-- **Theorem G for determinants.** -/
theorem detGaussian : DetGaussian := fun d hd => by
  obtain ⟨-, H2, -⟩ := fourthDetTargets
  obtain ⟨⟨c, hc, h1⟩, h2⟩ := H2 d hd π Real.pi_pos
  have hd1 : 1 ≤ d := by omega
  have hρ := NextOrder.inClass_gauss hd Real.pi_pos
  simp only [mass_pi hd1, div_one] at h1 h2
  have ex (n : ℕ) (hn : 1 ≤ n) : ∃ t, IsDetEnergy 1 1 n (gaussN d π n) t := by
    obtain ⟨u, hu, hf⟩ := h2 n hn
    rw [gaussN_eq hd1 (by exact_mod_cast hn)]
    exact ⟨_, link.2 ⟨u, hu, hf, rfl⟩⟩
  have L : Large ints (errS d) (1 - 5 / (2 * d)) := by
    refine ⟨c, hc, fun N₀ => ?_⟩
    obtain ⟨n, h3, h4⟩ := (h1.and_eventually (eventually_ge_atTop (max 1 ⌈N₀⌉₊))).exists
    have hn : 1 ≤ n := (le_max_left _ _).trans h4
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨n, ⟨n, rfl⟩, (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h4), ?_⟩
    -- every energy of a determinant is above the bound
    have h5 : energyB .whole (slow (gaussDensity d π) n) +
        expectedCoeff d * energyP .whole (slow (gaussDensity d π) n) +
          c * (n : ℝ) ^ (1 - 5 / (2 * d) : ℝ) ≤ TD 1 1 (gaussN d π n) := by
      refine le_csInf ?_ ?_
      · obtain ⟨t, ht⟩ := ex n hn; exact ⟨t, n, ht⟩
      · rintro t ⟨m, ht⟩
        rw [gaussN_eq hd1 hN] at ht
        obtain ⟨u, hu, hf, rfl⟩ := link.1 ht
        obtain ⟨v, hv, -⟩ := h2 n hn
        obtain rfl : m = n := by
          exact_mod_cast (IsDeterminant.mass hu).2.2.symm.trans (IsDeterminant.mass hv).2.2
        have h6 := (h3 _ rfl u hu).le
        rwa [ENNReal.ofReal_le_iff_le_toReal hf, ← one_mul (∑ i, dirichlet (u i)).toReal] at h6
    obtain ⟨-, b1, b2⟩ := scaling_whole hd1 (gaussDensity d π) hN
    rw [b1, b2, NextOrder.Fourth.Plain.bulk_gauss hd Real.pi_pos, mul_left_comm (expectedCoeff d),
      grad_gauss hd Real.pi_pos, div_self Real.pi_ne_zero, Real.one_rpow] at h5
    rw [errS]
    linarith
  exact ⟨ex, L, fun C => not_small (exp_lt hd) L C⟩

/-- **Theorem G for determinants of `N` electrons.** -/
theorem detElectrons : DetElectrons := fun a ha => by
  obtain ⟨-, -, H, -⟩ := fourthDetTargets
  obtain ⟨h1, h2, -⟩ := H a ha
  obtain ⟨c, hc, h5⟩ := Checks.pos_limsup_iff.1 h2
  have L : Large ints (errAS a) (1 / 6) := by
    refine ⟨c, hc, fun N₀ => ?_⟩
    obtain ⟨n, h6, h7⟩ := (h5.and_eventually (eventually_ge_atTop (max 1 ⌈N₀⌉₊))).exists
    have hn : 0 < (n : ℝ) := by
      have : 1 ≤ n := (le_max_left _ _).trans h7
      exact_mod_cast this
    refine ⟨n, ⟨n, rfl⟩, (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h7), ?_⟩
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hn _)] at h6
    refine h6.trans_eq ?_
    rw [errAS, Atomic.restNDet, TD_two, electrons_eq hn, bulkInt_gauss ha, gradInt_gauss ha,
      Atomic.cTF]
    ring
  refine ⟨fun n hn => ?_, L, fun C => not_small (by norm_num) L C⟩
  rw [electrons_eq (by exact_mod_cast hn)]
  by_contra hc'
  refine (h1 n hn).2 (iInf_eq_top.2 fun m => iInf₂_eq_top.2 fun u hu => ?_)
  by_contra h8
  rw [← Finset.mul_sum] at h8
  have h9 : ∑ i, dirichlet (u i) ≠ ⊤ := fun h => h8 (by rw [h]; exact ENNReal.mul_top (by simp))
  -- the number of orbitals is `n`
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : m = n := by
    have e1 := NextOrder.Fourth.Det.spin_count hu
    have e2 : ∫ x, NextOrder.Fourth.Atomic.scaled (NextOrder.Fourth.Atomic.gaussian a) n x = n := by
      rw [← electrons_eq hN]
      exact (gaussianElectrons a ha).1 n hn
    have hi : Integrable (Atomic.scaled (Atomic.gaussian a) n) := by
      by_contra h; rw [integral_undef h] at e2; exact hN.ne e2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => ?_), e2,
      ENNReal.ofReal_natCast] at e1
    · exact_mod_cast e1.symm
    · simp only [NextOrder.Fourth.Atomic.scaled, NextOrder.Fourth.Atomic.gaussian]; positivity
  subst hm
  exact hc' ⟨_, link.2 ⟨u, hu, h9, rfl⟩⟩

end NextOrder.Det.Plain

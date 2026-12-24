module

public import NextOrder.Det.FourthStatement
public import NextOrder.Det.Whole
public import NextOrder.Fourth.Results.Main

/-!
# The fourth-order term for determinants: proofs

The statements are in `NextOrder/Det/FourthStatement.lean`.

* `fourthDetTargets : FourthDetTargets`.  Theorem G for determinants follows from Theorem G for `T`
  (`Gauss.gaussianHalfOrder`), which is true along integer particle numbers too
  (`Checks.integersSuffice`), from `T_h ≤ T_{S,h}`, and from the finiteness of `T_{S,h}`
  (`finiteDet`).  Theorems R and E follow from `T_{S,h} = T_h` per cell (`semiTDet_periodic`).
* `fourthDetAuxiliary : FourthDetAuxiliary`: the facts about the definitions.
* `Det.spin_count`: the number of spin orbitals of a determinant is `∫ρ`.

That the second term is right for determinants with a Gaussian density is not used here.  It is
proved in `NextOrder/OneTheorem/` (`OneTheorem.GaussianTwoOrders`, a part of
`OneTheorem.oneTargets`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal

namespace NextOrder.Fourth

open Kinetic (Pos OneBody dirichlet)
open Checks (pos_limsup_iff)

namespace Det

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ} {Λ : ℝ}

/-! ## Periodic densities: the same objects -/

theorem restDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    restDet (.periodic Λ) ρ = rest (.periodic Λ) ρ := by
  funext h
  rw [restDet, rest, semiTDet_periodic hd hΛ]

theorem fourthOrderDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) (c : ℝ) :
    FourthOrderDet (.periodic Λ) ρ c ↔ FourthOrder (.periodic Λ) ρ c := by
  rw [FourthOrderDet, FourthOrder, restDet_periodic hd hΛ, detNhdsZero_periodic]

theorem limsupOrderDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) (κ : ℝ) :
    limsupOrderDet (.periodic Λ) ρ κ = limsupOrder (.periodic Λ) ρ κ := by
  rw [limsupOrderDet, limsupOrder, restDet_periodic hd hΛ, detNhdsZero_periodic]

theorem everyCoefficientFailsDet_periodic (hd : 1 ≤ d) (hΛ : 0 < Λ) (ρ : Pos d → ℝ) :
    EveryCoefficientFailsDet (.periodic Λ) ρ ↔ EveryCoefficientFails (.periodic Λ) ρ :=
  forall_congr' fun c => not_congr (fourthOrderDet_periodic hd hΛ ρ c)

/-! ## Facts about the definitions -/

/-- `T_S(ρ_N) - B(ρ_N) - β_d P(ρ_N) = N · restDet`, at `h = N^{-1/d}`. -/
theorem restDet_inN (hd : 2 ≤ d) (hρ : g = .whole ∨ InClass g ρ) {N : ℝ} (hN : 0 < N) :
    energyTDet (slowGeom d g N) (slow ρ N) - energyB (slowGeom d g N) (slow ρ N) -
      expectedCoeff d * energyP (slowGeom d g N) (slow ρ N) =
      N * restDet g ρ (N ^ (-(1 / d) : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := scaling_det hd hρ hN
  rw [h1, h2, h3, (scaling_powers (by omega) hN).2.2, restDet]
  ring

theorem secondOrderMeansDet : SecondOrderMeansDet := fun d hd g ρ hρ => by
  have hd1 : 1 ≤ d := by omega
  cases g with
  | periodic Λ =>
    have hΛ := hρ.geom.1
    rw [expectedTermDet_periodic hd1 hΛ, restDet_periodic hd1 hΛ, detNhdsZero_periodic]
    exact Checks.secondOrderMeans d hd _ ρ hρ
  | whole =>
    have hP := energyP_pos hρ (InClass.exists_ne hd1 hρ)
    have h0 : ∀ᶠ N : ℝ in detAtTop .whole ρ, 0 < N :=
      (eventually_gt_atTop 0).filter_mono (detAtTop_le _ _)
    rw [ExpectedTermDet, detNhdsZero_eq_map hd1, isLittleO_map,
      ← isLittleO_mul_pos_iff (u := restDet .whole ρ ∘ fun N : ℝ => N ^ (-(1 / d) : ℝ)) h0]
    refine Iff.trans (isLittleO_congr (h0.mono fun N hN => restDet_inN hd (.inl rfl) hN)
      (h0.mono fun N hN => ?_)) (isLittleO_const_mul_right_iff hP.ne')
    simp only [Function.comp_apply]
    rw [(scaling_det hd (.inl rfl) hN).2.2, (scaling_powers hd1 hN).2.2]
    ring

/-- The expansion holds with `c` if and only if `restDet / h⁴ → c`. -/
theorem fourthOrderDet_iff {c : ℝ} : FourthOrderDet g ρ c ↔
    Tendsto (fun h : ℝ => restDet g ρ h / h ^ 4) (detNhdsZero g ρ) (𝓝 c) := by
  have h0 : ∀ᶠ h : ℝ in detNhdsZero g ρ, h ^ 4 ≠ 0 := by
    refine Eventually.filter_mono (detNhdsZero_le _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    positivity
  rw [FourthOrderDet, isLittleO_iff_tendsto' (h0.mono fun h h1 h2 => absurd h2 h1),
    ← tendsto_sub_nhds_zero_iff (x := c)]
  refine tendsto_congr' (h0.mono fun h h1 => ?_)
  simp only [sub_div, mul_div_cancel_right₀ _ h1]

theorem orderBelowFourDet : OrderBelowFourDet := fun d g ρ κ hκ h c hc => by
  obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 h
  have h2 : Tendsto (fun h : ℝ => h ^ (4 - κ)) (detNhdsZero g ρ) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (4 - κ) (.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left ((detNhdsZero_le _ _).trans nhdsWithin_le_nhds)
  have h3 := (fourthOrderDet_iff.1 hc).mul h2
  rw [mul_zero] at h3
  have hpos : ∀ᶠ h : ℝ in detNhdsZero g ρ, 0 < h :=
    Eventually.filter_mono (detNhdsZero_le _ _) self_mem_nhdsWithin
  obtain ⟨t, h4, h5, ht⟩ := (h1.and_eventually ((h3.eventually (gt_mem_nhds hε)).and hpos)).exists
  have e : restDet g ρ t / t ^ 4 * t ^ (4 - κ) = restDet g ρ t / t ^ κ := by
    rw [Real.rpow_sub ht, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have := Real.rpow_pos_of_pos ht κ
    field_simp
  rw [e] at h5
  linarith

theorem secondOrderFirstDet : SecondOrderFirstDet := fun d hd g ρ hρ c h => by
  have h1 : (fun h : ℝ => h ^ 4) =o[detNhdsZero g ρ] fun h : ℝ => h ^ 2 :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 4)).mono
      ((detNhdsZero_le _ _).trans nhdsWithin_le_nhds)
  refine (secondOrderMeansDet d hd g ρ hρ).2
    (((IsLittleO.trans h h1).add (h1.const_mul_left c)).congr (fun h => ?_) fun _ => rfl)
  ring

end Det

/-- **The facts about the definitions.** -/
theorem fourthDetAuxiliary : FourthDetAuxiliary :=
  ⟨Det.secondOrderMeansDet, Det.secondOrderFirstDet, Det.orderBelowFourDet⟩

namespace Det

variable {d : ℕ} {ρ : Pos d → ℝ}

/-! ## Periodic densities -/

theorem discsDet : DiscsDet := fun α hα => by
  obtain ⟨h1, h2⟩ := discsThirdOrder α hα
  exact ⟨h1, by rwa [limsupOrderDet_periodic (by norm_num) (by norm_num)]⟩

theorem rodsDet : RodsDet := fun α hα => by
  obtain ⟨h1, h2, h3, h4⟩ := rodsEveryCoefficient α hα
  refine ⟨h1, (expectedTermDet_periodic (by norm_num) (by norm_num) _).2 h2, ?_,
    (everyCoefficientFailsDet_periodic (by norm_num) (by norm_num) _).2 h4⟩
  rwa [limsupOrderDet_periodic (by norm_num) (by norm_num)]

theorem oneVariableDet : OneVariableDet := fun d hd Λ ρ hρ hr => by
  have hd1 : 1 ≤ d := by omega
  have hΛ := hρ.geom.1
  refine ⟨?_, fun c => ?_⟩
  · simpa only [semiTDet_periodic hd1 hΛ] using oneVariable d hd Λ ρ hρ hr
  · rw [fourthOrderDet_periodic hd1 hΛ]
    exact Checks.fourthOrder_of_oneVariable oneVariable hd hρ hr c

/-! ## The whole space: lower bounds from `T ≤ T_S` -/

/-- `T_h - B - h² β_d P ≤ T_{S,h} - B - h² β_d P` for the `h` of the limit. -/
theorem rest_le_restDet (hd : 1 ≤ d) (hρ : InClass .whole ρ) :
    ∀ᶠ h : ℝ in detNhdsZero .whole ρ, 0 < h ∧ rest .whole ρ h ≤ restDet .whole ρ h :=
  (semiT_le_semiTDet hd hρ).mono fun _ h => ⟨h.1, sub_le_sub_right h.2 _⟩

/-- **A lower bound for the error for `T` is one for determinants**, for every density of the paper
on `ℝ^d` and every order `κ < d + 2`.  The convexity of `s ↦ T(sρ)` gives it along integer particle
numbers (`IntegersSuffice`). -/
theorem limsupOrderDet_pos (hd : 2 ≤ d) (hρ : InClass .whole ρ) {κ : ℝ} (hκ : κ < d + 2)
    (h : 0 < limsupOrder .whole ρ κ) : 0 < limsupOrderDet .whole ρ κ := by
  have h1 := Checks.integersSuffice d hd ρ hρ κ _ hκ hρ.mass_pos h
  have h2 := rest_le_restDet (by omega) hρ
  rw [limsupOrderDet]
  rw [detNhdsZero_whole (by omega) hρ, eventually_map] at *
  refine h1.trans_le (limsup_le_limsup (h2.mono fun n hn => EReal.coe_le_coe ?_))
  exact div_le_div_of_nonneg_right hn.2 (Real.rpow_nonneg hn.1.le κ)

theorem gaussianDet : GaussianDet := fun d hd a ha => by
  have hρ := inClass_gauss hd ha
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := limsupOrderDet_pos hd hρ (κ := 5 / 2) (by linarith)
    (Gauss.gaussianHalfOrder d hd a ha)
  obtain ⟨-, h2, -, h3⟩ := (finiteDet d (by omega) _).2 hρ
  exact ⟨⟨h3, h2⟩, h1, orderBelowFourDet d _ _ _ (by norm_num) h1⟩

theorem gaussianOrbitals : GaussianOrbitals := fun d hd a ha => by
  have hρ := inClass_gauss hd ha
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hM := hρ.mass_pos
  constructor
  · obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 (gaussianDet d hd a ha).2.1
    have h2 := (energyT_le_energyTDet hd1 hρ).and (eventually_energyP_pos hd hρ)
    rw [detNhdsZero_eq_map hd1, frequently_map] at h1
    have h3 := h1.and_eventually h2
    rw [(particleNumbers d hd1 _ hρ).1, frequently_map] at h3
    refine ⟨ε / 2, half_pos hε, h3.mono ?_⟩
    rintro n ⟨h4, ⟨hN, h5, -⟩, -, h6⟩ N rfl u hu
    set N : ℝ := n / ∫ x, gaussDensity d a x
    have hs : 0 < N ^ (-(1 / d) : ℝ) := Real.rpow_pos_of_pos hN _
    have h7 := (le_div_iff₀ (Real.rpow_pos_of_pos hs _)).1 h4
    have h8 := restDet_inN hd (ρ := gaussDensity d a) (.inl rfl) hN
    have e : N ^ (1 - 5 / (2 * d) : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_mul hN.le]
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1; field_simp; ring
    have h9 := mul_le_mul_of_nonneg_left h7 hN.le
    have h10 : 0 < N ^ (1 - 5 / (2 * d) : ℝ) := Real.rpow_pos_of_pos hN _
    have h11 : 0 ≤ energyB .whole (slow (gaussDensity d a) N) := ENNReal.toReal_nonneg
    have h12 := mul_nonneg (expectedCoeff_nonneg hd) h6.le
    have h13 := mul_pos hε h10
    change energyTDet .whole (slow (gaussDensity d a) N) -
      energyB .whole (slow (gaussDensity d a) N) -
        expectedCoeff d * energyP .whole (slow (gaussDensity d a) N) = _ at h8
    refine ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) h5).2 ?_).trans_le
      (iInf_le_of_le n (iInf₂_le u hu))
    change _ < energyTDet .whole (slow (gaussDensity d a) N)
    have h14 : N * (ε * (N ^ (-(1 / d) : ℝ)) ^ (5 / 2 : ℝ)) = ε * N ^ (1 - 5 / (2 * d) : ℝ) := by
      rw [e]; ring
    linarith
  · intro n hn
    have hN : 0 < (n : ℝ) / ∫ x, gaussDensity d a x := div_pos (by exact_mod_cast hn) hM
    have hs := (hρ.slow hd1 hN).isH1Density
    obtain ⟨u, u1, u2, u3⟩ := exists_orbitals_energy hd1 (0 : Fin 1) (n := n) hs.aemeasurable
      hs.nonneg (by
        rw [lintegral_slow hd1 hρ.isH1Density.integrable (fun x => (hρ.pos x).le) hN,
          div_mul_cancel₀ _ hM.ne', ENNReal.ofReal_natCast])
    exact ⟨u, ⟨u1, u2⟩, ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.gradCost_lt_top.ne) u3⟩

/-! ## Atomic units -/

open Atomic

/-- **A determinant of `m` spin orbitals has the mass `m`**, for `q` spin states; for `q = 2` this
is about `IsSpinDeterminant`.  It is `IsDeterminant.mass` with spin. -/
theorem spin_count {q m : ℕ} {ρ : Pos d → ℝ} {u : Fin m → OneBody d q}
    (hu : Orthonormal ℂ u ∧ ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) : ∫⁻ x, ENNReal.ofReal (ρ x) = m := by
  have h (i : Fin m) : ∫⁻ x, ENNReal.ofReal (‖u i x‖ ^ 2) = 1 := by
    have h1 : ∫ x, ‖u i x‖ ^ 2 = 1 := by
      have h2 : (((∫ x, ‖u i x‖ ^ 2 : ℝ)) : ℂ) = 1 := by
        rw [← (orthonormal_iff_ite.1 hu.1 i i).trans (ite_eq_left rfl), L2.inner_def,
          ← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      exact_mod_cast h2
    rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (u i)).integrable_norm_pow (by simp))
      (.of_forall fun x => sq_nonneg _), h1, ENNReal.ofReal_one]
  calc ∫⁻ x, ENNReal.ofReal (ρ x) = ∫⁻ x, ∑ i, ENNReal.ofReal (‖u i x‖ ^ 2) := by
        refine lintegral_congr_ae (hu.2.mono fun x hx => ?_)
        simp only [← hx]
        exact ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
    _ = ∑ i, ∫⁻ x, ENNReal.ofReal (‖u i x‖ ^ 2) := by
        refine lintegral_finsetSum' _ fun i _ => ?_
        exact ((Lp.aestronglyMeasurable (u i)).norm.pow 2).aemeasurable.ennreal_ofReal
    _ = m := by rw [Finset.sum_congr rfl fun i _ => h i]; simp

/-- `T[ρ] ≤ T_S[ρ]` for every function `ρ`. -/
theorem TInf_le_TSInf (ρ : Pos 3 → ℝ) : TInf ρ ≤ TSInf ρ := by
  refine le_iInf fun n => le_iInf₂ fun u hu => ?_
  obtain ⟨h1, h2⟩ := Kinetic.orthonormal_family hu.1
  refine (iInf₂_le (f := fun (γ : OneBody 3 2 →L[ℂ] OneBody 3 2)
    (_ : Kinetic.Admissible γ ρ) => kineticHalf γ) _ (h1.congr hu.2)).trans_eq ?_
  rw [kineticHalf, Kinetic.formTrace_const_mul, ← Finset.mul_sum, ← h2]
  rfl

/-- `T_S[ρ]` is finite if `√ρ ∈ H¹` and `∫ρ` is an integer. -/
theorem TSInf_ne_top {ρ : Pos 3 → ℝ} (h : Kinetic.IsH1Density ρ) {n : ℕ} (hn : ∫ x, ρ x = n) :
    TSInf ρ ≠ ⊤ := by
  obtain ⟨u, u1, u2, u3⟩ := exists_orbitals_energy (by norm_num) (0 : Fin 2) (n := n)
    h.aemeasurable h.nonneg (by
      rw [← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg, hn, ENNReal.ofReal_natCast])
  refine ne_top_of_le_ne_top ?_ (iInf_le_of_le n (iInf₂_le u ⟨u1, u2⟩))
  rw [← Finset.mul_sum]
  exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.gradCost_lt_top.ne) u3)

theorem gaussianAtomicDet : GaussianAtomicDet := fun a ha => by
  obtain ⟨⟨g1, -⟩, -, -, -, g2⟩ := gaussianAtomic a ha
  have hR : AtomicUnits.Regular (gaussian a) := (AtomicUnits.gaussian_expected ha).1.regular
  have f1 (N : ℕ) (hN : 1 ≤ N) : TSInf (scaled (gaussian a) N) ≠ ⊤ := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    exact TSInf_ne_top (hR.scaled hN0).isH1Density
      ((AtomicUnits.integral_scaled (gaussian a) hN0).trans (by rw [g1, mul_one]))
  have f2 : 0 < limsup (fun N : ℕ => ((restNDet (gaussian a) N / (N : ℝ) ^ (1 / 6 : ℝ) : ℝ) :
      EReal)) atTop := by
    refine g2.trans_le (limsup_le_limsup ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine EReal.coe_le_coe (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity))
    exact ENNReal.toReal_mono (f1 N hN) (TInf_le_TSInf _)
  refine ⟨fun N hN => ⟨TInf_le_TSInf _, f1 N hN⟩, f2, fun c hc => ?_⟩
  -- the error would be `o(N^{1/6})`
  obtain ⟨ε, hε, h1⟩ := pos_limsup_iff.1 f2
  have h0 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N :=
    (eventually_gt_atTop 0).mono fun N hN => by exact_mod_cast hN
  have h2 := (isLittleO_iff_tendsto' (h0.mono fun N h h' =>
    absurd h' (Real.rpow_pos_of_pos h _).ne')).1 hc
  have h3 := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h4 := (h2.add_const c).mul h3
  rw [mul_zero] at h4
  obtain ⟨N, h5, h6, hN⟩ :=
    (h1.and_eventually ((h4.eventually (gt_mem_nhds hε)).and h0)).exists
  have h7 := Real.rpow_pos_of_pos hN (-(1 / 3) : ℝ)
  have e : ((restNDet (gaussian a) N - c * (N : ℝ) ^ (-(1 / 3) : ℝ)) /
      (N : ℝ) ^ (-(1 / 3) : ℝ) + c) * (N : ℝ) ^ (-(1 / 2) : ℝ) =
        restNDet (gaussian a) N / (N : ℝ) ^ (1 / 6 : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ h7.ne', sub_add_cancel, div_mul_eq_mul_div,
      div_eq_div_iff h7.ne' (Real.rpow_pos_of_pos hN _).ne', mul_assoc, ← Real.rpow_add hN]
    norm_num
  simp only [Function.comp_apply] at h6
  rw [e] at h6
  linarith

end Det

/-- **Theorems G, R and E for determinants.**  They do not contain that the second term is right for
Gaussian densities; this is a part of `OneTheorem.oneTargets`. -/
theorem fourthDetTargets : FourthDetTargets :=
  ⟨Det.gaussianDet, Det.gaussianOrbitals, Det.gaussianAtomicDet, Det.discsDet, Det.rodsDet,
    Det.oneVariableDet⟩

end NextOrder.Fourth

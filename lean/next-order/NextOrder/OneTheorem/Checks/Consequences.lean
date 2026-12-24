module

public import NextOrder.OneTheorem.Checks.Limits
public import NextOrder.OneTheorem.Checks.Examples
public import NextOrder.Det.Fourth
public import NextOrder.IntegerParticles

/-!
# What follows from the main proposition

For one density `ρ` of the class `InClass .whole` the inequality `UpperBoundDet ρ`,
`T_{S,h}(ρ) ≤ T_h(ρ) + o(h²)`, implies

* the expansion of `T_S` (`expansions_of_upper`);
* that `(T_S(ρ_N) - B(ρ_N))/P(ρ_N)` and `(T(ρ_N) - B(ρ_N))/P(ρ_N)` have the same limit points and
  the same limit superior (`limitPointsDet_eq`, `limsupRatioDet_eq`), although `N` runs through
  different sets: `m_h` is a uniformly continuous function of `1/h` (`IntegerParticles.lean`);
* that the expected term is right for `T_S` if and only if it is right for `T`
  (`expectedTermDet_iff`).

`bounds_of_expansion` is Corollary 7 for every quantity that has the expansion.  The theorems
`..._of_main` derive the statements of `Statement.lean` from `MainUpperBound`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos OneBody dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-! ## One density -/

theorem expansions_of_upper (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    ExpansionDet .whole ρ ∧ ExpansionDetInN .whole ρ := by
  have h1 := (expansionDet_whole_iff hd hρ).2 hU
  exact ⟨h1, (expansionDetForms d hd .whole ρ (.inl rfl)).1 h1⟩

/-- `T_S(ρ_N) - T(ρ_N) = o(N^{1-2/d})`. -/
theorem energyTDet_sub_isLittleO (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    (fun N : ℝ => energyTDet .whole (slow ρ N) - energyT .whole (slow ρ N))
      =o[detAtTop .whole ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ) := by
  have h1 := (expansions_of_upper hd hρ hU).2
  have h2 := (expansionInN d hd .whole ρ hρ).2.2.1.mono (detAtTop_le .whole ρ)
  exact (IsLittleO.sub h1 h2).congr (fun N => sub_sub_sub_cancel_right _ _ _) fun _ => rfl

/-- The two quotients have the same asymptotics. -/
theorem tendsto_ratioDet_sub (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    Tendsto (fun N => ratioDet .whole ρ N - ratio .whole ρ N) (detAtTop .whole ρ) (𝓝 0) := by
  have h3 := (energyTDet_sub_isLittleO hd hρ hU).tendsto_div_nhds_zero.div_const
    (energyP .whole ρ)
  rw [zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono (detAtTop_le .whole ρ)] with N hN
  obtain ⟨-, -, e⟩ := scaling_det hd (.inl rfl) (g := .whole) (ρ := ρ) hN
  have hp : (0 : ℝ) < N ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN _
  rw [ratioDet, ratio, excess, e, ← sub_div, sub_sub_sub_cancel_right, div_div]
  rfl

/-- The limit points are the same. -/
theorem limitPointsDet_eq (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    LimitPointsDet .whole ρ = LimitPoints .whole ρ := by
  have h1 := tendsto_ratioDet_sub hd hρ hU
  rw [← integer_limitPoints hd hρ hρ.mass_pos]
  rw [(particleNumbers d (by omega) ρ hρ).1, tendsto_map'_iff] at h1
  ext L
  rw [LimitPointsDet, mem_ofPred_eq, (particleNumbers d (by omega) ρ hρ).1, mem_ofPred_eq,
    show MapClusterPt L (map (fun n : ℕ => (n : ℝ) / ∫ x, ρ x) atTop) (ratioDet .whole ρ) ↔
      MapClusterPt L atTop fun n : ℕ => ratioDet .whole ρ (n / ∫ x, ρ x) by
      rw [MapClusterPt, MapClusterPt, map_map]; rfl]
  refine ⟨fun h => AtomicUnits.mapClusterPt_of_sub h1 h, fun h =>
    AtomicUnits.mapClusterPt_of_sub (by simpa using h1.neg) h⟩

/-- The limits superior are the same. -/
theorem limsupRatioDet_eq (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    limsupRatioDet .whole ρ = limsupRatio .whole ρ := by
  refine le_antisymm (le_of_forall_lt fun a ha => ?_) (limsupRatio_le_limsupRatioDet hd hρ)
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨c, hbc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  have hbc' : 0 < c - b := sub_pos.2 (EReal.coe_lt_coe_iff.1 hbc)
  have h2 := frequently_lt_of_lt_limsup (by isBoundedDefault) hc
  have h3 := Metric.tendsto_nhds.1 (tendsto_ratioDet_sub hd hρ hU) _ hbc'
  have h4 : ∃ᶠ N in atTop, b < ratio .whole ρ N := by
    refine ((h2.and_eventually h3).mono fun N hN => ?_).filter_mono (detAtTop_le .whole ρ)
    have h5 := EReal.coe_lt_coe_iff.1 hN.1
    have h6 := (abs_lt.1 (by simpa [Real.dist_eq] using hN.2)).2
    linarith
  exact hab.trans_le (le_limsup_of_frequently_le (h4.mono fun N hN => EReal.coe_le_coe hN.le)
    (by isBoundedDefault))

/-- The expected term. -/
theorem expectedTermDet_iff (hd : 2 ≤ d) (hρ : InClass .whole ρ) (hU : UpperBoundDet ρ) :
    ExpectedTermDet .whole ρ ↔ ExpectedTerm .whole ρ := by
  have h1 := tendsto_ratioDet_sub hd hρ hU
  have hne := hρ.exists_ne (by omega)
  rw [expectedTermDet_iff_ratio hd hρ, integer_expectedTerm_iff hd hρ hne hρ.mass_pos]
  rw [(particleNumbers d (by omega) ρ hρ).1, tendsto_map'_iff] at *
  exact ⟨fun h => by simpa [Function.comp_def] using h.sub h1,
    fun h => by simpa [Function.comp_def] using h.add h1⟩

/-! ## Constants that do not depend on the density -/

/-- **Corollary 7** for every quantity `E(N)` with the expansion of `T(ρ_N)`:
`B(ρ_N) + (d-3)/(3d) P(ρ_N) < E(N) < B(ρ_N) + (1/3) P(ρ_N)` for large `N`, because
`-𝒜/24 ≤ m_h ≤ 𝒜/12` and `𝒜 < (8/d) P(ρ)`. -/
theorem bounds_of_expansion (hd : 2 ≤ d) (hρ : InClass g ρ) (hne : ∃ x y, ρ x ≠ ρ y) {E : ℝ → ℝ}
    (hE : (fun N : ℝ => E N - (energyB (slowGeom d g N) (slow ρ N) + N ^ (1 - 2 / d : ℝ) *
        (expectedCoeff d * energyP g ρ + mh g (potential ρ) (N ^ (-(1 / d) : ℝ)))))
      =o[detAtTop g ρ] fun N : ℝ => N ^ (1 - 2 / d : ℝ)) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → (slowGeom d g N).IntegerMass (slow ρ N) →
      energyB (slowGeom d g N) (slow ρ N) +
          ((d : ℝ) - 3) / (3 * d) * energyP (slowGeom d g N) (slow ρ N) < E N ∧
        E N < energyB (slowGeom d g N) (slow ρ N) +
          1 / 3 * energyP (slowGeom d g N) (slow ρ N) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hA := (closedOrbitWeight d hd g ρ hρ).2.2.2 hne
  obtain ⟨-, -, -, hm⟩ := expansion d hd g ρ hρ
  set A := orbitWeight g (potential ρ)
  set P := energyP g ρ
  set δ : ℝ := (8 / d * P - A) / 48 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  rw [← eventually_detAtTop g ρ fun N => _ ∧ _]
  filter_upwards [hE.def hδ0,
    (eventually_gt_atTop (0 : ℝ)).filter_mono (detAtTop_le g ρ)] with N h1 hN
  have hp : (0 : ℝ) < N ^ (1 - 2 / d : ℝ) := Real.rpow_pos_of_pos hN _
  obtain ⟨-, -, e, -⟩ := scalingRelations d hd g ρ (.inr hρ) N hN
  obtain ⟨m1, m2⟩ := hm _ (Real.rpow_pos_of_pos hN (-(1 / d) : ℝ))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.le, abs_le] at h1
  rw [e]
  set m := mh g (potential ρ) (N ^ (-(1 / d) : ℝ))
  set p := N ^ (1 - 2 / d : ℝ)
  have e1 : expectedCoeff d = 1 / 3 - 8 / d / 12 := by rw [expectedCoeff]; field_simp; ring
  have e2 : ((d : ℝ) - 3) / (3 * d) = 1 / 3 - 8 / d / 12 - 8 / d / 24 := by field_simp; ring
  have e3 : 8 / d * P = A + 48 * δ := by rw [hδ]; ring
  rw [e1] at h1
  rw [e2]
  have h2 := mul_le_mul_of_nonneg_left m1 hp.le
  have h3 := mul_le_mul_of_nonneg_left m2 hp.le
  have h4 := mul_pos hδ0 hp
  have e4 : p * (8 / d * P) = p * A + 48 * (δ * p) := by rw [e3]; ring
  constructor
  · calc _ = energyB (slowGeom d g N) (slow ρ N) + p * (1 / 3 * P) - p * (8 / d * P) / 12 -
          p * (8 / d * P) / 24 := by ring
      _ < _ := by nlinarith [h1.1]
  · nlinarith [h1.2]

/-! ## The theorem -/

theorem partA : PartA := fun d hd Λ hΛ _ N hN =>
  periodicEquality d hd (N ^ (1 / d : ℝ) * Λ) (mul_pos (Real.rpow_pos_of_pos hN _) hΛ) _

theorem partB_of_main (H : MainUpperBound) : PartB := fun d hd ρ h => by
  have hρ := h.inClass
  have hU := H d hd ρ h
  exact ⟨fun N hN hi => ⟨mixedLeDet d .whole _, ((finiteDet d (by omega) ρ).2 hρ).1 N hN hi⟩,
    energyTDet_sub_isLittleO hd hρ hU, (upperBoundDet_iff_isLittleO hd hρ).1 hU⟩

theorem InClassD.inClass (h : InClassD g ρ) : InClass g ρ := by
  cases g with
  | whole => exact ClassD.inClass h
  | periodic Λ => exact h

theorem expansionsDet_of_main (H : MainUpperBound) (hd : 2 ≤ d) (h : InClassD g ρ) :
    ExpansionDetInN g ρ ∧ ExpansionDet g ρ := by
  cases g with
  | whole => exact (expansions_of_upper hd (ClassD.inClass h) (H d hd ρ h)).symm
  | periodic Λ =>
    obtain ⟨-, -, h1, h2⟩ := periodicExpansionDet d hd Λ ρ h
    exact ⟨h2, h1⟩

theorem partC_of_main (H : MainUpperBound) : PartC := fun d hd g ρ h =>
  ⟨(expansionInN d hd g ρ h.inClass).2.2.1, expansionsDet_of_main H hd h⟩

theorem theoremOne_of_main (H : MainUpperBound) : TheoremOne :=
  ⟨partA, partB_of_main H, partC_of_main H⟩

theorem orbitalsExist_of_main (H : MainUpperBound) : OrbitalsExist := fun d hd ρ h =>
  (upperBoundDet_iff_orbitals hd h.inClass).1 (H d hd ρ h)

/-- The two forms of the main proposition. -/
theorem main_iff_orbitalsExist : MainUpperBound ↔ OrbitalsExist :=
  ⟨orbitalsExist_of_main, fun H d hd ρ h =>
    (upperBoundDet_iff_orbitals hd h.inClass).2 (H d hd ρ h)⟩

/-! ## Corollaries 2, 3 and 7 -/

theorem uniformBoundsDet_of_main (H : MainUpperBound) : UniformBoundsDet :=
  fun d hd g ρ h hne => by
    have hρ := h.inClass
    have hne' : ∃ x y, ρ x ≠ ρ y := by
      rcases hne with rfl | hne
      · exact hρ.exists_ne (by omega)
      · exact hne
    obtain ⟨N₀, h0, h1⟩ := bounds_of_expansion hd hρ hne' (expansionsDet_of_main H hd h).1
    refine ⟨N₀, h0, fun N hN hi => ?_⟩
    obtain ⟨h2, h3⟩ := h1 N hN hi
    refine ⟨h2, h3, fun hd3 => lt_of_le_of_lt ?_ h2⟩
    have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have h5 : 0 ≤ energyP (slowGeom d g N) (slow ρ N) := ENNReal.toReal_nonneg
    have h6 : 0 ≤ ((d : ℝ) - 3) / (3 * d) := div_nonneg (by linarith) (by positivity)
    linarith [mul_nonneg h6 h5]

/-- The quotient for `T_S` is bounded. -/
theorem exists_abs_ratioDet_le_of_main (H : MainUpperBound) (hd : 2 ≤ d) (h : ClassD ρ) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in detAtTop .whole ρ, |ratioDet .whole ρ N| ≤ C := by
  refine ⟨1, ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [(eventually_detAtTop .whole ρ _).2
    (uniformBoundsDet_of_main H d hd .whole ρ h (.inl rfl)),
    eventually_energyP_pos hd h.inClass] with N h1 h2
  obtain ⟨h3, h4, -⟩ := h1
  have hP : 0 < energyP (slowGeom d .whole N) (slow ρ N) := h2.2
  have h5 : -1 ≤ ((d : ℝ) - 3) / (3 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hP.le
  rw [ratioDet, abs_le, le_div_iff₀ hP, div_le_iff₀ hP]
  constructor <;> linarith

theorem limitPointsWholeDet_of_main (H : MainUpperBound) : LimitPointsWholeDet :=
  fun d hd ρ h => by
    have hρ := h.inClass
    have hU := H d hd ρ h
    have e := limitPointsDet_eq hd hρ hU
    obtain ⟨h1, h2⟩ := limitPointsBounds d hd .whole ρ hρ
    obtain ⟨h3, h4⟩ := h1 (hρ.exists_ne (by omega))
    refine ⟨exists_abs_ratioDet_le_of_main H hd h, ⟨e, limsupRatioDet_eq hd hρ hU⟩,
      ⟨by rwa [e], h4⟩,
      fun h0 => (expectedTermDet_iff hd hρ hU).2 (h2 h0), fun hp hS => ?_⟩
    rw [e]; exact onePhase d hd .whole ρ hρ hp hS

theorem criterionWholeDet_of_main (H : MainUpperBound) : CriterionWholeDet := fun d hd ρ h => by
  have hρ := h.inClass
  have hU := H d hd ρ h
  obtain ⟨c1, -, -, c2⟩ := criterion d hd .whole ρ hρ
  obtain ⟨c3, -⟩ := criterionConsequences d hd .whole ρ hρ
  rw [expectedTermDet_iff hd hρ hU, limsupRatioDet_eq hd hρ hU]
  exact ⟨Iff.rfl, c1, fun hS => ⟨(c2 hS).1, (c2 hS).2, (c3 hS).1, (c3 hS).2.2⟩⟩

/-! ## Corollary 4 -/

theorem gaussianAndPowerDet_of_main (H : MainUpperBound) : GaussianAndPowerDet := fun d hd => by
  obtain ⟨h1, h2⟩ := gaussianAndPower d hd
  refine ⟨fun a ha => ?_, fun s hs hs' => ?_⟩
  · have h := classD_gauss (d := d) ha
    exact (expectedTermDet_iff hd h.inClass (H d hd _ h)).2 (h1 a ha)
  · have h := classD_power hs
    exact (expectedTermDet_iff hd h.inClass (H d hd _ h)).2 (h2 s hs hs')

theorem qCoeff_pos (hd : 2 ≤ d) : 0 < qCoeff d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [qCoeff]
  exact div_pos (mul_pos two_pos (by nlinarith)) (by positivity)

theorem thetaCoeff_pos (hd : 2 ≤ d) {R : ℝ} (hR : 1 < R) : 0 < thetaCoeff d R := by
  have h1 : 0 ≤ 2 * R / (1 + R ^ 2) := by positivity
  have h2 : 2 * R / (1 + R ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.2 hR)]
  have h3 : (2 * R / (1 + R ^ 2)) ^ (d + 2) < 1 := pow_lt_one₀ h1 h2 (by omega)
  have hc := inClass_cutFishEye hd hR.le
  have hf := inClass_fishEye (d := d) hd
  exact mul_pos (sub_pos.2 h3) (div_pos (energyP_pos hf (hf.exists_ne (by omega)))
    (energyP_pos hc (hc.exists_ne (by omega))))

/-- If `β_d + q`, `q > 0`, is a limit point, then the expected term is wrong. -/
theorem not_expectedTermDet (hd : 2 ≤ d) (hρ : InClass .whole ρ) {a q : ℝ} (hq : 0 < q)
    (ha : a ≤ expectedCoeff d)
    (h : LimitPointsDet .whole ρ = Icc a (expectedCoeff d + q)) : ¬ ExpectedTermDet .whole ρ := by
  intro h1
  have h2 := (expectedTermDet_iff_ratio hd hρ).1 h1
  have h3 : expectedCoeff d + q ∈ LimitPointsDet .whole ρ := by
    rw [h]; exact ⟨by linarith, le_rfl⟩
  have h4 : MapClusterPt (expectedCoeff d + q) (detAtTop .whole ρ) (ratioDet .whole ρ) := h3
  have h5 : ClusterPt (expectedCoeff d + q) (𝓝 (expectedCoeff d)) := ClusterPt.mono h4 h2
  exact absurd (eq_of_nhds_neBot h5) (by linarith)

theorem fishEyeDet_of_main (H : MainUpperBound) : FishEyeDet := fun d hd => by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hq := qCoeff_pos hd
  have hp : ClassD (powerDensity d d) := classD_power (by linarith)
  have hf : ClassD (fishEye d) := classD_fishEye (by omega)
  obtain ⟨f1, f2, -⟩ := fishEyeFamilies d hd
  have h1 : LimitPointsDet .whole (powerDensity d d) =
      Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d) := by
    rw [limitPointsDet_eq hd hp.inClass (H d hd _ hp), fishEyeLimitPoints d hd]
  have h2 : LimitPointsDet .whole (fishEye d) =
      Icc (expectedCoeff d - qCoeff d / 2) (expectedCoeff d + qCoeff d) := by
    rw [limitPointsDet_eq hd hf.inClass (H d hd _ hf),
      ← setOf_mapClusterPt_ratioMult hd hf.inClass, f1]
  have h3 : ∀ R : ℝ, 1 < R → LimitPointsDet .whole (cutFishEye d R) =
      Icc (expectedCoeff d - qCoeff d * thetaCoeff d R / 2)
        (expectedCoeff d + qCoeff d * thetaCoeff d R) := fun R hR => by
    have hc : ClassD (cutFishEye d R) := classD_cutFishEye hR.le
    rw [limitPointsDet_eq hd hc.inClass (H d hd _ hc),
      ← setOf_mapClusterPt_ratioMult hd hc.inClass, f2 R hR]
  refine ⟨h1, h2, h3, not_expectedTermDet hd hp.inClass hq (by linarith) h1,
    not_expectedTermDet hd hf.inClass hq (by linarith) h2, fun R hR => ?_⟩
  have h4 := mul_pos hq (thetaCoeff_pos hd hR)
  exact not_expectedTermDet hd (classD_cutFishEye hR.le).inClass h4 (by linarith) (h3 R hR)

theorem gaussianTwoOrders_of_main (H : MainUpperBound) : GaussianTwoOrders := fun d hd a ha => by
  obtain ⟨-, h1, h2⟩ := Fourth.Det.gaussianDet d hd a ha
  exact ⟨(Fourth.Det.secondOrderMeansDet d hd .whole _ (inClass_gauss hd ha)).1
    ((gaussianAndPowerDet_of_main H d hd).1 a ha), h1, h2⟩

/-- The third item of Corollary 4, from `ConverseInClassD`. -/
theorem converseDet_of_main (H : MainUpperBound) (hc : ConverseInClassD) : ConverseDet :=
  fun d hd => by
    obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := hc d hd
    exact ⟨ρ, h1, h2, h3, h4, (expectedTermDet_iff hd h2.inClass (H d hd ρ h2)).2 h5⟩

end NextOrder.OneTheorem

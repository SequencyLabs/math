module

public import NextOrder.OneTheorem.Checks.AtomicOdd

/-!
# Atomic units: the three statements

From `TS_sub_T_isLittleO_of_main` (`AtomicOdd.lean`): `T_S[ρ_N] - T[ρ_N] = o(N^{1/3})` for `ρ ∈ 𝒟`
and every integer number `∫ρ_N` of electrons.

* `expansionAtomicDet_of_main`, `gaussianAtomicNat_of_main`, `powerAtomicNat_of_main`;
* `exists_abs_coefficientDet_le_of_main`: for every `ρ ∈ 𝒟` the quotient whose limit points are
  considered is bounded.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos)
open NextOrder.Fourth.Atomic
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem.Atomic

variable {ρ : Pos 3 → ℝ}

/-! ## The limit -/

/-- The values `N = n/∫ρ` belong to the limit. -/
theorem tendsto_nat_div (h : ClassD ρ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ∫ x, ρ x) atTop (natAtTop ρ) := by
  have hM := h.inClass.mass_pos
  refine tendsto_inf.2 ⟨tendsto_natCast_atTop_atTop.atTop_div_const hM, tendsto_principal.2 ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨n, (AtomicUnits.integral_scaled ρ (by positivity)).trans (div_mul_cancel₀ _ hM.ne')⟩

theorem natAtTop_neBot (h : ClassD ρ) : (natAtTop ρ).NeBot := (tendsto_nat_div h).neBot

/-- For densities with integral `1` the limit runs through the integers. -/
theorem tendsto_nat (h : ClassD ρ) (h1 : ∫ x, ρ x = 1) :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop (natAtTop ρ) := by
  simpa [h1] using tendsto_nat_div h

/-! ## The expansion -/

theorem expansionAtomicDet_of_main (H : MainUpperBound) : ExpansionAtomicDet := fun ρ h => by
  have hR := regular h
  obtain ⟨-, f1, f2, f3⟩ := hR.allFinite
  refine ⟨⟨natAtTop_neBot h, fun N hN ⟨n, hn⟩ => ⟨Fourth.Det.TInf_le_TSInf _,
    Fourth.Det.TSInf_ne_top (hR.scaled hN).isH1Density hn⟩, f1, f2, f3⟩, ?_⟩
  have h1 := (AtomicUnits.expansion_aux hR).mono (inf_le_left : natAtTop ρ ≤ atTop)
  refine ((TS_sub_T_isLittleO_of_main H h).add h1).congr (fun N => ?_) fun _ => rfl
  rw [T_eq]
  exact sub_add_sub_cancel _ _ _

theorem gaussianAtomicNat_of_main (H : MainUpperBound) : GaussianAtomicNat := fun a ha => by
  have hc : 0 < (a / Real.pi) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos ha Real.pi_pos) _
  have h : ClassD (gaussian a) := (classD_gauss (d := 3) ha).mult hc
  obtain ⟨-, h1, -, h2, -⟩ := AtomicUnits.gaussian_expected ha
  have h3 := ((TS_sub_T_isLittleO_of_main H h).add
    (h2.mono (inf_le_left : natAtTop (gaussian a) ≤ atTop))).comp_tendsto (tendsto_nat h h1)
  refine h3.congr (fun k => ?_) fun _ => rfl
  simp only [Function.comp_apply]
  rw [T_eq]
  exact sub_add_sub_cancel _ _ _

/-! ## Limit points -/

/-- The quotients for `T_S` and `T` differ by `o(1)`. -/
theorem tendsto_coefficientDet_sub_of_main (H : MainUpperBound) (h : ClassD ρ) :
    Tendsto (fun N => coefficientDet ρ N - AtomicUnits.coefficient ρ N) (natAtTop ρ) (𝓝 0) := by
  have h2 := (TS_sub_T_isLittleO_of_main H h).tendsto_div_nhds_zero.div_const (gradInt ρ)
  rw [zero_div] at h2
  refine h2.congr fun N => ?_
  rw [T_eq, coefficientDet, AtomicUnits.coefficient, div_div,
    ← sub_sub_sub_cancel_right _ _ (N * cTF * bulkInt ρ)]
  exact sub_div _ _ _

/-- **The quotient is bounded**: `|T_S[ρ_N] - N c_TF ∫ρ^{5/3}| ≤ C N^{1/3} ∫|∇ρ|²/ρ` for large `N`
with an integer number of electrons. -/
theorem exists_abs_coefficientDet_le_of_main (H : MainUpperBound) (h : ClassD ρ) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in natAtTop ρ, |coefficientDet ρ N| ≤ C := by
  obtain ⟨C, hC⟩ := AtomicUnits.exists_abs_quotient_le
  have hR := regular h
  have h0 := hR.gradInt_pos
  refine ⟨C + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_coefficientDet_sub_of_main H h) 1 one_pos,
    (eventually_gt_atTop (0 : ℝ)).filter_mono (inf_le_left : natAtTop ρ ≤ atTop)] with N h1 hN
  have h2 : |AtomicUnits.coefficient ρ N| ≤ C := by
    rw [AtomicUnits.coefficient_eq, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_comm]
    exact hC ρ hR N hN
  rw [Real.dist_eq, sub_zero] at h1
  have h3 := abs_add_le (coefficientDet ρ N - AtomicUnits.coefficient ρ N)
    (AtomicUnits.coefficient ρ N)
  rw [sub_add_cancel] at h3
  linarith

/-- The limit points of the quotients for `T_S` and `T` are the same, along every sequence of
numbers `N` that belong to the limit. -/
theorem mapClusterPt_coefficientDet_of_main (H : MainUpperBound) (h : ClassD ρ) {N : ℕ → ℝ}
    (hN : Tendsto N atTop (natAtTop ρ)) (L : ℝ) :
    MapClusterPt L atTop (fun k => coefficientDet ρ (N k)) ↔
      MapClusterPt L atTop fun k => AtomicUnits.coefficient ρ (N k) := by
  have h1 := (tendsto_coefficientDet_sub_of_main H h).comp hN
  exact ⟨fun hL => AtomicUnits.mapClusterPt_of_sub h1 hL,
    fun hL => AtomicUnits.mapClusterPt_of_sub (by simpa using h1.neg) hL⟩

/-- The limit points of the quotient for `T` along the even integers are those along all `N`. -/
theorem mapClusterPt_even (h : AtomicUnits.Regular ρ) (L : ℝ) :
    MapClusterPt L atTop (fun k : ℕ => AtomicUnits.coefficient ρ (2 * (k : ℝ))) ↔
      MapClusterPt L atTop (AtomicUnits.coefficient ρ) := by
  have h0 := h.gradInt_pos.ne'
  have e : ∀ N : ℝ, 0 < N →
      AtomicUnits.coefficient ρ N = 1 / 8 * ratio .whole (mult (1 / 2) ρ) N := fun N hN => by
    rw [AtomicUnits.coefficient_eq, AtomicUnits.quotient_eq h hN]
    field_simp
  have e1 : (fun k : ℕ => AtomicUnits.coefficient ρ (2 * (k : ℝ))) =ᶠ[atTop]
      fun k : ℕ => 1 / 8 * ratio .whole (mult (1 / 2) ρ) (k / (1 / 2)) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    rw [e _ (by positivity), show (k : ℝ) / (1 / 2) = 2 * k by ring]
  have e2 : AtomicUnits.coefficient ρ =ᶠ[atTop]
      fun N => 1 / 8 * ratio .whole (mult (1 / 2) ρ) N := by
    filter_upwards [eventually_gt_atTop 0] with N hN using e N hN
  rw [e1.mapClusterPt_iff, e2.mapClusterPt_iff, AtomicUnits.mapClusterPt_const_mul
    (f := fun k : ℕ => ratio .whole (mult (1 / 2) ρ) (k / (1 / 2))) (by norm_num),
    AtomicUnits.mapClusterPt_const_mul (f := ratio .whole (mult (1 / 2) ρ)) (by norm_num)]
  exact Set.ext_iff.1 (integer_limitPoints (by norm_num) h.half (M := 1 / 2) (by norm_num)) _

theorem classD_powerThree : ClassD powerThree := by
  have h := (classD_power (d := 3) (s := (3 : ℕ)) (by norm_num)).mult
    (by positivity : 0 < 4 / Real.pi ^ 2)
  rwa [← AtomicUnits.power_eq] at h

theorem powerAtomicNat_of_main (H : MainUpperBound) : PowerAtomicNat := by
  have h := classD_powerThree
  have hR := regular h
  have h1 : ∫ x, powerThree x = 1 := AtomicUnits.integral_power
  have h2 := tendsto_nat h h1
  have h3 : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop (natAtTop powerThree) := by
    simpa [Function.comp_def] using h2.comp (tendsto_id.const_mul_atTop' two_pos)
  obtain ⟨C, hC⟩ := exists_abs_coefficientDet_le_of_main H h
  refine ⟨h1, ⟨C, h2.eventually hC⟩, ?_, ?_⟩ <;>
    rw [← AtomicUnits.power_limitPoints.2.2.2.2.2.1] <;> ext L
  · exact (mapClusterPt_coefficientDet_of_main H h h2 L).trans (AtomicUnits.mapClusterPt_nat hR L)
  · exact (mapClusterPt_coefficientDet_of_main H h h3 L).trans (mapClusterPt_even hR L)

end NextOrder.OneTheorem.Atomic

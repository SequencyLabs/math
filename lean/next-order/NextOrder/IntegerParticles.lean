module

public import NextOrder.AtomicUnits

/-!
# Integer particle numbers (Section 1.1 and Remark 4.5 of the paper)

In the statement file `N → ∞` runs through all real numbers.  The number of particles of `ρ_N` (per
cell in the periodic case) is `N M` with `M = ∫ ρ`.  If only integers are allowed for `N M`, then
`N = k/M` with `k ∈ ℕ`.  This file proves that nothing changes, for every `d ≥ 2` and for both
classes of densities:

* `integer_limitPoints`: the limit points of `ℰ(ρ_N)/P(ρ_N)` along `N = k/M` are those along all
  real `N`, for every `M > 0`;
* `integer_limitPoints_mass`: this for the mass `M = ∫ ρ` (over the cell in the periodic case);
* `integer_expectedTerm_iff`: the expected term is right along all real `N` if and only if the
  quotient tends to `β_d` along `N = k/M`;
* `integer_limsup`: the limit superior is the same.

The reason is Remark 4.5: `m_h` is a uniformly continuous function of `1/h`
(`AtomicUnits.tendsto_mh_sub`), and the gaps of the numbers `1/h = (k/M)^{1/d}` tend to `0`, because
`d ≥ 2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)

namespace NextOrder

variable {d : ℕ} {g : Geom} {ρ : Pos d → ℝ}

/-- The smallest number `k/M ≥ N`, `k ∈ ℕ`. -/
noncomputable def ceilMass (M N : ℝ) : ℝ := (⌈N * M⌉₊ : ℝ) / M

theorem le_ceilMass {M : ℝ} (hM : 0 < M) (N : ℝ) : N ≤ ceilMass M N := by
  rw [ceilMass, le_div_iff₀ hM]; exact Nat.le_ceil _

theorem tendsto_ceilMass {M : ℝ} (hM : 0 < M) : Tendsto (ceilMass M) atTop atTop :=
  tendsto_atTop_mono (le_ceilMass hM) tendsto_id

/-- `(k/M)^{1/d} - N^{1/d} → 0` as `N → ∞`, for the smallest `k/M ≥ N`.  Here `d ≥ 2` is needed. -/
theorem tendsto_ceilMass_rpow_sub (hd : 2 ≤ d) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℝ => ceilMass M N ^ (1 / d : ℝ) - N ^ (1 / d : ℝ)) atTop (𝓝 0) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : Tendsto (fun N : ℝ => N ^ (-(1 - 1 / d) : ℝ) * (1 / d * (1 / M))) atTop (𝓝 0) := by
    have : (0 : ℝ) < 1 - 1 / d := by
      have : (1 : ℝ) / d ≤ 1 / 2 := by gcongr
      linarith
    simpa using (tendsto_rpow_neg_atTop this).mul_const (1 / d * (1 / M))
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact sub_nonneg.2 (Real.rpow_le_rpow hN.le (le_ceilMass hM N) (by positivity))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 : ceilMass M N ≤ N * (1 + 1 / (M * N)) := by
      rw [ceilMass, div_le_iff₀ hM]
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ N * M)).le.trans_eq ?_
      field_simp
    have h2 : ceilMass M N ^ (1 / d : ℝ) ≤ N ^ (1 / d : ℝ) * (1 + 1 / d * (1 / (M * N))) := by
      refine (Real.rpow_le_rpow (hN.le.trans (le_ceilMass hM N)) h1 (by positivity)).trans ?_
      rw [Real.mul_rpow hN.le (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : (1 : ℝ) / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact rpow_one_add_le_one_add_mul_self (by
        have : 0 ≤ 1 / (M * N) := by positivity
        linarith) (by positivity) h5
    have h3 : N ^ (1 / d : ℝ) = N ^ (-(1 - 1 / d) : ℝ) * N := by
      rw [← Real.rpow_add_one hN.ne']; congr 1; ring
    calc _ ≤ N ^ (1 / d : ℝ) * (1 / d * (1 / (M * N))) := by linarith
      _ = _ := by rw [h3]; field_simp

/-- The quotients `ℰ(ρ_N)/P(ρ_N)` at `N` and at the next number `k/M` differ by `o(1)`.  For
constant periodic densities this is true by convention: the quotient is `0/0 = 0` for them. -/
theorem tendsto_ratio_ceilMass_sub (hd : 2 ≤ d) (hρ : InClass g ρ) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N => ratio g ρ (ceilMass M N) - ratio g ρ N) atTop (𝓝 0) := by
  by_cases hne : ∃ x y, ρ x ≠ ρ y
  · have hP := energyP_pos hρ hne
    have hR := tendsto_ratio_sub' hd hρ hP
    have hm : Tendsto (fun N => mh g (potential ρ) (ceilMass M N ^ (-(1 / d) : ℝ)) -
        mh g (potential ρ) (N ^ (-(1 / d) : ℝ))) atTop (𝓝 0) := by
      refine AtomicUnits.tendsto_mh_sub hd (hρ.adm hd) ?_
      refine (tendsto_ceilMass_rpow_sub hd hM).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.rpow_neg hN.le, Real.rpow_neg (hN.le.trans (le_ceilMass hM N)), inv_inv, inv_inv]
    have h1 := ((hR.comp (tendsto_ceilMass hM)).sub hR).add (hm.div_const (energyP g ρ))
    rw [sub_zero, zero_div, add_zero] at h1
    refine h1.congr fun N => ?_
    simp only [Function.comp]
    ring
  · push Not at hne
    have h0 : ∀ N, 0 < N → ratio g ρ N = 0 := fun N hN => by
      rw [ratio, (const_energy hd hρ hne hN).1, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [h0 N hN, h0 _ (hN.trans_le (le_ceilMass hM N)), sub_zero]

theorem tendsto_natCast_div {M : ℝ} (hM : 0 < M) :
    Tendsto (fun k : ℕ => (k : ℝ) / M) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const hM

theorem tendsto_ceil_mul {M : ℝ} (hM : 0 < M) :
    Tendsto (fun N : ℝ => ⌈N * M⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_mul_const hM)

/-- **Remark 4.5**: integer particle numbers.  Let `ρ` be a density of one of the two classes and
`M > 0` (the mass of `ρ`).  The limit points of `ℰ(ρ_N)/P(ρ_N)` along the numbers `N = k/M`,
`k ∈ ℕ`, for which the number of particles `N M` is an integer, are the limit points along all
real `N`. -/
theorem integer_limitPoints (hd : 2 ≤ d) (hρ : InClass g ρ) {M : ℝ} (hM : 0 < M) :
    {L : ℝ | MapClusterPt L atTop fun k : ℕ => ratio g ρ (k / M)} = LimitPoints g ρ := by
  ext L
  refine ⟨fun hL => .of_comp (φ := fun k : ℕ => (k : ℝ) / M) (tendsto_natCast_div hM) hL,
    fun hL => .of_comp (φ := fun N : ℝ => ⌈N * M⌉₊) (tendsto_ceil_mul hM) ?_⟩
  refine AtomicUnits.mapClusterPt_of_sub (f := ratio g ρ) ?_ hL
  have h1 := (tendsto_ratio_ceilMass_sub hd hρ hM).neg
  rw [neg_zero] at h1
  exact h1.congr fun N => neg_sub _ _

/-- The mass of a density of the class, over `ℝ^d` or over the cell, is positive (and finite). -/
theorem InClass.integral_pos (hρ : InClass g ρ) :
    IntegrableOn ρ (g.cell d) ∧ 0 < ∫ x in g.cell d, ρ x := by
  have hi : IntegrableOn ρ (g.cell d) := by
    cases g with
    | whole => exact hρ.isH1Density.integrable.integrableOn
    | periodic Λ =>
      have hb : Bornology.IsBounded (Geom.cell d (.periodic Λ)) := Loc.isBounded_geomCell Λ
      exact (hρ.smooth.continuous.continuousOn.integrableOn_compact
        hb.isCompact_closure).mono_set subset_closure
  refine ⟨hi, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => (hρ.pos x).le) hi]
  have hs : Function.support ρ = univ := eq_univ_of_forall fun x => (hρ.pos x).ne'
  rw [hs, univ_inter]
  cases g with
  | whole => exact isOpen_univ.measure_pos volume univ_nonempty
  | periodic Λ =>
    have hΛ : 0 < Λ := hρ.geom.1
    have h1 : IsOpen (⋂ i : Fin d, (fun x : Pos d => x i) ⁻¹' Ioo 0 Λ) :=
      isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
    refine (h1.measure_pos volume ⟨WithLp.toLp 2 fun _ => Λ / 2, mem_iInter.2 fun i => ?_⟩).trans_le
      (measure_mono fun x hx i => ?_)
    · exact ⟨half_pos hΛ, half_lt_self hΛ⟩
    · exact ⟨(mem_iInter.1 hx i).1.le, (mem_iInter.1 hx i).2⟩

/-- The same with `M = ∫ ρ`, over `ℝ^d` or over the cell. -/
theorem integer_limitPoints_mass (hd : 2 ≤ d) (hρ : InClass g ρ) :
    {L : ℝ | MapClusterPt L atTop fun k : ℕ => ratio g ρ (k / ∫ x in g.cell d, ρ x)} =
      LimitPoints g ρ :=
  integer_limitPoints hd hρ hρ.integral_pos.2

/-- Whether the expected term is right can be seen along integer particle numbers. -/
theorem integer_expectedTerm_iff (hd : 2 ≤ d) (hρ : InClass g ρ) (hne : ∃ x y, ρ x ≠ ρ y) {M : ℝ}
    (hM : 0 < M) : ExpectedTerm g ρ ↔
      Tendsto (fun k : ℕ => ratio g ρ (k / M)) atTop (𝓝 (expectedCoeff d)) := by
  rw [expectedTerm_iff_ratio hd (.inr hρ) (energyP_pos hρ hne)]
  refine ⟨fun h => h.comp (tendsto_natCast_div hM), fun h => ?_⟩
  have h1 := (h.comp (tendsto_ceil_mul hM)).sub (tendsto_ratio_ceilMass_sub hd hρ hM)
  rw [sub_zero] at h1
  exact h1.congr fun N => sub_sub_cancel _ _

/-- The limit superior along integer particle numbers. -/
theorem integer_limsup (hd : 2 ≤ d) (hρ : InClass g ρ) {M : ℝ} (hM : 0 < M) :
    limsup (fun k : ℕ => ((ratio g ρ (k / M) : ℝ) : EReal)) atTop = limsupRatio g ρ := by
  have h1 := tendsto_natCast_div hM
  refine le_antisymm (limsup_le_limsup_of_le (f := map (fun k : ℕ => (k : ℝ) / M) atTop)
    (u := fun N => ((ratio g ρ N : ℝ) : EReal)) h1) (le_of_forall_lt fun a ha => ?_)
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨c, hbc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  have hbc' : 0 < c - b := sub_pos.2 (EReal.coe_lt_coe_iff.1 hbc)
  have h2 := frequently_lt_of_lt_limsup (by isBoundedDefault) hc
  have h3 := Metric.tendsto_nhds.1 (tendsto_ratio_ceilMass_sub hd hρ hM) _ hbc'
  have h4 : ∃ᶠ N in atTop, b < ratio g ρ ((⌈N * M⌉₊ : ℝ) / M) := by
    refine (h2.and_eventually h3).mono fun N hN => ?_
    have h5 := EReal.coe_lt_coe_iff.1 hN.1
    have h6 := (abs_lt.1 (by simpa [Real.dist_eq] using hN.2)).1
    change b < ratio g ρ (ceilMass M N)
    linarith
  have h7 : ∃ᶠ k : ℕ in atTop, b < ratio g ρ (k / M) := (tendsto_ceil_mul hM).frequently h4
  exact hab.trans_le (le_limsup_of_frequently_le (h7.mono fun k hk => EReal.coe_le_coe hk.le)
    (by isBoundedDefault))

end NextOrder

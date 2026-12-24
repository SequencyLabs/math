module

public import NextOrder.OneTheorem.Checks.AtomicEven

/-!
# Atomic units: an odd number of electrons

`2k+1` electrons with the density `ρ_N`; `σ = ρ/2`, `s = 1/∫ρ`.  Take `k+1` orbitals with spin up
and the density `(1+s/N) σ_N`, and `k` orbitals with spin down and the density `(1-s/N) σ_N`.  Their
numbers are `∫σ_{N+s}` and `∫σ_{N-s}`.  By a dilation the energies are given by `T_S(σ_{N±s})`, and
the main proposition is used for these two.  The leading terms of the two energies differ from that
of `T(σ_N)` by bounded numbers, and `m_h` is a uniformly continuous function of `1/h`.

* `shifted_of_main`: the energies at `N` and `N ± s`;
* `TS_sub_T_odd_of_main`: `T_S[ρ_N] - T[ρ_N] = o(N^{1/3})` for `ρ ∈ 𝒟` and an odd number of
  electrons;
* `TS_sub_T_isLittleO_of_main`: the same for every integer number.

The proof is that of `reviews/ONE-STATEMENT-lean.md`, appendix D.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos)
open NextOrder.Fourth.Atomic
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem.Atomic

variable {ρ : Pos 3 → ℝ}

/-! ## Two particle numbers with a bounded difference -/

/-- `N^a ((1+s/N)^p - 1) → 0` for `a < 1`. -/
theorem rpow_close {a p s : ℝ} (ha : a < 1) :
    Tendsto (fun N : ℝ => N ^ a * ((1 + s / N) ^ p - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => s / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : (fun y : ℝ => (1 + y) ^ p - 1) =O[𝓝 0] fun y : ℝ => y := by
    have h3 : HasDerivAt (fun y : ℝ => (1 + y) ^ p) (1 * p * (1 + 0) ^ (p - 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (.inl (by norm_num))
    simpa using h3.isBigO_sub
  have h3 := (isBigO_refl (fun N : ℝ => N ^ a) atTop).mul (h2.comp_tendsto h1)
  refine h3.trans_tendsto ?_
  have h4 : Tendsto (fun N : ℝ => s * N ^ (-(1 - a))) atTop (𝓝 (s * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul s
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply]
  rw [neg_sub, Real.rpow_sub_one hN.ne']
  ring

/-- **Two particle numbers with a bounded difference.**  Let `σ ∈ 𝒟`, and let `N → ∞` be such that
`(N+s) ∫σ` is an integer, with a fixed number `s`.  Then, with `q = (N+s)/N`,
`q^{2/3} T_S(σ_{N+s}) - T(σ_N) = B(σ) (q^{5/3} - 1) N + o(N^{1/3}) = o(N^{1/3})`.

The first term is `(5/3) s B(σ) + O(1/N)`, and `m_h` has nearly the same value at `N` and `N+s`. -/
theorem shifted_of_main (H : MainUpperBound) {σ : Pos 3 → ℝ} (h : ClassD σ) {s : ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hs : Tendsto (fun N => N + s) l (detAtTop .whole σ)) :
    (fun N : ℝ => ((N + s) / N) ^ (2 / 3 : ℝ) * energyTDet .whole (slow σ (N + s)) -
      energyT .whole (slow σ N)) =o[l] fun N : ℝ => N ^ (1 / 3 : ℝ) := by
  have hρ := h.inClass
  have hd : 2 ≤ 3 := by norm_num
  have x1 := (expansions_of_upper hd hρ (H 3 hd σ h)).2
  obtain ⟨-, -, x2, x3, -⟩ := expansionInN 3 hd .whole σ hρ
  rw [ExpansionDetInN] at x1
  have ee : (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  have ee' : (-(1 / (3 : ℕ)) : ℝ) = -(1 / 3) := by norm_num
  rw [ee, ee'] at x1 x2
  set c := expectedCoeff 3 * energyP .whole σ
  set m : ℝ → ℝ := fun N => mh .whole (potential σ) (N ^ (-(1 / 3) : ℝ)) with hm
  set A := orbitWeight .whole (potential σ)
  set B := energyB .whole σ
  have y1 := (x1.comp_tendsto hs).tendsto_div_nhds_zero
  have y2 := (x2.mono hl).tendsto_div_nhds_zero
  have hpos : ∀ᶠ N : ℝ in l, 0 < N ∧ 0 < N + s := Eventually.filter_mono hl
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop (-s)).mono fun N hN => by linarith))
  have q0 : Tendsto (fun N : ℝ => 1 + s / N) l (𝓝 1) := by
    have : Tendsto (fun N : ℝ => 1 + s / N) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).const_add 1
    rw [add_zero] at this
    exact this.mono_left hl
  have r1 := (rpow_close (a := 2 / 3) (p := 5 / 3) (s := s) (by norm_num)).mono_left hl
  -- `m_h` at the two places
  have r2 : Tendsto (fun N => m (N + s) - m N) l (𝓝 0) := by
    refine AtomicUnits.tendsto_mh_sub hd (hρ.adm hd) ?_
    refine ((rpow_close (a := 1 / 3) (p := 1 / 3) (s := s) (by norm_num)).mono_left hl).congr' ?_
    filter_upwards [hpos] with N hN
    rw [Real.rpow_neg hN.1.le, Real.rpow_neg hN.2.le, inv_inv, inv_inv, mul_sub, mul_one,
      ← Real.mul_rpow hN.1.le (by
        have := div_pos hN.2 hN.1
        rw [add_div, div_self hN.1.ne'] at this; exact this.le)]
    congr 2
    have := hN.1.ne'
    field_simp
  have r3 : Tendsto (fun N => (1 + s / N - 1) * (c + m N)) l (𝓝 0) := by
    have b : IsBoundedUnder (· ≤ ·) l fun N => ‖c + m N‖ := by
      refine isBoundedUnder_of_eventually_le (a := |c| + (|A| / 24 + |A| / 12)) ?_
      filter_upwards [hpos] with N hN
      obtain ⟨m1, m2⟩ := x3 _ (Real.rpow_pos_of_pos hN.1 (-(1 / 3) : ℝ))
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have a1 := le_abs_self A
      have a2 := abs_nonneg A
      have m1' : -A / 24 ≤ m N := m1
      have m2' : m N ≤ A / 12 := m2
      rw [abs_le]; constructor <;> linarith
    have z : Tendsto (fun N : ℝ => 1 + s / N - 1) l (𝓝 0) := by simpa using q0.sub_const 1
    exact z.zero_mul_isBoundedUnder_le b
  refine (isLittleO_iff_tendsto' (hpos.mono fun N hN h0 =>
    absurd h0 (Real.rpow_pos_of_pos hN.1 _).ne')).2 ?_
  have tot := ((((r1.const_mul B).add r3).add (q0.mul r2)).add (q0.mul y1)).sub y2
  simp only [mul_zero, add_zero, sub_zero] at tot
  refine tot.congr' ?_
  filter_upwards [hpos] with N hN
  obtain ⟨hN0, hN1⟩ := hN
  simp only [Function.comp_apply]
  have b1 : ∀ M : ℝ, 0 < M → energyB (slowGeom 3 .whole M) (slow σ M) = M * B := fun M hM =>
    (scaling_whole (by norm_num) σ hM).2.1
  rw [b1 _ hN0, b1 _ hN1]
  have g0 : ∀ M, slowGeom 3 .whole M = Geom.whole := fun _ => rfl
  simp only [g0]
  have e1 : 1 + s / N = (N + s) / N := by field_simp
  rw [e1]
  set q := (N + s) / N with hq
  have hq0 : 0 < q := div_pos hN1 hN0
  have e2 : N + s = q * N := by rw [hq]; field_simp
  have e3 : m (N + s) = mh .whole (potential σ) ((N + s) ^ (-(1 / 3) : ℝ)) := rfl
  have e4 : m N = mh .whole (potential σ) (N ^ (-(1 / 3) : ℝ)) := rfl
  rw [← e3, ← e4]
  generalize energyTDet .whole (slow σ (N + s)) = X
  generalize energyT .whole (slow σ N) = Y
  generalize m (N + s) = m₁
  generalize m N = m₂
  rw [e2, Real.mul_rpow hq0.le hN0.le]
  -- powers
  have p1 : N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have p2 : N = (N ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have p3 : q ^ (2 / 3 : ℝ) = (q ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have p4 : q = (q ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have p5 : q ^ (5 / 3 : ℝ) = (q ^ (1 / 3 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have t0 : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have u0 : 0 < q ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hq0 _
  rw [p1, p3, p5]
  set t := N ^ (1 / 3 : ℝ)
  set u := q ^ (1 / 3 : ℝ)
  rw [p4, p2]
  field_simp
  ring

/-! ## An odd number of electrons -/

/-- `N → ∞` through the real numbers for which the number `∫ρ_N` of electrons is odd. -/
def oddAtTop (ρ : Pos 3 → ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {N : ℝ | ∃ k : ℕ, ∫ x, scaled ρ N x = 2 * k + 1}

theorem natAtTop_eq (ρ : Pos 3 → ℝ) : natAtTop ρ = evenAtTop ρ ⊔ oddAtTop ρ := by
  rw [natAtTop, evenAtTop, oddAtTop, ← inf_sup_left, sup_principal]
  congr 2
  ext N
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact .inl ⟨j, by rw [hk]; push_cast; ring⟩
    · exact .inr ⟨j, by rw [hk]; push_cast; ring⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨2 * j, by rw [hj]; push_cast; ring⟩
    · exact ⟨2 * j + 1, by rw [hj]; push_cast; ring⟩

/-- `T_S(c σ_N) = c^{2/3} T_S(σ_{cN})`, by a dilation, and the two are finite together. -/
theorem energyTDet_mult_slow (σ : Pos 3 → ℝ) {c N : ℝ} (hc : 0 < c) (hN : 0 < N) :
    energyTDet .whole (mult c (slow σ N)) = c ^ (2 / 3 : ℝ) * energyTDet .whole (slow σ (c * N)) ∧
    (kineticDetE .whole (slow σ (c * N)) ≠ ⊤ → kineticDetE .whole (mult c (slow σ N)) ≠ ⊤) := by
  have h1 := kineticDetE_mult (d := 3) (by norm_num) (mult c σ) hN
  have h2 := kineticDetE_mult (d := 3) (by norm_num) σ (mul_pos hc hN)
  have e1 : mult N (mult c σ) = mult (c * N) σ := by funext x; simp only [mult]; ring
  have e2 : slow (mult c σ) N = mult c (slow σ N) := rfl
  rw [e1, h2, e2] at h1
  have hp : ∀ M : ℝ, 0 < M → (0 : ℝ) < (M ^ (1 / (3 : ℕ) : ℝ)) ^ 2 := fun M hM => by positivity
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _ (mul_pos hc hN)).le,
    ENNReal.toReal_ofReal (hp _ hN).le, Real.mul_rpow hc.le hN.le, mul_pow, mul_right_comm] at h3
  refine ⟨?_, fun hf ht => ?_⟩
  · have h4 : c ^ (2 / 3 : ℝ) = (c ^ (1 / (3 : ℕ) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    rw [h4]
    have := (hp _ hN).ne'
    exact mul_left_cancel₀ this (by rw [energyTDet, energyTDet, ← h3]; ring)
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hp _ hN)).ne'] at h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf h1

/-- `T_S[ρ_N] - T[ρ_N] = o(N^{1/3})` for an odd number of electrons.  For `2k+1` electrons take
`k+1` orbitals with spin up and the density `(k+1)/(2k+1) ρ_N`, and `k` orbitals with spin down and
the density `k/(2k+1) ρ_N`. -/
theorem TS_sub_T_odd_of_main (H : MainUpperBound) (h : ClassD ρ) :
    (fun N : ℝ => TS (scaled ρ N) - T (scaled ρ N))
      =o[oddAtTop ρ] fun N : ℝ => N ^ (1 / 3 : ℝ) := by
  have hσ := half h
  set σ := mult (1 / 2) ρ with hσd
  have hM : 0 < ∫ x, ρ x := h.inClass.mass_pos
  have hMσ : ∫ x, σ x = (∫ x, ρ x) / 2 := by
    rw [hσd]; simp only [mult]; rw [integral_const_mul]; ring
  set s : ℝ := 1 / ∫ x, ρ x with hs
  have hs0 : 0 < s := by positivity
  have hl : oddAtTop ρ ≤ atTop := inf_le_left
  have : (oddAtTop ρ).IsCountablyGenerated := by unfold oddAtTop; infer_instance
  have hodd : ∀ᶠ N in oddAtTop ρ, 2 * s < N ∧ ∃ k : ℕ, N * ∫ x, ρ x = 2 * k + 1 := by
    rw [oddAtTop, eventually_inf_principal]
    filter_upwards [eventually_gt_atTop (2 * s)] with N hN ⟨k, hk⟩
    exact ⟨hN, k, (AtomicUnits.integral_scaled ρ (by linarith)).symm.trans hk⟩
  have int1 : ∀ N : ℝ, 2 * s < N → (∃ k : ℕ, N * ∫ x, ρ x = 2 * k + 1) →
      Geom.whole.IntegerMass (slow σ (N + s)) ∧ Geom.whole.IntegerMass (slow σ (N + -s)) := by
    rintro N hN ⟨k, hk⟩
    have e : s * ∫ x, ρ x = 1 := by rw [hs]; field_simp
    refine ⟨(integerMass_slow_iff (by norm_num) hσ.inClass (by linarith)).2 ⟨k + 1, ?_⟩,
      (integerMass_slow_iff (by norm_num) hσ.inClass (by linarith)).2 ⟨k, ?_⟩⟩
    · rw [hMσ]; push_cast; linear_combination (1 / 2 : ℝ) * hk + (1 / 2 : ℝ) * e
    · rw [hMσ]; linear_combination (1 / 2 : ℝ) * hk - (1 / 2 : ℝ) * e
  have lim : ∀ r : ℝ, (∀ᶠ N in oddAtTop ρ, Geom.whole.IntegerMass (slow σ (N + r))) →
      Tendsto (fun N => N + r) (oddAtTop ρ) (detAtTop .whole σ) := fun r hr =>
    tendsto_inf.2 ⟨(tendsto_atTop_add_const_right _ r tendsto_id).mono_left hl,
      tendsto_principal.2 hr⟩
  have L1 := shifted_of_main H hσ hl (lim s (hodd.mono fun N hN => (int1 N hN.1 hN.2).1))
  have L2 := shifted_of_main H hσ hl (lim (-s) (hodd.mono fun N hN => (int1 N hN.1 hN.2).2))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) ((L1.add L2).const_mul_left (1 / 2))
  filter_upwards [hodd] with N ⟨hN, hk⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨i1, i2⟩ := int1 N hN hk
  have a1 : 0 < N + s := by linarith
  have a2 : 0 < N + -s := by linarith
  have c1 : 0 < (N + s) / N := div_pos a1 hN0
  have c2 : 0 < (N + -s) / N := div_pos a2 hN0
  have fin := ((finiteDet 3 (by norm_num) _).2 hσ.inClass).1
  obtain ⟨d1, d2⟩ := energyTDet_mult_slow σ c1 hN0
  obtain ⟨d3, d4⟩ := energyTDet_mult_slow σ c2 hN0
  rw [div_mul_cancel₀ _ hN0.ne'] at d1 d2 d3 d4
  have f1 := d2 (fin _ a1 i1)
  have f2 := d4 (fin _ a2 i2)
  have sum : ∀ x, mult ((N + s) / N) (slow σ N) x + mult ((N + -s) / N) (slow σ N) x =
      scaled ρ N x := fun x => by
    have e1 : slow σ N = mult (1 / 2) (scaled ρ N) := AtomicUnits.slow_half ρ hN0
    simp only [e1, mult]
    field_simp
    ring
  have up := TSInf_le_add sum
  have f3 : 2⁻¹ * kineticDetE .whole (mult ((N + s) / N) (slow σ N)) +
      2⁻¹ * kineticDetE .whole (mult ((N + -s) / N) (slow σ N)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) f1, ENNReal.mul_ne_top (by simp) f2⟩
  have up' := ENNReal.toReal_mono f3 up
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) f1) (ENNReal.mul_ne_top (by simp) f2),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at up'
  change TS (scaled ρ N) ≤ _ * energyTDet .whole _ + _ * energyTDet .whole _ at up'
  rw [d1, d3] at up'
  have lo : T (scaled ρ N) ≤ TS (scaled ρ N) :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top f3 up) (Fourth.Det.TInf_le_TSInf _)
  have eT : T (scaled ρ N) = energyT .whole (slow σ N) := by
    rw [T_eq]; exact AtomicUnits.T_scaled (regular h) hN0
  rw [one_mul, Real.norm_of_nonneg (sub_nonneg.2 lo), Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [eT]
  norm_num at up' ⊢
  linarith

/-- **The second term of `T_S[ρ_N]` is that of `T[ρ_N]`**, for every integer number of electrons. -/
theorem TS_sub_T_isLittleO_of_main (H : MainUpperBound) (h : ClassD ρ) :
    (fun N : ℝ => TS (scaled ρ N) - T (scaled ρ N))
      =o[natAtTop ρ] fun N : ℝ => N ^ (1 / 3 : ℝ) := by
  rw [natAtTop_eq, isLittleO_sup]
  exact ⟨TS_sub_T_even_of_main H h, TS_sub_T_odd_of_main H h⟩

end NextOrder.OneTheorem.Atomic

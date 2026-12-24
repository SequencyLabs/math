module

public import NextOrder.Fourth.Gauss.ZeroCount

/-!
# The sum over the radial quantum number (S1)

`∫_δ^1 cnt dκ = ∫_δ^{κ_max} ⌊U⌋ dκ` with the phase function `U` of `PhaseFunction.lean`.  By
`integral_floor` it is `∫ (U - 1/2)`, plus two terms with `B₂`, plus `O(s^{-2} (log s)^{K'})`.  At
`κ_max` the term with `B₂` cancels `Ξ(κ_max)/s`, because `24 J Ξ = 1` there.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

namespace G4

/-! ### The Bernoulli functions -/

theorem abs_bern2_le (x : ℝ) : |bern2 x| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  rw [bern2, abs_le]
  constructor <;> nlinarith

theorem abs_bern3_le (x : ℝ) : |bern3 x| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have e : bern3 x = Int.fract x * (1 - Int.fract x) * (1 / 2 - Int.fract x) := by
    rw [bern3]; ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg h0 (by linarith))]
  have a1 : Int.fract x * (1 - Int.fract x) ≤ 1 := by nlinarith
  have a2 : |1 / 2 - Int.fract x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (1 / 2 - Int.fract x), mul_nonneg h0 (sub_nonneg.2 h1)]

theorem bern2_half {e : ℝ} (he : |e| < 1 / 2) : bern2 (1 / 2 + e) = e ^ 2 - 1 / 12 := by
  rw [abs_lt] at he
  rw [bern2, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; ring

/-- `B₂` is Lipschitz with the constant `1`. -/
theorem bern2_lipschitz (x y : ℝ) : |bern2 x - bern2 y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (not_le.1 hxy).le
  rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
  have u0 := Int.fract_nonneg x
  have u1 := (Int.fract_lt_one x).le
  have v0 := Int.fract_nonneg y
  have v1 := (Int.fract_lt_one y).le
  have ex := Int.floor_add_fract x
  have ey := Int.floor_add_fract y
  simp only [bern2]
  set u := Int.fract x
  set v := Int.fract y
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_le_floor hxy
  rcases eq_or_lt_of_le hf with h | h
  · have hd : y - x = v - u := by
      have : (⌊x⌋ : ℝ) = ⌊y⌋ := by exact_mod_cast h
      linarith
    rw [hd, abs_le]
    have : 0 ≤ v - u := by linarith
    constructor <;> nlinarith
  · have h' : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    have hd : 1 + v - u ≤ y - x := by linarith
    refine le_trans ?_ hd
    rw [abs_le]
    constructor <;> nlinarith

/-! ### Integrability -/

/-- The integer part of the phase function is integrable between `δ` and the largest energy. -/
theorem intervalIntegrable_floor {U : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hU : ContinuousOn U (Icc a b)) :
    IntervalIntegrable (fun x => (⌊U x⌋₊ : ℝ)) volume a b := by
  have hi : IntervalIntegrable U volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  refine hi.mono_fun ?_ (Eventually.of_forall fun x => ?_)
  · rw [uIoc_of_le hab]
    exact ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
      Nat.measurable_floor).comp_aemeasurable ((hU.mono Ioc_subset_Icc_self).aemeasurable
        measurableSet_Ioc) |>.aestronglyMeasurable
  · beta_reduce
    rcases le_total 0 (U x) with h | h
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h]
      exact Nat.floor_le h
    · rw [Nat.floor_of_nonpos h]; simp

theorem continuousOn_UU (K : ℕ) {s lam : ℝ} (hs : 1 ≤ s) (hl : 0 ≤ lam) (hl1 : lam < 1) :
    ContinuousOn (fun κ => UU K s κ lam) (Icc (del s) (kmax lam)) := fun κ hκ => by
  have hs0 : 0 < s := by linarith
  exact (hasDerivAt_UU ((del_pos hs0).trans_le hκ.1) (by linarith [hκ.2, kmax_le_one hl]) hl hl1 K
    hs0).continuousAt.continuousWithinAt

/-- The integral of `cnt` stops at the largest energy. -/
theorem cnt_split (K : ℕ) {s ν : ℝ} (hs : 1 ≤ s) (h : del s < kmax ((ν / s) ^ 2)) :
    IntervalIntegrable (fun κ => cnt K s κ ν) volume (del s) 1 ∧
    ∫ κ in del s..1, cnt K s κ ν =
      ∫ κ in del s..kmax ((ν / s) ^ 2), (⌊UU K s κ ((ν / s) ^ 2)⌋₊ : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hl : 0 ≤ (ν / s) ^ 2 := sq_nonneg _
  have hl1 : (ν / s) ^ 2 < 1 := (lt_exp_of_lt_kmax (del_pos hs0) hl h).trans
    (by rw [Real.exp_lt_one_iff]; norm_num)
  have hb := kmax_le_one hl
  have e1 : EqOn (fun κ => (⌊UU K s κ ((ν / s) ^ 2)⌋₊ : ℝ)) (fun κ => cnt K s κ ν)
      (uIoo (del s) (kmax ((ν / s) ^ 2))) := fun κ hκ => by
    rw [uIoo_of_le h.le] at hκ
    exact (cnt_eq K hκ.2).symm
  have e2 : EqOn (fun _ => (0 : ℝ)) (fun κ => cnt K s κ ν) (uIoo (kmax ((ν / s) ^ 2)) 1) :=
    fun κ hκ => by
      rw [uIoo_of_le hb] at hκ
      simp only
      rw [cnt, ite_eq_right (not_lt.2 hκ.1.le)]
  have i1 : IntervalIntegrable (fun κ => cnt K s κ ν) volume (del s) (kmax ((ν / s) ^ 2)) :=
    (intervalIntegrable_floor h.le (continuousOn_UU K hs hl hl1)).congr_uIoo e1
  have i2 : IntervalIntegrable (fun κ => cnt K s κ ν) volume (kmax ((ν / s) ^ 2)) 1 :=
    intervalIntegrable_const.congr_uIoo e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2]
  simp

/-! ### Algebra at one energy -/

section Point

variable {s q E j u : ℝ} (hs : 1 ≤ s) (hq : 0 < q) (hE : 1 ≤ E) (hsq : 1 ≤ s * q)
  (h3 : s / (E * q) ≤ -u)
include hs hq hE h3

theorem inv_U1_le : |1 / u| ≤ E * q / s := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < s / (E * q) := by positivity
  have hu : u < 0 := by linarith
  rw [abs_div, abs_one, abs_of_neg hu]
  calc 1 / -u ≤ 1 / (s / (E * q)) := by gcongr
    _ = _ := by rw [one_div_div]

include hsq in
theorem inv_U1_diff (h1 : |u + j| ≤ E / (s * q ^ 3)) (h2 : s / (E * q) ≤ j) :
    |1 / u + 1 / j| ≤ E ^ 3 / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < s / (E * q) := by positivity
  have hu : u < 0 := by linarith
  have hj : 0 < j := by linarith
  have a1 := inv_U1_le hs hq hE h3
  have a2 : 1 / j ≤ E * q / s := by
    calc 1 / j ≤ 1 / (s / (E * q)) := by gcongr
      _ = _ := by rw [one_div_div]
  have e : 1 / u + 1 / j = (u + j) * (1 / u) * (1 / j) := by
    have := hu.ne; have := hj.ne'; field_simp; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / j)]
  calc |u + j| * |1 / u| * (1 / j) ≤ E / (s * q ^ 3) * (E * q / s) * (E * q / s) := by gcongr
    _ = E ^ 3 / (s ^ 2 * (s * q)) := by field_simp
    _ ≤ E ^ 3 / (s ^ 2 * 1) := by gcongr
    _ = _ := by rw [mul_one]

/-- `k = -U''/U'^3`. -/
theorem k_le {w : ℝ} (h4 : |w| ≤ E * s / q ^ 3) : |-w / u ^ 3| ≤ E ^ 4 / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have a1 := inv_U1_le hs hq hE h3
  have e : -w / u ^ 3 = -(w * (1 / u) ^ 3) := by ring
  rw [e, abs_neg, abs_mul, abs_pow]
  calc |w| * |1 / u| ^ 3 ≤ E * s / q ^ 3 * (E * q / s) ^ 3 := by gcongr
    _ = _ := by field_simp

/-- `k' = -U'''/U'^3 + 3 U''^2/U'^4`. -/
theorem k1_le {w v : ℝ} (h4 : |w| ≤ E * s / q ^ 3) (h5 : |v| ≤ E * s / q ^ 5) :
    |-v / u ^ 3 + 3 * w ^ 2 / u ^ 4| ≤ 4 * E ^ 6 / s ^ 2 * (1 / q ^ 2) := by
  have hs0 : 0 < s := by linarith
  have a1 := inv_U1_le hs hq hE h3
  have b1 : |-v / u ^ 3| ≤ E ^ 4 / s ^ 2 * (1 / q ^ 2) := by
    have e : -v / u ^ 3 = -(v * (1 / u) ^ 3) := by ring
    rw [e, abs_neg, abs_mul, abs_pow]
    calc |v| * |1 / u| ^ 3 ≤ E * s / q ^ 5 * (E * q / s) ^ 3 := by gcongr
      _ = _ := by field_simp
  have b2 : |3 * w ^ 2 / u ^ 4| ≤ 3 * (E ^ 6 / s ^ 2 * (1 / q ^ 2)) := by
    have e : 3 * w ^ 2 / u ^ 4 = 3 * (w ^ 2 * (1 / u) ^ 4) := by ring
    rw [e, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * (|w| ^ 2 * |1 / u| ^ 4) ≤ 3 * ((E * s / q ^ 3) ^ 2 * (E * q / s) ^ 4) := by gcongr
      _ = _ := by field_simp
  have b3 : E ^ 4 / s ^ 2 * (1 / q ^ 2) ≤ E ^ 6 / s ^ 2 * (1 / q ^ 2) := by
    gcongr
    norm_num
  calc _ ≤ |-v / u ^ 3| + |3 * w ^ 2 / u ^ 4| := abs_add_le _ _
    _ ≤ E ^ 6 / s ^ 2 * (1 / q ^ 2) + 3 * (E ^ 6 / s ^ 2 * (1 / q ^ 2)) :=
      add_le_add (b1.trans b3) b2
    _ = _ := by ring

include hsq in
/-- **The bottom of the well**: the term with `B₂` cancels `Ξ/s`, because `24 J Ξ = 1`. -/
theorem bottom_le {J x e : ℝ} (h1 : |u + s * J| ≤ E / (s * q ^ 3)) (h2 : s / (E * q) ≤ s * J)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 2) (he : |e| ≤ E / (s * q)) (hE2 : 2 * E < s * q)
    (hx : 24 * J * x = 1) : |x / s - bern2 (1 / 2 + e) * (1 / u) / 2| ≤ 5 * (E ^ 3 / s ^ 2) := by
  have hs0 : 0 < s := by linarith
  have a1 := inv_U1_le hs hq hE h3
  have a2 := inv_U1_diff hs hq hE hsq h3 h1 h2
  have he1 : |e| < 1 / 2 := he.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have he2 : |e| ≤ 2 * E / s := by
    refine he.trans ?_
    rw [div_le_div_iff₀ (by positivity) hs0]
    nlinarith [mul_pos (by linarith : 0 < E) hs0]
  have hJ : J ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
  have hx' : x / s = 1 / 24 * (1 / (s * J)) := by
    have : x = 1 / (24 * J) := by rw [eq_div_iff (by simpa using hJ)]; linarith
    rw [this]; field_simp
  rw [bern2_half he1, hx']
  have e1 : 1 / 24 * (1 / (s * J)) - (e ^ 2 - 1 / 12) * (1 / u) / 2 =
      1 / 24 * (1 / u + 1 / (s * J)) - e ^ 2 * (1 / u) / 2 := by ring
  have a3 : |1 / 24 * (1 / u + 1 / (s * J))| ≤ E ^ 3 / s ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
    have : 0 ≤ |1 / u + 1 / (s * J)| := abs_nonneg _
    linarith
  have a4 : |1 / u| ≤ 2 * E := by
    refine a1.trans ?_
    rw [div_le_iff₀ hs0]
    nlinarith [mul_pos (by linarith : 0 < E) hs0]
  have a5 : |e ^ 2 * (1 / u) / 2| ≤ 4 * (E ^ 3 / s ^ 2) := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |e| ^ 2 * |1 / u| / 2 ≤ (2 * E / s) ^ 2 * (2 * E) / 2 := by gcongr
      _ = _ := by field_simp; ring
  rw [e1]
  calc _ ≤ |1 / 24 * (1 / u + 1 / (s * J))| + |e ^ 2 * (1 / u) / 2| := abs_sub _ _
    _ ≤ E ^ 3 / s ^ 2 + 4 * (E ^ 3 / s ^ 2) := add_le_add a3 a5
    _ = _ := by ring

include hsq in
/-- The term with `B₂` at the lower end of the energies. -/
theorem top_le {J y e : ℝ} (h1 : |u + s * J| ≤ E / (s * q ^ 3)) (h2 : s / (E * q) ≤ s * J)
    (he : |e| ≤ E / (s * q)) :
    |bern2 (y + e) * (1 / u) / 2 + bern2 y / (2 * s * J)| ≤ 2 * (E ^ 3 / s ^ 2) := by
  have hs0 : 0 < s := by linarith
  have a1 := inv_U1_le hs hq hE h3
  have a2 := inv_U1_diff hs hq hE hsq h3 h1 h2
  have b1 := (bern2_lipschitz (y + e) y).trans_eq (by rw [add_sub_cancel_left])
  have e1 : bern2 (y + e) * (1 / u) / 2 + bern2 y / (2 * s * J) =
      (bern2 (y + e) - bern2 y) * (1 / u) / 2 + bern2 y * (1 / u + 1 / (s * J)) / 2 := by
    rw [show bern2 y / (2 * s * J) = bern2 y * (1 / (s * J)) / 2 by ring]; ring
  have a3 : |(bern2 (y + e) - bern2 y) * (1 / u) / 2| ≤ E ^ 3 / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |bern2 (y + e) - bern2 y| * |1 / u| / 2 ≤ E / (s * q) * (E * q / s) / 1 := by
          gcongr
          · exact b1.trans he
          · norm_num
      _ = E ^ 2 / s ^ 2 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  have a4 : |bern2 y * (1 / u + 1 / (s * J)) / 2| ≤ E ^ 3 / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |bern2 y| * |1 / u + 1 / (s * J)| / 2 ≤ 1 * (E ^ 3 / s ^ 2) / 1 := by
          gcongr
          · exact abs_bern2_le y
          · norm_num
      _ = _ := by ring
  rw [e1]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ E ^ 3 / s ^ 2 + E ^ 3 / s ^ 2 := add_le_add a3 a4
    _ = _ := by ring

end Point

/-- `∫_δ^{κ_max} dκ/κ ≤ 2 log s`. -/
theorem integral_inv_le {s b : ℝ} (hs : 1 ≤ s) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∫ κ in del s..b, κ⁻¹ ≤ 2 * Real.log s := by
  have hs0 : 0 < s := by linarith
  have hd := del_pos hs0
  rw [integral_inv_of_pos hd hb, Real.log_div hb.ne' hd.ne', del, Real.log_rpow hs0]
  linarith [Real.log_nonpos hb.le hb1, Real.log_nonneg hs]

/-- The sum of the errors in `kappa_sum`. -/
theorem combine {A Xa Xb R Bb Ba Kb Ka I T P : ℝ} (tb : |Xb - Bb / 2| ≤ 5 * P)
    (ta : |Ba / 2 + T| ≤ 2 * P) (hR : |R| ≤ 2 * P) (hb : |Kb| ≤ P) (ha : |Ka| ≤ P)
    (hI : |I| ≤ 8 * P) :
    |A + (Xb - Xa) + R - (Bb - Ba) / 2 + (Kb - Ka) / 6 - 1 / 6 * I - (A - Xa - T)| ≤ 12 * P := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hb
  rw [abs_le] at tb ta hR hb ha hI ⊢
  constructor <;> linarith [tb.1, tb.2, ta.1, ta.2, hR.1, hR.2, hI.1, hI.2, hb.1, hb.2, ha.1, ha.2]

end G4

/-- `κ ↦ cnt K s κ ν` is integrable. -/
theorem intervalIntegrable_cnt (K : ℕ) : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ ν ≥ 0,
    IntervalIntegrable (fun κ => cnt K s κ ν) volume (del s) 1 := by
  refine ⟨1, fun s hs ν _ => ?_⟩
  by_cases h : del s < kmax ((ν / s) ^ 2)
  · exact (G4.cnt_split K hs h).1
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun κ hκ => ?_
    rw [uIoc_of_le (G4.del_le_one hs)] at hκ
    rw [cnt, ite_eq_right (not_lt.2 ((not_lt.1 h).trans hκ.1.le))]

/-- S1.  The sum over the radial quantum number. -/
theorem kappa_sum (K : ℕ) : ∃ (C : ℝ) (K' : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, ∀ ν ≥ 0,
    del s < kmax ((ν / s) ^ 2) →
    |(∫ κ in del s..1, cnt K s κ ν) - (s * aa (del s) ((ν / s) ^ 2) -
      xi (del s) ((ν / s) ^ 2) / s -
      bern2 (1 / 2 + s * act (del s) ((ν / s) ^ 2)) / (2 * s * jac (del s) ((ν / s) ^ 2)))| ≤
      C * s ^ (-2 : ℝ) * Real.log s ^ K' := by
  obtain ⟨B, hB, N, hN, s₀, hs₀, H⟩ := G4.phase_bounds K
  obtain ⟨s₁, _, HA⟩ := G4.UU_anti K
  refine ⟨12 * B ^ 7, N * 7, max s₀ s₁, fun s hs ν _ hab => ?_⟩
  replace HA := HA s ((le_max_right _ _).trans hs)
  replace hs := (le_max_left _ _).trans hs
  rw [(G4.cnt_split K ((by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ s)) hab).2]
  have hl : 0 ≤ (ν / s) ^ 2 := sq_nonneg _
  generalize (ν / s) ^ 2 = lam at hab hl ⊢
  have hs1 : Real.exp 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hs1' : 1 ≤ s := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha0 := G4.del_pos hs0
  have hl1 := (G4.lt_exp_of_lt_kmax ha0 hl hab).le
  have hlam : lam < 1 := hl1.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hb1 := kmax_le_one hl
  have hb0 : 0 < kmax lam := ha0.trans hab
  have HB := H s hs
  -- one number for all bounds
  obtain ⟨E, hE⟩ : ∃ E, E = B * Real.log s ^ N := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hlog)
  have hE0 : 0 < E := by linarith
  have hEK : Real.log s ^ K * Real.log s ≤ E := by
    rw [← pow_succ, hE]
    calc Real.log s ^ (K + 1) ≤ Real.log s ^ N := pow_le_pow_right₀ hlog hN
      _ ≤ B * Real.log s ^ N := le_mul_of_one_le_left (by positivity) hB
  have hEl : Real.log s ≤ E :=
    (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hlog)).trans hEK
  simp only [← hE] at HB
  have HB' (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) := HB κ lam hl hl1 hκ.1 hκ.2
  have hpos (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : 0 < κ := ha0.trans_le hκ.1
  have hlt (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : κ < 2 := by linarith [hκ.2]
  have hq (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : 0 < √(κ + lam) :=
    Real.sqrt_pos.2 (by linarith [hpos κ hκ])
  have hsq (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : 1 ≤ s * √(κ + lam) := by
    linarith [(HB' κ hκ).2.2.2.2.2.2]
  have hneg (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : G4.U1 K s κ lam < 0 := by
    have h1 := (HB' κ hκ).2.2.1
    have h2 := hq κ hκ
    have h3 : 0 < s / (E * √(κ + lam)) := by positivity
    linarith
  have dU (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) :=
    G4.hasDerivAt_UU (hpos κ hκ) (hlt κ hκ) hl hlam K hs0
  have dU1 (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) :=
    G4.hasDerivAt_U1 (hpos κ hκ) (hlt κ hκ) hl hlam K s
  have dU2 (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) :=
    G4.hasDerivAt_U2 (hpos κ hκ) (hlt κ hκ) hl hlam K s
  have cU1 : ContinuousOn (fun κ => G4.U1 K s κ lam) (Icc (del s) (kmax lam)) :=
    fun κ hκ => (dU1 κ hκ).continuousAt.continuousWithinAt
  have cU2 : ContinuousOn (fun κ => G4.U2 K s κ lam) (Icc (del s) (kmax lam)) :=
    fun κ hκ => (dU2 κ hκ).continuousAt.continuousWithinAt
  have cU3 : ContinuousOn (fun κ => G4.U3 K s κ lam) (Icc (del s) (kmax lam)) :=
    fun κ hκ => (G4.continuousAt_U3 (hpos κ hκ) (hlt κ hκ) hl hlam K s).continuousWithinAt
  -- integration of the integer part
  have key := integral_floor hab.le (U := fun κ => G4.UU K s κ lam)
    (U₁ := fun κ => G4.U1 K s κ lam) (r := fun κ => 1 / G4.U1 K s κ lam)
    (r₁ := fun κ => -G4.U2 K s κ lam / G4.U1 K s κ lam ^ 2)
    (k := fun κ => -G4.U2 K s κ lam / G4.U1 K s κ lam ^ 3)
    (k₁ := fun κ => -G4.U3 K s κ lam / G4.U1 K s κ lam ^ 3 +
      3 * G4.U2 K s κ lam ^ 2 / G4.U1 K s κ lam ^ 4)
    dU hneg cU1 (fun _ _ => rfl)
    (fun κ hκ => by
      simp only [one_div]
      exact (dU1 κ hκ).inv (hneg κ hκ).ne)
    (fun κ hκ => by have := (hneg κ hκ).ne; field_simp)
    (fun κ hκ => by
      have h0 := (hneg κ hκ).ne
      refine ((dU2 κ hκ).neg.div ((dU1 κ hκ).pow 3) (pow_ne_zero 3 h0)).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.neg_apply]
      field_simp
      ring)
    (cU2.neg.div (cU1.pow 2) fun κ hκ => pow_ne_zero 2 (hneg κ hκ).ne)
    ((cU3.neg.div (cU1.pow 3) fun κ hκ => pow_ne_zero 3 (hneg κ hκ).ne).add
      ((continuousOn_const.mul (cU2.pow 2)).div (cU1.pow 4)
        fun κ hκ => pow_ne_zero 4 (hneg κ hκ).ne))
  -- the two ends
  have ma : del s ∈ Icc (del s) (kmax lam) := ⟨le_rfl, hab.le⟩
  have mb : kmax lam ∈ Icc (del s) (kmax lam) := ⟨hab.le, le_rfl⟩
  obtain ⟨hb, hbx⟩ := bottom hl hb0
  have a1 := HB' _ ma
  have b1 := HB' _ mb
  have hUa : G4.UU K s (del s) lam = 1 / 2 + s * act (del s) lam +
      (act2 (del s) lam / s + err K s (del s) lam) := by rw [G4.UU]; ring
  have hUb : G4.UU K s (kmax lam) lam = 1 / 2 +
      (act2 (kmax lam) lam / s + err K s (kmax lam) lam) := by rw [G4.UU, hb]; ring
  have qb1 : 1 / 2 ≤ √(kmax lam + lam) := by
    apply Real.le_sqrt_of_sq_le
    have := kmax_facts.2.2.1 lam ⟨hl, G4.lt_exp_of_lt_kmax ha0 hl hab⟩
    linarith
  have qb2 : √(kmax lam + lam) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have tb := G4.bottom_le hs1' (hq _ mb) hE1 (hsq _ mb) b1.2.2.1 b1.1 b1.2.1 qb1 qb2
    b1.2.2.2.2.2.1 b1.2.2.2.2.2.2 hbx
  have ta := G4.top_le (y := 1 / 2 + s * act (del s) lam) hs1' (hq _ ma) hE1 (hsq _ ma)
    a1.2.2.1 a1.1 a1.2.1 a1.2.2.2.2.2.1
  rw [← hUa] at ta
  rw [← hUb] at tb
  have kb := G4.k_le hs1' (hq _ mb) hE1 b1.2.2.1 b1.2.2.2.1
  have ka := G4.k_le hs1' (hq _ ma) hE1 a1.2.2.1 a1.2.2.2.1
  -- the phase function is positive
  have hU0 (κ : ℝ) (hκ : κ ∈ Icc (del s) (kmax lam)) : 0 ≤ G4.UU K s κ lam := by
    refine le_trans ?_ (HA lam hl hl1 hκ mb hκ.2)
    simp only [hUb]
    have h1 := b1.2.2.2.2.2.1
    have h2 : E / (s * √(kmax lam + lam)) ≤ 1 / 2 := by
      have := hsq _ mb
      rw [div_le_iff₀ (by linarith)]; linarith [b1.2.2.2.2.2.2]
    linarith [(abs_le.1 h1).1]
  have hfl : ∫ κ in del s..kmax lam, (⌊G4.UU K s κ lam⌋₊ : ℝ) =
      ∫ κ in del s..kmax lam, (⌊G4.UU K s κ lam⌋ : ℝ) := by
    refine intervalIntegral.integral_congr fun κ hκ => ?_
    rw [uIcc_of_le hab.le] at hκ
    exact natCast_floor_eq_intCast_floor (hU0 κ hκ)
  -- the smooth integral
  have hIcc : uIcc (del s) (kmax lam) = Icc (del s) (kmax lam) := uIcc_of_le hab.le
  have iact : IntervalIntegrable (fun κ => act κ lam) volume (del s) (kmax lam) :=
    ContinuousOn.intervalIntegrable (by
      rw [hIcc]
      exact fun κ hκ => (G4.hasDerivAt_act (hpos κ hκ) (hlt κ hκ) hl
        hlam).continuousAt.continuousWithinAt)
  have iact2 : IntervalIntegrable (fun κ => act2 κ lam) volume (del s) (kmax lam) :=
    ContinuousOn.intervalIntegrable (by
      rw [hIcc]
      exact fun κ hκ => (G4.hasDerivAt_act2 (hpos κ hκ) (hlt κ hκ) hl
        hlam).continuousAt.continuousWithinAt)
  have iinv : IntervalIntegrable (fun κ : ℝ => κ⁻¹) volume (del s) (kmax lam) :=
    ContinuousOn.intervalIntegrable (by
      rw [hIcc]
      exact continuousOn_id.inv₀ fun κ hκ => (hpos κ hκ).ne')
  have ierr : IntervalIntegrable (fun κ => err K s κ lam) volume (del s) (kmax lam) :=
    ContinuousOn.intervalIntegrable (by
      rw [hIcc]
      simp only [G4.err_eq K hs0]
      exact continuousOn_const.div (by fun_prop) fun κ hκ => by linarith [hpos κ hκ])
  have h2l := G4.integral_inv_le hs1' hb0 hb1
  have hinv0 : 0 ≤ ∫ κ in del s..kmax lam, κ⁻¹ :=
    intervalIntegral.integral_nonneg hab.le fun κ hκ => (inv_pos.2 (hpos κ hκ)).le
  have eact2 : ∫ κ in del s..kmax lam, act2 κ lam = xi (kmax lam) lam - xi (del s) lam :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun κ => xi κ lam) (fun κ hκ => by
      rw [hIcc] at hκ
      exact xi_deriv (hpos κ hκ) (hlt κ hκ) hl hlam) iact2
  have eU : ∫ κ in del s..kmax lam, (G4.UU K s κ lam - 1 / 2) = s * aa (del s) lam +
      (xi (kmax lam) lam - xi (del s) lam) / s + ∫ κ in del s..kmax lam, err K s κ lam := by
    have e : (fun κ => G4.UU K s κ lam - 1 / 2) =
        fun κ => s * act κ lam + act2 κ lam / s + err K s κ lam := by
      funext κ; rw [G4.UU]; ring
    rw [e, intervalIntegral.integral_add ((iact.const_mul s).add (iact2.div_const s)) ierr,
      intervalIntegral.integral_add (iact.const_mul s) (iact2.div_const s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, eact2, aa,
      max_eq_right hab.le]
  have hR : |∫ κ in del s..kmax lam, err K s κ lam| ≤ 2 * (E / s ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab.le
      (g := fun κ => Real.log s ^ K / s ^ 2 * κ⁻¹) (Eventually.of_forall fun κ hκ => ?_)
      (iinv.const_mul _)).trans ?_
    · have hκ' := Ioc_subset_Icc_self hκ
      have h0 := hpos κ hκ'
      rw [G4.err_eq K hs0, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      gcongr
      linarith
    · rw [intervalIntegral.integral_const_mul]
      calc Real.log s ^ K / s ^ 2 * ∫ κ in del s..kmax lam, κ⁻¹ ≤
          Real.log s ^ K / s ^ 2 * (2 * Real.log s) := by gcongr
        _ = 2 * (Real.log s ^ K * Real.log s / s ^ 2) := by ring
        _ ≤ _ := by gcongr
  have hI : |∫ κ in del s..kmax lam, bern3 (G4.UU K s κ lam) *
      (-G4.U3 K s κ lam / G4.U1 K s κ lam ^ 3 + 3 * G4.U2 K s κ lam ^ 2 / G4.U1 K s κ lam ^ 4)| ≤
      8 * (E ^ 7 / s ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab.le
      (g := fun κ => 4 * E ^ 6 / s ^ 2 * κ⁻¹) (Eventually.of_forall fun κ hκ => ?_)
      (iinv.const_mul _)).trans ?_
    · have hκ' := Ioc_subset_Icc_self hκ
      have h0 := hpos κ hκ'
      have h1 := HB' κ hκ'
      have h2 := G4.k1_le hs1' (hq κ hκ') hE1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
      rw [Real.sq_sqrt (by linarith)] at h2
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * (4 * E ^ 6 / s ^ 2 * (1 / (κ + lam))) := by
            gcongr
            exact G4.abs_bern3_le _
        _ ≤ 4 * E ^ 6 / s ^ 2 * κ⁻¹ := by
            rw [one_mul, one_div]
            gcongr
            linarith
    · rw [intervalIntegral.integral_const_mul]
      calc 4 * E ^ 6 / s ^ 2 * ∫ κ in del s..kmax lam, κ⁻¹ ≤
          4 * E ^ 6 / s ^ 2 * (2 * E) := by gcongr; linarith
        _ = _ := by ring
  have B3 (U k : ℝ) (hk : |k| ≤ E ^ 4 / s ^ 2) : |bern3 U * k| ≤ E ^ 4 / s ^ 2 := by
    rw [abs_mul]
    calc |bern3 U| * |k| ≤ 1 * (E ^ 4 / s ^ 2) := by gcongr; exact G4.abs_bern3_le _
      _ = _ := one_mul _
  have k3b := B3 (G4.UU K s (kmax lam) lam) _ kb
  have k3a := B3 (G4.UU K s (del s) lam) _ ka
  rw [hfl, key, eU]
  -- the sum of the errors
  have pw (n : ℕ) (hn : n ≤ 7) : E ^ n / s ^ 2 ≤ E ^ 7 / s ^ 2 := by gcongr
  have p1 := pw 1 (by norm_num)
  have p3 := pw 3 (by norm_num)
  have p4 := pw 4 (by norm_num)
  have fin : 12 * B ^ 7 * s ^ (-2 : ℝ) * Real.log s ^ (N * 7) = 12 * (E ^ 7 / s ^ 2) := by
    rw [hE, Real.rpow_neg hs0.le, Real.rpow_two, mul_pow, ← pow_mul]; ring
  rw [fin]
  rw [pow_one] at p1
  rw [sub_div]
  exact G4.combine (tb.trans (by linarith)) (ta.trans (by linarith)) (hR.trans (by linarith))
    (k3b.trans p4) (k3a.trans p4) hI

end NextOrder.Fourth.Gauss

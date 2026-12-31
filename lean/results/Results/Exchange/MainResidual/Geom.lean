import Results.Exchange.MainResidual.Moving
import Results.Exchange.MainResidual.Sitting

/-! The geometry of one electron of `D_f`, and the potential `W`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

/-- The conclusion of `tau_size` for a given constant. -/
def TauSize (A : ℝ) : Prop := ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧
    -cR R * max (r - R) 0 - A ≤ tau R r - max (r - R) 0 ∧
    tau R r - max (r - R) 0 ≤ A + Real.log (max 1 (r / R)) ∧
    (r ≤ R → tau R r ≤ 40 * Real.exp (r - R))

/-- A moving electron of `D_f`: own nucleus `c`, partner `c'`. -/
structure Elec (a : ℝ) (c c' y : E3) : Prop where
  hc : ‖c - c'‖ = a
  ne : y ≠ c
  ex : exc c c' a y ≤ Lam a
  far : mm a / 2 ≤ ‖y - c'‖

/-- (5.2) for one electron, with the size of `τ`. -/
theorem Elec.facts {a A : ℝ} {c c' y : E3} (E : Elec a c c' y) (B : Big a A) (T : TauSize A) :
    0 < ‖y - c‖ ∧ ‖y - c‖ ≤ a ∧ a ≤ ‖y - c‖ + ‖y - c'‖ ∧ ‖y - c'‖ ≤ 2 * a ∧
    0 ≤ tau (R0 a) ‖y - c‖ ∧ ‖y - c'‖ / 3 ≤ a - tau (R0 a) ‖y - c‖ ∧
    max (‖y - c‖ - R0 a) 0 - 2 * Real.log a ≤ tau (R0 a) ‖y - c‖ ∧
    tau (R0 a) ‖y - c‖ ≤ max (‖y - c‖ - R0 a) 0 + 2 * Real.log a := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 E.ne)
  set r := ‖y - c‖ with hr_def
  set R := ‖y - c'‖ with hR_def
  have hex : r + R - a ≤ Lam a := E.ex
  have hfar : mm a / 2 ≤ R := E.far
  have hra : r ≤ a := by linarith
  have htri : a ≤ r + R := by
    have h := norm_sub_le_norm_sub_add_norm_sub c y c'
    rwa [E.hc, norm_sub_rev c y] at h
  have hR2 : R ≤ 2 * a := by
    have h := norm_sub_le_norm_sub_add_norm_sub y c c'
    rw [E.hc] at h
    linarith
  have hlg := B.lg
  have ha16 : 16 ≤ a := by linarith
  obtain ⟨t0, tlo, thi, _⟩ := T (R0 a) r (by linarith) hr.le
  set τ := tau (R0 a) r with hτ
  have hmax : max (r - R0 a) 0 ≤ a := max_le (by linarith) ha.le
  have hmax0 : 0 ≤ max (r - R0 a) 0 := le_max_right _ _
  have hcR : cR (R0 a) * max (r - R0 a) 0 ≤ 1 := by
    obtain ⟨c0', _, c2⟩ := cR_small B
    refine (mul_le_mul c2 hmax hmax0 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hlog : Real.log (max 1 (r / R0 a)) ≤ Real.log a := by
    refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA := B.hA
  rw [neg_mul] at tlo
  have lo : max (r - R0 a) 0 - 2 * Real.log a ≤ τ := by linarith
  have hi : τ ≤ max (r - R0 a) 0 + 2 * Real.log a := by linarith
  refine ⟨hr, hra, htri, hR2, t0, ?_, lo, hi⟩
  have hR0 : R0 a = 3 * Real.log a := rfl
  rcases le_total (R0 a) r with h | h
  · rw [max_eq_left (by linarith)] at hi
    linarith
  · rw [max_eq_right (by linarith)] at hi
    linarith

/-- The smoothed position is not farther than the position. -/
theorem rad_le (a : ℝ) (c y : E3) : ‖star a c y - c‖ ≤ ‖y - c‖ := by
  rw [norm_star_sub]
  exact mul_le_of_le_one_left (norm_nonneg _) (sig_bounds _).2.1

/-- A point near the segment between two nuclei is far from the third. -/
theorem far_third {a lam : ℝ} {x cp cq ck : E3} (ha : 0 < a) (hlam : 0 ≤ lam)
    (h256 : 256 * lam ≤ a) (hpq : ‖cp - cq‖ = a) (hkp : ‖ck - cp‖ = a) (hkq : ‖ck - cq‖ = a)
    (hex : ‖x - cp‖ + ‖x - cq‖ ≤ a + lam) : a / 2 ≤ ‖x - ck‖ := by
  have tp : ‖ck - cp‖ ≤ ‖x - ck‖ + ‖x - cp‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub ck x cp
    rwa [norm_sub_rev ck x] at this
  have tq : ‖ck - cq‖ ≤ ‖x - ck‖ + ‖x - cq‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub ck x cq
    rwa [norm_sub_rev ck x] at this
  rcases le_or_gt ‖x - cp‖ (a / 2) with hu | hu
  · linarith
  rcases le_or_gt ‖x - cq‖ (a / 2) with hv | hv
  · linarith
  have hu' : ‖x - cp‖ ≤ a / 2 + lam := by linarith
  have hv' : ‖x - cq‖ ≤ a / 2 + lam := by linarith
  set u := x - cp with hu_def
  set v := x - cq with hv_def
  have e1 : u - v = cq - cp := by rw [hu_def, hv_def]; abel
  have hpl := parallelogram_law_with_norm ℝ u v
  rw [e1, norm_sub_rev cq, hpq] at hpl
  have s1 : ‖u + v‖ ^ 2 ≤ (a * (3 / 5)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hv' 2
    nlinarith
  have s2 : ‖u + v‖ ≤ a * (3 / 5) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) s1
  set w := (ck - cp) + (ck - cq) with hw
  have e2 : (ck - cp) - (ck - cq) = cq - cp := by abel
  have hpl2 := parallelogram_law_with_norm ℝ (ck - cp) (ck - cq)
  rw [e2, norm_sub_rev cq, hpq, hkp, hkq, ← hw] at hpl2
  have s3 : (a * (17 / 10)) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
  have s4 : a * (17 / 10) ≤ ‖w‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) s3
  have e3 : w = (u + v) - (2 : ℝ) • (x - ck) := by
    rw [hw, hu_def, hv_def, two_smul]; abel
  have s5 : ‖w‖ ≤ ‖u + v‖ + 2 * ‖x - ck‖ := by
    rw [e3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
  linarith

/-- `|1/X - 1/Y|` for two numbers bounded below. -/
theorem inv_diff {X Y d l m : ℝ} (hl : 0 < l) (hm : 0 < m) (hX : l ≤ X) (hY : m ≤ Y)
    (h : |X - Y| ≤ d) : |1 / X - 1 / Y| ≤ d / (l * m) := by
  have hX0 : 0 < X := hl.trans_le hX
  have hY0 : 0 < Y := hm.trans_le hY
  have e : 1 / X - 1 / Y = (Y - X) / (X * Y) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hX0 hY0), abs_sub_comm]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (mul_pos hl hm) (mul_le_mul hX hY hm.le hX0.le)

/-- The part of `W` of the two moving electrons. -/
def Wpair (a : ℝ) (c₁ c₂ y₁ y₂ : E3) : ℝ :=
  1 / a - 1 / ‖y₁ - c₂‖ - 1 / ‖y₂ - c₁‖ + 1 / ‖y₁ - y₂‖

/-- The part of `W` with the third electron `z` and the third nucleus `c`. -/
def Wthird (a : ℝ) (c₁ c₂ c y₁ y₂ z : E3) : ℝ :=
  (1 / a - 1 / ‖z - c₁‖) + (1 / a - 1 / ‖z - c₂‖) + (1 / ‖y₁ - z‖ - 1 / ‖y₁ - c‖)
    + (1 / ‖y₂ - z‖ - 1 / ‖y₂ - c‖)

/-- `W` for two electrons. -/
theorem Wpot_two {C : Fin 2 → E3} (hC : Function.Injective C) (a : ℝ) (x : Pos 2) {p q : Fin 2}
    (hpq : p ≠ q) : Wpot C a x = Wpair a (C p) (C q) (x p) (x q) := by
  have hP : allPairs 2 = {(0, 1)} := by decide
  unfold Wpot pot labPot Wpair
  simp only [Finset.sum_image fun i _ j _ h => hC h, hP, Finset.sum_singleton,
    Fin.sum_univ_two]
  have e : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (2 * a) = 1 / a := by
    rw [show ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) = 2 * 1 by norm_num,
      mul_div_mul_left _ _ two_ne_zero]
  rw [e]
  fin_cases p <;> fin_cases q <;> simp_all [norm_sub_rev (x 1) (x 0)] <;> ring

/-- `W` for three electrons. -/
theorem Wpot_three {C : Fin 3 → E3} (hC : Function.Injective C) (a : ℝ) (x : Pos 3)
    {p q k : Fin 3} (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k) :
    Wpot C a x = Wpair a (C p) (C q) (x p) (x q)
      + Wthird a (C p) (C q) (C k) (x p) (x q) (x k) := by
  have hP : allPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  unfold Wpot pot labPot Wpair Wthird
  have h1 : ((0, 1) : Fin 3 × Fin 3) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  have h2 : ((0, 2) : Fin 3 × Fin 3) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  simp only [Finset.sum_image fun i _ j _ h => hC h, hP, Finset.sum_insert h1,
    Finset.sum_insert h2, Finset.sum_singleton, Fin.sum_univ_three]
  have e : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (2 * a) = 1 / a + (1 / a + 1 / a) := by
    rw [show ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) = 2 * 3 by norm_num,
      mul_div_mul_left _ _ two_ne_zero]
    ring
  rw [e]
  fin_cases p <;> fin_cases q <;> fin_cases k <;>
    simp_all [norm_sub_rev (x 1) (x 0), norm_sub_rev (x 2) (x 0), norm_sub_rev (x 2) (x 1)] <;>
    ring

/-- (5.3): the third electron hardly matters. -/
theorem Wthird_bound {a lam ρ : ℝ} {c₁ c₂ c y₁ y₂ z : E3} (ha : 0 < a) (hlam : 0 ≤ lam)
    (h256 : 256 * lam ≤ a) (h12 : ‖c₁ - c₂‖ = a) (h1 : ‖c - c₁‖ = a) (h2 : ‖c - c₂‖ = a)
    (e1 : ‖y₁ - c₁‖ + ‖y₁ - c₂‖ ≤ a + lam) (e2 : ‖y₂ - c₂‖ + ‖y₂ - c₁‖ ≤ a + lam)
    (hz : ‖z - c‖ ≤ ρ) (hρ : 8 * ρ ≤ a) : |Wthird a c₁ c₂ c y₁ y₂ z| ≤ 20 * ρ / a ^ 2 := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have own : ∀ c' : E3, ‖c - c'‖ = a → |1 / a - 1 / ‖z - c'‖| ≤ 2 * ρ / a ^ 2 := by
    intro c' hc'
    have hd : |‖z - c'‖ - a| ≤ ρ := by
      have h := abs_norm_sub_norm_le (z - c') (c - c')
      rw [sub_sub_sub_cancel_right, hc'] at h
      exact h.trans hz
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    have h := inv_diff (X := a) (Y := ‖z - c'‖) (d := ρ) (l := a) (m := a / 2) ha (by positivity)
      le_rfl (by linarith) (by rwa [abs_sub_comm])
    refine h.trans (le_of_eq ?_)
    field_simp
  have other : ∀ y : E3, a / 2 ≤ ‖y - c‖ → |1 / ‖y - z‖ - 1 / ‖y - c‖| ≤ 8 * ρ / a ^ 2 := by
    intro y hy
    have hd : |‖y - z‖ - ‖y - c‖| ≤ ρ := by
      have h := abs_norm_sub_norm_le (y - z) (y - c)
      rw [sub_sub_sub_cancel_left, norm_sub_rev c z] at h
      exact h.trans hz
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    have h := inv_diff (X := ‖y - z‖) (Y := ‖y - c‖) (d := ρ) (l := a / 4) (m := a / 2)
      (by positivity) (by positivity) (by linarith) hy hd
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have f1 : a / 2 ≤ ‖y₁ - c‖ := far_third ha hlam h256 h12 h1 h2 e1
  have f2 : a / 2 ≤ ‖y₂ - c‖ :=
    far_third ha hlam h256 (by rwa [norm_sub_rev]) h2 h1 e2
  unfold Wthird
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (own c₁ h1) (own c₂ h2)) (other y₁ f1))
    (other y₂ f2)).trans (le_of_eq ?_)
  ring

end Results.Exchange.MR

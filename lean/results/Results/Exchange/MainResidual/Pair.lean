import Results.Exchange.MainResidual.Geom

/-! Proposition 8 for the two moving electrons, as a statement about two points. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange

/-- The bound `B` of Prop. 8, terms (i) and (ii) for one electron with `r = r_i`, `R = R_i`. -/
def Bone (a r R : ℝ) : ℝ := wR (R0 a) r * min 1 (Lam a / r) / R + wR (R0 a) r * Lam a / R ^ 2
  + if r ≤ 2 * R0 a ∨ r ≤ 4 * Lam a then wR (R0 a) r / mm a else 0
/-- The bound `B`, term (iii), with `D = |x_q - x_p|`, `ξ = D + s`. -/
def Btwo (a r₁ r₂ D ξ : ℝ) : ℝ := if 2 * R0 a ≤ r₁ ∧ 2 * R0 a ≤ r₂ then
  (min 2 √(2 * Lam a / r₁) + min 2 √(2 * Lam a / r₂) + 1 / mm a) * min 1 (√(D * (1 + ξ)))⁻¹ else 0

namespace MR

/-- The residual of the two moving electrons. -/
def pairRes (a : ℝ) (c₁ c₂ y₁ y₂ : E3) : ℝ :=
  Wpair a c₁ c₂ y₁ y₂
    + L3 c₁ (Hone c₁ c₂ a (star a c₂ y₂) (tau (R0 a) ‖y₂ - c₂‖)) y₁
    + L3 c₂ (Hone c₂ c₁ a (star a c₁ y₁) (tau (R0 a) ‖y₁ - c₁‖)) y₂

/-- The residual does not depend on the order of the two electrons. -/
theorem pairRes_comm (a : ℝ) (c₁ c₂ y₁ y₂ : E3) :
    pairRes a c₁ c₂ y₁ y₂ = pairRes a c₂ c₁ y₂ y₁ := by
  unfold pairRes Wpair
  rw [norm_sub_rev y₂ y₁]
  ring

/-- The bound `B` is not negative, and dominates its parts. -/
theorem Bone_ge {a r R : ℝ} (hL : 0 ≤ Lam a) (hm : 0 ≤ mm a) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    0 ≤ Bone a r R ∧ (R0 a ≤ r → min 1 (Lam a / r) / R + Lam a / R ^ 2 ≤ Bone a r R) ∧
      (r ≤ 2 * R0 a → wR (R0 a) r / mm a ≤ Bone a r R) := by
  obtain ⟨w0, _, wone⟩ := wR_bounds (R0 a) r
  have hmin : 0 ≤ min 1 (Lam a / r) := le_min zero_le_one (div_nonneg hL hr)
  have t1 : 0 ≤ wR (R0 a) r * min 1 (Lam a / r) / R := div_nonneg (mul_nonneg w0 hmin) hR
  have t2 : 0 ≤ wR (R0 a) r * Lam a / R ^ 2 := div_nonneg (mul_nonneg w0 hL) (sq_nonneg _)
  have t3 : (0 : ℝ) ≤ if r ≤ 2 * R0 a ∨ r ≤ 4 * Lam a then wR (R0 a) r / mm a else 0 := by
    split_ifs
    · exact div_nonneg w0 hm
    · exact le_rfl
  unfold Bone
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · rw [wone h, one_mul, one_mul] at *
    linarith
  · rw [ite_eq_left (Or.inl h)]
    linarith

/-- `B`, term (iii), is not negative. -/
theorem Btwo_nonneg {a r₁ r₂ D ξ : ℝ} (hm : 0 ≤ mm a) : 0 ≤ Btwo a r₁ r₂ D ξ := by
  unfold Btwo
  split_ifs
  · refine mul_nonneg ?_ (le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _)))
    have h1 : 0 ≤ min 2 √(2 * Lam a / r₁) := le_min zero_le_two (Real.sqrt_nonneg _)
    have h2 : 0 ≤ min 2 √(2 * Lam a / r₂) := le_min zero_le_two (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 1 / mm a := one_div_nonneg.2 hm
    linarith
  · exact le_rfl

/-- The unit vector between the nuclei. -/
theorem norm_axis {a : ℝ} {c c' : E3} (ha : 0 < a) (hc : ‖c - c'‖ = a) :
    ‖a⁻¹ • (c' - c)‖ = 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_sub_rev, hc, inv_mul_cancel₀ ha.ne']

/-- Everything but the main terms of a moving electron is part of `B` or of second order. -/
theorem moving_bound {a A t Q : ℝ} {c c' y z : E3} (B : Big a A) (T : TauSize A)
    (E : Elec a c c' y) (hfar : 2 * R0 a < ‖y - c‖) (hd : z - y ≠ 0) (hQ : 0 < Q)
    (hq : |tau (R0 a) ‖y - c‖ - t| ≤ a - Q) :
    let e := a⁻¹ • (c' - c)
    let G := gradient (gE e) (z - y)
    |L3 c (Hone c c' a z t) y
      - (-⟪‖y - c‖⁻¹ • (y - c) - e, G⟫_ℝ - 1 / (2 * ‖z - y‖) + 1 / ‖y - c'‖
        + k1 a t (tau (R0 a) ‖y - c‖) * (1 - cR (R0 a)))|
      ≤ 2 * min 1 (Lam a / ‖y - c‖) / ‖y - c'‖ + 2 * Lam a / ‖y - c'‖ ^ 2 + 800 / Q ^ 2
        + ‖G‖ * (2 / ‖y - c'‖ + 20 / Q) + 40 / (‖y - c'‖ * Q) := by
  intro e G
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  obtain ⟨hr, hra, htri, _, _, _, _, _⟩ := E.facts B T
  have hR' : 0 < ‖y - c'‖ := by
    have := E.far; linarith
  have hy' : y ≠ c' := sub_ne_zero.1 (norm_pos_iff.1 hR')
  have hR5 : 5 ≤ R0 a := by linarith
  have hid := moving_id (z := z) (t := t) (Q := Q) ha hR5 E.hc E.ne hy' hfar hd hQ hq
  obtain ⟨_, gA⟩ := attr_facts ha E.hc E.ne hy'
  obtain ⟨_, gF, _⟩ := F_facts ha hR5 E.ne hQ hq
  have hA := attr_exact ha E.hc E.ne hy'
  have hw : wR (R0 a) ‖y - c‖ = 1 := (wR_bounds _ _).2.2 (by linarith)
  obtain ⟨t0, t1⟩ := tau1_bounds hR5 hr
  rw [hw] at t1 gF hid
  obtain ⟨_, _, kb⟩ := k_bounds (t := t) (x := tau (R0 a) ‖y - c‖) ha hQ hq
  have hex : ‖y - c‖ + ‖y - c'‖ - a ≤ Lam a := E.ex
  have hxi : xij c c' a y = ‖y - c'‖ - ‖y - c‖ + a := rfl
  have hexc : exc c c' a y = ‖y - c‖ + ‖y - c'‖ - a := rfl
  have htri2 : ‖y - c'‖ ≤ ‖y - c‖ + a := by
    have h := norm_sub_le_norm_sub_add_norm_sub y c c'
    rwa [E.hc] at h
  set r := ‖y - c‖ with hr_def
  set R := ‖y - c'‖ with hR_def
  set X := 1 / (1 + xij c c' a y) with hX
  set μ := min 1 (Lam a / r) with hμ
  have hxiR : R ≤ xij c c' a y := by rw [hxi]; linarith
  have hX0 : 0 ≤ X := by
    rw [hX]; exact one_div_nonneg.2 (by linarith)
  have hX1 : X ≤ 1 := by
    rw [hX, div_le_one (by linarith)]; linarith
  have hXR : X ≤ 1 / R := by
    rw [hX]; exact one_div_le_one_div_of_le hR' (by linarith)
  have hE0 : 0 ≤ exc c c' a y / (2 * r) := div_nonneg (by rw [hexc]; linarith) (by linarith)
  have hEμ : exc c c' a y / (2 * r) ≤ μ := by
    refine le_min ?_ ?_
    · rw [div_le_one (by linarith), hexc]; linarith
    · rw [div_le_div_iff₀ (by linarith) hr, hexc]
      have : (‖y - c‖ + ‖y - c'‖ - a) * r ≤ Lam a * r := mul_le_mul_of_nonneg_right hex hr.le
      nlinarith
  have hrμ : 1 / r ≤ μ := by
    refine le_min ?_ (div_le_div_of_nonneg_right (by linarith) hr.le)
    rw [div_le_one hr]; linarith
  have hμ0 : 0 ≤ μ := (one_div_nonneg.2 hr.le).trans hrμ
  set E' := exc c c' a y / (2 * r) with hE'
  have bD : |1 / R * (1 - X) * (2 / (1 + xij c c' a y) + E' * (1 - 2 / (1 + xij c c' a y)))
      + 1 / (1 + xij c c' a y) / r| ≤ 2 * μ / R + 2 * Lam a / R ^ 2 := by
    have e2 : 2 / (1 + xij c c' a y) = 2 * X := by rw [hX]; ring
    rw [e2, ← hX]
    have m1 : |(1 - X) * (2 * X + E' * (1 - 2 * X))| ≤ 2 * X + E' := by
      rw [abs_mul]
      have a1 : |1 - X| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have a2 : |1 - 2 * X| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have a3 : |2 * X + E' * (1 - 2 * X)| ≤ 2 * X + E' := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul E', abs_of_nonneg (by linarith : 0 ≤ 2 * X), abs_of_nonneg hE0]
        have := mul_le_mul_of_nonneg_left a2 hE0
        linarith
      exact (mul_le_mul a1 a3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have m2 : |1 / R * (1 - X) * (2 * X + E' * (1 - 2 * X))| ≤ 1 / R * (2 / R + μ) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (one_div_nonneg.2 hR'.le)]
      refine mul_le_mul_of_nonneg_left (m1.trans ?_) (one_div_nonneg.2 hR'.le)
      have : 2 / R = 2 * (1 / R) := by ring
      linarith
    have m3 : |X / r| ≤ 1 / R * μ := by
      rw [abs_of_nonneg (div_nonneg hX0 hr.le), div_eq_mul_one_div]
      exact mul_le_mul hXR hrμ (one_div_nonneg.2 hr.le) (one_div_nonneg.2 hR'.le)
    refine (abs_add_le _ _).trans ((add_le_add m2 m3).trans ?_)
    have e : 1 / R * (2 / R + μ) + 1 / R * μ = 2 * μ / R + 2 * 1 / R ^ 2 := by
      field_simp; ring
    rw [e]
    have : 2 * 1 / R ^ 2 ≤ 2 * Lam a / R ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  set D := 1 / R * (1 - X) * (2 / (1 + xij c c' a y) + E' * (1 - 2 / (1 + xij c c' a y)))
    + 1 / (1 + xij c c' a y) / r with hD
  have hLA : L3 c (fun w => -Real.log (1 + xij c c' a w)) y = 1 / R - D := by linarith
  set GA := gradient (fun w => -Real.log (1 + xij c c' a w)) y with hGA
  set GF := gradient (fun w => Fpq a (tau (R0 a) ‖w - c‖) t) y with hGF
  set τ := tau (R0 a) r with hτ
  have gA' : ‖GA‖ ≤ 2 / R := gA.trans (div_le_div_of_nonneg_left zero_le_two hR' (by linarith))
  have gF' : ‖GF‖ ≤ 20 / Q := by rwa [mul_one] at gF
  have c1 : |⟪-G, GA⟫_ℝ| ≤ ‖G‖ * (2 / R) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left gA' (norm_nonneg _)
  have c2 : |⟪-G, GF⟫_ℝ| ≤ ‖G‖ * (20 / Q) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left gF' (norm_nonneg _)
  have c3 : |⟪GA, GF⟫_ℝ| ≤ 40 / (R * Q) := by
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul gA' gF' (norm_nonneg _) (div_nonneg zero_le_two hR'.le)).trans_eq ?_)
    field_simp; ring
  have s2 : |1 / 2 * (k2 a t τ + k1 a t τ ^ 2) * tau1 (R0 a) r ^ 2| ≤ 800 / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_of_nonneg t0]
    have t2 : tau1 (R0 a) r ^ 2 ≤ 1600 := by
      have := pow_le_pow_left₀ t0 t1 2
      linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left kb (by norm_num)) t2 (sq_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have key : L3 c (Hone c c' a z t) y
      - (-⟪r⁻¹ • (y - c) - e, G⟫_ℝ - 1 / (2 * ‖z - y‖) + 1 / R + k1 a t τ * (1 - cR (R0 a)))
      = -D - 1 / 2 * (k2 a t τ + k1 a t τ ^ 2) * tau1 (R0 a) r ^ 2
        - (⟪-G, GA⟫_ℝ + ⟪-G, GF⟫_ℝ + ⟪GA, GF⟫_ℝ) := by
    linear_combination hid + hLA
  have tri : ∀ u v p q s : ℝ, |-u - v - (p + q + s)| ≤ |u| + |v| + |p| + |q| + |s| := by
    intro u v p q s
    have := le_abs_self u; have := neg_abs_le u
    have := le_abs_self v; have := neg_abs_le v
    have := le_abs_self p; have := neg_abs_le p
    have := le_abs_self q; have := neg_abs_le q
    have := le_abs_self s; have := neg_abs_le s
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [key]
  refine (tri _ _ _ _ _).trans ?_
  have e : ‖G‖ * (2 / R + 20 / Q) = ‖G‖ * (2 / R) + ‖G‖ * (20 / Q) := by ring
  linarith

/-- The repulsion gradient against the direction from the nucleus. -/
theorem inner_split {n d e : E3} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) :
    |⟪n - e, ‖d‖⁻¹ • d + e⟫_ℝ|
      ≤ 3 / 2 * ‖n - e‖ ^ 2 + 1 / 2 * ‖‖d‖⁻¹ • d - e‖ ^ 2 := by
  set u := ‖d‖⁻¹ • d with hu
  have h1 : ⟪n - e, e⟫_ℝ * 2 = -‖n - e‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hn, he]; ring
  have h2 : ⟪n - e, u + e⟫_ℝ = -‖n - e‖ ^ 2 + ⟪n - e, u - e⟫_ℝ := by
    rw [← h1, mul_two, inner_add_right, inner_sub_right]; ring
  have h3 := abs_real_inner_le_norm (n - e) (u - e)
  have h4 := two_mul_le_add_sq ‖n - e‖ ‖u - e‖
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
  linarith

/-- `|n - e|² ≤ min(4, 2Λ/r)`. -/
theorem Elec.dir {a A : ℝ} {c c' y : E3} (E : Elec a c c' y) (B : Big a A) (T : TauSize A) :
    ‖‖y - c‖⁻¹ • (y - c)‖ = 1 ∧ a - ‖y - c‖ ≤ ⟪c' - y, a⁻¹ • (c' - c)⟫_ℝ ∧
    ‖‖y - c‖⁻¹ • (y - c) - a⁻¹ • (c' - c)‖ ≤ min 2 √(2 * Lam a / ‖y - c‖) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  obtain ⟨hr, hra, htri, _, _, _, _, _⟩ := E.facts B T
  set e := a⁻¹ • (c' - c) with he_def
  have he : ‖e‖ = 1 := norm_axis ha E.hc
  have hn : ‖‖y - c‖⁻¹ • (y - c)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  set l := ⟪y - c, e⟫_ℝ with hl
  have hce : ⟪c' - c, e⟫_ℝ = a := by
    rw [he_def, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev, E.hc]
    field_simp
  have hcy : ⟪c' - y, e⟫_ℝ = a - l := by
    rw [hl, ← hce, ← inner_sub_left, sub_sub_sub_cancel_right]
  have hlr : l ≤ ‖y - c‖ := by
    have := real_inner_le_norm (y - c) e
    rwa [he, mul_one] at this
  have hle : a - l ≤ ‖y - c'‖ := by
    have := real_inner_le_norm (c' - y) e
    rwa [he, mul_one, hcy, norm_sub_rev] at this
  have hex : ‖y - c‖ + ‖y - c'‖ - a ≤ Lam a := E.ex
  refine ⟨hn, by rw [hcy]; linarith, le_min ?_ ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [hn, he]; norm_num
  · refine Real.le_sqrt_of_sq_le ?_
    have h : ‖‖y - c‖⁻¹ • (y - c) - e‖ ^ 2 = 2 * (‖y - c‖ - l) / ‖y - c‖ := by
      rw [norm_sub_sq_real, hn, he, real_inner_smul_left, ← hl]
      field_simp
      ring
    rw [h]
    exact div_le_div_of_nonneg_right (by linarith) hr.le

/-- `min(2, √(2Λ/r))² ≤ 4 min(1, Λ/r)`. -/
theorem theta_sq {lam r : ℝ} (hl : 0 ≤ lam) (hr : 0 < r) :
    min 2 √(2 * lam / r) ^ 2 ≤ 4 * min 1 (lam / r) := by
  have h0 : 0 ≤ min 2 √(2 * lam / r) := le_min zero_le_two (Real.sqrt_nonneg _)
  have h1 : min 2 √(2 * lam / r) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 (min_le_left _ _) 2
  have h2 : min 2 √(2 * lam / r) ^ 2 ≤ 2 * lam / r := by
    refine (pow_le_pow_left₀ h0 (min_le_right _ _) 2).trans_eq ?_
    exact Real.sq_sqrt (div_nonneg (by linarith) hr.le)
  have h3 : 2 * lam / r = 2 * (lam / r) := by ring
  have h4 : 0 ≤ lam / r := div_nonneg hl hr.le
  rcases le_total (lam / r) 1 with h | h
  · rw [min_eq_right h]; linarith
  · rw [min_eq_left h]; linarith

end MR

end Results.Exchange

/-
D69N formalization, node K5 (`K5_Multipole`): third-order Taylor polynomial of the Coulomb potential
and the resulting expansion of the interaction of two hydrogen atoms.  Proved here, without inputs.
-/
module

public import D69N.Route.Statements
public import Mathlib.Topology.Order.Compact

/-!
# K5: multipole expansion

Let `s = v₃`, `n = |v|`, `r = |e₃ + v|`, so `r² = 1 + 2s + n²`, and let
`p = 1 - s + (3s² - n²)/2 - (5s³ - 3sn²)/2` be the Taylor polynomial.  No calculus is needed:

* with `s = n u`, `|u| ≤ 1`, one has `1 - r² p² = n⁴ R(n, u)` for an explicit polynomial `R`
  (`K5.one_sub_sq`), which is bounded for `0 ≤ n ≤ ½`, `|u| ≤ 1` (`K5.exists_rem_bound`);
* `p > 0` for `n ≤ ½` (`K5.poly_pos`), so `|1/r - p| ≤ |1/r² - p²| r = |1 - r² p²| / r`
  (`K5.abs_sub_le`), and `r ≥ ½`.

Scaling by `L` gives the expansion of `1/|L e₃ + v|` for `|v| ≤ L/2` (`K5.taylor_scaled`).
The second part is that expansion for `v = -X`, `Y`, `Y - X`, together with an identity of
polynomials (`K5.identity`).
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

namespace K5

/-- The Taylor polynomial of order three of `1/|e₃ + v|`, in `s = v₃` and `n = |v|`. -/
noncomputable def poly (s n : ℝ) : ℝ :=
  1 - s + (3 * s ^ 2 - n ^ 2) / 2 - (5 * s ^ 3 - 3 * s * n ^ 2) / 2

/-- The remainder polynomial: `1 - (1 + 2nu + n²) p(nu, n)² = n⁴ R(n, u)`. -/
noncomputable def rem (n u : ℝ) : ℝ :=
  3 / 4 - 15 / 2 * u ^ 2 + 35 / 4 * u ^ 4 + n * (-3 * u + 10 * u ^ 3 - 7 * u ^ 5)
    + n ^ 2 * (-1 / 4 + 21 / 4 * u ^ 2 - 55 / 4 * u ^ 4 + 35 / 4 * u ^ 6)
    + n ^ 3 * (3 / 2 * u - 23 / 2 * u ^ 3 + 45 / 2 * u ^ 5 - 25 / 2 * u ^ 7)
    + n ^ 4 * (-9 / 4 * u ^ 2 + 15 / 2 * u ^ 4 - 25 / 4 * u ^ 6)

theorem one_sub_sq (n u : ℝ) :
    1 - (1 + 2 * (n * u) + n ^ 2) * poly (n * u) n ^ 2 = n ^ 4 * rem n u := by
  unfold poly rem
  ring

/-- `R` is bounded on `[0, ½] × [-1, 1]`. -/
theorem exists_rem_bound : ∃ C : ℝ, 0 < C ∧
    ∀ n u : ℝ, 0 ≤ n → n ≤ 1 / 2 → |u| ≤ 1 → |rem n u| ≤ C := by
  have hc : Continuous fun z : ℝ × ℝ => rem z.1 z.2 := by
    unfold rem
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun n u h0 h1 hu => ?_⟩
  exact (hC (n, u) ⟨⟨h0, h1⟩, abs_le.1 hu⟩).trans (le_max_left _ _)

/-- The Taylor polynomial is positive for `|s| ≤ n ≤ ½`. -/
theorem poly_pos {s n : ℝ} (hn : n ≤ 1 / 2) (hs : |s| ≤ n) : 0 < poly s n := by
  have h0 : 0 ≤ n := (abs_nonneg s).trans hs
  have hq : n ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq : s ^ 2 ≤ n ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have hs2 : |s| ≤ 1 / 2 := hs.trans hn
  have h1 : |5 * s ^ 2 - 3 * n ^ 2| ≤ 3 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s]
  have h2 : |s * (5 * s ^ 2 - 3 * n ^ 2)| ≤ 1 / 2 * (3 / 4) := by
    rw [abs_mul]
    exact mul_le_mul hs2 h1 (abs_nonneg _) (by norm_num)
  have h3 := (abs_le.1 h2).2
  have h4 := (abs_le.1 hs2).2
  unfold poly
  nlinarith [sq_nonneg s]

/-- For `r ≥ ½` and `p ≥ 0`: `|1/r - p| ≤ 2 |1 - r² p²|`. -/
theorem abs_sub_le {r p : ℝ} (hr : 1 / 2 ≤ r) (hp : 0 ≤ p) :
    |1 / r - p| ≤ 2 * |1 - r ^ 2 * p ^ 2| := by
  have hr0 : 0 < r := by linarith
  have hrp : 0 ≤ r * p := by positivity
  have h1 : 1 / r - p = (1 - r * p) / r := by field_simp
  have h2 : 1 - r ^ 2 * p ^ 2 = (1 - r * p) * (1 + r * p) := by ring
  rw [h1, h2, abs_div, abs_of_pos hr0, abs_mul, abs_of_pos (by linarith : 0 < 1 + r * p),
    div_le_iff₀ hr0]
  have h3 := abs_nonneg (1 - r * p)
  nlinarith [mul_nonneg h3 hrp, mul_nonneg (mul_nonneg h3 hrp) (by linarith : 0 ≤ 2 * r - 1),
    mul_nonneg h3 (by linarith : 0 ≤ 2 * r - 1)]

theorem norm_sq_eq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem norm_ax {L : ℝ} (hL : 0 ≤ L) : ‖ax L‖ = L := by
  rw [ax, PiLp.norm_single, Real.norm_of_nonneg hL]

/-- `|e₃ + v|² = 1 + 2 v₃ + |v|²`. -/
theorem norm_ax_add_sq (v : E3) : ‖ax 1 + v‖ ^ 2 = 1 + 2 * v 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  simp [ax]
  ring

theorem abs_coord_le (v : E3) : |v 2| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v 2

/-- **Taylor expansion of the Coulomb potential to third order**, at distance one. -/
theorem taylor : ∃ C : ℝ, 0 < C ∧ ∀ v : E3, ‖v‖ ≤ 1 / 2 →
    |1 / ‖ax 1 + v‖ - poly (v 2) ‖v‖| ≤ C * ‖v‖ ^ 4 := by
  obtain ⟨C, hC, hb⟩ := exists_rem_bound
  refine ⟨2 * C, by positivity, fun v hv => ?_⟩
  have hs := abs_coord_le v
  have hr : 1 / 2 ≤ ‖ax 1 + v‖ := by
    have h := norm_sub_norm_le (ax 1) (-v)
    rw [norm_ax zero_le_one, norm_neg, sub_neg_eq_add] at h
    linarith
  obtain ⟨u, hu, hvu⟩ : ∃ u : ℝ, |u| ≤ 1 ∧ v 2 = ‖v‖ * u := by
    rcases eq_or_lt_of_le (norm_nonneg v) with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [← h] at hs
      rw [mul_zero]
      exact abs_nonpos_iff.1 hs
    · refine ⟨v 2 / ‖v‖, ?_, by field_simp⟩
      rw [abs_div, abs_norm]
      exact div_le_one_of_le₀ hs h.le
  have key : 1 - ‖ax 1 + v‖ ^ 2 * poly (v 2) ‖v‖ ^ 2 = ‖v‖ ^ 4 * rem ‖v‖ u := by
    rw [norm_ax_add_sq, hvu, one_sub_sq]
  refine (abs_sub_le hr (poly_pos hv hs).le).trans ?_
  rw [key, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 4)]
  have h := mul_le_mul_of_nonneg_left (hb ‖v‖ u (norm_nonneg v) hv hu)
    (by positivity : 0 ≤ ‖v‖ ^ 4)
  linarith

/-- The Taylor polynomial of order three of `1/|L e₃ + v|`. -/
noncomputable def polyL (L : ℝ) (v : E3) : ℝ :=
  1 / L - v 2 / L ^ 2 + (3 * v 2 ^ 2 - ‖v‖ ^ 2) / (2 * L ^ 3)
    - (5 * v 2 ^ 3 - 3 * v 2 * ‖v‖ ^ 2) / (2 * L ^ 4)

/-- **Taylor expansion of the Coulomb potential to third order**, at distance `L`: the error is
`≤ C |v|⁴ / L⁵` for `|v| ≤ L/2`. -/
theorem taylor_scaled {C : ℝ} (hC : ∀ v : E3, ‖v‖ ≤ 1 / 2 →
    |1 / ‖ax 1 + v‖ - poly (v 2) ‖v‖| ≤ C * ‖v‖ ^ 4) {L : ℝ} (hL : 0 < L) {v : E3}
    (hv : ‖v‖ ≤ L / 2) : |1 / ‖ax L + v‖ - polyL L v| ≤ C * ‖v‖ ^ 4 / L ^ 5 := by
  have hn : ‖L⁻¹ • v‖ = ‖v‖ / L := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hw : ‖L⁻¹ • v‖ ≤ 1 / 2 := by
    rw [hn, div_le_iff₀ hL]
    linarith
  have hax : ax L + v = L • (ax 1 + L⁻¹ • v) := by
    rw [smul_add, smul_inv_smul₀ hL.ne']
    congr 1
    ext i
    simp [ax]
  have h1 : 1 / ‖ax L + v‖ = 1 / L * (1 / ‖ax 1 + L⁻¹ • v‖) := by
    rw [hax, norm_smul, Real.norm_of_nonneg hL.le, one_div_mul_one_div]
  have h2 : polyL L v = 1 / L * poly ((L⁻¹ • v) 2) ‖L⁻¹ • v‖ := by
    rw [hn, PiLp.smul_apply, smul_eq_mul, polyL, poly]
    field_simp
  have h3 : C * ‖v‖ ^ 4 / L ^ 5 = 1 / L * (C * ‖L⁻¹ • v‖ ^ 4) := by
    rw [hn]
    field_simp
  rw [h1, h2, h3, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
  exact mul_le_mul_of_nonneg_left (hC _ hw) (by positivity)

/-- The polynomial identity behind the expansion: the terms of order at most one cancel, order two
is the dipole–dipole term, order three the dipole–quadrupole term. -/
theorem identity {L : ℝ} (hL : 0 < L) (X Y : E3) :
    1 / L - polyL L (-X) - polyL L Y + polyL L (Y - X)
      = dd X Y / L ^ 3 + (qd X Y - qd Y X) / L ^ 4 := by
  simp only [polyL, norm_sq_eq, PiLp.neg_apply, PiLp.sub_apply, dd, qd, quad]
  field_simp
  ring

end K5

/-- **K5, multipole expansion.**  With an absolute constant `C`: for `|v| ≤ ½` the function
`1/|e₃ + v|` differs from its Taylor polynomial of order three by at most `C |v|⁴`, and for
`|X|, |Y| ≤ L/8`
`1/L - 1/|Le₃ - X| - 1/|Le₃ + Y| + 1/|Le₃ + Y - X|
 = dd(X,Y)/L³ + (qd(X,Y) - qd(Y,X))/L⁴ + O((|X| + |Y|)⁴/L⁵)`. -/
theorem K5_Multipole_holds : K5_Multipole := by
  obtain ⟨C, hC, h⟩ := K5.taylor
  refine ⟨3 * C, by positivity, fun v hv => ?_, fun L X Y hL hX hY => ?_⟩
  · refine (h v hv).trans ?_
    have : 0 ≤ C * ‖v‖ ^ 4 := by positivity
    linarith
  · have hXY : ‖Y - X‖ ≤ ‖X‖ + ‖Y‖ := (norm_sub_le _ _).trans_eq (add_comm _ _)
    have e1 := K5.taylor_scaled h hL (v := -X) (by rw [norm_neg]; linarith)
    have e2 := K5.taylor_scaled h hL (v := Y) (by linarith)
    have e3 := K5.taylor_scaled h hL (v := Y - X) (by linarith)
    rw [← sub_eq_add_neg, norm_neg] at e1
    rw [← add_sub_assoc] at e3
    have mono : ∀ a : ℝ, 0 ≤ a → a ≤ ‖X‖ + ‖Y‖ →
        C * a ^ 4 / L ^ 5 ≤ C * (‖X‖ + ‖Y‖) ^ 4 / L ^ 5 := fun a ha hle => by gcongr
    have f1 := e1.trans (mono _ (norm_nonneg X) (by linarith [norm_nonneg Y]))
    have f2 := e2.trans (mono _ (norm_nonneg Y) (by linarith [norm_nonneg X]))
    have f3 := e3.trans (mono _ (norm_nonneg _) hXY)
    have hid := K5.identity hL X Y
    have hsum : 3 * C * (‖X‖ + ‖Y‖) ^ 4 / L ^ 5 = 3 * (C * (‖X‖ + ‖Y‖) ^ 4 / L ^ 5) := by ring
    rw [hsum]
    rw [abs_le] at f1 f2 f3 ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2]

end D69N

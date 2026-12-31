/-
D69N formalization, the route to `WitnessHartree`: node K3, bounds for neutral charges.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements

/-!
# Node K3: multipole bounds for neutral charges

The proof has one analytic input, the expansion of `1/|u - v|` to first order in `v` with an
explicit remainder (`K3.abs_expansion_le`):
`| 1/|u - v| - 1/|u| - v·u/|u|³ | ≤ 6 |v|²/|u|³` for `2|v| ≤ |u|`.

* A neutral charge does not see constants, so its potential is a sum of the differences
  `1/|u - v| - 1/|u|` with `u = z - y` and `v = a - y`; this gives the dipole estimate.
* The change of the potential is a sum of second differences of `1/|x|`.  All four points are close
  to the same `u`, the first order terms cancel, and four remainders are left
  (`K3.abs_pot_sub_pot_le`).
* The interaction of two neutral charges is the change of the potential of one of them, integrated
  over the other.

All distances that occur are at least `s`, where the kernel is `1/|x|`.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N.K3

/-! ## The expansion of `1/|u - v|` -/

/-- `|1/|u - v| - 1/|u|| ≤ 2|v|/|u|²` for `2|v| ≤ |u|`. -/
theorem abs_difference_le {u v : E3} (hu : 0 < ‖u‖) (h : 2 * ‖v‖ ≤ ‖u‖) :
    |1 / ‖u - v‖ - 1 / ‖u‖| ≤ 2 * ‖v‖ / ‖u‖ ^ 2 := by
  have h1 : ‖u‖ - ‖u - v‖ ≤ ‖v‖ := by simpa using norm_sub_norm_le u (u - v)
  have h2 : ‖u - v‖ - ‖u‖ ≤ ‖v‖ := by simpa using norm_sub_norm_le (u - v) u
  have hp : ‖u‖ / 2 ≤ ‖u - v‖ := by linarith
  have hp0 : 0 < ‖u - v‖ := by linarith
  have e : 1 / ‖u - v‖ - 1 / ‖u‖ = (‖u‖ - ‖u - v‖) / (‖u - v‖ * ‖u‖) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hp0 hu), div_le_div_iff₀ (mul_pos hp0 hu) (pow_pos hu 2)]
  have h3 : |‖u‖ - ‖u - v‖| ≤ ‖v‖ := abs_le.2 ⟨by linarith, h1⟩
  calc |‖u‖ - ‖u - v‖| * ‖u‖ ^ 2 ≤ ‖v‖ * ‖u‖ ^ 2 := by gcongr
    _ = 2 * ‖v‖ * (‖u‖ / 2 * ‖u‖) := by ring
    _ ≤ 2 * ‖v‖ * (‖u - v‖ * ‖u‖) := by gcongr

/-- The scalar form of the expansion: `p = |u - v|`, `r = |u|`, `m = |v|`, `i = v·u`. -/
theorem abs_scalar_le {p r m i : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (h : 2 * m ≤ r)
    (hpr : |r - p| ≤ m) (hi : |i| ≤ m * r) (hp2 : p ^ 2 = r ^ 2 - 2 * i + m ^ 2) :
    |1 / p - 1 / r - i / r ^ 3| ≤ 6 * m ^ 2 / r ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hpr
  have hp : r / 2 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have e : 1 / p - 1 / r - i / r ^ 3
      = (i * (r - p) * (2 * r + p) - m ^ 2 * r ^ 2) / (p * r ^ 3 * (p + r)) := by
    have hpr0 : p + r ≠ 0 := by positivity
    field_simp
    linear_combination (-r ^ 2) * hp2
  have hd : 0 < p * r ^ 3 * (p + r) := by positivity
  rw [e, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity)]
  have hn : |i * (r - p) * (2 * r + p) - m ^ 2 * r ^ 2|
      ≤ m * r * m * (2 * (p + r)) + m ^ 2 * r ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r + p),
      abs_of_nonneg (by positivity : 0 ≤ m ^ 2 * r ^ 2)]
    gcongr
    linarith
  calc |i * (r - p) * (2 * r + p) - m ^ 2 * r ^ 2| * r ^ 3
      ≤ (m * r * m * (2 * (p + r)) + m ^ 2 * r ^ 2) * r ^ 3 := by gcongr
    _ = m ^ 2 * r ^ 3 * (2 * r * (p + r) + r * r) := by ring
    _ ≤ m ^ 2 * r ^ 3 * (2 * (2 * p) * (p + r) + 2 * p * (p + r)) := by
        gcongr <;> linarith
    _ = 6 * m ^ 2 * (p * r ^ 3 * (p + r)) := by ring

/-- `|1/|u - v| - 1/|u| - v·u/|u|³| ≤ 6B²/|u|³` for `|v| ≤ B` and `2B ≤ |u|`. -/
theorem abs_expansion_le {u v : E3} {B : ℝ} (hu : 0 < ‖u‖) (hv : ‖v‖ ≤ B) (hB : 2 * B ≤ ‖u‖) :
    |1 / ‖u - v‖ - 1 / ‖u‖ - inner ℝ v u / ‖u‖ ^ 3| ≤ 6 * B ^ 2 / ‖u‖ ^ 3 := by
  have h1 : ‖u‖ - ‖u - v‖ ≤ ‖v‖ := by simpa using norm_sub_norm_le u (u - v)
  have h2 : ‖u - v‖ - ‖u‖ ≤ ‖v‖ := by simpa using norm_sub_norm_le (u - v) u
  refine (abs_scalar_le hu (norm_nonneg v) (by linarith) (abs_le.2 ⟨by linarith, h1⟩)
    (abs_real_inner_le_norm v u) ?_).trans (by gcongr)
  rw [norm_sub_sq_real, real_inner_comm]

/-! ## Sums against a neutral charge -/

theorem absCharge_nonneg (ρ : Charge) : 0 ≤ absCharge ρ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `|∑_a ρ(a) F(a)| ≤ M |ρ|` if `|F| ≤ M` on the support. -/
theorem abs_sum_le {ρ : Charge} {F : E3 → ℝ} {M : ℝ} (h : ∀ a ∈ ρ.support, |F a| ≤ M) :
    |ρ.sum fun a q => q * F a| ≤ M * absCharge ρ := by
  rw [Finsupp.sum, absCharge, Finsupp.sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h a ha) (abs_nonneg _)

/-- A neutral charge does not see constants. -/
theorem sum_eq_sum_sub {ρ : Charge} (h0 : (ρ.sum fun _ q => q) = 0) (F : E3 → ℝ) (c : ℝ) :
    (ρ.sum fun a q => q * F a) = ρ.sum fun a q => q * (F a - c) := by
  simp only [mul_sub, Finsupp.sum_sub, ← Finsupp.sum_mul, h0, zero_mul, sub_zero]

/-! ## The potential of a neutral charge -/

variable {c₀ s b : ℝ} {w : E3 → ℝ}

/-- At distances at least `s` the kernel of `z - a` is `1/|(z - y) - (a - y)|`. -/
theorem kernel_eq (hw : IsKernel c₀ s w) {y z a : E3} {t : ℝ} (ha : ‖a - y‖ ≤ t)
    (h : s + t ≤ ‖z - y‖) : w (z - a) = 1 / ‖z - y - (a - y)‖ := by
  rw [sub_sub_sub_cancel_right]
  refine hw.eq_coulomb _ ?_
  have := norm_sub_norm_le (z - y) (a - y)
  rw [sub_sub_sub_cancel_right] at this
  linarith

/-- The change of the potential of a neutral charge over a distance `t`. -/
theorem abs_pot_sub_pot_le (hw : IsKernel c₀ s w) {y z z' : E3} {ρ : Charge} {t : ℝ}
    (hρ : NeutralIn y b ρ) (hb : 0 ≤ b) (hz : ‖z - z'‖ ≤ t) (hs : s + (b + t) ≤ ‖z - y‖)
    (hr : 0 < ‖z - y‖) (h2 : 2 * (b + t) ≤ ‖z - y‖) :
    |pot w ρ z - pot w ρ z'|
      ≤ 6 * (b ^ 2 + t ^ 2 + (b + t) ^ 2) / ‖z - y‖ ^ 3 * absCharge ρ := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hz
  have e : pot w ρ z - pot w ρ z' = ρ.sum fun a q =>
      q * (w (z - a) - w (z' - a) - (1 / ‖z - y‖ - 1 / ‖z - y - (z - z')‖)) := by
    rw [← sum_eq_sum_sub hρ.1 (fun a => w (z - a) - w (z' - a))]
    simp only [mul_sub, Finsupp.sum_sub, pot]
  rw [e]
  refine abs_sum_le fun a ha => ?_
  have hv := hρ.2 a ha
  have hvt : ‖a - y + (z - z')‖ ≤ b + t := (norm_add_le _ _).trans (add_le_add hv hz)
  have hw1 : w (z - a) = 1 / ‖z - y - (a - y)‖ := kernel_eq hw hv (by linarith)
  have hw2 : w (z' - a) = 1 / ‖z - y - (a - y + (z - z'))‖ := by
    have h3 : z - y - (a - y + (z - z')) = z' - a := by abel
    rw [h3]
    refine hw.eq_coulomb _ ?_
    have := norm_sub_norm_le (z - y) (a - y + (z - z'))
    rw [h3] at this
    linarith
  have h1 := abs_le.1 (abs_expansion_le hr hv (by linarith))
  have h2' := abs_le.1 (abs_expansion_le hr hz (by linarith))
  have h3 := abs_le.1 (abs_expansion_le hr hvt h2)
  rw [inner_add_left, add_div] at h3
  have hsum : 6 * (b ^ 2 + t ^ 2 + (b + t) ^ 2) / ‖z - y‖ ^ 3 = 6 * b ^ 2 / ‖z - y‖ ^ 3
      + 6 * t ^ 2 / ‖z - y‖ ^ 3 + 6 * (b + t) ^ 2 / ‖z - y‖ ^ 3 := by ring
  rw [hw1, hw2, hsum]
  exact abs_le.2 ⟨by linarith [h1.1, h2'.1, h3.2], by linarith [h1.2, h2'.2, h3.1]⟩

/-- The potential of a neutral charge at distance `r` is at most `2b|ρ|/r²`. -/
theorem abs_pot_le (hw : IsKernel c₀ s w) {y z : E3} {ρ : Charge} (hρ : NeutralIn y b ρ)
    (hs : s + b ≤ ‖z - y‖) (hr : 0 < ‖z - y‖) (h2 : 2 * b ≤ ‖z - y‖) :
    |pot w ρ z| ≤ 2 * b / ‖z - y‖ ^ 2 * absCharge ρ := by
  rw [pot, sum_eq_sum_sub hρ.1 (fun a => w (z - a)) (1 / ‖z - y‖)]
  refine abs_sum_le fun a ha => ?_
  have hv := hρ.2 a ha
  rw [kernel_eq hw hv hs]
  exact (abs_difference_le hr (by linarith)).trans (by gcongr)

/-- The potential of a neutral charge at distance `r` minus its dipole term is at most
`6b²|ρ|/r³`. -/
theorem abs_pot_sub_dipole_le (hw : IsKernel c₀ s w) {y z : E3} {ρ : Charge}
    (hρ : NeutralIn y b ρ) (hs : s + b ≤ ‖z - y‖) (hr : 0 < ‖z - y‖) (h2 : 2 * b ≤ ‖z - y‖) :
    |pot w ρ z - (ρ.sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3|
      ≤ 6 * b ^ 2 / ‖z - y‖ ^ 3 * absCharge ρ := by
  have e : pot w ρ z - (ρ.sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3
      = ρ.sum fun a q =>
        q * (w (z - a) - 1 / ‖z - y‖ - inner ℝ (a - y) (z - y) / ‖z - y‖ ^ 3) := by
    rw [pot, sum_eq_sum_sub hρ.1 (fun a => w (z - a)) (1 / ‖z - y‖), Finsupp.sum, Finsupp.sum,
      Finsupp.sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  refine abs_sum_le fun a ha => ?_
  rw [kernel_eq hw (hρ.2 a ha) hs]
  exact abs_expansion_le hr (hρ.2 a ha) h2

/-- Two neutral charges in balls of radius `b` at distance `r` interact by at most
`36b²|σ||ρ|/r³`. -/
theorem abs_Dw_le (hw : IsKernel c₀ s w) {y y' : E3} {σ ρ : Charge} (hσ : NeutralIn y b σ)
    (hρ : NeutralIn y' b ρ) (hb : 0 ≤ b) (hs : s + 2 * b ≤ ‖y - y'‖) (hr : 0 < ‖y - y'‖)
    (h2 : 4 * b ≤ ‖y - y'‖) :
    |Dw w σ ρ| ≤ 36 * b ^ 2 / ‖y - y'‖ ^ 3 * absCharge ρ * absCharge σ := by
  rw [Dw, sum_eq_sum_sub hσ.1 (pot w ρ) (pot w ρ y)]
  refine abs_sum_le fun a ha => ?_
  rw [abs_sub_comm]
  refine (abs_pot_sub_pot_le hw hρ hb (z' := a) (t := b) ?_ (by linarith) hr
    (by linarith)).trans (le_of_eq (by ring))
  rw [norm_sub_rev]
  exact hσ.2 a ha

end D69N.K3

namespace D69N

/-- **Node K3.** There is an absolute constant `C` (the proof gives `C = 84`) such that, for a
kernel `w` with smearing length `s` and neutral charges `σ`, `ρ` in balls of radius `b`:

1. at distance `r ≥ max(s + b, 2b)` from the centre, the potential of `ρ` is at most `C|ρ|b/r²`, and
   it differs from the dipole potential by at most `C|ρ|b²/r³`;
2. `|D_w(σ, ρ)| ≤ C|σ||ρ|b²/r³` if the centres have distance `r ≥ max(s + 2b, 8b)`;
3. the potential of `ρ` changes by at most `C|ρ|b²/r³` over a distance `2b`, at distance
   `r ≥ max(s + 4b, 16b)`. -/
theorem K3_ChargeBounds_holds : K3_ChargeBounds := by
  refine ⟨84, by norm_num, fun c₀ s b w hw hs hb => ⟨fun y z ρ hρ h1 h2 => ⟨?_, ?_⟩,
    fun y y' σ ρ hσ hρ h1 h2 => ?_, fun y z z' ρ hρ hz h1 h2 => ?_⟩⟩
  · have hA := K3.absCharge_nonneg ρ
    refine (K3.abs_pot_le hw hρ h1 (by linarith) h2).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hA hb.le]
  · have hA := K3.absCharge_nonneg ρ
    refine (K3.abs_pot_sub_dipole_le hw hρ h1 (by linarith) h2).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hA (sq_nonneg b)]
  · have hA := mul_nonneg (K3.absCharge_nonneg σ) (K3.absCharge_nonneg ρ)
    refine (K3.abs_Dw_le hw hσ hρ hb.le h1 (by linarith) (by linarith)).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hA (sq_nonneg b)]
  · refine (K3.abs_pot_sub_pot_le hw hρ hb.le hz (by linarith) (by linarith)
      (by linarith)).trans (le_of_eq ?_)
    ring

end D69N

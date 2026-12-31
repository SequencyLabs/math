import Results.Exchange.Defs

/-! Geometry of the set `M_δ` (part of package B21). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Unif

variable {n : ℕ}

/-- Splitting of a squared norm along a unit vector. -/
theorem norm_sq_perp {c e y : E3} (he : ‖e‖ = 1) :
    ‖y - c‖ ^ 2 = inner ℝ (y - c) e ^ 2 + ‖perp c e y‖ ^ 2 := by
  unfold perp
  rw [norm_sub_sq_real (y - c), inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- A point near the axis, far along it, has norm close to its longitudinal part. -/
theorem norm_along {c e y : E3} {a d : ℝ} (he : ‖e‖ = 1) (hd : 0 < d) (ha : 0 < a)
    (hl : d * a / 2 ≤ inner ℝ (y - c) e) (hr : ‖perp c e y‖ ≤ √a / d) :
    inner ℝ (y - c) e ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ inner ℝ (y - c) e + 1 / d ^ 3 := by
  have h := norm_sq_perp (c := c) (y := y) he
  set l := inner ℝ (y - c) e with hle
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have h1 : ‖perp c e y‖ ^ 2 ≤ a / d ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rwa [div_pow, Real.sq_sqrt ha.le] at this
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_, ?_⟩
  · rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h2 : a / d ^ 2 ≤ 2 * l * (1 / d ^ 3) := by
    have e1 : 2 * l * (1 / d ^ 3) = 2 * l / d / d ^ 2 := by field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hd]; linarith
  rw [h]
  have h3 : 0 ≤ (1 / d ^ 3 : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- The axis is a unit vector. -/
theorem norm_ax {a : ℝ} (ha : 0 < a) {C : Fin n → E3} (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 := by
  unfold ax
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, hC q p hpq.symm, inv_mul_cancel₀ ha.ne']

/-- The second moving nucleus lies on the axis. -/
theorem nuc_q {a : ℝ} (ha : 0 < a) (C : Fin n → E3) (p q : Fin n) :
    C q = C p + a • ax C a p q := by
  unfold ax; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]; abel

/-- The projection of a third nucleus on the axis. -/
theorem inner_third {a : ℝ} (ha : 0 < a) {C : Fin n → E3} (hC : Equi a C) {p q j : Fin n}
    (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    inner ℝ (ax C a p q) (C j - C p) = a / 2 := by
  have h := norm_sub_sq_real (C q - C p) (C j - C p)
  rw [sub_sub_sub_cancel_right, hC q j hjq.symm, hC q p hpq.symm, hC j p hjp] at h
  unfold ax
  rw [real_inner_smul_left]
  have : inner ℝ (C q - C p) (C j - C p) = a ^ 2 / 2 := by linarith
  rw [this]; field_simp

/-- A point near the segment between two nuclei is far from the third one. -/
theorem third_far {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (h4 : 4 ≤ d * √a) {C : Fin n → E3}
    (hC : Equi a C) {p q j : Fin n} (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) {y : E3}
    (hr : ‖perp (C p) (ax C a p q) y‖ ≤ √a / d) : a / 2 ≤ ‖y - C j‖ := by
  have he := norm_ax ha hC hpq
  have h := norm_sq_perp (c := C p) (y := y) he
  have h1 := norm_sub_sq_real (y - C p) (C j - C p)
  rw [sub_sub_sub_cancel_right, hC j p hjp] at h1
  have h2 : inner ℝ (y - C p) (C j - C p)
      = inner ℝ (y - C p) (ax C a p q) * (a / 2)
        + inner ℝ (perp (C p) (ax C a p q) y) (C j - C p) := by
    rw [← inner_third ha hC hpq hjp hjq]
    unfold perp
    rw [inner_sub_left (y - C p) (inner ℝ (y - C p) (ax C a p q) • ax C a p q),
      real_inner_smul_left]
    ring
  have h3 : inner ℝ (perp (C p) (ax C a p q) y) (C j - C p) ≤ √a / d * a := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hC j p hjp]
    exact mul_le_mul_of_nonneg_right hr ha.le
  have h5 : √a / d ≤ a / 4 := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg a)
    rw [mul_assoc, Real.mul_self_sqrt ha.le] at this
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 ha.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  set l := inner ℝ (y - C p) (ax C a p q)
  nlinarith [sq_nonneg (l - a / 2), sq_nonneg ‖perp (C p) (ax C a p q) y‖]

/-- What is used of a point of `M_δ` for large `a`. -/
structure Pt (C : Fin n → E3) (a d : ℝ) (p q : Fin n) (x : Pos n) : Prop where
  /-- Every electron is away from the far end. -/
  r_le : ∀ i, ‖x i - C i‖ ≤ (1 - d / 2) * a
  /-- The moving electrons are away from their nuclei. -/
  own : ∀ i, i = p ∨ i = q → d * a / 2 ≤ ‖x i - C i‖
  /-- The other electrons stay at home. -/
  rest : ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 1 / d
  /-- Distance of `x_p` from `C_q`. -/
  Rp : d * a / 2 ≤ ‖x p - C q‖
  /-- Distance of `x_q` from `C_p`. -/
  Rq : d * a / 2 ≤ ‖x q - C p‖
  /-- The excess of `x_p`. -/
  Ep : exc (C p) (C q) a (x p) ≤ 2 / d ^ 3
  /-- The excess of `x_q`. -/
  Eq : exc (C q) (C p) a (x q) ≤ 2 / d ^ 3
  /-- The two distances add up to about `a`. -/
  sum : ‖x p - C p‖ + ‖x q - C q‖ ≤ a + 2 + 2 / d ^ 3
  /-- The moving electrons are separated. -/
  sep : d * √a ≤ ‖x q - x p‖
  /-- The slab. -/
  slab_le : |slab C a p q x| ≤ 2
  /-- A third nucleus is far from the moving electrons. -/
  nuc : ∀ i j, i = p ∨ i = q → j ≠ p → j ≠ q → a / 2 ≤ ‖x i - C j‖

/-- The facts about a point of `M_δ`. -/
theorem pt_of_mem {C : Fin n → E3} {a d : ℝ} {p q : Fin n} {x : Pos n} (ha : 0 < a) (hd : 0 < d)
    (hC : Equi a C) (hpq : p ≠ q) (h4 : 4 ≤ d * √a)
    (h1 : 1 + 1 / d ^ 3 ≤ d * a / 2) (h2 : 1 / d ≤ (1 - d / 2) * a)
    (hx : x ∈ Mdel C a p q d) : Pt C a d p q x := by
  obtain ⟨hs, hz0, hz1, hρp, hρq, hsep, hrest⟩ := hx
  have he := norm_ax ha hC hpq
  have hq := nuc_q ha C p q
  have hK : (0 : ℝ) ≤ 1 / d ^ 3 := by positivity
  have h2K : (2 : ℝ) / d ^ 3 = 1 / d ^ 3 + 1 / d ^ 3 := by ring
  set e := ax C a p q with hedef
  set lp := inner ℝ (x p - C p) e with hlp
  set lq := inner ℝ (x q - C p) e with hlq
  have hsl : slab C a p q x = lq - lp := by
    rw [hlp, hlq, ← inner_sub_left, sub_sub_sub_cancel_right]; rfl
  have hmid : mid C a p q x = (lp + lq) / 2 := rfl
  rw [hmid] at hz0 hz1
  obtain ⟨hs0, hs1⟩ := abs_le.1 hs
  rw [hsl] at hs0 hs1
  have flip : ∀ y : E3, inner ℝ (y - C q) (-e) = a - inner ℝ (y - C p) e := by
    intro y
    rw [hq, inner_neg_right, ← sub_sub, inner_sub_left (y - C p), real_inner_smul_left,
      real_inner_self_eq_norm_sq, he]
    ring
  have perpf : ∀ y : E3, perp (C q) (-e) y = perp (C p) e y := by
    intro y
    have hy : y - C q = y - C p - a • e := by rw [hq]; abel
    unfold perp
    rw [flip y, hy, smul_neg, sub_smul]; abel
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have P1 := norm_along (c := C p) (y := x p) (a := a) (d := d) he hd ha
    (by rw [← hlp]; linarith) hρp
  have P2 := norm_along (c := C q) (y := x p) (a := a) (d := d) he' hd ha
    (by rw [flip, ← hlp]; linarith) (by rw [perpf]; exact hρp)
  have Q1 := norm_along (c := C q) (y := x q) (a := a) (d := d) he' hd ha
    (by rw [flip, ← hlq]; linarith) (by rw [perpf]; exact hρq)
  have Q2 := norm_along (c := C p) (y := x q) (a := a) (d := d) he hd ha
    (by rw [← hlq]; linarith) hρq
  rw [flip, ← hlp] at P2
  rw [flip, ← hlq] at Q1
  rw [← hlp] at P1
  rw [← hlq] at Q2
  have third : ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 1 / d := hrest
  refine
    { r_le := fun i => ?_
      own := fun i hi => ?_
      rest := third
      Rp := by linarith [P2.1]
      Rq := by linarith [Q2.1]
      Ep := by unfold exc; rw [h2K]; linarith [P1.2, P2.2]
      Eq := by unfold exc; rw [h2K]; linarith [Q1.2, Q2.2]
      sum := by rw [h2K]; linarith [P1.2, Q1.2]
      sep := ?_
      slab_le := hs
      nuc := fun i j hi hjp hjq => ?_ }
  · by_cases hip : i = p
    · subst hip; linarith [P1.2]
    by_cases hiq : i = q
    · subst hiq; linarith [Q1.2]
    exact (third i hip hiq).trans h2
  · rcases hi with rfl | rfl
    · linarith [P1.1]
    · linarith [Q1.1]
  · refine hsep.trans ?_
    have hv : perp (C p) e (x p) - perp (C p) e (x q) = -perp (x p) e (x q) := by
      have : lq - lp = inner ℝ (x q - x p) e := by
        rw [hlp, hlq, ← inner_sub_left, sub_sub_sub_cancel_right]
      unfold perp
      rw [← hlp, ← hlq, ← this, sub_smul]; abel
    rw [hv, norm_neg]
    have := norm_sq_perp (c := x p) (y := x q) he
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [this]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have hρ : ‖perp (C p) e (x i)‖ ≤ √a / d := by
      rcases hi with rfl | rfl
      · exact hρp
      · exact hρq
    exact third_far ha hd h4 hC hpq hjp hjq hρ

end Unif
end Results.Exchange

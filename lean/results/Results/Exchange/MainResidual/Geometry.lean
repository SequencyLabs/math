import Results.Exchange.MainResidual.Cases

/-! (5.2): the geometry of `D_f`, also at coincidences. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange

namespace MR

variable {n : ℕ}

/-- The slab coordinate is at least `a - r_p - r_q`. -/
theorem slab_ge {a : ℝ} (ha : 0 < a) {C : Fin n → E3} {p q : Fin n} (hc : ‖C p - C q‖ = a)
    (y : Pos n) : a - ‖y p - C p‖ - ‖y q - C q‖ ≤ slab C a p q y := by
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  have h0 : ⟪C q - C p, ax C a p q⟫_ℝ = a := by
    unfold ax
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev, hc]
    field_simp
  have h1 : ∀ v : E3, |⟪v, ax C a p q⟫_ℝ| ≤ ‖v‖ := fun v => by
    have := abs_real_inner_le_norm v (ax C a p q)
    rwa [he, mul_one] at this
  have e : y q - y p = (C q - C p) + (y q - C q) - (y p - C p) := by abel
  unfold slab
  rw [e, inner_sub_left, inner_add_left, h0]
  have h2 := (abs_le.1 (h1 (y q - C q))).1
  have h3 := (abs_le.1 (h1 (y p - C p))).2
  linarith

/-- An electron of `D_f` is at most `a - m/2 + Λ` from its nucleus. -/
theorem near_le {a A : ℝ} {c c' y : E3} (B : Big a A) (ex : exc c c' a y ≤ Lam a)
    (far : mm a / 2 ≤ ‖y - c'‖) : ‖y - c‖ ≤ a - mm a / 2 + Lam a ∧ ‖y - c‖ ≤ a := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  unfold exc at ex
  exact ⟨by linarith, by linarith⟩

/-- `0 ≤ τ < a` for `r ≤ a`. -/
theorem tau_lt {a A r : ℝ} (B : Big a A) (T : TauSize A) (h0 : 0 ≤ r) (h : r ≤ a) :
    0 ≤ tau (R0 a) r ∧ tau (R0 a) r < a := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hlg := B.lg
  obtain ⟨t0, _, thi, _⟩ := T (R0 a) r (by linarith) h0
  refine ⟨t0, ?_⟩
  have hR0 : R0 a = 3 * Real.log a := rfl
  have hmax : max (r - R0 a) 0 ≤ a - R0 a := max_le (by linarith) (by linarith)
  have hlog : Real.log (max 1 (r / R0 a)) ≤ Real.log a := by
    refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) ?_)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA := B.hA
  linarith

/-- The smoothed positions do not meet each other or the other nucleus. -/
theorem stars_sep {a A : ℝ} (B : Big a A) {C : Fin n → E3} {p q : Fin n} (hpq : p ≠ q)
    (hc : ‖C p - C q‖ = a) {y : Pos n} (hs : y ∉ sing C)
    (ex1 : exc (C p) (C q) a (y p) ≤ Lam a) (ex2 : exc (C q) (C p) a (y q) ≤ Lam a)
    (far1 : mm a / 2 ≤ ‖y p - C q‖) (far2 : mm a / 2 ≤ ‖y q - C p‖) :
    star a (C p) (y p) ≠ star a (C q) (y q) ∧ star a (C p) (y p) ≠ C q ∧
      star a (C q) (y q) ≠ C p := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have h1 : y p ≠ C q := fun h => hs (Or.inl ⟨p, q, h⟩)
  have h2 : y q ≠ C p := fun h => hs (Or.inl ⟨q, p, h⟩)
  have h12 : y p ≠ y q := fun h => hs (Or.inr ⟨p, q, hpq, h⟩)
  have other : ∀ c c' w : E3, ‖c - c'‖ = a → w ≠ c' → star a c w ≠ c' := by
    intro c c' w hcc hw h
    rcases le_or_gt (2 * R0 a) ‖w - c‖ with h3 | h3
    · exact hw (by rw [← h]; exact (star_far hR0 h3).symm)
    · have h4 := rad_le a c w
      rw [h, norm_sub_rev, hcc] at h4
      linarith
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  refine ⟨?_, other _ _ _ hc h1, other _ _ _ hcqp h2⟩
  have key : ∀ c c' u w : E3, ‖c - c'‖ = a → ‖u - c‖ < 2 * R0 a → exc c' c a w ≤ Lam a →
      mm a / 2 ≤ ‖w - c‖ → star a c u ≠ star a c' w := by
    intro c c' u w hcc hu ex far h
    have h3 := (rad_le a c u).trans_lt hu
    have h4 := rad_le a c' w
    rw [← h] at h4
    have h5 := norm_sub_le_norm_sub_add_norm_sub c (star a c u) c'
    rw [hcc, norm_sub_rev c] at h5
    unfold exc at ex
    linarith
  rcases lt_or_ge ‖y p - C p‖ (2 * R0 a) with h3 | h3
  · exact key _ _ _ _ hc h3 ex2 far2
  rcases lt_or_ge ‖y q - C q‖ (2 * R0 a) with h4 | h4
  · exact (key _ _ _ _ hcqp h4 ex1 far1).symm
  rw [star_far hR0 h3, star_far hR0 h4]
  exact h12

/-- The smoothed position is `C²` everywhere. -/
theorem contDiff_rad {a : ℝ} (hR : 0 < R0 a) (c : E3) :
    ContDiff ℝ 2 (rad a c) ∧ ContDiff ℝ 2 (star a c) := by
  have key : ∀ y : E3, ContDiffAt ℝ 2 (rad a c) y ∧ ContDiffAt ℝ 2 (star a c) y := by
    intro y
    rcases eq_or_ne y c with rfl | hy
    · have hev : ∀ᶠ w in 𝓝 y, sig (‖w - y‖ / R0 a - 1) = 0 := by
        have h : ∀ᶠ w in 𝓝 y, ‖w - y‖ < R0 a := by
          have : Tendsto (fun w : E3 => ‖w - y‖) (𝓝 y) (𝓝 0) := by
            have hc : Continuous fun w : E3 => ‖w - y‖ := by fun_prop
            simpa using hc.tendsto y
          exact this.eventually_lt_const hR
        filter_upwards [h] with w hw
        refine (sig_low ?_).1
        rw [sub_nonpos, div_le_one hR]; exact hw.le
      constructor
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hev] with w hw
        simp [rad, hw]
      · refine (contDiffAt_const (c := y)).congr_of_eventuallyEq ?_
        filter_upwards [hev] with w hw
        simp [star, hw]
    · have hn : ContDiffAt ℝ 2 (fun w : E3 => ‖w - c‖) y :=
        (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)
      have hs : ContDiffAt ℝ 2 (fun w : E3 => sig (‖w - c‖ / R0 a - 1)) y :=
        contDiff_sig.contDiffAt.comp y ((hn.div_const _).sub contDiffAt_const)
      exact ⟨hs.mul hn, contDiffAt_const.add (hs.smul (contDiffAt_id.sub contDiffAt_const))⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun y => (key y).1,
    contDiff_iff_contDiffAt.2 fun y => (key y).2⟩

/-- `h` in terms of norms of the smoothed positions. -/
theorem hfun_eq (C : Fin n → E3) (a : ℝ) (p q : Fin n) (y : Pos n) :
    hfun C a p q y
      = Real.log (frep (‖star a (C q) (y q) - star a (C p) (y p)‖
            + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) / frep (2 * a))
        - Real.log ((1 + (‖star a (C p) (y p) - C q‖ - rad a (C p) (y p) + a)) / (1 + 2 * a))
        - Real.log ((1 + (‖star a (C q) (y q) - C p‖ - rad a (C q) (y q) + a)) / (1 + 2 * a))
        + Fpq a (tau (R0 a) ‖y p - C p‖) (tau (R0 a) ‖y q - C q‖) := by
  unfold hfun xiS slab stars ti xij
  rw [norm_star_sub, norm_star_sub]

/-- The attraction coordinate of the smoothed position is not negative. -/
theorem xiS_pos {a : ℝ} {c c' y : E3} (hc : ‖c - c'‖ = a) :
    0 ≤ ‖star a c y - c'‖ - rad a c y + a := by
  have h := norm_sub_le_norm_sub_add_norm_sub (star a c y) c' c
  rw [norm_sub_rev c' c, hc, norm_star_sub] at h
  linarith

/-- `f > 0` on the half line. -/
theorem frep_pos {x : ℝ} (hx : 0 ≤ x) : 0 < frep x := by
  have := one_le_frep hx; linarith

end MR

open MR

variable {n : ℕ}

/-- (5.2), the geometry of `D_f`. -/
theorem geometry (hn : n = 2 ∨ n = 3) {K : ℝ} (hK : 1 ≤ K) : ∀ᶠ a in atTop, ∀ C : Fin n → E3,
    Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Df C a K p q, x ∉ sing C →
      -(10 * K * Real.log a) ≤ slab C a p q x ∧
      mm a / 2 - Lam a ≤ ‖x p - C p‖ + slab C a p q x ∧
      mm a / 2 - Lam a ≤ ‖x q - C q‖ + slab C a p q x ∧
      ‖x p - C p‖ ≤ a ∧ ‖x q - C q‖ ≤ a ∧
      ‖x p - C q‖ ≤ xij (C p) (C q) a (x p) ∧ ‖x q - C p‖ ≤ xij (C q) (C p) a (x q) ∧
      min ‖x p - C q‖ ‖x q - C p‖ / 3 ≤ a - |ti C a p x - ti C a q x| ∧
      stars C a x p ≠ stars C a x q := by
  obtain ⟨A, hA⟩ := tau_size
  have T : TauSize A := hA
  filter_upwards [ev_big A] with a B C hC p q hpq x hx hsing
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have E₁ : Elec a (C p) (C q) (x p) :=
    ⟨hC p q hpq, fun h => hsing (Or.inl ⟨p, p, h⟩), hx.2.1, hx.2.2.2.1⟩
  have E₂ : Elec a (C q) (C p) (x q) :=
    ⟨hC q p hpq.symm, fun h => hsing (Or.inl ⟨q, q, h⟩), hx.2.2.1, hx.2.2.2.2.1⟩
  obtain ⟨_, ra1, _, _, t10, t1, _, _⟩ := E₁.facts B T
  obtain ⟨_, ra2, _, _, t20, t2, _, _⟩ := E₂.facts B T
  have hs := slab_ge ha (hC p q hpq) x
  have hsum := hx.1
  have ex1 := hx.2.1
  have ex2 := hx.2.2.1
  unfold exc at ex1 ex2
  have far1 := hx.2.2.2.1
  have far2 := hx.2.2.2.2.1
  refine ⟨by linarith, by linarith, by linarith, ra1, ra2, ?_, ?_, ?_,
    (stars_sep B hpq (hC p q hpq) hsing hx.2.1 hx.2.2.1 far1 far2).1⟩
  · unfold xij; linarith
  · unfold xij; linarith
  · have h1 := min_le_left ‖x p - C q‖ ‖x q - C p‖
    have h2 := min_le_right ‖x p - C q‖ ‖x q - C p‖
    have h3 : |ti C a p x - ti C a q x| ≤ a - min ‖x p - C q‖ ‖x q - C p‖ / 3 := by
      unfold ti
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith

end Results.Exchange

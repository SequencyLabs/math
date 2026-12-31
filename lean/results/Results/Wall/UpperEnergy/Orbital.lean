import Results.Wall.Smear

/-! Radial shell orbitals around the origin, for the trial state of the upper bound `E ≤ C N`. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff
open D69N (E3)

noncomputable section

namespace Results.Wall.UE

/-- The squared radius at the middle of the shell number `l`. -/
def mid (w : ℝ) (l : ℕ) : ℝ := ((l : ℝ) + 1) * w

/-- A smooth bump in the squared radius. -/
def shellBump (w : ℝ) (hw : 0 < w) (l : ℕ) : ContDiffBump (mid w l) :=
  ⟨w / 8, w / 4, by positivity, by linarith⟩

/-- The unnormalized shell function. -/
def shellRaw (w : ℝ) (hw : 0 < w) (l : ℕ) (x : E3) : ℝ := shellBump w hw l (‖x‖ ^ 2)

/-- The normalized shell orbital. -/
def shell (w : ℝ) (hw : 0 < w) (l : ℕ) (x : E3) : ℝ :=
  shellRaw w hw l x / Real.sqrt (∫ y, shellRaw w hw l y ^ 2)

variable {w : ℝ} {hw : 0 < w} {l : ℕ}

/-- The raw shell function is smooth. -/
theorem shellRaw_smooth : ContDiff ℝ ∞ (shellRaw w hw l) :=
  (shellBump w hw l).contDiff.comp (contDiff_norm_sq ℝ)

/-- Where the raw shell function is not zero. -/
theorem shellRaw_supp {x : E3} (h : shellRaw w hw l x ≠ 0) : |‖x‖ ^ 2 - mid w l| < w / 4 := by
  have h' : ‖x‖ ^ 2 ∈ Function.support (shellBump w hw l) := h
  rw [(shellBump w hw l).support_eq, Metric.mem_ball, Real.dist_eq] at h'
  exact h'

/-- The compact shell that carries the orbital, moved to `R`. -/
def shellSet (w : ℝ) (l : ℕ) (R : E3) : Set E3 := {y | |‖y - R‖ ^ 2 - mid w l| ≤ w / 4}

/-- The shell is compact. -/
theorem isCompact_shellSet (R : E3) : IsCompact (shellSet w l R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := R)
      (r := Real.sqrt (mid w l + w / 4))).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := (abs_le.1 (show |‖y - R‖ ^ 2 - mid w l| ≤ w / 4 from hy)).2
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- The raw shell function has compact support. -/
theorem shellRaw_compact : HasCompactSupport (shellRaw w hw l) :=
  HasCompactSupport.intro (isCompact_shellSet (w := w) (l := l) 0) fun x hx => by
    by_contra h
    exact hx (by simpa [shellSet] using (shellRaw_supp h).le)

/-- The norm of the raw shell function is positive. -/
theorem shellRaw_int_pos : 0 < ∫ y, shellRaw w hw l y ^ 2 := by
  have hc : Continuous fun y => shellRaw w hw l y ^ 2 := shellRaw_smooth.continuous.pow 2
  have hs : HasCompactSupport fun y => shellRaw w hw l y ^ 2 :=
    shellRaw_compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hm : 0 ≤ mid w l := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    exact mul_nonneg (by linarith) hw.le
  set p : E3 := Real.sqrt (mid w l) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hp
  have hn : ‖p‖ ^ 2 = mid w l := by
    rw [hp, Sm.norm_axis, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hm]
  have h1 : shellRaw w hw l p = 1 := by
    rw [shellRaw, hn]
    exact (shellBump w hw l).one_of_mem_closedBall
      (Metric.mem_closedBall_self (shellBump w hw l).rIn_pos.le)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun y => sq_nonneg _)
    (x := p) ?_
  rw [h1]; norm_num

/-- The orbital is smooth. -/
theorem shell_smooth : ContDiff ℝ ∞ (shell w hw l) := shellRaw_smooth.div_const _

/-- The orbital is radial. -/
theorem shell_radial (x y : E3) (h : ‖x‖ = ‖y‖) : shell w hw l x = shell w hw l y := by
  simp only [shell, shellRaw, h]

/-- Where the orbital is not zero. -/
theorem shell_supp {x : E3} (h : shell w hw l x ≠ 0) : |‖x‖ ^ 2 - mid w l| < w / 4 :=
  shellRaw_supp fun h0 => h (by rw [shell, h0, zero_div])

/-- The orbital has compact support. -/
theorem shell_compact : HasCompactSupport (shell w hw l) :=
  HasCompactSupport.intro (isCompact_shellSet (w := w) (l := l) 0) fun x hx => by
    by_contra h
    exact hx (by simpa [shellSet] using (shell_supp h).le)

/-- The orbital is normalized. -/
theorem shell_norm : ∫ y, shell w hw l y ^ 2 = 1 := by
  have h := shellRaw_int_pos (w := w) (hw := hw) (l := l)
  simp only [shell, div_pow, Real.sq_sqrt h.le]
  rw [integral_div, div_self h.ne']

/-- The density of the orbital is a smooth radial density supported in the ball of radius `a`. -/
theorem shell_rad {a : ℝ} (ha : 0 < a) (hl : ((l : ℝ) + 2) * w ≤ a ^ 2) :
    Sm.Rad a fun x => shell w hw l x ^ 2 where
  pos := ha
  smooth := shell_smooth.pow 2
  radial x y h := by rw [shell_radial x y h]
  zero x hx := by
    by_contra h
    have h1 := (abs_lt.1 (shell_supp (w := w) (hw := hw) (l := l) (x := x)
      (fun h0 => h (by rw [h0]; ring)))).2
    have h2 : a ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ ha.le hx 2
    unfold mid at h1
    nlinarith

/-- The tail in Newton's theorem is not negative for a nonnegative density. -/
theorem tail_nonneg {ρ : E3 → ℝ} (h : ∀ x, 0 ≤ ρ x) {R : ℝ} (hR : 0 < R) : 0 ≤ Sm.tail ρ R := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht : R < t := ht
  have h1 : 0 < t := hR.trans ht
  have h2 : 0 ≤ t - R := by linarith
  exact mul_nonneg (h _) (by positivity)

/-- The tail vanishes outside the support. -/
theorem tail_zero {a : ℝ} {ρ : E3 → ℝ} (h : Sm.Rad a ρ) {R : ℝ} (hR : a ≤ R) : Sm.tail ρ R = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht : R < t := ht
  rw [h.prof_zero (le_trans (le_of_lt (lt_of_le_of_lt hR ht)) (le_abs_self t)), zero_mul]

/-- Newton: the potential is at most that of a point charge. -/
theorem pot_le {a : ℝ} {ρ : E3 → ℝ} (h : Sm.Rad a ρ) (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ y, ρ y = 1)
    {x : E3} (hx : x ≠ 0) : Sm.pot ρ x ≤ 1 / ‖x‖ := by
  rw [h.newton hx, h1]
  linarith [tail_nonneg h0 (norm_pos_iff.2 hx)]

/-- Newton: outside the support the potential is that of a point charge. -/
theorem pot_eq {a : ℝ} {ρ : E3 → ℝ} (h : Sm.Rad a ρ) (h1 : ∫ y, ρ y = 1) {x : E3} (hx : a ≤ ‖x‖) :
    Sm.pot ρ x = 1 / ‖x‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (h.pos.trans_le hx)
  rw [h.newton hx0, h1, tail_zero h hx, sub_zero]

/-- The potential of a nonnegative density is nonnegative. -/
theorem pot_nonneg {ρ : E3 → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (x : E3) : 0 ≤ Sm.pot ρ x :=
  integral_nonneg fun y => mul_nonneg (h0 y) (by positivity)

/-- The potential is bounded. -/
theorem pot_bounded {a : ℝ} {ρ : E3 → ℝ} (h : Sm.Rad a ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (h1 : ∫ y, ρ y = 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, Sm.pot ρ x ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    h.pot_smooth.continuous.continuousOn
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have := hC x (mem_closedBall_zero_iff.2 hx)
    exact le_trans (le_trans (le_abs_self _) this) (le_max_left _ _)
  · have hx' : 1 < ‖x‖ := not_le.1 hx
    refine le_trans (pot_le h h0 h1 (norm_pos_iff.1 (one_pos.trans hx'))) (le_trans ?_
      (le_max_right _ _))
    exact (div_le_one (one_pos.trans hx')).2 hx'.le

end Results.Wall.UE

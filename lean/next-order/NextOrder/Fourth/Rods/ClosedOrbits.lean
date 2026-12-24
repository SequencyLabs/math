module

public import NextOrder.Fourth.Rods.RodPotential
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The closed orbits of the crystal (X3)

* `planar_closed`: a closed planar orbit in one rod has the action at least `S = 2π √F(r₀)`; if
  there is equality, it is the circle of radius `√r₀`, run through once.  With `r = |x'|²` and
  `L = x₁p₂ - x₂p₁` one has `r'' = 8 F'(r)`, `16 L² = 16 F(r) - r'²`.  Orbits through the axis are
  included: `r > 0` for one time is enough for `L² ≥ F(r₀) > 0`.
* `eight_le_act`: an orbit that meets two different rods has the action at least `8 > 2π > S`.
* `closed_action` (X3): the two cases together.
* `flow_circ`, `circPt_closed`: the circle of radius `√r₀`, explicitly.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R12

/-! ### The number `F(r₀)` -/

section shape

variable {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀)

include hr

theorem r₀_pos : 0 < r₀ := hr.pos.trans hr.lt

theorem FB_pos : 0 < FB r₀ := mul_pos (r₀_pos hr) (one_pos.trans_le (one_le_GB r₀))

theorem FB_lt_one : FB r₀ < 1 := by
  have h : StrictMonoOn FB (Icc r₀ 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    contDiff_FB.continuous.continuousOn fun s hs => by
      rw [interior_Icc] at hs; exact hr.up' s hs
  have h1 := h (left_mem_Icc.2 hr.lt_one.le) (right_mem_Icc.2 hr.lt_one.le) hr.lt_one
  rwa [FB_eq 1, GB_of_one_le le_rfl, one_mul] at h1

theorem circS_lt : circS r₀ < 8 := by
  have h1 : √(FB r₀) < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using FB_lt_one hr)
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  rw [circS]
  nlinarith

/-- If the angular velocity is right, the action determines the period. -/
theorem eq_circT {T : ℝ} (h : T * (2 * GB r₀) = circS r₀) : T = circT r₀ := by
  have h0 := r₀_pos hr
  have hF := FB_pos hr
  have h1 : 0 < √(FB r₀) := Real.sqrt_pos.2 hF
  have h2 : √(FB r₀) ^ 2 = r₀ * GB r₀ := Real.sq_sqrt hF.le
  have h3 : 0 < GB r₀ := one_pos.trans_le (one_le_GB r₀)
  rw [circS] at h
  rw [circT, eq_div_iff h1.ne']
  refine mul_right_cancel₀ (mul_pos two_pos h3).ne' ?_
  linear_combination √(FB r₀) * h + 2 * Real.pi * h2

theorem circT_mul : circT r₀ * (2 * GB r₀) = circS r₀ := by
  have hF := FB_pos hr
  have h1 : 0 < √(FB r₀) := Real.sqrt_pos.2 hF
  have h2 : √(FB r₀) ^ 2 = r₀ * GB r₀ := Real.sq_sqrt hF.le
  rw [circS, circT]
  field_simp
  linear_combination -h2

/-! ### Closed orbits in one rod -/

/-- **A closed planar orbit in one rod.** -/
theorem planar_closed {a b p q : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ha : ∀ t, HasDerivAt a (2 * p t) t) (hb : ∀ t, HasDerivAt b (2 * q t) t)
    (hp : ∀ t, HasDerivAt p (2 * deriv GB (a t ^ 2 + b t ^ 2) * a t) t)
    (hq : ∀ t, HasDerivAt q (2 * deriv GB (a t ^ 2 + b t ^ 2) * b t) t)
    (hE : ∀ t, p t ^ 2 + q t ^ 2 = GB (a t ^ 2 + b t ^ 2))
    (ca : ∀ t, a (t + T) = a t) (cb : ∀ t, b (t + T) = b t) :
    circS r₀ ≤ ∫ t in (0 : ℝ)..T, 2 * (p t ^ 2 + q t ^ 2) ∧
      (∫ t in (0 : ℝ)..T, 2 * (p t ^ 2 + q t ^ 2) = circS r₀ → T = circT r₀ ∧
        a 0 ^ 2 + b 0 ^ 2 = r₀ ∧ a 0 * p 0 + b 0 * q 0 = 0) := by
  let r : ℝ → ℝ := fun t => a t ^ 2 + b t ^ 2
  let r' : ℝ → ℝ := fun t => 4 * (a t * p t + b t * q t)
  set L : ℝ := a 0 * q 0 - b 0 * p 0 with hLdef
  -- the angular momentum is constant
  have hL : ∀ t, a t * q t - b t * p t = L := fun t => by
    have h1 : ∀ t, HasDerivAt (fun t => a t * q t - b t * p t) 0 t := fun t =>
      (((ha t).mul (hq t)).sub ((hb t).mul (hp t))).congr_deriv (by ring)
    exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have h1 : ∀ t, HasDerivAt r (r' t) t := fun t =>
    (((ha t).pow 2).add ((hb t).pow 2)).congr_deriv (by simp only [r']; push_cast; ring)
  have h2 : ∀ t, HasDerivAt r' (8 * (GB (r t) + r t * deriv GB (r t))) t := fun t => by
    refine ((((ha t).mul (hp t)).add ((hb t).mul (hq t))).const_mul 4).congr_deriv ?_
    simp only [r]
    linear_combination 8 * hE t
  have h3 : ∀ t, r' t ^ 2 = 16 * (FB (r t) - L ^ 2) := fun t => by
    rw [FB_eq, ← hL t]
    simp only [r, r']
    rw [← hE t]
    ring
  have hpos : ∀ s, 0 < s → s < r₁ ∨ r₀ < s → 0 < GB s + s * deriv GB s := fun s hs h => by
    rw [← deriv_FB]
    rcases h with h | h
    · exact hr.up s ⟨hs, h⟩
    · rcases lt_or_ge s 1 with h4 | h4
      · exact hr.up' s ⟨h, h4⟩
      · rw [deriv_FB, GB_of_one_le h4, deriv_GB_of_one_le h4]; norm_num
  -- the orbit does not stay on the axis
  have h0 : ∃ t, 0 < r t := by
    by_contra hcon
    push Not at hcon
    have ha0 : ∀ t, a t = 0 := fun t => by
      have := hcon t; simp only [r] at this
      nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    have hb0 : ∀ t, b t = 0 := fun t => by
      have := hcon t; simp only [r] at this
      nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    have hp0 : 2 * p 0 = 0 := (ha 0).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall ha0))
    have hq0 : 2 * q 0 = 0 := (hb 0).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall hb0))
    have h4 := hE 0
    rw [show p 0 = 0 by linarith, show q 0 = 0 by linarith] at h4
    have h5 := one_le_GB (a 0 ^ 2 + b 0 ^ 2)
    linarith
  obtain ⟨h4, h5⟩ := radial_periodic (F := FB) (L2 := L ^ 2) hT hr.lt
    (fun s _ => hasDerivAt_FB' s) (fun s hs => deriv_FB s ▸ hr.down s hs) hpos h0 h1 h2 h3
    fun t => by simp only [r, ca, cb]
  have h6 : √(FB r₀) ≤ |L| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h4
  have hF := FB_pos hr
  have hL0 : L ≠ 0 := fun h => by rw [h] at h4; norm_num at h4; linarith
  have cp : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  -- the angle
  have h7 : 2 * Real.pi * |L| ≤ ∫ t in (0 : ℝ)..T, 2 * (p t ^ 2 + q t ^ 2) := by
    have h8 := two_pi_mul_le_action (x := fun t => (a t : ℂ) + b t * Complex.I)
      (p := fun t => (p t : ℂ) + q t * Complex.I) (L := L) hT (by fun_prop)
      (fun t => (((ha t).ofReal_comp).add (((hb t).ofReal_comp).mul_const Complex.I)).congr_deriv
        (by push_cast; ring))
      (fun t => by rw [← hL t]; simp; ring) hL0
      (by have e1 := ca 0; have e2 := cb 0; rw [zero_add] at e1 e2; rw [e1, e2])
    refine h8.trans_eq (intervalIntegral.integral_congr fun t _ => ?_)
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have h8 : 2 * Real.pi * √(FB r₀) ≤ 2 * Real.pi * |L| :=
    mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le
  refine ⟨h8.trans h7, fun heq => ?_⟩
  -- equality
  have h9 : |L| = √(FB r₀) := by
    rw [heq, circS] at h7
    exact le_antisymm (le_of_mul_le_mul_left h7 Real.two_pi_pos) h6
  obtain ⟨m, hm, hm'⟩ := h5 (by rw [← sq_abs, h9, Real.sq_sqrt hF.le])
  let v : ℝ × ℝ → ℝ × ℝ := fun y => (y.2, 8 * deriv FB y.1)
  have hv : ContDiff ℝ 1 v := contDiff_snd.prodMk
    (contDiff_const.mul (((contDiff_infty_iff_deriv.1 contDiff_FB).2.of_le (by simp)).comp
      contDiff_fst))
  have h10 : (fun t => (r (t + m), r' (t + m))) = fun _ => (r₀, 0) := by
    refine Dyn.integralCurve_unique hv (fun t => ?_) (fun t => ?_) (by simp [hm, hm'])
    · have h11 := ((h1 (t + m)).comp_add_const t m).prodMk ((h2 (t + m)).comp_add_const t m)
      refine h11.congr_deriv ?_
      simp only [v, deriv_FB]
    · refine (hasDerivAt_const t _).congr_deriv ?_
      simp only [v, hr.crit, mul_zero]
      rfl
  have h11 : ∀ t, r t = r₀ ∧ r' t = 0 := fun t => by
    have := congrFun h10 (t - m)
    simpa using this
  refine ⟨eq_circT hr ?_, (h11 0).1, by have := (h11 0).2; simp only [r'] at this; linarith⟩
  rw [← heq, intervalIntegral.integral_congr (g := fun _ => 2 * GB r₀) fun t _ => by
    simp only; rw [hE]; congr 2; exact (h11 t).1]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end shape

/-! ### Coordinates -/

/-- The first coordinate. -/
def i₀ (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- The second coordinate. -/
def i₁ (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

theorem sum_two (hd : 2 ≤ d) (f : Fin d → ℝ) :
    (∑ i : Fin d, if (i : ℕ) < 2 then f i else 0) = f (i₀ hd) + f (i₁ hd) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ite_eq_right (by simp)]
  rw [ite_eq_left (by simp), ite_eq_left (by simp), add_zero]
  rfl

theorem sqR_two (hd : 2 ≤ d) (x : Pos d) : sqR x = x (i₀ hd) ^ 2 + x (i₁ hd) ^ 2 :=
  sum_two hd fun i => x i ^ 2

/-- `|v|² = |v'|²` if the other coordinates vanish. -/
theorem norm_sq_eq_sqR {v : Pos d} (h : ∀ i : Fin d, 2 ≤ (i : ℕ) → v i = 0) :
    ‖v‖ ^ 2 = sqR v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · rw [h i (not_lt.1 hi)]; norm_num

theorem hasDerivAt_coord {γ : ℝ → Pos d} {v : Pos d} {t : ℝ} (h : HasDerivAt γ v t) (i : Fin d) :
    HasDerivAt (fun t => γ t i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem bumpW_indep {i : Fin d} (hi : 2 ≤ (i : ℕ)) (s : ℝ) (x : Pos d) :
    bumpW d (x + s • eb i) = bumpW d x := by
  rw [bumpW_eq, bumpW_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have : j ≠ i := fun h => by rw [h] at hj; omega
    simp [this]
  · rfl

/-! ### Orbits that meet two rods -/

/-- The length of a path in one coordinate. -/
theorem abs_sub_le_integral {g g' f : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hf : Continuous f) (h : ∀ t, |g' t| ≤ f t) {u v : ℝ} (huv : u ≤ v) :
    |g v - g u| ≤ ∫ t in u..v, f t := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hg'.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le huv
    (.of_forall fun t _ => by rw [Real.norm_eq_abs]; exact h t) (hf.intervalIntegrable _ _)

/-- Points in two different rods have the distance at least `4` in one coordinate. -/
theorem exists_coord {x y : Pos d} (hx : planR d x < 1) (hy : planR d y < 1)
    (h : ctr x ≠ ctr y) : ∃ i, 4 ≤ |x i - y i| := by
  obtain ⟨i, hi⟩ : ∃ i, ctr x i ≠ ctr y i := by
    by_contra hcon; push Not at hcon; exact h (PiLp.ext hcon)
  rw [ctr_apply, ctr_apply] at hi
  split_ifs at hi with h2
  · refine ⟨i, ?_⟩
    have h3 : ∀ {x : Pos d}, planR d x < 1 → |x i - 6 * round (x i / 6)| < 1 := fun {x} hx => by
      have h4 := sq_le_sqR (x - ctr x) h2
      rw [PiLp.sub_apply, ctr_apply, ite_eq_left h2, ← planR_eq] at h4
      exact (sq_lt_one_iff_abs_lt_one _).1 (h4.trans_lt hx)
    have h4 := abs_lt.1 (h3 hx)
    have h5 := abs_lt.1 (h3 hy)
    have h6 : (1 : ℝ) ≤ |(round (x i / 6) : ℝ) - round (y i / 6)| := by
      have h7 : round (x i / 6) - round (y i / 6) ≠ 0 := fun h => hi (by
        rw [sub_eq_zero.1 h])
      exact_mod_cast Int.one_le_abs h7
    rcases le_abs.1 h6 with h7 | h7
    · exact le_abs.2 (.inl (by linarith [h4.1, h5.2]))
    · exact le_abs.2 (.inr (by linarith [h4.2, h5.1]))
  · exact absurd rfl hi

variable {z : Phase d} {T : ℝ}

theorem flow_periodic {W : Pos d → ℝ} (hW : IsPotential W) (hc : flow W T z = z) (t : ℝ) :
    flow W (t + T) z = flow W t z := by
  rw [(Dyn.isGlobalFlow hW).add, hc]

theorem continuous_flow {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) :
    Continuous fun t => flow W t z :=
  (Dyn.isGlobalFlow hW).cont.comp (by fun_prop : Continuous fun t : ℝ => (t, z))

/-- An orbit that meets two different rods has the action at least `8`. -/
theorem eight_le_act (hz : z ∈ shell (bumpW d)) (hT : 0 < T) (hc : flow (bumpW d) T z = z)
    {t₁ t₂ : ℝ} (h1 : planR d (flow (bumpW d) t₁ z).1 < 1)
    (h2 : planR d (flow (bumpW d) t₂ z).1 < 1)
    (h12 : ctr (flow (bumpW d) t₂ z).1 ≠ ctr (flow (bumpW d) t₁ z).1) :
    8 ≤ act (bumpW d) T z := by
  have hW := isPotential_bump d
  have hf := Dyn.isGlobalFlow hW
  have hcont := continuous_flow hW z
  have hper : Function.Periodic (fun t => flow (bumpW d) t z) T := flow_periodic hW hc
  obtain ⟨i, hi⟩ := exists_coord h2 h1 h12
  obtain ⟨t₃, ht₃, h3⟩ := hper.exists_mem_Ico hT t₂ t₁
  rw [h3] at hi
  have hg : ∀ t, HasDerivAt (fun t => (flow (bumpW d) t z).1 i)
      (2 * (flow (bumpW d) t z).2 i) t := fun t => hasDerivAt_coord (hf.hasDerivAt t z).fst i
  have hc2 : Continuous fun t => 2 * (flow (bumpW d) t z).2 i :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i : Pos d →L[ℝ] ℝ).continuous.comp
      hcont.snd)
  have hcf : Continuous fun t => 2 * ‖(flow (bumpW d) t z).2‖ ^ 2 := by fun_prop
  have hle : ∀ t, |2 * (flow (bumpW d) t z).2 i| ≤ 2 * ‖(flow (bumpW d) t z).2‖ ^ 2 := fun t => by
    have h4 : ‖(flow (bumpW d) t z).2‖ ^ 2 = bumpW d (flow (bumpW d) t z).1 :=
      (Dyn.flow_mem_shell hW t z).2 hz
    have h5 := one_le_bumpW d (flow (bumpW d) t z).1
    have h6 : |(flow (bumpW d) t z).2 i| ≤ ‖(flow (bumpW d) t z).2‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
    have h7 := norm_nonneg (flow (bumpW d) t z).2
    rw [abs_mul, abs_two]
    nlinarith
  have h4 := abs_sub_le_integral hg hc2 hcf hle ht₃.1
  have h5 := abs_sub_le_integral hg hc2 hcf hle ht₃.2.le
  simp only [hper t₁] at h5
  rw [abs_sub_comm] at h5
  have h6 : Function.Periodic (fun t => 2 * ‖(flow (bumpW d) t z).2‖ ^ 2) T := fun t => by
    simp only [flow_periodic hW hc]
  have h7 := h6.intervalIntegral_add_eq 0 t₁
  rw [zero_add] at h7
  rw [act, h7, ← intervalIntegral.integral_add_adjacent_intervals
    (hcf.intervalIntegrable t₁ t₃) (hcf.intervalIntegrable _ _)]
  linarith

end R12

open R12

/-- X3.  **Every closed orbit runs through an action `≥ 2π √F(r₀)`**; if there is equality, it is
one of the circles of radius `√r₀`, run through once. -/
theorem closed_action (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) {z : Phase d}
    (hz : z ∈ shell (bumpW d)) {T : ℝ} (hT : 0 < T) (hc : flow (bumpW d) T z = z) :
    circS r₀ ≤ act (bumpW d) T z ∧
    (act (bumpW d) T z = circS r₀ → T = circT r₀ ∧ planR d z.1 = r₀ ∧ planX z = 0 ∧
      ∀ i : Fin d, 2 ≤ (i : ℕ) → z.2 i = 0) := by
  have hW := isPotential_bump d
  have hf := Dyn.isGlobalFlow hW
  have hz0 : flow (bumpW d) 0 z = z := hf.zero z
  by_cases h : ∃ y, ∀ t, planR d (flow (bumpW d) t z).1 < 1 → ctr (flow (bumpW d) t z).1 = ctr y
  · -- the orbit meets one rod only
    obtain ⟨y, hy⟩ := h
    have hp : ∀ t, ∀ i : Fin d, 2 ≤ (i : ℕ) → (flow (bumpW d) t z).2 i = 0 := fun t i hi =>
      Checks.snd_eq_zero_of_closed hW i (bumpW_indep hi)
        ⟨(Dyn.flow_mem_shell hW t z).2 hz, T, hT, by rw [← hf.add, add_comm, hf.add, hc]⟩
    have hx : ∀ i t, HasDerivAt (fun t => ((flow (bumpW d) t z).1 - ctr y) i)
        (2 * (flow (bumpW d) t z).2 i) t := fun i t =>
      hasDerivAt_coord ((hf.hasDerivAt t z).fst.sub_const _) i
    have hξ : ∀ i : Fin d, (i : ℕ) < 2 → ∀ t, HasDerivAt (fun t => (flow (bumpW d) t z).2 i)
        (2 * deriv GB (((flow (bumpW d) t z).1 - ctr y) (i₀ hd) ^ 2 +
          ((flow (bumpW d) t z).1 - ctr y) (i₁ hd) ^ 2) *
            ((flow (bumpW d) t z).1 - ctr y) i) t := fun i hi t => by
      refine (hasDerivAt_coord (hf.hasDerivAt t z).snd i).congr_deriv ?_
      change gradient (bumpW d) (flow (bumpW d) t z).1 i = _
      rw [gradient_bump_eq_solo (hy t), ← sqR_two, PiLp.smul_apply, smul_eq_mul, prj_apply,
        ite_eq_left hi]
    have hE : ∀ t, (flow (bumpW d) t z).2 (i₀ hd) ^ 2 + (flow (bumpW d) t z).2 (i₁ hd) ^ 2 =
        ‖(flow (bumpW d) t z).2‖ ^ 2 := fun t => by
      rw [norm_sq_eq_sqR (hp t), sqR_two hd]
    have h1 := planar_closed hr (T := T) hT (hx (i₀ hd)) (hx (i₁ hd))
      (hξ (i₀ hd) (by simp [i₀])) (hξ (i₁ hd) (by simp [i₁]))
      (fun t => by
        rw [hE, (Dyn.flow_mem_shell hW t z).2 hz, bumpW_eq_solo (hy t), soloW_eq, sqR_two hd])
      (fun t => by simp only [flow_periodic hW hc]) (fun t => by simp only [flow_periodic hW hc])
    simp only [hE, hz0] at h1
    refine ⟨h1.1, fun h2 => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h1.2 h2
    rw [← sqR_two] at h4
    have h6 : ctr z.1 = ctr y := by
      have h7 := hy 0
      rw [hz0] at h7
      exact h7 ((planR_le _ _).trans_lt (h4.trans_lt hr.lt_one))
    refine ⟨h3, by rw [planR_eq, h6, h4], ?_, fun i hi => by simpa only [hz0] using hp 0 i hi⟩
    rw [planX, sum_two hd fun i => near (z.1 i) * z.2 i, ← h5, ← h6]
    rfl
  · -- the orbit meets two rods
    push Not at h
    obtain ⟨t₁, h1, -⟩ := h 0
    obtain ⟨t₂, h2, h3⟩ := h (flow (bumpW d) t₁ z).1
    have h4 := eight_le_act hz hT hc h1 h2 h3
    have h5 := circS_lt hr
    exact ⟨by linarith, fun h6 => by linarith⟩

namespace R12

/-! ### The circle -/

/-- The angular velocity `ω = 2√(F(r₀)/r₀)/√r₀` of the circle. -/
def omC (r₀ : ℝ) : ℝ := 2 * √(FB r₀ / r₀) / √r₀

/-- The position on the circle. -/
def circX (hd : 2 ≤ d) (r₀ t : ℝ) : Pos d :=
  (√r₀ * Real.cos (omC r₀ * t)) • eb (i₀ hd) + (√r₀ * Real.sin (omC r₀ * t)) • eb (i₁ hd)

/-- The momentum on the circle. -/
def circP (hd : 2 ≤ d) (r₀ t : ℝ) : Pos d :=
  (√(FB r₀ / r₀) * -Real.sin (omC r₀ * t)) • eb (i₀ hd) +
    (√(FB r₀ / r₀) * Real.cos (omC r₀ * t)) • eb (i₁ hd)

theorem i₀_ne (hd : 2 ≤ d) : i₀ hd ≠ i₁ hd := fun h => by simp [i₀, i₁] at h

theorem prj_eb {i : Fin d} (hi : (i : ℕ) < 2) : prj d (eb i) = eb i := by
  ext j
  rw [prj_apply]
  split_ifs with h
  · rfl
  · have : j ≠ i := fun e => h (e ▸ hi)
    simp [this]

theorem prj_circX (hd : 2 ≤ d) (r₀ t : ℝ) : prj d (circX hd r₀ t) = circX hd r₀ t := by
  rw [circX, map_add, map_smul, map_smul, prj_eb (by simp [i₀]), prj_eb (by simp [i₁])]

theorem prj_circP (hd : 2 ≤ d) (r₀ t : ℝ) : prj d (circP hd r₀ t) = circP hd r₀ t := by
  rw [circP, map_add, map_smul, map_smul, prj_eb (by simp [i₀]), prj_eb (by simp [i₁])]

theorem circX_zero (hd : 2 ≤ d) (r₀ : ℝ) : circX hd r₀ 0 = √r₀ • eb (i₀ hd) := by simp [circX]

theorem circP_zero (hd : 2 ≤ d) (r₀ : ℝ) : circP hd r₀ 0 = √(FB r₀ / r₀) • eb (i₁ hd) := by
  simp [circP]

theorem circPt_eq (hd : 2 ≤ d) (r₀ : ℝ) : circPt d r₀ = (circX hd r₀ 0, circP hd r₀ 0) := by
  rw [circX_zero, circP_zero, circPt]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
  · by_cases h : (i : ℕ) = 0
    · have : i = i₀ hd := Fin.ext h
      simp [this, i₀]
    · have : i ≠ i₀ hd := fun e => h (by rw [e]; rfl)
      simp [this, h]
  · by_cases h : (i : ℕ) = 1
    · have : i = i₁ hd := Fin.ext h
      simp [this, i₁]
    · have : i ≠ i₁ hd := fun e => h (by rw [e]; rfl)
      simp [this, h]

section circle

variable (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀)

include hr

theorem q_sq : √(FB r₀ / r₀) ^ 2 = GB r₀ := by
  have h0 := r₀_pos hr
  rw [Real.sq_sqrt (div_pos (FB_pos hr) h0).le, FB_eq]
  field_simp

theorem q_pos : 0 < √(FB r₀ / r₀) := Real.sqrt_pos.2 (div_pos (FB_pos hr) (r₀_pos hr))

theorem deriv_GB_r₀ : r₀ * deriv GB r₀ = -GB r₀ := by
  have := hr.crit
  rw [deriv_FB] at this
  linarith

theorem omC_mul : √r₀ * omC r₀ = 2 * √(FB r₀ / r₀) := by
  have h0 := Real.sqrt_pos.2 (r₀_pos hr)
  rw [omC]; field_simp

theorem q_mul_omC : √(FB r₀ / r₀) * omC r₀ = -(2 * deriv GB r₀ * √r₀) := by
  have h0 := r₀_pos hr
  have h1 := Real.sqrt_pos.2 h0
  have h2 := Real.sq_sqrt h0.le
  refine mul_left_cancel₀ h1.ne' ?_
  linear_combination √(FB r₀ / r₀) * omC_mul hr + 2 * q_sq hr + 2 * deriv GB r₀ * h2 +
    2 * deriv_GB_r₀ hr

theorem sqR_circX (t : ℝ) : sqR (circX hd r₀ t) = r₀ := by
  have h2 := Real.sq_sqrt (r₀_pos hr).le
  have h3 := i₀_ne hd
  rw [sqR_two hd]
  simp only [circX, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, h3, h3.symm,
    ite_true, ite_false]
  linear_combination h2 + √r₀ ^ 2 * Real.sin_sq_add_cos_sq (omC r₀ * t)

/-- The circle is an orbit of one rod. -/
theorem flow_circ (t : ℝ) :
    flow (soloW d) t (circPt d r₀) = (circX hd r₀ t, circP hd r₀ t) := by
  have hW := isPotential_solo d
  have h1 : IsTrajectory (soloW d) fun t => (circX hd r₀ t, circP hd r₀ t) := fun t => by
    have h0 : HasDerivAt (fun t => omC r₀ * t) (omC r₀) t := by
      simpa using (hasDerivAt_id t).const_mul (omC r₀)
    have hc := h0.cos
    have hs := h0.sin
    have hx := ((hc.const_mul √r₀).smul_const (eb (i₀ hd))).add
      ((hs.const_mul √r₀).smul_const (eb (i₁ hd)))
    have hp := ((hs.neg.const_mul √(FB r₀ / r₀)).smul_const (eb (i₀ hd))).add
      ((hc.const_mul √(FB r₀ / r₀)).smul_const (eb (i₁ hd)))
    refine (hx.prodMk hp).congr_deriv (Prod.ext ?_ ?_)
    · simp only [circP, smul_add, smul_smul]
      congr 2
      · linear_combination -Real.sin (omC r₀ * t) * omC_mul hr
      · linear_combination Real.cos (omC r₀ * t) * omC_mul hr
    · simp only [gradient_solo, sqR_circX hd hr, prj_circX]
      simp only [circX, smul_add, smul_smul]
      congr 2
      · linear_combination -Real.cos (omC r₀ * t) * q_mul_omC hr
      · linear_combination -Real.sin (omC r₀ * t) * q_mul_omC hr
  have h2 := Dyn.integralCurve_unique (Dyn.IsPotential.contDiff_field_one hW)
    ((Dyn.isGlobalFlow hW).hasDerivAt · (circPt d r₀)) h1
    (((Dyn.isGlobalFlow hW).zero _).trans (circPt_eq hd r₀))
  exact congrFun h2 t

end circle

end R12

/-- The circle is a closed orbit of the shell with the period `T` and the action `S`. -/
theorem circPt_closed (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) :
    circPt d r₀ ∈ shell (soloW d) ∧ flow (soloW d) (circT r₀) (circPt d r₀) = circPt d r₀ ∧
      act (soloW d) (circT r₀) (circPt d r₀) = circS r₀ := by
  have hW := isPotential_solo d
  have h1 : circPt d r₀ ∈ shell (soloW d) := by
    change ‖(circPt d r₀).2‖ ^ 2 = soloW d (circPt d r₀).1
    rw [circPt_eq hd]
    simp only
    rw [soloW_eq, sqR_circX hd hr, circP_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      q_sq hr]
    simp
  refine ⟨h1, ?_, ?_⟩
  · have h2 : omC r₀ * circT r₀ = 2 * Real.pi := by
      have h0 := r₀_pos hr
      have h3 := Real.sqrt_pos.2 h0
      have h4 := Real.sqrt_pos.2 (FB_pos hr)
      have h5 := Real.sq_sqrt h0.le
      rw [omC, circT, Real.sqrt_div (FB_pos hr).le]
      field_simp
      linear_combination -h5
    rw [flow_circ hd hr, circPt_eq hd, circX, circP, circX, circP, h2]
    simp
  · have h2 : ∀ t, ‖(flow (soloW d) t (circPt d r₀)).2‖ ^ 2 = GB r₀ := fun t => by
      have h3 : _ = _ := (Dyn.flow_mem_shell hW t _).2 h1
      rw [h3, flow_circ hd hr, soloW_eq, sqR_circX hd hr]
    simp only [act, h2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, circT_mul hr]

end NextOrder.Fourth.Rods

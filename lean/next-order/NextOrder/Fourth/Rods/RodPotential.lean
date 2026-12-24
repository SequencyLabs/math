module

public import NextOrder.Fourth.Rods.ToolsProfile
public import NextOrder.Class.Frame

/-!
# The potentials of the crystal and of one rod (X1, X2)

With `G(r) = 1 + 5 e^{-1/(1-r)}` for `r < 1`, `G(r) = 1` for `r ≥ 1`, and `x'` the projection of `x`
to the first two coordinates, one rod is `soloW x = G(|x'|²)`, and `∇ soloW x = 2 G'(|x'|²) x'`.

* `exists_isShape` (X2): the data of the profile `F(r) = r G(r)`;
* `isPotential_solo`, `isPotential_bump`: both potentials are smooth, positive and bounded.  Near a
  point `x` the crystal is one rod, the one about the nearest point `ctr x` of `6ℤ²`
  (`bumpW_eventuallyEq`);
* `bumpW_eq_solo`: along an orbit that meets no other rod, the crystal and its gradient are those of
  one rod;
* `exists_bounds_rods` (X1): bounds of all derivatives.  For the crystal they follow from the
  periodicity; one rod is equal to the crystal for `|x'| < 2` and to `1` near all other points.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R12

/-! ### The profile -/

/-- `G(r) = 1 + 5 e^{-1/(1-r)}`, so that `F(r) = r G(r)`. -/
def GB (r : ℝ) : ℝ := 1 + 5 * expNegInvGlue (1 - r)

theorem contDiff_GB : ContDiff ℝ ∞ GB :=
  contDiff_const.add (contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop)))

theorem one_le_GB (r : ℝ) : 1 ≤ GB r := by
  have := expNegInvGlue.nonneg (1 - r)
  rw [GB]; linarith

theorem GB_le (r : ℝ) : GB r ≤ 6 := by
  have := glue_le_one (1 - r)
  rw [GB]; linarith

theorem GB_of_one_le {r : ℝ} (h : 1 ≤ r) : GB r = 1 := by
  rw [GB, expNegInvGlue.zero_of_nonpos (by linarith)]; ring

/-- `G' = 0` where `G` has its minimum `1`. -/
theorem deriv_GB_of_one_le {r : ℝ} (h : 1 ≤ r) : deriv GB r = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun s => by rw [GB_of_one_le h]; exact one_le_GB s)

theorem hasDerivAt_GB (r : ℝ) : HasDerivAt GB (deriv GB r) r :=
  (contDiff_GB.differentiable (by simp) r).hasDerivAt

theorem contDiff_deriv_GB : ContDiff ℝ ∞ (deriv GB) :=
  (contDiff_infty_iff_deriv.1 contDiff_GB).2

theorem hasDerivAt_deriv_GB (r : ℝ) : HasDerivAt (deriv GB) (deriv (deriv GB) r) r :=
  (contDiff_deriv_GB.differentiable (by simp) r).hasDerivAt

theorem FB_eq (r : ℝ) : FB r = r * GB r := rfl

theorem contDiff_FB : ContDiff ℝ ∞ FB := contDiff_id.mul contDiff_GB

theorem hasDerivAt_FB' (r : ℝ) : HasDerivAt FB (GB r + r * deriv GB r) r :=
  ((hasDerivAt_id r).mul (hasDerivAt_GB r)).congr_deriv (by simp)

theorem deriv_FB (r : ℝ) : deriv FB r = GB r + r * deriv GB r := (hasDerivAt_FB' r).deriv

theorem deriv_deriv_FB (r : ℝ) :
    deriv (deriv FB) r = 2 * deriv GB r + r * deriv (deriv GB) r := by
  have e : deriv FB = fun r => GB r + r * deriv GB r := funext deriv_FB
  rw [e]
  exact (((hasDerivAt_GB r).add ((hasDerivAt_id r).mul (hasDerivAt_deriv_GB r))).congr_deriv
    (by simp; ring)).deriv

end R12

open R12

/-- X2.  The radii of the circles exist. -/
theorem exists_isShape : ∃ r₁ r₀, IsShape r₁ r₀ := by
  obtain ⟨r₁, r₀, h0, h1, h2, -, e0, up, dn, up', h3⟩ := exists_shape
  have hd : ∀ {r : ℝ}, r < 1 → deriv FB r = 1 - gB (1 - r) := fun h => (hasDerivAt_FB h).deriv
  refine ⟨r₁, r₀, h0, h1, h2, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [hd (by linarith [hr.2])]; linarith [up r hr]
  · rw [hd (by linarith [hr.2])]; linarith [dn r hr]
  · rw [hd hr.2]; linarith [up' r hr]
  · rw [hd h2, e0, sub_self]
  · have hv : 0 < 1 - r₀ := by linarith
    have e : deriv FB =ᶠ[𝓝 r₀] fun r => 1 - gB (1 - r) := by
      filter_upwards [gt_mem_nhds h2] with r hr using hd hr
    have h4 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r₀ := by
      simpa using (hasDerivAt_id r₀).const_sub 1
    have h5 := ((hasDerivAt_gB hv.ne').comp r₀ h4).const_sub 1
    rw [e.deriv_eq, show deriv (fun r => 1 - gB (1 - r)) r₀ = _ from h5.deriv]
    have h6 : 0 < 1 - 3 * (1 - r₀) := by linarith
    have : 0 < 5 * Real.exp (-1 / (1 - r₀)) * (1 - 3 * (1 - r₀)) / (1 - r₀) ^ 4 := by positivity
    linarith

namespace R12

/-! ### The projection to the plane -/

/-- The projection `x ↦ x'` to the first two coordinates. -/
def prj (d : ℕ) : Pos d →L[ℝ] Pos d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => if (i : ℕ) < 2 then x i else 0
      map_add' := fun x y => by
        ext i
        change ite _ (x i + y i) 0 = ite _ (x i) 0 + ite _ (y i) 0
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        change ite _ (c * x i) 0 = c * ite _ (x i) 0
        split_ifs <;> simp }

theorem prj_apply (x : Pos d) (i : Fin d) : prj d x i = if (i : ℕ) < 2 then x i else 0 := rfl

theorem inner_prj (x y : Pos d) :
    ⟪prj d x, y⟫_ℝ = ∑ i : Fin d, if (i : ℕ) < 2 then x i * y i else 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prj_apply]
  split_ifs <;> simp [mul_comm]

theorem inner_prj_comm (x y : Pos d) : ⟪prj d x, y⟫_ℝ = ⟪x, prj d y⟫_ℝ := by
  rw [inner_prj, real_inner_comm, inner_prj]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem prj_prj (x : Pos d) : prj d (prj d x) = prj d x := by
  ext i; simp only [prj_apply]; split_ifs <;> rfl

/-- `|x'|²`. -/
def sqR (x : Pos d) : ℝ := ∑ i : Fin d, if (i : ℕ) < 2 then x i ^ 2 else 0

theorem sqR_eq (x : Pos d) : sqR x = ⟪prj d x, x⟫_ℝ := by
  rw [inner_prj]; simp only [sqR, sq]

theorem sqR_nonneg (x : Pos d) : 0 ≤ sqR x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem soloW_eq (x : Pos d) : soloW d x = GB (sqR x) := rfl

theorem bumpW_eq (x : Pos d) : bumpW d x = GB (planR d x) := rfl

theorem sq_le_sqR (x : Pos d) {i : Fin d} (hi : (i : ℕ) < 2) : x i ^ 2 ≤ sqR x := by
  have h := Finset.single_le_sum (f := fun i : Fin d => if (i : ℕ) < 2 then x i ^ 2 else 0)
    (fun i _ => by positivity) (Finset.mem_univ i)
  rwa [ite_eq_left hi] at h

theorem hasFDerivAt_sqR (x : Pos d) :
    HasFDerivAt (sqR (d := d)) ((2 : ℝ) • innerSL ℝ (prj d x)) x := by
  have h := (prj d).hasFDerivAt.inner ℝ (hasFDerivAt_id x) (x := x)
  have e : (sqR (d := d)) = fun x => ⟪prj d x, id x⟫_ℝ := funext sqR_eq
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp [inner_prj_comm v x, two_mul, real_inner_comm]

theorem contDiff_sqR : ContDiff ℝ ∞ (sqR (d := d)) := by
  have e : (sqR (d := d)) = fun x => ⟪prj d x, x⟫_ℝ := funext sqR_eq
  rw [e]
  exact (prj d).contDiff.inner ℝ contDiff_id

/-- `∇ soloW x = 2 G'(|x'|²) x'`. -/
theorem gradient_solo (x : Pos d) :
    gradient (soloW d) x = (2 * deriv GB (sqR x)) • prj d x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasDerivAt_GB (sqR x)).comp_hasFDerivAt x (hasFDerivAt_sqR x)).congr_fderiv ?_
  ext v
  simp
  ring

/-- The derivative of `∇ soloW`. -/
theorem hasFDerivAt_gradient_solo (x : Pos d) : HasFDerivAt (gradient (soloW d))
    ((2 * deriv GB (sqR x)) • prj d +
      ((4 * deriv (deriv GB) (sqR x)) • innerSL ℝ (prj d x)).smulRight (prj d x)) x := by
  have e : gradient (soloW d) = fun x => (2 * deriv GB (sqR x)) • prj d x := funext gradient_solo
  rw [e]
  have h := (((hasDerivAt_deriv_GB (sqR x)).comp_hasFDerivAt x (hasFDerivAt_sqR x)).const_mul
    2).smul (prj d).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

end R12

theorem isPotential_solo (d : ℕ) : IsPotential (soloW d) :=
  ⟨contDiff_GB.comp contDiff_sqR, fun x => one_pos.trans_le (one_le_GB (sqR x)), 6,
    fun x => GB_le (sqR x)⟩

namespace R12

/-! ### The crystal near a point -/

/-- The point of `6ℤ²` that is nearest to `x'`. -/
def ctr (x : Pos d) : Pos d := WithLp.toLp 2 fun i => if (i : ℕ) < 2 then 6 * round (x i / 6) else 0

theorem ctr_apply (x : Pos d) (i : Fin d) :
    ctr x i = if (i : ℕ) < 2 then 6 * (round (x i / 6) : ℝ) else 0 := rfl

theorem planR_eq (x : Pos d) : planR d x = sqR (x - ctr x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [PiLp.sub_apply, ctr_apply, ite_eq_left h, near]
  · rfl

theorem planR_nonneg (x : Pos d) : 0 ≤ planR d x := planR_eq x ▸ sqR_nonneg _

/-- The nearest point is the nearest one. -/
theorem planR_le (x y : Pos d) : planR d x ≤ sqR (x - ctr y) := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [PiLp.sub_apply, ctr_apply, ite_eq_left h]
    exact Checks.sub_round_sq_le (x i) (round (y i / 6))
  · rfl

/-- If `x'` lies in the rod about `ctr y`, then `ctr x = ctr y`. -/
theorem ctr_eq_of_lt {x y : Pos d} (h : sqR (x - ctr y) < 9) : ctr x = ctr y := by
  ext i
  rw [ctr_apply, ctr_apply]
  split_ifs with hi
  · have h1 := sq_le_sqR (x - ctr y) hi
    rw [PiLp.sub_apply, ctr_apply, ite_eq_left hi] at h1
    rw [Checks.round_eq_of_sq (h1.trans_lt h)]
  · rfl

/-- The two distances agree, or `x'` lies outside of both rods. -/
theorem planR_eq_or {x y : Pos d} (h : planR d x < 1 → ctr x = ctr y) :
    planR d x = sqR (x - ctr y) ∨ (1 ≤ planR d x ∧ 1 ≤ sqR (x - ctr y)) := by
  rcases lt_or_ge (planR d x) 1 with h1 | h1
  · exact .inl (by rw [← h h1]; exact planR_eq x)
  · exact .inr ⟨h1, h1.trans (planR_le x y)⟩

/-- If no rod but the one about `ctr y` is met, then the crystal is this rod. -/
theorem bumpW_eq_solo {x y : Pos d} (h : planR d x < 1 → ctr x = ctr y) :
    bumpW d x = soloW d (x - ctr y) := by
  rw [bumpW_eq, soloW_eq]
  rcases planR_eq_or h with h1 | ⟨h1, h2⟩
  · rw [h1]
  · rw [GB_of_one_le h1, GB_of_one_le h2]

/-- Near `x` the crystal is one rod. -/
theorem bumpW_eventuallyEq (x : Pos d) :
    bumpW d =ᶠ[𝓝 x] fun y => soloW d (y - ctr x) := by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  refine bumpW_eq_solo fun h => ?_
  ext i
  rw [ctr_apply, ctr_apply]
  split_ifs with hi
  · have h1 : |y i - x i| < 1 := by
      have h2 := PiLp.norm_apply_le (y - x) i
      rw [mem_ball_iff_norm] at hy
      rw [← Real.norm_eq_abs]
      exact h2.trans_lt hy
    have h2 : (y i - 6 * round (y i / 6)) ^ 2 < 1 := by
      have h3 := sq_le_sqR (y - ctr y) hi
      rw [PiLp.sub_apply, ctr_apply, ite_eq_left hi, ← planR_eq] at h3
      exact h3.trans_lt h
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h2)
    have h5 : round (x i / 6) = round (y i / 6) :=
      Checks.round_eq_of_sq (by nlinarith [h3.1, h3.2, h4.1, h4.2])
    rw [h5]
  · rfl

theorem gradient_bump (x : Pos d) :
    gradient (bumpW d) x = (2 * deriv GB (planR d x)) • prj d (x - ctr x) := by
  have h : gradient (bumpW d) x = gradient (soloW d) (x - ctr x) := by
    rw [gradient, (bumpW_eventuallyEq x).fderiv_eq, gradient, fderiv_comp_sub]
  rw [h, gradient_solo, planR_eq]

/-- If no rod but the one about `ctr y` is met, then `∇W` is the gradient of this rod. -/
theorem gradient_bump_eq_solo {x y : Pos d} (h : planR d x < 1 → ctr x = ctr y) :
    gradient (bumpW d) x = (2 * deriv GB (sqR (x - ctr y))) • prj d (x - ctr y) := by
  rw [gradient_bump]
  rcases lt_or_ge (planR d x) 1 with h1 | h1
  · rw [planR_eq, h h1]
  · rw [deriv_GB_of_one_le h1, deriv_GB_of_one_le (h1.trans (planR_le x y))]
    simp

theorem near_add (t : ℝ) (m : ℤ) : near (t + 6 * m) = near t := by
  rw [near, near, show (t + 6 * m) / 6 = t / 6 + m by ring, round_add_intCast]
  push_cast; ring

theorem invariant_bump (d : ℕ) : Geom.Invariant (bumpW d) (.periodic 6) := fun k x => by
  rw [bumpW_eq, bumpW_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (x + latticeVec 6 k) i = x i + 6 * k i from rfl, near_add]

end R12

theorem isPotential_bump (d : ℕ) : IsPotential (bumpW d) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, bumpW_pos d, 6,
    fun x => by linarith [bumpW_le d x]⟩
  exact ContDiffAt.congr_of_eventuallyEq
    ((isPotential_solo d).smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt
      (bumpW_eventuallyEq x)

/-- X1.  Bounds of all derivatives, for the crystal and for one rod. -/
theorem exists_bounds_rods (d : ℕ) : ∃ Bn : ℕ → ℝ, CbB 1 Bn (bumpW d) ∧ CbB 1 Bn (soloW d) := by
  obtain ⟨Bn, h1⟩ := exists_cbB (isPotential_bump d).smooth
    (exists_bound_iteratedFDeriv (by norm_num : (0 : ℝ) < 6) (isPotential_bump d).smooth
      (invariant_bump d))
  refine ⟨fun n => max (Bn n) 1, h1.mono fun n => le_max_left _ _, (isPotential_solo d).smooth,
    fun n x => ?_⟩
  rcases lt_or_ge (sqR x) 4 with h | h
  · -- near `x` one rod is the crystal
    have e : soloW d =ᶠ[𝓝 x] bumpW d := by
      filter_upwards [contDiff_sqR.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
      have h2 : ctr (0 : Pos d) = 0 := by ext i; simp [ctr_apply]
      have h3 : ctr y = ctr (0 : Pos d) := ctr_eq_of_lt (by rw [h2, sub_zero]; linarith)
      rw [bumpW_eq_solo (fun _ => h3), h2, sub_zero]
    rw [(e.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (h1.bound n x).trans (le_max_left _ _)
  · -- near `x` one rod is `1`
    have e : soloW d =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [contDiff_sqR.continuous.continuousAt.eventually
        (lt_mem_nhds (show (1 : ℝ) < sqR x by linarith))] with y hy
      rw [soloW_eq, GB_of_one_le hy.le]
    rw [(e.iteratedFDeriv ℝ n).eq_of_nhds, one_pow, one_mul]
    refine le_trans ?_ (le_max_right _ _)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [iteratedFDeriv_const_of_ne hn]; simp

end NextOrder.Fourth.Rods

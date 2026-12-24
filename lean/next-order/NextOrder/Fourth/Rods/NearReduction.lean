module

public import NextOrder.Fourth.Stub.R5
public import NextOrder.Fourth.Stub.R7
public import NextOrder.Fourth.Stub.R12
public import NextOrder.Fourth.Rods.SymmetryAverage

/-!
# Near the circles the crystal is one rod (third part of T8a)

`near_reduction`: the integral of `avgR C (bumpW d)` over the tube around the circles is
`2 (2π) 6^{d-2}` times the integral over the section at the base point, for the potential `soloW d`
of one rod, up to `O(h^N)`.

*Proof.*  By the invariance under the lattice one may go to the centred cell.  Let `z` be a point of
the tube there.  An isometry and a translation move it to a point `y` near `circPt d r₀`
(`exists_normal_form`).  The orbit of `circPt` stays on the circle of radius `√r₀ < 1`, so the orbit
of `y` stays in `|x'|² < 2` for `|t| ≤ M` (`exists_orbit_near`), and so does the orbit of `z`
(`traj_isometry`).  By `traj_close` the orbits of the potentials `(1+2hs)W` are close to it for
small `h`.  There the crystal and the rod agree (`bumpW_eq_soloW`), so `locality` allows to replace
`bumpW` by `soloW`.  For `h` not small the bound is trivial.  At last `integral_circTube` for the
rod.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R10

/-! ### The crystal and the rod -/

/-- In the ball `|x'| < 3` the crystal is one rod. -/
theorem bumpW_eq_soloW {x : Pos d} (h : R12.sqR x < 9) : bumpW d x = soloW d x := by
  have h2 : R12.ctr (0 : Pos d) = 0 := by ext i; simp [R12.ctr_apply]
  have h3 : R12.ctr x = R12.ctr (0 : Pos d) := R12.ctr_eq_of_lt (by rwa [h2, sub_zero])
  rw [R12.bumpW_eq_solo (fun _ => h3), h2, sub_zero]

theorem soloW_le_bumpW (x : Pos d) : soloW d x ≤ bumpW d x := by
  rcases lt_or_ge (R12.sqR x) 1 with h | h
  · exact (bumpW_eq_soloW (h.trans (by norm_num))).ge
  · rw [R12.soloW_eq, R12.GB_of_one_le h]
    exact one_le_bumpW d x

/-- `|x'|` is Lipschitz: a point near one with `|x'|² ≤ 2` has `|x'| < 3`. -/
theorem sqR_lt_nine {x y : Pos d} (hy : R12.sqR y < 2) (h : ‖x - y‖ ≤ 1) : R12.sqR x < 9 := by
  have e : ∀ x : Pos d, R12.sqR x = ‖R12.prj d x‖ ^ 2 := fun x => by
    rw [R12.sqR_eq, ← real_inner_self_eq_norm_sq, ← R12.inner_prj_comm, R12.prj_prj]
  have h1 : ‖R12.prj d (x - y)‖ ≤ ‖x - y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← e, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  rw [e] at hy ⊢
  have h2 : R12.prj d x = R12.prj d y + R12.prj d (x - y) := by rw [map_sub]; abel
  have h3 := norm_add_le (R12.prj d y) (R12.prj d (x - y))
  rw [← h2] at h3
  have h4 : ‖R12.prj d y‖ < 3 / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h5 : ‖R12.prj d x‖ < 3 := by linarith
  nlinarith [norm_nonneg (R12.prj d x)]

/-- `|x'|²` is invariant under the isometries that fix the axis. -/
theorem sqR_rotate {R : Pos d ≃ₗᵢ[ℝ] Pos d} (hR : ∀ i : Fin d, 2 ≤ (i : ℕ) → R (eb i) = eb i)
    (x : Pos d) : R12.sqR (R x) = R12.sqR x := by
  have := fix_plane hR x x
  simpa only [R12.sqR, sq] using this

/-- `|x'|²` is invariant under the translations along the axis. -/
theorem sqR_add {a : Pos d} (ha : ∀ i : Fin d, (i : ℕ) < 2 → a i = 0) (x : Pos d) :
    R12.sqR (x + a) = R12.sqR x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [PiLp.add_apply, ha i hi, add_zero]
  · rfl

/-! ### The orbits -/

/-- The gradient of a function that is invariant under the motion `x ↦ Rx + a`. -/
theorem gradient_isometry {f : Pos d → ℝ} (hf : Differentiable ℝ f) {R : Pos d ≃ₗᵢ[ℝ] Pos d}
    {a : Pos d} (h : ∀ x, f (R x + a) = f x) (x : Pos d) :
    gradient f (R x + a) = R (gradient f x) := by
  have h1 : HasFDerivAt (fun x => f (R x + a))
      ((fderiv ℝ f (R x + a)).comp (R.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d)) x :=
    (hf (R x + a)).hasFDerivAt.comp x
      ((R.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d).hasFDerivAt.add_const a)
  have h2 : fderiv ℝ f x =
      (fderiv ℝ f (R x + a)).comp (R.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d) := by
    rw [← h1.fderiv]; congr 1; funext x; exact (h x).symm
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨u, rfl⟩ := R.surjective v
  rw [R.inner_map_map]
  simp only [gradient, InnerProductSpace.toDual_symm_apply, h2]
  rfl

/-- Motions that leave `m` and `W` invariant map trajectories to trajectories. -/
theorem traj_isometry {m W : Pos d → ℝ} (hm : Differentiable ℝ m) (hW : Differentiable ℝ W)
    {R : Pos d ≃ₗᵢ[ℝ] Pos d} {a : Pos d} (h1 : ∀ x, m (R x) = m x) (h2 : ∀ x, W (R x + a) = W x)
    {q p : ℝ → Pos d} (h : Traj m W q p) : Traj m W (fun t => R (q t) + a) (fun t => R (p t)) := by
  have hR : ∀ {f : ℝ → Pos d} {f' : Pos d} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun t => R (f t)) (R f') t := fun hf =>
    (R.toContinuousLinearEquiv : Pos d →L[ℝ] Pos d).hasFDerivAt.comp_hasDerivAt _ hf
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h3 := gradient_isometry hm (R := R) (a := 0) (fun x => by rw [add_zero, h1]) (p t)
    rw [add_zero] at h3
    rw [h3]
    exact (hR (h.hq t)).add_const a
  · rw [gradient_isometry hW h2]
    exact hR (h.hp t)

/-- The orbits from the points near `circPt` stay near the axis for bounded times. -/
theorem exists_orbit_near (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B)
    {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) (M : ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ y : Phase d,
      ‖y - circPt d r₀‖ ≤ η → ∃ q p : ℝ → Pos d, Traj C.m (soloW d) q p ∧ q 0 = y.1 ∧ p 0 = y.2 ∧
        ∀ t, |t| ≤ M → R12.sqR (q t) < 2 := by
  have hW := isPotential_solo d
  have hΦ := Dyn.isGlobalFlow hW
  have hcE : Continuous fun y : Phase d => energyH (soloW d) y := by
    unfold energyH
    exact (by fun_prop : Continuous fun y : Phase d => ‖y.2‖ ^ 2).sub
      (hW.smooth.continuous.comp continuous_fst)
  have hE : energyH (soloW d) (circPt d r₀) = 0 := by
    have h : _ = _ := (circPt_closed hd hr).1
    rw [energyH, h, sub_self]
  -- the set of the good pairs is open
  let U : Set (Phase d × ℝ) := {y | R12.sqR (flow (soloW d) y.2 y.1).1 < 2}
  have hU : IsOpen U := isOpen_lt (R12.contDiff_sqR.continuous.comp (continuous_fst.comp
    (hΦ.cont.comp (f := fun y : Phase d × ℝ => (y.2, y.1)) (by fun_prop)))) continuous_const
  have hsub : ({circPt d r₀} : Set (Phase d)) ×ˢ Icc (-M) M ⊆ U := by
    rintro ⟨y, t⟩ ⟨hy, -⟩
    obtain rfl : y = circPt d r₀ := hy
    change R12.sqR _ < 2
    rw [R12.flow_circ hd hr, R12.sqR_circX hd hr]
    linarith [hr.lt_one]
  obtain ⟨u, v, hu, -, hu1, hv1, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
  have h1 : u ∩ {y | energyH (soloW d) y < 1} ∈ 𝓝 (circPt d r₀) :=
    inter_mem (hu.mem_nhds (hu1 rfl)) ((isOpen_lt hcE continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, hE]; norm_num))
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨η / 2, by positivity, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (mem_ball_iff_norm.2 (hy.trans_lt (by linarith)) : y ∈ _)
  refine ⟨_, _, traj_flow C hW (z := y) fun x => ?_, by rw [hΦ.zero], by rw [hΦ.zero],
    fun t ht => huv (⟨h3, hv1 (abs_le.1 ht)⟩ : (y, t) ∈ u ×ˢ v)⟩
  have h5 : energyH (soloW d) y < 1 := h4
  linarith [C.gap, hB x, soloW_le_bumpW x]

theorem abs_le_of_mem_uIcc_zero {t u : ℝ} (hu : u ∈ uIcc 0 t) : |u| ≤ |t| := by
  simpa using abs_sub_left_of_mem_uIcc hu

/-- **The crystal and the rod give the same average in the tube**, up to `O(h^N)`. -/
theorem exists_pointwise (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B)
    (hrad : IsRad C) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) (M : ℝ) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ w : ℝ → ℂ, Continuous w → HasCompactSupport w →
    (∀ t, M < |t| → w t = 0) → ∀ κ δ, IsKernel κ δ → ∀ (S : ℝ) (N : ℕ), ∃ A, 0 ≤ A ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ z : Phase d, z.1 ∈ centredCell d 6 → z ∈ circTube d r₀ ε →
        ‖avgR C (bumpW d) κ S w h z - avgR C (soloW d) κ S w h z‖ ≤ A * h ^ N := by
  have h0 : 0 < √r₀ := Real.sqrt_pos.2 (R12.r₀_pos hr)
  have hv := R12.q_pos hr
  obtain ⟨η, hη, H⟩ := exists_orbit_near hd hB C hr M
  obtain ⟨B₁, hm₁⟩ := Dyn.exists_cbB C.m_smooth C.m_bounded
  obtain ⟨B₂, hb₂, hs₂⟩ := exists_bounds_rods d
  set Bn : ℕ → ℝ := fun n => max (B₁ n) (B₂ n) with hBn
  have hm : CbB 1 Bn C.m := hm₁.mono fun n => le_max_left _ _
  have hb : CbB 1 Bn (bumpW d) := hb₂.mono fun n => le_max_right _ _
  have hs : CbB 1 Bn (soloW d) := hs₂.mono fun n => le_max_right _ _
  have hB0 : ∀ n, 0 ≤ Bn n := hm.nonneg zero_le_one
  have hle : ∀ n, Bn n ≤ 3 * Bn n := fun n => by linarith [hB0 n]
  obtain ⟨A₁, hA₁, H₁⟩ := traj_close (d := d) (fun n => 3 * Bn n) M
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨min (min (√r₀ / 2) (√(FB r₀ / r₀) / 2)) (η / d), by positivity, ?_⟩
  intro ε hε hε1 w hw hwc hw0 κ δ hκ S N
  have hε2 : ε < √r₀ := by linarith [(hε1.trans (min_le_left _ _)).trans (min_le_left _ _)]
  have hε3 : ε < √(FB r₀ / r₀) := by
    linarith [(hε1.trans (min_le_left _ _)).trans (min_le_right _ _)]
  have hε4 : d * ε ≤ η := by
    have := hε1.trans (min_le_right _ _)
    rwa [le_div_iff₀ hd0, mul_comm] at this
  obtain ⟨k, A₂, hA₂, H₂⟩ := locality (d := d) (fun n => 3 * Bn n) M (1 / 4) (by norm_num) N
  obtain ⟨A₃, hA₃, H₃⟩ := pkf_mem_InW (d := d) C.χS (gau0 0) k 0
  have hw1 : 0 ≤ ∫ t, ‖w t‖ := integral_nonneg fun t => norm_nonneg _
  -- `h` small means `√h ≤ c`
  set c : ℝ := (4 * (A₁ * (2 * Bn 1) + 1))⁻¹ with hc
  have hB1 := hB0 1
  have hc0 : 0 < c := by positivity
  refine ⟨(∫ t, ‖w t‖) * (A₃ * (A₂ * A₃) + 2 * A₃ ^ 2 * ((c ^ 2)⁻¹) ^ N), by positivity,
    fun h hh h1 z hz hzT => ?_⟩
  have hInW : (cen h z).InW k A₃ (pkf h z C.χS (gau0 0)) := by
    have := H₃ h hh h1 z
    rwa [pow_zero, inv_one, mul_one] at this
  have hu : ‖pkf h z C.χS (gau0 0)‖ ≤ A₃ := hInW.norm_le hA₃
  rw [mul_assoc]
  refine norm_avgR_sub_le C hb hw hwc hh hκ S hs (by positivity) fun s hsw t ht => ?_
  rcases le_or_gt √h c with h2 | h2
  · -- small `h`: locality
    have ht' : |t| ≤ M := not_lt.1 fun h => ht (hw0 t h)
    obtain ⟨R, hR, a, ha, y, e1, e2, hy⟩ := exists_normal_form hd hε hε2 hε3 hz hzT
    obtain ⟨q, p, hT, hq, hp, hqM⟩ := H y (hy.trans hε4)
    have hT2 := traj_isometry (C.m_smooth.differentiable (by simp)) hs.differentiable (R := R)
      (a := a) (fun x => (hrad _ _ (R.norm_map x)).1) (fun x => by
        rw [R12.soloW_eq, R12.soloW_eq, sqR_add ha, sqR_rotate hR]) hT
    have hUs := R9.cbB_potS hs hh h1 hsw
    have hUb := R9.cbB_potS hb hh h1 hsw
    obtain ⟨q', p', hT', hq', hp'⟩ := Op.exists_traj (hm.mono hle) hUs z
    have h3 := H₁ C.m (soloW d) (potS (soloW d) h s) (hm.mono hle) (hs.mono hle) hUs
      (2 * Bn 1 * √h) (by positivity) (R9.norm_gradient_potS_sub hs hh hsw) _ _ q' p' hT2 hT'
      (by rw [hq', hq, e1]) (by rw [hp', hp, e2])
    have h4 := H₂ C.m (potS (soloW d) h s) (potS (bumpW d) h s) (hm.mono hle) hUs hUb q' p' hT' t
      ht' (fun u hu x hx => ?_) h hh h1 A₃ (pkf h z C.χS (gau0 0)) hA₃ (by rwa [hq', hp'])
    · rw [mel, mel, ← inner_sub_right]
      calc _ ≤ A₃ * (A₂ * A₃ * h ^ N) := (norm_inner_le_norm _ _).trans (by
            rw [norm_sub_rev]; gcongr)
        _ ≤ _ := by
          have : 0 ≤ 2 * A₃ ^ 2 * ((c ^ 2)⁻¹) ^ N * h ^ N := by positivity
          linarith
    · have h5 := h3 u ((abs_le_of_mem_uIcc_zero hu).trans ht')
      have h6 : A₁ * (2 * Bn 1 * √h) ≤ 1 / 4 := by
        have h7 : (A₁ * (2 * Bn 1) + 1) * c = 1 / 4 := by rw [hc]; field_simp
        calc A₁ * (2 * Bn 1 * √h) = A₁ * (2 * Bn 1) * √h := by ring
          _ ≤ (A₁ * (2 * Bn 1) + 1) * c := by gcongr; linarith
          _ = _ := h7
      have h7 : ‖x - (R (q u) + a)‖ ≤ 1 := by
        have h8 := norm_sub_le_norm_sub_add_norm_sub x (q' u) (R (q u) + a)
        rw [norm_sub_rev (q' u)] at h8
        linarith [norm_nonneg (R (p u) - p' u)]
      have h8 : R12.sqR (R (q u) + a) < 2 := by
        rw [sqR_add ha, sqR_rotate hR]
        exact hqM u ((abs_le_of_mem_uIcc_zero hu).trans ht')
      rw [potS, potS, bumpW_eq_soloW (sqR_lt_nine h8 h7)]
  · -- `h` not small: the trivial bound
    have h3 : ∀ W, ‖mel C W h s z t‖ ≤ A₃ ^ 2 := fun W => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [Op.norm_Ug_apply, ← sq]
      gcongr
    have h4 : 1 ≤ ((c ^ 2)⁻¹) ^ N * h ^ N := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [inv_mul_eq_div, one_le_div (by positivity), ← Real.sq_sqrt hh.le]
      gcongr
    calc _ ≤ A₃ ^ 2 + A₃ ^ 2 := (norm_sub_le _ _).trans (add_le_add (h3 _) (h3 _))
      _ ≤ 2 * A₃ ^ 2 * (((c ^ 2)⁻¹) ^ N * h ^ N) := by
          rw [← two_mul]
          exact le_mul_of_one_le_right (by positivity) h4
      _ ≤ _ := by
          have : 0 ≤ A₃ * (A₂ * A₃) * h ^ N := by positivity
          linarith

end R10

open R10

/-- T8a.  **The reduction**: near the circles the crystal can be replaced by one rod, and then all
the symmetries are used. -/
theorem near_reduction (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B)
    (hrad : IsRad C) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → (∀ t, ε₁ ≤ |t - circT r₀| → w t = 0) →
    ∀ κ δ, IsKernel κ δ → ∀ N : ℕ, ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
      ‖(∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) ∩ circTube d r₀ ε,
          avgR C (bumpW d) κ (circS r₀) w h z) -
        ((2 * (2 * Real.pi) * 6 ^ (d - 2) : ℝ) : ℂ) *
          ∫ σ in {σ : Fin (d + 1) → ℝ | ‖σ‖ < ε}, ((√r₀ + σ 0 : ℝ) : ℂ) *
            avgR C (soloW d) κ (circS r₀) w h (circPt d r₀ + secL d σ)‖ ≤ A * h ^ N := by
  have hr0 := R12.r₀_pos hr
  have h0 : 0 < √r₀ := Real.sqrt_pos.2 hr0
  have h01 : √r₀ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hr.lt_one)
  have hv := R12.q_pos hr
  obtain ⟨ε₂, hε₂, H⟩ := exists_pointwise hd hB C hrad hr (|circT r₀| + 1)
  obtain ⟨Bn, hb, hs⟩ := exists_bounds_rods d
  refine ⟨min (min ε₂ 1) (min (√r₀ / 3) (√(FB r₀ / r₀) / 2)), by positivity, ?_⟩
  set ε₁ := min (min ε₂ 1) (min (√r₀ / 3) (√(FB r₀ / r₀) / 2))
  have k1 : ε₁ ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ε₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ε₁ ≤ √r₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : ε₁ ≤ √(FB r₀ / r₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  intro ε hε hε1 w hw hw0 κ δ hκ N
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_closedBall (circT r₀) ε₁) fun t ht => hw0 t ?_
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, not_le] at ht
    exact ht.le
  have hwM : ∀ t, |circT r₀| + 1 < |t| → w t = 0 := fun t ht => hw0 t (by
    have := abs_sub_abs_le_abs_sub t (circT r₀)
    linarith)
  obtain ⟨A, hA, H⟩ := H ε hε (hε1.trans k1) w hw.continuous hwc hwM κ δ hκ (circS r₀) N
  set D : Set (Phase d) := (centredCell d 6 ×ˢ univ) ∩ circTube d r₀ ε
  refine ⟨A * volume.real D, by positivity, fun h hh h1 => ?_⟩
  have c1 := continuous_avgR C hb hw.continuous hwc hh hκ.band.cont (circS r₀)
  have c2 := continuous_avgR C hs hw.continuous hwc hh hκ.band.cont (circS r₀)
  have hD := isBounded_centredCell d 6
  rw [integral_tube_cell hε c1 fun k z => avgR_translate C (R12.invariant_bump d k) hh _ _ _ z,
    ← integral_circTube hd hr0 hε (by linarith) (by linarith) (by linarith) c2
      (fun R hR z => avgR_rotate C hrad (fun x => by
        rw [R12.soloW_eq, R12.soloW_eq, sqR_rotate hR]) hh _ _ _ z)
      (fun i hi s z => avgR_translate C (fun x => by
        rw [R12.soloW_eq, R12.soloW_eq, sqR_add fun j hj => by
          have : j ≠ i := fun h => by subst h; omega
          simp [this]]) hh _ _ _ z),
    ← integral_sub (integrableOn_tube hε c1 hD) (integrableOn_tube hε c2 hD)]
  have hfin : volume D < ⊤ := by
    have h2 : IntegrableOn (fun _ : Phase d => (1 : ℂ)) D :=
      integrableOn_tube hε continuous_const hD
    exact ((integrableOn_const_iff (by simp)).1 h2).resolve_left (by simp)
  refine (norm_setIntegral_le_of_norm_le_const hfin fun z hz => H h hh h1 z hz.1.1 hz.2).trans ?_
  exact le_of_eq (by ring)

end NextOrder.Fourth.Rods

module

public import NextOrder.Fourth.Stub.R5
public import NextOrder.Fourth.Stub.R6
public import NextOrder.Fourth.Stub.R7
public import NextOrder.Fourth.Stub.R12

/-!
# The near part, 1: uniform bounds (T8b, step (i))

`W = soloW d` is one rod, `z₀ = circPt d r₀`, `T = circT r₀`.

* `mel`, `tel`: the matrix elements `⟨χU_zv, e^{-itK_s}χU_zv⟩` and their integrals over the time;
  `continuous_mel`, `continuous_tel`, `continuous_avgR`.
* `orbit_data`: the orbits of `m(p) - (1+2hs)W`, `|s| ≤ h^{-1/2}`, that start at `z₀ + secL σ`.
* `mel_bound`: the bound `A (1+|σ|/√h)² (1+|t-T|/√h)^{-2}` for one time.
* `tel_bound`: `|∫ w(t) ⟨χU_zv, e^{-itK_s}χU_zv⟩ dt| ≤ A √h (1+|σ|/√h)^{-(d+2)}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods.R11

variable {d : ℕ}

/-! ### The matrix elements -/

/-- `⟨χU_zv, e^{-itK_s}χU_zv⟩`, `K_s = (m(hD) - (1+2hs)W)/h`, `v = gau0 0`. -/
def mel {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (h s : ℝ) (z : Phase d) (t : ℝ) : ℂ :=
  ⟪pkf h z C.χS (gau0 0), Ug h C.m (potS W h s) (-t) (pkf h z C.χS (gau0 0))⟫_ℂ

/-- `∫ w(t) ⟨χU_zv, e^{-itK_s}χU_zv⟩ dt`. -/
def tel {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (w : ℝ → ℂ) (h s : ℝ) (z : Phase d) : ℂ :=
  ∫ t, w t * mel C W h s z t

theorem avgR_eq {B : ℝ} (C : Cut d B) (W : Pos d → ℝ) (κ : ℝ → ℝ) (S : ℝ) (w : ℝ → ℂ) (h : ℝ)
    (z : Phase d) : avgR C W κ S w h z =
      ∫ s in win h, (κ s : ℂ) * cexp (-(I * S * s)) * tel C W w h s z := rfl

/-- `K_s = H/h - 2sW`. -/
theorem hamh_potS {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) (m : Pos d → ℝ) {h : ℝ}
    (hh : h ≠ 0) (s : ℝ) :
    hamh h m (potS W h s) = hamh h m W - ((2 * s : ℝ) : ℂ) • opX W := by
  have e : potS W h s = fun x => W x + h * ((2 * s) * W x) := by
    funext x; simp only [potS]; ring
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [e, hamh, hamh, ham, ham, Op.opX_add_mul hW (hW.const_mul (2 * s)), Op.opX_const_mul,
    ← sub_sub, smul_sub _ (opP h m - opX W), smul_smul, smul_smul]
  congr 2
  push_cast; field_simp

/-- `e^{itA}` is jointly continuous in `A`, `t`. -/
theorem continuous_prop_joint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type*} [TopologicalSpace X] {A : X → H →L[ℂ] H} (hA : Continuous A)
    {t : X → ℝ} (ht : Continuous t) : Continuous fun x => prop (A x) (t x) := by
  have h1 : Continuous (NormedSpace.exp : (H →L[ℂ] H) → H →L[ℂ] H) :=
    continuous_iff_continuousAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).continuousAt
  simp only [prop, Kinetic.evol]
  exact h1.comp (by fun_prop)

theorem continuous_Ug_joint {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) (m : Pos d → ℝ) {h : ℝ}
    (hh : h ≠ 0) : Continuous fun q : ℝ × ℝ => Ug h m (potS W h q.1) (-q.2) := by
  simp only [Ug, hamh_potS hW m hh]
  have h1 : Continuous fun q : ℝ × ℝ => hamh h m W - ((2 * q.1 : ℝ) : ℂ) • opX W := by fun_prop
  exact continuous_prop_joint h1 (continuous_snd.neg)

theorem continuous_pkf {h : ℝ} (hh : 0 < h) (f v : 𝓢(Pos d, ℂ)) :
    Continuous fun z : Phase d => pkf h z f v :=
  (ContinuousLinearMap.continuous _).comp (Op.continuous_toLp_pkt (Real.sqrt_pos.2 hh) v)

theorem continuous_mel {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {h : ℝ}
    (hh : 0 < h) : Continuous fun q : (ℝ × Phase d) × ℝ => mel C W h q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (ℝ × Phase d) × ℝ => pkf h q.1.2 C.χS (gau0 0) :=
    (continuous_pkf hh _ _).comp (by fun_prop)
  have h2 : Continuous fun q : (ℝ × Phase d) × ℝ => Ug h C.m (potS W h q.1.1) (-q.2) :=
    (continuous_Ug_joint hW C.m hh.ne').comp (g := fun q : ℝ × ℝ => Ug h C.m (potS W h q.1) (-q.2))
      (f := fun q : (ℝ × Phase d) × ℝ => (q.1.1, q.2)) (by fun_prop)
  exact h1.inner (h2.clm_apply h1)

theorem continuous_tel {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W)
    {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) {h : ℝ}
    (hh : 0 < h) : Continuous fun q : ℝ × Phase d => tel C W w h q.1 q.2 := by
  have e : ∀ q : ℝ × Phase d, tel C W w h q.1 q.2 =
      ∫ t in tsupport w, w t * mel C W h q.1 q.2 t := fun q =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]).symm
  simp only [e]
  refine continuous_parametric_integral_of_continuous
    (f := fun (q : ℝ × Phase d) t => w t * mel C W h q.1 q.2 t) ?_ hwc
  exact (hw.comp continuous_snd).mul (continuous_mel C hW hh)

theorem isCompact_win (h : ℝ) : IsCompact (win h) := by
  have e : win h = Icc (-h ^ (-(1 / 2) : ℝ)) (h ^ (-(1 / 2) : ℝ)) := by
    ext s; simp only [win, mem_ofPred_eq, mem_Icc, abs_le]
  rw [e]; exact isCompact_Icc

theorem measurableSet_win (h : ℝ) : MeasurableSet (win h) := (isCompact_win h).measurableSet

theorem continuous_avgR {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (S : ℝ) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) :
    Continuous fun z : Phase d => avgR C W κ S w h z := by
  simp only [avgR_eq]
  refine continuous_parametric_integral_of_continuous (f := fun (z : Phase d) (s : ℝ) =>
    (κ s : ℂ) * cexp (-(I * S * s)) * tel C W w h s z) ?_ (isCompact_win h)
  have h1 : Continuous fun q : Phase d × ℝ => tel C W w h q.2 q.1 :=
    (continuous_tel C hW hw hwc hh).comp (g := fun q : ℝ × Phase d => tel C W w h q.1 q.2)
      (f := fun q : Phase d × ℝ => (q.2, q.1)) (by fun_prop)
  exact Continuous.mul (by fun_prop) h1

/-! ### Elementary facts about the rod and the section -/

theorem near_sq_le (t : ℝ) : near t ^ 2 ≤ t ^ 2 := by
  have h := round_le (t / 6) 0
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h
  refine sq_le_sq.2 ?_
  have e : near t = 6 * (t / 6 - round (t / 6)) := by rw [near]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc 6 * |t / 6 - round (t / 6)| ≤ 6 * (|t| / 6) := by gcongr
    _ = |t| := by ring

theorem soloW_le_bumpW (d : ℕ) (x : Pos d) : soloW d x ≤ bumpW d x := by
  have h : planR d x ≤ ∑ i : Fin d, if (i : ℕ) < 2 then x i ^ 2 else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact near_sq_le _
    · exact le_rfl
  have := expNegInvGlue.monotone (show (1 - ∑ i : Fin d, if (i : ℕ) < 2 then x i ^ 2 else 0) ≤
    1 - planR d x by linarith)
  rw [soloW, bumpW]; linarith

theorem one_le_soloW (d : ℕ) (x : Pos d) : 1 ≤ soloW d x := by
  have := expNegInvGlue.nonneg (1 - ∑ i : Fin d, if (i : ℕ) < 2 then x i ^ 2 else 0)
  rw [soloW]; linarith

theorem secL_smul (a : ℝ) (σ : Fin (d + 1) → ℝ) : secL d (a • σ) = a • secL d σ := by
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> simp [secL]

theorem norm_secL_le (σ : Fin (d + 1) → ℝ) : ‖secL d σ‖ ≤ d * ‖σ‖ := by
  have h : ∀ v : Pos d, (∀ i, |v i| ≤ ‖σ‖) → ‖v‖ ≤ d * ‖σ‖ := fun v hv => by
    refine (Op.norm_le_sum_abs v).trans ((Finset.sum_le_sum fun i _ => hv i).trans ?_)
    simp
  refine max_le (h _ fun i => ?_) (h _ fun i => norm_le_pi_norm σ i.succ)
  simp only [secL]
  split_ifs
  · exact norm_le_pi_norm σ 0
  · simp

theorem continuous_secL (d : ℕ) : Continuous (secL d) := by
  unfold secL
  refine Continuous.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs <;> fun_prop
  · exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem abs_mul_win {h s : ℝ} (hh : 0 < h) (hs : s ∈ win h) : |h * s| ≤ √h := by
  have h1 : |s| ≤ h ^ (-(1 / 2) : ℝ) := hs
  rw [abs_mul, abs_of_pos hh, Real.sqrt_eq_rpow]
  calc h * |s| ≤ h * h ^ (-(1 / 2) : ℝ) := by gcongr
    _ = h ^ (1 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one h]
      rw [← Real.rpow_add hh]; norm_num

theorem mem_win_of_le {h s : ℝ} (hh : 0 < h) (hs : |s| * √h ≤ 1) : s ∈ win h := by
  change |s| ≤ h ^ (-(1 / 2) : ℝ)
  rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  rwa [← one_div, le_div_iff₀ (Real.sqrt_pos.2 hh)]

/-- The energy near the circle. -/
theorem abs_energy_le {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {z v : Phase d}
    (hz : z ∈ shell W) (hv : ‖v‖ ≤ 1) :
    |energyH W (z + v)| ≤ (2 * ‖z‖ + 1 + Bn 1) * ‖v‖ := by
  have h1 : ‖W (z.1 + v.1) - W z.1‖ ≤ Bn 1 * ‖(z.1 + v.1) - z.1‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun x _ => hW.differentiable x) (fun x _ => hW.norm_fderiv_le x) convex_univ
      (mem_univ _) (mem_univ _)
  have h2 : ‖z.2 + v.2‖ ^ 2 = ‖z.2‖ ^ 2 + 2 * ⟪z.2, v.2⟫_ℝ + ‖v.2‖ ^ 2 := norm_add_sq_real _ _
  have h3 := abs_real_inner_le_norm z.2 v.2
  have h4 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h5 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have h6 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h7 : 0 ≤ Bn 1 := hW.nonneg zero_le_one 1
  have hz' : ‖z.2‖ ^ 2 = W z.1 := hz
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h1
  have e : energyH W (z + v) = 2 * ⟪z.2, v.2⟫_ℝ + ‖v.2‖ ^ 2 - (W (z.1 + v.1) - W z.1) := by
    simp only [energyH, Prod.fst_add, Prod.snd_add]; rw [h2, hz']; ring
  have h8 : ‖z.2‖ * ‖v.2‖ ≤ ‖z‖ * ‖v‖ := by gcongr
  have h9 : ‖v.2‖ ^ 2 ≤ ‖v‖ := by
    calc ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
      _ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have h10 : Bn 1 * ‖v.1‖ ≤ Bn 1 * ‖v‖ := by gcongr
  rw [e]
  calc _ ≤ |2 * ⟪z.2, v.2⟫_ℝ + ‖v.2‖ ^ 2| + |W (z.1 + v.1) - W z.1| := abs_sub _ _
    _ ≤ |2 * ⟪z.2, v.2⟫_ℝ| + |‖v.2‖ ^ 2| + |W (z.1 + v.1) - W z.1| := by
      gcongr; exact abs_add_le _ _
    _ = 2 * |⟪z.2, v.2⟫_ℝ| + ‖v.2‖ ^ 2 + |W (z.1 + v.1) - W z.1| := by
      rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg ‖v.2‖)]
    _ ≤ 2 * (‖z‖ * ‖v‖) + ‖v‖ + Bn 1 * ‖v‖ := by linarith
    _ = _ := by ring

/-! ### The orbits near the circle -/

theorem one_add_le_mul {c D X a b : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c * X ≤ a + b + D) : 1 + X ≤ (1 + (1 + D) / c) * ((1 + a) * (1 + b)) := by
  have h1 : X ≤ (a + b + D) / c := by rw [le_div_iff₀ hc]; linarith
  have h2 : (a + b + D) / c ≤ (1 + D) / c * (1 + a + b) := by
    rw [div_mul_eq_mul_div]; gcongr; nlinarith [mul_nonneg hD (add_nonneg ha hb)]
  have h3 : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith [mul_nonneg ha hb]
  have h4 : 0 ≤ (1 + D) / c := by positivity
  calc 1 + X ≤ 1 + (1 + D) / c * (1 + a + b) := by linarith
    _ ≤ (1 + a + b) + (1 + D) / c * (1 + a + b) := by linarith
    _ = (1 + (1 + D) / c) * (1 + a + b) := by ring
    _ ≤ _ := by gcongr

/-- The orbits of `m(p) - (1+2hs)W` that start near the circle: one class of symbols, and the
displacement together with the energy controls the parameters. -/
structure OrbitData {B : ℝ} (C : Cut d B) (r₀ : ℝ) (Bn : ℕ → ℝ) (ε₀ h₀ G : ℝ) : Prop where
  cbm : CbB 1 Bn C.m
  cbW : CbB 1 Bn (soloW d)
  ε₀_pos : 0 < ε₀
  h₀_pos : 0 < h₀
  h₀_le : h₀ ≤ 1
  G_pos : 0 < G
  orbit : ∀ h, 0 < h → h ≤ h₀ → ∀ s ∈ win h, CbB 1 Bn (potS (soloW d) h s) ∧
    ∀ σ : Fin (d + 1) → ℝ, ‖σ‖ ≤ ε₀ → ∃ q p : ℝ → Pos d,
      Traj C.m (potS (soloW d) h s) q p ∧ (q 0, p 0) = circPt d r₀ + secL d σ ∧
      |C.m (p 0) - potS (soloW d) h s (q 0)| ≤ G * (‖σ‖ + √h) ∧
      ‖p 0‖ ^ 2 ≤ B + 1 ∧ ∀ t, |t - circT r₀| ≤ ε₀ →
        1 + (‖σ‖ + |t - circT r₀|) / √h ≤ G * ((1 + |C.m (p 0) - potS (soloW d) h s (q 0)| / √h) *
          (1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h))

theorem orbit_data (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B) {r₁ r₀ : ℝ}
    (hr : IsShape r₁ r₀) : ∃ (Bn : ℕ → ℝ) (ε₀ h₀ G : ℝ), OrbitData C r₀ Bn ε₀ h₀ G := by
  set W := soloW d with hWdef
  set T := circT r₀ with hTdef
  set z₀ := circPt d r₀ with hz₀def
  obtain ⟨hz, -, -⟩ := circPt_closed hd hr
  obtain ⟨c, ε₁, hc, hε₁, hsec⟩ := sectionBound_circle hd hr
  obtain ⟨B₁, -, hW₁⟩ := exists_bounds_rods d
  obtain ⟨B₂, hm₂⟩ : ∃ B₂ : ℕ → ℝ, CbB 1 B₂ C.m := by
    choose B₂ hB₂ using C.m_bounded
    exact ⟨B₂, C.m_smooth, fun n x => by simpa using hB₂ n x⟩
  have hB1 : ∀ n, 0 ≤ B₁ n := hW₁.nonneg zero_le_one
  have hWP := isPotential_solo d
  have hWB : ∀ x, W x ≤ B - 1 := fun x => by linarith [hB x, soloW_le_bumpW d x]
  have hW1 : ∀ x, 1 ≤ W x := one_le_soloW d
  have hB0 : 2 ≤ B := by linarith [hWB 0, hW1 0]
  set Bn : ℕ → ℝ := fun n => max (2 * B₁ n) (B₂ n)
  have hWn : CbB 1 Bn W := hW₁.mono fun n =>
    (show B₁ n ≤ 2 * B₁ n by linarith [hB1 n]).trans (le_max_left _ _)
  have hmn : CbB 1 Bn C.m := hm₂.mono fun n => le_max_right _ _
  obtain ⟨A₁, hA₁, htr⟩ := traj_close (d := d) Bn (|T| + 1)
  set L := 2 * ‖z₀‖ + 1 + B₁ 1
  have hL : 0 < L := by have := hB1 1; positivity
  set ε₀ := min (min ε₁ 1) (((d : ℝ) * L + d + 1)⁻¹) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set h₀ := (4 * B)⁻¹ ^ 2 with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀1 : h₀ ≤ 1 := by
    have : (4 * B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact pow_le_one₀ (by positivity) this
  set D := A₁ * (2 * B₁ 1) + 2 * B with hD
  have hD0 : 0 ≤ D := by have := hB1 1; positivity
  refine ⟨Bn, ε₀, h₀, max (1 + (1 + D) / c) (d * L + 2 * B), hmn, hWn, hε₀0, hh₀0, hh₀1,
    lt_max_of_lt_left (by positivity), fun h hh hle s hs => ?_⟩
  have hs1 : |h * s| ≤ √h := abs_mul_win hh hs
  have hq : √h ≤ (4 * B)⁻¹ := by
    have := Real.sqrt_le_sqrt hle
    rwa [hh₀, Real.sqrt_sq (by positivity)] at this
  have hsq : √h * B ≤ 1 / 4 := by
    calc √h * B ≤ (4 * B)⁻¹ * B := by gcongr
      _ = 1 / 4 := by field_simp
  have hsq0 : 0 < √h := Real.sqrt_pos.2 hh
  have hsq1 : √h ≤ 1 / 8 := by nlinarith
  have hc1 := abs_le.1 (hs1.trans hsq1)
  have ha0 : 0 ≤ 1 + 2 * h * s := by nlinarith
  have hU : CbB 1 Bn (potS W h s) := (hW₁.const_mul (1 + 2 * h * s)).mono fun n => by
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonneg ha0]
    have := hB1 n
    gcongr; nlinarith
  have hUW : ∀ x, |potS W h s x - W x| ≤ 2 * √h * B := fun x => by
    have e : potS W h s x - W x = 2 * (h * s) * W x := by simp only [potS]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (zero_lt_one.trans_le (hW1 x))]
    have := hWB x
    have := hW1 x
    gcongr; linarith
  have hUP : IsPotential (potS W h s) := ⟨hU.smooth, fun x => by
      have := hW1 x
      have : 0 < 1 + 2 * h * s := by nlinarith
      simp only [potS]; positivity, ⟨Bn 0, fun x => (le_abs_self _).trans (hU.abs_le x)⟩⟩
  refine ⟨hU, fun σ hσ => ?_⟩
  set z := z₀ + secL d σ with hzdef
  have hσ1 : ‖σ‖ ≤ ε₁ := hσ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : (d * L + d + 1) * ‖σ‖ ≤ 1 := by
    have := hσ.trans (min_le_right _ _)
    rwa [← one_div, le_div_iff₀ (by positivity), mul_comm] at this
  have hσ3 := norm_nonneg σ
  have hdL : 0 ≤ d * L * ‖σ‖ := by positivity
  have hdσ : 0 ≤ d * ‖σ‖ := by positivity
  have hv : ‖secL d σ‖ ≤ d * ‖σ‖ := norm_secL_le σ
  have hE : |energyH W z| ≤ d * L * ‖σ‖ := by
    refine (abs_energy_le hW₁ hz (hv.trans (by nlinarith))).trans ?_
    calc L * ‖secL d σ‖ ≤ L * (d * ‖σ‖) := by gcongr
      _ = _ := by ring
  have hE1 : |energyH W z| ≤ 1 := hE.trans (by nlinarith)
  have hE2 := abs_le.1 hE1
  have hEU : |energyH (potS W h s) z - energyH W z| ≤ 2 * √h * B := by
    have e : energyH (potS W h s) z - energyH W z = -(potS W h s z.1 - W z.1) := by
      simp only [energyH]; ring
    rw [e, abs_neg]; exact hUW _
  have hEU2 := abs_le.1 hEU
  have hp : ‖z.2‖ ^ 2 ≤ B := by
    have h1 := hWB z.1
    have h2 : ‖z.2‖ ^ 2 = energyH W z + W z.1 := by simp only [energyH]; ring
    linarith
  have hpK : ‖z.2‖ ≤ C.K := by
    refine abs_le_of_sq_le_sq' ?_ C.K_pos.le |>.2
    linarith [C.gap]
  have t1 := traj_flow C hWP (z := z) fun x => by linarith [hWB x, C.gap]
  have t2 := traj_flow C hUP (z := z) fun x => by
    have := (abs_le.1 (hUW x)).2
    linarith [hWB x, C.gap]
  have f1 : flow W 0 z = z := (Dyn.isGlobalFlow hWP).zero z
  have f2 : flow (potS W h s) 0 z = z := (Dyn.isGlobalFlow hUP).zero z
  have hm0 : C.m z.2 - potS W h s z.1 = energyH (potS W h s) z := by
    rw [C.m_eq _ hpK]; rfl
  refine ⟨_, _, t2, by rw [f2], ?_, by rw [f2]; linarith, fun t ht => ?_⟩
  · rw [f2, hm0]
    calc |energyH (potS W h s) z| ≤ |energyH W z| + 2 * √h * B := by
          have := abs_sub_abs_le_abs_sub (energyH (potS W h s) z) (energyH W z); linarith
      _ ≤ (d * L + 2 * B) * (‖σ‖ + √h) := by
        have : 0 ≤ d * L * √h := by positivity
        have : 0 ≤ 2 * B * ‖σ‖ := by positivity
        nlinarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have g : ∀ x, ‖gradient (potS W h s) x - gradient W x‖ ≤ 2 * √h * B₁ 1 := fun x => by
      have e : potS W h s = fun x => (1 + 2 * h * s) * W x := rfl
      have e2 : gradient (potS W h s) x = (1 + 2 * h * s) • gradient W x := by
        rw [e, gradient, gradient, fderiv_const_mul (hW₁.differentiable x), map_smul]
      have e3 : gradient (potS W h s) x - gradient W x = (2 * (h * s)) • gradient W x := by
        rw [e2]; module
      rw [e3, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have := hW₁.norm_gradient_le x
      gcongr
    have hclose := htr C.m W (potS W h s) hmn hWn hU (2 * √h * B₁ 1)
      (by have := hB1 1; positivity) g _ _ _ _ t1 t2 (by rw [f1, f2]) (by rw [f1, f2]) t (by
        have h1 := abs_add_le (t - T) T
        have h2 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
        rw [sub_add_cancel] at h1
        linarith)
    have hs2 := hsec σ hσ1 t (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [← hWdef, ← hz₀def, ← hTdef, ← hzdef] at hs2
    have hm1 : C.m z.2 - potS (soloW d) h s z.1 = energyH (potS W h s) z := hm0
    simp only [f2, hm1]
    set u := flow W t z
    set u' := flow (potS W h s) t z
    have n1 : ‖u - z‖ ≤ (‖u'.1 - z.1‖ + ‖u'.2 - z.2‖) + (‖u.1 - u'.1‖ + ‖u.2 - u'.2‖) := by
      have a1 : ‖u.1 - z.1‖ ≤ ‖u.1 - u'.1‖ + ‖u'.1 - z.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have a2 : ‖u.2 - z.2‖ ≤ ‖u.2 - u'.2‖ + ‖u'.2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have a3 := norm_nonneg (u.1 - u'.1)
      have a4 := norm_nonneg (u.2 - u'.2)
      have a5 := norm_nonneg (u'.1 - z.1)
      have a6 := norm_nonneg (u'.2 - z.2)
      refine max_le ?_ ?_
      · change ‖u.1 - z.1‖ ≤ _; linarith
      · change ‖u.2 - z.2‖ ≤ _; linarith
    have n2 : |energyH W z| ≤ |energyH (potS W h s) z| + 2 * √h * B := by
      have := abs_sub_abs_le_abs_sub (energyH W z) (energyH (potS W h s) z)
      rw [abs_sub_comm] at this; linarith
    refine (one_add_le_mul hc hD0 (by positivity) (by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [← mul_div_assoc, ← add_div, div_add' _ _ _ hsq0.ne']
    gcongr
    calc c * (‖σ‖ + |t - T|) ≤ _ := hs2
      _ ≤ _ := by rw [hD]; linarith

/-! ### Uniform bounds -/

section Bounds

variable {B : ℝ} {C : Cut d B} {r₀ ε₀ h₀ G : ℝ} {Bn : ℕ → ℝ}

/-- The matrix elements for one time. -/
theorem mel_bound (H : OrbitData C r₀ Bn ε₀ h₀ G) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∀ s ∈ win h, ∀ σ : Fin (d + 1) → ℝ, ‖σ‖ ≤ ε₀ → ∀ t, |t - circT r₀| ≤ ε₀ →
      ‖mel C (soloW d) h s (circPt d r₀ + secL d σ) t‖ ≤
        A * (1 + ‖σ‖ / √h) ^ 2 * ((1 + |t - circT r₀| / √h) ^ 2)⁻¹ := by
  obtain ⟨A₁, h1, H1⟩ := pkf_mem_InW (d := d) C.χS (gau0 0) 2 0
  obtain ⟨A₂, h2, H2⟩ := inner_pkf_InW (d := d) C.χS (gau0 0) 2 0
  obtain ⟨A₃, h3, H3⟩ := Op.propagation (d := d) (fun n => max (Bn n) 0) 2 (|circT r₀| + ε₀)
  have hG := H.G_pos
  refine ⟨A₂ * (A₃ * A₁) * (G * (1 + G)) ^ 2, by positivity,
    fun h hh hle s hs σ hσ t ht => ?_⟩
  have hh1 : h ≤ 1 := hle.trans H.h₀_le
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨hU, h4⟩ := H.orbit h hh hle s hs
  obtain ⟨q, p, htr, h0, hE, -, hX⟩ := h4 σ hσ
  have ht' : |t| ≤ (|circT r₀| + ε₀) * 1 := by
    have := abs_add_le (t - circT r₀) (circT r₀)
    rw [sub_add_cancel] at this; linarith
  have k1 := H1 h hh hh1 (q 0, p 0)
  rw [pow_zero, inv_one, mul_one] at k1
  have cb : ∀ {F : Pos d → ℝ}, CbB 1 Bn F → CbB 1 (fun n => max (Bn n) 0) F := fun hF =>
    hF.mono fun n => le_max_left _ _
  have c0 : CbB 1 (fun n => max (Bn n) 0) fun _ : Pos d => (0 : ℝ) :=
    (CbB.const 1 0).mono fun n => by simp
  have k2 := H3 h 1 hh hh1 le_rfl C.m (potS (soloW d) h s) (fun _ => 0) (cb H.cbm) (cb hU) c0 q p
    htr t ht' A₁ (pkf h (q 0, p 0) C.χS (gau0 0)) h1
    (by simpa only [cen, mul_one, div_one] using k1)
  simp only [mul_zero, add_zero, mul_one, div_one] at k2
  have k3 := H2 h hh hh1 (q 0, p 0) (q t, p t) _ _ (by positivity) k2
  rw [pow_zero, inv_one, mul_one] at k3
  rw [← h0]
  refine k3.trans ?_
  set a := |C.m (p 0) - potS (soloW d) h s (q 0)| / √h
  set b := (‖q t - q 0‖ + ‖p t - p 0‖) / √h
  have hb : 0 ≤ b := by positivity
  have ha : 1 + a ≤ (1 + G) * (1 + ‖σ‖ / √h) := by
    have : a ≤ G * (‖σ‖ / √h + 1) := by
      rw [div_add_one hs0.ne', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hE hs0.le
    have h5 : 0 ≤ ‖σ‖ / √h := by positivity
    nlinarith
  have hX' : 1 + |t - circT r₀| / √h ≤ G * (1 + G) * (1 + ‖σ‖ / √h) * (1 + b) := by
    calc 1 + |t - circT r₀| / √h ≤ 1 + (‖σ‖ + |t - circT r₀|) / √h := by
          gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ _ := hX t ht
      _ ≤ G * (((1 + G) * (1 + ‖σ‖ / √h)) * (1 + b)) := by gcongr
      _ = _ := by ring
  have h6 : ((1 + b) ^ 2)⁻¹ ≤ (G * (1 + G)) ^ 2 * (1 + ‖σ‖ / √h) ^ 2 *
      ((1 + |t - circT r₀| / √h) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ (G * (1 + G) * (1 + ‖σ‖ / √h) * (1 + b)) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ A₂ * (A₃ * A₁) * ((G * (1 + G)) ^ 2 * (1 + ‖σ‖ / √h) ^ 2 *
      ((1 + |t - circT r₀| / √h) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

theorem integral_window {h : ℝ} (hh : 0 < h) (T : ℝ) :
    Integrable (fun t => ((1 + |t - T| / √h) ^ 2)⁻¹) ∧
      ∫ t, ((1 + |t - T| / √h) ^ 2)⁻¹ = √h * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have h1 : Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity)]; norm_cast
  have e : (fun t => ((1 + |t - T| / √h) ^ 2)⁻¹) =
      fun t => (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) ((√h)⁻¹ * (t - T)) := by
    funext t; simp only [abs_mul, abs_of_pos (inv_pos.2 hs0)]; rw [div_eq_inv_mul]
  rw [e]
  refine ⟨(h1.comp_mul_left' (inv_pos.2 hs0).ne').comp_sub_right T, ?_⟩
  rw [integral_sub_right_eq_self (fun t : ℝ => (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) ((√h)⁻¹ * t)) T,
    Measure.integral_comp_mul_left (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (√h)⁻¹, inv_inv,
    abs_of_pos hs0, smul_eq_mul]

/-- **The uniform bound**: decay on the section, in the units `√h`. -/
theorem tel_bound (H : OrbitData C r₀ Bn ε₀ h₀ G) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ t, ε₀ ≤ |t - circT r₀| → w t = 0) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∀ s ∈ win h, ∀ σ : Fin (d + 1) → ℝ, ‖σ‖ ≤ ε₀ →
      ‖tel C (soloW d) w h s (circPt d r₀ + secL d σ)‖ ≤
        A * √h * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ := by
  set T := circT r₀
  set J : Set ℝ := {t | |t - T| ≤ ε₀}
  have hJ : IsClosed J := isClosed_le (by fun_prop) continuous_const
  have hJM : J ⊆ Icc (-(|T| + ε₀)) (|T| + ε₀) := fun t ht => by
    have := abs_add_le (t - T) T
    rw [sub_add_cancel] at this
    have ht' : |t - T| ≤ ε₀ := ht
    exact abs_le.1 (by linarith)
  obtain ⟨A, hA, key⟩ := time_pkf_decay Bn C.χS (gau0 0) (|T| + ε₀) (d + 4) (d + 4) 0 hw hJ hJM
    fun t ht => hw0 t (not_le.1 ht).le
  have hG := H.G_pos
  set I₀ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ with hI₀
  have hI : 0 ≤ I₀ := integral_nonneg fun u => by positivity
  refine ⟨A * G ^ (d + 4) * I₀, by positivity, fun h hh hle s hs σ hσ => ?_⟩
  have hh1 : h ≤ 1 := hle.trans H.h₀_le
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨hU, h4⟩ := H.orbit h hh hle s hs
  obtain ⟨q, p, htr, h0, -, -, hX⟩ := h4 σ hσ
  have k := key C.m _ H.cbm hU q p htr h hh hh1
  rw [pow_zero, inv_one, mul_one, h0] at k
  refine k.trans ?_
  set a := |C.m (p 0) - potS (soloW d) h s (q 0)| / √h with ha
  obtain ⟨i1, i2⟩ := integral_window hh T
  rw [mul_assoc, ← integral_const_mul]
  have h5 : ∀ t ∈ J, ((1 + a) ^ (d + 4))⁻¹ * ((1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h) ^ (d + 4))⁻¹ ≤
      G ^ (d + 4) * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ * ((1 + |t - T| / √h) ^ 2)⁻¹ := fun t ht => by
    have h6 := hX t ht
    set b := (‖q t - q 0‖ + ‖p t - p 0‖) / √h
    have hb : 0 ≤ b := by positivity
    have ha0 : 0 ≤ a := by positivity
    have x1 : 1 + ‖σ‖ / √h ≤ 1 + (‖σ‖ + |t - T|) / √h := by
      gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
    have x2 : 1 + |t - T| / √h ≤ 1 + (‖σ‖ + |t - T|) / √h := by
      gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
    have h7 : (1 + ‖σ‖ / √h) ^ (d + 2) * (1 + |t - T| / √h) ^ 2 ≤
        G ^ (d + 4) * ((1 + a) ^ (d + 4) * (1 + b) ^ (d + 4)) := by
      calc _ ≤ (1 + (‖σ‖ + |t - T|) / √h) ^ (d + 2) * (1 + (‖σ‖ + |t - T|) / √h) ^ 2 := by gcongr
        _ = (1 + (‖σ‖ + |t - T|) / √h) ^ (d + 4) := by ring
        _ ≤ (G * ((1 + a) * (1 + b))) ^ (d + 4) := by gcongr
        _ = _ := by rw [mul_pow, mul_pow]
    rw [← mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have h8 : ∫ t in J, ((1 + a) ^ (d + 4))⁻¹ *
      ((1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h) ^ (d + 4))⁻¹ ≤
      ∫ t in J, G ^ (d + 4) * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ * ((1 + |t - T| / √h) ^ 2)⁻¹ := by
    refine integral_mono_of_nonneg (.of_forall fun t => by positivity)
      (i1.const_mul _).integrableOn ?_
    exact (ae_restrict_iff' hJ.measurableSet).2 (.of_forall h5)
  have h9 : ∫ t in J, G ^ (d + 4) * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ * ((1 + |t - T| / √h) ^ 2)⁻¹ ≤
      G ^ (d + 4) * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ * (√h * I₀) := by
    rw [← i2, ← integral_const_mul]
    exact setIntegral_le_integral (i1.const_mul _) (.of_forall fun t => by positivity)
  calc _ ≤ A * (G ^ (d + 4) * ((1 + ‖σ‖ / √h) ^ (d + 2))⁻¹ * (√h * I₀)) := by
        gcongr; exact h8.trans h9
    _ = _ := by ring

end Bounds

end NextOrder.Fourth.Rods.R11

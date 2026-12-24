module

public import NextOrder.Fourth.Rods.OrbitGap
public import NextOrder.Fourth.Stub.R5
public import NextOrder.Fourth.Stub.R6
public import NextOrder.Fourth.Stub.R7

/-!
# Away from the circles: the bound (second half of T7)

`avgR C W κ S w h z` is `O(h^N (1+|p|)^{-l})` in each of the following cases, uniformly in `z`:

* `|m(p) - W(q)| ≥ c` (`avgR_energy`): decay in the energy for each `s`, by `time_pkf_decay`;
* for every `t` in the support of `w` the orbit is displaced by at least `c`, or its action differs
  from `S` by at least `c` (`avgR_gap`): for each `s` decay in the displacement
  (`inner_displaced`), or the local filter for the average over `s` (`local_filter_InW`).

With the gap of `OrbitGap.lean` this gives `far_part`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth.Rods

namespace R9

variable {d : ℕ}

/-! ### Elementary bounds -/

theorem mul_abs_le_sqrt {h s : ℝ} (hh : 0 < h) (hs : s ∈ win h) : h * |s| ≤ √h := by
  have h1 : |s| ≤ h ^ (-(1 / 2) : ℝ) := hs
  calc h * |s| ≤ h * h ^ (-(1 / 2) : ℝ) := by gcongr
    _ = h ^ (1 : ℝ) * h ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
    _ = √h := by rw [← Real.rpow_add hh, Real.sqrt_eq_rpow]; norm_num

theorem measurableSet_win (h : ℝ) : MeasurableSet (win h) :=
  measurableSet_le (by fun_prop) measurable_const

/-- If `x ≥ c - A₀√h`, then `(1+x/√h)^{-2N} = O(h^N)`; no restriction on `h` is needed. -/
theorem decay_le {h c A₀ x : ℝ} (hh : 0 < h) (hc : 0 < c) (hA : 0 ≤ A₀) (hx : 0 ≤ x)
    (h1 : c ≤ x + A₀ * √h) (N : ℕ) :
    ((1 + x / √h) ^ (2 * N))⁻¹ ≤ ((1 + A₀) / c) ^ (2 * N) * h ^ N := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h2 : (1 + x / √h)⁻¹ ≤ (1 + A₀) / c * √h := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    have e : ((1 + A₀) / c * √h)⁻¹ = c / ((1 + A₀) * √h) := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : (1 + x / √h) * ((1 + A₀) * √h) = (1 + A₀) * (√h + x) := by field_simp
    rw [e2]
    nlinarith [mul_nonneg hA hx]
  rw [← inv_pow]
  calc (1 + x / √h)⁻¹ ^ (2 * N) ≤ ((1 + A₀) / c * √h) ^ (2 * N) :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ = ((1 + A₀) / c) ^ (2 * N) * h ^ N := by
        rw [mul_pow, pow_mul (√h), Real.sq_sqrt hh.le]

theorem integrable_kernel {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) : Integrable κ := by
  by_contra h0
  have := hκ.mass
  rw [integral_undef h0] at this
  exact zero_ne_one this

/-- An average with the kernel `κ` over the window. -/
theorem norm_win_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : ℝ → ℝ}
    {δ : ℝ} (hκ : IsKernel κ δ) {h : ℝ} {f : ℝ → E} {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ s ∈ win h, ‖f s‖ ≤ κ s * X) : ‖∫ s in win h, f s‖ ≤ X := by
  have hi := integrable_kernel hκ
  have h1 : ‖∫ s in win h, f s‖ ≤ ∫ s in win h, κ s * X :=
    norm_integral_le_of_norm_le (hi.mul_const X).integrableOn
      ((ae_restrict_iff' (measurableSet_win h)).2 (Eventually.of_forall hf))
  refine h1.trans ?_
  calc ∫ s in win h, κ s * X ≤ ∫ s, κ s * X :=
        setIntegral_le_integral (hi.mul_const X)
          (Eventually.of_forall fun s => mul_nonneg (hκ.nonneg s) hX)
    _ = X := by rw [integral_mul_const, hκ.mass, one_mul]

theorem norm_kernel_phase {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S s : ℝ) :
    ‖(κ s : ℂ) * cexp (-(I * S * s))‖ = κ s := by
  have e : -(I * S * s) = ((-(S * s) : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hκ.nonneg s)]

/-! ### The potentials `(1+2hs)W` -/

theorem cbB_potS {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {h s : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (hs : s ∈ win h) : CbB 1 (fun n => 3 * Bn n) (potS W h s) := by
  refine (hW.const_mul (1 + 2 * h * s)).mono fun n => ?_
  have h2 := mul_abs_le_sqrt hh hs
  have h3 : √h ≤ 1 := Real.sqrt_le_one.2 h1
  have h4 : |1 + 2 * h * s| ≤ 3 := by
    calc |1 + 2 * h * s| ≤ |1| + |2 * h * s| := abs_add_le _ _
      _ = 1 + 2 * (h * |s|) := by
          rw [abs_one, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ 3 := by linarith
  exact mul_le_mul_of_nonneg_right h4 (hW.nonneg zero_le_one n)

theorem gradient_potS {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) (h s : ℝ) (x : Pos d) :
    gradient (potS W h s) x = (1 + 2 * h * s) • gradient W x := by
  have h1 : fderiv ℝ (potS W h s) x = (1 + 2 * h * s) • fderiv ℝ W x :=
    fderiv_const_mul (hW.differentiable x) _
  rw [gradient, gradient, h1]
  exact map_smulₛₗ (InnerProductSpace.toDual ℝ (Pos d)).symm _ _

theorem norm_gradient_potS_sub {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W) {h s : ℝ}
    (hh : 0 < h) (hs : s ∈ win h) (x : Pos d) :
    ‖gradient (potS W h s) x - gradient W x‖ ≤ 2 * Bn 1 * √h := by
  have e : gradient (potS W h s) x - gradient W x = (2 * (h * s)) • gradient W x := by
    rw [gradient_potS hW]
    module
  have h2 := mul_abs_le_sqrt hh hs
  have h3 := hW.gradient_norm_le x
  have h4 : 0 ≤ Bn 1 := hW.nonneg zero_le_one 1
  rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * (h * |s|) * ‖gradient W x‖ ≤ 2 * √h * Bn 1 := by gcongr
    _ = 2 * Bn 1 * √h := by ring

/-! ### The order of the integrals -/

section Swap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuous_prop_pencil (K G : H →L[ℂ] H) (a : ℂ) :
    Continuous fun y : ℝ × ℝ => prop (K + (a * (y.1 : ℂ)) • G) y.2 := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold prop Kinetic.evol
  fun_prop

theorem integral_swap {U : ℝ → ℝ → H →L[ℂ] H} (hU : Continuous fun y : ℝ × ℝ => U y.1 y.2)
    (hn : ∀ s t v, ‖U s t v‖ ≤ ‖v‖) {g : ℝ → ℂ} (hg : Continuous g) (hgi : Integrable g)
    {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w) (A : Set ℝ) (u v : H) :
    ∫ s in A, g s * ∫ t, w t * ⟪u, U s t v⟫_ℂ =
      ∫ t, w t * ⟪u, ∫ s in A, g s • U s t v⟫_ℂ := by
  have c1 : Continuous fun y : ℝ × ℝ => ⟪u, U y.1 y.2 v⟫_ℂ :=
    continuous_const.inner (hU.clm_apply continuous_const)
  have hi : Integrable (Function.uncurry fun s t => g s * (w t * ⟪u, U s t v⟫_ℂ))
      ((volume.restrict A).prod volume) := by
    have h1 : Integrable (fun y : ℝ × ℝ => g y.1 * w y.2) ((volume.restrict A).prod volume) :=
      hgi.restrict.mul_prod (hw.integrable_of_hasCompactSupport hwc)
    have h2 := h1.mul_bdd (c := ‖u‖ * ‖v‖) (g := fun y : ℝ × ℝ => ⟪u, U y.1 y.2 v⟫_ℂ)
      c1.aestronglyMeasurable (Eventually.of_forall fun y =>
        (norm_inner_le_norm _ _).trans (by gcongr; exact hn _ _ _))
    refine h2.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.uncurry]; ring
  calc ∫ s in A, g s * ∫ t, w t * ⟪u, U s t v⟫_ℂ
      = ∫ s in A, ∫ t, g s * (w t * ⟪u, U s t v⟫_ℂ) := by
        congr 1; funext s; rw [integral_const_mul]
    _ = ∫ t, ∫ s in A, g s * (w t * ⟪u, U s t v⟫_ℂ) := integral_integral_swap hi
    _ = ∫ t, w t * ⟪u, ∫ s in A, g s • U s t v⟫_ℂ := by
        congr 1; funext t
        have h3 : Integrable (fun s => g s • U s t v) (volume.restrict A) := by
          refine (hgi.restrict.norm.mul_const ‖v‖).mono' ?_ (Eventually.of_forall fun s => ?_)
          · exact (hg.smul ((hU.comp (continuous_id.prodMk continuous_const)).clm_apply
              continuous_const)).aestronglyMeasurable
          · rw [norm_smul]; gcongr; exact hn _ _ _
        rw [← integral_inner h3, ← integral_const_mul]
        congr 1; funext s
        rw [inner_smul_right]; ring

end Swap

theorem continuous_Ug_potS {Bn : ℕ → ℝ} {W : Pos d → ℝ} (_hW : CbB 1 Bn W) (h : ℝ)
    (m : Pos d → ℝ) : Continuous fun y : ℝ × ℝ => Ug h m (potS W h y.1) (-y.2) := by
  have e : ∀ s : ℝ, hamh h m (potS W h s) = ((h⁻¹ : ℝ) : ℂ) • (opP h m - opX W) +
      ((-(((h⁻¹ : ℝ) : ℂ) * (2 * h))) * (s : ℂ)) • opX W := fun s => by
    have e1 : opX (potS W h s) = ((1 + 2 * h * s : ℝ) : ℂ) • opX W := Op.opX_const_mul _ _
    rw [hamh, ham, e1]
    push_cast
    module
  have h1 := (continuous_prop_pencil (((h⁻¹ : ℝ) : ℂ) • (opP h m - opX W)) (opX W)
    (-(((h⁻¹ : ℝ) : ℂ) * (2 * h)))).comp (continuous_fst.prodMk continuous_snd.neg)
  refine h1.congr fun y => ?_
  rw [Ug, e]
  rfl

/-- In `avgR` the average over `s` may be taken first. -/
theorem avgR_swap {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 Bn W)
    {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (h : ℝ) (z : Phase d) :
    avgR C W κ S w h z = ∫ t, w t * ⟪pkf h z C.χS (gau0 0), ∫ s in win h,
      ((κ s : ℂ) * cexp (-(I * S * s))) • Ug h C.m (potS W h s) (-t)
        (pkf h z C.χS (gau0 0))⟫_ℂ := by
  have hc : Continuous fun s : ℝ => (κ s : ℂ) * cexp (-(I * S * s)) :=
    (Complex.continuous_ofReal.comp hκ.band.cont).mul (by fun_prop)
  have hi := integrable_kernel hκ
  exact integral_swap (U := fun s t => Ug h C.m (potS W h s) (-t)) (continuous_Ug_potS hW h C.m)
    (fun s t v => (Op.norm_Ug_apply _ _ _ _ _).le) hc
    (hi.mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s => (norm_kernel_phase hκ S s).le)) hw hwc _ _ _

/-! ### Points with an energy away from `0` -/

/-- **Decay in the energy**: the points with `|m(p) - W(q)| ≥ c`, with a decay in the momentum. -/
theorem avgR_energy {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} (hm : CbB 1 Bn C.m) {W : Pos d → ℝ}
    (hW : CbB 1 Bn W) {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) {c : ℝ} (hc : 0 < c) (N l : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ z : Phase d, c ≤ |C.m z.2 - W z.1| →
      ‖avgR C W κ S w h z‖ ≤ A * h ^ N * ((1 + ‖z.2‖) ^ l)⁻¹ := by
  have hB0 : ∀ n, 0 ≤ Bn n := hW.nonneg zero_le_one
  obtain ⟨M, hM⟩ : ∃ M : ℝ, tsupport w ⊆ Icc (-M) M := by
    obtain ⟨M, hM⟩ := hwc.isCompact.isBounded.subset_closedBall 0
    exact ⟨M, by simpa [Real.closedBall_eq_Icc] using hM⟩
  have hJ : volume (tsupport w) < ⊤ := hwc.isCompact.measure_lt_top
  obtain ⟨A₁, hA₁, H⟩ := time_pkf_decay (fun n => 3 * Bn n) C.χS (gau0 0) M 0 (2 * N) l hw
    (isClosed_tsupport w) hM fun t ht => image_eq_zero_of_notMem_tsupport ht
  have hm' : CbB 1 (fun n => 3 * Bn n) C.m := hm.mono fun n => by linarith [hB0 n]
  set D : ℝ := ((1 + 2 * Bn 0) / c) ^ (2 * N) with hD
  have hB00 := hB0 0
  have hD0 : 0 ≤ D := by positivity
  refine ⟨A₁ * D * volume.real (tsupport w), by positivity, fun h hh h1 z hz => ?_⟩
  refine norm_win_integral_le hκ (by positivity) fun s hs => ?_
  rw [norm_mul, norm_kernel_phase hκ]
  refine mul_le_mul_of_nonneg_left ?_ (hκ.nonneg s)
  have hU := cbB_potS hW hh h1 hs
  obtain ⟨q, p, ht, hq, hp⟩ := Op.exists_traj hm' hU z
  have h2 := H C.m _ hm' hU q p ht h hh h1
  rw [hq, hp] at h2
  refine h2.trans ?_
  have h3 : c ≤ |C.m z.2 - potS W h s z.1| + 2 * Bn 0 * √h := by
    have e : C.m z.2 - W z.1 = (C.m z.2 - potS W h s z.1) + 2 * (h * s) * W z.1 := by
      rw [potS]; ring
    have h4 := abs_add_le (C.m z.2 - potS W h s z.1) (2 * (h * s) * W z.1)
    rw [← e] at h4
    have h5 : |2 * (h * s) * W z.1| ≤ 2 * Bn 0 * √h := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * (h * |s|) * |W z.1| ≤ 2 * √h * Bn 0 := by
            gcongr
            · exact mul_abs_le_sqrt hh hs
            · exact hW.abs_le _
        _ = 2 * Bn 0 * √h := by ring
    linarith
  have h6 := decay_le hh hc (by positivity) (abs_nonneg _) h3 N
  have h7 : ∫ t in tsupport w, ((1 + (‖q t - z.1‖ + ‖p t - z.2‖) / √h) ^ 0)⁻¹ =
      volume.real (tsupport w) := by simp [Measure.real]
  rw [h7]
  calc A₁ * ((1 + |C.m z.2 - potS W h s z.1| / √h) ^ (2 * N))⁻¹ * ((1 + ‖z.2‖) ^ l)⁻¹ *
        volume.real (tsupport w) ≤ A₁ * (D * h ^ N) * ((1 + ‖z.2‖) ^ l)⁻¹ *
        volume.real (tsupport w) := by gcongr
    _ = A₁ * D * volume.real (tsupport w) * h ^ N * ((1 + ‖z.2‖) ^ l)⁻¹ := by ring

/-! ### Points with a gap -/

/-- **Decay in the displacement** along the orbit of `W`, for every potential `(1+2hs)W` of the
window. -/
theorem inner_displaced {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} (hm : CbB 1 Bn C.m) {W : Pos d → ℝ}
    (hW : CbB 1 Bn W) (M : ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ q p : ℝ → Pos d, Traj C.m W q p → ∀ t, |t| ≤ M →
      c ≤ ‖q t - q 0‖ + ‖p t - p 0‖ → ∀ s ∈ win h,
      ‖⟪pkf h (q 0, p 0) C.χS (gau0 0), Ug h C.m (potS W h s) (-t)
        (pkf h (q 0, p 0) C.χS (gau0 0))⟫_ℂ‖ ≤ A * h ^ N := by
  have hB0 : ∀ n, 0 ≤ Bn n := hW.nonneg zero_le_one
  set B3 : ℕ → ℝ := fun n => 3 * Bn n with hB3
  have hle : ∀ n, Bn n ≤ B3 n := fun n => by simp only [hB3]; linarith [hB0 n]
  have hm' : CbB 1 B3 C.m := hm.mono hle
  have hW' : CbB 1 B3 W := hW.mono hle
  have h0 : CbB 1 B3 fun _ : Pos d => (0 : ℝ) := (CbB.const 1 0).mono fun n => by
    have := (hB0 n).trans (hle n)
    split_ifs <;> simpa using this
  obtain ⟨A₁, hA₁, H₁⟩ := pkf_mem_InW (d := d) C.χS (gau0 0) (2 * N) 0
  obtain ⟨A₂, hA₂, H₂⟩ := Op.propagation (d := d) B3 (2 * N) M
  obtain ⟨A₃, hA₃, H₃⟩ := inner_pkf_InW (d := d) C.χS (gau0 0) (2 * N) 0
  obtain ⟨A₄, hA₄, H₄⟩ := traj_close (d := d) B3 M
  have hB01 := hB0 1
  set D : ℝ := ((1 + A₄ * (2 * Bn 1)) / c) ^ (2 * N) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨A₃ * (A₂ * A₁) * D, by positivity, fun h hh h1 q p ht t htM hct s hs => ?_⟩
  have hU : CbB 1 B3 (potS W h s) := cbB_potS hW hh h1 hs
  obtain ⟨q', p', ht', hq', hp'⟩ := Op.exists_traj hm' hU (q 0, p 0)
  have h2 := H₄ C.m W _ hm' hW' hU (2 * Bn 1 * √h) (by positivity)
    (norm_gradient_potS_sub hW hh hs) q p q' p' ht ht' hq'.symm hp'.symm t htM
  have h3 := H₁ h hh h1 (q 0, p 0)
  rw [pow_zero, inv_one, mul_one] at h3
  have h4 := H₂ h 1 hh h1 le_rfl C.m _ _ hm' hU h0 q' p' ht' t (by rwa [mul_one]) A₁ _ hA₁
    (by rw [hq', hp', mul_one, div_one]; exact h3)
  simp only [mul_zero, add_zero, mul_one, div_one] at h4
  have h5 := H₃ h hh h1 (q 0, p 0) (q' t, p' t) (A₂ * A₁) _ (by positivity) h4
  rw [pow_zero, inv_one, mul_one] at h5
  refine h5.trans ?_
  dsimp only
  have h6 : c ≤ (‖q' t - q 0‖ + ‖p' t - p 0‖) + A₄ * (2 * Bn 1) * √h := by
    have e1 : ‖q t - q 0‖ ≤ ‖q t - q' t‖ + ‖q' t - q 0‖ := by
      simpa using norm_add_le (q t - q' t) (q' t - q 0)
    have e2 : ‖p t - p 0‖ ≤ ‖p t - p' t‖ + ‖p' t - p 0‖ := by
      simpa using norm_add_le (p t - p' t) (p' t - p 0)
    linarith
  calc A₃ * (A₂ * A₁) * ((1 + (‖q' t - q 0‖ + ‖p' t - p 0‖) / √h) ^ (2 * N))⁻¹
      ≤ A₃ * (A₂ * A₁) * (D * h ^ N) := by
        gcongr
        exact decay_le hh hc (by positivity) (by positivity) h6 N
    _ = A₃ * (A₂ * A₁) * D * h ^ N := by ring

/-- **Points with a gap**: for every time in the support of `w` the orbit of `W` is displaced by at
least `c`, or its action is not within `c` of `S`. -/
theorem avgR_gap {B : ℝ} (C : Cut d B) {Bn : ℕ → ℝ} (hm : CbB 1 Bn C.m) {W : Pos d → ℝ}
    (hW : CbB 1 Bn W) {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {w : ℝ → ℂ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw0 : tsupport w ⊆ Ioi 0) {c : ℝ} (hc : 0 < c)
    (hδ : δ < c) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ q p : ℝ → Pos d, Traj C.m W q p →
      (∀ t ∈ tsupport w, c ≤ ‖q t - q 0‖ + ‖p t - p 0‖ ∨
        c ≤ |(∫ r in (0 : ℝ)..t, 2 * W (q r)) - S|) →
      ‖avgR C W κ S w h (q 0, p 0)‖ ≤ A * h ^ N := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ tsupport w, |t| ≤ M := by
    obtain ⟨M, hM⟩ := hwc.isCompact.isBounded.subset_closedBall 0
    exact ⟨M, fun t ht => by simpa using hM ht⟩
  obtain ⟨A₁, hA₁, H₁⟩ := inner_displaced C hm hW M hc N
  obtain ⟨k, A₂, hA₂, H₂⟩ := local_filter_InW (d := d) Bn M S c hc hκ hδ N
  obtain ⟨A₃, hA₃, H₃⟩ := pkf_mem_InW (d := d) C.χS (gau0 0) k 0
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hI : 0 ≤ ∫ t, ‖w t‖ := integral_nonneg fun t => norm_nonneg _
  refine ⟨(∫ t, ‖w t‖) * (A₁ + A₃ * (A₂ * A₃)), by positivity, fun h hh h1 q p ht hgap => ?_⟩
  rw [avgR_swap C hW hκ S hw hwc]
  set u : L2 d := pkf h (q 0, p 0) C.χS (gau0 0) with hu
  have hu1 := H₃ h hh h1 (q 0, p 0)
  rw [pow_zero, inv_one, mul_one] at hu1
  have hu2 : ‖u‖ ≤ A₃ := hu1.norm_le hA₃
  have key : ∀ t, ‖w t * ⟪u, ∫ s in win h, ((κ s : ℂ) * cexp (-(I * S * s))) •
      Ug h C.m (potS W h s) (-t) u⟫_ℂ‖ ≤ ‖w t‖ * ((A₁ + A₃ * (A₂ * A₃)) * h ^ N) := fun t => by
    rw [norm_mul]
    by_cases htw : t ∈ tsupport w
    swap
    · rw [image_eq_zero_of_notMem_tsupport htw, norm_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hN : 0 ≤ h ^ N := by positivity
    rcases hgap t htw with h2 | h2
    · have h3 : Integrable (fun s => ((κ s : ℂ) * cexp (-(I * S * s))) •
          Ug h C.m (potS W h s) (-t) u) (volume.restrict (win h)) := by
        refine ((integrable_kernel hκ).restrict.mul_const ‖u‖).mono' ?_
          (Eventually.of_forall fun s => ?_)
        · have hk : Continuous fun s : ℝ => (κ s : ℂ) * cexp (-(I * S * s)) :=
            (Complex.continuous_ofReal.comp hκ.band.cont).mul (by fun_prop)
          exact (hk.smul (((continuous_Ug_potS hW h C.m).comp
            (continuous_id.prodMk continuous_const)).clm_apply
              continuous_const)).aestronglyMeasurable
        · rw [norm_smul, norm_kernel_phase hκ, Op.norm_Ug_apply]
      rw [← integral_inner h3]
      have h4 : ‖∫ s in win h, ⟪u, ((κ s : ℂ) * cexp (-(I * S * s))) •
          Ug h C.m (potS W h s) (-t) u⟫_ℂ‖ ≤ A₁ * h ^ N := by
        refine norm_win_integral_le hκ (by positivity) fun s hs => ?_
        rw [inner_smul_right, norm_mul, norm_kernel_phase hκ]
        exact mul_le_mul_of_nonneg_left (H₁ h hh h1 q p ht t (hM t htw) h2 s hs) (hκ.nonneg s)
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hN)
      have : 0 ≤ A₃ * (A₂ * A₃) := by positivity
      linarith
    · have ht0 : 0 < t := hw0 htw
      have h3 := H₂ C.m W hm hW q p ht t ht0.le ((le_abs_self t).trans (hM t htw)) h2 h hh h1 A₃ u
        hA₃ hu1
      calc ‖⟪u, _⟫_ℂ‖ ≤ ‖u‖ * _ := norm_inner_le_norm _ _
        _ ≤ A₃ * (A₂ * A₃ * h ^ N) := by gcongr
        _ ≤ (A₁ + A₃ * (A₂ * A₃)) * h ^ N := by
          have : 0 ≤ A₁ * h ^ N := by positivity
          linarith
  refine (norm_integral_le_of_norm_le (hwi.norm.mul_const _) (Eventually.of_forall key)).trans ?_
  rw [integral_mul_const]
  exact le_of_eq (by ring)

/-! ### The two cases together -/

/-- The bound for all points of a set where the function `gapF` has a positive lower bound. -/
theorem avgR_far {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B) {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : IsKernel κ δ) (S : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hw0 : tsupport w ⊆ Ioi 0) {c : ℝ} (hc : 0 < c) (hδ : δ < c / 3) (N : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ z : Phase d,
      (‖z.2‖ ≤ C.K → ∀ t ∈ tsupport w, c ≤ gapF d S (z, t)) →
        ‖avgR C (bumpW d) κ S w h z‖ ≤ A * h ^ N * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
  have hP := isPotential_bump d
  obtain ⟨B₁, hm₁⟩ := Dyn.exists_cbB C.m_smooth C.m_bounded
  obtain ⟨B₂, hW₂, -⟩ := exists_bounds_rods d
  set Bn : ℕ → ℝ := fun n => max (B₁ n) (B₂ n) with hBn
  have hm : CbB 1 Bn C.m := hm₁.mono fun n => le_max_left _ _
  have hW : CbB 1 Bn (bumpW d) := hW₂.mono fun n => le_max_right _ _
  set e : ℝ := min (c / 3) 1 with he
  have he0 : 0 < e := lt_min (by positivity) one_pos
  obtain ⟨A₁, hA₁, H₁⟩ := avgR_energy C hm hW hκ S hw hwc he0 N (d + 1)
  obtain ⟨A₂, hA₂, H₂⟩ := avgR_gap C hm hW hκ S hw.continuous hwc hw0
    (by positivity : 0 < c / 3) hδ N
  have hK := C.K_pos
  refine ⟨A₁ + A₂ * (1 + C.K) ^ (d + 1), by positivity, fun h hh h1 z hz => ?_⟩
  have hN : 0 ≤ h ^ N := by positivity
  rcases le_or_gt e |C.m z.2 - bumpW d z.1| with h2 | h2
  · refine (H₁ h hh h1 z h2).trans ?_
    gcongr
    have : 0 ≤ A₂ * (1 + C.K) ^ (d + 1) := by positivity
    linarith
  · have e1 : e ≤ 1 := min_le_right _ _
    have e3 : e ≤ c / 3 := min_le_left _ _
    have hgap := C.gap
    have h3 : ‖z.2‖ ≤ C.K := by
      by_contra hlt
      have h4 := C.m_ge z.2 (not_le.1 hlt).le
      have h5 := (abs_lt.1 h2).2
      linarith [hB z.1]
    have h6 : |energyH (bumpW d) z| < e := by rwa [C.m_eq z.2 h3] at h2
    have h7 : Traj C.m (bumpW d) (fun t => (flow (bumpW d) t z).1)
        (fun t => (flow (bumpW d) t z).2) := traj_flow C hP fun x => by
      linarith [(abs_lt.1 h6).2, hB x]
    have h0 : flow (bumpW d) 0 z = z := (Dyn.isGlobalFlow hP).zero z
    have h8 := H₂ h hh h1 _ _ h7 fun t ht => by
      have h9 := hz h3 t ht
      rw [h0]
      unfold gapF at h9
      dsimp only at h9
      have h10 : ‖flow (bumpW d) t z - z‖ ≤
          ‖(flow (bumpW d) t z).1 - z.1‖ + ‖(flow (bumpW d) t z).2 - z.2‖ := by
        rw [Prod.norm_def]
        exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      linarith [hcon.1, hcon.2]
    rw [h0] at h8
    refine h8.trans ?_
    have h11 : 1 ≤ (1 + C.K) ^ (d + 1) * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    calc A₂ * h ^ N ≤ A₂ * h ^ N * ((1 + C.K) ^ (d + 1) * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) :=
          le_mul_of_one_le_right (by positivity) h11
      _ = A₂ * (1 + C.K) ^ (d + 1) * h ^ N * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by ring
      _ ≤ (A₁ + A₂ * (1 + C.K) ^ (d + 1)) * h ^ N * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
          gcongr
          linarith

/-- The weight in the momentum is integrable over the cell. -/
theorem integrableOn_weight (d : ℕ) : IntegrableOn
    (fun z : Phase d => ((1 + ‖z.2‖) ^ (d + 1))⁻¹) (Geom.cell d (.periodic 6) ×ˢ univ) := by
  have h1 : Integrable (fun p : Pos d => ((1 + ‖p‖) ^ (d + 1))⁻¹) := by
    refine (integrable_one_add_norm (E := Pos d) (μ := volume) (r := ((d + 1 : ℕ) : ℝ)) (by
      rw [finrank_euclideanSpace_fin]; push_cast; linarith)).congr
      (Eventually.of_forall fun p => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have : IsFiniteMeasure ((volume : Measure (Pos d)).restrict (Geom.cell d (.periodic 6))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Asm.volume_cell_lt_top 6⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact h1.comp_snd _

/-- From the bound at every point to the bound of the integral. -/
theorem norm_integral_far_le {f : Phase d → ℂ} {X : ℝ} (hX : 0 ≤ X) {D : Set (Phase d)}
    (hD : MeasurableSet D) (hDc : D ⊆ Geom.cell d (.periodic 6) ×ˢ univ)
    (hf : ∀ z ∈ D, ‖f z‖ ≤ X * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) :
    ‖∫ z in D, f z‖ ≤ X * ∫ z in Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d)),
      ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
  have h1 := integrableOn_weight d
  refine (norm_integral_le_of_norm_le ((h1.mono_set hDc).const_mul X)
    ((ae_restrict_iff' hD).2 (Eventually.of_forall hf))).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hX
  exact setIntegral_mono_set h1 (Eventually.of_forall fun z => by
    simp only [Pi.zero_apply]; positivity) (Eventually.of_forall fun z hz => hDc hz)

end R9

variable {d : ℕ}

/-- T7.  **The far part**: the points outside the tube for all times, and all points for the times
away
from the period `T`.  The number `δ₀` depends on `w` and `ε`, not on `κ`. -/
theorem far_part (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, bumpW d x + 1 ≤ B) (C : Cut d B) {r₁ r₀ : ℝ}
    (hr : IsShape r₁ r₀) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hw0 : tsupport w ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ κ δ, IsKernel κ δ → δ ≤ δ₀ → ∀ N : ℕ, ∃ A, 0 ≤ A ∧
      ∀ h, 0 < h → h ≤ 1 →
        ‖∫ z in (Geom.cell d (.periodic 6) ×ˢ univ) \ circTube d r₀ ε,
            avgR C (bumpW d) κ (circS r₀) w h z‖ ≤ A * h ^ N ∧
        ((∀ t, |t - circT r₀| ≤ ε → w t = 0) →
          ‖∫ z in Geom.cell d (.periodic 6) ×ˢ univ,
            avgR C (bumpW d) κ (circS r₀) w h z‖ ≤ A * h ^ N) := by
  obtain ⟨c₁, hc₁, H₁⟩ := R9.exists_gap_tube hd hr hwc.isCompact hw0 hε C.K
  obtain ⟨c₂, hc₂, H₂⟩ : ∃ c, 0 < c ∧ ((∀ t, |t - circT r₀| ≤ ε → w t = 0) →
      ∀ z ∈ Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d)), ‖z.2‖ ≤ C.K → ∀ t ∈ tsupport w,
        c ≤ R9.gapF d (circS r₀) (z, t)) := by
    by_cases h0 : ∀ t, |t - circT r₀| ≤ ε → w t = 0
    · have h1 : circT r₀ ∉ tsupport w := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [Metric.ball_mem_nhds (circT r₀) hε] with t ht
        exact h0 t (le_of_lt (by simpa [Real.dist_eq] using ht))
      obtain ⟨c, hc, H⟩ := R9.exists_gap_time hd hr hwc.isCompact hw0 h1 C.K
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_pos, fun h => absurd h h0⟩
  set c : ℝ := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  refine ⟨c / 4, by positivity, fun κ δ hκ hδ N => ?_⟩
  obtain ⟨A, hA, H⟩ := R9.avgR_far hB C hκ (circS r₀) hw hwc hw0 hc0 (by linarith) N
  have hcell : MeasurableSet (Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d))) :=
    (Dyn.measurableSet_cell _).prod MeasurableSet.univ
  set J : ℝ := ∫ z in Geom.cell d (.periodic 6) ×ˢ (univ : Set (Pos d)),
    ((1 + ‖z.2‖) ^ (d + 1))⁻¹ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun z => by simp only [Pi.zero_apply]; positivity
  refine ⟨A * J, by positivity, fun h hh h1 => ⟨?_, fun hw1 => ?_⟩⟩
  · refine (R9.norm_integral_far_le (X := A * h ^ N) (by positivity)
      (hcell.diff (R9.measurableSet_circTube d r₀ ε)) sdiff_subset fun z hz =>
        H h hh h1 z fun hK t ht => (min_le_left _ _).trans (H₁ z hz hK t ht)).trans ?_
    exact le_of_eq (by ring)
  · refine (R9.norm_integral_far_le (X := A * h ^ N) (by positivity) hcell subset_rfl fun z hz =>
        H h hh h1 z fun hK t ht => (min_le_right _ _).trans (H₂ hw1 z hz hK t ht)).trans ?_
    exact le_of_eq (by ring)

end NextOrder.Fourth.Rods

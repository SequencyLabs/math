module

public import NextOrder.Short.Defs
public import NextOrder.Locality.Nodes
public import NextOrder.Dynamics.Nodes
public import NextOrder.Short.CellEnergy
public import NextOrder.Stub.C1
public import NextOrder.Stub.K1
public import NextOrder.Stub.K2
public import NextOrder.Stub.O1
public import NextOrder.Stub.T3

/-!
# The expansion for short times, as the assembly needs it

Node P25 of `notes/plan/PACKETS.md`.  Let `W` be the potential of a periodic density `ρ`, let `V` be
smooth and periodic, and `U = W + hV`.  With `ρ = L₀ W^{d/2}`, `L₀ = (2π)^{-d}|B₁|`, the formulas
for the density, for its gradient and for the energy per cell (P21, P22, P24) give, for the smoothed
step function `g_*`,

* `h^d dens g_* = ρ + O(h)` and `h⁻¹(h^d dens g_* - ρ) = n₀V + O(h)`, uniformly in `x`;
* `h^d ∇dens g_* = ∇ρ + O(h^{1/3})`, uniformly in `x`;
* `h⁻²(h^{d+1} ∫ dens(ε g_*) + ∫ e_TF(U)) → β_d P(ρ) + (v_*/2) ∫ n₀`.

The time `t₁` is chosen before `V`: this is done in `exists_frame`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Cell

/-! ## Powers on a compact interval -/

/-- Bounds of `w ↦ w^s` on `[a,b]`, `a > 0`: the value, the Lipschitz constant. -/
theorem exists_rpow_lipschitz {a : ℝ} (ha : 0 < a) (b s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ Icc a b, |u ^ s| ≤ C ∧ ∀ w ∈ Icc a b, |u ^ s - w ^ s| ≤ C * |u - w| := by
  have hne : ∀ u ∈ Icc a b, u ≠ 0 := fun u hu => (ha.trans_le hu.1).ne'
  have hc : ∀ r : ℝ, ContinuousOn (fun u : ℝ => u ^ r) (Icc a b) := fun r u hu =>
    (Real.continuousAt_rpow_const u r (.inl (hne u hu))).continuousWithinAt
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc s)
  obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hc (s - 1)).const_mul s)
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun u hu => ⟨?_, fun w hw => ?_⟩⟩
  · exact (h₁ u hu).trans ((le_max_left _ _).trans (le_max_left _ _))
  · refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun u : ℝ => u ^ s)
      (fun z hz => (Real.hasDerivAt_rpow_const (.inl (hne z hz))).hasDerivWithinAt) h₂
      (convex_Icc a b) hw hu).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _)

/-- Taylor's formula of order one for `w ↦ w^s` on `[a,b]`, `a > 0`. -/
theorem exists_rpow_taylor {a : ℝ} (ha : 0 < a) (b s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ Icc a b, ∀ w ∈ Icc a b,
      |u ^ s - w ^ s - s * w ^ (s - 1) * (u - w)| ≤ C * |u - w| ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_rpow_lipschitz ha b (s - 1)
  refine ⟨|s| * C, by positivity, fun u hu w hw => ?_⟩
  have hsub : uIcc w u ⊆ Icc a b := uIcc_subset_Icc hw hu
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun z : ℝ => z ^ s - s * w ^ (s - 1) * z)
    (f' := fun z => s * z ^ (s - 1) - s * w ^ (s - 1)) (s := uIcc w u) (x := w) (y := u)
    (C := |s| * C * |u - w|)
    (fun z hz => ((Real.hasDerivAt_rpow_const (.inl (ha.trans_le (hsub hz).1).ne')).sub
      (by simpa using (hasDerivAt_id z).const_mul (s * w ^ (s - 1)))).hasDerivWithinAt)
    (fun z hz => by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((h z (hsub hz)).2 w hw).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hC)
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_of_eq_of_le (congrArg abs ?_) (h1.trans_eq ?_) <;> ring

/-! ## Uniform bounds give convergence in `L²` of a bounded set -/

theorem tendsto_eLpNorm_of_bound {Q : Set (Pos d)} (hQ : volume Q ≠ ⊤) {G : Type*}
    [NormedAddCommGroup G] {F : ℝ → Pos d → G} {φ : ℝ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hm : ∀ h, 0 < h → h ≤ h₀ → AEStronglyMeasurable (F h) (volume.restrict Q))
    (hb : ∀ h, 0 < h → h ≤ h₀ → ∀ x, ‖F h x‖ ≤ φ h) (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => eLpNorm (F h) 2 (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have hc : (volume.restrict Q) univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ
  have h1 : Tendsto (fun h => (volume.restrict Q) univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal (φ h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hφ) (.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh
  exact eLpNorm_le_of_ae_bound (hm h hh.1 hh.2) (.of_forall (hb h hh.1 hh.2))

/-! ## The density and its potential -/

theorem L0_eq (d : ℕ) : L0 d = cPi d * volB d := by rw [L0, cPi, volB]; ring

theorem cPi_pos (d : ℕ) : 0 < cPi d := by unfold cPi; positivity

theorem volB_nonneg (d : ℕ) : 0 ≤ volB d := measureReal_nonneg

/-- `ρ = L₀ W^{d/2}`. -/
theorem density_eq_potential (hd : 1 ≤ d) {ρ : Pos d → ℝ} (h0 : ∀ x, 0 < ρ x) (x : Pos d) :
    ρ x = cPi d * (volB d * potential ρ x ^ (d / 2 : ℝ)) := by
  have hL := Dyn.L0_pos d
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [potential, ← Real.rpow_mul (div_pos (h0 x) hL).le,
    show (2 / d * (d / 2) : ℝ) = 1 by field_simp, Real.rpow_one, ← mul_assoc, ← L0_eq]
  field_simp

/-- `L₀` times the derivative of `U^{d/2}`. -/
theorem fderiv_volB_rpow {U : Pos d → ℝ} (hU : Differentiable ℝ U) (h0 : ∀ x, 0 < U x) (x : Pos d) :
    HasFDerivAt (fun x => volB d * U x ^ (d / 2 : ℝ))
      ((volB d * (d / 2) * U x ^ (d / 2 - 1 : ℝ)) • fderiv ℝ U x) x := by
  have h := ((hU x).hasFDerivAt.rpow_const (p := (d / 2 : ℝ)) (.inl (h0 x).ne')).const_mul (volB d)
  refine h.congr_fderiv ?_
  rw [smul_smul, mul_assoc]

/-- `P(ρ)` in terms of the potential: `|∇ρ|²/(4ρ) = (d²/16) L₀ W^{d/2-2} |∇W|²`. -/
theorem gradR_eq_potential (hd : 1 ≤ d) {ρ : Pos d → ℝ} (h0 : ∀ x, 0 < ρ x)
    (hW : Differentiable ℝ (potential ρ)) (hW0 : ∀ x, 0 < potential ρ x) (Q : Set (Pos d)) :
    gradR Q ρ = cPi d * ∫ x in Q, d ^ 2 / 16 * volB d * potential ρ x ^ (d / 2 - 2 : ℝ) *
      ‖gradient (potential ρ) x‖ ^ 2 := by
  rw [gradR, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have h1 : HasFDerivAt ρ (cPi d • ((volB d * (d / 2) * potential ρ x ^ (d / 2 - 1 : ℝ)) •
      fderiv ℝ (potential ρ) x)) x := by
    have h := (fderiv_volB_rpow hW hW0 x).const_mul (cPi d)
    rwa [← funext (density_eq_potential hd h0)] at h
  have hL := Dyn.L0_pos d
  rw [L0_eq] at hL
  have hc := cPi_pos d
  have hv : 0 < volB d := pos_of_mul_pos_right hL hc.le
  have hw := hW0 x
  have e : (potential ρ x ^ (d / 2 - 1 : ℝ)) ^ 2 =
      potential ρ x ^ (d / 2 - 2 : ℝ) * potential ρ x ^ (d / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le, ← Real.rpow_add hw]
    congr 1; push_cast; ring
  have hp := Real.rpow_pos_of_pos hw (d / 2 : ℝ)
  rw [h1.fderiv, norm_smul, norm_smul, Op.norm_gradient, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs, mul_pow, e, density_eq_potential hd h0 x]
  field_simp
  ring

/-! ## The family `W + hV` -/

/-- `U = W + hV` is in one class of potentials for `h ≤ h₀`, and `V`, `∇V` are bounded by `M`. -/
structure Fam (W V : Pos d → ℝ) (B : ℕ → ℝ) (K v₀ h₀ M : ℝ) : Prop where
  W_smooth : ContDiff ℝ ∞ W
  V_smooth : ContDiff ℝ ∞ V
  v₀_pos : 0 < v₀
  h₀_pos : 0 < h₀
  h₀_le : h₀ ≤ 1
  pot : ∀ h, 0 < h → h ≤ h₀ → IsPot B K v₀ fun x => W x + h * V x
  lower : ∀ x, v₀ ≤ W x
  upper : ∀ x, W x ≤ K ^ 2
  M_nonneg : 0 ≤ M
  V_le : ∀ x, |V x| ≤ M
  dV_le : ∀ x, ‖fderiv ℝ V x‖ ≤ M

namespace Fam

variable {W V : Pos d → ℝ} {B : ℕ → ℝ} {K v₀ h₀ M h : ℝ}

theorem memW (F : Fam W V B K v₀ h₀ M) (x : Pos d) : W x ∈ Icc v₀ (K ^ 2) := ⟨F.lower x, F.upper x⟩

theorem memU (F : Fam W V B K v₀ h₀ M) (hh : 0 < h) (hh₀ : h ≤ h₀) (x : Pos d) :
    W x + h * V x ∈ Icc v₀ (K ^ 2) :=
  ⟨(F.pot h hh hh₀).lower x, ((F.pot h hh hh₀).upper x).trans (by linarith)⟩

theorem abs_sub (F : Fam W V B K v₀ h₀ M) (hh : 0 < h) (x : Pos d) :
    |W x + h * V x - W x| ≤ M * h := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hh, mul_comm]
  exact mul_le_mul_of_nonneg_right (F.V_le x) hh.le

theorem fderiv_eq (F : Fam W V B K v₀ h₀ M) (h : ℝ) (x : Pos d) :
    fderiv ℝ (fun x => W x + h * V x) x = fderiv ℝ W x + h • fderiv ℝ V x :=
  ((F.W_smooth.differentiable (by simp) x).hasFDerivAt.add
    ((F.V_smooth.differentiable (by simp) x).hasFDerivAt.const_mul h)).fderiv

theorem gradient_eq (F : Fam W V B K v₀ h₀ M) (h : ℝ) (x : Pos d) :
    gradient (fun x => W x + h * V x) x = gradient W x + h • gradient V x := by
  simp only [gradient, F.fderiv_eq, map_add, map_smul]

/-- Convergence of integrals of `c U^s |∇U|^n` over a set of finite measure, as `h → 0`. -/
theorem tendsto_integral (F : Fam W V B K v₀ h₀ M) {Q : Set (Pos d)} (hQ : volume Q ≠ ⊤)
    (c s : ℝ) (n : ℕ) :
    Tendsto (fun h : ℝ => ∫ x in Q, c * (W x + h * V x) ^ s *
        ‖gradient (fun x => W x + h * V x) x‖ ^ n) (𝓝[>] 0)
      (𝓝 (∫ x in Q, c * W x ^ s * ‖gradient W x‖ ^ n)) := by
  have hfin : IsFiniteMeasure ((volume : Measure (Pos d)).restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ.lt_top⟩
  obtain ⟨C, hC, hs⟩ := exists_rpow_lipschitz F.v₀_pos (K ^ 2) s
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => |c| * C * B 1 ^ n) ?_ ?_
    (integrable_const _) (.of_forall fun x => ?_)
  · filter_upwards [Ioc_mem_nhdsGT F.h₀_pos] with h hh
    have hU := F.pot h hh.1 hh.2
    have hs' := hU.cb.smooth
    refine Continuous.aestronglyMeasurable ((continuous_const.mul
      (hs'.continuous.rpow_const fun x => .inl (F.v₀_pos.trans_le (hU.lower x)).ne')).mul ?_)
    simp only [Op.norm_gradient]
    exact (hs'.continuous_fderiv (by simp)).norm.pow n
  · filter_upwards [Ioc_mem_nhdsGT F.h₀_pos] with h hh
    have hU := F.pot h hh.1 hh.2
    refine .of_forall fun x => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hs _ (F.memU hh.1 hh.2 x)).1 (abs_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) (hU.cb.norm_gradient_le x) n) (by positivity)
      (by positivity)
  · simp only [F.gradient_eq]
    have h1 : Tendsto (fun h : ℝ => W x + h * V x) (𝓝[>] 0) (𝓝 (W x)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun h : ℝ => W x + h * V x).tendsto' _ _ (by simp)
    have h2 : Tendsto (fun h : ℝ => gradient W x + h • gradient V x) (𝓝[>] 0)
        (𝓝 (gradient W x)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun h : ℝ => gradient W x + h • gradient V x).tendsto' _ _
        (by simp)
    exact ((h1.rpow_const (.inl (F.v₀_pos.trans_le (F.lower x)).ne')).const_mul c).mul
      (h2.norm.pow n)

end Fam

/-! ## The four statements -/

section Fields

variable {Λ B : ℝ} {ρ V : Pos d → ℝ} {C : Cut d B} {κs k : ℝ → ℝ} {Bn : ℕ → ℝ} {v₀ t₀ h₀ M : ℝ}

theorem dens_eq_rhoSm (hg : gOf κs = gSm k) (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (h : ℝ)
    (x : Pos d) : h ^ d * dens h m U χ (gOf κs) x = cPi d * rhoSm k m χ U h x := by
  rw [rhoSm, cPi, hg, mul_pow (2 * Real.pi) h]
  field_simp

/-- (F1) with a uniform error: `h^d dens g_* - ρ - h n₀V = O(h²)`. -/
theorem density_error (hd : 1 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hg : gOf κs = gSm k)
    (hF : IsFrame Bn C.K v₀ t₀ C.m C.χS k) (F : Fam (potential ρ) V Bn C.K v₀ h₀ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x,
      |h ^ d * dens h C.m (fun x => potential ρ x + h * V x) C.χS (gOf κs) x - ρ x -
        h * (levelDensity (potential ρ) x * V x)| ≤ A * h ^ 2 := by
  obtain ⟨A₁, hA₁, h₁⟩ := density_formula hF hd
  obtain ⟨A₂, hA₂, h₂⟩ := exists_rpow_taylor F.v₀_pos (C.K ^ 2) (d / 2)
  have hc := cPi_pos d
  have hv := volB_nonneg d
  refine ⟨cPi d * (A₁ + volB d * (A₂ * M ^ 2)), by positivity, fun h hh hh₀ x => ?_⟩
  have h3 := h₁ _ (F.pot h hh hh₀) h hh (hh₀.trans F.h₀_le) x
  have h4 := h₂ _ (F.memU hh hh₀ x) _ (F.memW x)
  have h5 : |potential ρ x + h * V x - potential ρ x| ^ 2 ≤ (M * h) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (F.abs_sub hh x) 2
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 hA₂)
  rw [dens_eq_rhoSm hg]
  conv_lhs => rw [density_eq_potential hd hρ.pos x, levelDensity, L0_eq]
  refine le_of_eq_of_le (b := |cPi d * ((rhoSm k C.m C.χS (fun x => potential ρ x + h * V x) h x -
    volB d * (potential ρ x + h * V x) ^ (d / 2 : ℝ)) + volB d *
      ((potential ρ x + h * V x) ^ (d / 2 : ℝ) - potential ρ x ^ (d / 2 : ℝ) -
        d / 2 * potential ρ x ^ (d / 2 - 1 : ℝ) * (potential ρ x + h * V x - potential ρ x)))|)
    (congrArg abs (by ring)) ?_
  rw [abs_mul, abs_of_pos hc, mul_assoc (cPi d)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hc.le
  rw [abs_mul, abs_of_nonneg hv]
  calc _ ≤ A₁ * h ^ 2 + volB d * (A₂ * (M * h) ^ 2) := by gcongr
    _ = _ := by ring

/-- (F1') with a uniform error. -/
theorem gradient_error (hd : 1 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hg : gOf κs = gSm k)
    (hF : IsFrame Bn C.K v₀ t₀ C.m C.χS k) (F : Fam (potential ρ) V Bn C.K v₀ h₀ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x,
      ‖h ^ d • fderiv ℝ (dens h C.m (fun x => potential ρ x + h * V x) C.χS (gOf κs)) x -
        fderiv ℝ ρ x‖ ≤ A * (h ^ (1 / 3 : ℝ) + h) := by
  obtain ⟨A₁, hA₁, h₁⟩ := density_gradient hF hd
  obtain ⟨A₂, hA₂, h₂⟩ := exists_rpow_lipschitz F.v₀_pos (C.K ^ 2) (d / 2 - 1)
  have hc := cPi_pos d
  have hv := volB_nonneg d
  have hM := F.M_nonneg
  have hB1 : 0 ≤ Bn 1 := (F.pot h₀ F.h₀_pos le_rfl).cb.nonneg zero_le_one 1
  refine ⟨cPi d * (A₁ + volB d * (d / 2) * (A₂ * M * Bn 1 + A₂ * M)), by positivity,
    fun h hh hh₀ x => ?_⟩
  set W := potential ρ with hW
  set U : Pos d → ℝ := fun x => W x + h * V x with hUdef
  have hU := F.pot h hh hh₀
  obtain ⟨h3, h4⟩ := h₁ U hU h hh (hh₀.trans F.h₀_le) x
  have hW0 : ∀ x, 0 < W x := fun x => F.v₀_pos.trans_le (F.lower x)
  have hU0 : ∀ x, 0 < U x := fun x => F.v₀_pos.trans_le (hU.lower x)
  have dU := fderiv_volB_rpow hU.cb.differentiable hU0 x
  have dW := fderiv_volB_rpow (F.W_smooth.differentiable (by simp)) hW0 x
  have dρ : fderiv ℝ ρ x = cPi d • ((volB d * (d / 2) * W x ^ (d / 2 - 1 : ℝ)) • fderiv ℝ W x) := by
    have h := dW.const_mul (cPi d)
    rw [← funext (density_eq_potential hd hρ.pos)] at h
    exact h.fderiv
  have e1 : fderiv ℝ (dens h C.m U C.χS (gOf κs)) x =
      (cPi d * (h ^ d)⁻¹) • fderiv ℝ (rhoSm k C.m C.χS U h) x := by
    have e : dens h C.m U C.χS (gOf κs) =
        fun x => (cPi d * (h ^ d)⁻¹) * rhoSm k C.m C.χS U h x := by
      funext y
      have := dens_eq_rhoSm hg C.m U C.χS h y
      rw [mul_right_comm, ← this]
      field_simp
    rw [e]
    exact (h3.hasFDerivAt.const_mul _).fderiv
  have e2 : fderiv ℝ (fun x => rhoSm k C.m C.χS U h x - volB d * U x ^ (d / 2 : ℝ)) x =
      fderiv ℝ (rhoSm k C.m C.χS U h) x -
        (volB d * (d / 2) * U x ^ (d / 2 - 1 : ℝ)) • fderiv ℝ U x := (h3.hasFDerivAt.sub dU).fderiv
  have e3 : fderiv ℝ U x = fderiv ℝ W x + h • fderiv ℝ V x := F.fderiv_eq h x
  have e4 : h ^ d • fderiv ℝ (dens h C.m U C.χS (gOf κs)) x - fderiv ℝ ρ x =
      cPi d • (fderiv ℝ (fun x => rhoSm k C.m C.χS U h x - volB d * U x ^ (d / 2 : ℝ)) x +
        (volB d * (d / 2)) • ((U x ^ (d / 2 - 1 : ℝ) - W x ^ (d / 2 - 1 : ℝ)) • fderiv ℝ U x +
          (W x ^ (d / 2 - 1 : ℝ) * h) • fderiv ℝ V x)) := by
    have hhd : h ^ d ≠ 0 := by positivity
    rw [e1, e2, dρ, smul_smul, show h ^ d * (cPi d * (h ^ d)⁻¹) = cPi d by field_simp, e3]
    module
  have h5 : ‖(U x ^ (d / 2 - 1 : ℝ) - W x ^ (d / 2 - 1 : ℝ)) • fderiv ℝ U x‖ ≤
      A₂ * (M * h) * Bn 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (((h₂ _ (F.memU hh hh₀ x)).2 _ (F.memW x)).trans
      (mul_le_mul_of_nonneg_left (F.abs_sub hh x) hA₂)) (hU.cb.norm_fderiv_le x) (norm_nonneg _)
      (by positivity)
  have h6 : ‖(W x ^ (d / 2 - 1 : ℝ) * h) • fderiv ℝ V x‖ ≤ A₂ * h * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h₂ _ (F.memW x)).1 hh.le) (F.dV_le x)
      (norm_nonneg _) (by positivity)
  rw [e4, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_assoc (cPi d)]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  calc _ ≤ A₁ * h ^ (1 / 3 : ℝ) + volB d * (d / 2) * (A₂ * (M * h) * Bn 1 + A₂ * h * M) := by
        refine (norm_add_le _ _).trans (add_le_add h4 ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h5 h6)) (by positivity)
    _ ≤ A₁ * (h ^ (1 / 3 : ℝ) + h) +
        volB d * (d / 2) * (A₂ * M * Bn 1 + A₂ * M) * (h ^ (1 / 3 : ℝ) + h) := by
        have h7 : 0 ≤ h ^ (1 / 3 : ℝ) := by positivity
        have h8 : 0 ≤ volB d * (d / 2) * (A₂ * M * Bn 1 + A₂ * M) := by positivity
        have h9 := mul_nonneg h8 h7
        have h10 := mul_nonneg hA₁ hh.le
        linarith
    _ = _ := by ring

theorem eTF_eq {w : ℝ} (hw : 0 ≤ w) :
    eTF d w = cPi d * (2 / (d + 2) * volB d * w ^ (1 + d / 2 : ℝ)) := by
  rw [eTF, max_eq_left hw, L0_eq]; ring

/-- (F2) per cell, as a limit. -/
theorem tendsto_energy (hd : 1 ≤ d) (hρ : InClass (.periodic Λ) ρ) (hg : gOf κs = gSm k)
    (hvk : varK κs = vSm k) (hV : SmoothPer (latt Λ) V)
    (hF : IsFrame Bn C.K v₀ t₀ C.m C.χS k) (F : Fam (potential ρ) V Bn C.K v₀ h₀ M) :
    Tendsto (fun h : ℝ => (h⁻¹) ^ 2 *
      (h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ), dens h C.m
          (fun x => potential ρ x + h * V x) C.χS (fun ε => ε * gOf κs ε) x) +
        ∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x + h * V x))) (𝓝[>] 0)
    (𝓝 (expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ +
      varK κs / 2 * ∫ x in Geom.cell d (.periodic Λ), levelDensity (potential ρ) x)) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hQ := isTiling_cell (d := d) hΛ
  have hQb := Loc.isBounded_geomCell (d := d) Λ
  set Q := Geom.cell d (.periodic Λ)
  obtain ⟨A, hA, h1⟩ := energy_cell hF hd hQ hQb
  have hWp : ∀ a x, potential ρ (x + latt Λ a) = potential ρ x := Dyn.invariant_potential hρ
  have hW0 : ∀ x, 0 < potential ρ x := fun x => F.v₀_pos.trans_le (F.lower x)
  have hc := cPi_pos d
  -- the main term
  let L : ℝ → ℝ := fun h => expectedCoeff d *
      (∫ x in Q, d ^ 2 / 16 * volB d * (potential ρ x + h * V x) ^ (d / 2 - 2 : ℝ) *
        ‖gradient (fun x => potential ρ x + h * V x) x‖ ^ 2) +
      vSm k / 2 * ∫ x in Q, d / 2 * volB d * (potential ρ x + h * V x) ^ (d / 2 - 1 : ℝ)
  have hL : Tendsto (fun h => cPi d * L h) (𝓝[>] 0) (𝓝 (expectedCoeff d * gradR Q ρ +
      varK κs / 2 * ∫ x in Q, levelDensity (potential ρ) x)) := by
    have h2 := F.tendsto_integral hQb.measure_lt_top.ne (d ^ 2 / 16 * volB d) (d / 2 - 2) 2
    have h3 := F.tendsto_integral hQb.measure_lt_top.ne (d / 2 * volB d) (d / 2 - 1) 0
    simp only [pow_zero, mul_one] at h3
    have h4 := ((h2.const_mul (expectedCoeff d)).add (h3.const_mul (vSm k / 2))).const_mul (cPi d)
    refine h4.congr' (.of_forall fun h => rfl) |>.trans_eq (congrArg 𝓝 ?_)
    have e : ∫ x in Q, levelDensity (potential ρ) x =
        cPi d * ∫ x in Q, d / 2 * volB d * potential ρ x ^ (d / 2 - 1 : ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [levelDensity, L0_eq]; ring
    rw [gradR_eq_potential hd hρ.pos (F.W_smooth.differentiable (by simp)) hW0, hvk, e]
    ring
  -- the error
  have hE : Tendsto (fun h : ℝ => cPi d * (A * h ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h2 : Continuous fun h : ℝ => cPi d * (A * h ^ (1 / 2 : ℝ)) :=
      continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    exact h2.tendsto' _ _ (by norm_num)
  refine tendsto_of_tendsto_of_dist hL (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hE)
  filter_upwards [Ioc_mem_nhdsGT F.h₀_pos] with h hh
  have hU := F.pot h hh.1 hh.2
  have h2 := h1 _ hU (fun a x => by rw [hWp, hV.per]) h hh.1 (hh.2.trans F.h₀_le)
  have e1 : h ^ (d + 1) * (∫ x in Q, dens h C.m (fun x => potential ρ x + h * V x) C.χS
      (fun ε => ε * gOf κs ε) x) =
      cPi d * ∫ x in Q, eneSm k C.m C.χS (fun x => potential ρ x + h * V x) h x := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [eneSm, hg, cPi, mul_pow (2 * Real.pi) h]
    field_simp
    ring
  have e2 : ∫ x in Q, eTF d (potential ρ x + h * V x) = cPi d * ∫ x in Q,
      2 / (d + 2) * volB d * (potential ρ x + h * V x) ^ (1 + d / 2 : ℝ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => eTF_eq (F.v₀_pos.le.trans (hU.lower x)))
  have hh0 := hh.1
  rw [dist_eq_norm, e1, e2, Real.norm_eq_abs]
  set X := ∫ x in Q, eneSm k C.m C.χS (fun x => potential ρ x + h * V x) h x
  set Y := ∫ x in Q, 2 / (d + 2) * volB d * (potential ρ x + h * V x) ^ (1 + d / 2 : ℝ)
  have e3 : cPi d * L h - (h⁻¹) ^ 2 * (cPi d * X + cPi d * Y) =
      cPi d * ((h⁻¹) ^ 2 * -(X + Y - h ^ 2 * L h)) := by
    field_simp; ring
  rw [e3, abs_mul, abs_of_pos hc, abs_mul, abs_neg, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_) hc.le
  rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hh0, Real.rpow_natCast]
  field_simp

end Fields

end Cell

/-- P25.  The expansion for short times: (F1), (F1') and (F2) for `U = W + hV`, in the form that the
assembly uses.  `t₁` depends on `ρ` and the cut-offs only; it is chosen before `V`. -/
theorem short_input {ρ : Pos d → ℝ} (hd : 2 ≤ d) {Λ : ℝ} (hρ : InClass (.periodic Λ) ρ) {B : ℝ}
    (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) {κ : ℝ → ℝ} (hκ : IsKernel κ 1) :
    ∃ t₁, 0 < t₁ ∧ ∀ t₀, 0 < t₀ → t₀ ≤ t₁ → ∀ V, SmoothPer (latt Λ) V →
      ShortInput (.periodic Λ) ρ C (kscale κ t₀⁻¹) V := by
  have hW := hρ.adm hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨v₀, t₁, hv₀, ht₁, H⟩ := exists_frame hW hB C
  refine ⟨t₁, ht₁, fun t₀ ht₀ ht V hV => ?_⟩
  obtain ⟨Bn, h₀, hh₀, hh₀1, hP, hFr⟩ := H t₀ ht₀ ht V hV
  have hκs : IsKernel (kscale κ t₀⁻¹) t₀ := by simpa using hκ.scale (inv_pos.2 ht₀)
  obtain ⟨k, hk, -, hg, hvk⟩ := hκs.smoother ht₀
  have hF := hFr k hk
  -- the family
  obtain ⟨M, F⟩ : ∃ M, Cell.Fam (potential ρ) V Bn C.K v₀ h₀ M := by
    obtain ⟨_, hp⟩ := exists_pots hW hB hV
    obtain ⟨M₀, hM₀⟩ := hp.V_bdd 0
    obtain ⟨M₁, hM₁⟩ := hp.V_bdd 1
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_iteratedFDeriv_one] at hM₀ hM₁
    refine ⟨max M₀ M₁, hp.W_smooth, hp.V_smooth, hv₀, hh₀, hh₀1, hP, fun x => ?_,
      fun x => (hB x).trans (by linarith [C.gap]), ?_, fun x => (hM₀ x).trans (le_max_left _ _),
      fun x => (hM₁ x).trans (le_max_right _ _)⟩
    · have h1 : Tendsto (fun h : ℝ => potential ρ x + h * V x) (𝓝[>] 0) (𝓝 (potential ρ x)) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact (by fun_prop : Continuous fun h : ℝ => potential ρ x + h * V x).tendsto' _ _ (by simp)
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh
      exact (hP h hh.1 hh.2).lower x
    · exact ((abs_nonneg _).trans (hM₀ 0)).trans (le_max_left _ _)
  have hQ : volume (Geom.cell d (.periodic Λ)) ≠ ⊤ :=
    (Loc.isBounded_geomCell (d := d) Λ).measure_lt_top.ne
  obtain ⟨A₁, hA₁, h₁⟩ := Cell.density_error hd1 hρ hg hF F
  obtain ⟨A₂, hA₂, h₂⟩ := Cell.gradient_error hd1 hρ hg hF F
  have hn : ∃ N, 0 ≤ N ∧ ∀ x, |levelDensity (potential ρ) x * V x| ≤ N := by
    obtain ⟨D, hD, h3⟩ := Cell.exists_rpow_lipschitz hv₀ (C.K ^ 2) (d / 2 - 1)
    have hL := Dyn.L0_pos d
    refine ⟨d / 2 * L0 d * D * M, by have := F.M_nonneg; positivity, fun x => ?_⟩
    rw [levelDensity, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / 2 * L0 d)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h3 _ (F.memW x)).1 (by positivity)) (F.V_le x)
      (abs_nonneg _) (by positivity)
  have hn' : Continuous fun x => levelDensity (potential ρ) x * V x :=
    (continuous_const.mul (F.W_smooth.continuous.rpow_const fun x =>
      .inl (hv₀.trans_le (F.lower x)).ne')).mul F.V_smooth.continuous
  have hm₁ : ∀ h, 0 < h → h ≤ h₀ → AEStronglyMeasurable (fun x => h⁻¹ * (h ^ d * dens h C.m
      (fun x => potential ρ x + h * V x) C.χS (gOf (kscale κ t₀⁻¹)) x - ρ x) -
        levelDensity (potential ρ) x * V x) (volume.restrict (Geom.cell d (.periodic Λ))) :=
    fun h _ _ => ((continuous_const.mul ((continuous_const.mul (Cell.continuous_dens _ _ _ _ _)).sub
      hρ.smooth.continuous)).sub hn').aestronglyMeasurable
  have hm₂ : ∀ h, 0 < h → h ≤ h₀ → AEStronglyMeasurable (fun x => h ^ d • fderiv ℝ (dens h C.m
      (fun x => potential ρ x + h * V x) C.χS (gOf (kscale κ t₀⁻¹))) x - fderiv ℝ ρ x)
        (volume.restrict (Geom.cell d (.periodic Λ))) := fun h _ _ =>
    ((measurable_fderiv ℝ _).const_smul (h ^ d)).aestronglyMeasurable.sub
      (measurable_fderiv ℝ ρ).aestronglyMeasurable
  refine ⟨?_, ?_, ?_, Cell.tendsto_energy hd1 hρ hg hvk hV hF F⟩
  · obtain ⟨N, hN, h3⟩ := hn
    refine ⟨A₁ + N, h₀, hh₀, fun h hh hh' x => ?_⟩
    have h4 := abs_le.1 (h₁ h hh hh' x)
    have h5 := abs_le.1 (h3 x)
    have h6 : A₁ * h ^ 2 ≤ A₁ * h := mul_le_mul_of_nonneg_left
      (by nlinarith [hh'.trans hh₀1]) hA₁
    rw [abs_le]
    constructor <;> nlinarith
  · refine Cell.tendsto_eLpNorm_of_bound hQ hh₀ (φ := fun h => A₁ * h) hm₁ (fun h hh hh' x => ?_) ?_
    · have h4 := h₁ h hh hh' x
      rw [Real.norm_eq_abs]
      refine le_of_eq_of_le (b := |h⁻¹ * (h ^ d * dens h C.m (fun x => potential ρ x + h * V x) C.χS
        (gOf (kscale κ t₀⁻¹)) x - ρ x - h * (levelDensity (potential ρ) x * V x))|)
        (congrArg abs (by field_simp)) ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
      refine (mul_le_mul_of_nonneg_left h4 (inv_pos.2 hh).le).trans_eq ?_
      field_simp
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun h : ℝ => A₁ * h).tendsto' _ _ (by simp)
  · refine Cell.tendsto_eLpNorm_of_bound hQ hh₀ hm₂ h₂ ?_
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h3 : Continuous fun h : ℝ => A₂ * (h ^ (1 / 3 : ℝ) + h) :=
      continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).add continuous_id)
    exact h3.tendsto' _ _ (by norm_num)

end Op

end NextOrder

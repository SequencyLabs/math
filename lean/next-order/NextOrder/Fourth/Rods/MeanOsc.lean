module

public import NextOrder.Fourth.Rods.EnergyFlat
public import NextOrder.Fourth.Rods.ToolsFilter
public import NextOrder.Fourth.Rods.ToolsPackets
public import NextOrder.Fourth.Stub.R4

/-!
# The mean over `s` of the oscillating part of the energy

Node M5 of `notes/plan4/PERIODIC.md`.  Let `κ` be a kernel whose Fourier transform is supported in a
small interval, `K_s = H/h - 2sW = H_s/h` with the potential `(1+2hs)W`, and `k` a smoother with
`k = 1` on `[-t₀/2, t₀/2]`.  By the filter (`mean_filter`)
`∫ κ(s) ⟨e_x, ((K_s)₋ + K_s g(K_s)) e_x⟩ ds = 0`.  The part of `|s| > h^{-1/2}` is `O(h^N)`, since
`κ` has all moments.  For `|s| ≤ h^{-1/2}` the potentials `(1+2hs)W` belong to one class, so
`energy_cell_flat` gives the integral of `⟨e_x, K_s g(K_s) e_x⟩` over the cell up to `O(h^{15/4})`,
and its main terms are the other two terms of `oscE`.

* `R3.hamh_pencil`, `R3.abs_dens_le`, `R3.continuous_dens_pencil`: the pencil `K_s`.
* `R3.integral_tail_le`: the tails of the kernel.
* `R3.mean_dens`: the mean of the densities over the window is `O(h⁴)`, uniformly in `x`.
* `mean_osc`: the theorem.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth

open Op Rods

variable {d : ℕ}

namespace R3

/-! ### The pencil `K_s = H/h - 2sW` -/

/-- `|f(e)| ≤ G|e|` gives `‖f(A)‖ ≤ G‖A‖`. -/
theorem norm_fcal_le_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hf : ∀ e, |f e| ≤ G * |e|)
    (A : H →L[ℂ] H) : ‖fcal f A‖ ≤ G * ‖A‖ := by
  refine norm_cfc_le (by positivity) fun e he => ?_
  rcases subsingleton_or_nontrivial H with h | h
  · simp [spectrum.of_subsingleton] at he
  · exact (hf e).trans (mul_le_mul_of_nonneg_left (spectrum.norm_le_norm_of_mem he) hG)

/-- `H_s/h = H/h - 2sW` for the potential `(1+2hs)W`. -/
theorem hamh_pencil {h : ℝ} (hh : h ≠ 0) (m W : Pos d → ℝ) (s : ℝ) :
    hamh h m (fun x => (1 + 2 * h * s) * W x) = hamh h m W - ((2 * s : ℝ) : ℂ) • opX W := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [hamh, hamh, ham, ham, opX_const_mul, smul_sub, smul_sub, smul_smul, sub_sub, ← add_smul]
  congr 2
  push_cast
  field_simp

theorem norm_pencil_le {B B' : ℕ → ℝ} {m W : Pos d → ℝ} (hm : CbB 1 B m) (hW : CbB 1 B' W) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (s : ℝ) :
    ‖hamh h m (fun x => (1 + 2 * h * s) * W x)‖ ≤ (B 0 + 3 * B' 0) * h⁻¹ * (1 + |s|) := by
  have hB := hm.nonneg zero_le_one 0
  have hB' := hW.nonneg zero_le_one 0
  have h1 : ‖opP h m‖ ≤ B 0 :=
    ContinuousLinearMap.opNorm_le_bound _ hB fun u => norm_opP_le hB hm.abs_le h u
  have h2 : ‖opX W‖ ≤ B' 0 :=
    ContinuousLinearMap.opNorm_le_bound _ hB' fun u => norm_opX_le hB' hW.abs_le u
  have hi : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1
  have hs := abs_nonneg s
  rw [hamh_pencil hh.ne', hamh, ham]
  have h3 : ‖((h⁻¹ : ℝ) : ℂ) • (opP h m - opX W)‖ ≤ h⁻¹ * (B 0 + B' 0) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h4 : ‖((2 * s : ℝ) : ℂ) • opX W‖ ≤ 2 * |s| * B' 0 := by
    rw [norm_smul, Complex.norm_real, norm_mul, Real.norm_two, Real.norm_eq_abs]
    gcongr
  have h5 : 2 * |s| * B' 0 ≤ 2 * |s| * B' 0 * h⁻¹ := le_mul_of_one_le_right (by positivity) hi
  have h6 : 0 ≤ h⁻¹ * (B 0 + B' 0) * |s| + 2 * B' 0 * h⁻¹ := by positivity
  refine (norm_sub_le _ _).trans ((add_le_add h3 (h4.trans h5)).trans ?_)
  linarith

/-- A bound of the densities, for `|f(e)| ≤ G|e|`. -/
theorem abs_dens_le {B B' : ℕ → ℝ} {m W : Pos d → ℝ} (hm : CbB 1 B m) (hW : CbB 1 B' W)
    (χ : 𝓢(Pos d, ℂ)) {f : ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hf : ∀ e, |f e| ≤ G * |e|) : ∃ M, 0 ≤ M ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ (s : ℝ) (x : Pos d),
      |dens h m (fun x => (1 + 2 * h * s) * W x) χ f x| ≤ M * (h ^ (d + 1))⁻¹ * (1 + |s|) := by
  have hB := hm.nonneg zero_le_one 0
  have hB' := hW.nonneg zero_le_one 0
  set c := (∫ p, ‖χ p‖ ^ 2) / (2 * Real.pi) ^ d with hc
  have hc0 : 0 ≤ c := div_nonneg (integral_nonneg fun p => by positivity) (by positivity)
  refine ⟨G * (B 0 + 3 * B' 0) * c, by positivity, fun h hh hh1 s x => ?_⟩
  have h1 : ‖pt h x χ‖ ^ 2 = c * (h ^ d)⁻¹ := by
    rw [hc, ← Split.norm_pt_sq hh x χ, mul_pow (2 * Real.pi) h d]
    field_simp
  have h2 := (norm_fcal_le_mul hG hf (hamh h m fun x => (1 + 2 * h * s) * W x)).trans
    (mul_le_mul_of_nonneg_left (norm_pencil_le hm hW hh hh1 s) hG)
  rw [dens]
  calc _ ≤ ‖pt h x χ‖ * (‖fcal f (hamh h m fun x => (1 + 2 * h * s) * W x)‖ * ‖pt h x χ‖) :=
        (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
    _ = ‖fcal f (hamh h m fun x => (1 + 2 * h * s) * W x)‖ * ‖pt h x χ‖ ^ 2 := by ring
    _ ≤ G * ((B 0 + 3 * B' 0) * h⁻¹ * (1 + |s|)) * (c * (h ^ d)⁻¹) := by rw [h1]; gcongr
    _ = _ := by rw [pow_succ, mul_inv]; ring

/-- The densities are continuous in `(s,x)`. -/
theorem continuous_dens_pencil {h : ℝ} (hh : h ≠ 0) (m W : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun y : ℝ × Pos d => dens h m (fun x => (1 + 2 * h * y.1) * W x) χ f y.2 := by
  have h1 : Continuous fun x : Pos d => pt h x χ := Point.continuous_pt h χ
  have h2 := continuous_fcal_pencil (isSelfAdjoint_hamh h m W) (isSelfAdjoint_opX W) hf
  simp only [dens, hamh_pencil hh]
  exact Complex.continuous_re.comp ((h1.comp continuous_snd).inner
    ((h2.comp continuous_fst).clm_apply (h1.comp continuous_snd)))

/-- `⟨u, W u⟩ ≥ a ‖u‖²` if `W ≥ a`. -/
theorem le_form_opX {B : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 B W) {a : ℝ} (ha : ∀ x, a ≤ W x)
    (u : L2 d) : a * ‖u‖ ^ 2 ≤ (⟪u, opX W u⟫_ℂ).re := by
  obtain ⟨h1, h2⟩ := Kinetic.inner_mulFn_self hW.memLp u
  rw [opX, h2, Complex.ofReal_re, Kinetic.norm_sq_eq_integral, ← integral_const_mul]
  have h3 : Integrable fun x => ‖u x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  exact integral_mono (h3.const_mul a) h1 fun x =>
    mul_le_mul_of_nonneg_right (ha x) (by positivity)

/-! ### The window and the tails of the kernel -/

theorem win_eq (h : ℝ) : win h = Icc (-h ^ (-(1 / 2) : ℝ)) (h ^ (-(1 / 2) : ℝ)) := by
  ext s; simp only [win, mem_ofPred_eq, mem_Icc, abs_le]

theorem measurableSet_win (h : ℝ) : MeasurableSet (win h) := by rw [win_eq]; exact measurableSet_Icc

theorem isCompact_win (h : ℝ) : IsCompact (win h) := by rw [win_eq]; exact isCompact_Icc

/-- A kernel has all moments. -/
theorem integrable_moment {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (N : ℕ) :
    Integrable fun s => κ s * (|s| ^ N * (1 + |s|)) := by
  refine ((hκ.band.moments N).add (hκ.band.moments (N + 1))).congr (.of_forall fun s => ?_)
  simp only [Pi.add_apply, abs_of_nonneg (hκ.nonneg s)]
  ring

/-- The part of a kernel outside the window is `O(h^N)` for every `N`. -/
theorem integral_tail_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (N : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ h, 0 < h → ∫ s in (win h)ᶜ, κ s * (1 + |s|) ≤ A * h ^ N := by
  have hi := integrable_moment hκ (2 * N)
  have h0 : ∀ s, 0 ≤ κ s * (|s| ^ (2 * N) * (1 + |s|)) := fun s =>
    mul_nonneg (hκ.nonneg s) (by positivity)
  refine ⟨∫ s, κ s * (|s| ^ (2 * N) * (1 + |s|)), integral_nonneg h0, fun h hh => ?_⟩
  have hi1 : Integrable fun s => κ s * (1 + |s|) := by
    simpa only [pow_zero, one_mul] using integrable_moment hκ 0
  rw [← integral_mul_const]
  refine (setIntegral_mono_on hi1.integrableOn (hi.mul_const _).integrableOn
    (measurableSet_win h).compl fun s hs => ?_).trans
      (setIntegral_le_integral (hi.mul_const _) (.of_forall fun s =>
        mul_nonneg (h0 s) (by positivity)))
  have hs' : h ^ (-(1 / 2) : ℝ) ≤ |s| := le_of_lt (not_le.1 hs)
  have h2 : 1 ≤ |s| ^ 2 * h := by
    have h3 : (h ^ (-(1 / 2) : ℝ)) ^ 2 = h⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_neg_one]; norm_num
    have h4 : (h ^ (-(1 / 2) : ℝ)) ^ 2 ≤ |s| ^ 2 := by gcongr
    rw [h3] at h4
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ _ := by gcongr
  have h5 : 1 ≤ |s| ^ (2 * N) * h ^ N := by
    rw [pow_mul, ← mul_pow]; exact one_le_pow₀ h2
  have h6 : 0 ≤ κ s * (1 + |s|) := mul_nonneg (hκ.nonneg s) (by positivity)
  calc κ s * (1 + |s|) ≤ κ s * (1 + |s|) * (|s| ^ (2 * N) * h ^ N) :=
        le_mul_of_one_le_right h6 h5
    _ = _ := by ring

theorem integrable_kernel_mul {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) {F : ℝ → ℝ} {M : ℝ}
    (hF : Continuous F) (hb : ∀ s, |F s| ≤ M * (1 + |s|)) : Integrable fun s => κ s * F s := by
  have hi : Integrable fun s => κ s * (1 + |s|) := by
    simpa only [pow_zero, one_mul] using integrable_moment hκ 0
  refine (hi.const_mul M).mono' (hκ.continuous.mul hF).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hκ.nonneg s)]
  exact (mul_le_mul_of_nonneg_left (hb s) (hκ.nonneg s)).trans_eq (by ring)

/-- If the mean over all `s` is `0`, the mean over the window is as small as the tails. -/
theorem abs_integral_win_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) {F : ℝ → ℝ} {M : ℝ}
    (hF : Continuous F) (hb : ∀ s, |F s| ≤ M * (1 + |s|)) (h0 : ∫ s, κ s * F s = 0) (h : ℝ) :
    |∫ s in win h, κ s * F s| ≤ M * ∫ s in (win h)ᶜ, κ s * (1 + |s|) := by
  have hi : Integrable fun s => κ s * (1 + |s|) := by
    simpa only [pow_zero, one_mul] using integrable_moment hκ 0
  have h2 := integral_add_compl (measurableSet_win h) (integrable_kernel_mul hκ hF hb)
  rw [h0] at h2
  rw [eq_neg_of_add_eq_zero_left h2, abs_neg, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _).integrableOn (.of_forall fun s => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hκ.nonneg s)]
  exact (mul_le_mul_of_nonneg_left (hb s) (hκ.nonneg s)).trans_eq (by ring)

theorem abs_integral_win_add_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) {F G : ℝ → ℝ} {M M' : ℝ}
    (hF : Continuous F) (hG : Continuous G) (hb : ∀ s, |F s| ≤ M * (1 + |s|))
    (hb' : ∀ s, |G s| ≤ M' * (1 + |s|)) (h0 : ∫ s, κ s * F s = -∫ s, κ s * G s) (h : ℝ) :
    |∫ s in win h, κ s * (F s + G s)| ≤ (M + M') * ∫ s in (win h)ᶜ, κ s * (1 + |s|) := by
  refine abs_integral_win_le hκ (F := fun s => F s + G s) (hF.add hG) (fun s => ?_) ?_ h
  · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (hb s) (hb' s))
  · simp only [mul_add]
    rw [integral_add (integrable_kernel_mul hκ hF hb) (integrable_kernel_mul hκ hG hb'), h0,
      neg_add_cancel]

/-! ### The mean of the densities -/

theorem abs_negP_le (e : ℝ) : |negP e| ≤ 1 * |e| := by
  rw [negP, abs_of_nonneg (le_max_right _ _), one_mul]
  exact max_le (neg_le_abs e) (abs_nonneg e)

theorem continuous_negP : Continuous negP := continuous_neg.max continuous_const

/-- The filter for the densities: the mean of `(ε)₋ + ε g(ε)` over all `s` is `0`. -/
theorem integral_dens_eq {B' : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 B' W) (m : Pos d → ℝ)
    (χ : 𝓢(Pos d, ℂ)) {a₀ t₁ t₀ δ : ℝ} (ha : 0 < a₀) (hWa : ∀ x, a₀ ≤ W x)
    (ht : δ < 2 * a₀ * t₁) {k : ℝ → ℝ} (hk : IsSmoother t₀ k) (hk1 : ∀ t, |t| ≤ t₁ → k t = 1)
    {κ : ℝ → ℝ} (hκ : IsKernel κ δ) {h : ℝ} (hh : 0 < h) (x : Pos d) :
    ∫ s, κ s * dens h m (fun x => (1 + 2 * h * s) * W x) χ negP x =
      -∫ s, κ s * dens h m (fun x => (1 + 2 * h * s) * W x) χ (fun ε => ε * gSm k ε) x := by
  have hf := mean_filter hκ (isSelfAdjoint_hamh h m W) (isSelfAdjoint_opX W) ha
    (le_form_opX hW hWa) ht hk hk1 (pt h x χ)
  have e1 : ∀ (f : ℝ → ℝ) (s : ℝ), (κ s : ℂ) * ⟪pt h x χ,
      fcal f (hamh h m W - ((2 * s : ℝ) : ℂ) • opX W) (pt h x χ)⟫_ℂ =
        ((κ s * dens h m (fun x => (1 + 2 * h * s) * W x) χ f x : ℝ) : ℂ) := fun f s => by
    rw [dens, hamh_pencil hh.ne', Complex.ofReal_mul (κ s), ofReal_re_inner_fcal]
  simp only [e1] at hf
  rwa [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg,
    Complex.ofReal_inj] at hf

/-- **The mean over the window of the densities of `(ε)₋ + ε g(ε)` is `O(h⁴)`.** -/
theorem mean_dens {B B' : ℕ → ℝ} {m W : Pos d → ℝ} (hm : CbB 1 B m) (hW : CbB 1 B' W)
    (χ : 𝓢(Pos d, ℂ)) {a₀ t₁ t₀ δ : ℝ} (ha : 0 < a₀) (hWa : ∀ x, a₀ ≤ W x)
    (ht : δ < 2 * a₀ * t₁) {k : ℝ → ℝ} (hk : IsSmoother t₀ k) (hk1 : ∀ t, |t| ≤ t₁ → k t = 1)
    {κ : ℝ → ℝ} (hκ : IsKernel κ δ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      |∫ s in win h, κ s * (dens h m (fun x => (1 + 2 * h * s) * W x) χ negP x +
        dens h m (fun x => (1 + 2 * h * s) * W x) χ (fun ε => ε * gSm k ε) x)| ≤
          A * h ^ 4 := by
  obtain ⟨G, hG, hg⟩ := gSm_bdd hk
  have hg' : ∀ e, |e * gSm k e| ≤ G * |e| := fun e => by
    rw [abs_mul, mul_comm]; gcongr; exact hg e
  have hgc : Continuous fun e => e * gSm k e := continuous_id.mul (continuous_gSm hk)
  obtain ⟨M₁, hM₁, b1⟩ := abs_dens_le hm hW χ zero_le_one abs_negP_le
  obtain ⟨M₂, hM₂, b2⟩ := abs_dens_le hm hW χ hG hg'
  obtain ⟨A, hA, htail⟩ := integral_tail_le hκ (d + 5)
  refine ⟨(M₁ + M₂) * A, by positivity, fun h hh hh1 x => ?_⟩
  have cs : Continuous fun s : ℝ => (s, x) := by fun_prop
  refine (abs_integral_win_add_le hκ ((continuous_dens_pencil hh.ne' m W χ continuous_negP).comp cs)
    ((continuous_dens_pencil hh.ne' m W χ hgc).comp cs) (fun s => b1 h hh hh1 s x)
    (fun s => b2 h hh hh1 s x) (integral_dens_eq hW m χ ha hWa ht hk hk1 hκ hh x) h).trans ?_
  calc _ ≤ (M₁ * (h ^ (d + 1))⁻¹ + M₂ * (h ^ (d + 1))⁻¹) * (A * h ^ (d + 5)) := by
        gcongr; exact htail h hh
    _ = _ := by
        rw [show d + 5 = d + 1 + 4 by ring, pow_add h (d + 1) 4]
        field_simp

/-! ### The main terms for the potentials `(1+2hs)W` -/

theorem eTF_mul {a w : ℝ} (ha : 0 ≤ a) :
    eTF d (a * w) = a ^ (1 + d / 2 : ℝ) * eTF d w := by
  have h1 : max (a * w) 0 = a * max w 0 := by rw [mul_max_of_nonneg _ _ ha, mul_zero]
  rw [eTF, eTF, h1, Real.mul_rpow ha (le_max_right _ _)]
  ring

/-- The gradient term for the potential `aW`. -/
theorem gradR_densityOf_mul (hd : 1 ≤ d) (Q : Set (Pos d)) {ρ : Pos d → ℝ} (h0 : ∀ x, 0 < ρ x)
    {a : ℝ} (ha : 0 < a) :
    gradR Q (densityOf fun x => a * potential ρ x) = a ^ (d / 2 : ℝ) * gradR Q ρ := by
  have h1 : (densityOf fun x => a * potential ρ x) = mult (a ^ (d / 2 : ℝ)) ρ := by
    funext x
    have hp : 0 ≤ potential ρ x := Real.rpow_nonneg (div_pos (h0 x) (Dyn.L0_pos d)).le _
    rw [densityOf, mult, Real.mul_rpow ha.le hp, Cell.density_eq_potential hd h0 x, Cell.L0_eq]
    ring
  rw [h1, Asm.gradR_mult Q ρ (Real.rpow_pos_of_pos ha _)]

/-- For `|s| ≤ h^{-1/2}` and small `h` the number `2hs` is small. -/
theorem abs_two_mul_le {h s : ℝ} (hh : 0 < h) (hs : s ∈ win h) :
    |2 * h * s| ≤ 2 * h ^ (1 / 2 : ℝ) := by
  have h1 : |s| ≤ h ^ (-(1 / 2) : ℝ) := hs
  rw [abs_mul, abs_mul, abs_two, abs_of_pos hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hh.le).trans_eq ?_) two_pos.le
  rw [← Real.rpow_one_add' hh.le (by norm_num)]; norm_num

/-- **The energy per cell for the potentials `(1+2hs)W`**, `|s| ≤ h^{-1/2}`, `s ≠ 0`. -/
theorem cell_bound (hd : 2 ≤ d) {Λ B : ℝ} {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ)
    (C : Cut d B) (hrad : IsRad C) {Bn : ℕ → ℝ} {v₀ t₀ h₁ : ℝ} (hh₁ : 0 < h₁)
    (hpot : ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ h₁ → IsPot Bn C.K v₀ fun x => (1 + τ) * potential ρ x)
    {k : ℝ → ℝ} (hF : IsFrame Bn C.K v₀ t₀ C.m C.χS k) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ s ∈ win h, 0 < 1 + 2 * h * s ∧
      (s ≠ 0 → |h ^ (d + 1) * (∫ x in Geom.cell d (.periodic Λ),
          dens h C.m (fun x => (1 + 2 * h * s) * potential ρ x) C.χS (fun ε => ε * gSm k ε) x) +
        (1 + 2 * h * s) ^ (1 + d / 2 : ℝ) *
          (∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x)) -
        h ^ 2 * (1 + 2 * h * s) ^ (d / 2 : ℝ) *
          (expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) ρ)| ≤ A * h ^ (15 / 4 : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hme : ∀ p, C.m (-p) = C.m p := fun p => (hrad (-p) p (norm_neg p)).1
  have hχ : ∀ p, C.χS (-p) = C.χS p := fun p => by
    simp only [Cut.χS, Kinetic.toTest_apply C.χ_smooth C.χ_compact, (hrad (-p) p (norm_neg p)).2]
  obtain ⟨A, hA, hE⟩ := energy_cell_flat hF hme hχ hflat hd1 hρ.geom.1
  set r : ℝ := min h₁ 1 / 4 with hr
  have hr0 : 0 < r := by positivity
  refine ⟨A, min 1 (r ^ 2), hA, by positivity, min_le_left _ _, fun h hh hh₀ s hs => ?_⟩
  have h1 : h ^ (1 / 2 : ℝ) ≤ r := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨hr0.le, hh₀.trans (min_le_right _ _)⟩
  have h2 : |2 * h * s| ≤ min h₁ 1 / 2 := by
    have := abs_two_mul_le hh hs
    linarith
  have h3 : |2 * h * s| ≤ 1 / 2 := h2.trans (by linarith [min_le_right h₁ 1])
  have ha : 0 < 1 + 2 * h * s := by linarith [(abs_le.1 h3).1]
  refine ⟨ha, fun hs0 => ?_⟩
  have hτ : 2 * h * s ≠ 0 := by positivity
  have h4 := hE _ (hpot (2 * h * s) hτ (h2.trans (by linarith [min_le_left h₁ 1])))
    (fun a x => by rw [show potential ρ (x + latt Λ a) = potential ρ x from
      Dyn.invariant_potential hρ a x]) h hh (hh₀.trans (min_le_left _ _))
  simp only [eTF_mul ha.le, gradR_densityOf_mul hd1 _ hρ.pos ha, integral_const_mul] at h4
  refine le_of_eq_of_le (congrArg abs ?_) h4
  ring

/-! ### Exchange of the integrals -/

section Fubini
variable {Q : Set (Pos d)} {κ : ℝ → ℝ} {J : ℝ × Pos d → ℝ}

theorem integrable_window (hκ : Continuous κ) (hQ : Bornology.IsBounded Q) (hJ : Continuous J)
    (h : ℝ) : Integrable (fun y : ℝ × Pos d => κ y.1 * J y)
      ((volume.restrict (win h)).prod (volume.restrict Q)) := by
  rw [Measure.prod_restrict]
  exact (((hκ.comp continuous_fst).mul hJ).continuousOn.integrableOn_compact
    ((isCompact_win h).prod hQ.isCompact_closure)).mono_set (prod_mono_right subset_closure)

theorem integrableOn_window (hκ : Continuous κ) (hQ : Bornology.IsBounded Q) (hJ : Continuous J)
    (h : ℝ) : IntegrableOn (fun s => κ s * ∫ x in Q, J (s, x)) (win h) := by
  have h1 := (integrable_window hκ hQ hJ h).integral_prod_left
  simp only [integral_const_mul] at h1
  exact h1

theorem abs_integral_window_le (hκ : Continuous κ) (hQ : Bornology.IsBounded Q)
    (hJ : Continuous J) {h ε : ℝ} (hb : ∀ x, |∫ s in win h, κ s * J (s, x)| ≤ ε) :
    |∫ s in win h, κ s * ∫ x in Q, J (s, x)| ≤ ε * volume.real Q := by
  have h1 := integral_integral_swap (f := fun s x => κ s * J (s, x)) (integrable_window hκ hQ hJ h)
  simp only [integral_const_mul] at h1
  rw [h1, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hQ.measure_lt_top fun x _ =>
    (Real.norm_eq_abs _).trans_le (hb x)

end Fubini

/-- A smoother that is `1` on `[-t₀/2, t₀/2]`. -/
theorem exists_flat_smoother {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ k, IsSmoother t₀ k ∧ ∀ t, |t| ≤ t₀ / 2 → k t = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨t₀ / 2, t₀, half_pos ht, half_lt_self ht⟩
  refine ⟨f, ⟨f.contDiff, fun t => f.neg t, fun t h => f.zero_of_le_dist ?_,
    f.one_of_mem_closedBall ?_⟩, fun t h => f.one_of_mem_closedBall ?_⟩
  · simpa [f] using h
  · simpa [f] using (half_pos ht).le
  · simpa [f] using h

end R3

open R3 in
/-- **M5** (short times, third order, exact filter). -/
theorem Rods.mean_osc {Λ B : ℝ} (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : InClass (.periodic Λ) ρ)
    (hB : ∀ x, potential ρ x + 1 ≤ B) (C : Cut d B) (hrad : IsRad C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ κ δ, IsKernel κ δ → δ ≤ δ₀ →
    ∃ A h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      IntegrableOn (fun s => κ s * oscE Λ C ρ h s) (win h) ∧
      |∫ s in win h, κ s * oscE Λ C ρ h s| ≤ A * h ^ (15 / 4 : ℝ) := by
  have hW := hρ.adm hd
  have hΛ : 0 < Λ := hρ.geom.1
  obtain ⟨v₀, T, -, hT, H⟩ := frame_family hW (fun x => by linarith [hB x]) C
  obtain ⟨Bn, h₁, hh₁, hpot, hFr⟩ := H T hT le_rfl
  obtain ⟨k, hk, hk1⟩ := exists_flat_smoother hT
  have hF := hFr k hk
  have hflat : ∀ᶠ t in 𝓝 0, k t = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hT)] with t ht
    exact hk1 t (by simpa using ht)
  obtain ⟨a₀, ha₀, hWa⟩ := exists_pos_le_of_periodic hΛ hW.smooth.continuous hW.pos hW.invariant
  obtain ⟨B', hB'⟩ := exists_cbB hW.smooth
    (exists_bound_iteratedFDeriv hΛ hW.smooth hW.invariant)
  obtain ⟨A₁, h₀, hA₁, hh₀, hh₀1, hcell⟩ := cell_bound hd hρ C hrad hh₁ hpot hF hflat
  refine ⟨a₀ * T / 2, by positivity, fun κ δ hκ hδ => ?_⟩
  have hδ' : δ < 2 * a₀ * (T / 2) := by nlinarith [mul_pos ha₀ hT]
  obtain ⟨A₂, hA₂, hmean⟩ := mean_dens hF.hm.cb hB' C.χS ha₀ hWa hδ' hk hk1 hκ
  have hQb := Loc.isBounded_geomCell (d := d) Λ
  set Q := Geom.cell d (.periodic Λ) with hQdef
  refine ⟨A₂ * volume.real Q + A₁, h₀, hh₀, fun h hh hle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans hh₀1
  have hκc := hκ.continuous
  -- the densities
  let N : ℝ × Pos d → ℝ := fun y =>
    dens h C.m (fun x => (1 + 2 * h * y.1) * potential ρ x) C.χS negP y.2
  let P : ℝ × Pos d → ℝ := fun y =>
    dens h C.m (fun x => (1 + 2 * h * y.1) * potential ρ x) C.χS (fun ε => ε * gSm k ε) y.2
  have cN : Continuous N := continuous_dens_pencil hh.ne' _ _ _ continuous_negP
  have cP : Continuous P :=
    continuous_dens_pencil hh.ne' _ _ _ (continuous_id.mul (continuous_gSm hk))
  let e₀ : ℝ := ∫ x in Q, eTF d (potential ρ x)
  let g₀ : ℝ := expectedCoeff d * gradR Q ρ
  let M : ℝ → ℝ := fun s => (1 + 2 * h * s) ^ (1 + d / 2 : ℝ) * e₀ -
    h ^ 2 * (1 + 2 * h * s) ^ (d / 2 : ℝ) * g₀
  let R : ℝ → ℝ := fun s => h ^ (d + 1) * (∫ x in Q, P (s, x)) + M s
  have hosc : ∀ s, κ s * oscE Λ C ρ h s =
      h ^ (d + 1) * (κ s * ∫ x in Q, (N (s, x) + P (s, x))) - κ s * R s := fun s => by
    have cs : Continuous fun x : Pos d => (s, x) := by fun_prop
    have h1 : ∫ x in Q, (N (s, x) + P (s, x)) = (∫ x in Q, N (s, x)) + ∫ x in Q, P (s, x) :=
      integral_add (Cell.integrableOn_of_isBounded (cN.comp cs) hQb)
        (Cell.integrableOn_of_isBounded (cP.comp cs) hQb)
    rw [h1]
    change κ s * (h ^ (d + 1) * (∫ x in Q, N (s, x)) - (1 + 2 * h * s) ^ (1 + d / 2 : ℝ) * e₀ +
      h ^ 2 * (1 + 2 * h * s) ^ (d / 2 : ℝ) * g₀) = _
    simp only [R, M]
    ring
  have i1 : IntegrableOn (fun s => h ^ (d + 1) * (κ s * ∫ x in Q, (N (s, x) + P (s, x))))
      (win h) := (integrableOn_window hκc hQb (cN.add cP) h).const_mul _
  have cM : ContinuousOn M (win h) := by
    have hb : ContinuousOn (fun s : ℝ => 1 + 2 * h * s) (win h) := by fun_prop
    have hr : ∀ r : ℝ, ContinuousOn (fun s : ℝ => (1 + 2 * h * s) ^ r) (win h) := fun r =>
      hb.rpow_const fun s hs => .inl (hcell h hh hle s hs).1.ne'
    exact ((hr _).mul continuousOn_const).sub ((continuousOn_const.mul (hr _)).mul
      continuousOn_const)
  have i2 : IntegrableOn (fun s => κ s * R s) (win h) := by
    have h1 := ((integrableOn_window hκc hQb cP h).const_mul (h ^ (d + 1))).add
      ((hκc.continuousOn.mul cM).integrableOn_compact (isCompact_win h))
    refine h1.congr (.of_forall fun s => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, R]
    ring
  have hrpow : 0 ≤ h ^ (15 / 4 : ℝ) := by positivity
  have b1 : |∫ s in win h, h ^ (d + 1) * (κ s * ∫ x in Q, (N (s, x) + P (s, x)))| ≤
      A₂ * volume.real Q * h ^ (15 / 4 : ℝ) := by
    have h1 := abs_integral_window_le hκc hQb (cN.add cP) fun x => hmean h hh hh1 x
    have h2 : h ^ (d + 1) ≤ 1 := pow_le_one₀ hh.le hh1
    have h3 : h ^ 4 ≤ h ^ (15 / 4 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
    rw [integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ (d + 1))]
    calc _ ≤ 1 * (A₂ * h ^ (15 / 4 : ℝ) * volume.real Q) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  have b2 : |∫ s in win h, κ s * R s| ≤ A₁ * h ^ (15 / 4 : ℝ) := by
    have h1 : |∫ s in win h, κ s * R s| ≤ ∫ s in win h, A₁ * h ^ (15 / 4 : ℝ) * κ s := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hκ.integrable.const_mul _).integrableOn ?_
      rw [ae_restrict_iff' (measurableSet_win h)]
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs0 hs
      have h2 := (hcell h hh hle s hs).2 hs0
      rw [norm_mul, Real.norm_of_nonneg (hκ.nonneg s), mul_comm, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (le_of_eq_of_le (congrArg abs ?_) h2) (hκ.nonneg s)
      simp only [R, M, e₀, g₀, P]
      ring
    refine h1.trans ((setIntegral_le_integral (hκ.integrable.const_mul _)
      (.of_forall fun s => mul_nonneg (by positivity) (hκ.nonneg s))).trans_eq ?_)
    rw [integral_const_mul, hκ.mass, mul_one]
  simp only [hosc]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, add_mul]
  exact (abs_sub _ _).trans (add_le_add b1 b2)

end NextOrder.Fourth

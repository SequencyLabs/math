module

public import NextOrder.OneTheorem.Fermi.TimeWindow
public import NextOrder.OneTheorem.Fermi.PacketSum
public import NextOrder.Fourth.Rods.FlowOfCut
public import NextOrder.Class.Frame
public import NextOrder.Dynamics.Polar

/-!
# The kernel `Dk` is bounded

Package C3, part 3.  `Dk_bound`: the integral over all packets that start at `y` is at most
`A h^{d/2}`, uniformly in `x`, in `y ∈ B_R` and in `V` in a bounded set.

* Where the energy is at least `c`, `Fk_decay` with `n = d+1` gives `O(h^{d/2} (1+|ξ|)^{-(d+1)})`.
* Where the energy is at most `c`, the momentum has the length `r ∈ [√W(y)/2, 2√W(y)]`.  The orbit
  is an orbit of `|p|² - W`, and `X^t(y,rζ) = expR W r y (tζ)`.  For fixed `r` the map `expR W r y`
  is anti-Lipschitz, so `∫ dζ ∫_a^b dt φ(X^t(y,rζ)) ≤ a^{1-d} r^{-d} ∫ φ` (`angle_le`); with
  `φ(z) = (1+|x-z|/√h)^{-(d+1)}` this is `O(h^{d/2})`.  The integral over `r` gives `O(h^{1/2})`,
  which compensates the factor `h^{-1/2}` in `Fk_decay`.

No smoothness in `y` is used, and no Jacobian is computed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {W : Pos d → ℝ}

namespace C3

/-! ## 1. Integrals of weights -/

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `∫ φ((z-x)/s) dz = s^d ∫ φ`. -/
theorem lintegral_scaled {φ : E → ℝ≥0∞} (hφ : Measurable φ) (x : E) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z, φ (s⁻¹ • (z - x)) ∂μ = ENNReal.ofReal (s ^ Module.finrank ℝ E) * ∫⁻ z, φ z ∂μ := by
  have h1 : ∫⁻ z, φ (s⁻¹ • (z - x)) ∂μ = ∫⁻ z, φ (s⁻¹ • z) ∂μ :=
    lintegral_sub_right_eq_self (fun z => φ (s⁻¹ • z)) x
  have h2 : ∫⁻ z, φ (s⁻¹ • z) ∂μ = ∫⁻ z, φ z ∂(Measure.map (s⁻¹ • ·) μ) :=
    (lintegral_map hφ (measurable_const_smul _)).symm
  rw [h1, h2, Measure.map_addHaar_smul μ (inv_ne_zero hs.ne'), lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [inv_pow, inv_inv, abs_of_pos (pow_pos hs _)]

/-- `∫ (1+|z|)^{-n} dz < ∞` for `n > d`. -/
theorem lintegral_weight_lt_top {n : ℕ} (hn : Module.finrank ℝ E < n) :
    ∫⁻ z : E, ENNReal.ofReal ((1 + ‖z‖) ^ n)⁻¹ ∂μ < ⊤ := by
  have h := finite_integral_one_add_norm (E := E) (μ := μ) (r := (n : ℝ)) (by exact_mod_cast hn)
  refine (lintegral_congr fun z => ?_).trans_lt h
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end Scale

/-- The weight `(1+|x-z|/s)^{-(d+1)}`. -/
noncomputable def wgt (d : ℕ) (x : Pos d) (s : ℝ) (z : Pos d) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖x - z‖ / s) ^ (d + 1))⁻¹

theorem measurable_wgt (x : Pos d) (s : ℝ) : Measurable (wgt d x s) := by
  unfold wgt; fun_prop

/-- `∫ (1+|z|)^{-(d+1)} dz`. -/
noncomputable def Psi (d : ℕ) : ℝ≥0∞ := ∫⁻ z : Pos d, ENNReal.ofReal ((1 + ‖z‖) ^ (d + 1))⁻¹

theorem Psi_lt_top (d : ℕ) : Psi d < ⊤ := lintegral_weight_lt_top volume (by simp)

theorem lintegral_wgt (x : Pos d) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z, wgt d x s z = ENNReal.ofReal (s ^ d) * Psi d := by
  have h := lintegral_scaled (volume : Measure (Pos d))
    (φ := fun z => ENNReal.ofReal ((1 + ‖z‖) ^ (d + 1))⁻¹) (by fun_prop) x hs
  rw [finrank_euclideanSpace_fin] at h
  rw [Psi, ← h]
  refine lintegral_congr fun z => ?_
  rw [wgt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), norm_sub_rev, div_eq_inv_mul]

/-- `∫ (1+|u|)^{-2} du`. -/
noncomputable def Psi1 : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal ((1 + ‖u‖) ^ 2)⁻¹

theorem Psi1_lt_top : Psi1 < ⊤ := lintegral_weight_lt_top volume (by simp)

theorem lintegral_wgt1 (r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ r : ℝ, ENNReal.ofReal ((1 + |r - r₀| / s) ^ 2)⁻¹ = ENNReal.ofReal s * Psi1 := by
  have h := lintegral_scaled (volume : Measure ℝ)
    (φ := fun z => ENNReal.ofReal ((1 + ‖z‖) ^ 2)⁻¹) (by fun_prop) r₀ hs
  rw [Module.finrank_self, pow_one] at h
  rw [Psi1, ← h]
  refine lintegral_congr fun z => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), Real.norm_eq_abs, div_eq_inv_mul]

/-! ## 2. The orbits that start at one point -/

theorem measurable_expR (hW : IsPotential W) (r : ℝ) (y : Pos d) : Measurable (expR W r y) := by
  have h1 : Measurable fun w : Pos d => ((‖w‖, (y, (r / ‖w‖) • w)) : ℝ × Phase d) := by fun_prop
  exact ((Dyn.isGlobalFlow hW).cont.measurable.comp h1).fst

/-- `expR` in polar coordinates. -/
theorem expR_smul (r : ℝ) (y ζ : Pos d) (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    expR W r y (t • ζ) = (flow W t (y, r • ζ)).1 := by
  have h1 : ‖t • ζ‖ = t := by rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  rw [expR, h1, smul_smul, div_mul_cancel₀ _ ht.ne']

theorem continuous_flow_pos (hW : IsPotential W) (y : Pos d) :
    Continuous fun u : ℝ × Pos d => (flow W u.1 (y, u.2)).1 :=
  continuous_fst.comp ((Dyn.isGlobalFlow hW).cont.comp (by fun_prop :
    Continuous fun u : ℝ × Pos d => ((u.1, (y, u.2)) : ℝ × Phase d)))

/-- The reversed orbit. -/
theorem flow_neg_pos (hW : IsPotential W) (t : ℝ) (y ξ : Pos d) :
    (flow W (-t) (y, -ξ)).1 = (flow W t (y, ξ)).1 := by
  have h := Dyn.flow_reversal hW t (y, ξ)
  have h2 := congrArg Prod.fst h
  exact h2

/-- **All directions and all times `t ∈ [a,b]`, for a fixed length `r` of the momentum.** -/
theorem angle_le (hd : 1 ≤ d) (hW : IsPotential W) {a b s r : ℝ} (ha : 0 < a) (hb : b < s)
    (hr : 0 < r) {y : Pos d} (hy : ∀ w ∈ Metric.ball (0 : Pos d) s,
      ∀ w' ∈ Metric.ball (0 : Pos d) s, r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖)
    {φ : Pos d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ζ : Sph d, (∫⁻ t in Icc a b, φ (flow W t (y, r • (ζ : Pos d))).1) ∂sphMeas d ≤
      ENNReal.ofReal (a ^ (d - 1))⁻¹ * (ENNReal.ofReal (r⁻¹ ^ d) * ∫⁻ z, φ z) := by
  have hm := measurable_expR hW r y
  set S : Set (Pos d) := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} with hS
  have hSm : MeasurableSet S := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have h1 : ∫⁻ w, S.indicator (fun w => φ (expR W r y w)) w ≤
      ENNReal.ofReal (r⁻¹ ^ d) * ∫⁻ z, φ z := by
    rw [lintegral_indicator hSm]
    have hsub : S ⊆ Metric.ball (0 : Pos d) s := fun w hw => by
      rw [mem_ball_zero_iff]; exact hw.2.trans_lt hb
    refine (lintegral_mono_set hsub).trans ?_
    have h2 := lintegral_mono' (Dyn.Seg.map_restrict_le hr hm measurableSet_ball hy) (le_refl φ)
    rwa [lintegral_map hφ hm, lintegral_smul_measure, smul_eq_mul] at h2
  have hF : Measurable (S.indicator fun w => φ (expR W r y w)) := (hφ.comp hm).indicator hSm
  rw [Dyn.lintegral_polar (by omega) hF] at h1
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ζ => ?_
  have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hIcc : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht => ha.trans_le ht.1
  refine le_trans ?_ (lintegral_mono_set hIcc)
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have ht0 : 0 < t := ha.trans_le ht.1
  have h1t : ‖t • (ζ : Pos d)‖ = t := by
    rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  have hmem : t • (ζ : Pos d) ∈ S := by rw [hS, mem_ofPred_eq, h1t]; exact ht
  rw [indicator_of_mem hmem, expR_smul r y _ hζ ht0, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left zero_le ?_
  rw [ENNReal.one_le_ofReal, inv_mul_eq_div, one_le_div (by positivity)]
  gcongr
  exact ht.1

/-- The packets with energy near `0`, orbits in the direction of positive times. -/
theorem forward_le (hd : 1 ≤ d) (hW : IsPotential W) {a b s r₁ r₂ : ℝ} (ha : 0 < a) (hb : b < s)
    (hr₁ : 0 < r₁) {y : Pos d} (hy : ∀ r, r₁ ≤ r → r ≤ r₂ → ∀ w ∈ Metric.ball (0 : Pos d) s,
      ∀ w' ∈ Metric.ball (0 : Pos d) s, r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖)
    {φ : Pos d → ℝ≥0∞} (hφ : Measurable φ) {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hG0 : ∀ r, r ∉ Icc r₁ r₂ → G r = 0) :
    ∫⁻ ξ : Pos d, G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 ≤
      ENNReal.ofReal (a ^ (d - 1))⁻¹ * (ENNReal.ofReal r₁⁻¹ * ∫⁻ z, φ z) * ∫⁻ r, G r := by
  have hc := continuous_flow_pos hW y
  have hm1 : Measurable fun u : Pos d × ℝ => φ (flow W u.2 (y, u.1)).1 :=
    hφ.comp (hc.measurable.comp measurable_swap)
  have hm2 : Measurable fun ξ : Pos d => ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 :=
    hm1.lintegral_prod_right'
  have hm3 : Measurable fun ξ : Pos d => G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 :=
    (hG.comp measurable_norm).mul hm2
  rw [Dyn.lintegral_polar (by omega) hm3]
  have hm4 : Measurable (Function.uncurry fun (ζ : Sph d) (r : ℝ) => ENNReal.ofReal (r ^ (d - 1)) *
      (G ‖r • (ζ : Pos d)‖ * ∫⁻ t in Icc a b, φ (flow W t (y, r • (ζ : Pos d))).1)) := by
    have h1 : Measurable fun u : Sph d × ℝ => u.2 • (u.1 : Pos d) := by fun_prop
    exact (by fun_prop : Measurable fun u : Sph d × ℝ => ENNReal.ofReal (u.2 ^ (d - 1))).mul
      (hm3.comp h1)
  rw [lintegral_lintegral_swap hm4.aemeasurable, ← lintegral_const_mul _ hG]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioi (0 : ℝ)) _)
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hn : ∀ ζ : Sph d, ‖r • (ζ : Pos d)‖ = r := fun ζ => by
    have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
    rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  simp only [hn]
  by_cases hr' : r ∈ Icc r₁ r₂
  swap
  · simp [hG0 r hr']
  have hm5 : Measurable fun ζ : Sph d => ∫⁻ t in Icc a b, φ (flow W t (y, r • (ζ : Pos d))).1 :=
    hm2.comp (by fun_prop)
  rw [lintegral_const_mul _ (hm5.const_mul _), lintegral_const_mul _ hm5]
  have h1 := angle_le hd hW ha hb hr0 (hy r hr'.1 hr'.2) hφ
  calc _ ≤ ENNReal.ofReal (r ^ (d - 1)) * (G r *
        (ENNReal.ofReal (a ^ (d - 1))⁻¹ * (ENNReal.ofReal (r⁻¹ ^ d) * ∫⁻ z, φ z))) := by gcongr
    _ = ENNReal.ofReal (a ^ (d - 1))⁻¹ *
        ((ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (r⁻¹ ^ d)) * ∫⁻ z, φ z) * G r := by ring
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : r ^ (d - 1) * r⁻¹ ^ d = r⁻¹ := by
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow,
          one_mul]
      rw [e]
      exact inv_anti₀ hr₁ hr'.1

/-- The packets with energy near `0`, both directions of time. -/
theorem window_le (hd : 1 ≤ d) (hW : IsPotential W) {a b s r₁ r₂ : ℝ} (ha : 0 < a) (hb : b < s)
    (hr₁ : 0 < r₁) {y : Pos d} (hy : ∀ r, r₁ ≤ r → r ≤ r₂ → ∀ w ∈ Metric.ball (0 : Pos d) s,
      ∀ w' ∈ Metric.ball (0 : Pos d) s, r * ‖w - w'‖ ≤ ‖expR W r y w - expR W r y w'‖)
    {φ : Pos d → ℝ≥0∞} (hφ : Measurable φ) {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hG0 : ∀ r, r ∉ Icc r₁ r₂ → G r = 0) :
    ∫⁻ ξ : Pos d, G ‖ξ‖ * ∫⁻ t in Win a b, φ (flow W (-t) (y, ξ)).1 ≤
      2 * (ENNReal.ofReal (a ^ (d - 1))⁻¹ * (ENNReal.ofReal r₁⁻¹ * ∫⁻ z, φ z) * ∫⁻ r, G r) := by
  have hc := continuous_flow_pos hW y
  have hm1 : Measurable fun u : Pos d × ℝ => φ (flow W u.2 (y, u.1)).1 :=
    hφ.comp (hc.measurable.comp measurable_swap)
  have hm2 : Measurable fun ξ : Pos d => ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 :=
    hm1.lintegral_prod_right'
  have hm3 : Measurable fun ξ : Pos d => G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 :=
    (hG.comp measurable_norm).mul hm2
  have key : ∀ ξ : Pos d, ∫⁻ t in Win a b, φ (flow W (-t) (y, ξ)).1 ≤
      (∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1) + ∫⁻ t in Icc a b, φ (flow W t (y, -ξ)).1 := by
    intro ξ
    have hsub : Win a b ⊆ (Icc (-b) (-a)) ∪ Icc a b := fun t ht => by
      rcases le_total 0 t with h0 | h0
      · right; have h1 := ht.1; have h2 := ht.2; rw [abs_of_nonneg h0] at h1 h2; exact ⟨h1, h2⟩
      · left; have h1 := ht.1; have h2 := ht.2; rw [abs_of_nonpos h0] at h1 h2
        exact ⟨by linarith, by linarith⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
    · have h1 : MeasurePreserving (fun t : ℝ => -t) volume volume :=
        Measure.measurePreserving_neg volume
      have h2 := h1.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t => φ (flow W t (y, ξ)).1) (Icc a b)
      rw [← h2]
      refine le_of_eq ?_
      congr 2
      ext t; simp only [mem_Icc, mem_preimage]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · refine lintegral_mono fun t => le_of_eq ?_
      have h1 := flow_neg_pos hW t y (-ξ)
      rw [neg_neg] at h1
      rw [h1]
  have h1 := forward_le hd hW ha hb hr₁ hy hφ hG hG0
  have h2 : ∫⁻ ξ : Pos d, G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, -ξ)).1 =
      ∫⁻ ξ : Pos d, G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 := by
    have h3 := lintegral_neg_eq_self (μ := (volume : Measure (Pos d)))
      fun ξ => G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1
    simpa only [norm_neg] using h3
  calc _ ≤ ∫⁻ ξ : Pos d, (G ‖ξ‖ * (∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1) +
        G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, -ξ)).1) := by
        refine lintegral_mono fun ξ => ?_
        rw [← mul_add]
        exact mul_le_mul_right (key ξ) _
    _ = 2 * ∫⁻ ξ : Pos d, G ‖ξ‖ * ∫⁻ t in Icc a b, φ (flow W t (y, ξ)).1 := by
        rw [lintegral_add_left hm3, h2, two_mul]
    _ ≤ _ := by gcongr

/-! ## 3. One packet -/

/-- The packets with energy at most `min (v₀/2) 1`: the length of the momentum. -/
theorem near_facts {V₁ v₀ : ℝ} (C₀ : Cut d V₁) (hW : Pots W 0 v₀ V₁) {y ξ : Pos d}
    (h : |C₀.m ξ - W y| ≤ min (v₀ / 2) 1) :
    ‖ξ‖ ≤ C₀.K ∧ C₀.m ξ = ‖ξ‖ ^ 2 ∧ ‖ξ‖ ∈ Icc (√(W y) / 2) (2 * √(W y)) ∧
      √v₀ * |‖ξ‖ - √(W y)| ≤ |C₀.m ξ - W y| := by
  have hv := hW.v₀_pos
  have hl := hW.lower y
  have hu := hW.upper y
  have hg := C₀.gap
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  have hK : ‖ξ‖ ≤ C₀.K := by
    by_contra h3
    have h4 := C₀.m_ge ξ (not_le.1 h3).le
    have h5 := (abs_le.1 h2).2
    linarith
  have hm := C₀.m_eq ξ hK
  have hsq : √(W y) ^ 2 = W y := Real.sq_sqrt (hv.trans_le hl).le
  have hs0 : 0 ≤ √(W y) := Real.sqrt_nonneg _
  have hn := norm_nonneg ξ
  rw [hm] at h1 ⊢
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  refine ⟨hK, rfl, ⟨(sq_le_sq₀ (by positivity) hn).1 ?_, (sq_le_sq₀ hn (by positivity)).1 ?_⟩, ?_⟩
  · rw [div_pow, hsq]; linarith
  · rw [mul_pow, hsq]; linarith
  · have h5 : ‖ξ‖ ^ 2 - W y = (‖ξ‖ - √(W y)) * (‖ξ‖ + √(W y)) := by linear_combination hsq
    have h6 : √v₀ ≤ √(W y) := Real.sqrt_le_sqrt hl
    rw [h5, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖ξ‖ + √(W y))]
    gcongr
    linarith

/-- The weight in the length of the momentum. -/
noncomputable def Gw (r₀ δ r : ℝ) : ℝ≥0∞ :=
  (Icc (r₀ / 2) (2 * r₀)).indicator (fun r => ENNReal.ofReal ((1 + |r - r₀| / δ) ^ 2)⁻¹) r

theorem measurable_Gw (r₀ δ : ℝ) : Measurable (Gw r₀ δ) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

theorem lintegral_Gw_le (r₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ r, Gw r₀ δ r ≤ ENNReal.ofReal δ * Psi1 := by
  rw [← lintegral_wgt1 r₀ hδ]
  exact lintegral_mono fun r => indicator_le_self _ _ r

/-- `∫_J (1+|x-q(-t)|/s)^{-(d+1)} dt` as an integral with values in `[0,∞]`. -/
theorem ofReal_window (x : Pos d) {s : ℝ} (hs : 0 < s) {q : ℝ → Pos d} (hq : Continuous q)
    (a b : ℝ) : ENNReal.ofReal (∫ t in Win a b, ((1 + ‖x - q (-t)‖ / s) ^ (d + 1))⁻¹) =
      ∫⁻ t in Win a b, wgt d x s (q (-t)) := by
  have hpos : ∀ t, 0 < 1 + ‖x - q (-t)‖ / s := fun t => by positivity
  have hc : Continuous fun t => ((1 + ‖x - q (-t)‖ / s) ^ (d + 1))⁻¹ := by
    refine Continuous.inv₀ ?_ fun t => (pow_pos (hpos t) _).ne'
    fun_prop
  exact ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_compact (isCompact_Win a b))
    (.of_forall fun t => inv_nonneg.2 (pow_pos (hpos t) _).le)

/-- `∫_J (1+|x-q(-t)|/s)^{-(d+1)} dt ≤ |J|`. -/
theorem window_le_volume (x : Pos d) {s : ℝ} (hs : 0 < s) (q : ℝ → Pos d) (a b : ℝ) :
    ∫ t in Win a b, ((1 + ‖x - q (-t)‖ / s) ^ (d + 1))⁻¹ ≤ volume.real (Win a b) := by
  have h1 : volume (Win a b) < ⊤ := (isCompact_Win a b).measure_lt_top
  have h2 := norm_setIntegral_le_of_norm_le_const (C := 1) h1
    (f := fun t => ((1 + ‖x - q (-t)‖ / s) ^ (d + 1))⁻¹) fun t _ => by
      rw [norm_inv, norm_pow]
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : 0 ≤ ‖x - q (-t)‖ / s := by positivity
      linarith
  rw [one_mul] at h2
  exact (le_abs_self _).trans h2

/-- **The bound for one packet**: the first term is for energies near `0`, the second one for the
other energies. -/
theorem Fk_enorm_le {V₁ v₀ : ℝ} (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) (hd : 1 ≤ d)
    (hW : Pots W 0 v₀ V₁) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {a b : ℝ}
    (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) (B : ℕ → ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ V, CbB 1 B V → ∀ h, 0 < h → h ≤ 1 → ∀ x y ξ : Pos d,
      ‖Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w x y ξ‖ₑ ≤
        ENNReal.ofReal (A * (√h)⁻¹) * (Gw √(W y) (√h / √v₀) ‖ξ‖ *
          ∫⁻ t in Win a b, wgt d x √h (flow W (-t) (y, ξ)).1) +
        ENNReal.ofReal (A * √h ^ d) * ENNReal.ofReal ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by
  obtain ⟨Bn, hb1, hb2, -⟩ := Ret.exists_bounds C₀ hW
  have hm : CbB 1 (fun n => max (Bn n) (B n)) C₀.m := hb1.mono fun n => le_max_left _ _
  have hW' : CbB 1 (fun n => max (Bn n) (B n)) W := hb2.mono fun n => le_max_left _ _
  have hP := hW.isPotential
  have hv := hW.v₀_pos
  have hsv : 0 < √v₀ := Real.sqrt_pos.2 hv
  obtain ⟨A, hA, key⟩ := Fk_decay (fun n => max (Bn n) (B n)) f₁ f₂ (d + 1) hw hwJ
  set c := min (v₀ / 2) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  set L := volume.real (Win a b) with hL
  have hL0 : 0 ≤ L := measureReal_nonneg
  refine ⟨max A (A * (c ^ (d + 1))⁻¹ * L), hA.trans (le_max_left _ _),
    fun V hV h hh hh1 x y ξ => ?_⟩
  have hV' : CbB 1 (fun n => max (Bn n) (B n)) V := hV.mono fun n => le_max_right _ _
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hhs : h ^ (-(1 / 2) : ℝ) = (√h)⁻¹ := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hh.le]
  rcases le_or_gt |C₀.m ξ - W y| c with hE | hE
  · -- energy near `0`
    obtain ⟨hK, hmξ, hmem, hlow⟩ := near_facts C₀ hW hE
    have hT := Fourth.Rods.traj_flow C₀ hP (z := (y, ξ)) fun z => by
      have h1 := (abs_le.1 (hE.trans (min_le_right _ _))).2
      have h2 := hW.upper z
      have h3 := C₀.gap
      rw [hmξ] at h1
      simp only [energyH]
      linarith
    have h1 := key C₀.m W V hm hW' hV' _ _ hT h hh hh1 x
    simp only [(Dyn.isGlobalFlow hP).zero] at h1
    refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have hq : Continuous fun t => (flow W t (y, ξ)).1 :=
      continuous_iff_continuousAt.2 fun t => (hT.hq t).continuousAt
    rw [ENNReal.ofReal_mul (by positivity), ofReal_window x hs hq a b, ← mul_assoc]
    gcongr
    rw [Gw, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hhs]
    have h2 : ((1 + ‖ξ‖) ^ (d + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))
    have h3 : ((1 + |C₀.m ξ - W y| / √h) ^ (d + 1))⁻¹ ≤
        ((1 + |‖ξ‖ - √(W y)| / (√h / √v₀)) ^ 2)⁻¹ := by
      have h4 : 0 ≤ |C₀.m ξ - W y| / √h := by positivity
      refine inv_anti₀ (by positivity) ?_
      calc (1 + |‖ξ‖ - √(W y)| / (√h / √v₀)) ^ 2 ≤ (1 + |C₀.m ξ - W y| / √h) ^ 2 := by
            have h5 : |‖ξ‖ - √(W y)| / (√h / √v₀) ≤ |C₀.m ξ - W y| / √h := by
              rw [div_div_eq_mul_div, mul_comm]
              gcongr
            gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    calc A * (√h)⁻¹ * ((1 + |C₀.m ξ - W y| / √h) ^ (d + 1))⁻¹ * ((1 + ‖ξ‖) ^ (d + 1))⁻¹
        ≤ A * (√h)⁻¹ * ((1 + |‖ξ‖ - √(W y)| / (√h / √v₀)) ^ 2)⁻¹ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr; exact le_max_left _ _
  · -- the other energies
    obtain ⟨q, p, hT, hq0, hp0⟩ := Op.exists_traj hm hW' (y, ξ)
    have h1 := key C₀.m W V hm hW' hV' q p hT h hh hh1 x
    simp only [hq0, hp0] at h1
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [hhs]
    have h2 : ((1 + |C₀.m ξ - W y| / √h) ^ (d + 1))⁻¹ ≤ (c ^ (d + 1))⁻¹ * √h ^ (d + 1) := by
      rw [← inv_pow c, ← mul_pow, ← inv_pow]
      gcongr
      rw [inv_mul_eq_div, ← inv_div c]
      refine inv_anti₀ (div_pos hc0 hs) ?_
      have h4 : c / √h ≤ |C₀.m ξ - W y| / √h := by gcongr
      linarith
    have h3 := window_le_volume x hs q a b
    calc _ ≤ A * (√h)⁻¹ * ((c ^ (d + 1))⁻¹ * √h ^ (d + 1)) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ * L := by
          gcongr
      _ = A * (c ^ (d + 1))⁻¹ * L * √h ^ d * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by
          rw [pow_succ (√h)]
          field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

end C3

open C3 in
/-- **The integral over all packets is bounded**: the momenta whose orbit is within `√h` of `x` at
some time of `J`, with an energy of size `√h`, have measure `O(h^{(d+1)/2})`, because `expR W r y`
is anti-Lipschitz.  The bound is uniform in `x`, in `y ∈ B_R`, and in `V` in a bounded set. -/
theorem Dk_bound (hd : 1 ≤ d) {V₁ v₀ : ℝ} (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) {W : Pos d → ℝ}
    (hW : Pots W 0 v₀ V₁) {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {a b : ℝ} (ha : 0 < a) (hb : b < s)
    (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) (B : ℕ → ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ V, CbB 1 B V → ∀ h, 0 < h → h ≤ 1 → ∀ x y, ‖y‖ ≤ R →
      ‖Dk h C₀.m (fun x => W x + h * V x) f₁ f₂ w x y‖ ≤ A := by
  obtain ⟨A, hA, key⟩ := Fk_enorm_le C₀ f₁ f₂ hd hW hw hwJ B
  have hv := hW.v₀_pos
  have hsv : 0 < √v₀ := Real.sqrt_pos.2 hv
  have hwc : HasCompactSupport w := HasCompactSupport.intro (isCompact_Win a b) fun t ht =>
    by_contra fun h => ht (hwJ t h)
  set M : ℝ≥0∞ := ENNReal.ofReal A * (2 * (ENNReal.ofReal (a ^ (d - 1))⁻¹ *
    (ENNReal.ofReal (√v₀ / 2)⁻¹ * Psi d) * (ENNReal.ofReal (√v₀)⁻¹ * Psi1))) +
      ENNReal.ofReal A * Psi d with hM
  have hMt : M ≠ ⊤ := by
    have h1 := (Psi_lt_top d).ne
    have h2 := Psi1_lt_top.ne
    finiteness
  have hpi := Real.pi_pos
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun V hV h hh hh1 x y hy => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hWy : √v₀ ≤ √(W y) := Real.sqrt_le_sqrt (hW.lower y)
  -- the integral over the packets
  have h1 : ∫⁻ ξ, ‖Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w x y ξ‖ₑ ≤
      ENNReal.ofReal (√h ^ d) * M := by
    have h2 := window_le hd hW.isPotential ha hb (r₁ := √(W y) / 2) (r₂ := 2 * √(W y))
      (half_pos (hsv.trans_le hWy)) (y := y) (fun r hr hr' => hL.anti y hy r hr hr')
      (measurable_wgt x √h) (measurable_Gw √(W y) (√h / √v₀))
      (fun r hr => indicator_of_notMem hr _)
    rw [lintegral_wgt x hs] at h2
    have h3 := lintegral_Gw_le √(W y) (div_pos hs hsv)
    refine (lintegral_mono fun ξ => key V hV h hh hh1 x y ξ).trans ?_
    rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hM, mul_add]
    refine add_le_add ?_ ?_
    · have e1 : ENNReal.ofReal (A * (√h)⁻¹) = ENNReal.ofReal A * ENNReal.ofReal (√h)⁻¹ :=
        ENNReal.ofReal_mul hA
      have e2 : ENNReal.ofReal (√h / √v₀) = ENNReal.ofReal √h * ENNReal.ofReal (√v₀)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hs.le]
      have e3 : ENNReal.ofReal (√h)⁻¹ * ENNReal.ofReal √h = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]
      calc _ ≤ ENNReal.ofReal (A * (√h)⁻¹) * (2 * (ENNReal.ofReal (a ^ (d - 1))⁻¹ *
            (ENNReal.ofReal (√v₀ / 2)⁻¹ * (ENNReal.ofReal (√h ^ d) * Psi d)) *
              (ENNReal.ofReal (√h / √v₀) * Psi1))) := by
            refine mul_le_mul_right (h2.trans ?_) _
            gcongr
        _ = ENNReal.ofReal (√h)⁻¹ * ENNReal.ofReal √h * (ENNReal.ofReal (√h ^ d) *
            (ENNReal.ofReal A * (2 * (ENNReal.ofReal (a ^ (d - 1))⁻¹ *
              (ENNReal.ofReal (√v₀ / 2)⁻¹ * Psi d) * (ENNReal.ofReal (√v₀)⁻¹ * Psi1))))) := by
            rw [e1, e2]; ring
        _ = _ := by rw [e3, one_mul]
    · refine le_of_eq ?_
      rw [ENNReal.ofReal_mul hA, Psi]
      ring
  -- the normalisation
  have h4 := (integral_Fk C₀.m (fun x => W x + h * V x) f₁ f₂ hw.continuous hwc hh x y).2
  have h5 : ‖∫ ξ, Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w x y ξ‖ ≤ √h ^ d * M.toReal := by
    have h6 := (eNorm_integral_le_lintegral_eNorm _).trans h1
    have h7 := ENNReal.toReal_mono (by finiteness) h6
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h7
  have h8 : h ^ (d / 2 : ℝ) = √h ^ d := by
    rw [← Real.rpow_natCast (√h), Ret.sqrt_rpow hh]
  rw [h4, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), h8, mul_comm (_ ^ _),
    mul_assoc] at h5
  have h9 := le_of_mul_le_mul_left h5 (pow_pos hs d)
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h9
  exact one_le_pow₀ (by linarith [Real.pi_gt_three])

end NextOrder.OneTheorem.Upper

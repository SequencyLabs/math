module

public import NextOrder.OneTheorem.Fermi.Dominate
public import NextOrder.OneTheorem.Stub.C1
public import NextOrder.OneTheorem.Stub.C2
public import NextOrder.Returns.Frame
public import NextOrder.Op.PointVec

/-!
# The kernel at positive distance (Lemma 8, pointwise)

Package C4, part 2.  By `integral_Fk`, `Dk = (2π)^{-(d+1)} h^{-d/2} ∫ Fk dξ`.  If there is a short
orbit from `y` to `x`, with the momentum `ξ₀` at `y`, the space of the momenta is cut into the two
half-spaces around `p₀ = σξ₀` and `-p₀`; in each of them `ξ = ±p₀ + √h η`, and dominated convergence
in `η` applies (`tendsto_half`; majorant: `C4.majorant_near`, limit: `arrival`).  The packets near
`-p₀` arrive at the time where `w` vanishes, so they do not contribute.  If there is no short orbit,
`Dk = O(√h)` (`C4.majorant_far`).

The limit `c(x,y)` is measurable, because it is the limit of continuous functions times
`e^{-iσTh/h}`, for `V = 0` and `h = 1/(n+1)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {W : Pos d → ℝ} {V₁ v₀ : ℝ}

namespace C4

/-! ### Dominated convergence in one half-space -/

theorem eventually_le_one : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ 1 :=
  mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)

theorem integrable_weight : Integrable fun η : Pos d => ((1 + ‖η‖) ^ (d + 1))⁻¹ := by
  have h1 := integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d : ℝ) + 1) (by simp)
  refine h1.congr (.of_forall fun u => ?_)
  simp only
  rw [Real.rpow_neg (by positivity)]
  norm_cast

/-- The substitution `ξ = p₀ + √h η`. -/
theorem integral_scale (F : Pos d → ℂ) (p₀ : Pos d) {δ : ℝ} (hδ : 0 < δ) :
    ∫ ξ, F ξ = ((δ ^ d : ℝ) : ℂ) * ∫ η, F (p₀ + δ • η) := by
  rw [Measure.integral_comp_smul volume (fun η => F (p₀ + η)) δ,
    integral_add_left_eq_self (fun ξ => F ξ) p₀, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **Dominated convergence near `p₀`.**  If `|F_h(ξ)| ≤ A(1+|ξ-p₀|/√h)^{-(d+1)}` in the
neighbourhood `S` of `p₀` and `F_h(p₀+√h η) - g(h)G(η) → 0` for every `η`, `|g| = 1`, then
`h^{-d/2} ∫_S F_h - g(h) ∫ G → 0`. -/
theorem tendsto_half {F : ℝ → Pos d → ℂ} (hF : ∀ h, 0 < h → AEStronglyMeasurable (F h) volume)
    {p₀ : Pos d} {S : Set (Pos d)} (hS : MeasurableSet S) (hSp : S ∈ 𝓝 p₀) {A : ℝ}
    (hA : ∀ h, 0 < h → h ≤ 1 → ∀ ξ ∈ S,
      ‖F h ξ‖ ≤ A * ((1 + ‖ξ - p₀‖ / √h) ^ (d + 1))⁻¹)
    {g : ℝ → ℂ} (hg : ∀ h, ‖g h‖ = 1) {G : Pos d → ℂ}
    (hG : ∀ η, Tendsto (fun h : ℝ => F h (p₀ + √h • η) - G η * g h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ((√h ^ d : ℝ) : ℂ)⁻¹ * (∫ ξ in S, F h ξ) - (∫ η, G η) * g h)
      (𝓝[>] 0) (𝓝 0) := by
  have hgg : ∀ h, g h * conj (g h) = 1 := fun h => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg h]; norm_num
  let L : ℝ → Pos d → ℂ := fun h η => S.indicator (F h) (p₀ + √h • η) * conj (g h)
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hLm : ∀ h, 0 < h → AEStronglyMeasurable (L h) volume := fun h hh => by
    have hs : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
    have h1 := (hF h hh).indicator hS
    have h3 : QuasiMeasurePreserving (fun η : Pos d => √h • η) volume volume :=
      ⟨(measurable_const_smul (√h)).aemeasurable, by
        rw [Measure.map_addHaar_smul volume hs]; exact Measure.smul_absolutelyContinuous⟩
    have h2 : QuasiMeasurePreserving (fun η : Pos d => p₀ + √h • η) volume volume :=
      (measurePreserving_add_left volume p₀).quasiMeasurePreserving.comp h3
    exact (h1.comp_quasiMeasurePreserving h2).mul_const _
  have hLb : ∀ h, 0 < h → h ≤ 1 → ∀ η, ‖L h η‖ ≤ |A| * ((1 + ‖η‖) ^ (d + 1))⁻¹ := by
    intro h hh h1 η
    have hs : 0 < √h := Real.sqrt_pos.2 hh
    simp only [L]
    rw [norm_mul, RCLike.norm_conj, hg h, mul_one]
    by_cases hm : p₀ + √h • η ∈ S
    · rw [indicator_of_mem hm]
      have h2 := hA h hh h1 _ hm
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le,
        mul_div_cancel_left₀ _ hs.ne'] at h2
      exact h2.trans (by gcongr; exact le_abs_self A)
    · rw [indicator_of_notMem hm, norm_zero]; positivity
  have hlim : ∀ η, Tendsto (fun h => L h η) (𝓝[>] 0) (𝓝 (G η)) := fun η => by
    have h1 : Tendsto (fun h : ℝ => p₀ + √h • η) (𝓝[>] 0) (𝓝 p₀) := by
      have : Continuous fun h : ℝ => p₀ + √h • η := by fun_prop
      have := this.tendsto 0
      simp only [Real.sqrt_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun h : ℝ => (F h (p₀ + √h • η) - G η * g h) * conj (g h))
        (𝓝[>] 0) (𝓝 0) := by
      refine (hG η).zero_mul_isBoundedUnder_le ⟨1, ?_⟩
      simp only [Filter.eventually_map, Function.comp, RCLike.norm_conj, hg]
      exact .of_forall fun _ => le_rfl
    have h3 := h2.add_const (G η)
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [h1.eventually hSp] with h hm
    simp only [L, indicator_of_mem hm]
    linear_combination (-G η) * hgg h
  have key : Tendsto (fun h => ∫ η, L h η) (𝓝[>] 0) (𝓝 (∫ η, G η)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η => |A| * ((1 + ‖η‖) ^ (d + 1))⁻¹) ?_ ?_ (integrable_weight.const_mul _)
      (.of_forall hlim)
    · filter_upwards [self_mem_nhdsWithin] with h hh using hLm h hh
    · filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
      exact .of_forall (hLb h hh h1)
  have h4 : Tendsto (fun h => ((∫ η, L h η) - ∫ η, G η) * g h) (𝓝[>] 0) (𝓝 0) := by
    have h5 := key.sub_const (∫ η, G η)
    rw [sub_self] at h5
    refine h5.zero_mul_isBoundedUnder_le ⟨1, ?_⟩
    simp only [Filter.eventually_map, Function.comp, hg]
    exact .of_forall fun _ => le_rfl
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h6 : ((√h ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hs d).ne'
  have h7 : ∫ η, L h η = (∫ η, S.indicator (F h) (p₀ + √h • η)) * conj (g h) :=
    integral_mul_const _ _
  rw [← integral_indicator hS, integral_scale (S.indicator (F h)) p₀ hs,
    inv_mul_cancel_left₀ h6, h7, sub_mul,
    mul_assoc, mul_comm (conj (g h)), hgg, mul_one]

/-! ### The orbit in the two directions -/

theorem dirz_eq (W : Pos d → ℝ) (y w : Pos d) : dirz W y w = (y, dirp W y w) := rfl

theorem norm_unit {w : Pos d} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- The momentum `ε ξ₀`, `ε = ±1`, as a multiple of a unit vector. -/
theorem smul_dirp (W : Pos d → ℝ) (y w : Pos d) (ε : ℝ) :
    ε • dirp W y w = √(W y) • (ε • (‖w‖⁻¹ • w)) := by
  rw [dirp, smul_smul, smul_smul, smul_smul]; congr 1; ring

theorem abs_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : |ε| = 1 := by
  rcases hε with rfl | rfl <;> simp

theorem sign_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

/-- The positions on the orbit with the initial momentum `ε ξ₀`. -/
theorem flow_sign (hW : IsPotential W) (y : Pos d) {w : Pos d} (hw : w ≠ 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
    (flow W t (y, ε • dirp W y w)).1 = Dyn.expMap W y ((t * ε) • (‖w‖⁻¹ • w)) := by
  have h1 : ‖ε • (‖w‖⁻¹ • w)‖ = 1 := by
    rw [norm_smul, norm_unit hw, Real.norm_eq_abs, abs_sign hε, mul_one]
  rw [smul_dirp, flow_eq_expR hW y h1, expR_sqrt, smul_smul t]

/-- The orbit with the initial momentum `ε ξ₀` arrives at the time `ε|w|`. -/
theorem flow_arrives (hW : IsPotential W) (y : Pos d) {w : Pos d} (hw : w ≠ 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    (flow W (ε * ‖w‖) (y, ε • dirp W y w)).1 = Dyn.expMap W y w := by
  rw [flow_sign hW y hw hε, mul_right_comm, sign_mul_self hε, one_mul, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]

/-- It arrives at no other time in `(-s,s)`. -/
theorem arrives_once (hW : IsPotential W) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {y w : Pos d} (hy : ‖y‖ ≤ R) (hw : w ≠ 0) (hws : ‖w‖ < s) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : |t| < s)
    (h : (flow W t (y, ε • dirp W y w)).1 = Dyn.expMap W y w) : t = ε * ‖w‖ := by
  rw [flow_sign hW y hw hε] at h
  have h1 := hL.inv y hy ((t * ε) • (‖w‖⁻¹ • w)) (mem_ball_zero_iff.2 (by
    rw [norm_smul, norm_unit hw, mul_one, Real.norm_eq_abs, abs_mul, abs_sign hε, mul_one]
    exact ht))
  rw [h, hL.inv y hy w (mem_ball_zero_iff.2 hws)] at h1
  have h2 : (‖w‖ - t * ε) • (‖w‖⁻¹ • w) = 0 := by
    rw [sub_smul, ← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul, sub_self]
  have h3 : ‖w‖ - t * ε = 0 := by
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · have := norm_unit hw
      rw [h3, norm_zero] at this
      exact absurd this (by norm_num)
  have h4 := sign_mul_self hε
  linear_combination -ε * h3 - t * h4

theorem mem_shell (hW : IsPotential W) (y : Pos d) {w : Pos d} (hw : w ≠ 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : ((y, ε • dirp W y w) : Phase d) ∈ shell W := by
  change ‖ε • dirp W y w‖ ^ 2 = W y
  rw [norm_smul, Real.norm_eq_abs, abs_sign hε, one_mul, norm_dirp y hw,
    Real.sq_sqrt (hW.pos y).le]

/-- Integrals along the orbit with the initial momentum `ε ξ₀`, up to the time `εT`. -/
theorem orbInt_sign (hW : IsPotential W) (V : Pos d → ℝ) (y w : Pos d) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (T : ℝ) :
    orbInt W V (y, ε • dirp W y w) (ε * T) = ε * orbInt W V (dirz W y w) T := by
  rcases hε with rfl | rfl
  · simp only [one_smul, one_mul, dirz_eq]
  · have h1 : ∀ s : ℝ, V (flow W s (y, -dirp W y w)).1 =
        (fun s => V (flow W s (y, dirp W y w)).1) (-s) := fun s => by
      have := flow_neg_fst hW y (dirp W y w) (-s)
      rw [neg_neg] at this
      simp only [this]
    simp only [neg_smul, one_smul, neg_mul, one_mul, dirz_eq, orbInt]
    simp only [h1]
    rw [intervalIntegral.integral_comp_neg (fun s => V (flow W s (y, dirp W y w)).1), neg_neg,
      neg_zero, intervalIntegral.integral_symm]

/-- On the energy surface the action is `∫ 2W dt`. -/
theorem act_eq (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W) (T : ℝ) :
    act W T z = orbInt W (fun x => 2 * W x) z T := by
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : ‖(flow W s z).2‖ ^ 2 = W (flow W s z).1 := (Dyn.flow_mem_shell hW s z).2 hz
  simp only [h1]

/-- The phase of `arrival` for the packet that arrives at the time `ε|lg y x|`. -/
theorem phase_eq (hW : IsPotential W) (V : Pos d → ℝ) {lg : Pos d → Pos d → Pos d}
    {x y v : Pos d} (hv : lg y x = v) (hne : v ≠ 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ℝ) :
    orbInt W (fun x => 2 * W x) (y, ε • dirp W y v) (ε * ‖v‖) / h +
      orbInt W V (y, ε • dirp W y v) (ε * ‖v‖) = ε * (Th W lg y x / h + Iv W V lg y x) := by
  subst hv
  have h1 : dirz W y (lg y x) ∈ shell W := by
    have := mem_shell hW y hne (ε := 1) (.inl rfl)
    rwa [one_smul] at this
  rw [orbInt_sign hW _ y _ hε, orbInt_sign hW _ y _ hε, Th, Iv, act_eq hW h1]
  ring

/-! ### The limit for one pair of points -/

theorem hasCompactSupport_window {w : ℝ → ℂ} {a b : ℝ}
    (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) : HasCompactSupport w :=
  HasCompactSupport.intro (isCompact_window a b) fun t ht => by
    by_contra hcon
    exact ht (hwJ t hcon)

theorem sqrt_pow_eq {h : ℝ} (hh : 0 < h) (d : ℕ) : √h ^ d = h ^ (d / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]; congr 1; ring

/-- `Dk = (2π)^{-(d+1)} h^{-d/2} ∫ Fk`. -/
theorem Dk_eq (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {h : ℝ} (hh : 0 < h) (x y : Pos d) :
    Dk h m U f₁ f₂ w x y = (((2 * Real.pi) ^ (d + 1) : ℝ) : ℂ)⁻¹ *
      (((√h ^ d : ℝ) : ℂ)⁻¹ * ∫ ξ, Fk h m U f₁ f₂ w x y ξ) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 : ((√h ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hs d).ne'
  have h2 : (((2 * Real.pi) ^ (d + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos Real.two_pi_pos (d + 1)).ne'
  rw [(integral_Fk m U f₁ f₂ hw hwc hh x y).2, ← sqrt_pow_eq hh, Complex.ofReal_mul]
  field_simp

/-- **The limit at one pair of points.**  The number `c` does not depend on `V`. -/
theorem limit_point (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) (hW : Pots W 0 v₀ V₁) {R s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : b < s)
    (hwJ : ∀ t, w t ≠ 0 → a ≤ -(σ * t) ∧ -(σ * t) ≤ b) {x y : Pos d} (hy : ‖y‖ ≤ R)
    (hne : x ≠ y) : ∃ c : ℂ, (lg y x = 0 → c = 0) ∧ ∀ V, Pots W V v₀ V₁ →
      Tendsto (fun h : ℝ => Dk h C₀.m (fun z => W z + h * V z) f₁ f₂ w x y -
        c * cexp (I * ((σ * (Th W lg y x / h + Iv W V lg y x) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hP := hW.isPotential
  have hwJ' : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b := fun t ht => window_abs hσ ha (hwJ t ht)
  have hwc := hasCompactSupport_window hwJ'
  by_cases hlg : lg y x = 0
  · -- no short orbit
    refine ⟨0, fun _ => rfl, fun V hV => ?_⟩
    obtain ⟨A, hA, hF⟩ := majorant_far C₀ f₁ f₂ hW hL hw hb hwJ' hy hne hlg hV
    simp only [zero_mul, sub_zero]
    set B : ℝ := ‖(((2 * Real.pi) ^ (d + 1) : ℝ) : ℂ)⁻¹‖ *
      (A * ∫ η : Pos d, ((1 + ‖η‖) ^ (d + 1))⁻¹) with hB
    have h0 : Tendsto (fun h : ℝ => B * √h) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => B * √h := by fun_prop
      have := this.tendsto 0
      simp only [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
    have hh : 0 < h := hh
    have hs : 0 < √h := Real.sqrt_pos.2 hh
    rw [Dk_eq _ _ f₁ f₂ hw.continuous hwc hh, norm_mul, norm_mul,
      norm_inv ((√h ^ d : ℝ) : ℂ), Complex.norm_real (√h ^ d), Real.norm_of_nonneg (by positivity),
      hB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 : ‖∫ ξ, Fk h C₀.m (fun z => W z + h * V z) f₁ f₂ w x y ξ‖ ≤
        A * √h ^ (d + 1) * ∫ η : Pos d, ((1 + ‖η‖) ^ (d + 1))⁻¹ := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (integrable_weight.const_mul _)
        (.of_forall (hF h hh h1))
    calc _ ≤ (√h ^ d)⁻¹ * (A * √h ^ (d + 1) * ∫ η : Pos d, ((1 + ‖η‖) ^ (d + 1))⁻¹) := by
          gcongr
      _ = _ := by rw [pow_succ]; field_simp
  · -- one short orbit
    obtain ⟨-, hs1, he, -⟩ := hL.spec hlg
    generalize hv : lg y x = v at hlg hs1 he
    have hT : 0 < ‖v‖ := norm_pos_iff.2 hlg
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = σ • dirp W y v := ⟨_, rfl⟩
    have hσ' : -σ = 1 ∨ -σ = -1 := by
      rcases hσ with rfl | rfl <;> simp
    have hp₀' : -p₀ = (-σ) • dirp W y v := by rw [hp₀, neg_smul]
    have hz := mem_shell hP y hlg hσ
    have hz' := mem_shell hP y hlg hσ'
    rw [← hp₀] at hz
    rw [← hp₀'] at hz'
    obtain ⟨G, hG⟩ := arrival C₀ f₁ f₂ hW hz (σ * ‖v‖)
    obtain ⟨G', hG'⟩ := arrival C₀ f₁ f₂ hW hz' (-σ * ‖v‖)
    refine ⟨(((2 * Real.pi) ^ (d + 1) : ℝ) : ℂ)⁻¹ * ∫ η, w (-(σ * ‖v‖)) * G η,
      fun h => absurd h hlg, fun V hV => ?_⟩
    -- a time `b' ∈ (0,s)` with `w = 0` for `|t| ≥ b'`
    obtain ⟨b', hb1, hb2⟩ := exists_between (max_lt hL.pos hb)
    have hb0 : 0 < b' := (le_max_left _ _).trans_lt hb1
    have hwb : ∀ t, b' ≤ |t| → w t = 0 := fun t ht => by
      by_contra hcon
      linarith [(hwJ' t hcon).2, (le_max_right (0 : ℝ) b).trans_lt hb1]
    have hx1 : (flow W (σ * ‖v‖) (y, p₀)).1 = x := by
      rw [hp₀, flow_arrives hP y hlg hσ, he]
    have hx2 : (flow W (-σ * ‖v‖) (y, -p₀)).1 = x := by
      rw [hp₀', flow_arrives hP y hlg hσ', he]
    have hl1 := hG b' w hb0 (fun t ht htx => arrives_once hP hL hy hlg hs1 hσ
      (ht.trans_lt hb2) (by rw [← hp₀]; exact htx.trans (hx1.trans he.symm))) hw hwb V hV
    have hl2 := hG' b' w hb0 (fun t ht htx => arrives_once hP hL hy hlg hs1 hσ'
      (ht.trans_lt hb2) (by rw [← hp₀']; exact htx.trans (hx2.trans he.symm))) hw hwb V hV
    have hph := phase_eq hP V hv hlg hσ
    rw [← hp₀] at hph
    simp only [hx1, hph] at hl1
    simp only [hx2] at hl2
    have hw0 : w (-(-σ * ‖v‖)) = 0 := by
      by_contra hcon
      have h1 := (hwJ _ hcon).1
      have h2 := sign_mul_self hσ
      have h3 : -(σ * -(-σ * ‖v‖)) = -(σ * σ) * ‖v‖ := by ring
      rw [h3, h2] at h1
      linarith
    simp only [hw0, zero_mul, sub_zero] at hl2
    -- the two half-spaces
    set S : Set (Pos d) := {ξ | 0 ≤ ⟪ξ, p₀⟫_ℝ} with hS
    have hSm : MeasurableSet S :=
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hp0 : p₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, hp₀, norm_smul, Real.norm_eq_abs, abs_sign hσ, one_mul,
        norm_dirp y hlg]
      exact (Real.sqrt_pos.2 (hP.pos y)).ne'
    have hpp : 0 < ⟪p₀, p₀⟫_ℝ := real_inner_self_pos.2 hp0
    have hS1 : S ∈ 𝓝 p₀ := by
      have h1 : IsOpen {ξ : Pos d | 0 < ⟪ξ, p₀⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      filter_upwards [h1.mem_nhds hpp] with ξ hξ using le_of_lt hξ
    have hS2 : Sᶜ ∈ 𝓝 (-p₀) := by
      have h1 : ⟪-p₀, p₀⟫_ℝ < 0 := by rw [inner_neg_left]; linarith
      have h2 : IsOpen {ξ : Pos d | ⟪ξ, p₀⟫_ℝ < 0} :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      filter_upwards [h2.mem_nhds h1] with ξ hξ using not_le.2 hξ
    -- the majorants
    obtain ⟨A, hA, hF⟩ := majorant_near C₀ f₁ f₂ hW hL hw hb hwJ' hy hlg hs1 hV
    rw [he] at hF
    have hdpm : ∀ ξ, dpm (dirp W y v) ξ = min ‖ξ - p₀‖ ‖ξ - -p₀‖ := fun ξ => by
      rw [dpm, hp₀, sub_neg_eq_add]
      rcases hσ with h | h
      · rw [h, one_smul]
      · rw [h, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
    have hd1 : ∀ ξ ∈ S, dpm (dirp W y v) ξ = ‖ξ - p₀‖ := fun ξ hξ => by
      rw [hdpm]
      refine min_eq_left (le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real]
      have : 0 ≤ ⟪ξ, p₀⟫_ℝ := hξ
      linarith
    have hd2 : ∀ ξ ∈ Sᶜ, dpm (dirp W y v) ξ = ‖ξ - -p₀‖ := fun ξ hξ => by
      rw [hdpm]
      refine min_eq_right (le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real]
      have : ⟪ξ, p₀⟫_ℝ < 0 := not_le.1 hξ
      linarith
    set F : ℝ → Pos d → ℂ := fun h ξ =>
      Fk h C₀.m (fun z => W z + h * V z) f₁ f₂ w x y ξ with hFdef
    have hFi : ∀ h, 0 < h → Integrable (F h) := fun h hh =>
      (integral_Fk _ _ f₁ f₂ hw.continuous hwc hh x y).1
    have hF1 : ∀ h, 0 < h → h ≤ 1 → ∀ ξ ∈ S,
        ‖F h ξ‖ ≤ A * ((1 + ‖ξ - p₀‖ / √h) ^ (d + 1))⁻¹ := fun h hh h1 ξ hξ => by
      rw [← hd1 ξ hξ]; exact hF h hh h1 ξ
    have hF2 : ∀ h, 0 < h → h ≤ 1 → ∀ ξ ∈ Sᶜ,
        ‖F h ξ‖ ≤ A * ((1 + ‖ξ - -p₀‖ / √h) ^ (d + 1))⁻¹ := fun h hh h1 ξ hξ => by
      rw [← hd2 ξ hξ]; exact hF h hh h1 ξ
    have hl2' : ∀ η : Pos d, Tendsto (fun h : ℝ => F h (-p₀ + √h • η) - 0 * 1)
        (𝓝[>] 0) (𝓝 0) := fun η => by
      simp only [zero_mul, sub_zero]; exact hl2 η
    set g : ℝ → ℂ := fun h => cexp (I * ((σ * (Th W lg y x / h + Iv W V lg y x) : ℝ) : ℂ))
      with hgdef
    have hg : ∀ h : ℝ, ‖g h‖ = 1 := fun h => by
      rw [hgdef]; simp only; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have k1 := tendsto_half (F := F) (fun h hh => (hFi h hh).aestronglyMeasurable) hSm hS1
      hF1 hg (G := fun η => w (-(σ * ‖v‖)) * G η) hl1
    have k2 := tendsto_half (F := F) (fun h hh => (hFi h hh).aestronglyMeasurable) hSm.compl hS2
      hF2 (g := fun _ => 1) (fun _ => norm_one) (G := fun _ => 0) hl2'
    have k3 := (k1.add k2).const_mul ((((2 * Real.pi) ^ (d + 1) : ℝ) : ℂ)⁻¹)
    simp only [integral_zero, zero_mul, sub_zero, add_zero, mul_zero] at k3
    refine k3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Dk_eq _ _ f₁ f₂ hw.continuous hwc hh]
    change _ = _ * (_ * ∫ ξ, F h ξ) - _ * g h
    rw [← integral_add_compl hSm (hFi h hh)]
    ring

/-! ### Measurability -/

theorem continuous_Dk (h : ℝ) (m U : Pos d → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ}
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    Continuous fun a : Pos d × Pos d => Dk h m U f₁ f₂ w a.1 a.2 := by
  have h1 : Continuous fun a : Pos d × Pos d => pt h a.1 f₁ :=
    (Op.Point.continuous_pt h f₁).comp continuous_fst
  have h2 : Continuous fun a : Pos d × Pos d => pt h a.2 f₂ :=
    (Op.Point.continuous_pt h f₂).comp continuous_snd
  simp only [Dk, Ret.integral_mul_inner (Op.continuous_Ug h m U) hw hwc]
  exact continuous_const.mul (continuous_const.mul
    (h1.inner ((ContinuousLinearMap.continuous _).comp h2)))

theorem measurable_flip {f : Pos d → Pos d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : Pos d × Pos d => f q.2 q.1 := hf.comp measurable_swap

end C4

open C4 in
/-- **Lemma 8 for one arrival.** Let `w` be supported in `{a ≤ -σt ≤ b}`, `σ = ±1`, `0 < a`, `b <
s`.  For `x ≠ y` in the closed ball `B_R`, as `h → 0`, `Dk(x,y) = c(x,y) e^{iσ(Th/h + Iv)} + o(1)`,
where `Th` is the action of the orbit from `y` to `x` and `Iv` the integral of `V` over it.  The
bounded measurable function `c` does not depend on `V`. -/
theorem Dk_limit (hd : 1 ≤ d) {V₁ v₀ : ℝ} (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) {W : Pos d → ℝ}
    (hW : Pots W 0 v₀ V₁) {R s : ℝ} {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : b < s)
    (hwJ : ∀ t, w t ≠ 0 → a ≤ -(σ * t) ∧ -(σ * t) ≤ b) :
    ∃ c : Pos d → Pos d → ℂ, Measurable (Function.uncurry c) ∧ (∃ A, ∀ x y, ‖c x y‖ ≤ A) ∧
      (∀ x y, lg y x = 0 → c x y = 0) ∧
      ∀ V, Pots W V v₀ V₁ → ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y →
        Tendsto (fun h : ℝ => Dk h C₀.m (fun z => W z + h * V z) f₁ f₂ w x y -
          c x y * cexp (I * ((σ * (Th W lg y x / h + Iv W V lg y x) : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 0) := by
  classical
  have hP := hW.isPotential
  have hwJ' : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b := fun t ht => window_abs hσ ha (hwJ t ht)
  have hwc := hasCompactSupport_window hwJ'
  set S : Set (Pos d × Pos d) := {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R ∧ q.1 ≠ q.2} with hS
  have hSm : MeasurableSet S := by
    have h1 : IsClosed {q : Pos d × Pos d | ‖q.1‖ ≤ R} :=
      isClosed_le continuous_fst.norm continuous_const
    have h2 : IsClosed {q : Pos d × Pos d | ‖q.2‖ ≤ R} :=
      isClosed_le continuous_snd.norm continuous_const
    have h3 : IsOpen {q : Pos d × Pos d | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    exact h1.measurableSet.inter (h2.measurableSet.inter h3.measurableSet)
  have hex : ∀ q : Pos d × Pos d, ∃ c : ℂ, (q ∉ S → c = 0) ∧ (lg q.2 q.1 = 0 → c = 0) ∧
      (q ∈ S → ∀ V, Pots W V v₀ V₁ →
        Tendsto (fun h : ℝ => Dk h C₀.m (fun z => W z + h * V z) f₁ f₂ w q.1 q.2 -
          c * cexp (I * ((σ * (Th W lg q.2 q.1 / h + Iv W V lg q.2 q.1) : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 0)) := fun q => by
    by_cases hq : q ∈ S
    · obtain ⟨c, h1, h2⟩ := limit_point C₀ f₁ f₂ hW hL hw hσ ha hb hwJ hq.2.1 hq.2.2
      exact ⟨c, fun h => absurd hq h, h1, fun _ => h2⟩
    · exact ⟨0, fun _ => rfl, fun _ => rfl, fun h => absurd h hq⟩
  choose c hc0 hcl hclim using hex
  -- the approximation of `c` for `V = 0`
  let D : ℝ → Pos d × Pos d → ℂ := fun h q =>
    Dk h C₀.m (fun z => W z + h * (0 : Pos d → ℝ) z) f₁ f₂ w q.1 q.2 *
      cexp (-(I * ((σ * (Th W lg q.2 q.1 / h) : ℝ) : ℂ)))
  have hIv : ∀ q : Pos d × Pos d, Iv W (0 : Pos d → ℝ) lg q.2 q.1 = 0 := fun q => by
    simp [Iv, orbInt]
  have hn : ∀ r : ℝ, ‖cexp (-(I * (r : ℂ)))‖ = 1 := fun r => by
    rw [show -(I * (r : ℂ)) = ((-r : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hD : ∀ q ∈ S, Tendsto (fun h => D h q) (𝓝[>] 0) (𝓝 (c q)) := fun q hq => by
    have h1 := hclim q hq 0 hW
    simp only [hIv, add_zero] at h1
    have h2 : Tendsto (fun h : ℝ =>
        (Dk h C₀.m (fun z => W z + h * (0 : Pos d → ℝ) z) f₁ f₂ w q.1 q.2 -
          c q * cexp (I * ((σ * (Th W lg q.2 q.1 / h) : ℝ) : ℂ))) *
        cexp (-(I * ((σ * (Th W lg q.2 q.1 / h) : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
      refine h1.zero_mul_isBoundedUnder_le ⟨1, ?_⟩
      simp only [Filter.eventually_map, Function.comp, hn]
      exact .of_forall fun _ => le_rfl
    have h3 := h2.add_const (c q)
    rw [zero_add] at h3
    refine h3.congr fun h => ?_
    have h4 : cexp (I * ((σ * (Th W lg q.2 q.1 / h) : ℝ) : ℂ)) *
        cexp (-(I * ((σ * (Th W lg q.2 q.1 / h) : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [D]
    linear_combination (-c q) * h4
  have hDm : ∀ h, Measurable (D h) := fun h => by
    have h1 : Measurable fun q : Pos d × Pos d => Th W lg q.2 q.1 :=
      measurable_flip (hL.measurable hP).1
    have h2 : Continuous fun q : Pos d × Pos d =>
        Dk h C₀.m (fun z => W z + h * (0 : Pos d → ℝ) z) f₁ f₂ w q.1 q.2 :=
      continuous_Dk h _ _ f₁ f₂ hw.continuous hwc
    have h3 : Continuous fun r : ℝ => cexp (-(I * ((σ * (r / h) : ℝ) : ℂ))) := by fun_prop
    exact h2.measurable.mul (h3.measurable.comp h1)
  obtain ⟨Bn, -, -, hB0⟩ := Ret.exists_bounds C₀ hW
  obtain ⟨A, hA, hbd⟩ := Dk_bound hd C₀ f₁ f₂ hW hL hw ha hb hwJ' Bn
  refine ⟨fun x y => c (x, y), ?_, ⟨A, fun x y => ?_⟩, fun x y h => hcl (x, y) h,
    fun V hV x y hx hy hne => hclim (x, y) ⟨hx, hy, hne⟩ V hV⟩
  · have hu : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    change Measurable c
    refine measurable_of_tendsto_metrizable
      (f := fun n : ℕ => S.indicator (D (1 / ((n : ℝ) + 1))))
      (fun n => (hDm _).indicator hSm) (tendsto_pi_nhds.2 fun q => ?_)
    by_cases hq : q ∈ S
    · simp only [indicator_of_mem hq]
      exact (hD q hq).comp hu
    · simp only [indicator_of_notMem hq, hc0 q hq]
      exact tendsto_const_nhds
  · by_cases hq : (x, y) ∈ S
    · refine le_of_tendsto (hD _ hq).norm ?_
      filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
      simp only [D]
      rw [norm_mul, hn, mul_one]
      exact hbd 0 hB0 h hh h1 x y hq.2.1
    · simp only [hc0 _ hq, norm_zero]; exact hA

end NextOrder.OneTheorem.Upper

module

public import NextOrder.Defs
public import NextOrder.Stub.C1
public import NextOrder.Sphere.Constants

/-!
# Taylor expansions of the Thomas–Fermi functions (node A15 of ASSEMBLY)

* `Asm.tf_expansion` (A15.1): for a smooth periodic `V` and `W = potential ρ`,
  `∫_Q (W+hV)ρ - ∫_Q eTF(W+hV) = B(ρ) - (h²/2) ∫_Q n₀V² + O(h³)`;
* `Asm.bulkR_le_expansion` (A15.2): `B(r) ≤ B(ρ) + ∫_Q W(r-ρ) + A ∫_Q (r-ρ)²` for the continuous
  functions `r` that are uniformly close to `ρ`;
* `Asm.bulkR_mult`, `Asm.gradR_mult` (A15.3): the scaling `ρ ↦ h^{-d}ρ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos tfConst)
open scoped ContDiff

namespace NextOrder

variable {d : ℕ} {W V ρ : Pos d → ℝ}

namespace Asm

/-! ## 1. Taylor's formula on `[0,h]` with a bound for the last derivative -/

/-- If `g(0) = 0` and `|g'(t)| ≤ K tⁿ` on `[0,h]`, then `|g(t)| ≤ K t^{n+1}` there. -/
theorem abs_le_pow_of_deriv {g g' : ℝ → ℝ} {h K : ℝ} (n : ℕ) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Icc 0 h, HasDerivAt g (g' t) t) (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc 0 h, |g' t| ≤ K * t ^ n) : ∀ t ∈ Icc 0 h, |g t| ≤ K * t ^ (n + 1) := by
  intro t ht
  have key := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (C := K * t ^ n) (x := 0) (y := t)
    (fun s (hs : s ∈ Icc 0 t) => (hg s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt)
    (fun s (hs : s ∈ Icc 0 t) => ?_)
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  · rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at key
    rwa [pow_succ, ← mul_assoc]
  · rw [Real.norm_eq_abs]
    refine (hK s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
    have := hs.1
    have := hs.2
    gcongr

/-- Taylor's formula of the first order. -/
theorem abs_taylor_one_le {g g₁ g₂ : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (h1 : ∀ t ∈ Icc 0 h, HasDerivAt g (g₁ t) t) (h2 : ∀ t ∈ Icc 0 h, HasDerivAt g₁ (g₂ t) t)
    (hK : ∀ t ∈ Icc 0 h, |g₂ t| ≤ K) : |g h - g 0 - h * g₁ 0| ≤ K * h ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  have a1 := abs_le_pow_of_deriv (g := fun t => g₁ t - g₁ 0) (g' := g₂) (h := h) (K := K) 0
    (sub_self _) (fun t ht => (h2 t ht).sub_const _) hK0 (by simpa using hK)
  have a2 := abs_le_pow_of_deriv (g := fun t => g t - g 0 - t * g₁ 0)
    (g' := fun t => g₁ t - g₁ 0) (h := h) (K := K) 1 (by simp)
    (fun t ht => by
      convert! ((h1 t ht).sub_const (g 0)).sub ((hasDerivAt_id t).mul_const (g₁ 0)) using 1
      simp) hK0 a1
  exact a2 h ⟨hh, le_rfl⟩

/-- Taylor's formula of the second order. -/
theorem abs_taylor_two_le {g g₁ g₂ g₃ : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (h1 : ∀ t ∈ Icc 0 h, HasDerivAt g (g₁ t) t) (h2 : ∀ t ∈ Icc 0 h, HasDerivAt g₁ (g₂ t) t)
    (h3 : ∀ t ∈ Icc 0 h, HasDerivAt g₂ (g₃ t) t) (hK : ∀ t ∈ Icc 0 h, |g₃ t| ≤ K) :
    |g h - g 0 - h * g₁ 0 - h ^ 2 / 2 * g₂ 0| ≤ K * h ^ 3 := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  have a1 : ∀ t ∈ Icc 0 h, |g₁ t - g₁ 0 - t * g₂ 0| ≤ K * t ^ 2 := fun t ht =>
    abs_taylor_one_le ht.1 (fun s hs => h2 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => h3 s ⟨hs.1, hs.2.trans ht.2⟩) fun s hs => hK s ⟨hs.1, hs.2.trans ht.2⟩
  have a2 := abs_le_pow_of_deriv (g := fun t => g t - g 0 - t * g₁ 0 - t ^ 2 / 2 * g₂ 0)
    (g' := fun t => g₁ t - g₁ 0 - t * g₂ 0) (h := h) (K := K) 2 (by simp)
    (fun t ht => by
      convert! (((h1 t ht).sub_const (g 0)).sub ((hasDerivAt_id t).mul_const (g₁ 0))).sub
        ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (g₂ 0)) using 1
      simp) hK0 a1
  exact a2 h ⟨hh, le_rfl⟩

/-! ## 2. Continuous functions on the cell -/

theorem integrableOn_cell {Λ : ℝ} {f : Pos d → ℝ} (hf : Continuous f) :
    IntegrableOn f (Geom.cell d (.periodic Λ)) :=
  (hf.continuousOn.integrableOn_compact (Loc.isBounded_geomCell Λ).isCompact_closure).mono_set
    subset_closure

theorem volume_cell_lt_top (Λ : ℝ) : volume (Geom.cell d (.periodic Λ)) < ⊤ :=
  (Loc.isBounded_geomCell Λ).measure_lt_top

/-! ## 3. The potential and the density -/

theorem continuous_potential (hρ : Continuous ρ) (h0 : ∀ x, 0 < ρ x) :
    Continuous (potential ρ) := by
  unfold potential
  exact (hρ.div_const _).rpow_const fun x => .inl (div_pos (h0 x) (Dyn.L0_pos d)).ne'

/-- `ρ = L₀ W^{d/2}`. -/
theorem L0_mul_potential_rpow (hd : 1 ≤ d) {x : Pos d} (h : 0 < ρ x) :
    L0 d * potential ρ x ^ (d / 2 : ℝ) = ρ x := by
  have hL := Dyn.L0_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have e : (2 / d : ℝ) * (d / 2) = 1 := by field_simp
  rw [potential, ← Real.rpow_mul (div_pos h hL).le, e, Real.rpow_one, mul_div_cancel₀ _ hL.ne']

/-- `c_TF ρ^{1+2/d} = (d/(d+2)) W ρ`. -/
theorem tfConst_mul_rpow (hd : 1 ≤ d) {x : Pos d} (h : 0 < ρ x) :
    tfConst d * ρ x ^ (1 + 2 / d : ℝ) = d / (d + 2) * (potential ρ x * ρ x) := by
  have hL := Dyn.L0_pos d
  have h1 : L0 d ^ (2 / d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have h2 : tfConst d * L0 d ^ (2 / d : ℝ) = d / (d + 2) := Sphere.tf_L0 hd
  rw [potential, Real.div_rpow h.le hL.le, ← h2, Real.rpow_add h, Real.rpow_one]
  field_simp

/-- `eTF(W) = (2/(d+2)) W ρ`. -/
theorem eTF_potential (hd : 1 ≤ d) {x : Pos d} (h : 0 < ρ x) :
    eTF d (potential ρ x) = 2 / (d + 2) * (potential ρ x * ρ x) := by
  have hW : 0 < potential ρ x := Real.rpow_pos_of_pos (div_pos h (Dyn.L0_pos d)) _
  rw [eTF, max_eq_left hW.le, Real.rpow_add hW, Real.rpow_one]
  linear_combination 2 / ((d : ℝ) + 2) * potential ρ x * L0_mul_potential_rpow hd h

/-! ## 4. The expansion of `eTF` -/

/-- `eTF' = L₀ w^{d/2}` for `w > 0`, along a line. -/
theorem hasDerivAt_eTF_line {w v t : ℝ} (ht : 0 < w + t * v) :
    HasDerivAt (fun t => eTF d (w + t * v)) (L0 d * v * (w + t * v) ^ (d / 2 : ℝ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => w + t * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add w
  have h2 : (fun t => eTF d (w + t * v)) =ᶠ[𝓝 t]
      fun t => 2 / (d + 2) * L0 d * (w + t * v) ^ (1 + d / 2 : ℝ) := by
    filter_upwards [h1.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    rw [eTF, max_eq_left (le_of_lt hs)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h2
  convert! (h1.rpow_const (p := (1 + d / 2 : ℝ)) (.inl ht.ne')).const_mul
    (2 / (d + 2) * L0 d) using 1
  rw [add_sub_cancel_left]
  field_simp
  ring

theorem hasDerivAt_rpow_line (c p : ℝ) {w v t : ℝ} (ht : 0 < w + t * v) :
    HasDerivAt (fun t => c * (w + t * v) ^ p) (c * p * v * (w + t * v) ^ (p - 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => w + t * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add w
  convert! (h1.rpow_const (p := p) (.inl ht.ne')).const_mul c using 1
  ring

/-- The powers are bounded on compact intervals in `(0,∞)`. -/
theorem exists_bound_rpow (p : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, t ^ p ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t : ℝ => t ^ p) fun t ht =>
      (Real.continuousAt_rpow_const t p (.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  exact ⟨max K 0, le_max_right _ _, fun t ht => (le_abs_self _).trans
    ((hK t ht).trans (le_max_left _ _))⟩

/-- The expansion for one point, with a uniform constant. -/
theorem exists_eTF_taylor (d : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A, 0 ≤ A ∧ ∀ w v h : ℝ, |v| ≤ C → 0 ≤ h → (∀ t ∈ Icc 0 h, w + t * v ∈ Icc a b) →
      |eTF d (w + h * v) - eTF d w - h * (L0 d * w ^ (d / 2 : ℝ) * v) -
        h ^ 2 / 2 * ((d : ℝ) / 2 * L0 d * w ^ ((d : ℝ) / 2 - 1) * v ^ 2)| ≤ A * h ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_rpow ((d : ℝ) / 2 - 1 - 1) ha b
  have hL := Dyn.L0_pos d
  refine ⟨L0 d * C * (d / 2) * C * |(d : ℝ) / 2 - 1| * C * K, by positivity,
    fun w v h hv hh hI => ?_⟩
  have hp : ∀ t ∈ Icc 0 h, 0 < w + t * v := fun t ht => ha.trans_le (hI t ht).1
  have key := abs_taylor_two_le hh (fun t ht => hasDerivAt_eTF_line (d := d) (hp t ht))
    (fun t ht => hasDerivAt_rpow_line (L0 d * v) (d / 2 : ℝ) (hp t ht))
    (fun t ht => hasDerivAt_rpow_line (L0 d * v * (d / 2 : ℝ) * v) (d / 2 - 1 : ℝ) (hp t ht))
    (K := L0 d * C * (d / 2) * C * |(d : ℝ) / 2 - 1| * C * K) fun t ht => ?_
  · simp only [zero_mul, add_zero] at key
    convert! key using 2
    ring
  · have h1 := Real.rpow_pos_of_pos (hp t ht) ((d : ℝ) / 2 - 1 - 1)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos hL,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ d / 2)]
    gcongr
    exact hK _ (hI t ht)

/-- A15.1 (Taylor expansion of the Thomas–Fermi functions). -/
theorem tf_expansion {Λ : ℝ} (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ)
    (hV : SmoothPer (latt Λ) V) :
    ∃ A h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      |(∫ x in Geom.cell d (.periodic Λ), (potential ρ x + h * V x) * ρ x) -
        (∫ x in Geom.cell d (.periodic Λ), eTF d (potential ρ x + h * V x)) -
        bulkR (Geom.cell d (.periodic Λ)) ρ + h ^ 2 / 2 * quadTerm (.periodic Λ) (potential ρ) V| ≤
        A * h ^ 3 := by
  have hd1 : 1 ≤ d := by omega
  have hΛ := hρ.geom.1
  have hW := Dyn.isPotential_of_inClass hρ
  have hWc := hW.smooth.continuous
  have hVc := hV.smooth.continuous
  have hρc := hρ.smooth.continuous
  obtain ⟨w₀, hw₀, hw⟩ := exists_pos_le_of_periodic hΛ hWc hW.pos (Dyn.invariant_potential hρ)
  obtain ⟨M, hM⟩ := hW.bdd
  obtain ⟨C, hC⟩ := Dyn.bddAbove_of_periodic hΛ hVc.abs fun k x => by rw [hV.invariant k x]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨A, hA0, hA⟩ := exists_eTF_taylor d (half_pos hw₀) (M + w₀ / 2) hC0
  refine ⟨A * volume.real (Geom.cell d (.periodic Λ)), w₀ / (2 * (C + 1)), by positivity,
    fun h hh hh₀ => ?_⟩
  have hI : ∀ x, ∀ t ∈ Icc 0 h, potential ρ x + t * V x ∈ Icc (w₀ / 2) (M + w₀ / 2) := by
    intro x t ht
    have h1 : |t * V x| ≤ w₀ / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |V x| ≤ w₀ / (2 * (C + 1)) * (C + 1) := by
            have := hC x
            have := ht.1
            exact mul_le_mul (ht.2.trans hh₀) (by linarith) (abs_nonneg _) (by positivity)
        _ = w₀ / 2 := by field_simp
    have h2 := abs_le.1 h1
    exact ⟨by linarith [hw x], by linarith [hM x]⟩
  have hU : Continuous fun x => potential ρ x + h * V x := by fun_prop
  have hE : Continuous fun x => eTF d (potential ρ x + h * V x) := by
    unfold eTF
    exact continuous_const.mul ((hU.max continuous_const).rpow_const fun x => .inr (by positivity))
  have hR : Continuous fun x => ρ x ^ (1 + 2 / d : ℝ) :=
    hρc.rpow_const fun x => .inl (hρ.pos x).ne'
  have hN : Continuous fun x => levelDensity (potential ρ) x * V x ^ 2 := by
    unfold levelDensity
    exact (continuous_const.mul (hWc.rpow_const fun x => .inl (hW.pos x).ne')).mul (hVc.pow 2)
  have i1 := integrableOn_cell (Λ := Λ)
    (by fun_prop : Continuous fun x => (potential ρ x + h * V x) * ρ x)
  have i2 := integrableOn_cell (Λ := Λ) hE
  have i3 := (integrableOn_cell (Λ := Λ) hR).const_mul (tfConst d)
  have i4 := (integrableOn_cell (Λ := Λ) hN).const_mul (h ^ 2 / 2)
  have i5 : IntegrableOn (fun x => (potential ρ x + h * V x) * ρ x -
    eTF d (potential ρ x + h * V x)) (Geom.cell d (.periodic Λ)) := i1.sub i2
  have i6 : IntegrableOn (fun x => (potential ρ x + h * V x) * ρ x -
    eTF d (potential ρ x + h * V x) - tfConst d * ρ x ^ (1 + 2 / d : ℝ))
      (Geom.cell d (.periodic Λ)) := i5.sub i3
  rw [bulkR, quadTerm, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
    ← integral_sub i5 i3, ← integral_add i6 i4, mul_right_comm,
    ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (volume_cell_lt_top Λ) fun x _ => ?_
  have key := hA (potential ρ x) (V x) h (hC x) hh.le (hI x)
  rw [L0_mul_potential_rpow hd1 (hρ.pos x), eTF_potential hd1 (hρ.pos x)] at key
  rw [Real.norm_eq_abs, tfConst_mul_rpow hd1 (hρ.pos x), abs_sub_comm] at *
  convert! key using 2
  rw [levelDensity]
  field_simp
  ring

/-! ## 5. The expansion of the bulk term -/

/-- `(c_TF ρ^{1+2/d})' = W`: `c_TF (1+2/d) ρ^{2/d} = W`. -/
theorem tfConst_mul_rpow_deriv (hd : 1 ≤ d) {x : Pos d} (h : 0 < ρ x) :
    tfConst d * (1 + 2 / d) * ρ x ^ (1 + 2 / d - 1 : ℝ) = potential ρ x := by
  have hL := Dyn.L0_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : L0 d ^ (2 / d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have h2 : tfConst d * L0 d ^ (2 / d : ℝ) = d / (d + 2) := Sphere.tf_L0 hd
  have h3 : (1 + 2 / d : ℝ) * (d / (d + 2)) = 1 := by field_simp
  rw [potential, Real.div_rpow h.le hL.le, add_sub_cancel_left, eq_div_iff h1]
  linear_combination (1 + 2 / d : ℝ) * ρ x ^ (2 / d : ℝ) * h2 + ρ x ^ (2 / d : ℝ) * h3

/-- A15.2.  `B(r) ≤ B(ρ) + ∫_Q W(r-ρ) + A ∫_Q (r-ρ)²` for all continuous functions `r` with
`|r - ρ| ≤ c`.  The constants `A`, `c` depend on `ρ` only, and `r ≥ c > 0`. -/
theorem bulkR_le_expansion {Λ : ℝ} (hd : 1 ≤ d) (hρ : InClass (.periodic Λ) ρ) :
    ∃ A c, 0 ≤ A ∧ 0 < c ∧ ∀ r : Pos d → ℝ, Continuous r → (∀ x, |r x - ρ x| ≤ c) →
      (∀ x, c ≤ r x) ∧ bulkR (Geom.cell d (.periodic Λ)) r ≤
        bulkR (Geom.cell d (.periodic Λ)) ρ +
          (∫ x in Geom.cell d (.periodic Λ), potential ρ x * (r x - ρ x)) +
          A * ∫ x in Geom.cell d (.periodic Λ), (r x - ρ x) ^ 2 := by
  have hΛ := hρ.geom.1
  have hρc := hρ.smooth.continuous
  have hWc := continuous_potential hρc hρ.pos
  obtain ⟨a, ha, hρa⟩ := exists_pos_le_of_periodic hΛ hρc hρ.pos hρ.geom.2
  obtain ⟨M, hM⟩ := Dyn.bdd_of_inClass hρ
  obtain ⟨K, hK0, hK⟩ := exists_bound_rpow (1 + 2 / d - 1 - 1 : ℝ) (half_pos ha) (M + a / 2)
  have hT : 0 ≤ tfConst d := by unfold tfConst; positivity
  have hp : (0 : ℝ) ≤ 1 + 2 / d - 1 := by rw [add_sub_cancel_left]; positivity
  refine ⟨tfConst d * (1 + 2 / d) * (1 + 2 / d - 1) * K, a / 2, by positivity, half_pos ha,
    fun r hr hc => ?_⟩
  have hr0 : ∀ x, a / 2 ≤ r x := fun x => by linarith [(abs_le.1 (hc x)).1, hρa x]
  refine ⟨hr0, ?_⟩
  have hpt : ∀ x, tfConst d * r x ^ (1 + 2 / d : ℝ) ≤ tfConst d * ρ x ^ (1 + 2 / d : ℝ) +
      potential ρ x * (r x - ρ x) +
      tfConst d * (1 + 2 / d) * (1 + 2 / d - 1) * K * (r x - ρ x) ^ 2 := fun x => by
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, ρ x + t * (r x - ρ x) ∈ Icc (a / 2) (M + a / 2) := by
      intro t ht
      have h1 : |t * (r x - ρ x)| ≤ a / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hc x)
      have h2 := abs_le.1 h1
      exact ⟨by linarith [hρa x], by linarith [hM x]⟩
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ x + t * (r x - ρ x) := fun t ht =>
      (half_pos ha).trans_le (hI t ht).1
    have key := abs_taylor_one_le zero_le_one
      (fun t ht => hasDerivAt_rpow_line (tfConst d) (1 + 2 / d : ℝ) (h0 t ht))
      (fun t ht => hasDerivAt_rpow_line (tfConst d * (1 + 2 / d) * (r x - ρ x))
        (1 + 2 / d - 1 : ℝ) (h0 t ht))
      (K := tfConst d * (1 + 2 / d) * (1 + 2 / d - 1) * K * (r x - ρ x) ^ 2) fun t ht => ?_
    · simp only [zero_mul, add_zero, one_mul, add_sub_cancel, one_pow, mul_one] at key
      have h3 := (abs_le.1 key).2
      linear_combination h3 + (r x - ρ x) * tfConst_mul_rpow_deriv hd (hρ.pos x)
    · have h1 := Real.rpow_nonneg (h0 t ht).le (1 + 2 / d - 1 - 1 : ℝ)
      have h2 : tfConst d * (1 + 2 / d) * (r x - ρ x) * (1 + 2 / d - 1) * (r x - ρ x) *
          (ρ x + t * (r x - ρ x)) ^ (1 + 2 / d - 1 - 1 : ℝ) = tfConst d * (1 + 2 / d) *
            (1 + 2 / d - 1) * (ρ x + t * (r x - ρ x)) ^ (1 + 2 / d - 1 - 1 : ℝ) *
              (r x - ρ x) ^ 2 := by ring
      rw [h2, abs_of_nonneg (by positivity)]
      gcongr
      exact hK _ (hI t ht)
  have j1 : IntegrableOn (fun x => tfConst d * r x ^ (1 + 2 / d : ℝ))
      (Geom.cell d (.periodic Λ)) := integrableOn_cell
    (continuous_const.mul (hr.rpow_const fun x => .inr (by positivity)))
  have j2 : IntegrableOn (fun x => tfConst d * ρ x ^ (1 + 2 / d : ℝ))
      (Geom.cell d (.periodic Λ)) := integrableOn_cell
    (continuous_const.mul (hρc.rpow_const fun x => .inr (by positivity)))
  have j3 : IntegrableOn (fun x => potential ρ x * (r x - ρ x)) (Geom.cell d (.periodic Λ)) :=
    integrableOn_cell (hWc.mul (hr.sub hρc))
  have j4 : IntegrableOn (fun x => tfConst d * (1 + 2 / d) * (1 + 2 / d - 1) * K *
      (r x - ρ x) ^ 2) (Geom.cell d (.periodic Λ)) :=
    integrableOn_cell (continuous_const.mul ((hr.sub hρc).pow 2))
  have j5 : IntegrableOn (fun x => tfConst d * ρ x ^ (1 + 2 / d : ℝ) +
      potential ρ x * (r x - ρ x)) (Geom.cell d (.periodic Λ)) := j2.add j3
  rw [bulkR, bulkR, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add j2 j3, ← integral_add j5 j4]
  exact integral_mono j1 (j5.add j4) hpt

/-! ## 6. Scaling -/

/-- A15.3 for the bulk term: `B(cρ) = c^{1+2/d} B(ρ)`. -/
theorem bulkR_mult (Q : Set (Pos d)) (h0 : ∀ x, 0 ≤ ρ x) {c : ℝ} (hc : 0 ≤ c) :
    bulkR Q (mult c ρ) = c ^ (1 + 2 / d : ℝ) * bulkR Q ρ := by
  simp only [bulkR, mult]
  simp_rw [fun x => Real.mul_rpow (z := (1 + 2 / d : ℝ)) hc (h0 x)]
  rw [integral_const_mul]
  ring

/-- A15.3 for the gradient term: `P(cρ) = c P(ρ)`. -/
theorem gradR_mult (Q : Set (Pos d)) (ρ : Pos d → ℝ) {c : ℝ} (hc : 0 < c) :
    gradR Q (mult c ρ) = c * gradR Q ρ := by
  rw [gradR, gradR, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 : fderiv ℝ (mult c ρ) x = c • fderiv ℝ ρ x := by
    have := invertibleOfNonzero hc.ne'
    exact fderiv_const_smul_of_invertible c
  simp only [h1, norm_smul, Real.norm_of_nonneg hc.le, mult, mul_pow]
  rcases eq_or_ne (ρ x) 0 with h2 | h2
  · simp [h2]
  · field_simp

/-- `h^{d+2} B(h^{-d}ρ) = B(ρ)`. -/
theorem pow_mul_bulkR_mult (hd : 1 ≤ d) (Q : Set (Pos d)) (h0 : ∀ x, 0 ≤ ρ x) {h : ℝ}
    (hh : 0 < h) : h ^ (d + 2) * bulkR Q (mult (h ^ d)⁻¹ ρ) = bulkR Q ρ := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : ((h ^ d)⁻¹) ^ (1 + 2 / d : ℝ) = (h ^ (d + 2))⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_natCast]
    congr 2
    push_cast
    field_simp
  rw [bulkR_mult Q h0 (by positivity), h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `h^{d+2} P(h^{-d}ρ) = h² P(ρ)`. -/
theorem pow_mul_gradR_mult (Q : Set (Pos d)) (ρ : Pos d → ℝ) {h : ℝ} (hh : 0 < h) :
    h ^ (d + 2) * gradR Q (mult (h ^ d)⁻¹ ρ) = h ^ 2 * gradR Q ρ := by
  rw [gradR_mult Q ρ (by positivity)]
  field_simp
  ring

end Asm
end NextOrder

module

public import NextOrder.OneTheorem.Map.Spread

/-!
# Bounds of `ϖ` and `f₁` (package E2, third part)

Section 5.1 of `PROOF.md`: formulas (5.1) and (5.3), and the function `f₁`.  Main results:
`vpi_bounds`, `f1_facts`, `f1_bounds` (`Stub/E2.lean`).

Along a ray `s ↦ sω`, `|ω| = 1`, the function `M_ρ` decreases for `s ≥ r₀`.  While it falls from
`M₀/2` to `M₀/4` we have `τ = 0`, and `s` grows at least by the factor `1 + cM₀^δ`.  This gives the
lower bound `cM₀^{1+δ}` of the numerator of `ϖ`; the upper bound is `M₀/ε`.  The denominator is
between `c` and `C M₀^{-δ}`.

For other packages: `vpi_deriv` (all derivatives of `ϖ`), `Dat.sym_f1` (all derivatives of `f₁`),
`vpi_smul`, `rayInt_f1`, `Dat.integrable_rho`, `Dat.integrable_f1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ρ : Pos d → ℝ}

namespace E2

variable {ε r₀ C₃ h : ℝ}

/-! ## 1. The function `M_ρ` along a ray -/

theorem norm_ray {x : Pos d} (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 ≤ s) : ‖s • x‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs, hx, mul_one]

theorem cont_ray (D : Dat ρ ε r₀) (x : Pos d) : Continuous fun s : ℝ => Mr ρ (s • x) :=
  (contDiff_Mr D.cls.smooth).continuous.comp (by fun_prop)

/-- `M_ρ` takes the value `v ∈ [M₀/4, M₀]` on the ray, at a distance `≥ r₀`. -/
theorem Dat.exists_level (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : ‖x‖ = 1) {v : ℝ}
    (h1 : M0 d h / 4 ≤ v) (h2 : v ≤ M0 d h) : ∃ a, r₀ ≤ a ∧ Mr ρ (a • x) = v := by
  have hr := D.hr
  have hr0 : 0 ≤ r₀ := by linarith
  have h0 := s.M0_pos
  have hℓ := s.side_pos
  have h3 : M0 d h < Mr ρ (r₀ • x) := s.ball _ (norm_ray hx hr0).le
  have h4 : r₀ ≤ h ^ (-C₃) := by
    have := s.far (r₀ • x) (by linarith)
    rw [norm_ray hx hr0] at this
    linarith
  have h5 : Mr ρ (h ^ (-C₃) • x) < M0 d h / 4 :=
    s.lt_of_far (by rw [norm_ray hx hℓ.le]; linarith)
  obtain ⟨a, ha, h6⟩ := intermediate_value_Icc' h4 (cont_ray D x).continuousOn
    (⟨by linarith, by linarith⟩ : v ∈ Icc _ _)
  exact ⟨a, ha.1, h6⟩

theorem Dat.ray_le (D : Dat ρ ε r₀) {x : Pos d} (hx : ‖x‖ = 1) {a s : ℝ} (ha : r₀ ≤ a)
    (hs : a ≤ s) : Mr ρ (s • x) ≤ (s / a) ^ (-ε) * Mr ρ (a • x) := by
  have ha0 : 0 < a := by linarith [D.hr]
  have := Mr_ray D.cls D.heps D.hr D.decay (x := a • x) (t := s / a)
    (by rwa [norm_ray hx ha0.le]) ((one_le_div ha0).2 hs)
  rwa [smul_smul, div_mul_cancel₀ _ ha0.ne'] at this

theorem Dat.ray_anti (D : Dat ρ ε r₀) {x : Pos d} (hx : ‖x‖ = 1) {a s : ℝ} (ha : r₀ ≤ a)
    (hs : a ≤ s) : Mr ρ (s • x) ≤ Mr ρ (a • x) := by
  have ha0 : 0 < a := by linarith [D.hr]
  refine (D.ray_le hx ha hs).trans (mul_le_of_le_one_left (D.Mr_pos _).le ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ha0).2 hs) (by linarith [D.heps])

theorem jbd_le {x : Pos d} (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 < s) :
    (jb (s • x) ^ d)⁻¹ ≤ (s ^ d)⁻¹ := by
  have h1 := norm_le_jb (s • x)
  rw [norm_ray hx hs.le] at h1
  gcongr

theorem le_jbd {x : Pos d} (hx : ‖x‖ = 1) {s : ℝ} (hs : 1 ≤ s) :
    (2 ^ d)⁻¹ * (s ^ d)⁻¹ ≤ (jb (s • x) ^ d)⁻¹ := by
  have hs0 : 0 ≤ s := by linarith
  have h1 := jb_le_two (s • x) (by rwa [norm_ray hx hs0])
  rw [norm_ray hx hs0] at h1
  rw [← mul_inv, ← mul_pow]
  have := jb_pos (s • x)
  gcongr

theorem pow_div (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : (s ^ d)⁻¹ * s ^ (d - 1) = s⁻¹ := by
  have : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [this]; field_simp

/-! ## 2. The numerator of `ϖ` -/

theorem g₁_nonneg (D : Dat ρ ε r₀) (h : ℝ) (y : Pos d) : 0 ≤ g₁ ρ h y :=
  mul_nonneg (sub_nonneg.2 (tauC_le_one ρ h y)) (D.cls.pos y).le

theorem g₂_nonneg (ρ : Pos d → ℝ) (h ℓ : ℝ) (y : Pos d) : 0 ≤ g₂ ρ h ℓ y :=
  mul_nonneg (mul_nonneg (sub_nonneg.2 (tauC_le_one ρ h y)) (zetC_nonneg ℓ y))
    (inv_nonneg.2 (pow_nonneg (jb_pos y).le _))

/-- **The mass outside `Ω` on a ray is at most `M₀/ε`.** -/
theorem Dat.num_upper (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : ‖x‖ = 1) :
    rayInt (g₁ ρ h) x ≤ M0 d h / ε := by
  have hε := D.heps
  have h0 := s.M0_pos
  obtain ⟨a, ha, h1⟩ := D.exists_level s hx (v := M0 d h) (by linarith) le_rfl
  have ha0 : 0 < a := by linarith [D.hr]
  have hi : IntegrableOn (fun t : ℝ => M0 d h * a ^ ε * t ^ (-1 - ε)) (Ici a) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) ha0).const_mul _
  have h2 : ∀ t ∈ Ioi (0 : ℝ), g₁ ρ h (t • x) * t ^ (d - 1) ≤
      (Ici a).indicator (fun t => M0 d h * a ^ ε * t ^ (-1 - ε)) t := fun t ht => by
    have ht : 0 < t := ht
    by_cases h3 : a ≤ t
    · rw [indicator_of_mem (mem_Ici.2 h3)]
      have h4 := D.ray_le hx ha h3
      rw [h1] at h4
      have h5 : g₁ ρ h (t • x) ≤ Mr ρ (t • x) * (t ^ d)⁻¹ := by
        calc g₁ ρ h (t • x) ≤ 1 * ρ (t • x) :=
              mul_le_mul_of_nonneg_right (by linarith [tauC_nonneg ρ h (t • x)])
                (D.cls.pos _).le
          _ = Mr ρ (t • x) * (jb (t • x) ^ d)⁻¹ := by rw [one_mul]; exact rho_eq ρ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (jbd_le hx ht) (D.Mr_pos _).le
      calc g₁ ρ h (t • x) * t ^ (d - 1)
          ≤ (t / a) ^ (-ε) * M0 d h * (t ^ d)⁻¹ * t ^ (d - 1) := by
            gcongr
            exact h5.trans (by gcongr)
        _ = (t / a) ^ (-ε) * M0 d h * t⁻¹ := by rw [mul_assoc, pow_div D.hd ht]
        _ = _ := by
            rw [Real.div_rpow ht.le ha0.le, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one,
              Real.rpow_neg ha0.le, div_inv_eq_mul]
            ring
    · have h4 : M0 d h ≤ Mr ρ (t • x) := by
        rcases le_total t r₀ with h5 | h5
        · exact (s.ball _ (by rwa [norm_ray hx ht.le])).le
        · rw [← h1]; exact D.ray_anti hx h5 (not_le.1 h3).le
      rw [indicator_of_notMem (by simpa using h3), g₁_eq_zero h0 h4, zero_mul]
  calc rayInt (g₁ ρ h) x
      ≤ ∫ t in Ioi (0 : ℝ), (Ici a).indicator (fun t => M0 d h * a ^ ε * t ^ (-1 - ε)) t := by
        have h3 := (D.good₁ s).integrable (x := x) (by rintro rfl; simp at hx)
        simp only [smul_eq_mul, mul_comm (_ ^ (d - 1))] at h3
        exact setIntegral_mono_on h3
          ((integrable_indicator_iff measurableSet_Ici).2 hi).integrableOn measurableSet_Ioi h2
    _ = M0 d h / ε := by
        rw [setIntegral_indicator measurableSet_Ici,
          inter_eq_self_of_subset_right (fun s hs => lt_of_lt_of_le ha0 hs),
          integral_Ici_eq_integral_Ioi, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith) ha0]
        have : -1 - ε + 1 = -ε := by ring
        have h3 : a ^ ε ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
        rw [this, neg_div_neg_eq, Real.rpow_neg ha0.le]
        field_simp

/-- A lower bound for a ray integral from an interval. -/
theorem le_rayInt {g : Pos d → ℝ} (hg : RayGood (d - 1) g) (h0 : ∀ y, 0 ≤ g y) {x : Pos d}
    (hx : x ≠ 0) {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : ∀ s ∈ Icc a b, K ≤ g (s • x) * s ^ (d - 1)) : K * (b - a) ≤ rayInt g x := by
  have hi := hg.integrable hx
  simp only [smul_eq_mul, mul_comm (_ ^ (d - 1))] at hi
  have hs : Icc a b ⊆ Ioi 0 := fun s hs => ha.trans_le hs.1
  have h1 := setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) hK (hi.mono_set hs)
  rw [Real.volume_real_Icc_of_le hab] at h1
  refine h1.trans (setIntegral_mono_set hi ?_ (.of_forall fun _ h => hs h))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (h0 _) (pow_nonneg (le_of_lt hs) _)

/-- **The mass outside `Ω` on a ray is at least `cM₀^{1+δ}`.** -/
theorem Dat.num_lower (D : Dat ρ ε r₀) (C₃ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ h, Small ρ r₀ C₃ h → ∀ x : Pos d, ‖x‖ = 1 → c * M0 d h ^ (1 + δ) ≤ rayInt (g₁ ρ h) x := by
  set b : ℝ := min δ 1 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨C', C0', hC'⟩ := Mr_deriv D.cls 1 hb0
  set C : ℝ := C' + 1 with hC
  have C0 : 1 ≤ C := by linarith
  refine ⟨(2 ^ d)⁻¹ / (32 * C), by positivity, fun h s x hx => ?_⟩
  have h0 := s.M0_pos
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨a, ha, h1⟩ := D.exists_level s hx (v := M0 d h / 2) (by linarith) (by linarith)
  have ha1 : 1 ≤ a := D.hr.trans ha
  have ha0 : 0 < a := by linarith
  set κ : ℝ := M0 d h ^ b / (4 * C) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    have := Real.rpow_le_one h0.le s.M0_le_one hb0.le
    linarith
  have hab : a ≤ a * (1 + κ) := by nlinarith
  -- the derivative of `M_ρ` along the ray
  have h2 : ∀ t ∈ Icc a (a * (1 + κ)), M0 d h / 4 ≤ Mr ρ (t • x) := fun t ht => by
    have hf : ∀ t ∈ Icc a (a * (1 + κ)), HasDerivWithinAt (fun t : ℝ => Mr ρ (t • x))
        (fderiv ℝ (Mr ρ) (t • x) x) (Icc a (a * (1 + κ))) t := fun t _ => by
      have e1 : HasFDerivAt (Mr ρ) (fderiv ℝ (Mr ρ) (t • x)) (t • x) :=
        ((contDiff_Mr D.cls.smooth).differentiable (by simp) _).hasFDerivAt
      have e2 : HasDerivAt (fun t : ℝ => t • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact (e1.comp_hasDerivAt t e2).hasDerivWithinAt
    have hb' : ∀ t ∈ Ico a (a * (1 + κ)), ‖fderiv ℝ (Mr ρ) (t • x) x‖ ≤
        C * M0 d h ^ (1 - b) / a := fun t ht => by
      have ht0 : 0 < t := ha0.trans_le ht.1
      have e1 := (hC' (t • x)).2
      rw [pow_one, norm_iteratedFDeriv_one] at e1
      have e2 := norm_le_jb (t • x)
      rw [norm_ray hx ht0.le] at e2
      have e3 : Mr ρ (t • x) ≤ M0 d h := by
        have := D.ray_anti hx ha ht.1; rw [h1] at this; linarith
      have e4 : Mr ρ (t • x) ^ (1 - b) ≤ M0 d h ^ (1 - b) :=
        Real.rpow_le_rpow (D.Mr_pos _).le e3 (by linarith [min_le_right δ 1])
      rw [le_div_iff₀ ha0]
      calc ‖fderiv ℝ (Mr ρ) (t • x) x‖ * a ≤ ‖fderiv ℝ (Mr ρ) (t • x)‖ * jb (t • x) := by
            have := (fderiv ℝ (Mr ρ) (t • x)).le_opNorm x
            rw [hx, mul_one] at this
            exact mul_le_mul this (ht.1.trans e2) ha0.le (norm_nonneg _)
        _ ≤ C' * Mr ρ (t • x) ^ (1 - b) := by rw [mul_comm]; exact e1
        _ ≤ C * M0 d h ^ (1 - b) := by
            have := Real.rpow_nonneg (D.Mr_pos (t • x)).le (1 - b)
            gcongr
            linarith
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' hf hb' t ht
    rw [h1, Real.norm_eq_abs] at h3
    have h4 : C * M0 d h ^ (1 - b) / a * (t - a) ≤ M0 d h / 4 := by
      calc C * M0 d h ^ (1 - b) / a * (t - a) ≤ C * M0 d h ^ (1 - b) / a * (a * κ) := by
            gcongr
            linarith [ht.2]
        _ = M0 d h ^ (1 - b) * M0 d h ^ b / 4 := by rw [hκ]; field_simp
        _ = _ := by rw [← Real.rpow_add h0]; norm_num
    linarith [(abs_le.1 h3).1]
  have h3 : ∀ t ∈ Icc a (a * (1 + κ)), M0 d h / 4 * (2 ^ d)⁻¹ * (2 * a)⁻¹ ≤
      g₁ ρ h (t • x) * t ^ (d - 1) := fun t ht => by
    have ht0 : 0 < t := ha0.trans_le ht.1
    have e1 : Mr ρ (t • x) ≤ M0 d h / 2 := by rw [← h1]; exact D.ray_anti hx ha ht.1
    have e2 : g₁ ρ h (t • x) = Mr ρ (t • x) * (jb (t • x) ^ d)⁻¹ := by
      rw [g₁, tauC_eq_zero h0 e1, sub_zero, one_mul]; exact rho_eq ρ _
    have e3 : t ≤ 2 * a := by nlinarith [ht.2]
    calc _ ≤ M0 d h / 4 * (2 ^ d)⁻¹ * t⁻¹ := by gcongr
      _ = M0 d h / 4 * ((2 ^ d)⁻¹ * (t ^ d)⁻¹) * t ^ (d - 1) := by
          rw [← pow_div D.hd ht0]; ring
      _ ≤ _ := by
          rw [e2]
          have := h2 t ht
          have := le_jbd hx (ha1.trans ht.1)
          have := D.Mr_pos (t • x)
          gcongr
  have h4 := le_rayInt (D.good₁ s) (g₁_nonneg D h) hx0 ha0 hab h3
  refine le_trans ?_ h4
  calc (2 ^ d)⁻¹ / (32 * C) * M0 d h ^ (1 + δ) ≤ (2 ^ d)⁻¹ / (32 * C) * M0 d h ^ (1 + b) := by
        have := M0_mono (d := d) s.pos s.le_one (add_le_add_right (min_le_left δ 1) 1)
        gcongr
    _ = _ := by
        rw [Real.rpow_add h0, Real.rpow_one, hκ]
        field_simp
        ring

/-! ## 3. The denominator of `ϖ` -/

/-- **The denominator of `ϖ` is bounded from below.** -/
theorem Dat.den_lower (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : ‖x‖ = 1) :
    (2 ^ d)⁻¹ / 2 ≤ rayInt (g₂ ρ h (h ^ (-C₃))) x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hℓ := s.side_pos
  have h0 := s.M0_pos
  set ℓ : ℝ := h ^ (-C₃) with hℓ'
  have h1 : ∀ t ∈ Icc (ℓ / 4) (ℓ / 2), (2 ^ d)⁻¹ * (ℓ / 2)⁻¹ ≤
      g₂ ρ h ℓ (t • x) * t ^ (d - 1) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have e1 : Mr ρ (t • x) < M0 d h / 4 := s.lt_of_far (by
      rw [norm_ray hx ht0.le, ← hℓ']; linarith [ht.1])
    have e2 : 1 < t := by
      have := D.one_lt s (x := t • x) (by linarith)
      rwa [norm_ray hx ht0.le] at this
    have e3 : zetC ℓ (t • x) = 1 := zetC_eq_one hℓ fun i => by
      have := abs_apply_le (t • x) i
      rw [norm_ray hx ht0.le] at this
      linarith [ht.2]
    rw [g₂, tauC_eq_zero h0 (by linarith), e3, sub_zero, one_mul, one_mul]
    calc _ ≤ (2 ^ d)⁻¹ * t⁻¹ := by
          have := ht.2
          gcongr
      _ = (2 ^ d)⁻¹ * (t ^ d)⁻¹ * t ^ (d - 1) := by rw [← pow_div D.hd ht0]; ring
      _ ≤ _ := by
          have := le_jbd hx e2.le
          gcongr
  have h2 := le_rayInt (D.good₂ s) (g₂_nonneg ρ h _) hx0 (by positivity) (by linarith) h1
  refine le_trans (le_of_eq ?_) h2
  field_simp
  ring

/-- The denominator is positive for every `x ≠ 0`. -/
theorem Dat.den_pos (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    0 < rayInt (g₂ ρ h (h ^ (-C₃))) x := by
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  rw [h2, rayInt_smul D.hd _ _ h1]
  have h3 := D.den_lower s (x := ‖x‖⁻¹ • x)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'])
  have : (0 : ℝ) < (2 ^ d)⁻¹ / 2 := by positivity
  exact mul_pos (by positivity) (this.trans_le h3)

/-- `ϖ` is homogeneous of degree `0`. -/
theorem vpi_smul (hd : 1 ≤ d) (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) {t : ℝ} (ht : 0 < t) :
    vpi ρ h ℓ (t • x) = vpi ρ h ℓ x := by
  rw [vpi_eq, vpi_eq, rayInt_smul hd _ _ ht, rayInt_smul hd _ _ ht]
  exact mul_div_mul_left _ _ (by positivity)

/-! ## 4. All derivatives of `ϖ` -/

/-- The pairs `(h,ω)` with `h` small and `|ω| = 1`. -/
def unitS (ρ : Pos d → ℝ) (r₀ C₃ : ℝ) : Set (ℝ × Pos d) := {p | Small ρ r₀ C₃ p.1 ∧ ‖p.2‖ = 1}

/-- From the decay of `g` to the ray integral at unit vectors. -/
theorem sym_rayInt {g : ℝ → Pos d → ℝ} (hd : 1 ≤ d) (κ : ℝ)
    (hg : ∀ h, Small ρ r₀ C₃ h → RayGood (d - 1) (g h))
    (hb : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ h, Small ρ r₀ C₃ h → ∀ y,
      1 ≤ ‖y‖ → ‖y‖ ^ (d + n) * ‖iteratedFDeriv ℝ n (g h) y‖ ≤
        C * M0 d h ^ (κ - δ) * ‖y‖ ^ (-η)) :
    Sym (unitS ρ r₀ C₃) (fun h _ => M0 d h ^ κ) fun h => rayInt (g h) where
  small := fun _ _ hx => ⟨hx.1.pos, hx.1.le_one⟩
  nonneg := fun _ _ hx => Real.rpow_nonneg hx.1.M0_pos.le _
  smooth := fun h x hx => by
    rw [rayInt_eq]
    exact contDiffAt_rayM (hg h hx.1) (by rintro rfl; simpa using hx.2)
  bd := fun n δ hδ => by
    obtain ⟨C, η, C0, h1, h2⟩ := hb n δ hδ
    refine ⟨2 ^ n * (C / η), by positivity, fun h x hx => ?_⟩
    have h3 := norm_iteratedFDeriv_rayM_le_div (hg h hx.1) n h1 (A := C * M0 d h ^ (κ - δ))
      (fun y hy => by rw [Nat.sub_add_cancel hd]; exact h2 h hx.1 y hy) hx.2
    have h4 := jb_le_two x hx.2.ge
    rw [hx.2, mul_one] at h4
    have h5 := jb_pos x
    rw [rayInt_eq]
    calc _ ≤ 2 ^ n * (C * M0 d h ^ (κ - δ) / η) := by gcongr
      _ = _ := by rw [sub_eq_neg_add, Real.rpow_add hx.1.M0_pos]; ring

theorem Dat.sym_num (D : Dat ρ ε r₀) (C₃ : ℝ) :
    Sym (unitS ρ r₀ C₃) (fun h _ => M0 d h ^ (1 : ℝ)) fun h => rayInt (g₁ ρ h) :=
  sym_rayInt D.hd 1 (fun _ s => D.good₁ s) fun n _ hδ => D.decay₁ C₃ n hδ

theorem Dat.sym_den (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) :
    Sym (unitS ρ r₀ C₃) (fun _ _ => 1) fun h => rayInt (g₂ ρ h (h ^ (-C₃))) := by
  have h1 := sym_rayInt (ρ := ρ) (r₀ := r₀) (C₃ := C₃) (g := fun h => g₂ ρ h (h ^ (-C₃)))
    D.hd 0 (fun _ s => D.good₂ s) fun n δ hδ => by
      simp only [zero_sub]; exact D.decay₂ hC₃ n hδ
  simpa only [Real.rpow_zero] using h1

/-- `ϖ` at unit vectors. -/
theorem Dat.sym_vpi_unit (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) :
    Sym (unitS ρ r₀ C₃) (fun h _ => M0 d h) fun h => vpi ρ h (h ^ (-C₃)) := by
  have h1 := (D.sym_num C₃).mul ((D.sym_den hC₃).inv (c := (2 ^ d)⁻¹ / 2) (by positivity)
    fun h x hx => D.den_lower hx.1 hx.2)
  simp only [Real.rpow_one, mul_one, ← div_eq_mul_inv] at h1
  exact h1

/-- Scaling of derivatives, without smoothness. -/
theorem norm_iteratedFDeriv_comp_smul_le (f : Pos d → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Pos d) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y)) x‖ ≤ t ^ n * ‖iteratedFDeriv ℝ n f (t • x)‖ := by
  set e : Pos d ≃L[ℝ] Pos d := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne') with he
  have h1 := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := x) (mem_univ _) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  have h2 : (f ∘ e) = fun y => f (t • y) := rfl
  have h3 : e x = t • x := rfl
  rw [h2, h3] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h4 : ‖(e : Pos d →L[ℝ] Pos d)‖ ≤ t := ContinuousLinearMap.opNorm_le_bound _ ht.le fun y => by
    have : (e : Pos d →L[ℝ] Pos d) y = t • y := rfl
    rw [this, norm_smul, Real.norm_of_nonneg ht.le]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr

theorem Dat.contDiffAt_vpi (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (vpi ρ h (h ^ (-C₃))) x := by
  have h1 : ContDiffAt ℝ ∞ (rayInt (g₁ ρ h)) x := by
    rw [rayInt_eq]; exact contDiffAt_rayM (D.good₁ s) hx
  have h2 : ContDiffAt ℝ ∞ (rayInt (g₂ ρ h (h ^ (-C₃)))) x := by
    rw [rayInt_eq]; exact contDiffAt_rayM (D.good₂ s) hx
  exact h1.div h2 (D.den_pos s hx).ne'

/-- **(5.3), all derivatives of `ϖ`**: `|x|^n|D^nϖ(x)| ≤ C_n M₀^{1-δ}` for `x ≠ 0`. -/
theorem Dat.vpi_deriv (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ,
    0 ≤ C ∧ ∀ h, Small ρ r₀ C₃ h → ∀ x : Pos d, x ≠ 0 →
      ‖x‖ ^ n * ‖iteratedFDeriv ℝ n (vpi ρ h (h ^ (-C₃))) x‖ ≤ C * M0 d h ^ (1 - δ) := by
  obtain ⟨C, C0, hC⟩ := (D.sym_vpi_unit hC₃).bd n δ hδ
  refine ⟨C, C0, fun h s x hx => ?_⟩
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
  have h3 := hC h (‖x‖⁻¹ • x) ⟨s, h2⟩
  have h4 := norm_iteratedFDeriv_comp_smul_le (vpi ρ h (h ^ (-C₃))) n (inv_pos.2 h1) x
  have h5 : (fun y => vpi ρ h (h ^ (-C₃)) (‖x‖⁻¹ • y)) = vpi ρ h (h ^ (-C₃)) :=
    funext fun y => vpi_smul D.hd ρ h _ y (inv_pos.2 h1)
  rw [h5] at h4
  have h6 : 1 ≤ jb (‖x‖⁻¹ • x) ^ n := one_le_pow₀ (one_le_jb _)
  calc _ ≤ ‖x‖ ^ n * (‖x‖⁻¹ ^ n * ‖iteratedFDeriv ℝ n (vpi ρ h (h ^ (-C₃))) (‖x‖⁻¹ • x)‖) := by
        gcongr
    _ = ‖iteratedFDeriv ℝ n (vpi ρ h (h ^ (-C₃))) (‖x‖⁻¹ • x)‖ := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1.ne', one_pow, one_mul]
    _ ≤ _ := le_mul_of_one_le_left (norm_nonneg _) h6
    _ ≤ _ := h3
    _ = _ := by rw [sub_eq_neg_add, Real.rpow_add s.M0_pos, Real.rpow_one]

theorem vpi_nonneg (D : Dat ρ ε r₀) (h ℓ : ℝ) (x : Pos d) : 0 ≤ vpi ρ h ℓ x := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
    (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
  · exact mul_nonneg (g₁_nonneg D h _) (pow_nonneg (le_of_lt hs) _)
  · exact mul_nonneg (g₂_nonneg ρ h ℓ _) (pow_nonneg (le_of_lt hs) _)

/-- `ϖ ≤ C M₀`. -/
theorem Dat.vpi_upper (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    vpi ρ h (h ^ (-C₃)) x ≤ 2 * 2 ^ d / ε * M0 d h := by
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
  rw [← vpi_smul D.hd ρ h _ x (inv_pos.2 h1), vpi_eq]
  have h3 := D.num_upper s h2
  have h4 := D.den_lower s h2
  have h5 := s.M0_pos
  have h6 := D.heps
  calc _ ≤ M0 d h / ε / ((2 ^ d)⁻¹ / 2) := by gcongr
    _ = _ := by field_simp

/-- `ϖ ≥ c M₀^{1+δ}`. -/
theorem Dat.vpi_lower (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ h, Small ρ r₀ C₃ h → ∀ x : Pos d, x ≠ 0 →
      c * M0 d h ^ (1 + δ) ≤ vpi ρ h (h ^ (-C₃)) x := by
  obtain ⟨c, c0, hc⟩ := D.num_lower C₃ (half_pos hδ)
  obtain ⟨C, C0, hC⟩ := (D.sym_den hC₃).bd 0 (δ / 2) (half_pos hδ)
  refine ⟨c / (C + 1), by positivity, fun h s x hx => ?_⟩
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
  have hy : ‖x‖⁻¹ • x ≠ 0 := by intro h; rw [h] at h2; simp at h2
  rw [← vpi_smul D.hd ρ h _ x (inv_pos.2 h1), vpi_eq]
  have h3 := hc h s _ h2
  have h4 := hC h _ ⟨s, h2⟩
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, mul_one] at h4
  have h5 := (le_abs_self _).trans h4
  have h6 := s.M0_pos
  rw [le_div_iff₀ (D.den_pos s hy)]
  calc _ ≤ c / (C + 1) * M0 d h ^ (1 + δ) * ((C + 1) * M0 d h ^ (-(δ / 2))) := by
        gcongr
        exact h5.trans (by gcongr; linarith)
    _ = c * (M0 d h ^ (1 + δ) * M0 d h ^ (-(δ / 2))) := by field_simp
    _ = c * M0 d h ^ (1 + δ / 2) := by rw [← Real.rpow_add h6]; ring_nf
    _ ≤ _ := h3

/-! ## 5. The function `f₁` -/

/-- `ϖ` on the region `M_ρ ≤ M₀`. -/
theorem Dat.sym_vpi (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) :
    Sym (outS ρ r₀ C₃) (fun h _ => M0 d h) fun h => vpi ρ h (h ^ (-C₃)) where
  small := fun _ _ => outS_small
  nonneg := fun _ _ hx => hx.1.M0_pos.le
  smooth := fun h x hx => D.contDiffAt_vpi hx.1
    (norm_pos_iff.1 (one_pos.trans (D.one_lt hx.1 hx.2)))
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := D.vpi_deriv hC₃ n hδ
    refine ⟨2 ^ n * C, by positivity, fun h x hx => ?_⟩
    have h1 := (D.one_lt hx.1 hx.2).le
    have h2 := jb_le_two x h1
    have h3 := jb_pos x
    calc _ ≤ (2 * ‖x‖) ^ n * ‖iteratedFDeriv ℝ n (vpi ρ h (h ^ (-C₃))) x‖ := by gcongr
      _ = 2 ^ n * (‖x‖ ^ n * ‖iteratedFDeriv ℝ n (vpi ρ h (h ^ (-C₃))) x‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ n * (C * M0 d h ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (hC h hx.1 x (norm_pos_iff.1 (one_pos.trans_le h1)))
            (by positivity)
      _ = _ := by rw [sub_eq_neg_add, Real.rpow_add hx.1.M0_pos, Real.rpow_one]; ring

/-- **All derivatives of `f₁` on the region `M_ρ ≤ M₀`**: `⟨x⟩^{d+n}|D^n f₁(x)| ≤ C M₀^{1-δ}`. -/
theorem Dat.sym_f1 (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) :
    Sym (outS ρ r₀ C₃) (fun h x => M0 d h * (jb x ^ d)⁻¹) fun h => f1 ρ h (h ^ (-C₃)) := by
  have h1 := (D.sym_tau C₃).mul (D.sym_rho' C₃)
  have h2 := (((D.sym_vpi hC₃).mul (D.sym_tau' C₃)).mul (D.sym_zet C₃)).mul (sym_jbd ρ r₀ C₃)
  simp only [one_mul, mul_one] at h1 h2
  exact h1.add h2

theorem f1_eq (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) :
    f1 ρ h ℓ x = tauC ρ h x * ρ x + vpi ρ h ℓ x * g₂ ρ h ℓ x := by
  rw [f1, g₂]; ring

theorem f1_eq_rho (h0 : 0 < M0 d h) (ℓ : ℝ) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) :
    f1 ρ h ℓ x = ρ x := by
  rw [f1_eq, g₂_eq_zero h0 ℓ hx, tauC_eq_one h0 hx, mul_zero, one_mul, add_zero]

theorem Dat.contDiff_f1 (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) :
    ContDiff ℝ ∞ (f1 ρ h (h ^ (-C₃))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (M0 d h) (Mr ρ x) with h1 | h1
  · exact D.cls.smooth.contDiffAt.congr_of_eventuallyEq
      ((D.eventually_gt h1).mono fun y hy => f1_eq_rho s.M0_pos _ hy)
  · exact (D.sym_f1 s.C₃_pos).smooth h x ⟨s, h1⟩

theorem Dat.f1_nonneg (D : Dat ρ ε r₀) (h ℓ : ℝ) (x : Pos d) : 0 ≤ f1 ρ h ℓ x := by
  rw [f1_eq]
  exact add_nonneg (mul_nonneg (tauC_nonneg ρ h x) (D.cls.pos x).le)
    (mul_nonneg (vpi_nonneg D h ℓ x) (g₂_nonneg ρ h ℓ x))

theorem Dat.vpi_pos (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    0 < vpi ρ h (h ^ (-C₃)) x := by
  obtain ⟨c, c0, hc⟩ := D.vpi_lower s.C₃_pos one_pos
  have := s.M0_pos
  exact lt_of_lt_of_le (by positivity) (hc h s x hx)

/-- `f₁ > 0` exactly in the open cube `|x_i| < 5ℓ/8`. -/
theorem Dat.f1_pos_iff (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) (x : Pos d) :
    0 < f1 ρ h (h ^ (-C₃)) x ↔ ∀ i, |x i| < 5 / 8 * h ^ (-C₃) := by
  have h0 := s.M0_pos
  have hℓ := s.side_pos
  constructor
  · intro h1 i
    by_contra h2
    rw [not_lt] at h2
    have h3 : Mr ρ x < M0 d h / 4 := s.lt_of_far (by linarith [abs_apply_le x i])
    have h4 : zetC (h ^ (-C₃)) x = 0 := by
      by_contra h5
      have := (zetC_pos_iff hℓ x).1 (lt_of_le_of_ne (zetC_nonneg _ x) (Ne.symm h5)) i
      linarith
    rw [f1, tauC_eq_zero h0 (by linarith), h4] at h1
    simp at h1
  · intro h1
    have h2 := (zetC_pos_iff hℓ x).2 h1
    rcases (tauC_nonneg ρ h x).eq_or_lt with h3 | h3
    · have h4 : x ≠ 0 := by
        rintro rfl
        have := tauC_eq_one h0 (s.ball 0 (by simpa using zero_le_one.trans D.hr)).le
        linarith
      have h5 := D.vpi_pos s h4
      have h6 := jb_pos x
      rw [f1, ← h3]
      simp only [zero_mul, zero_add, sub_zero, mul_one]
      positivity
    · rw [f1_eq]
      exact add_pos_of_pos_of_nonneg (mul_pos h3 (D.cls.pos x))
        (mul_nonneg (vpi_nonneg D h _ x) (g₂_nonneg ρ h _ x))

/-- `ρ` is integrable along every ray. -/
theorem Dat.integrable_rho (D : Dat ρ ε r₀) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => ρ (s • x) * s ^ (d - 1)) (Ioi 0) := by
  obtain ⟨η, C, h1, -, h2⟩ := D.cls.upper
  exact integrableOn_ray D.hd D.cls.smooth.continuous h1
    (fun y => by rw [abs_of_pos (D.cls.pos y)]; exact h2 y) hx

theorem f1_ray (hd : 1 ≤ d) (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) {s : ℝ} (hs : 0 < s) :
    f1 ρ h ℓ (s • x) * s ^ (d - 1) = ρ (s • x) * s ^ (d - 1) - g₁ ρ h (s • x) * s ^ (d - 1) +
      vpi ρ h ℓ x * (g₂ ρ h ℓ (s • x) * s ^ (d - 1)) := by
  rw [f1_eq, vpi_smul hd ρ h ℓ x hs, g₁]; ring

theorem Dat.integrable_g₁ (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => g₁ ρ h (s • x) * s ^ (d - 1)) (Ioi 0) := by
  have := (D.good₁ s).integrable hx
  simpa only [smul_eq_mul, mul_comm (_ ^ (d - 1))] using this

theorem Dat.integrable_g₂ (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => g₂ ρ h (h ^ (-C₃)) (s • x) * s ^ (d - 1)) (Ioi 0) := by
  have := (D.good₂ s).integrable hx
  simpa only [smul_eq_mul, mul_comm (_ ^ (d - 1))] using this

/-- `f₁` is integrable along every ray. -/
theorem Dat.integrable_f1 (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => f1 ρ h (h ^ (-C₃)) (s • x) * s ^ (d - 1)) (Ioi 0) :=
  IntegrableOn.congr_fun (((D.integrable_rho hx).sub (D.integrable_g₁ s hx)).add
    ((D.integrable_g₂ s hx).const_mul (vpi ρ h (h ^ (-C₃)) x)))
    (fun _ ht => (f1_ray D.hd ρ h _ x ht).symm) measurableSet_Ioi

/-- **`f₁` and `ρ` have the same integral over every ray.** -/
theorem Dat.rayInt_f1 (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : x ≠ 0) :
    rayInt (f1 ρ h (h ^ (-C₃))) x = rayInt ρ x := by
  have h1 := D.integrable_rho hx
  have h2 := D.integrable_g₁ s hx
  have h3 := (D.integrable_g₂ s hx).const_mul (vpi ρ h (h ^ (-C₃)) x)
  have h12 : IntegrableOn (fun t : ℝ => ρ (t • x) * t ^ (d - 1) -
      g₁ ρ h (t • x) * t ^ (d - 1)) (Ioi 0) := h1.sub h2
  have h4 : rayInt (f1 ρ h (h ^ (-C₃))) x = rayInt ρ x - rayInt (g₁ ρ h) x +
      vpi ρ h (h ^ (-C₃)) x * rayInt (g₂ ρ h (h ^ (-C₃))) x := by
    rw [rayInt, setIntegral_congr_fun measurableSet_Ioi fun t ht => f1_ray D.hd ρ h _ x ht,
      integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
    rfl
  rw [h4, vpi_eq, div_mul_cancel₀ _ (D.den_pos s hx).ne', sub_add_cancel]

/-- `⟨x⟩^d f₁(x) = τM_ρ + ϖ(1-τ)ζ`. -/
theorem jb_mul_f1 (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) : jb x ^ d * f1 ρ h ℓ x =
    tauC ρ h x * Mr ρ x + vpi ρ h ℓ x * (1 - tauC ρ h x) * zetC ℓ x := by
  have := jb_pos x
  rw [f1, Mr]; field_simp

theorem Dat.f1_upper (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : Mr ρ x ≤ M0 d h) :
    jb x ^ d * f1 ρ h (h ^ (-C₃)) x ≤ (1 + 2 * 2 ^ d / ε) * M0 d h := by
  have h1 := D.vpi_upper s (norm_pos_iff.1 (one_pos.trans (D.one_lt s hx)))
  have h2 := vpi_nonneg D h (h ^ (-C₃)) x
  have h3 := tauC_nonneg ρ h x
  have h4 := tauC_le_one ρ h x
  have h5 := zetC_nonneg (h ^ (-C₃)) x
  have h6 := zetC_le_one (h ^ (-C₃)) x
  have h7 := D.Mr_pos x
  have h8 : vpi ρ h (h ^ (-C₃)) x * (1 - tauC ρ h x) ≤ vpi ρ h (h ^ (-C₃)) x :=
    mul_le_of_le_one_right h2 (by linarith)
  have h9 : 0 ≤ vpi ρ h (h ^ (-C₃)) x * (1 - tauC ρ h x) := mul_nonneg h2 (by linarith)
  rw [jb_mul_f1]
  nlinarith

theorem Dat.f1_lower (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ h, Small ρ r₀ C₃ h → ∀ x : Pos d, Mr ρ x ≤ M0 d h → zetC (h ^ (-C₃)) x = 1 →
      M0 d h ^ (1 + δ) ≤ C * (jb x ^ d * f1 ρ h (h ^ (-C₃)) x) := by
  obtain ⟨c, c0, hc⟩ := D.vpi_lower hC₃ hδ
  refine ⟨4 + 2 / c, by positivity, fun h s x hx hz => ?_⟩
  have h0 := s.M0_pos
  have h1 := hc h s x (norm_pos_iff.1 (one_pos.trans (D.one_lt s hx)))
  have h2 := vpi_nonneg D h (h ^ (-C₃)) x
  have h3 := tauC_nonneg ρ h x
  have h4 := tauC_le_one ρ h x
  have h7 := D.Mr_pos x
  have h8 : M0 d h ^ (1 + δ) ≤ M0 d h := by
    simpa using M0_mono (d := d) s.pos s.le_one (show (1 : ℝ) ≤ 1 + δ by linarith)
  have h9 : 0 < M0 d h ^ (1 + δ) := Real.rpow_pos_of_pos h0 _
  rw [jb_mul_f1, hz, mul_one, add_mul]
  set A : ℝ := tauC ρ h x * Mr ρ x + vpi ρ h (h ^ (-C₃)) x * (1 - tauC ρ h x) with hA
  have hA0 : 0 ≤ A := add_nonneg (by positivity) (mul_nonneg h2 (by linarith))
  rcases le_or_gt (1 / 2) (tauC ρ h x) with h5 | h5
  · have h6 : M0 d h / 2 < Mr ρ x := by
      by_contra h10
      rw [tauC_eq_zero h0 (not_lt.1 h10)] at h5
      norm_num at h5
    have h11 : M0 d h / 4 ≤ A := by
      have := mul_nonneg h2 (sub_nonneg.2 h4)
      nlinarith
    have : 0 ≤ 2 / c * A := by positivity
    linarith
  · have h11 : c * M0 d h ^ (1 + δ) / 2 ≤ A := by
      have := mul_nonneg h3 h7.le
      nlinarith
    have h12 : M0 d h ^ (1 + δ) ≤ 2 / c * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
    linarith

end E2

/-! ## 6. The statements of the interface -/

open E2

/-- **The function `ϖ`, (5.1), (5.3)**: `c M₀^{1+δ} ≤ ϖ ≤ C M₀`, `|x||∇ϖ| ≤ C M₀^{1-δ}`; it is
smooth outside `0` and homogeneous of degree `0`. -/
theorem vpi_bounds (hd : 1 ≤ d) (hρ : ClassD ρ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃ : ℝ, C₀ ≤ C₃ →
    ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : Pos d, x ≠ 0 →
      c * M0 d h ^ (1 + δ) ≤ vpi ρ h (h ^ (-C₃)) x ∧ vpi ρ h (h ^ (-C₃)) x ≤ C * M0 d h ∧
      ContDiffAt ℝ ∞ (vpi ρ h (h ^ (-C₃))) x ∧
      ‖x‖ * ‖fderiv ℝ (vpi ρ h (h ^ (-C₃))) x‖ ≤ C * M0 d h ^ (1 - δ) ∧
      ∀ t : ℝ, 0 < t → vpi ρ h (h ^ (-C₃)) (t • x) = vpi ρ h (h ^ (-C₃)) x := by
  obtain ⟨ε, r₀, D⟩ := exists_dat hd hρ
  obtain ⟨C₀, h0, h1⟩ := D.eventually_small
  refine ⟨C₀, h0, fun C₃ hC₃ δ hδ => ?_⟩
  have hC₃' := h0.trans_le hC₃
  obtain ⟨c, c0, hc⟩ := D.vpi_lower hC₃' hδ
  obtain ⟨C, C0, hC⟩ := D.vpi_deriv hC₃' 1 hδ
  have hε := D.heps
  refine ⟨c, C + 2 * 2 ^ d / ε, c0, by positivity, (h1 C₃ hC₃).mono fun h s x hx =>
    ⟨hc h s x hx, ?_, D.contDiffAt_vpi s hx, ?_, fun t ht => vpi_smul hd ρ h _ x ht⟩⟩
  · have := s.M0_pos
    refine (D.vpi_upper s hx).trans ?_
    gcongr
    linarith
  · have h2 := hC h s x hx
    rw [pow_one, norm_iteratedFDeriv_one] at h2
    have := Real.rpow_nonneg s.M0_pos.le (1 - δ)
    refine h2.trans ?_
    gcongr
    have : 0 < 2 * 2 ^ d / ε := by positivity
    linarith

/-- **The function `f₁`**: smooth; positive exactly in the open cube `|x_i| < 5ℓ/8`; equal to `ρ` on
`Ω = {M_ρ ≥ M₀}`; and it has the same integral as `ρ` over every ray. -/
theorem f1_facts (hd : 1 ≤ d) (hρ : ClassD ρ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃ : ℝ, C₀ ≤ C₃ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (f1 ρ h (h ^ (-C₃))) ∧
      (∀ x, 0 ≤ f1 ρ h (h ^ (-C₃)) x) ∧
      (∀ x : Pos d, 0 < f1 ρ h (h ^ (-C₃)) x ↔ ∀ i, |x i| < 5 / 8 * h ^ (-C₃)) ∧
      (∀ x, M0 d h ≤ Mr ρ x → f1 ρ h (h ^ (-C₃)) x = ρ x) ∧
      (∀ x : Pos d, M0 d h / 4 ≤ Mr ρ x → ‖x‖ ≤ h ^ (-C₃) / 8) ∧
      ∀ x : Pos d, x ≠ 0 → rayInt (f1 ρ h (h ^ (-C₃))) x = rayInt ρ x := by
  obtain ⟨ε, r₀, D⟩ := exists_dat hd hρ
  obtain ⟨C₀, h0, h1⟩ := D.eventually_small
  exact ⟨C₀, h0, fun C₃ hC₃ => (h1 C₃ hC₃).mono fun h s =>
    ⟨D.contDiff_f1 s, D.f1_nonneg h _, D.f1_pos_iff s, fun x hx => f1_eq_rho s.M0_pos _ hx, s.far,
      fun x hx => D.rayInt_f1 s hx⟩⟩

/-- **Bounds of `f₁` outside `Ω`** in terms of `M₀`, with derivatives of all orders; where the
cut-off function `ζ` of the cell is `1`, `f₁` is bounded from below. -/
theorem f1_bounds (hd : 1 ≤ d) (hρ : ClassD ρ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃ : ℝ, C₀ ≤ C₃ →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ → ℝ, 0 < C 0 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : Pos d,
      Mr ρ x < M0 d h →
      jb x ^ d * f1 ρ h (h ^ (-C₃)) x ≤ C 0 * M0 d h ∧
      (∀ n : ℕ, jb x ^ (d + n) * ‖iteratedFDeriv ℝ n (f1 ρ h (h ^ (-C₃))) x‖ ≤
        C n * M0 d h ^ (1 - δ)) ∧
      (zetC (h ^ (-C₃)) x = 1 →
        M0 d h ^ (1 + δ) ≤ C 0 * (jb x ^ d * f1 ρ h (h ^ (-C₃)) x)) := by
  obtain ⟨ε, r₀, D⟩ := exists_dat hd hρ
  obtain ⟨C₀, h0, h1⟩ := D.eventually_small
  refine ⟨C₀, h0, fun C₃ hC₃ δ hδ => ?_⟩
  have hC₃' := h0.trans_le hC₃
  obtain ⟨A, A0, hA⟩ := D.f1_lower hC₃' hδ
  choose B B0 hB using fun n => (D.sym_f1 hC₃').bd n δ hδ
  have hε := D.heps
  set K : ℝ := 1 + 2 * 2 ^ d / ε with hK
  have K0 : 0 < K := by positivity
  refine ⟨fun n => B n + K + A, by have := B0 0; positivity,
    (h1 C₃ hC₃).mono fun h s x hx => ⟨?_, fun n => ?_, fun hz => ?_⟩⟩
  · have := s.M0_pos
    refine (D.f1_upper s hx.le).trans ?_
    have := B0 0
    gcongr
    linarith
  · have h2 := hB n h x ⟨s, hx.le⟩
    have h3 := jb_pos x
    have h4 : 0 ≤ M0 d h ^ (1 - δ) := Real.rpow_nonneg s.M0_pos.le _
    calc _ = jb x ^ d * (jb x ^ n * ‖iteratedFDeriv ℝ n (f1 ρ h (h ^ (-C₃))) x‖) := by
          rw [pow_add, mul_assoc]
      _ ≤ jb x ^ d * (B n * (M0 d h ^ (-δ) * (M0 d h * (jb x ^ d)⁻¹))) := by gcongr
      _ = B n * M0 d h ^ (1 - δ) := by
          rw [sub_eq_neg_add, Real.rpow_add s.M0_pos, Real.rpow_one]; field_simp
      _ ≤ _ := by
          gcongr
          linarith
  · refine (hA h s x hx.le hz).trans ?_
    have h3 := D.f1_nonneg h (h ^ (-C₃)) x
    have h4 := jb_pos x
    have := B0 0
    gcongr
    linarith

end NextOrder.OneTheorem.Upper

module

public import NextOrder.Sphere.Two

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal
open Asymptotics Filter Topology

namespace NextOrder.Sphere

variable {d : ℕ}

/-! ## the statements of the paper -/

/-- `(1+|x|²)^{-s}` -/
noncomputable def powerDensity (d : ℕ) (s : ℝ) : Pos d → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-s)

theorem rhoInf_eq (x : Pos d) : rhoInf d x = 2 ^ d * L0 d * powerDensity d d x := by
  have h : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [rhoInf, powerDensity, Real.rpow_neg h.le, Real.rpow_natCast, om, div_pow]; ring

/-- (2.2): `ρ_N` and `Nρ` have the same quotient -/
theorem ratio_slow (hd : 1 ≤ d) (ρ : Pos d → ℝ) {N : ℝ} (hN : 0 < N) :
    ratio (fun x => ρ (N ^ (-(1 / d) : ℝ) • x)) = ratio fun x => N * ρ x := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let s : ℝ := N ^ (1 / d : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hN _
  have hsd : s ^ d = N := by
    simp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  have h1 : (fun x : Pos d => N * ρ x) = fun x => s ^ d * (fun y : Pos d => ρ (N ^ (-(1 / d) : ℝ) • y)) (s • x) := by
    funext x
    have : N ^ (-(1 / d) : ℝ) * s = 1 := by simp only [s]; rw [← Real.rpow_add hN]; simp
    simp only [hsd, smul_smul, this, one_smul]
  let r : Pos d → ℝ := fun y => ρ (N ^ (-(1 / d) : ℝ) • y)
  rw [h1, ratio, ratio, kineticInf_dilation 1 r hs, bulk_dilation hd 1 r hs, gradCost_dilation r hs]
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs2.le]
  rw [← mul_sub, mul_div_mul_left _ _ hs2.ne']

theorem frequently_inv {p : ℝ → Prop} (n : ℕ → ℝ) (hn : Tendsto n atTop atTop) (h : ∃ᶠ m in atTop, p (n m)⁻¹) : ∃ᶠ t in 𝓝[>] (0 : ℝ), p t :=
  (tendsto_inv_atTop_nhdsGT_zero.comp hn).frequently h

theorem le_limsup {l : Filter ℝ} {f : ℝ → ℝ} {a : ℝ} (h : ∀ c < a, ∃ᶠ t in l, c < f t) : (a : EReal) ≤ limsup (fun t => (f t : EReal)) l := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  exact h1.trans_le (le_limsup_of_frequently_le ((h q (by exact_mod_cast h2)).mono fun t ht => by exact_mod_cast ht.le))

/-- **Theorem 2.1, `d ≥ 3`.** -/
theorem limsup_ge (hd : 3 ≤ d) : ((((d : ℝ) ^ 2 - 4) / (3 * d ^ 2) : ℝ) : EReal) ≤
    limsup (fun h : ℝ => (ratio (fun x : Pos d => (h ^ d)⁻¹ * rhoInf d x) : EReal)) (𝓝[>] 0) := by
  refine le_limsup (f := fun h => ratio fun x : Pos d => (h ^ d)⁻¹ * rhoInf d x) fun c hc => ?_
  have hd2 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let n (m : ℕ) : ℝ := m + ((d : ℝ) - 1) / 2
  have hn0 (m : ℕ) : 0 < n m := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
                                   simp only [n]; linarith
  have h1 : Tendsto n atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine frequently_inv n h1 (Eventually.frequently ?_)
  have h3 := (tendsto_bound (d := d) (by omega)).comp (tendsto_inv_atTop_nhdsGT_zero.comp h1)
  filter_upwards [h3.eventually_const_lt hc] with m hm
  rw [inv_pow, inv_inv]
  refine hm.trans_le (le_trans (le_of_eq ?_) (ratio_ge (by omega) m rfl))
  exact (bound_eq (by omega) m rfl (hn0 m)).symm

/-- **Theorem 2.1, `d = 2`.** -/
theorem limsup_two : ((1 / 40 : ℝ) : EReal) ≤
    limsup (fun h : ℝ => (ratio (fun x : Pos 2 => (h ^ 2)⁻¹ * rhoInf 2 x) : EReal)) (𝓝[>] 0) := by
  refine le_limsup (f := fun h => ratio fun x : Pos 2 => (h ^ 2)⁻¹ * rhoInf 2 x) fun c hc => ?_
  let n (m : ℕ) : ℝ := √(((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1))
  have h1 : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    refine Real.le_sqrt_of_sq_le ?_
    push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine frequently_inv n h1 (Eventually.frequently (.of_forall fun m => hc.trans_le ?_))
  have h := ratio_two_ge (l := m + 1) (by omega)
  rwa [inv_pow, inv_inv, Real.sq_sqrt (by positivity)]

/-- **Theorem 1.1, first half.** -/
theorem frequently_slow (hd : 2 ≤ d) : ∃ b : ℝ, ((d : ℝ) - 2) / (3 * d) < b ∧
    ∃ᶠ N : ℝ in atTop, b < ratio fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 0 < 2 ^ d * L0 d := mul_pos (by positivity) (L0_pos d)
  -- it is enough to have `N ρ_∞`
  have red {b : ℝ} (h : ∃ᶠ N : ℝ in atTop, b < ratio fun x : Pos d => N * rhoInf d x) :
      ∃ᶠ N : ℝ in atTop, b < ratio fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x) := by
    refine (tendsto_id.atTop_mul_const hK).frequently ((h.and_eventually (eventually_gt_atTop 0)).mono fun N hN => ?_)
    rw [ratio_slow hd1 _ (by simpa using mul_pos hN.2 hK)]
    have : (fun x : Pos d => id N * (2 ^ d * L0 d) * powerDensity d d x) = fun x => N * rhoInf d x := by
      funext x; rw [rhoInf_eq]; simp only [id]; ring
    rw [this]; exact hN.1
  rcases eq_or_lt_of_le hd with rfl | h3
  · refine ⟨1 / 50, by norm_num, red ?_⟩
    have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact h1.frequently (Eventually.frequently (.of_forall fun m => lt_of_lt_of_le (by norm_num) (ratio_two_ge (l := m + 1) (by omega))))
  · have h4 : (3 : ℝ) ≤ d := by exact_mod_cast h3
    have h5 : ((d : ℝ) - 2) / (3 * d) < ((d : ℝ) ^ 2 - 4) / (3 * d ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < 3 * (d : ℝ) * (d - 2) * 2 := by have : 0 < (d : ℝ) - 2 := by linarith
                                                 positivity
      nlinarith
    obtain ⟨b, hb1, hb2⟩ := exists_between h5
    exact ⟨b, hb1, red (frequently_lt_ratio hd hb2)⟩

theorem limsup_slow (hd : 2 ≤ d) : ((((d : ℝ) - 2) / (3 * d) : ℝ) : EReal) <
    limsup (fun N : ℝ => (ratio (fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)) : EReal)) atTop := by
  obtain ⟨b, h1, h2⟩ := frequently_slow hd
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 h1) (le_limsup_of_frequently_le (h2.mono fun N hN => EReal.coe_le_coe_iff.2 hN.le))

theorem expected_false (hd : 2 ≤ d) : ¬ (fun N : ℝ =>
    (kineticInf 1 fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)).toReal - (bulk 1 fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)).toReal
      - ((d : ℝ) - 2) / (3 * d) * (gradCost fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)).toReal)
    =o[atTop] fun N : ℝ => (gradCost fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)).toReal := by
  intro h
  obtain ⟨b, h1, h2⟩ := frequently_slow hd
  have h3 := h.def (sub_pos.2 h1)
  obtain ⟨N, hN1, hN2⟩ := (h2.and_eventually h3).exists
  simp only [ratio] at hN1
  set P := (gradCost fun x : Pos d => powerDensity d d (N ^ (-(1 / d) : ℝ) • x)).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_le_of_lt (div_nonneg (by linarith) (by positivity)) h1
  rcases hP.eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hN1; linarith
  · rw [lt_div_iff₀ h0] at hN1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hP] at hN2
    have := (le_abs_self _).trans hN2
    linarith

end NextOrder.Sphere

module

public import NextOrder.Fourth.DefsGauss
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The largest classical energy

`κ_max(λ) = sup_τ (e^{-τ} - λ/τ)`.  With the parameter `t ∈ (0,1)`, `λ = t² e^{-t}`, the supremum is
attained at `τ = t` and `κ_max = e^{-t}(1 - t)`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

theorem bddAbove_kmax {lam : ℝ} (hl : 0 ≤ lam) :
    BddAbove (range fun τ : Ioi (0 : ℝ) => Real.exp (-τ) - lam / τ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  have hτ : 0 < τ := hτ
  have h1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 ≤ lam / τ := by positivity
  simp only; linarith

theorem le_kmax {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 < τ) : Real.exp (-τ) - lam / τ ≤ kmax lam :=
  le_ciSup (bddAbove_kmax hl) (⟨τ, hτ⟩ : Ioi (0 : ℝ))

theorem kmax_le {lam c : ℝ} (h : ∀ τ : ℝ, 0 < τ → Real.exp (-τ) - lam / τ ≤ c) : kmax lam ≤ c :=
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  ciSup_le fun τ => h τ τ.2

/-- The parametrisation of `κ_max`. -/
theorem kmax_param {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kmax (t ^ 2 * Real.exp (-t)) = Real.exp (-t) * (1 - t) := by
  obtain ⟨h0, h1⟩ := ht
  refine le_antisymm (kmax_le fun τ hτ => ?_) ?_
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hτ]
    have h2 : Real.exp (-τ) = Real.exp (-t) * Real.exp (-(τ - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(τ - t)) * (1 + (τ - t)) ≤ 1 := by
      have h4 := Real.add_one_le_exp (τ - t)
      have h5 : Real.exp (-(τ - t)) * Real.exp (τ - t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(τ - t))]
    have h6 : 0 < 1 + (τ - t) := by linarith
    have h7 : Real.exp (-(τ - t)) * τ ≤ τ - τ * t + t ^ 2 := by
      have h8 : 0 < τ - τ * t + t ^ 2 := by nlinarith [mul_pos hτ (sub_pos.2 h1)]
      have h9 : τ ≤ (1 + (τ - t)) * (τ - τ * t + t ^ 2) := by
        nlinarith [mul_nonneg (sub_pos.2 h1).le (sq_nonneg (τ - t))]
      calc _ ≤ Real.exp (-(τ - t)) * ((1 + (τ - t)) * (τ - τ * t + t ^ 2)) :=
            mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le
        _ = Real.exp (-(τ - t)) * (1 + (τ - t)) * (τ - τ * t + t ^ 2) := by ring
        _ ≤ 1 * (τ - τ * t + t ^ 2) := mul_le_mul_of_nonneg_right h3 h8.le
        _ = _ := one_mul _
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-t)).le]
  · refine le_trans (le_of_eq ?_) (le_kmax (by positivity) h0)
    field_simp

theorem sq_param (t : ℝ) : (t * Real.exp (-(t / 2))) ^ 2 = t ^ 2 * Real.exp (-t) := by
  rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- Every `L ∈ (0, e^{-1/2})` is `t e^{-t/2}` with `t ∈ (0,1)`. -/
theorem exists_param {L : ℝ} (hL : L ∈ Ioo 0 (Real.exp (-(1 / 2)))) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t * Real.exp (-(t / 2)) = L := by
  have h := intermediate_value_Ioo (zero_le_one' ℝ)
    (f := fun t => t * Real.exp (-(t / 2))) (by fun_prop)
  obtain ⟨t, ht, h2⟩ := h (show L ∈ _ by simpa using hL)
  exact ⟨t, ht, h2⟩

theorem mul_exp_neg_le (τ : ℝ) : τ * Real.exp (-τ) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (τ - 1)
  have h2 : Real.exp (-1) = Real.exp (τ - 1) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

theorem kmax_nonneg {lam : ℝ} (hl : 0 ≤ lam) : 0 ≤ kmax lam := by
  have h1 : Tendsto (fun τ : ℝ => Real.exp (-τ) - lam / τ) atTop (𝓝 (0 - 0)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).sub (tendsto_id.const_div_atTop lam)
  rw [sub_zero] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ using le_kmax hl hτ

theorem kmax_le_one {lam : ℝ} (hl : 0 ≤ lam) : kmax lam ≤ 1 := by
  refine kmax_le fun τ hτ => ?_
  have h1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 ≤ lam / τ := by positivity
  linarith

theorem kmax_antitoneOn : AntitoneOn kmax (Ici 0) := by
  intro a ha b _ hab
  refine kmax_le fun τ hτ => ?_
  have := div_le_div_of_nonneg_right hab hτ.le
  linarith [le_kmax ha hτ]

end NextOrder.Fourth.Gauss

namespace NextOrder.Fourth.G3

open NextOrder.Fourth.Gauss

/-- `κ_max` is Hölder continuous with the exponent `1/2`. -/
theorem kmax_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    kmax a ≤ kmax b + 2 * √(b - a) := by
  have h0 : 0 < √(b - a) := Real.sqrt_pos.2 (by linarith)
  have h1 : √(b - a) * √(b - a) = b - a := Real.mul_self_sqrt (by linarith)
  have hb : 0 ≤ b := ha.trans hab.le
  -- `(b-a)/τ ≤ √(b-a)` for `τ ≥ √(b-a)`
  have key (τ : ℝ) (hτ : √(b - a) ≤ τ) : Real.exp (-τ) - a / τ ≤ kmax b + √(b - a) := by
    have hτ0 := h0.trans_le hτ
    have h2 := le_kmax hb hτ0
    have h3 : b / τ - a / τ ≤ √(b - a) := by
      rw [← sub_div, div_le_iff₀ hτ0]
      linarith [mul_le_mul_of_nonneg_left hτ h0.le]
    linarith
  refine kmax_le fun τ hτ => ?_
  rcases le_total (√(b - a)) τ with h | h
  · linarith [key τ h]
  · have h4 := key _ le_rfl
    have h5 : a / √(b - a) ≤ a / τ := div_le_div_of_nonneg_left ha hτ h
    have h6 := Real.add_one_le_exp (-√(b - a))
    have h7 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

end NextOrder.Fourth.G3

namespace NextOrder.Fourth.Gauss

open NextOrder.Fourth.G3

theorem kmax_continuousOn : ContinuousOn kmax (Ici 0) := by
  intro a ha
  have key (b : ℝ) (hb : b ∈ Ici (0 : ℝ)) : |kmax b - kmax a| ≤ 2 * √|b - a| := by
    rcases lt_trichotomy a b with h | h | h
    · have h1 := kmax_sub_le ha h
      have h2 := kmax_antitoneOn ha hb h.le
      rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
    · simp [h]
    · have h1 := kmax_sub_le hb h
      have h2 := kmax_antitoneOn hb ha h.le
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), neg_sub]; linarith
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun b hb => key b hb) ?_
  have h : Continuous fun b : ℝ => 2 * √|b - a| := by fun_prop
  simpa using (h.tendsto a).mono_left nhdsWithin_le_nhds

/-- For `κ < κ_max` the function `p` is negative somewhere. -/
theorem exists_pp_neg {κ lam : ℝ} (h : κ < kmax lam) :
    ∃ τ : ℝ, 0 < τ ∧ lam + κ * τ - τ * Real.exp (-τ) < 0 := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨τ, hτ⟩, h1⟩ := exists_lt_of_lt_ciSup h
  have hτ : 0 < τ := hτ
  refine ⟨τ, hτ, ?_⟩
  simp only [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hτ] at h1
  linarith

/-- F5.  The largest energy. -/
theorem kmax_facts : kmax 0 = 1 ∧ (∀ lam, 0 ≤ lam → (0 < kmax lam ↔ lam < Real.exp (-1))) ∧
    (∀ lam ∈ Ico 0 (Real.exp (-1)), 1 / 4 ≤ kmax lam + lam) ∧
    (∀ lam κ τ : ℝ, 0 ≤ lam → 0 < τ → kmax lam ≤ κ → 0 ≤ lam + κ * τ - τ * Real.exp (-τ)) ∧
    StrictAntiOn (fun L => kmax (L ^ 2)) (Icc 0 (Real.exp (-(1 / 2)))) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, kmax ((t * Real.exp (-(t / 2))) ^ 2) = Real.exp (-t) * (1 - t) ∧
      HasDerivAt (fun L => kmax (L ^ 2)) (-2 * Real.exp (-(t / 2))) (t * Real.exp (-(t / 2))) := by
  have g1 (lam : ℝ) (hl : 0 ≤ lam) : Real.exp (-1) - lam ≤ kmax lam := by
    simpa using le_kmax hl one_pos
  have h2 (lam : ℝ) (hl : 0 ≤ lam) : 0 < kmax lam ↔ lam < Real.exp (-1) := by
    refine ⟨fun h => ?_, fun h => by linarith [g1 lam hl]⟩
    obtain ⟨τ, hτ, h3⟩ := exists_pp_neg h
    linarith [mul_exp_neg_le τ]
  have par (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      kmax ((t * Real.exp (-(t / 2))) ^ 2) = Real.exp (-t) * (1 - t) := by
    rw [sq_param, kmax_param ht]
  refine ⟨le_antisymm (kmax_le_one le_rfl) ?_, h2, fun lam hl => ?_, fun lam κ τ hl hτ h => ?_, ?_,
    fun t ht => ⟨par t ht, ?_⟩⟩
  · have h1 : Tendsto (fun τ : ℝ => Real.exp (-τ)) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun τ : ℝ => Real.exp (-τ) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun τ hτ => ?_)
    simpa using le_kmax le_rfl (mem_Ioi.1 hτ)
  · have h3 := g1 lam hl.1
    have h4 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  · have h3 := (le_kmax hl hτ).trans h
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hτ] at h3
    linarith
  · intro a ha b hb hab
    have hb0 : 0 < b := ha.1.trans_lt hab
    have hsq (c : ℝ) : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    have hab2 : a ^ 2 < b ^ 2 := by nlinarith [ha.1]
    simp only
    rcases hb.2.lt_or_eq with h | h
    · obtain ⟨t, ht, rfl⟩ := exists_param ⟨hb0, h⟩
      refine lt_of_lt_of_le ?_ (le_kmax (sq_nonneg a) ht.1)
      rw [par t ht]
      have h3 : a ^ 2 / t < (t * Real.exp (-(t / 2))) ^ 2 / t := div_lt_div_of_pos_right hab2 ht.1
      have h4 : (t * Real.exp (-(t / 2))) ^ 2 / t = Real.exp (-t) * t := by
        have := ht.1; rw [sq_param]; field_simp
      linarith
    · have h3 : ¬ 0 < kmax (b ^ 2) := by
        rw [h2 _ (sq_nonneg b), h, hsq 0]; exact lt_irrefl _
      refine lt_of_le_of_lt (not_lt.1 h3) ((h2 _ (sq_nonneg a)).2 ?_)
      rw [← hsq 0, ← h]; exact hab2
  · -- the inverse function of `t ↦ t e^{-t/2}`
    set f : ℝ → ℝ := fun t => t * Real.exp (-(t / 2)) with hf
    have hd : HasStrictDerivAt f (Real.exp (-(t / 2)) * (1 - t / 2)) t := by
      have h3 : HasStrictDerivAt (fun t : ℝ => Real.exp (-(t / 2)))
          (Real.exp (-(t / 2)) * -(1 / 2)) t :=
        ((hasStrictDerivAt_id t).div_const 2).neg.exp
      refine ((hasStrictDerivAt_id t).mul h3).congr_deriv ?_
      simp only [id]; ring
    have h0 : Real.exp (-(t / 2)) * (1 - t / 2) ≠ 0 :=
      (mul_pos (Real.exp_pos _) (by linarith [ht.2])).ne'
    have hi := (hd.to_localInverse h0).hasDerivAt
    set g := hd.localInverse f _ t h0 with hg
    have hgt : g (f t) = t := HasStrictFDerivAt.localInverse_apply_image _
    have hr : ∀ᶠ y in 𝓝 (f t), f (g y) = y :=
      HasStrictFDerivAt.eventually_right_inverse _
    have hm : ∀ᶠ y in 𝓝 (f t), g y ∈ Ioo (0 : ℝ) 1 := by
      have := hi.continuousAt.tendsto
      rw [hgt] at this
      exact this (isOpen_Ioo.mem_nhds ht)
    have he : (fun L => kmax (L ^ 2)) =ᶠ[𝓝 (f t)] fun y => Real.exp (-g y) * (1 - g y) := by
      filter_upwards [hr, hm] with y h3 h4
      rw [← par _ h4]
      change kmax (y ^ 2) = kmax (f (g y) ^ 2)
      rw [h3]
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    refine (hi.neg.exp.mul (hi.const_sub 1)).congr_deriv ?_
    rw [Pi.neg_apply, hgt]
    have h5 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h6 : 2 - t ≠ 0 := by linarith [ht.2]
    have h7 := Real.exp_ne_zero (-(t / 2))
    have h8 : 1 - t / 2 = (2 - t) / 2 := by ring
    rw [h5, h8]
    field_simp
    ring

end NextOrder.Fourth.Gauss

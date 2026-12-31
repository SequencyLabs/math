import Results.Exchange.RealSobolev.Chain

/-! The positive part of a real function in `H¹`, through `√((t₊)² + ε²) - ε` with `ε → 0`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N

namespace Results.Exchange.RealSob

variable {n : ℕ}

/-- The smoothed positive part. -/
def spos (ε t : ℝ) : ℝ := √(max t 0 ^ 2 + ε ^ 2) - ε

/-- The derivative of `spos`. -/
def spos' (ε t : ℝ) : ℝ := max t 0 / √(max t 0 ^ 2 + ε ^ 2)

/-- The square of the positive part is differentiable. -/
theorem hasDerivAt_max_sq (t : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max t 0) t := by
  have hsq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s => by
    simpa using hasDerivAt_pow 2 s
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs
    rw [max_eq_right hs.le, zero_pow two_ne_zero]
  · rw [max_self, mul_zero]
    have h1 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ 2) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun s hs => ?_) (by simp)
      rw [max_eq_right (Set.mem_Iic.1 hs), zero_pow two_ne_zero]
    have h2 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ 2) 0 (Set.Ici 0) 0 := by
      have h := (hsq 0).hasDerivWithinAt (s := Set.Ici 0)
      rw [mul_zero] at h
      refine h.congr (fun s hs => ?_) (by simp)
      rw [max_eq_left (Set.mem_Ici.1 hs)]
    have h := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [max_eq_left h.le]
    refine (hsq t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs
    rw [max_eq_left hs.le]

/-- `spos'` is the derivative of `spos`. -/
theorem hasDerivAt_spos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : HasDerivAt (spos ε) (spos' ε t) t := by
  have h0 : max t 0 ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_max_sq t).add_const (ε ^ 2)).sqrt h0).sub_const ε
  rwa [mul_div_mul_left _ _ two_ne_zero] at h

/-- `spos'` is continuous. -/
theorem continuous_spos' {ε : ℝ} (hε : 0 < ε) : Continuous (spos' ε) := by
  have hm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  refine hm.div ((hm.pow 2).add continuous_const).sqrt fun t => ?_
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- `|spos'| ≤ 1`. -/
theorem abs_spos'_le (ε t : ℝ) : |spos' ε t| ≤ 1 := by
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  rw [spos', abs_of_nonneg (div_nonneg h0 (Real.sqrt_nonneg _))]
  exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.sqrt_nonneg _)

/-- `spos ε 0 = 0`. -/
theorem spos_zero {ε : ℝ} (hε : 0 ≤ ε) : spos ε 0 = 0 := by
  simp [spos, Real.sqrt_sq hε]

/-- `|spos ε t| ≤ |t|`. -/
theorem abs_spos_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |spos ε t| ≤ |t| := by
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have h1 : ε ≤ √(max t 0 ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have h2 : √(max t 0 ^ 2 + ε ^ 2) ≤ max t 0 + ε :=
    Real.sqrt_le_iff.2 ⟨add_nonneg h0 hε, by nlinarith [mul_nonneg h0 hε]⟩
  have h3 : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
  rw [spos, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- `spos ε t → max t 0` as `ε → 0`. -/
theorem tendsto_spos (t : ℝ) :
    Tendsto (fun k : ℕ => spos (1 / ((k : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  have hc : Continuous fun ε : ℝ => spos ε t := by unfold spos; fun_prop
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : spos 0 t = max t 0 := by simp [spos, Real.sqrt_sq (le_max_right t 0)]
  rwa [h0] at h

/-- `spos' ε t → 1_{t > 0}` as `ε → 0`. -/
theorem tendsto_spos' (t : ℝ) :
    Tendsto (fun k : ℕ => spos' (1 / ((k : ℝ) + 1)) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  split_ifs with h
  · have hc : ContinuousAt (fun ε : ℝ => spos' ε t) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [max_eq_left h.le, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h.le]
      exact h.ne'
    have h1 := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h0 : spos' 0 t = 1 := by
      rw [spos', max_eq_left h.le, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h.le,
        div_self h.ne']
    rwa [h0] at h1
  · refine tendsto_const_nhds.congr fun k => ?_
    rw [spos', max_eq_right (not_lt.1 h), zero_div]

/-- The positive part of a real function in `H¹`, with its weak derivative. -/
theorem posPart_weak (u : H1Fun n) (f : Pos n → ℝ) (hf : ∀ x, u.ψ x = f x) (j : Fin n)
    (b : Fin 3) :
    MemLp (fun x => ((max (f x) 0 : ℝ) : ℂ)) 2 volume ∧
      MemLp (fun x => if 0 < f x then u.grad j b x else 0) 2 volume ∧
      HasWeakPartial (fun x => ((max (f x) 0 : ℝ) : ℂ))
        (fun x => if 0 < f x then u.grad j b x else 0) j b := by
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have H := fun k : ℕ => chain u f hf (hasDerivAt_spos (hε k)) (continuous_spos' (hε k))
    (abs_spos'_le _) (spos_zero (hε k).le) j b
  have hfe : f = fun x => (u.ψ x).re := funext fun x => by rw [hf, Complex.ofReal_re]
  have hfm : AEStronglyMeasurable f volume := by
    rw [hfe]
    exact Complex.continuous_re.comp_aestronglyMeasurable u.ψ_memLp.aestronglyMeasurable
  have mp : MemLp (fun x => ((max (f x) 0 : ℝ) : ℂ)) 2 volume := by
    refine u.ψ_memLp.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hfm))
      (.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, hf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  set g : Pos n → ℂ := fun x => if 0 < f x then u.grad j b x else 0 with hg
  set g' : Pos n → ℂ := fun x => (((if 0 < f x then 1 else 0) * (u.grad j b x).re : ℝ) : ℂ)
    with hg'
  have e : g' =ᵐ[volume] g := by
    filter_upwards [grad_ae_re u f hf j b] with x hx
    simp only [hg, hg']
    split_ifs
    · rw [one_mul, ← hx]
    · rw [zero_mul, Complex.ofReal_zero]
  have mg : MemLp g' 2 volume := by
    have hs : AEStronglyMeasurable g' volume := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => (H k).2.1.aestronglyMeasurable)
        (.of_forall fun x => ?_)
      exact (Complex.continuous_ofReal.tendsto _).comp ((tendsto_spos' (f x)).mul_const _)
    refine (u.grad_memLp j b).mono hs (.of_forall fun x => ?_)
    simp only [hg']
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (Complex.abs_re_le_norm _)
    split_ifs <;> simp
  refine ⟨mp, mg.ae_eq e, HasWeakPartial.congr_ae ?_ (ae_eq_refl _) e⟩
  refine hasWeakPartial_of_tendsto (fun k => (H k).1) (fun k => (H k).2.1) mp mg
    (fun k => (H k).2.2) ?_ ?_
  · refine tendsto_eLpNorm_two_of_dominated (b := fun x => (2 : ℝ) * ‖u.ψ x‖)
      (u.ψ_memLp.norm.const_mul 2)
      (fun k => (H k).1.aestronglyMeasurable.sub mp.aestronglyMeasurable)
      (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · simp only [Pi.sub_apply]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hf,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg zero_le_two (abs_nonneg (f x)))]
      refine (abs_sub _ _).trans ?_
      rw [two_mul]
      refine add_le_add (abs_spos_le (hε k).le _) ?_
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · have h := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_spos (f x))).sub_const
        ((max (f x) 0 : ℝ) : ℂ)
      rwa [sub_self] at h
  · refine tendsto_eLpNorm_two_of_dominated (b := fun x => (2 : ℝ) * ‖u.grad j b x‖)
      ((u.grad_memLp j b).norm.const_mul 2)
      (fun k => (H k).2.1.aestronglyMeasurable.sub mg.aestronglyMeasurable)
      (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · simp only [Pi.sub_apply, hg']
      rw [← Complex.ofReal_sub, ← sub_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg (u.grad j b x)))]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (Complex.abs_re_le_norm _) (abs_nonneg _)
        zero_le_two
      refine (add_le_add (abs_spos'_le _ _) ?_).trans_eq one_add_one_eq_two
      split_ifs <;> simp
    · have h := ((Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_spos' (f x)).mul_const (u.grad j b x).re)).sub_const (g' x)
      simp only [hg'] at h ⊢
      rwa [sub_self] at h

end Results.Exchange.RealSob

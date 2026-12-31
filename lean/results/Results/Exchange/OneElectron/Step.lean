import Results.Exchange.Defs

/-! Package B13, helpers: derivatives of the step `σ`, the cusp `ϑ` and `(x₊)²`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ContDiff

namespace Results.Exchange.OneE

/-- `k` is `C²` at `x`, with first derivative `k1` and second derivative `k2`. -/
structure D2 (k : ℝ → ℝ) (x k1 k2 : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 k x
  d1 : deriv k x = k1
  d2 : deriv (deriv k) x = k2

/-- `D2` from derivatives on an open set. -/
theorem D2.of_open {k k1 k2 : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, HasDerivAt k (k1 x) x) (h2 : ∀ x ∈ s, HasDerivAt k1 (k2 x) x)
    (h3 : ContinuousOn k2 s) {x : ℝ} (hx : x ∈ s) : D2 k x (k1 x) (k2 x) := by
  have a1 : ContDiffOn ℝ 1 k1 s := by
    have : ContDiffOn ℝ (0 + 1) k1 s := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.2 (h3.congr fun y hy => (h2 y hy).deriv)
    simpa using this
  have a2 : ContDiffOn ℝ 2 k s := by
    have : ContDiffOn ℝ (1 + 1) k s := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact a1.congr fun y hy => (h1 y hy).deriv
    rwa [one_add_one_eq_two] at this
  refine ⟨a2.contDiffAt (hs.mem_nhds hx), (h1 x hx).deriv, ?_⟩
  have e : deriv k =ᶠ[𝓝 x] k1 := by
    filter_upwards [hs.mem_nhds hx] with y hy using (h1 y hy).deriv
  rw [e.deriv_eq]
  exact (h2 x hx).deriv

/-- Gluing two differentiable functions with the same value and derivative. -/
theorem glue {f g : ℝ → ℝ} {c d : ℝ} (hf : HasDerivAt f d c) (hg : HasDerivAt g d c)
    (h : f c = g c) : HasDerivAt (fun x => if x ≤ c then f x else g x) d c := by
  have h1 : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun x hx => ite_eq_left (mem_Iic.1 hx)) (ite_eq_left le_rfl)
  have h2 : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Ici c) c := by
    refine hg.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [h])
    split_ifs with h'
    · have : x = c := le_antisymm h' hx
      rw [this, h]
    · rfl
  have := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- The clamp of `t` to `[0, 1]`. -/
def clamp (t : ℝ) : ℝ := max 0 (min t 1)
/-- `σ'`. -/
def sig1 (t : ℝ) : ℝ := 30 * clamp t ^ 2 * (1 - clamp t) ^ 2
/-- `σ''`. -/
def sig2 (t : ℝ) : ℝ := 60 * clamp t * (1 - clamp t) * (1 - 2 * clamp t)

/-- `clamp` takes values in `[0,1]`. -/
theorem clamp_mem (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
/-- `clamp` below `0`. -/
theorem clamp_of_le {t : ℝ} (h : t ≤ 0) : clamp t = 0 :=
  max_eq_left (le_trans (min_le_left _ _) h)
/-- `clamp` above `1`. -/
theorem clamp_of_ge {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := by
  rw [clamp, min_eq_right h, max_eq_right zero_le_one]
/-- `clamp` inside `[0,1]`. -/
theorem clamp_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp t = t := by
  rw [clamp, min_eq_left h1, max_eq_right h0]

/-- The derivative of `σ`. -/
theorem hasDerivAt_sig (t : ℝ) : HasDerivAt sig (sig1 t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 * (10 - 15 * x + 6 * x ^ 2))
      (30 * x ^ 2 * (1 - x) ^ 2) x := by
    intro x
    have := (hasDerivAt_pow 3 x).mul
      (((hasDerivAt_const x (10 : ℝ)).sub ((hasDerivAt_id x).const_mul 15)).add
        ((hasDerivAt_pow 2 x).const_mul 6))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, id]; push_cast; ring
  rcases lt_trichotomy t 0 with h | h | h
  · have e : sig =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [sig, (mem_Iio.1 hx).le]
    have : sig1 t = 0 := by simp [sig1, clamp_of_le h.le]
    rw [this]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    have e : sig =ᶠ[𝓝 (0 : ℝ)]
        fun x => if x ≤ 0 then (0 : ℝ) else x ^ 3 * (10 - 15 * x + 6 * x ^ 2) := by
      filter_upwards [Iio_mem_nhds (zero_lt_one' ℝ)] with x hx
      simp [sig, not_le.2 (mem_Iio.1 hx)]
    have : sig1 0 = 0 := by simp [sig1, clamp_of_le le_rfl]
    rw [this]
    refine (glue (hasDerivAt_const 0 (0 : ℝ)) ?_ (by simp)).congr_of_eventuallyEq e
    simpa using hp 0
  rcases lt_trichotomy t 1 with h' | h' | h'
  · have e : sig =ᶠ[𝓝 t] fun x => x ^ 3 * (10 - 15 * x + 6 * x ^ 2) := by
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      simp [sig, not_le.2 hx.1, not_le.2 hx.2]
    have : sig1 t = 30 * t ^ 2 * (1 - t) ^ 2 := by simp [sig1, clamp_of_mem h.le h'.le]
    rw [this]; exact (hp t).congr_of_eventuallyEq e
  · subst h'
    have e : sig =ᶠ[𝓝 (1 : ℝ)]
        fun x => if x ≤ 1 then x ^ 3 * (10 - 15 * x + 6 * x ^ 2) else (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with x hx
      have hx0 : ¬ x ≤ 0 := not_le.2 (mem_Ioi.1 hx)
      rcases lt_trichotomy x 1 with h1 | h1 | h1
      · simp [sig, hx0, not_le.2 h1, h1.le]
      · subst h1; norm_num [sig]
      · simp [sig, hx0, h1.le, not_le.2 h1]
    have : sig1 1 = 0 := by simp [sig1, clamp_of_ge le_rfl]
    rw [this]
    refine (glue ?_ (hasDerivAt_const 1 (1 : ℝ)) (by norm_num)).congr_of_eventuallyEq e
    simpa using hp 1
  · have e : sig =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with x hx
      have hx1 : 1 ≤ x := (mem_Ioi.1 hx).le
      have hx0 : ¬ x ≤ 0 := not_le.2 (lt_of_lt_of_le zero_lt_one hx1)
      simp [sig, hx0, hx1]
    have : sig1 t = 0 := by simp [sig1, clamp_of_ge h'.le]
    rw [this]; exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq e

/-- The derivative of `σ'`. -/
theorem hasDerivAt_sig1 (t : ℝ) : HasDerivAt sig1 (sig2 t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2)
      (60 * x * (1 - x) * (1 - 2 * x)) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul 30).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, id]; push_cast; ring
  rcases lt_trichotomy t 0 with h | h | h
  · have e : sig1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [sig1, clamp_of_le (mem_Iio.1 hx).le]
    have : sig2 t = 0 := by simp [sig2, clamp_of_le h.le]
    rw [this]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    have e : sig1 =ᶠ[𝓝 (0 : ℝ)]
        fun x => if x ≤ 0 then (0 : ℝ) else 30 * x ^ 2 * (1 - x) ^ 2 := by
      filter_upwards [Iio_mem_nhds (zero_lt_one' ℝ)] with x hx
      split_ifs with h0
      · simp [sig1, clamp_of_le h0]
      · simp [sig1, clamp_of_mem (not_le.1 h0).le (mem_Iio.1 hx).le]
    have : sig2 0 = 0 := by simp [sig2, clamp_of_le le_rfl]
    rw [this]
    refine (glue (hasDerivAt_const 0 (0 : ℝ)) ?_ (by simp)).congr_of_eventuallyEq e
    simpa using hp 0
  rcases lt_trichotomy t 1 with h' | h' | h'
  · have e : sig1 =ᶠ[𝓝 t] fun x => 30 * x ^ 2 * (1 - x) ^ 2 := by
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      simp [sig1, clamp_of_mem hx.1.le hx.2.le]
    have : sig2 t = 60 * t * (1 - t) * (1 - 2 * t) := by simp [sig2, clamp_of_mem h.le h'.le]
    rw [this]; exact (hp t).congr_of_eventuallyEq e
  · subst h'
    have e : sig1 =ᶠ[𝓝 (1 : ℝ)]
        fun x => if x ≤ 1 then 30 * x ^ 2 * (1 - x) ^ 2 else (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with x hx
      split_ifs with h1
      · simp [sig1, clamp_of_mem (mem_Ioi.1 hx).le h1]
      · simp [sig1, clamp_of_ge (not_le.1 h1).le]
    have : sig2 1 = 0 := by simp [sig2, clamp_of_ge le_rfl]
    rw [this]
    refine (glue ?_ (hasDerivAt_const 1 (0 : ℝ)) (by norm_num)).congr_of_eventuallyEq e
    simpa using hp 1
  · have e : sig1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with x hx
      simp [sig1, clamp_of_ge (mem_Ioi.1 hx).le]
    have : sig2 t = 0 := by simp [sig2, clamp_of_ge h'.le]
    rw [this]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e

/-- `clamp` is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)
/-- `σ'` is continuous. -/
theorem continuous_sig1 : Continuous sig1 :=
  ((continuous_clamp.pow 2).const_mul 30).mul ((continuous_const.sub continuous_clamp).pow 2)
/-- `σ''` is continuous. -/
theorem continuous_sig2 : Continuous sig2 :=
  ((continuous_clamp.const_mul 60).mul (continuous_const.sub continuous_clamp)).mul
    (continuous_const.sub (continuous_clamp.const_mul 2))
/-- `σ` is continuous. -/
theorem continuous_sig : Continuous sig :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_sig t).continuousAt

/-- `σ` below `0`. -/
theorem sig_of_le {t : ℝ} (h : t ≤ 0) : sig t = 0 := by simp [sig, h]
/-- `σ` above `1`. -/
theorem sig_of_ge {t : ℝ} (h : 1 ≤ t) : sig t = 1 := by
  simp [sig, h, not_le.2 (lt_of_lt_of_le zero_lt_one h)]

/-- `σ` in terms of the clamp. -/
theorem sig_eq_clamp (t : ℝ) :
    sig t = clamp t ^ 3 * (10 - 15 * clamp t + 6 * clamp t ^ 2) := by
  rcases le_or_gt t 0 with h | h
  · simp [sig_of_le h, clamp_of_le h]
  rcases le_or_gt 1 t with h' | h'
  · rw [sig_of_ge h', clamp_of_ge h']; norm_num
  · simp [sig, not_le.2 h, not_le.2 h', clamp_of_mem h.le h'.le]

/-- `σ` is at least the cube of the clamp. -/
theorem cube_le_sig (t : ℝ) : clamp t ^ 3 ≤ sig t := by
  rw [sig_eq_clamp]
  obtain ⟨h0, h1⟩ := clamp_mem t
  have : 1 ≤ 10 - 15 * clamp t + 6 * clamp t ^ 2 := by nlinarith [sq_nonneg (clamp t - 1)]
  calc clamp t ^ 3 = clamp t ^ 3 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (pow_nonneg h0 3)

/-- `0 ≤ σ ≤ 1`. -/
theorem sig_mem (t : ℝ) : 0 ≤ sig t ∧ sig t ≤ 1 := by
  obtain ⟨h0, h1⟩ := clamp_mem t
  refine ⟨le_trans (pow_nonneg h0 3) (cube_le_sig t), ?_⟩
  rw [sig_eq_clamp]
  have hq : 0 ≤ 6 * clamp t ^ 2 + 3 * clamp t + 1 := by positivity
  have : 0 ≤ (1 - clamp t) ^ 3 * (6 * clamp t ^ 2 + 3 * clamp t + 1) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 h1) 3) hq
  nlinarith

/-- `0 ≤ σ' ≤ 2`. -/
theorem sig1_mem (t : ℝ) : 0 ≤ sig1 t ∧ sig1 t ≤ 2 := by
  obtain ⟨h0, h1⟩ := clamp_mem t
  unfold sig1
  refine ⟨by positivity, ?_⟩
  have h2 : clamp t * (1 - clamp t) ≤ 1 / 4 := by nlinarith [sq_nonneg (clamp t - 1 / 2)]
  have h3 : 0 ≤ clamp t * (1 - clamp t) := mul_nonneg h0 (sub_nonneg.2 h1)
  nlinarith

/-- `|σ''| ≤ 6`. -/
theorem abs_sig2_le (t : ℝ) : |sig2 t| ≤ 6 := by
  obtain ⟨h0, h1⟩ := clamp_mem t
  unfold sig2
  set p := clamp t
  have h2 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h3 : 0 ≤ p * (1 - p) := mul_nonneg h0 (sub_nonneg.2 h1)
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : (60 * p * (1 - p) * (1 - 2 * p)) ^ 2
      = 3600 * ((p * (1 - p)) ^ 2 * (1 - 4 * (p * (1 - p)))) := by ring
  have h6 : (p * (1 - p)) ^ 2 * (1 - 4 * (p * (1 - p))) ≤ 1 / 108 := by
    have : 0 ≤ 4 * (p * (1 - p) - 1 / 6) ^ 2 * (p * (1 - p) + 1 / 12) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  rw [e]; linarith

/-- The comparison used in the transition zone of `k_e`. -/
theorem sig1_le {m : ℝ} (hm : (10 : ℝ) ^ 12 ≤ m) (t : ℝ) :
    sig1 t ≤ 1 / 12800 * (m * sig t + 1 / 10) := by
  obtain ⟨h0, h1⟩ := clamp_mem t
  have hc := cube_le_sig t
  have h2 : sig1 t ≤ 30 * clamp t ^ 2 := by
    unfold sig1
    have : (1 - clamp t) ^ 2 ≤ 1 := by
      have := mul_nonneg h0 (by linarith : 0 ≤ 2 - clamp t)
      nlinarith
    calc _ ≤ 30 * clamp t ^ 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have hs : 0 ≤ sig t := (sig_mem t).1
  rcases le_or_gt (clamp t) (1 / 10000) with h | h
  · have : clamp t ^ 2 ≤ (1 / 10000) ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith [mul_nonneg hm0 hs]
  · have h3 : (10 : ℝ) ^ 8 ≤ m * clamp t := by
      have := mul_le_mul hm h.le (by norm_num) hm0
      norm_num at this ⊢; linarith
    have h4 : 10 ^ 8 * clamp t ^ 2 ≤ m * sig t := by
      have h5 : m * clamp t * clamp t ^ 2 ≤ m * sig t := by
        have := mul_le_mul_of_nonneg_left hc hm0
        calc m * clamp t * clamp t ^ 2 = m * clamp t ^ 3 := by ring
          _ ≤ _ := this
      exact le_trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) h5
    nlinarith [sq_nonneg (clamp t)]

/-- `ϑ'`. -/
def cusp1 (t : ℝ) : ℝ := if t ≤ 1 then 1 - 3 * t ^ 2 + 2 * t ^ 3 else 0
/-- `ϑ''`. -/
def cusp2 (t : ℝ) : ℝ := if t ≤ 1 then -6 * t + 6 * t ^ 2 else 0

/-- The derivative of `ϑ`. -/
theorem hasDerivAt_cusp (t : ℝ) : HasDerivAt cusp (cusp1 t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - x ^ 3 + x ^ 4 / 2)
      (1 - 3 * x ^ 2 + 2 * x ^ 3) x := by
    intro x
    have := ((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).add
      ((hasDerivAt_pow 4 x).div_const 2)
    refine this.congr_deriv ?_
    push_cast; ring
  have e : cusp = fun x => if x ≤ 1 then x - x ^ 3 + x ^ 4 / 2 else 1 / 2 := rfl
  rcases lt_trichotomy t 1 with h | h | h
  · have e' : cusp =ᶠ[𝓝 t] fun x => x - x ^ 3 + x ^ 4 / 2 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [cusp, (mem_Iio.1 hx).le]
    rw [cusp1, ite_eq_left h.le]; exact (hp t).congr_of_eventuallyEq e'
  · subst h
    have : cusp1 1 = 0 := by norm_num [cusp1]
    rw [this, e]
    refine glue ?_ (hasDerivAt_const 1 (1 / 2 : ℝ)) (by norm_num)
    exact (hp 1).congr_deriv (by norm_num)
  · have e' : cusp =ᶠ[𝓝 t] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp [cusp, not_le.2 (mem_Ioi.1 hx)]
    rw [cusp1, ite_eq_right (not_le.2 h)]
    exact (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq e'

/-- The derivative of `ϑ'`. -/
theorem hasDerivAt_cusp1 (t : ℝ) : HasDerivAt cusp1 (cusp2 t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - 3 * x ^ 2 + 2 * x ^ 3)
      (-6 * x + 6 * x ^ 2) x := by
    intro x
    have := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
      ((hasDerivAt_pow 3 x).const_mul 2)
    refine this.congr_deriv ?_
    push_cast; ring
  have e : cusp1 = fun x => if x ≤ 1 then 1 - 3 * x ^ 2 + 2 * x ^ 3 else 0 := rfl
  rcases lt_trichotomy t 1 with h | h | h
  · have e' : cusp1 =ᶠ[𝓝 t] fun x => 1 - 3 * x ^ 2 + 2 * x ^ 3 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [cusp1, (mem_Iio.1 hx).le]
    rw [cusp2, ite_eq_left h.le]; exact (hp t).congr_of_eventuallyEq e'
  · subst h
    have : cusp2 1 = 0 := by norm_num [cusp2]
    rw [this, e]
    refine glue ?_ (hasDerivAt_const 1 (0 : ℝ)) (by norm_num)
    exact (hp 1).congr_deriv (by norm_num)
  · have e' : cusp1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp [cusp1, not_le.2 (mem_Ioi.1 hx)]
    rw [cusp2, ite_eq_right (not_le.2 h)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e'

/-- `ϑ''` is continuous. -/
theorem continuous_cusp2 : Continuous cusp2 := by
  unfold cusp2
  exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    (fun x hx => by subst hx; norm_num)

/-- `ϑ` is `C²`. -/
theorem d2_cusp (t : ℝ) : D2 cusp t (cusp1 t) (cusp2 t) :=
  D2.of_open isOpen_univ (fun x _ => hasDerivAt_cusp x) (fun x _ => hasDerivAt_cusp1 x)
    continuous_cusp2.continuousOn (mem_univ t)

/-- `σ` is `C²`. -/
theorem d2_sig (t : ℝ) : D2 sig t (sig1 t) (sig2 t) :=
  D2.of_open isOpen_univ (fun x _ => hasDerivAt_sig x) (fun x _ => hasDerivAt_sig1 x)
    continuous_sig2.continuousOn (mem_univ t)

/-- `ϑ'` and `ϑ''` on `[0, ∞)`. -/
theorem cusp12_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cusp1 t ∧ cusp1 t ≤ 1 ∧ -(3 / 2) ≤ cusp2 t ∧ cusp2 t ≤ 0 := by
  unfold cusp1 cusp2
  split_ifs with h
  · have e : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have h1 : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e]; exact mul_nonneg (sq_nonneg _) (by linarith)
    · nlinarith
    · nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith
  · norm_num

/-- `(x₊)²` has derivative `2x₊`. -/
theorem hasDerivAt_psq (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
  have e : (fun x : ℝ => max x 0 ^ 2) = fun x => if x ≤ 0 then 0 else x ^ 2 := by
    funext y
    split_ifs with h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left (not_le.1 h).le]
  rcases lt_trichotomy x 0 with h | h | h
  · have e' : (fun x : ℝ => max x 0 ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [max_eq_right (mem_Iio.1 hy).le]; ring
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e'
  · subst h
    rw [e, max_self, mul_zero]
    refine glue (hasDerivAt_const 0 (0 : ℝ)) ?_ (by norm_num)
    exact (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
  · have e' : (fun x : ℝ => max x 0 ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [max_eq_left (mem_Ioi.1 hy).le]
    rw [max_eq_left h.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).congr_of_eventuallyEq e'

end Results.Exchange.OneE

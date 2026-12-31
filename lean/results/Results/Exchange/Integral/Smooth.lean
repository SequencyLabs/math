import Results.Exchange.Integral.Basic

/-! `h` is twice continuously differentiable where both moving electrons are far from both
nuclei.  (Only this case is needed for package B22.) -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Integral

variable {n : ℕ}

/-- `C²` from two derivatives, the second one continuous. -/
theorem contDiffOn_two {f f₁ f₂ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, HasDerivAt f (f₁ x) x) (h2 : ∀ x ∈ s, HasDerivAt f₁ (f₂ x) x)
    (h3 : ContinuousOn f₂ s) : ContDiffOn ℝ 2 f s := by
  have k : ∀ (g g₁ : ℝ → ℝ) (m : ℕ), (∀ x ∈ s, HasDerivAt g (g₁ x) x) →
      ContDiffOn ℝ (m : ℕ) g₁ s → ContDiffOn ℝ (m + 1 : ℕ) g s := by
    intro g g₁ m hg hg₁
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hg x hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact hg₁.congr fun x hx => (hg x hx).deriv
  have a0 : ContDiffOn ℝ (0 : ℕ) f₂ s := by
    rw [Nat.cast_zero, contDiffOn_zero]; exact h3
  exact k f f₁ 1 h1 (k f₁ f₂ 0 h2 a0)

/-- The residence function is `C²` on the positive half line. -/
theorem contDiffAt_tau {R r : ℝ} (hR : 5 ≤ R) (hr : 0 < r) : ContDiffAt ℝ 2 (tau R) r := by
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (tau R) (tau1 R x) x :=
    fun x hx => (tau_deriv hR hx).1
  have h2 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (tau1 R)
      (2 * tau1 R x - 2 * tau1 R x / x - 2 * (wR R x - cR R)) x :=
    fun x hx => (tau_deriv hR hx).2
  have c1 : ContinuousOn (tau1 R) (Set.Ioi 0) :=
    fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have w : Continuous (wR R) := by unfold wR; fun_prop
  have h3 : ContinuousOn (fun x => 2 * tau1 R x - 2 * tau1 R x / x - 2 * (wR R x - cR R))
      (Set.Ioi 0) := by
    refine ((continuousOn_const.mul c1).sub ?_).sub
      (continuousOn_const.mul (w.continuousOn.sub continuousOn_const))
    exact (continuousOn_const.mul c1).div continuousOn_id fun x hx => ne_of_gt hx
  exact (contDiffOn_two isOpen_Ioi h1 h2 h3).contDiffAt (Ioi_mem_nhds hr)

/-- `G` is `C²`. -/
theorem contDiffAt_Gf {a q : ℝ} (ha : 0 < a) (hq : |q| < a) : ContDiffAt ℝ 2 (Gf a) q := by
  set s : Set ℝ := Set.Ioo (-a) a with hs
  have hmem : ∀ x ∈ s, |x| < a := fun x hx => abs_lt.2 hx
  have pos : ∀ x ∈ s, 0 < a - |x| := fun x hx => sub_pos.2 (hmem x hx)
  have h2 : ∀ x ∈ s, HasDerivAt (fun y => -y / (2 * a * (a - |y|)))
      (-(1 / (2 * (a - |x|) ^ 2))) x := by
    intro x hx
    have p := pos x hx
    have ha' : a ≠ 0 := ha.ne'
    rcases lt_trichotomy x 0 with h | h | h
    · have h4 : a + x ≠ 0 := by
        have : 0 < a + x := by rw [abs_of_neg h] at p; linarith
        exact this.ne'
      have hd : HasDerivAt (fun y => -y / (2 * a * (a + y)))
          ((-1 * (2 * a * (a + x)) - -x * (2 * a * 1)) / (2 * a * (a + x)) ^ 2) x :=
        (hasDerivAt_id x).neg.div (((hasDerivAt_id x).const_add a).const_mul (2 * a))
          (mul_ne_zero (mul_ne_zero two_ne_zero ha') h4)
      have he : (fun y => -y / (2 * a * (a - |y|))) =ᶠ[𝓝 x]
          fun y => -y / (2 * a * (a + y)) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        rw [abs_of_neg hy, sub_neg_eq_add]
      refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
      rw [abs_of_neg h, sub_neg_eq_add]; field_simp; ring
    · subst h
      rw [hasDerivAt_iff_tendsto_slope]
      have t : Tendsto (fun y : ℝ => -(1 / (2 * a * (a - |y|)))) (𝓝[≠] 0)
          (𝓝 (-(1 / (2 * (a - |(0 : ℝ)|) ^ 2)))) := by
        have c : ContinuousAt (fun y : ℝ => -(1 / (2 * a * (a - |y|)))) 0 := by
          have cd : Continuous fun y : ℝ => 2 * a * (a - |y|) :=
            continuous_const.mul (continuous_const.sub continuous_abs)
          refine (continuousAt_const.div cd.continuousAt ?_).neg
          rw [abs_zero, sub_zero]; positivity
        have e : -(1 / (2 * a * (a - |(0 : ℝ)|))) = -(1 / (2 * (a - |(0 : ℝ)|) ^ 2)) := by
          rw [abs_zero, sub_zero, sq, ← mul_assoc]
        exact e ▸ c.tendsto.mono_left nhdsWithin_le_nhds
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      rw [slope_def_field, neg_zero, zero_div, sub_zero, sub_zero]
      field_simp
    · have h4 : a - x ≠ 0 := by
        have : 0 < a - x := by rwa [abs_of_pos h] at p
        exact this.ne'
      have hd : HasDerivAt (fun y => -y / (2 * a * (a - y)))
          ((-1 * (2 * a * (a - x)) - -x * (2 * a * (-1))) / (2 * a * (a - x)) ^ 2) x :=
        (hasDerivAt_id x).neg.div (((hasDerivAt_id x).const_sub a).const_mul (2 * a))
          (mul_ne_zero (mul_ne_zero two_ne_zero ha') h4)
      have he : (fun y => -y / (2 * a * (a - |y|))) =ᶠ[𝓝 x]
          fun y => -y / (2 * a * (a - y)) := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        rw [abs_of_pos hy]
      refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
      rw [abs_of_pos h]; field_simp; ring
  have h3 : ContinuousOn (fun x : ℝ => -(1 / (2 * (a - |x|) ^ 2))) s := by
    have cd : Continuous fun y : ℝ => 2 * (a - |y|) ^ 2 :=
      continuous_const.mul ((continuous_const.sub continuous_abs).pow 2)
    refine (continuousOn_const.div cd.continuousOn fun x hx => ?_).neg
    exact (mul_pos two_pos (pow_pos (pos x hx) 2)).ne'
  exact (contDiffOn_two isOpen_Ioo (fun x hx => hasDerivAt_Gf ha (hmem x hx)) h2
    h3).contDiffAt (Ioo_mem_nhds (abs_lt.1 hq).1 (abs_lt.1 hq).2)

/-- `f` is positive on `[0, ∞)`. -/
theorem frep_pos {z : ℝ} (hz : 0 ≤ z) : 0 < frep z := by
  obtain ⟨A, hA, h⟩ := frep_size
  refine lt_of_lt_of_le ?_ (h z hz).1
  exact mul_pos (inv_pos.2 hA) (Real.sqrt_pos.2 (by linarith))

/-- `h` is `C²` at a configuration far from the nuclei. -/
theorem hfun_smooth {C : Fin n → E3} {a : ℝ} {p q : Fin n} {x : Pos n} (ha : 0 < a)
    (hR : 5 ≤ R0 a) (he : ‖ax C a p q‖ = 1)
    (hp : 2 * R0 a < ‖x p - C p‖) (hq : 2 * R0 a < ‖x q - C q‖)
    (hRp : x p - C q ≠ 0) (hRq : x q - C p ≠ 0) (hδ : x q - x p ≠ 0)
    (p₁ : 0 < 1 + (‖x p - C q‖ - ‖x p - C p‖ + a))
    (p₂ : 0 < 1 + (‖x q - C p‖ - ‖x q - C q‖ + a))
    (hτ : |tau (R0 a) ‖x p - C p‖ - tau (R0 a) ‖x q - C q‖| < a) :
    ContDiffAt ℝ 2 (hfun C a p q) x := by
  have hR0 : 0 < R0 a := by linarith
  have h2a : (0 : ℝ) < 1 + 2 * a := by linarith
  have cp : ∀ (i : Fin n) (c : E3), ContDiffAt ℝ 2 (fun y : Pos n => y i - c) x := by
    intro i c
    have h : ContDiffAt ℝ 2 (fun y : Pos n => y i) x := contDiffAt_pi.1 contDiffAt_id i
    exact h.sub contDiffAt_const
  have nz : ∀ w : E3, 2 * R0 a < ‖w‖ → w ≠ 0 := by
    intro w hw h
    rw [h, norm_zero] at hw
    linarith
  have n1 := (cp p (C p)).norm ℝ (nz _ hp)
  have n2 := (cp q (C q)).norm ℝ (nz _ hq)
  have n3 := (cp p (C q)).norm ℝ hRp
  have n4 := (cp q (C p)).norm ℝ hRq
  have cd : ContDiffAt ℝ 2 (fun y : Pos n => y q - y p) x := by
    have h1 : ContDiffAt ℝ 2 (fun y : Pos n => y q) x := contDiffAt_pi.1 contDiffAt_id q
    have h2 : ContDiffAt ℝ 2 (fun y : Pos n => y p) x := contDiffAt_pi.1 contDiffAt_id p
    exact h1.sub h2
  have nξ : ContDiffAt ℝ 2 (fun y : Pos n => ‖y q - y p‖
      + inner ℝ (y q - y p) (ax C a p q)) x :=
    (cd.norm ℝ hδ).add (cd.inner ℝ contDiffAt_const)
  have hξ0 : 0 ≤ ‖x q - x p‖ + inner ℝ (x q - x p) (ax C a p q) := by
    have h1 := abs_real_inner_le_norm (x q - x p) (ax C a p q)
    rw [he, mul_one] at h1
    have := (abs_le.1 h1).1
    linarith
  have T1 : ContDiffAt ℝ 2 (fun y : Pos n => tau (R0 a) ‖y p - C p‖) x :=
    (contDiffAt_tau hR (by linarith)).comp x n1
  have T2 : ContDiffAt ℝ 2 (fun y : Pos n => tau (R0 a) ‖y q - C q‖) x :=
    (contDiffAt_tau hR (by linarith)).comp x n2
  have G : ContDiffAt ℝ 2 (fun y : Pos n => Gf a (tau (R0 a) ‖y p - C p‖
      - tau (R0 a) ‖y q - C q‖)) x :=
    ContDiffAt.comp (g := Gf a) x (contDiffAt_Gf ha hτ) (T1.sub T2)
  have F : ContDiffAt ℝ 2 (fun y : Pos n => Fpq a (tau (R0 a) ‖y p - C p‖)
      (tau (R0 a) ‖y q - C q‖)) x := by
    simp only [Fpq_eq]
    exact ((T1.add T2).neg.div_const _).add G
  have f0 : ContDiffAt ℝ 2 (fun y : Pos n => frep (‖y q - y p‖
      + inner ℝ (y q - y p) (ax C a p q))) x :=
    ContDiffAt.comp (g := frep) x (contDiff_frep.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) nξ
  have L0 := (f0.div_const (frep (2 * a))).log
    (div_pos (frep_pos hξ0) (frep_pos (by linarith))).ne'
  have L1 : ContDiffAt ℝ 2 (fun y : Pos n => Real.log ((1 + (‖y p - C q‖ - ‖y p - C p‖ + a))
      / (1 + 2 * a))) x :=
    (((contDiffAt_const.add ((n3.sub n1).add contDiffAt_const))).div_const _).log
      (div_pos p₁ h2a).ne'
  have L2 : ContDiffAt ℝ 2 (fun y : Pos n => Real.log ((1 + (‖y q - C p‖ - ‖y q - C q‖ + a))
      / (1 + 2 * a))) x :=
    (((contDiffAt_const.add ((n4.sub n2).add contDiffAt_const))).div_const _).log
      (div_pos p₂ h2a).ne'
  have H := ((L0.sub L1).sub L2).add F
  refine H.congr_of_eventuallyEq ?_
  have ev : ∀ (i : Fin n), 2 * R0 a < ‖x i - C i‖ → ∀ᶠ y : Pos n in 𝓝 x,
      2 * R0 a < ‖y i - C i‖ := by
    intro i hi
    have c : Continuous fun y : Pos n => ‖y i - C i‖ := by fun_prop
    exact c.continuousAt.eventually (eventually_gt_nhds hi)
  filter_upwards [ev p hp, ev q hq] with y y1 y2
  exact hfun_eq hR0 y1.le y2.le

end Results.Exchange.Integral

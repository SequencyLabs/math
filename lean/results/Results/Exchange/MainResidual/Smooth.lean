import Results.Exchange.MainResidual.Geometry

/-! `h` and the corrector are `C²` where they are used. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange

namespace MR

variable {n : ℕ}

/-- `G` is `C²` on `|q| < a`. -/
theorem contDiffAt_Gq {a q : ℝ} (ha : 0 < a) (hq : |q| < a) : ContDiffAt ℝ 2 (Gq a) q := by
  have h : ContDiffAt ℝ 2 (fun x => Fpq a x 0 + x / (2 * a)) q :=
    (contDiffAt_Fpq ha (by rwa [sub_zero])).add (contDiffAt_id.div_const _)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [Fpq_eq, sub_zero, add_zero]
  ring

/-- `F` is `C²` in both variables. -/
theorem contDiffAt_Fpq2 {a : ℝ} (ha : 0 < a) {t : ℝ × ℝ} (ht : |t.1 - t.2| < a) :
    ContDiffAt ℝ 2 (fun t : ℝ × ℝ => Fpq a t.1 t.2) t := by
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ × ℝ => Gq a (t.1 - t.2)) t :=
    (contDiffAt_Gq ha ht).comp (f := fun t : ℝ × ℝ => t.1 - t.2) t
      (contDiffAt_fst.sub contDiffAt_snd)
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ × ℝ => -(t.1 + t.2) / (2 * a) + Gq a (t.1 - t.2)) t :=
    ((contDiffAt_fst.add contDiffAt_snd).neg.div_const _).add h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact Fpq_eq a _ _

/-! ### The corrector -/

/-- What is used about `a` for the corrector. -/
theorem param_pos {a : ℝ} (ha : 0 < a) : 0 < Lam a ∧ 0 < mm a :=
  ⟨Real.rpow_pos_of_pos ha _, Real.rpow_pos_of_pos ha _⟩

/-- `D(r) > 0`. -/
theorem Dm_pos {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 < Dm a r := by
  have := (param_pos ha).2
  unfold Dm
  exact Real.sqrt_pos.2 (by positivity)

/-- `k'` is `C¹` for `τ > -1`. -/
theorem contDiffAt_kc1 {a τ : ℝ} (ha : 0 < a) (hR : 1 ≤ R0 a) (C5 : ℝ) (hτ : -1 < τ) :
    ContDiffAt ℝ 1 (kc1 C5 a) τ := by
  obtain ⟨hL, hm⟩ := param_pos ha
  have hb : 0 < 1 + (τ + R0 a) := by linarith
  have hb' : 0 < Lam a + (τ + R0 a) := by linarith
  have h1 : ContDiffAt ℝ 1 (fun τ : ℝ => τ + R0 a) τ := contDiffAt_id.add contDiffAt_const
  have hD : ContDiffAt ℝ 1 (fun τ => Dm a (τ + R0 a)) τ := by
    unfold Dm
    refine ContDiffAt.sqrt (contDiffAt_const.add ((contDiffAt_const.sub h1).pow 2)) ?_
    have : 0 < mm a ^ 2 := by positivity
    have := sq_nonneg (a - (τ + R0 a))
    exact (by linarith : 0 < mm a ^ 2 + (a - (τ + R0 a)) ^ 2).ne'
  have hD0 := Dm_pos ha (τ + R0 a)
  unfold kc1
  refine contDiffAt_const.mul (((ContDiffAt.add ?_ ?_).add ?_).add ?_)
  · exact contDiffAt_const.div ((contDiffAt_const.add h1).mul hD) (mul_pos hb' hD0).ne'
  · exact contDiffAt_const.div (hD.pow 2) (pow_pos hD0 2).ne'
  · refine contDiffAt_const.div (contDiffAt_const.add ((h1.div_const _).pow 4)) ?_
    have : 0 ≤ ((τ + R0 a) / (8 * Lam a)) ^ 4 := by positivity
    exact (by linarith : (0 : ℝ) < 1 + ((τ + R0 a) / (8 * Lam a)) ^ 4).ne'
  · exact contDiffAt_const.mul ((contDiffAt_const.add h1).rpow_const_of_ne hb.ne')

/-- `k` has the derivative `k'` for `τ > -1`. -/
theorem hasDerivAt_kc {a τ : ℝ} (ha : 0 < a) (hR : 1 ≤ R0 a) (C5 : ℝ) (hτ : -1 < τ) :
    HasDerivAt (kc C5 a) (kc1 C5 a τ) τ := by
  have hc : ContinuousOn (kc1 C5 a) (Set.Ioi (-1)) := fun t ht =>
    (contDiffAt_kc1 ha hR C5 ht).continuousAt.continuousWithinAt
  have hsub : Set.uIcc 0 τ ⊆ Set.Ioi (-1 : ℝ) := by
    intro t ht
    have h1 : min 0 τ ≤ t := ht.1
    exact lt_of_lt_of_le (lt_min (by norm_num) hτ) h1
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi τ hτ) (hc.continuousAt (isOpen_Ioi.mem_nhds hτ))

/-- `k` is `C²` for `τ ≥ 0`. -/
theorem contDiffAt_kc {a τ : ℝ} (ha : 0 < a) (hR : 1 ≤ R0 a) (C5 : ℝ) (hτ : 0 ≤ τ) :
    ContDiffAt ℝ 2 (kc C5 a) τ := by
  have h : ContDiffOn ℝ 2 (kc C5 a) (Set.Ioi (-1)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hasDerivAt_kc ha hR C5 ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr (fun t ht => (contDiffAt_kc1 ha hR C5 ht).contDiffWithinAt)
      fun t ht => (hasDerivAt_kc ha hR C5 ht).deriv
  exact h.contDiffAt (isOpen_Ioi.mem_nhds (show -1 < τ by linarith))

/-- `s₊`, smoothed, is positive. -/
theorem spl_pos (s : ℝ) : 0 < spl s := by
  have h : |s| < √(1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have := neg_abs_le s
  unfold spl
  linarith

/-- `k_s'` is `C¹`. -/
theorem contDiff_ks1 {a : ℝ} (ha : 0 < a) (C5 : ℝ) : ContDiff ℝ 1 (ks1 C5 a) := by
  obtain ⟨_, hm⟩ := param_pos ha
  have h1 : ContDiff ℝ 1 (fun s : ℝ => √(1 + s ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity
  have h2 : ContDiff ℝ 1 spl := (contDiff_id.add h1).div_const 2
  have p1 : ∀ s : ℝ, 0 < 10 + √(1 + s ^ 2) := fun s => by positivity
  have p2 : ∀ s : ℝ, 0 < 10 + spl s := fun s => by have := spl_pos s; linarith
  have h3 : ContDiff ℝ 1 (fun s : ℝ => √(10 + √(1 + s ^ 2)) * √(10 + spl s)) :=
    ((contDiff_const.add h1).sqrt fun s => (p1 s).ne').mul
      ((contDiff_const.add h2).sqrt fun s => (p2 s).ne')
  unfold ks1
  refine contDiff_const.mul ((contDiff_const.mul (contDiff_const.div h3 fun s => ?_)).add
    (contDiff_const.mul ?_))
  · exact (mul_pos (Real.sqrt_pos.2 (p1 s)) (Real.sqrt_pos.2 (p2 s))).ne'
  · refine (contDiff_const.add h2).rpow_const_of_ne fun s => ?_
    have := spl_pos s
    exact (by linarith : 0 < mm a + spl s).ne'

/-- The derivative of `s ↦ ∫_s^a k_s'`. -/
theorem hasDerivAt_Ks {a : ℝ} (ha : 0 < a) (C5 s : ℝ) :
    HasDerivAt (fun s => ∫ t in s..a, ks1 C5 a t) (-ks1 C5 a s) s := by
  have hc : Continuous (ks1 C5 a) := (contDiff_ks1 ha C5).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `s ↦ ∫_s^a k_s'` is `C²`. -/
theorem contDiff_Ks {a : ℝ} (ha : 0 < a) (C5 : ℝ) :
    ContDiff ℝ 2 (fun s => ∫ t in s..a, ks1 C5 a t) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_Ks ha C5 s).differentiableAt, by simp, ?_⟩
  have e : deriv (fun s => ∫ t in s..a, ks1 C5 a t) = fun s => -ks1 C5 a s :=
    funext fun s => (hasDerivAt_Ks ha C5 s).deriv
  rw [e]
  exact (contDiff_ks1 ha C5).neg

/-- `R_s ≥ 5` for large `a`. -/
theorem ev_Rs : ∀ᶠ a in atTop, 5 ≤ Rs a := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 300] with a h
  unfold Rs
  linarith

end MR

open MR

variable {n : ℕ}

/-- `h` and the corrector are `C²` where they are used. -/
theorem main_smooth (hn : n = 2 ∨ n = 3) {K : ℝ} (hK : 1 ≤ K) (C5 : ℝ) : ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Df C a K p q, x ∉ sing C →
      ContDiffAt ℝ 2 (hfun C a p q) x ∧ ContDiffAt ℝ 2 (Kcor C5 C a p q) x := by
  obtain ⟨A, hA⟩ := tau_size
  have T : TauSize A := hA
  filter_upwards [ev_big A, geometry hn hK, ev_Rs] with a B hgeo hRs C hC p q hpq x hx hsing
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hc := hC p q hpq
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  obtain ⟨_, _, _, ra1, ra2, _, _, hF, _⟩ := hgeo C hC p q hpq x hx hsing
  have far1 := hx.2.2.2.1
  have far2 := hx.2.2.2.2.1
  obtain ⟨s12, s1, s2⟩ := stars_sep B hpq hc hsing hx.2.1 hx.2.2.1 far1 far2
  have ne : ∀ i, x i ≠ C i := fun i h => hsing (Or.inl ⟨i, i, h⟩)
  have hX : ∀ i, ContDiffAt ℝ 2 (fun y : Pos n => y i) x :=
    fun i => contDiffAt_pi.1 contDiffAt_id i
  have hS : ∀ i, ContDiffAt ℝ 2 (fun y : Pos n => star a (C i) (y i)) x :=
    fun i => (contDiff_rad hR0 (C i)).2.contDiffAt.comp x (hX i)
  have hρ : ∀ i, ContDiffAt ℝ 2 (fun y : Pos n => rad a (C i) (y i)) x :=
    fun i => (contDiff_rad hR0 (C i)).1.contDiffAt.comp x (hX i)
  have hr : ∀ i, ContDiffAt ℝ 2 (fun y : Pos n => ‖y i - C i‖) x :=
    fun i => ((hX i).sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (ne i))
  have hr0 : ∀ i, 0 < ‖x i - C i‖ := fun i => norm_pos_iff.2 (sub_ne_zero.2 (ne i))
  have hτ : ∀ R : ℝ, 5 ≤ R → ∀ i, ContDiffAt ℝ 2 (fun y : Pos n => tau R ‖y i - C i‖) x :=
    fun R h i => (contDiffAt_tau h (hr0 i)).comp (f := fun y : Pos n => ‖y i - C i‖) x (hr i)
  have hτ0 := fun i => hτ (R0 a) (by linarith) i
  have hslab : ContDiffAt ℝ 2 (fun y : Pos n =>
      ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) x :=
    ((hS q).sub (hS p)).inner ℝ contDiffAt_const
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  obtain ⟨t10, t1⟩ := tau_lt B T (hr0 p).le ra1
  obtain ⟨t20, t2⟩ := tau_lt B T (hr0 q).le ra2
  constructor
  · rw [show hfun C a p q = _ from funext (hfun_eq C a p q)]
    have hxiS : ContDiffAt ℝ 2 (fun y : Pos n => ‖star a (C q) (y q) - star a (C p) (y p)‖
        + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) x :=
      (((hS q).sub (hS p)).norm ℝ (sub_ne_zero.2 s12.symm)).add hslab
    have hf : ContDiffAt ℝ 2 (fun y : Pos n => frep (‖star a (C q) (y q) - star a (C p) (y p)‖
        + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) / frep (2 * a)) x :=
      ((contDiff_infty.1 contDiff_frep 2).contDiffAt.comp
        (f := fun y : Pos n => ‖star a (C q) (y q) - star a (C p) (y p)‖
          + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) x hxiS).div_const _
    have h2a : (0 : ℝ) < 1 + 2 * a := by positivity
    have hxi : ∀ i j : Fin n, ‖C i - C j‖ = a → star a (C i) (x i) ≠ C j →
        ContDiffAt ℝ 2 (fun y : Pos n => Real.log ((1 + (‖star a (C i) (y i) - C j‖
          - rad a (C i) (y i) + a)) / (1 + 2 * a))) x := by
      intro i j hij hne
      have h1 : ContDiffAt ℝ 2 (fun y : Pos n => ‖star a (C i) (y i) - C j‖
          - rad a (C i) (y i) + a) x :=
        ((((hS i).sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hne)).sub (hρ i)).add
          contDiffAt_const
      refine ((contDiffAt_const.add h1).div_const _).log (div_pos ?_ h2a).ne'
      have := xiS_pos (y := x i) hij
      linarith
    refine ContDiffAt.add (ContDiffAt.sub (ContDiffAt.sub ?_ (hxi p q hc s1))
      (hxi q p hcqp s2)) ?_
    · refine hf.log (div_pos (frep_pos ?_) (frep_pos (by positivity))).ne'
      exact X_nonneg he _
    · exact (contDiffAt_Fpq2 (a := a) ha (t := (tau (R0 a) ‖x p - C p‖, tau (R0 a) ‖x q - C q‖))
        (abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩)).comp
        (f := fun y : Pos n => (tau (R0 a) ‖y p - C p‖, tau (R0 a) ‖y q - C q‖)) x
        ((hτ0 p).prodMk (hτ0 q))
  · have hk : ∀ i, ‖x i - C i‖ ≤ a → ContDiffAt ℝ 2
        (fun y : Pos n => kc C5 a (ti C a i y)) x := by
      intro i h
      exact (contDiffAt_kc ha (by linarith) C5 (tau_lt B T (hr0 i).le h).1).comp
        (f := fun y : Pos n => tau (R0 a) ‖y i - C i‖) x (hτ0 i)
    have hsl : ContDiffAt ℝ 2 (fun y : Pos n => slab C a p q (stars C a y)) x := hslab
    have hI : ContDiffAt ℝ 2 (fun y : Pos n => ∫ s in (slab C a p q (stars C a y))..a,
        ks1 C5 a s) x :=
      (contDiff_Ks ha C5).contDiffAt.comp (f := fun y : Pos n => slab C a p q (stars C a y)) x hsl
    have hsum : ContDiffAt ℝ 2 (fun y : Pos n => A0 a * ∑ i, tau (Rs a) ‖y i - C i‖) x :=
      contDiffAt_const.mul (ContDiffAt.sum fun i _ => hτ (Rs a) hRs i)
    exact (((hk p ra1).add (hk q ra2)).add hI).add hsum

end Results.Exchange

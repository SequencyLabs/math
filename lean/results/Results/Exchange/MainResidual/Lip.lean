import Results.Exchange.MainResidual.Smooth

/-! `h` and the corrector are locally Lipschitz, also at coincidences. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange

variable {n : ℕ}

namespace MR

section LL

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `f` is Lipschitz near `x`. -/
def LL (f : X → Y) (x : X) : Prop := ∃ L : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U

/-- A `C¹` function is locally Lipschitz. -/
theorem LL.of_c1 {f : X → Y} {x : X} (h : ContDiffAt ℝ 1 f x) : LL f x := by
  obtain ⟨L, U, hU, hL⟩ := h.exists_lipschitzOnWith
  exact ⟨L, U, hU, hL⟩

/-- A Lipschitz function is locally Lipschitz. -/
theorem LL.of_lip {f : X → Y} {L : NNReal} (h : LipschitzWith L f) (x : X) : LL f x :=
  ⟨L, Set.univ, univ_mem, h.lipschitzOnWith⟩

/-- Composition. -/
theorem LL.comp {g : Y → Z} {f : X → Y} {x : X} (hg : LL g (f x)) (hf : LL f x) :
    LL (fun y => g (f y)) x := by
  obtain ⟨L₁, U, hU, h1⟩ := hg
  obtain ⟨L₂, V, hV, h2⟩ := hf
  have hc : ContinuousAt f x := h2.continuousOn.continuousAt hV
  refine ⟨L₁ * L₂, V ∩ f ⁻¹' U, inter_mem hV (hc hU), ?_⟩
  exact h1.comp (h2.mono Set.inter_subset_left) fun y hy => hy.2

/-- A pair. -/
theorem LL.prod {f : X → Y} {g : X → Z} {x : X} (hf : LL f x) (hg : LL g x) :
    LL (fun y => (f y, g y)) x := by
  obtain ⟨L₁, U, hU, h1⟩ := hf
  obtain ⟨L₂, V, hV, h2⟩ := hg
  exact ⟨max L₁ L₂, U ∩ V, inter_mem hU hV,
    (h1.mono Set.inter_subset_left).prodMk (h2.mono Set.inter_subset_right)⟩

/-- A `C¹` function after a locally Lipschitz one. -/
theorem LL.map {g : Y → Z} {f : X → Y} {x : X} (hf : LL f x) (hg : ContDiffAt ℝ 1 g (f x)) :
    LL (fun y => g (f y)) x :=
  (LL.of_c1 hg).comp hf

/-- A sum. -/
theorem LL.add {f g : X → Y} {x : X} (hf : LL f x) (hg : LL g x) :
    LL (fun y => f y + g y) x :=
  (hf.prod hg).map (g := fun p : Y × Y => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd)

/-- A difference. -/
theorem LL.sub {f g : X → Y} {x : X} (hf : LL f x) (hg : LL g x) :
    LL (fun y => f y - g y) x :=
  (hf.prod hg).map (g := fun p : Y × Y => p.1 - p.2) (contDiffAt_fst.sub contDiffAt_snd)

end LL

/-- The distance to a point is `1`-Lipschitz. -/
theorem lip_dist (c : E3) : LipschitzWith 1 (fun y : E3 => ‖y - c‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have := abs_norm_sub_norm_le (u - c) (v - c)
  rwa [sub_sub_sub_cancel_right] at this

/-- `τ_R'` is integrable on bounded parts of the half line. -/
theorem intervalIntegrable_tau1 {R r : ℝ} (hR : 5 ≤ R) (hr : 0 ≤ r) :
    IntervalIntegrable (tau1 R) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  have hsub : Set.Ioc 0 r ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
  have hc : ContinuousOn (tau1 R) (Set.Ioi 0) := fun y hy =>
    (tau_deriv hR hy).2.continuousAt.continuousWithinAt
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hc.mono hsub).aestronglyMeasurable measurableSet_Ioc) 40 ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  obtain ⟨t0, t1⟩ := tau1_bounds hR (hsub ht)
  rw [Real.norm_of_nonneg t0]
  have := (wR_bounds R t).2.1
  linarith

/-- `τ_R` is `40`-Lipschitz on the half line. -/
theorem tau_lip {R r s : ℝ} (hR : 5 ≤ R) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |tau R r - tau R s| ≤ 40 * |r - s| := by
  unfold tau
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_tau1 hR hr)
    (intervalIntegrable_tau1 hR hs), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have h0 : 0 < t := lt_of_le_of_lt (le_min hs hr) ht.1
  obtain ⟨t0, t1⟩ := tau1_bounds hR h0
  rw [Real.norm_of_nonneg t0]
  have := (wR_bounds R t).2.1
  linarith

/-- `τ_R(|y - c|)` is Lipschitz. -/
theorem lip_taur {R : ℝ} (hR : 5 ≤ R) (c : E3) :
    LipschitzWith 40 (fun y : E3 => tau R ‖y - c‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq]
  refine (tau_lip hR (norm_nonneg _) (norm_nonneg _)).trans ?_
  have h := (lip_dist c).dist_le_mul u v
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end MR

open MR

/-- `h` and the corrector are locally Lipschitz, also at coincidences. -/
theorem main_lip (hn : n = 2 ∨ n = 3) {K : ℝ} (hK : 1 ≤ K) (C5 : ℝ) : ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Df C a K p q,
      ∃ (L : NNReal) (U : Set (Pos n)), U ∈ 𝓝 x ∧ LipschitzOnWith L (hfun C a p q) U ∧
        LipschitzOnWith L (Kcor C5 C a p q) U := by
  obtain ⟨A, hA⟩ := tau_size
  have T : TauSize A := hA
  filter_upwards [ev_big A, ev_Rs] with a B hRs C hC p q hpq x hx
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hR5 : 5 ≤ R0 a := by linarith
  have hc := hC p q hpq
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  have ra1 := (near_le B hx.2.1 hx.2.2.2.1).2
  have ra2 := (near_le B hx.2.2.1 hx.2.2.2.2.1).2
  obtain ⟨t10, t1⟩ := tau_lt B T (norm_nonneg _) ra1
  obtain ⟨t20, t2⟩ := tau_lt B T (norm_nonneg _) ra2
  have hX : ∀ i, LL (fun y : Pos n => y i) x :=
    fun i => LL.of_c1 (contDiffAt_pi.1 contDiffAt_id i)
  have hS : ∀ i, LL (fun y : Pos n => star a (C i) (y i)) x := fun i =>
    (hX i).map (g := star a (C i)) ((contDiff_rad hR0 (C i)).2.contDiffAt.of_le one_le_two)
  have hρ : ∀ i, LL (fun y : Pos n => rad a (C i) (y i)) x := fun i =>
    (hX i).map (g := rad a (C i)) ((contDiff_rad hR0 (C i)).1.contDiffAt.of_le one_le_two)
  have hτ : ∀ R : ℝ, 5 ≤ R → ∀ i, LL (fun y : Pos n => tau R ‖y i - C i‖) x := fun R h i =>
    (LL.of_lip (lip_taur h (C i)) (x i)).comp (f := fun y : Pos n => y i) (hX i)
  have hN : ∀ (c : E3) (f : Pos n → E3), LL f x → LL (fun y => ‖f y - c‖) x := fun c f h =>
    (LL.of_lip (lip_dist c) (f x)).comp h
  have hw := (hS q).sub (hS p)
  have hslab : LL (fun y : Pos n =>
      ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) x :=
    hw.map (g := fun z : E3 => ⟪z, ax C a p q⟫_ℝ) (contDiffAt_id.inner ℝ contDiffAt_const)
  have hH : LL (hfun C a p q) x := by
    rw [show hfun C a p q = _ from funext (hfun_eq C a p q)]
    have hxiS : LL (fun y : Pos n => ‖star a (C q) (y q) - star a (C p) (y p)‖
        + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) x := by
      refine LL.add ?_ hslab
      simpa only [sub_zero] using hN 0 _ hw
    have h2a : (0 : ℝ) < 1 + 2 * a := by positivity
    have hf : LL (fun y : Pos n => Real.log (frep (‖star a (C q) (y q) - star a (C p) (y p)‖
        + ⟪star a (C q) (y q) - star a (C p) (y p), ax C a p q⟫_ℝ) / frep (2 * a))) x := by
      refine hxiS.map (g := fun t => Real.log (frep t / frep (2 * a))) ?_
      refine (((contDiff_infty.1 contDiff_frep 1).contDiffAt.div_const _).log ?_)
      exact (div_pos (frep_pos (X_nonneg he _)) (frep_pos (by positivity))).ne'
    have hxi : ∀ i j : Fin n, ‖C i - C j‖ = a →
        LL (fun y : Pos n => Real.log ((1 + (‖star a (C i) (y i) - C j‖
          - rad a (C i) (y i) + a)) / (1 + 2 * a))) x := by
      intro i j hij
      have h1 : LL (fun y : Pos n => ‖star a (C i) (y i) - C j‖ - rad a (C i) (y i)) x :=
        (hN (C j) _ (hS i)).sub (hρ i)
      refine h1.map (g := fun t => Real.log ((1 + (t + a)) / (1 + 2 * a))) ?_
      refine ((contDiffAt_const.add (contDiffAt_id.add contDiffAt_const)).div_const _).log
        (div_pos ?_ h2a).ne'
      have := xiS_pos (y := x i) hij
      simp only [id_eq]
      linarith
    have hF : LL (fun y : Pos n => Fpq a (tau (R0 a) ‖y p - C p‖) (tau (R0 a) ‖y q - C q‖)) x :=
      ((hτ (R0 a) hR5 p).prod (hτ (R0 a) hR5 q)).map
        (g := fun t : ℝ × ℝ => Fpq a t.1 t.2)
        ((contDiffAt_Fpq2 (a := a) ha (t := (tau (R0 a) ‖x p - C p‖, tau (R0 a) ‖x q - C q‖))
          (abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩)).of_le one_le_two)
    exact ((hf.sub (hxi p q hc)).sub (hxi q p hcqp)).add hF
  have hKc : LL (Kcor C5 C a p q) x := by
    have hk : ∀ i, 0 ≤ tau (R0 a) ‖x i - C i‖ → LL (fun y : Pos n => kc C5 a (ti C a i y)) x :=
      fun i h => (hτ (R0 a) hR5 i).map (g := kc C5 a)
        ((contDiffAt_kc ha (by linarith) C5 h).of_le one_le_two)
    have hsl : LL (fun y : Pos n => slab C a p q (stars C a y)) x := hslab
    have hI : LL (fun y : Pos n => ∫ s in (slab C a p q (stars C a y))..a, ks1 C5 a s) x :=
      hsl.map (g := fun s => ∫ t in s..a, ks1 C5 a t)
        ((contDiff_Ks ha C5).contDiffAt.of_le one_le_two)
    have hsum : LL (fun y : Pos n => ∑ i, tau (Rs a) ‖y i - C i‖) x := by
      have : ∀ s : Finset (Fin n), LL (fun y : Pos n => ∑ i ∈ s, tau (Rs a) ‖y i - C i‖) x := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact LL.of_c1 contDiffAt_const
        | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hτ (Rs a) hRs i).add ih
      exact this _
    have hA0 := hsum.map (g := fun t => A0 a * t) (contDiffAt_const.mul contDiffAt_id)
    exact (((hk p t10).add (hk q t20)).add hI).add hA0
  obtain ⟨L₁, U, hU, h1⟩ := hH
  obtain ⟨L₂, V, hV, h2⟩ := hKc
  exact ⟨max L₁ L₂, U ∩ V, inter_mem hU hV,
    (h1.mono Set.inter_subset_left).weaken (le_max_left _ _),
    (h2.mono Set.inter_subset_right).weaken (le_max_right _ _)⟩

end Results.Exchange

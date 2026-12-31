import Results.Exchange.Defs

/-! Local Lipschitz bounds, `L²` with gradient, and the null set of coincidences. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]

/-- `f` is Lipschitz with constant `L` near `x`. -/
def LipAt (L : ℝ) (f : X → F) (x : X) : Prop :=
  ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ L * ‖y - z‖

/-- `f` is Lipschitz near `x` with some constant. -/
def Loc (f : X → F) (x : X) : Prop := ∃ L, 0 ≤ L ∧ LipAt L f x

/-- A global bound gives a local one. -/
theorem LipAt.loc {L : ℝ} {f : X → F} {x : X} (h : LipAt L f x) (hL : 0 ≤ L) : Loc f x :=
  ⟨L, hL, h⟩

/-- A Lipschitz function is Lipschitz near each point. -/
theorem lipAt_global {L : ℝ} {f : X → F} (h : ∀ y z, ‖f y - f z‖ ≤ L * ‖y - z‖) (x : X) :
    LipAt L f x := ⟨Set.univ, univ_mem, fun y _ z _ => h y z⟩

/-- The constant may be enlarged. -/
theorem LipAt.mono {L L' : ℝ} {f : X → F} {x : X} (h : LipAt L f x) (hL : L ≤ L') :
    LipAt L' f x := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun y hy z hz => (h y hy z hz).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

/-- Constants are Lipschitz. -/
theorem lipAt_const (c : F) (x : X) : LipAt 0 (fun _ : X => c) x :=
  lipAt_global (fun _ _ => by simp) x

/-- Sum rule. -/
theorem LipAt.add {L L' : ℝ} {f g : X → F} {x : X} (h : LipAt L f x) (h' : LipAt L' g x) :
    LipAt (L + L') (fun y => f y + g y) x := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, h'⟩ := h'
  refine ⟨s ∩ t, inter_mem hs ht, fun y hy z hz => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h y hy.1 z hz.1) (h' y hy.2 z hz.2))

/-- Negation rule. -/
theorem LipAt.neg {L : ℝ} {f : X → F} {x : X} (h : LipAt L f x) :
    LipAt L (fun y => -f y) x := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun y hy z hz => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact h y hy z hz

/-- Difference rule. -/
theorem LipAt.sub {L L' : ℝ} {f g : X → F} {x : X} (h : LipAt L f x) (h' : LipAt L' g x) :
    LipAt (L + L') (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Finite sum rule. -/
theorem LipAt.sum {ι : Type*} (s : Finset ι) {L : ι → ℝ} {f : ι → X → F} {x : X}
    (h : ∀ i ∈ s, LipAt (L i) (f i) x) :
    LipAt (∑ i ∈ s, L i) (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using lipAt_const (0 : F) x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Constant multiple rule. -/
theorem LipAt.const_mul {L : ℝ} {f : X → ℝ} {x : X} (h : LipAt L f x) (c : ℝ) :
    LipAt (|c| * L) (fun y => c * f y) x := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun y hy z hz => ?_⟩
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y hy z hz) (abs_nonneg _)

/-- Lipschitz near a point gives continuity. -/
theorem LipAt.continuousAt {L : ℝ} {f : X → F} {x : X} (h : LipAt L f x) : ContinuousAt f x := by
  obtain ⟨s, hs, h⟩ := h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun y => L * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous fun y : X => L * ‖y - x‖ := by fun_prop
    simpa using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hs] with y hy
  exact h y hy x (mem_of_mem_nhds hs)

/-- Locally Lipschitz gives continuity. -/
theorem Loc.continuousAt {f : X → F} {x : X} (h : Loc f x) : ContinuousAt f x := by
  obtain ⟨L, _, h⟩ := h
  exact h.continuousAt

/-- Composition with a function that is Lipschitz on the values near `x`. -/
theorem LipAt.comp {G : Type*} [NormedAddCommGroup G] {L M : ℝ} {f : X → F} {x : X}
    (h : LipAt L f x) {g : F → G} {T : Set F} (hM : 0 ≤ M)
    (hg : ∀ u ∈ T, ∀ v ∈ T, ‖g u - g v‖ ≤ M * ‖u - v‖) (hT : ∀ᶠ y in 𝓝 x, f y ∈ T) :
    LipAt (M * L) (fun y => g (f y)) x := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s ∩ {y | f y ∈ T}, inter_mem hs hT, fun y hy z hz => ?_⟩
  rw [mul_assoc]
  exact (hg _ hy.2 _ hz.2).trans (mul_le_mul_of_nonneg_left (h y hy.1 z hz.1) hM)

/-- Constants are locally Lipschitz. -/
theorem loc_const (c : F) (x : X) : Loc (fun _ : X => c) x := (lipAt_const c x).loc le_rfl

/-- Sum rule. -/
theorem Loc.add {f g : X → F} {x : X} (h : Loc f x) (h' : Loc g x) :
    Loc (fun y => f y + g y) x := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨L', hL', h'⟩ := h'
  exact (h.add h').loc (add_nonneg hL hL')

/-- Product rule. -/
theorem Loc.mul {f g : X → ℝ} {x : X} (hf : Loc f x) (hg : Loc g x) :
    Loc (fun y => f y * g y) x := by
  have cf := hf.continuousAt
  have cg := hg.continuousAt
  obtain ⟨L, hL, s, hs, h⟩ := hf
  obtain ⟨L', hL', t, ht, h'⟩ := hg
  have bf : ∀ᶠ y in 𝓝 x, |f y| ≤ |f x| + 1 :=
    cf.abs.eventually_le_const (lt_add_one _)
  have bg : ∀ᶠ y in 𝓝 x, |g y| ≤ |g x| + 1 :=
    cg.abs.eventually_le_const (lt_add_one _)
  refine ⟨(|f x| + 1) * L' + (|g x| + 1) * L, by positivity, _,
    inter_mem (inter_mem hs ht) (inter_mem bf bg), fun y hy z hz => ?_⟩
  have e : f y * g y - f z * g z = f y * (g y - g z) + g z * (f y - f z) := by ring
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hy.2.1 (h' y hy.1.2 z hz.1.2) (norm_nonneg _) (by positivity)
  · rw [norm_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hz.2.2 (h y hy.1.1 z hz.1.1) (norm_nonneg _) (by positivity)

/-- Composition with a continuously differentiable map. -/
theorem Loc.comp_c1 {f : X → ℝ} {x : X} (h : Loc f x) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Loc (fun y => g (f y)) x := by
  have cf := h.continuousAt
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨K, t, ht, hK⟩ := (hg.contDiffAt (x := f x)).exists_lipschitzOnWith
  refine (h.comp (M := K) (g := g) K.2 (fun u hu v hv => ?_) (cf.preimage_mem_nhds ht)).loc
    (mul_nonneg K.2 hL)
  simpa only [dist_eq_norm] using hK.dist_le_mul u hu v hv

/-- Finite product rule. -/
theorem loc_prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {x : X}
    (h : ∀ i ∈ s, Loc (f i) x) : Loc (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using loc_const (1 : ℝ) x
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Link with the library notion. -/
theorem Loc.locallyLipschitz {f : X → F} (h : ∀ x, Loc f x) : LocallyLipschitz f := by
  intro x
  obtain ⟨L, _, s, hs, h⟩ := h x
  refine ⟨L.toNNReal, s, hs, LipschitzOnWith.of_dist_le' fun y hy z hz => ?_⟩
  simpa only [dist_eq_norm] using h y hy z hz

/-- The derivative is bounded by the Lipschitz constant. -/
theorem LipAt.norm_fderiv_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℝ X] {L : ℝ} {f : X → Y} {x : X} (h : LipAt L f x) (hL : 0 ≤ L) :
    ‖fderiv ℝ f x‖ ≤ L := by
  obtain ⟨s, hs, h⟩ := h
  refine norm_fderiv_le_of_lip' ℝ hL ?_
  filter_upwards [hs] with y hy
  exact h y hy x (mem_of_mem_nhds hs)

/-! ### `L²` -/

variable {n : ℕ}

/-- The coincidences form a null set. -/
theorem ae_notMem_sing (C : Fin n → E3) : ∀ᵐ x : Pos n, x ∉ sing C := by
  have h1 : ∀ᵐ x : Pos n, ∀ i j, x i ≠ C j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have h : volume {x : Pos n | x i = C j} = 0 := by
      rw [volume_pi]
      exact Measure.pi_hyperplane (fun _ => (volume : Measure E3)) i (C j)
    exact measure_eq_zero_iff_ae_notMem.1 h
  have h2 : ∀ᵐ x : Pos n, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h : volume {x : Pos n | x i = x j} = 0 := by
      let L : Pos n →ₗ[ℝ] E3 :=
        (LinearMap.proj i : (Fin n → E3) →ₗ[ℝ] E3) - (LinearMap.proj j : (Fin n → E3) →ₗ[ℝ] E3)
      have hset : {x : Pos n | x i = x j} = (LinearMap.ker L : Set (Pos n)) := by
        ext x
        simp [L, sub_eq_zero]
      rw [hset]
      refine Measure.addHaar_submodule volume _ fun htop => ?_
      have hm : (Pi.single i (EuclideanSpace.single 0 1) : Pos n) ∈ LinearMap.ker L := by
        rw [htop]; trivial
      have h0 : (EuclideanSpace.single 0 1 : E3) = 0 := by
        simp [L, Pi.single_eq_of_ne (Ne.symm hij)] at hm ⊢
      have := congrArg (fun v : E3 => v 0) h0
      simp at this
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx _ using hx
  filter_upwards [h1, h2] with x hx hy
  rintro (⟨i, j, h⟩ | ⟨i, j, hij, h⟩)
  exacts [hx i j h, hy i j hij h]

/-- Locally Lipschitz, `C²` off the coincidences, in `L²` with gradient in `L²`. -/
structure Good (C : Fin n → E3) (f : Pos n → ℝ) : Prop where
  loc : ∀ x, Loc f x
  smooth : ∀ x, x ∉ sing C → ContDiffAt ℝ 2 f x
  l2 : MemLp f 2 volume
  dl2 : MemLp (fun x => ‖fderiv ℝ f x‖) 2 volume

/-- Sum of good functions. -/
theorem Good.add {C : Fin n → E3} {f g : Pos n → ℝ} (hf : Good C f) (hg : Good C g) :
    Good C (fun x => f x + g x) := by
  refine ⟨fun x => (hf.loc x).add (hg.loc x), fun x hx => (hf.smooth x hx).add (hg.smooth x hx),
    hf.l2.add hg.l2, ?_⟩
  refine (hf.dl2.add hg.dl2).mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
  filter_upwards [ae_notMem_sing C] with x hx
  have d1 := (hf.smooth x hx).differentiableAt two_ne_zero
  have d2 := (hg.smooth x hx).differentiableAt two_ne_zero
  rw [norm_norm, fderiv_fun_add d1 d2]
  exact norm_add_le _ _

/-- Constant multiple of a good function. -/
theorem Good.const_mul {C : Fin n → E3} {f : Pos n → ℝ} (hf : Good C f) (c : ℝ) :
    Good C (fun x => c * f x) := by
  refine ⟨fun x => (loc_const c x).mul (hf.loc x),
    fun x hx => contDiffAt_const.mul (hf.smooth x hx), hf.l2.const_mul c, ?_⟩
  refine (hf.dl2.const_mul |c|).mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
  filter_upwards [ae_notMem_sing C] with x hx
  have d1 := (hf.smooth x hx).differentiableAt two_ne_zero
  rw [norm_norm, fderiv_const_mul d1, norm_smul, Real.norm_eq_abs]

/-- The zero function is good. -/
theorem good_zero (C : Fin n → E3) : Good C (fun _ => 0) := by
  refine ⟨fun x => loc_const _ x, fun _ _ => contDiffAt_const, MemLp.zero, ?_⟩
  have e : (fun x : Pos n => ‖fderiv ℝ (fun _ : Pos n => (0 : ℝ)) x‖) = fun _ => 0 := by
    funext x; simp
  rw [e]
  exact MemLp.zero

/-- Finite sum of good functions. -/
theorem good_sum {C : Fin n → E3} {ι : Type*} (s : Finset ι) {f : ι → Pos n → ℝ}
    (h : ∀ i ∈ s, Good C (f i)) : Good C (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using good_zero C
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A compactly supported function of this kind is in `L²` with its gradient. -/
theorem good_compact {C : Fin n → E3} {f : Pos n → ℝ} (hl : ∀ x, Loc f x)
    (hs : ∀ x, x ∉ sing C → ContDiffAt ℝ 2 f x) {R : ℝ} (h0 : ∀ x : Pos n, R < ‖x‖ → f x = 0) :
    Good C f := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hl x).continuousAt
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos n) R) fun x hx => h0 x ?_
    simpa using hx
  refine ⟨hl, hs, hc.memLp_of_hasCompactSupport hcs, ?_⟩
  obtain ⟨K, hK⟩ := (Loc.locallyLipschitz hl).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Pos n) (R + 1))
  have hb : ∀ x : Pos n,
      ‖fderiv ℝ f x‖ ≤ (Metric.closedBall (0 : Pos n) (R + 1)).indicator (fun _ => (K : ℝ)) x := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · have hm : x ∈ Metric.closedBall (0 : Pos n) (R + 1) := by
        rw [mem_closedBall_zero_iff]; linarith
      rw [Set.indicator_of_mem hm]
      refine norm_fderiv_le_of_lipschitzOn ℝ ?_ hK
      refine mem_of_superset (Metric.isOpen_ball.mem_nhds (?_ : x ∈ Metric.ball 0 (R + 1)))
        Metric.ball_subset_closedBall
      rw [mem_ball_zero_iff]; linarith
    · have e : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hx)]
          with y hy using h0 y hy
      rw [e.fderiv_eq]
      simp only [fderiv_fun_const, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => K.2) x
  have hm : MemLp ((Metric.closedBall (0 : Pos n) (R + 1)).indicator fun _ => (K : ℝ)) 2 volume :=
    memLp_indicator_const 2 (Metric.isClosed_closedBall (x := (0 : Pos n)) (ε := R +
        1)).measurableSet.nullMeasurableSet
      (K : ℝ)
      (Or.inr (isCompact_closedBall (0 : Pos n) (R + 1)).measure_lt_top.ne)
  refine hm.mono' (measurable_fderiv ℝ _).norm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  rw [norm_norm]
  exact hb x

end Results.Exchange.Up

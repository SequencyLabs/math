import Results.Wall.Lift.Fibre
import Results.Wall.Lift.Bochner
import Results.Wall.Moved

/-! Package A38: the fibrewise operator `γ Σ_{i ≠ j} M_i` commutes with multiplication by blind
functions, with integral operators in `x` and with motions of `c` and of the near spectators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin L2Spin AntisymL2)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n : ℕ} {ρ : ℝ}

/-! ### Null sets -/

/-- A map with a differentiable left inverse preserves null sets under preimage. -/
theorem qmp_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f g : E → E} (hf : Measurable f) (hg : Differentiable ℝ g)
    (h : ∀ x, g (f x) = x) : QuasiMeasurePreserving f μ μ := by
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hf hs]
  refine measure_mono_null (t := g '' s) (fun x hx => ⟨f x, hx, h x⟩) ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hg.differentiableOn h0

/-- A motion preserves null sets. -/
theorem qmp_motion {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) :
    QuasiMeasurePreserving m volume volume := by
  obtain ⟨g, hg, h, -⟩ := IsMotion.inv hm
  exact qmp_of_leftInverse volume hm.smooth.continuous.measurable
    (hg.smooth.differentiable (by simp)) h

/-- The same motion of all electrons preserves null sets. -/
theorem qmp_motion_pi {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) (k : ℕ) :
    QuasiMeasurePreserving (fun x : Pos k => fun i => m (x i)) volume volume := by
  obtain ⟨g, hg, h, -⟩ := IsMotion.inv hm
  refine qmp_of_leftInverse (g := fun x : Pos k => fun i => g (x i)) volume ?_ ?_ ?_
  · exact measurable_pi_iff.2 fun i =>
      hm.smooth.continuous.measurable.comp (measurable_pi_apply i)
  · exact differentiable_pi.2 fun i =>
      (hg.smooth.differentiable (by simp)).comp (differentiable_apply i)
  · exact fun x => funext fun i => h (x i)

/-! ### The operator on one fibre -/

/-- `γ M` on antisymmetric functions, `0` on their orthogonal complement. -/
def fibT (γ : ℝ) (M : Sec n →L[ℂ] Sec n) : L2Spin n →L[ℂ] L2Spin n :=
  (γ : ℂ) • ((AntisymL2 n).subtypeL ∘L M ∘L (AntisymL2 n).orthogonalProjectionOnto)

/-- On antisymmetric functions `fibT` is `γ M`. -/
theorem fibT_coe (γ : ℝ) (M : Sec n →L[ℂ] Sec n) (α : Sec n) :
    fibT γ M (α : L2Spin n) = (γ : ℂ) • ((M α : Sec n) : L2Spin n) := by
  change (γ : ℂ) • ((M ((AntisymL2 n).orthogonalProjectionOnto (α : L2Spin n)) : Sec n) : L2Spin n)
    = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- `fibT` is self-adjoint. -/
theorem isSelfAdjoint_fibT (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (fibT γ M) := by
  have h : IsSelfAdjoint
      ((AntisymL2 n).subtypeL ∘L M ∘L (AntisymL2 n).orthogonalProjectionOnto) := by
    have := hM.conj_adjoint (AntisymL2 n).subtypeL
    rwa [Submodule.adjoint_subtypeL] at this
  exact IsSelfAdjoint.smul (show IsSelfAdjoint (γ : ℂ) from Complex.conj_ofReal γ) h

/-- A function on the spectators depends on those in `B(0, 6ρ)` only. -/
def Local6 (ρ : ℝ) {β : Type*} (F : Pos n → β) : Prop :=
  ∀ x x' : Pos n, (∀ a, ‖x a‖ < 6 * ρ ∨ ‖x' a‖ < 6 * ρ → x a = x' a) → F x = F x'

/-- What is used of `M`: it does not see the electrons in `B(0, 6ρ)`. -/
structure Far (ρ : ℝ) (M : Sec n →L[ℂ] Sec n) : Prop where
  sa : IsSelfAdjoint M
  mul : ∀ F : Pos n → ℂ, Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
    (∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) → Local6 ρ F → Commute M (mulOp F)
  mov : ∀ m : E3 → E3, IsMotion (Metric.ball 0 (6 * ρ)) m → ∀ a : Sec n,
    M (moved m a) = moved m (M a)

/-- The windows other than the one at `0` are far. -/
theorem far_rem (hρ : 0 < ρ) (W : Wins ρ) (j : Fin W.m) (hj : W.p j = 0) :
    Far ρ (W.rem j n) := by
  have hd : ∀ i, i ≠ j → Disjoint (Metric.ball (0 : E3) (6 * ρ)) (win ρ (W.p i)) := by
    intro i hi
    have h := W.sep i j hi
    rw [hj, sub_zero] at h
    refine Metric.ball_disjoint_ball ?_
    rw [dist_zero]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact isSelfAdjoint_sum _ fun i _ => W.sa i n
  · intro F hm ⟨C, hC⟩ hs hl
    refine Commute.sum_left _ _ _ fun i hi => ?_
    have hi' : i ≠ j := (Finset.mem_filter.1 hi).2
    refine LocalIn.comm_mul (U := win ρ (W.p i)) measurableSet_ball (W.loc i) hm hC hs ?_
    intro x x' hin hout
    refine hl x x' fun a ha => ?_
    have key : ∀ z : E3, ‖z‖ < 6 * ρ → z ∉ win ρ (W.p i) := fun z hz hw =>
      Set.disjoint_left.1 (hd i hi') (mem_ball_zero_iff.2 hz) hw
    rcases ha with ha | ha
    · exact (hout a (key _ ha)).symm
    · have h' : x a ∉ win ρ (W.p i) := fun h => key _ ha ((hin a).1 h)
      rw [hout a h'] at ha ⊢
  · intro m hm a
    simp only [Wins.rem, sum_apply]
    have e : ∀ i ∈ Finset.univ.filter (fun i => i ≠ j),
        W.M i n (moved m a) = moved m (W.M i n a) := fun i hi =>
      local_moved measurableSet_ball measurableSet_ball (hd i (Finset.mem_filter.1 hi).2) hm
        (W.loc i) a
    rw [Finset.sum_congr rfl e]
    -- `moved m` is additive
    have h0 : moved m (0 : Sec n) = 0 := by
      have h := moved_add_smul hm (1 : ℂ) (0 : Sec n) 0
      simp only [one_smul, add_zero] at h
      exact left_eq_add.1 h
    have hadd : ∀ b c : Sec n, moved m (b + c) = moved m b + moved m c := fun b c => by
      simpa using moved_add_smul hm (1 : ℂ) b c
    exact (map_sum (AddMonoidHom.mk ⟨moved m, h0⟩ hadd)
      (fun i => W.M i n a) (Finset.univ.filter fun i => i ≠ j)).symm

/-! ### Composition with a motion -/

/-- The weight that turns the unitary pullback into the plain one. -/
def unjac (m : E3 → E3) (x : Pos n) : ℂ := ∏ i, (((jac m (x i))⁻¹ : ℝ) : ℂ)

/-- `α ∘ m` for antisymmetric `α`. -/
def cmp (m : E3 → E3) (α : Sec n) : Sec n := mulOp (unjac m) (moved m α)

/-- A motion of a ball has Jacobian `1` outside the ball. -/
theorem jac_eq_one {R : ℝ} (hR : 0 < R) {m : E3 → E3} (hm : IsMotion (Metric.ball 0 R) m)
    {y : E3} (hy : R ≤ ‖y‖) : jac m y = 1 := by
  have hc : Continuous (fderiv ℝ m) := hm.smooth.continuous_fderiv (by simp)
  have h1 : Set.EqOn (fderiv ℝ m) (fun _ => ContinuousLinearMap.id ℝ E3)
      (Metric.closedBall (0 : E3) R)ᶜ := by
    intro z hz
    have e : m =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      exact hm.off w fun h => hw (Metric.ball_subset_closedBall h)
    rw [e.fderiv_eq, fderiv_id]
  have h2 := h1.closure hc continuous_const
  have h3 : y ∈ closure (Metric.closedBall (0 : E3) R)ᶜ := by
    rw [closure_compl, interior_closedBall _ hR.ne']
    simpa using hy
  rw [jac, h2 h3]
  simp [ContinuousLinearMap.det]

/-- The Jacobian of a motion is positive. -/
theorem jac_pos {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) (y : E3) : 0 < jac m y :=
  Real.sqrt_pos.2 (abs_pos.2 (hm.det y))

/-- The Jacobian of a motion is continuous. -/
theorem continuous_jac {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) : Continuous (jac m) := by
  have hc : Continuous (fderiv ℝ m) := hm.smooth.continuous_fderiv (by simp)
  exact ((ContinuousLinearMap.continuous_det.comp hc).abs).sqrt

/-- The inverse Jacobian of a motion of a ball is bounded. -/
theorem jac_inv_bdd {R : ℝ} (hR : 0 < R) {m : E3 → E3} (hm : IsMotion (Metric.ball 0 R) m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, (jac m y)⁻¹ ≤ C := by
  have hc : Continuous fun y => (jac m y)⁻¹ :=
    (continuous_jac hm).inv₀ fun y => (jac_pos hm y).ne'
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E3) R
  · exact ((Real.le_norm_self _).trans (hC y hy)).trans (le_max_left _ _)
  · have h : R ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hy.le
    rw [jac_eq_one hR hm h, inv_one]
    exact le_max_right _ _

/-- The properties of the weight. -/
theorem unjac_props (hρ : 0 < ρ) {m : E3 → E3} (hm : IsMotion (Metric.ball 0 (6 * ρ)) m) :
    Measurable (unjac (n := n) m) ∧ (∃ C : ℝ, ∀ x : Pos n, ‖unjac m x‖ ≤ C) ∧
      (∀ (π : Equiv.Perm (Fin n)) x, unjac m (x ∘ π) = unjac m x) ∧
      Local6 (n := n) ρ (unjac m) := by
  have h6 : 0 < 6 * ρ := by positivity
  obtain ⟨C, hC1, hC⟩ := jac_inv_bdd h6 hm
  refine ⟨?_, ⟨C ^ n, fun x => ?_⟩, fun π x => ?_, fun x x' h => ?_⟩
  · refine Finset.measurable_prod _ fun i _ => Complex.measurable_ofReal.comp ?_
    exact ((continuous_jac hm).measurable.comp (measurable_pi_apply i)).inv
  · rw [unjac, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => C) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans
      (by simp)
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (jac_pos hm _).le)]
    exact hC _
  · exact Equiv.prod_comp π fun i => (((jac m (x i))⁻¹ : ℝ) : ℂ)
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ‖x i‖ < 6 * ρ ∨ ‖x' i‖ < 6 * ρ
    · rw [h i hi]
    · rw [not_or, not_lt, not_lt] at hi
      rw [jac_eq_one h6 hm hi.1, jac_eq_one h6 hm hi.2]

/-- `cmp m α` is `α` composed with `m` in every electron. -/
theorem cmp_ae (hρ : 0 < ρ) {m : E3 → E3} (hm : IsMotion (Metric.ball 0 (6 * ρ)) m) (α : Sec n)
    (s : Spin n) : ∀ᵐ x : Pos n,
      ((cmp m α : L2Spin n) s : Pos n → ℂ) x = ((α : L2Spin n) s : Pos n → ℂ) fun i => m (x i) := by
  obtain ⟨h1, ⟨C, h2⟩, h3, -⟩ := unjac_props (n := n) hρ hm
  filter_upwards [(isMul_mulOp h1 h2 h3).1 (moved m α) s, moved_spec hm α s] with x a b
  change wf (cmp m α) s x = _
  rw [show wf (cmp m α) s x = unjac m x * wf (moved m α) s x from a, b]
  change _ = wf α s fun i => m (x i)
  have e : unjac m x * ((∏ i, jac m (x i) : ℝ) : ℂ) = 1 := by
    rw [unjac, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (jac_pos hm _).ne', Complex.ofReal_one]
  rw [← mul_assoc, e, one_mul]

/-- `M` commutes with `α ↦ α ∘ m`. -/
theorem Far.cmp_comm (hρ : 0 < ρ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M) {m : E3 → E3}
    (hm : IsMotion (Metric.ball 0 (6 * ρ)) m) (α : Sec n) : M (cmp m α) = cmp m (M α) := by
  obtain ⟨h1, h2, h3, h4⟩ := unjac_props (n := n) hρ hm
  have h : M (mulOp (unjac m) (moved m α)) = mulOp (unjac m) (M (moved m α)) :=
    DFunLike.congr_fun (hM.mul _ h1 h2 h3 h4).eq (moved m α)
  rw [hM.mov m hm] at h
  exact h

/-! ### The commutation properties -/

/-- `(p, y) ↦ (g p, m y)` in the variable `z`. -/
def zmap (g : E3 × E3 → E3 × E3) (m : E3 → E3) (z : Pos (n + 2)) : Pos (n + 2) :=
  splitE n (g ((splitE n).symm z).1, fun i => m (((splitE n).symm z).2 i))

/-- `zmap` on the split variables. -/
theorem zmap_splitE (g : E3 × E3 → E3 × E3) (m : E3 → E3) (p : E3 × E3) (y : Pos n) :
    zmap g m (splitE n (p, y)) = splitE n (g p, fun i => m (y i)) := by
  simp [zmap]

/-- `zmap` preserves null sets. -/
theorem qmp_zmap {g : E3 × E3 → E3 × E3} (hg : QuasiMeasurePreserving g volume volume)
    {U : Set E3} {m : E3 → E3} (hm : IsMotion U m) :
    QuasiMeasurePreserving (zmap (n := n) g m) volume volume := by
  have mp := measurePreserving_splitE n
  have h : QuasiMeasurePreserving
      (Prod.map g fun y : Pos n => fun i => m (y i)) volume volume :=
    hg.prodMap (qmp_motion_pi hm n)
  exact mp.quasiMeasurePreserving.comp
    (h.comp (mp.symm (splitE n)).quasiMeasurePreserving)

/-- The fibrewise operator commutes with composition by a map of `(x, c)` and a motion of the
near spectators. -/
theorem comm_zmap (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M)
    {g : E3 × E3 → E3 × E3} (hg : QuasiMeasurePreserving g volume volume)
    {m : E3 → E3} (hm : IsMotion (Metric.ball 0 (6 * ρ)) m) (a b : ZL r n)
    (ha : TailAnti (fun l => (a l : Pos (n + 2) → ℂ)))
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => a l (zmap g m z)) (l : Lab r n) :
    (amp (fibT γ M) b l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => amp (fibT γ M) a l (zmap g m z) := by
  refine amp_ae_eq (h := fun l z => amp (fibT γ M) a l (zmap g m z)) _ b
    (fun l => (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving (qmp_zmap hg hm))
    (fun k => ?_) l
  have hbs : ∀ᵐ p : E3 × E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      (b (lab k s) : Pos (n + 2) → ℂ) (splitE n (p, y))
        = a (lab k s) (zmap g m (splitE n (p, y))) := by
    rw [ae_all_iff]
    exact fun s => ae_split (P := fun z => (b (lab k s) : Pos (n + 2) → ℂ) z
      = (a (lab k s) : Pos (n + 2) → ℂ) (zmap g m z)) (hb (lab k s))
  filter_upwards [hbs, ae_rep b k, hg.ae (ae_rep a k), hg.ae (ae_secL_mem a ha k),
    hg.ae (ae_secL_amp (fibT γ M) a k), hg.ae (ae_rep (amp (fibT γ M) a) k)]
    with p h1 h2 h3 h4 h5 h6
  set β : Sec n := ⟨secL a k (g p), h4⟩ with hβ
  have hb' : secL b k p = (cmp m β : L2Spin n) := by
    refine Rep.unique h2 fun s => ?_
    filter_upwards [cmp_ae hρ hm β s, (qmp_motion_pi hm n).ae (h3 s), h1 s] with y u v w
    change _ = (b (lab k s) : Pos (n + 2) → ℂ) (splitE n (p, y))
    rw [u, w, zmap_splitE]
    exact v
  intro s
  have hδ : secL (amp (fibT γ M) a) k (g p) = (γ : ℂ) • ((M β : Sec n) : L2Spin n) :=
    h5.trans (fibT_coe γ M β)
  rw [hb', fibT_coe, hM.cmp_comm hρ hm]
  have e1 : ∀ v : Sec n, (((γ : ℂ) • (v : L2Spin n)) s : Pos n → ℂ) =ᵐ[volume]
      fun y => (γ : ℂ) * ((v : L2Spin n) s : Pos n → ℂ) y := fun v => by
    rw [PiLp.smul_apply]
    exact Lp.coeFn_smul _ _
  have h6' := h6 s
  rw [hδ] at h6'
  filter_upwards [e1 (cmp m (M β)), cmp_ae hρ hm (M β) s,
    (qmp_motion_pi hm n).ae (e1 (M β)), (qmp_motion_pi hm n).ae h6'] with y u v w t
  rw [u, v, zmap_splitE, ← w, t]

/-- The fibrewise operator commutes with multiplication by blind functions. -/
theorem comm_mul_blind (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M) (F : Pos (n + 2) → ℂ)
    (hF : Measurable F) (hC : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C) (hB : Blind ρ F) (a b : ZL r n)
    (ha : TailAnti (fun l => (a l : Pos (n + 2) → ℂ)))
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => F z * a l z) (l : Lab r n) :
    (amp (fibT γ M) b l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => F z * amp (fibT γ M) a l z := by
  obtain ⟨C, hC⟩ := hC
  refine amp_ae_eq (h := fun l z => F z * amp (fibT γ M) a l z) _ b
    (fun l => hF.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (fun k => ?_) l
  have hbs : ∀ᵐ p : E3 × E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      (b (lab k s) : Pos (n + 2) → ℂ) (splitE n (p, y))
        = F (splitE n (p, y)) * a (lab k s) (splitE n (p, y)) := by
    rw [ae_all_iff]
    exact fun s => ae_split (P := fun z => (b (lab k s) : Pos (n + 2) → ℂ) z
      = F z * (a (lab k s) : Pos (n + 2) → ℂ) z) (hb (lab k s))
  filter_upwards [hbs, ae_rep b k, ae_rep a k, ae_secL_mem a ha k,
    ae_secL_amp (fibT γ M) a k, ae_rep (amp (fibT γ M) a) k] with p h1 h2 h3 h4 h5 h6
  set β : Sec n := ⟨secL a k p, h4⟩ with hβ
  set Fp : Pos n → ℂ := fun y => F (splitE n (p, y)) with hFp
  have m1 : Measurable Fp := hF.comp ((splitE n).measurable.comp measurable_prodMk_left)
  have m2 : ∀ y, ‖Fp y‖ ≤ C := fun y => hC _
  have m3 : ∀ (π : Equiv.Perm (Fin n)) y, Fp (y ∘ π) = Fp y := fun π y => by
    change F (splitE n (p, y ∘ π)) = F (splitE n (p, y))
    rw [← splitE_comp_liftP]
    exact hB.1 π _
  have m4 : Local6 ρ Fp := fun x x' h => by
    refine hB.2 _ _ ?_
    rw [splitE_apply, splitE_apply]
    exact ⟨rfl, rfl, h⟩
  have hmul := fun v : Sec n => (isMul_mulOp m1 m2 m3).1 v
  have hb' : secL b k p = (mulOp Fp β : L2Spin n) := by
    refine Rep.unique h2 fun s => ?_
    filter_upwards [hmul β s, h3 s, h1 s] with y u v w
    rw [u, w]
    exact congrArg _ v
  intro s
  have hδ : secL (amp (fibT γ M) a) k p = (γ : ℂ) • ((M β : Sec n) : L2Spin n) :=
    h5.trans (fibT_coe γ M β)
  have hcomm : M (mulOp Fp β) = mulOp Fp (M β) := by
    exact DFunLike.congr_fun (hM.mul _ m1 ⟨C, m2⟩ m3 m4).eq β
  rw [hb', fibT_coe, hcomm]
  have e1 : ∀ v : Sec n, (((γ : ℂ) • (v : L2Spin n)) s : Pos n → ℂ) =ᵐ[volume]
      fun y => (γ : ℂ) * ((v : L2Spin n) s : Pos n → ℂ) y := fun v => by
    rw [PiLp.smul_apply]
    exact Lp.coeFn_smul _ _
  have h6' := h6 s
  rw [hδ] at h6'
  filter_upwards [e1 (mulOp Fp (M β)), hmul (M β) s, e1 (M β), h6'] with y u v w t
  rw [u, v, ← t, w]
  exact mul_left_comm _ _ _

/-- `z` with its first variable replaced. -/
theorem update_splitE (x c x' : E3) (y : Pos n) :
    Function.update (splitE n ((x, c), y)) 0 x' = splitE n ((x', c), y) := by
  rw [splitE_apply, splitE_apply]
  exact Fin.update_cons_zero _ _ _

/-- The fibrewise operator commutes with integral operators in `x`. -/
theorem comm_int (T : L2Spin n →L[ℂ] L2Spin n) {θ θ' : E3 → ℂ} (hθ : MemLp θ 2 volume)
    (hθ' : MemLp θ' 2 volume) (a b : ZL r n)
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => θ (z 0) * ∫ x', θ' x' * a l (Function.update z 0 x')) (l : Lab r n) :
    (amp T b l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => θ (z 0) * ∫ x', θ' x' * amp T a l (Function.update z 0 x') := by
  refine amp_ae_eq (h := fun l z => θ (z 0) * ∫ x', θ' x' * amp T a l (Function.update z 0 x'))
    _ b (fun l => ?_) (fun k => ?_) l
  · refine (hθ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (n + 2) => (volume : Measure E3))
        0)).mul ?_
    refine AEStronglyMeasurable.integral_prod_right'
      (f := fun q : Pos (n + 2) × E3 => θ' q.2 * amp T a l (Function.update q.1 0 q.2)) ?_
    refine hθ'.aestronglyMeasurable.comp_snd.mul ?_
    exact ((Lp.stronglyMeasurable (amp T a l)).comp_measurable
      (measurable_update' (a := (0 : Fin (n + 2))))).aestronglyMeasurable
  have hbs : ∀ᵐ p : E3 × E3, ∀ s : Spin n, ∀ᵐ y : Pos n,
      (b (lab k s) : Pos (n + 2) → ℂ) (splitE n (p, y))
        = θ p.1 * ∫ x', θ' x' * a (lab k s) (splitE n ((x', p.2), y)) := by
    rw [ae_all_iff]
    intro s
    filter_upwards [ae_split (P := fun z => (b (lab k s) : Pos (n + 2) → ℂ) z
      = θ (z 0) * ∫ x', θ' x' * (a (lab k s) : Pos (n + 2) → ℂ) (Function.update z 0 x'))
      (hb (lab k s))] with p hp
    filter_upwards [hp] with y hy
    obtain ⟨x, c⟩ := p
    rw [hy]
    simp only [update_splitE]
    rw [splitE_apply]
    rfl
  -- the integral of the sections of `v` is taken pointwise
  have key : ∀ v : ZL r n, ∀ᵐ c : E3, Integrable (fun x' => θ' x' • secL v k (x', c)) ∧
      ∀ s : Spin n, ∀ᵐ y : Pos n,
        (((∫ x', θ' x' • secL v k (x', c)) s : Lp ℂ 2 (volume : Measure (Pos n))) : Pos n → ℂ) y
          = ∫ x', θ' x' * v (lab k s) (splitE n ((x', c), y)) := by
    intro v
    have h1 : ∀ s : Spin n, ∀ᵐ c : E3,
        MemLp (fun x' => (secL v k (x', c)) s) 2 (volume : Measure E3) ∧
          ∀ᵐ x' : E3, ∀ᵐ y : Pos n, ((secL v k (x', c)) s : Pos n → ℂ) y
            = v (lab k s) (splitE n ((x', c), y)) := by
      intro s
      set H := curryZ n (v (lab k s)) with hH
      have hHm : StronglyMeasurable (H : E3 × E3 → Lp ℂ 2 (volume : Measure (Pos n))) :=
        Lp.stronglyMeasurable H
      have hsq : Integrable (fun p : E3 × E3 => ‖H p‖ ^ 2)
          ((volume : Measure E3).prod (volume : Measure E3)) :=
        (memLp_two_iff_integrable_sq_norm hHm.aestronglyMeasurable).1 (Lp.memLp H)
      have h2 : ∀ᵐ q : E3 × E3 ∂(volume : Measure E3).prod volume, ∀ᵐ y : Pos n,
          (H (q.2, q.1) : Pos n → ℂ) y = v (lab k s) (splitE n ((q.2, q.1), y)) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure E3))
          (ν := (volume : Measure E3))).quasiMeasurePreserving.ae (ae_curryZ (v (lab k s)))
      filter_upwards [hsq.prod_left_ae, Measure.ae_ae_of_ae_prod h2] with c hc hc'
      refine ⟨?_, hc'⟩
      exact (memLp_two_iff_integrable_sq_norm
        (hHm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).2 hc
    rw [← ae_all_iff] at h1
    filter_upwards [h1] with c hc
    have h2 := fun s => ae_integral_smul_apply (μ := (volume : Measure E3))
      (ν := (volume : Measure (Pos n))) hθ' (hc s).1
      (g := fun q : E3 × Pos n => v (lab k s) (splitE n ((q.1, c), q.2)))
      (((Lp.stronglyMeasurable (v (lab k s))).comp_measurable
        ((splitE n).measurable.comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))).aestronglyMeasurable)
      (hc s).2
    have hi : Integrable fun x' => θ' x' • secL v k (x', c) :=
      Integrable.of_eval_piLp fun s => (h2 s).1
    refine ⟨hi, fun s => ?_⟩
    have e : (∫ x', θ' x' • secL v k (x', c)) s = ∫ x', θ' x' • (secL v k (x', c)) s := by
      rw [← PiLp.proj_apply (𝕜 := ℂ) 2
        (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s,
        ← ContinuousLinearMap.integral_comp_comm _ hi]
      rfl
    rw [e]
    exact (h2 s).2
  -- `T` passes through the integral
  have hT : ∀ᵐ c : E3, ∀ᵐ x' : E3, secL (amp T a) k (x', c) = T (secL a k (x', c)) := by
    have h2 : ∀ᵐ q : E3 × E3 ∂(volume : Measure E3).prod volume,
        secL (amp T a) k (q.2, q.1) = T (secL a k (q.2, q.1)) :=
      (Measure.measurePreserving_swap (μ := (volume : Measure E3))
        (ν := (volume : Measure E3))).quasiMeasurePreserving.ae (ae_secL_amp T a k)
    exact Measure.ae_ae_of_ae_prod h2
  have hsnd : QuasiMeasurePreserving (Prod.snd : E3 × E3 → E3) volume volume :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hbs, ae_rep b k, hsnd.ae (key a), hsnd.ae (key (amp T a)), hsnd.ae hT]
    with p h1 h2 h3 h4 h5
  have hb' : secL b k p = θ p.1 • ∫ x', θ' x' • secL a k (x', p.2) := by
    refine Rep.unique h2 fun s => ?_
    rw [PiLp.smul_apply]
    filter_upwards [Lp.coeFn_smul (θ p.1) ((∫ x', θ' x' • secL a k (x', p.2)) s), h3.2 s, h1 s]
      with y u v w
    rw [u, Pi.smul_apply, v, w]
    rfl
  have hTb : T (secL b k p) = θ p.1 • ∫ x', θ' x' • secL (amp T a) k (x', p.2) := by
    rw [hb', map_smul, ← ContinuousLinearMap.integral_comp_comm _ h3.1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h5] with x' hx'
    rw [map_smul, hx']
  intro s
  rw [hTb, PiLp.smul_apply]
  obtain ⟨x, c⟩ := p
  filter_upwards [Lp.coeFn_smul (θ x) ((∫ x', θ' x' • secL (amp T a) k (x', c)) s), h4.2 s]
    with y u v
  rw [u, Pi.smul_apply, v]
  simp only [update_splitE]
  rw [splitE_apply]
  rfl

end Results.Wall.LiftAux

/-
D69N formalization, the route to `WitnessHartree`: node T1 of `BLUEPRINT.md`, exponential decay of
neutral ground states away from the nuclei.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.SliceBoundH1
public import D69N.Route.Commutator
public import D69N.Route.ComponentEquation
public import D69N.Route.TensorGap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Node T1: tails of neutral ground states

`T1_Tails_holds`: let `Y` be a set of `Z ≥ 1` protons with `E_Y(Z-1) - E_Y(Z) ≥ c₂ > 0` and `Φ` a
normalised ground state of `Z` electrons.  The probability that some electron is farther than `a`
from all protons is at most `C e^{-a/C}`, with `C` depending on `Z` and `c₂` only.

## Proof (Agmon's argument without exponential weights)

* `T1.cut Y a z = ∏_{y ∈ Y} θ(|z - y| - a)`, `θ` the smooth step.  It is smooth, `0` unless `z` is
  farther than `a` from `Y`, `1` if `z` is farther than `a + 1` from `Y`, and Lipschitz with the
  constant `|Y| L`.  So its gradient is bounded and lives between the distances `a` and `a + 1`.
* `T1.mass Y Φ i a`, for short `T(a)`: the mass of `Φ` with electron `i` farther than `a` from `Y`.
  By antisymmetry it does not depend on `i` (`T1.mass_eq`).
* `T1.exists_cut_state` (A7, A8): `g = cut(x_i) Φ` has `form(g) - E ‖g‖² ≤ K (T(a) - T(a+1))`.
* `T1.lower_bound` (A13): the kinetic energy and the repulsion of electron `i` are dropped, its
  attraction is at least `-Z/a`, and the other `Z - 1` electrons have energy at least `E_Y(Z-1)`:
  `form(g) ≥ (E_Y(Z-1) - Z/a) ‖g‖²`.
* Hence `(c₂/2) T(a+1) ≤ K (T(a) - T(a+1))` for `a ≥ 2Z/c₂`, that is `T(a+1) ≤ e^{-m} T(a)` with
  `m > 0`; `T1.iterate` gives the exponential decay.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

variable {N : ℕ}

namespace T1

/-! ## The cut-off -/

/-- The smooth step `Real.smoothTransition` is Lipschitz. -/
theorem exists_step_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ L * |s - t| := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · refine (IsLocalMin.deriv_eq_zero (.of_forall fun u => ?_))
      rw [Real.smoothTransition.zero_of_nonpos ht.le]
      exact Real.smoothTransition.nonneg u
    · refine (IsLocalMax.deriv_eq_zero (.of_forall fun u => ?_))
      rw [Real.smoothTransition.one_of_one_le ht.le]
      exact Real.smoothTransition.le_one u
  obtain ⟨L, hL⟩ := (hs.continuous_deriv (by simp)).bounded_above_of_compact_support hc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨L, hL0, fun s t => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hL x) convex_univ
    (Set.mem_univ t) (Set.mem_univ s)

/-- The points farther than `a` from all points of `Y`. -/
def far (Y : Finset E3) (a : ℝ) : Set E3 := {z | ∀ y ∈ Y, a < ‖z - y‖}

theorem measurableSet_far (Y : Finset E3) (a : ℝ) : MeasurableSet (far Y a) := by
  have h : far Y a = ⋂ y ∈ Y, {z | a < ‖z - y‖} := by ext z; simp [far]
  rw [h]
  exact Finset.measurableSet_biInter _ fun y _ =>
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet

theorem far_anti (Y : Finset E3) {a b : ℝ} (h : a ≤ b) : far Y b ⊆ far Y a :=
  fun _ hz y hy => h.trans_lt (hz y hy)

/-- The cut-off `χ_a(z) = ∏_{y ∈ Y} θ(|z - y| - a)`, `θ` the smooth step. -/
noncomputable def cut (Y : Finset E3) (a : ℝ) (z : E3) : ℝ :=
  ∏ y ∈ Y, Real.smoothTransition (‖z - y‖ - a)

theorem cut_nonneg (Y : Finset E3) (a : ℝ) (z : E3) : 0 ≤ cut Y a z :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem cut_le_one (Y : Finset E3) (a : ℝ) (z : E3) : cut Y a z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    fun _ _ => Real.smoothTransition.le_one _

theorem cut_eq_zero {Y : Finset E3} {a : ℝ} {z : E3} (h : z ∉ far Y a) : cut Y a z = 0 := by
  simp only [far, Set.mem_ofPred_eq, not_forall, not_lt] at h
  obtain ⟨y, hy, h⟩ := h
  exact Finset.prod_eq_zero hy (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem cut_eq_one {Y : Finset E3} {a : ℝ} {z : E3} (h : z ∈ far Y (a + 1)) : cut Y a z = 1 :=
  Finset.prod_eq_one fun y hy => Real.smoothTransition.one_of_one_le (by linarith [h y hy])

theorem contDiff_cut (Y : Finset E3) {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (cut Y a) := by
  refine contDiff_prod fun y _ => contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = y
  · have h : (fun z : E3 => Real.smoothTransition (‖z - y‖ - a)) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds z ha] with w hw
      rw [mem_ball_iff_norm, hz] at hw
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact Real.smoothTransition.contDiffAt.comp z
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)).sub contDiffAt_const)

/-- A product of factors in `[-1, 1]` is Lipschitz in the factors. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) : |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : |∏ i ∈ s, g i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hg i
    have e : f i * ∏ i ∈ s, f i - g i * ∏ i ∈ s, g i
        = f i * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f i - g i) * ∏ i ∈ s, g i := by ring
    rw [e, add_comm |f i - g i|]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem abs_cut_sub_le {L : ℝ} (h0 : 0 ≤ L)
    (hL : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ L * |s - t|)
    (Y : Finset E3) (a : ℝ) (z w : E3) : |cut Y a z - cut Y a w| ≤ Y.card * L * ‖z - w‖ := by
  have hb : ∀ t : ℝ, |Real.smoothTransition t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  refine (abs_prod_sub_prod_le Y _ _ (fun _ => hb _) fun _ => hb _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => (hL _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ h0
  have h := abs_norm_sub_norm_le (z - y) (w - y)
  rw [sub_sub_sub_cancel_right] at h ⊢
  exact h

/-- The cut-off of electron `i`, as a function of all positions: its partial derivatives are bounded
by `K = |Y| L`, and vanish where the cut-off is constant. -/
theorem norm_partialDeriv_cut {L : ℝ} (h0 : 0 ≤ L)
    (hL : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ L * |s - t|)
    (Y : Finset E3) {a : ℝ} (ha : 0 < a) (i j : Fin N) (c : Fin 3) (x : Pos N) :
    ‖partialDeriv (fun x : Pos N => (cut Y a (x i) : ℂ)) j c x‖ ≤ Y.card * L ∧
    (x i ∉ far Y a → partialDeriv (fun x : Pos N => (cut Y a (x i) : ℂ)) j c x = 0) ∧
    (x i ∈ far Y (a + 1) →
      partialDeriv (fun x : Pos N => (cut Y a (x i) : ℂ)) j c x = 0) := by
  have hG : ContDiff ℝ ∞ fun x : Pos N => cut Y a (x i) :=
    (contDiff_cut Y ha).comp (contDiff_apply ℝ (fun _ : Fin N => E3) i)
  rw [ResponseProps.partialDeriv_ofReal (hG.differentiable (by simp)), Complex.norm_real,
    Complex.ofReal_eq_zero]
  have hK : 0 ≤ (Y.card : ℝ) * L := by positivity
  have hv : ‖(Pi.single j (EuclideanSpace.single c (1 : ℝ)) : Pos N)‖ ≤ 1 := by
    rw [Pi.norm_single]; simp
  refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
  · have hl : LipschitzWith (Real.toNNReal (Y.card * L)) fun x : Pos N => cut Y a (x i) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hK, dist_eq_norm]
      refine (abs_cut_sub_le h0 hL Y a _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact norm_le_pi_norm (x - y) i
    have h1 := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := x)
    rw [Real.coe_toNNReal _ hK] at h1
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans h1
  · have h : fderiv ℝ (fun x : Pos N => cut Y a (x i)) x = 0 :=
      IsLocalMin.fderiv_eq_zero (.of_forall fun u => by
        change cut Y a (x i) ≤ cut Y a (u i)
        rw [cut_eq_zero hx]; exact cut_nonneg _ _ _)
    rw [ResponseProps.rd, h, zero_apply]
  · have h : fderiv ℝ (fun x : Pos N => cut Y a (x i)) x = 0 :=
      IsLocalMax.fderiv_eq_zero (.of_forall fun u => by
        change cut Y a (u i) ≤ cut Y a (x i)
        rw [cut_eq_one hx]; exact cut_le_one _ _ _)
    rw [ResponseProps.rd, h, zero_apply]

/-! ## The mass far from the nuclei -/

/-- The mass of `Φ` on the configurations with electron `i` farther than `a` from all nuclei. -/
noncomputable def mass (Y : Finset E3) (Φ : H1State N) (i : Fin N) (a : ℝ) : ℝ :=
  ∑ s, ∫ x in {x : Pos N | x i ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2

theorem measurableSet_far_coord (Y : Finset E3) (a : ℝ) (i : Fin N) :
    MeasurableSet {x : Pos N | x i ∈ far Y a} := (measurable_pi_apply i) (measurableSet_far Y a)

theorem mass_nonneg (Y : Finset E3) (Φ : H1State N) (i : Fin N) (a : ℝ) : 0 ≤ mass Y Φ i a :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem mass_le_normSq (Y : Finset E3) (Φ : H1State N) (i : Fin N) (a : ℝ) :
    mass Y Φ i a ≤ Φ.normSq :=
  Finset.sum_le_sum fun s _ => setIntegral_le_integral (Φ.integrable_norm_sq s)
    (.of_forall fun _ => sq_nonneg _)

theorem mass_anti (Y : Finset E3) (Φ : H1State N) (i : Fin N) {a b : ℝ} (h : a ≤ b) :
    mass Y Φ i b ≤ mass Y Φ i a :=
  Finset.sum_le_sum fun s _ => setIntegral_mono_set (Φ.integrable_norm_sq s).integrableOn
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => far_anti Y h hx)

/-- By antisymmetry the mass does not depend on the electron. -/
theorem mass_eq (Y : Finset E3) (Φ : H1State N) (i j : Fin N) (a : ℝ) :
    mass Y Φ j a = mass Y Φ i a := by
  let π : Equiv.Perm (Fin N) := Equiv.swap i j
  have h1 : ∀ s, ∫ x in {x : Pos N | x j ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2
      = ∫ x in {x : Pos N | x i ∈ far Y a}, ‖Φ.ψ (s ∘ π) x‖ ^ 2 := fun s => by
    rw [← integral_indicator (measurableSet_far_coord Y a j),
      ← integral_indicator (measurableSet_far_coord Y a i),
      ← ((volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) π).symm).integral_comp'
        (Set.indicator {x : Pos N | x i ∈ far Y a} fun x => ‖Φ.ψ (s ∘ π) x‖ ^ 2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = Set.indicator {x : Pos N | x i ∈ far Y a} (fun x => ‖Φ.ψ (s ∘ π) x‖ ^ 2) (x ∘ π)
    have h2 : ‖Φ.ψ (s ∘ π) (x ∘ π)‖ = ‖Φ.ψ s x‖ := by
      rw [Φ.antisymm, norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have h3 : (x ∘ π) i = x j := congrArg x (Equiv.swap_apply_left i j)
    have h4 : x ∘ π ∈ {x : Pos N | x i ∈ far Y a} ↔ x ∈ {x : Pos N | x j ∈ far Y a} := by
      change (x ∘ π) i ∈ far Y a ↔ x j ∈ far Y a
      rw [h3]
    by_cases hx : x ∈ {x : Pos N | x j ∈ far Y a}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h4.2 hx), h2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h4.1 hx)]
  rw [mass, mass, Finset.sum_congr rfl fun s _ => h1 s]
  exact Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl (Fin 2)))
    fun s => ∫ x in {x : Pos N | x i ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2

/-- The mass on the configurations with *some* electron farther than `a` from all nuclei. -/
theorem mass_some_le (Y : Finset E3) (Φ : H1State N) (i : Fin N) (a : ℝ) :
    ∑ s, ∫ x in {x : Pos N | ∃ j, ∀ y ∈ Y, a < ‖x j - y‖}, ‖Φ.ψ s x‖ ^ 2 ≤ N * mass Y Φ i a := by
  have e : {x : Pos N | ∃ j, ∀ y ∈ Y, a < ‖x j - y‖} = ⋃ j, {x : Pos N | x j ∈ far Y a} := by
    ext x; simp [far]
  have h1 : ∀ s, ∫ x in {x : Pos N | ∃ j, ∀ y ∈ Y, a < ‖x j - y‖}, ‖Φ.ψ s x‖ ^ 2
      ≤ ∑ j, ∫ x in {x : Pos N | x j ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2 := fun s => by
    have hi := Φ.integrable_norm_sq s
    simp only [e, ← integral_indicator (measurableSet_far_coord Y a _),
      ← integral_indicator (MeasurableSet.iUnion fun j => measurableSet_far_coord Y a j)]
    rw [← integral_finsetSum _ fun j _ => hi.indicator (measurableSet_far_coord Y a j)]
    refine integral_mono (hi.indicator (.iUnion fun j => measurableSet_far_coord Y a j))
      (integrable_finsetSum _ fun j _ => hi.indicator (measurableSet_far_coord Y a j)) fun x => ?_
    have h0 : ∀ j, 0 ≤ Set.indicator {x : Pos N | x j ∈ far Y a} (fun x => ‖Φ.ψ s x‖ ^ 2) x :=
      fun j => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    by_cases hx : x ∈ ⋃ j, {x : Pos N | x j ∈ far Y a}
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      rw [Set.indicator_of_mem hx]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))
      rw [Set.indicator_of_mem hj]
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun j _ => h0 j
  refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
  rw [Finset.sum_comm]
  change ∑ j, mass Y Φ j a ≤ _
  simp [mass_eq Y Φ i _ a]

/-! ## The energy of the cut-off state -/

/-- `Φ` with a cut-off of electron `i`, the components as scalar `H¹` functions, and the energy
excess (A7 and A8). -/
theorem exists_cut_state {L : ℝ} (h0 : 0 ≤ L)
    (hL : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ L * |s - t|)
    (Y : Finset E3) (Φ : H1State N)
    (hΦ : energy (1 / 2) 1 (ofFinset Y) Φ = gsE N Y * Φ.normSq) (i : Fin N) {a : ℝ} (ha : 0 < a) :
    ∃ g : Spin N → H1Fun N, (∀ s x, (g s).ψ x = (cut Y a (x i) : ℂ) * Φ.ψ s x) ∧
      ∑ s, sform (coulOn Y Finset.univ) (g s) - gsE N Y * ∑ s, (g s).nSq
        ≤ 3 / 2 * N * (Y.card * L) ^ 2 * (mass Y Φ i a - mass Y Φ i (a + 1)) := by
  have hG : ContDiff ℝ ∞ fun x : Pos N => cut Y a (x i) :=
    (contDiff_cut Y ha).comp (contDiff_apply ℝ (fun _ : Fin N => E3) i)
  have hV : (coulOn Y Finset.univ : Pos N → ℝ) = labPot (fun _ => Y) (allPairs N) (nucRep Y) :=
    funext (A8_ComponentEquation_holds N Y).1
  have key : ∀ s, ∃ g : H1Fun N, (∀ x, g.ψ x = (cut Y a (x i) : ℂ) * Φ.ψ s x) ∧
      sform (coulOn Y Finset.univ) g - gsE N Y * g.nSq
        ≤ 3 / 2 * N * (Y.card * L) ^ 2 * ((∫ x in {x : Pos N | x i ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2)
          - ∫ x in {x : Pos N | x i ∈ far Y (a + 1)}, ‖Φ.ψ s x‖ ^ 2) := fun s => by
    obtain ⟨f, hf, -, hw⟩ := (A8_ComponentEquation_holds N Y).2 Φ hΦ s
    rw [hV] at hw ⊢
    obtain ⟨g, hg, he, -⟩ := A7_Commutator_holds N _ _ _ _ f hw _ hG
      ⟨max 1 (Y.card * L), fun x =>
      ⟨(abs_of_nonneg (cut_nonneg _ _ _)).trans_le ((cut_le_one _ _ _).trans (le_max_left _ _)),
        fun j c => (norm_partialDeriv_cut h0 hL Y ha i j c x).1.trans (le_max_right _ _)⟩⟩
    refine ⟨g, fun x => by rw [hg, hf], ?_⟩
    rw [he, hf]
    have hi := Φ.integrable_norm_sq s
    have hma := measurableSet_far_coord Y a i
    have hmb := measurableSet_far_coord Y (a + 1) i
    have hD : ∀ j c, ∫ x, ‖partialDeriv (fun x : Pos N => (cut Y a (x i) : ℂ)) j c x‖ ^ 2
        * ‖Φ.ψ s x‖ ^ 2 ≤ (Y.card * L) ^ 2 * ((∫ x in {x : Pos N | x i ∈ far Y a}, ‖Φ.ψ s x‖ ^ 2)
          - ∫ x in {x : Pos N | x i ∈ far Y (a + 1)}, ‖Φ.ψ s x‖ ^ 2) := fun j c => by
      rw [← integral_indicator hma, ← integral_indicator hmb,
        ← integral_sub (hi.indicator hma) (hi.indicator hmb), ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
        (((hi.indicator hma).sub (hi.indicator hmb)).const_mul _) (.of_forall fun x => ?_)
      obtain ⟨h1, h2, h3⟩ := norm_partialDeriv_cut h0 hL Y ha i j c x
      by_cases hx : x i ∈ far Y a
      · by_cases hx' : x i ∈ far Y (a + 1)
        · simp [h3 hx', Set.indicator, hx, hx']
        · simp only [Set.indicator, Set.mem_ofPred_eq, hx, hx', ite_true, ite_false, sub_zero]
          gcongr
      · have hx' : x i ∉ far Y (a + 1) := fun h => hx (far_anti Y (by linarith) h)
        simp [h2 hx, Set.indicator, hx, hx']
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun c _ =>
      hD j c) (by norm_num)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  choose g hg he using key
  refine ⟨g, hg, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, mass, mass, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => he s

/-- If electron `i` is farther than `a` from all nuclei, then removing it costs at most `|Y|/a`. -/
theorem coulOn_erase_le (Y : Finset E3) (i : Fin N) {a : ℝ} (ha : 0 < a) {x : Pos N}
    (hx : x i ∈ far Y a) :
    coulOn Y (Finset.univ.erase i) x - Y.card / a ≤ coulOn Y Finset.univ x := by
  have h1 : ∑ j, ∑ y ∈ Y, 1 / ‖x j - y‖
      ≤ ∑ j ∈ Finset.univ.erase i, ∑ y ∈ Y, 1 / ‖x j - y‖ + Y.card / a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    refine add_le_add le_rfl ?_
    rw [div_eq_mul_one_div, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy => one_div_le_one_div_of_le ha (hx y hy).le
  have h2 : ∑ j ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i with j < l, 1 / ‖x j - x l‖
      ≤ ∑ j, ∑ l with j < l, 1 / ‖x j - x l‖ := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.erase_subset _ _)) fun _ _ _ => by positivity
  rw [coulOn, coulOn]
  linarith

/-- **Lower bound** for the energy of the cut-off state (A13): without electron `i`, which
contributes at least `-|Y|/a`. -/
theorem lower_bound (Y : Finset E3) (Φ : H1State N) (i : Fin N) {a : ℝ}
    (ha : 0 < a) {g : Spin N → H1Fun N}
    (hg : ∀ s x, (g s).ψ x = (cut Y a (x i) : ℂ) * Φ.ψ s x) :
    (gsE (N - 1) Y - Y.card / a) * ∑ s, (g s).nSq
      ≤ ∑ s, sform (coulOn Y Finset.univ) (g s) := by
  have h := A13_SliceBoundH1_holds N Y (Finset.univ.erase i) g fun π hπ s x => by
    change (g (s ∘ π)).ψ (x ∘ π) = _ * (g s).ψ x
    rw [hg, hg, Φ.antisymm, Function.comp_apply, hπ i (Finset.notMem_erase i _)]
    ring
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum (s := Finset.univ) (f := fun s => ∑ j ∈ _, _), ← Finset.sum_add_distrib] at h
  have key : ∀ s, 1 / 2 * (∑ j ∈ Finset.univ.erase i, ∑ c, ∫ x, ‖(g s).grad j c x‖ ^ 2)
      + (∫ x, coulOn Y (Finset.univ.erase i) x * ‖(g s).ψ x‖ ^ 2) - Y.card / a * (g s).nSq
      ≤ sform (coulOn Y Finset.univ) (g s) := fun s => by
    have i1 : ∀ S : Finset (Fin N), Integrable fun x => coulOn Y S x * ‖(g s).ψ x‖ ^ 2 :=
      fun S => by
        simp only [A10.coulOn_eq_labPot]
        exact integrable_labPot_sq _ _ _ id (g s)
    have i2 : Integrable fun x => ‖(g s).ψ x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (g s).ψ_memLp.aestronglyMeasurable).1 (g s).ψ_memLp
    have h1 : ∑ j ∈ Finset.univ.erase i, ∑ c, ∫ x, ‖(g s).grad j c x‖ ^ 2
        ≤ ∑ j, ∑ c, ∫ x, ‖(g s).grad j c x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : (∫ x, coulOn Y (Finset.univ.erase i) x * ‖(g s).ψ x‖ ^ 2) - Y.card / a * (g s).nSq
        ≤ ∫ x, coulOn Y Finset.univ x * ‖(g s).ψ x‖ ^ 2 := by
      rw [H1Fun.nSq, ← integral_const_mul, ← integral_sub (i1 _) (i2.const_mul _)]
      refine integral_mono ((i1 _).sub (i2.const_mul _)) (i1 _) fun x => ?_
      by_cases hx : x i ∈ far Y a
      · have h3 := mul_le_mul_of_nonneg_right (coulOn_erase_le Y i ha hx)
          (sq_nonneg ‖(g s).ψ x‖)
        rw [sub_mul] at h3
        exact h3
      · simp [hg, cut_eq_zero hx]
    rw [sform]
    linarith
  have h4 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  rw [sub_mul]
  linarith

/-- The cut-off is `1` beyond `a + 1`. -/
theorem mass_le_sum_nSq (Y : Finset E3) (Φ : H1State N) (i : Fin N) (a : ℝ)
    {g : Spin N → H1Fun N} (hg : ∀ s x, (g s).ψ x = (cut Y a (x i) : ℂ) * Φ.ψ s x) :
    mass Y Φ i (a + 1) ≤ ∑ s, (g s).nSq := by
  refine Finset.sum_le_sum fun s _ => ?_
  have e : ∫ x in {x : Pos N | x i ∈ far Y (a + 1)}, ‖Φ.ψ s x‖ ^ 2
      = ∫ x in {x : Pos N | x i ∈ far Y (a + 1)}, ‖(g s).ψ x‖ ^ 2 :=
    setIntegral_congr_fun (measurableSet_far_coord Y (a + 1) i) fun x hx => by
      simp [hg, cut_eq_one hx]
  rw [e]
  exact setIntegral_le_integral
    ((memLp_two_iff_integrable_sq_norm (g s).ψ_memLp.aestronglyMeasurable).1 (g s).ψ_memLp)
    (.of_forall fun _ => sq_nonneg _)

/-! ## Iteration -/

/-- If `T` decreases, `T ≤ 1`, and `T(a + 1) ≤ e^{-m} T(a)` for `a ≥ a₀`, then
`T(a) ≤ e^{m (a₀ + 1)} e^{-m a}`. -/
theorem iterate {T : ℝ → ℝ} (h1 : ∀ a, T a ≤ 1) (hT : ∀ a b, a ≤ b → T b ≤ T a) {m a₀ : ℝ}
    (hm : 0 < m) (h : ∀ a, a₀ ≤ a → T (a + 1) ≤ Real.exp (-m) * T a) (a : ℝ) :
    T a ≤ Real.exp (m * (a₀ + 1)) * Real.exp (-(m * a)) := by
  rw [← Real.exp_add]
  rcases le_total a a₀ with ha | ha
  · refine (h1 a).trans (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left (show a ≤ a₀ + 1 by linarith) hm.le
    linarith
  · have hn : ∀ n : ℕ, T (a₀ + n) ≤ Real.exp (-(m * n)) := fun n => by
      induction n with
      | zero => simpa using h1 a₀
      | succ n ih =>
        have h2 := h (a₀ + n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        have e : a₀ + ((n + 1 : ℕ) : ℝ) = a₀ + n + 1 := by push_cast; ring
        rw [e]
        refine h2.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_))
        rw [← Real.exp_add]
        push_cast
        ring_nf
    have h3 := Nat.floor_le (sub_nonneg.2 ha)
    have h4 := Nat.lt_floor_add_one (a - a₀)
    refine (hT (a₀ + ⌊a - a₀⌋₊) a (by linarith)).trans ((hn _).trans (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_left (show a - a₀ - 1 ≤ (⌊a - a₀⌋₊ : ℝ) by linarith) hm.le
    linarith

end T1

/-- **Node T1, tails.**  For `Z ≥ 1` and `c₂ > 0` there is `C = C(Z, c₂) > 0` such that for every
set `Y` of `Z` protons with `E_Y(Z-1) - E_Y(Z) ≥ c₂`, every normalised ground state `Φ` of `Z`
electrons and every `a ≥ 0`,
`∑_s ∫_{some x_j has |x_j - y| > a for all y ∈ Y} |Φ_s|² ≤ C e^{-a/C}`. -/
theorem T1_Tails_holds : T1_Tails := by
  intro Z c₂ hZ hc
  obtain ⟨L, h0, hL⟩ := T1.exists_step_lipschitz
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  set K : ℝ := 3 / 2 * Z * (Z * L) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set a₀ : ℝ := 2 * Z / c₂ with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  -- `e^{-m} = (K + 1)/(K + 1 + c₂/2) < 1`; here `K + 1` instead of `K` keeps the ratio positive
  set m : ℝ := Real.log ((K + 1 + c₂ / 2) / (K + 1)) with hm
  have hm0 : 0 < m := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  set A : ℝ := Z * Real.exp (m * (a₀ + 1)) with hA
  refine ⟨max A (1 / m), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro Y hY hgap Φ hΦ1 hΦ a _
  let i : Fin Z := ⟨0, hZ⟩
  have step : ∀ b, a₀ ≤ b → T1.mass Y Φ i (b + 1) ≤ Real.exp (-m) * T1.mass Y Φ i b := by
    intro b hb
    have hb0 : 0 < b := ha₀0.trans_le hb
    obtain ⟨g, hg, h1⟩ := T1.exists_cut_state h0 hL Y Φ (by rw [hΦ, hΦ1, mul_one]) i hb0
    have h2 := T1.lower_bound Y Φ i hb0 hg
    have h3 := T1.mass_le_sum_nSq Y Φ i b hg
    rw [hY, ← hK] at h1
    rw [hY] at h2
    have h4 : (Z : ℝ) / b ≤ c₂ / 2 := by
      rw [ha₀, div_le_iff₀ hc] at hb
      rw [div_le_div_iff₀ hb0 two_pos]
      linarith
    have h5 := T1.mass_nonneg Y Φ i (b + 1)
    have h6 : c₂ / 2 * T1.mass Y Φ i (b + 1) ≤ c₂ / 2 * ∑ s, (g s).nSq :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : c₂ / 2 * ∑ s, (g s).nSq
        ≤ (gsE (Z - 1) Y - Z / b - gsE Z Y) * ∑ s, (g s).nSq :=
      mul_le_mul_of_nonneg_right (by linarith) (h5.trans h3)
    have h8 := T1.mass_anti Y Φ i (show b ≤ b + 1 by linarith)
    have h9 : Real.exp (-m) = (K + 1) / (K + 1 + c₂ / 2) := by
      rw [hm, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [h9, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := T1.iterate (fun b => (T1.mass_le_normSq Y Φ i b).trans_eq hΦ1)
    (fun _ _ h => T1.mass_anti Y Φ i h) hm0 step a
  refine (T1.mass_some_le Y Φ i a).trans ((mul_le_mul_of_nonneg_left h1 hZ'.le).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (le_max_of_le_left (by positivity))
  have h2 : a / max A (1 / m) ≤ a / (1 / m) :=
    div_le_div_of_nonneg_left ‹0 ≤ a› (by positivity) (le_max_right _ _)
  rw [div_div_eq_mul_div, div_one] at h2
  rw [neg_div]
  linarith

end D69N

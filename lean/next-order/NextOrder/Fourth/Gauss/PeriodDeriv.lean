module

public import NextOrder.Fourth.Gauss.PeriodBound
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Derivatives and continuity of the periods (F2), and `I₂ = ∂_κ Ξ`

All derivatives are taken at a fixed right end `X` of the path (`perAt_eq_per`), under the integral.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

/-! ### Integrals over the path with a parameter -/

section Param

variable {X : ℝ}

theorem G2.isCompact_pathSet (hX : -2 ≤ X) : IsCompact (pathSet X) := by
  have h1 : IsCompact (Complex.reProdIm (Icc (-2) X) (Icc 0 Real.pi)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have h2 : pathSet X = ({τ : ℂ | τ.re = X} ∩ Complex.im ⁻¹' Icc 0 Real.pi) ∪
      (({τ : ℂ | τ.im = Real.pi} ∩ Complex.re ⁻¹' Icc (-2) X) ∪
        ({τ : ℂ | τ.re = -2} ∩ Complex.im ⁻¹' Icc 0 Real.pi)) := rfl
  refine h1.of_isClosed_subset ?_ ?_
  · rw [h2]
    refine IsClosed.union (IsClosed.inter ?_ ?_) (IsClosed.union (IsClosed.inter ?_ ?_)
      (IsClosed.inter ?_ ?_))
    · exact isClosed_eq Complex.continuous_re continuous_const
    · exact isClosed_Icc.preimage Complex.continuous_im
    · exact isClosed_eq Complex.continuous_im continuous_const
    · exact isClosed_Icc.preimage Complex.continuous_re
    · exact isClosed_eq Complex.continuous_re continuous_const
    · exact isClosed_Icc.preimage Complex.continuous_im
  · have := Real.pi_pos
    rintro τ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨by linarith, h1.le⟩, h2⟩
    · exact ⟨h2, ⟨by linarith, h1.le⟩⟩
    · exact ⟨⟨h1.ge, by linarith⟩, h2⟩

/-- One side of the path, continuity. -/
theorem G2.seg_continuousOn {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {K : Set α} (hK : IsCompact K) (hX : -2 ≤ X) {f : α → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ pathSet X)) {γ : ℝ → ℂ} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, γ s ∈ pathSet X) :
    ContinuousOn (fun q => ∫ s in a..b, f q (γ s)) K := by
  obtain ⟨C, hC⟩ := (hK.prod (G2.isCompact_pathSet hX)).exists_bound_of_continuousOn hf
  intro q₀ hq₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [uIoc_of_le hab]
    exact hf.comp (by fun_prop : ContinuousOn (fun s => (q, γ s)) (Ioc a b)) fun s hs =>
      ⟨hq, h s (Ioc_subset_Icc_self hs)⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hab] at hs
    exact hC (q, γ s) ⟨hq, h s (Ioc_subset_Icc_self hs)⟩
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hab] at hs
    exact (hf (q₀, γ s) ⟨hq₀, h s (Ioc_subset_Icc_self hs)⟩).comp
      (f := fun q => (q, γ s)) (by fun_prop) fun q hq => ⟨hq, h s (Ioc_subset_Icc_self hs)⟩

theorem G2.side_continuousOn {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {K : Set α} (hK : IsCompact K) (hX : -2 ≤ X) {f : α → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ pathSet X)) :
    ContinuousOn (fun q => side (f q) X) K :=
  ((continuousOn_const.mul (G2.seg_continuousOn hK hX hf (γ := fun y => X + y * Complex.I)
    (by fun_prop) Real.pi_pos.le fun _ => G2.mem_right)).sub
    (G2.seg_continuousOn hK hX hf (γ := fun x => x + Real.pi * Complex.I)
      (by fun_prop) hX fun _ => G2.mem_top)).sub
    (continuousOn_const.mul (G2.seg_continuousOn hK hX hf
      (γ := fun y => ((-2 : ℝ) : ℂ) + y * Complex.I)
      (by fun_prop) Real.pi_pos.le fun _ => G2.mem_left))

/-- One side of the path, derivative. -/
theorem G2.seg_hasDerivAt {f f' : ℝ → ℂ → ℂ} {u : Set ℝ} {x₀ : ℝ} (hu : u ∈ 𝓝 x₀)
    (huc : IsCompact u) (hX : -2 ≤ X) (hf : ∀ x ∈ u, ContinuousOn (f x) (pathSet X))
    (hf' : ContinuousOn (Function.uncurry f') (u ×ˢ pathSet X))
    (hd : ∀ x ∈ u, ∀ τ ∈ pathSet X, HasDerivAt (fun x => f x τ) (f' x τ) x)
    {γ : ℝ → ℂ} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, γ s ∈ pathSet X) :
    HasDerivAt (fun x => ∫ s in a..b, f x (γ s)) (∫ s in a..b, f' x₀ (γ s)) x₀ := by
  obtain ⟨C, hC⟩ := (huc.prod (G2.isCompact_pathSet hX)).exists_bound_of_continuousOn hf'
  have hx₀ : x₀ ∈ u := mem_of_mem_nhds hu
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := u)
    (F := fun x s => f x (γ s)) (F' := fun x s => f' x (γ s)) (bound := fun _ => C)
    hu ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hu] with x hx
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [uIoc_of_le hab]
    exact (hf x hx).comp hγ.continuousOn fun s hs => h s (Ioc_subset_Icc_self hs)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (hf x₀ hx₀).comp hγ.continuousOn fun s hs => h s hs
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [uIoc_of_le hab]
    exact hf'.comp (by fun_prop : ContinuousOn (fun s => (x₀, γ s)) (Ioc a b)) fun s hs =>
      ⟨hx₀, h s (Ioc_subset_Icc_self hs)⟩
  · refine Eventually.of_forall fun s hs x hx => ?_
    rw [uIoc_of_le hab] at hs
    exact hC (x, γ s) ⟨hx, h s (Ioc_subset_Icc_self hs)⟩
  · refine Eventually.of_forall fun s hs x hx => ?_
    rw [uIoc_of_le hab] at hs
    exact hd x hx _ (h s (Ioc_subset_Icc_self hs))

theorem G2.side_hasDerivAt {f f' : ℝ → ℂ → ℂ} {u : Set ℝ} {x₀ : ℝ} (hu : u ∈ 𝓝 x₀)
    (huc : IsCompact u) (hX : -2 ≤ X) (hf : ∀ x ∈ u, ContinuousOn (f x) (pathSet X))
    (hf' : ContinuousOn (Function.uncurry f') (u ×ˢ pathSet X))
    (hd : ∀ x ∈ u, ∀ τ ∈ pathSet X, HasDerivAt (fun x => f x τ) (f' x τ) x) :
    HasDerivAt (fun x => side (f x) X) (side (f' x₀) X) x₀ :=
  (((G2.seg_hasDerivAt hu huc hX hf hf' hd (γ := fun y => X + y * Complex.I)
    (by fun_prop) Real.pi_pos.le fun _ => G2.mem_right).const_mul Complex.I).sub
    (G2.seg_hasDerivAt hu huc hX hf hf' hd (γ := fun x => x + Real.pi * Complex.I)
      (by fun_prop) hX fun _ => G2.mem_top)).sub
    ((G2.seg_hasDerivAt hu huc hX hf hf' hd (γ := fun y => ((-2 : ℝ) : ℂ) + y * Complex.I)
      (by fun_prop) Real.pi_pos.le fun _ => G2.mem_left).const_mul Complex.I)

end Param

/-! ### The periods -/

/-- The set of admissible `(κ,λ)`. -/
def G2.Dom : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ 0 < q.1 + q.2}

/-- Joint continuity of the integrand. -/
theorem G2.continuousAt_mono (a b : ℕ) (m : ℤ) {X : ℝ} {q : ℝ × ℝ} (hq : q ∈ G2.Dom)
    (hX : xc q.1 q.2 ≤ X) {τ : ℂ} (hτ : τ ∈ pathSet X) :
    ContinuousAt (fun w : (ℝ × ℝ) × ℂ => mono a b m w.1.1 w.1.2 w.2 / (2 * w.2)) (q, τ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have h0 := G2.ne_zero ((G2.xc_ge h5 (by linarith)).trans hX) hτ
  have hs := pp_div_mem_slitPlane h1 h2 h3 h4 h5 hX hτ
  refine ContinuousAt.div (ContinuousAt.mul (by fun_prop) ?_) (by fun_prop)
    (mul_ne_zero two_ne_zero h0)
  exact (G2.continuousAt_rp h0 hs).zpow₀ m (Or.inl (G2.rp_ne_zero h0 hs))

theorem G2.xc_anti {κ lam κ' lam' : ℝ} (h : 0 < κ + lam) (h' : κ + lam ≤ κ' + lam') :
    xc κ' lam' ≤ xc κ lam := by
  unfold xc
  have : Real.log (1 / (κ' + lam')) ≤ Real.log (1 / (κ + lam)) :=
    Real.log_le_log (by have := h.trans_le h'; positivity) (one_div_le_one_div_of_le h h')
  linarith

/-- F2''.  Joint continuity, up to `λ = 0` (the channel `d = 2`, `l = 0`) and `κ = 0`. -/
theorem per_cont (a b : ℕ) (m : ℤ) :
    ContinuousOn (fun q : ℝ × ℝ => per q.1 q.2 (mono a b m q.1 q.2))
      {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ 0 < q.1 + q.2} := by
  change ContinuousOn _ G2.Dom
  intro q₀ hq₀
  have hs0 : 0 < q₀.1 + q₀.2 := hq₀.2.2.2.2
  have hs3 : q₀.1 + q₀.2 ≤ 3 := by linarith [hq₀.2.1, hq₀.2.2.2.1]
  set K : Set (ℝ × ℝ) := (Icc 0 2 ×ˢ Icc 0 1) ∩ {q | (q₀.1 + q₀.2) / 2 ≤ q.1 + q.2} with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hKD : ∀ q ∈ K, q ∈ G2.Dom := fun q hq =>
    ⟨hq.1.1.1, hq.1.1.2, hq.1.2.1, hq.1.2.2, lt_of_lt_of_le (by linarith) hq.2⟩
  have hKn : K ∈ 𝓝[G2.Dom] q₀ := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, (q₀.1 + q₀.2) / 2 < q.1 + q.2 :=
      continuousAt_const.eventually_lt (by fun_prop) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q h2 h3
    exact ⟨⟨⟨h3.1, h3.2.1⟩, ⟨h3.2.2.1, h3.2.2.2.1⟩⟩, le_of_lt h2⟩
  set X := xc ((q₀.1 + q₀.2) / 2) 0 with hXdef
  have hX8 : 8 ≤ X := G2.xc_ge (by linarith) (by linarith)
  have hXq : ∀ q ∈ K, xc q.1 q.2 ≤ X := fun q hq =>
    G2.xc_anti (by linarith) (by have := hq.2; simp only [mem_ofPred_eq] at this; linarith)
  have hq₀K : q₀ ∈ K :=
    ⟨⟨⟨hq₀.1, hq₀.2.1⟩, ⟨hq₀.2.2.1, hq₀.2.2.2.1⟩⟩, by simp only [mem_ofPred_eq]; linarith⟩
  have h1 : ContinuousOn (fun q : ℝ × ℝ => perAt (mono a b m q.1 q.2) X) K := by
    have h2 := G2.side_continuousOn (X := X) hK (by linarith)
      (f := fun q τ => mono a b m q.1 q.2 τ / (2 * τ)) (fun w hw =>
        (G2.continuousAt_mono a b m (hKD _ hw.1) (hXq _ hw.1) hw.2).continuousWithinAt)
    exact (Complex.continuous_im.comp_continuousOn h2).div_const _
  have h3 : ContinuousOn (fun q : ℝ × ℝ => per q.1 q.2 (mono a b m q.1 q.2)) K :=
    h1.congr fun q hq => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hKD q hq
      exact (perAt_eq_per a b m h1 h2 h3 h4 h5 (hXq q hq)).symm
  exact (h3 q₀ hq₀K).mono_of_mem_nhdsWithin hKn

/-- Derivative of a period along a line in the `(κ,λ)`-plane. -/
theorem G2.per_hasDerivAt (a b a' : ℕ) (m m' : ℤ) (c : ℝ) {q : ℝ → ℝ × ℝ} (hq : Continuous q)
    {u : Set ℝ} {x₀ : ℝ} (hu : u ∈ 𝓝 x₀) (huc : IsCompact u) (hD : ∀ x ∈ u, q x ∈ G2.Dom) {X : ℝ}
    (hX : ∀ x ∈ u, xc (q x).1 (q x).2 ≤ X)
    (hd : ∀ x ∈ u, ∀ τ ∈ pathSet X, HasDerivAt (fun x => mono a b m (q x).1 (q x).2 τ)
      (c * mono a' b m' (q x).1 (q x).2 τ) x) :
    HasDerivAt (fun x => per (q x).1 (q x).2 (mono a b m (q x).1 (q x).2))
      (c * per (q x₀).1 (q x₀).2 (mono a' b m' (q x₀).1 (q x₀).2)) x₀ := by
  have hx₀ : x₀ ∈ u := mem_of_mem_nhds hu
  have hX8 : 8 ≤ X := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD x₀ hx₀
    exact (G2.xc_ge h5 (by linarith)).trans (hX x₀ hx₀)
  have hper (a b : ℕ) (m : ℤ) : ∀ x ∈ u, perAt (mono a b m (q x).1 (q x).2) X =
      per (q x).1 (q x).2 (mono a b m (q x).1 (q x).2) := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD x hx
    exact perAt_eq_per a b m h1 h2 h3 h4 h5 (hX x hx)
  have hcont (a b : ℕ) (m : ℤ) : ContinuousOn (Function.uncurry fun (x : ℝ) (τ : ℂ) =>
      mono a b m (q x).1 (q x).2 τ / (2 * τ)) (u ×ˢ pathSet X) := fun w hw =>
    ((G2.continuousAt_mono a b m (hD _ hw.1) (hX _ hw.1) hw.2).comp
      (f := fun w : ℝ × ℂ => (q w.1, w.2)) (by fun_prop)).continuousWithinAt
  have h1 := G2.side_hasDerivAt (X := X) hu huc (by linarith)
    (f := fun x τ => mono a b m (q x).1 (q x).2 τ / (2 * τ))
    (f' := fun x τ => c * (mono a' b m' (q x).1 (q x).2 τ / (2 * τ)))
    (fun x hx => (hcont a b m).comp (f := fun τ => (x, τ)) (by fun_prop) fun τ hτ => ⟨hx, hτ⟩)
    (continuousOn_const.mul (hcont a' b m'))
    (fun x hx τ hτ => ((hd x hx τ hτ).div_const (2 * τ)).congr_deriv (by ring))
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ h1).div_const Real.pi
  have h3 : HasDerivAt (fun x => perAt (mono a b m (q x).1 (q x).2) X)
      (c * perAt (mono a' b m' (q x₀).1 (q x₀).2) X) x₀ := by
    refine h2.congr_deriv ?_
    rw [G2.side_const_mul, Complex.imCLM_apply, Complex.im_ofReal_mul, perAt]; ring
  rw [hper a' b m' x₀ hx₀] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hu] with x hx using (hper a b m x hx).symm

/-- F2.  Derivatives of all periods; the `κ`-derivative up to `κ < 2` (needed at `κ = 1 = kmax 0`),
the `λ`-derivative also at `κ = 0`. -/
theorem per_deriv (a b : ℕ) (m : ℤ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ < 2) (hl : 0 ≤ lam)
    (hl1 : lam < 1) :
    (0 < κ → HasDerivAt (fun κ => per κ lam (mono a b m κ lam))
      (m / 2 * per κ lam (mono (a + 1) b (m - 2) κ lam)) κ) ∧
    (0 < lam → HasDerivAt (fun lam => per κ lam (mono a b m κ lam))
      (m / 2 * per κ lam (mono a b (m - 2) κ lam)) lam) := by
  constructor
  · intro hκ0
    set ε := min κ (2 - κ) / 2 with hε
    have h1 : 0 < ε := by have : 0 < min κ (2 - κ) := lt_min hκ0 (by linarith)
                          linarith
    have h2 : 2 * ε ≤ κ := by rw [hε]; linarith [min_le_left κ (2 - κ)]
    have h3 : 2 * ε ≤ 2 - κ := by rw [hε]; linarith [min_le_right κ (2 - κ)]
    have hD : ∀ x ∈ Icc (κ - ε) (κ + ε), (x, lam) ∈ G2.Dom := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2], hl, hl1.le, by
        show 0 < x + lam
        linarith [hx.1]⟩
    have hX : ∀ x ∈ Icc (κ - ε) (κ + ε), xc x lam ≤ xc (κ - ε) lam := fun x hx =>
      G2.xc_anti (by linarith) (by linarith [hx.1])
    refine G2.per_hasDerivAt a b (a + 1) m (m - 2) (m / 2) (q := fun x => (x, lam))
      (by fun_prop) (Icc_mem_nhds (by linarith) (by linarith)) isCompact_Icc hD hX
      fun x hx τ hτ => ?_
    obtain ⟨k1, k2, k3, k4, k5⟩ := hD x hx
    have h0 := G2.ne_zero ((G2.xc_ge k5 (by linarith)).trans (hX x hx)) hτ
    have hs := pp_div_mem_slitPlane k1 k2 k3 k4 k5 (hX x hx) hτ
    have hr := G2.rp_ne_zero h0 hs
    have h4 := ((hasDerivAt_zpow m _ (Or.inl hr)).comp x
      (G2.hasDerivAt_rp_kappa h0 hs)).const_mul (Complex.exp (-(b : ℂ) * τ) * τ ^ a)
    refine h4.congr_deriv ?_
    simp only [mono]
    rw [show m - 1 = (m - 2) + 1 by ring, zpow_add_one₀ hr]
    push_cast; field_simp; ring
  · intro hl0
    set ε := min lam (1 - lam) / 2 with hε
    have h1 : 0 < ε := by have : 0 < min lam (1 - lam) := lt_min hl0 (by linarith)
                          linarith
    have h2 : 2 * ε ≤ lam := by rw [hε]; linarith [min_le_left lam (1 - lam)]
    have h3 : 2 * ε ≤ 1 - lam := by rw [hε]; linarith [min_le_right lam (1 - lam)]
    have hD : ∀ x ∈ Icc (lam - ε) (lam + ε), (κ, x) ∈ G2.Dom := fun x hx =>
      ⟨hκ, hκ2.le, by linarith [hx.1], by linarith [hx.2], by
        show 0 < κ + x
        linarith [hx.1]⟩
    have hX : ∀ x ∈ Icc (lam - ε) (lam + ε), xc κ x ≤ xc κ (lam - ε) := fun x hx =>
      G2.xc_anti (by linarith) (by linarith [hx.1])
    refine G2.per_hasDerivAt a b a m (m - 2) (m / 2) (q := fun x => (κ, x))
      (by fun_prop) (Icc_mem_nhds (by linarith) (by linarith)) isCompact_Icc hD hX
      fun x hx τ hτ => ?_
    obtain ⟨k1, k2, k3, k4, k5⟩ := hD x hx
    have h0 := G2.ne_zero ((G2.xc_ge k5 (by linarith)).trans (hX x hx)) hτ
    have hs := pp_div_mem_slitPlane k1 k2 k3 k4 k5 (hX x hx) hτ
    have hr := G2.rp_ne_zero h0 hs
    have h4 := ((hasDerivAt_zpow m _ (Or.inl hr)).comp x
      (G2.hasDerivAt_rp_lam h0 hs)).const_mul (Complex.exp (-(b : ℂ) * τ) * τ ^ a)
    refine h4.congr_deriv ?_
    simp only [mono]
    rw [show m - 1 = (m - 2) + 1 by ring, zpow_add_one₀ hr]
    push_cast; field_simp

/-! ### The second order term -/

/-- Derivative of `1/(12 √p) + p'/(48 p^{3/2})`. -/
theorem G2.hasDerivAt_primitive {κ lam : ℝ} {τ : ℂ} (h0 : τ ≠ 0)
    (h : pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun τ => 1 / (12 * rp κ lam τ) + dpp κ τ / (48 * rp κ lam τ ^ 3))
      ((1 * (-(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5)) +
        1 * ((1 / 6 : ℝ) * mono 2 1 (-3) κ lam τ + (-1 / 12 : ℝ) * mono 3 1 (-3) κ lam τ)) /
        (2 * τ)) τ := by
  have hr := G2.rp_ne_zero h0 h
  have h1 := G2.hasDerivAt_rp h0 h
  have h2 : HasDerivAt (dpp κ) (2 * (κ - Complex.exp (-τ) * (1 - 3 * τ + τ ^ 2))) τ := by
    have he : HasDerivAt (fun τ : ℂ => Complex.exp (-τ)) (Complex.exp (-τ) * -1) τ :=
      ((hasDerivAt_id τ).neg).cexp
    have := ((hasDerivAt_id τ).const_mul (2 : ℂ)).mul
      ((he.mul ((hasDerivAt_id τ).const_sub (1 : ℂ))).const_sub (κ : ℂ))
    refine this.congr_deriv ?_
    simp only [id, Pi.mul_apply]; ring
  have h3 := ((hasDerivAt_const τ (1 : ℂ)).div (h1.const_mul 12) (by simpa using hr)).add
    (h2.div ((h1.fun_pow 3).const_mul 48) (by simpa using hr))
  refine h3.congr_deriv ?_
  have hm : ∀ a : ℕ, mono a 1 (-3) κ lam τ = Complex.exp (-τ) * τ ^ a / rp κ lam τ ^ 3 := by
    intro a
    rw [mono, zpow_neg, div_eq_mul_inv]; norm_cast; simp
  rw [hm, hm, dpp]
  push_cast
  field_simp
  ring

theorem G2.re_left_pos {κ lam : ℝ} (hκ2 : κ ≤ 2) (hl : 0 ≤ lam) :
    0 < (pp κ lam ((-2 : ℝ) : ℂ) / ((-2 : ℝ) : ℂ) ^ 2).re := by
  have h5 : pp κ lam ((-2 : ℝ) : ℂ) / ((-2 : ℝ) : ℂ) ^ 2 =
      (((lam - 2 * κ + 2 * Real.exp 2) / 4 : ℝ) : ℂ) := by
    rw [pp]; push_cast; norm_num; ring
  rw [h5, Complex.ofReal_re]
  have := G2.exp_two.1
  linarith

/-- Because of the factor `e^{-τ}` this has the size `(κ+λ)^{-1/2}`, not `(κ+λ)^{-3/2}`. -/
theorem act2_eq {κ lam : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hl : 0 ≤ lam) (hl1 : lam < 1) :
    act2 κ lam = per κ lam (mono 3 1 (-3) κ lam) / 12 - per κ lam (mono 2 1 (-3) κ lam) / 6 := by
  have h : 0 < κ + lam := by linarith
  have h8 := G2.xc_ge h (by linarith)
  set X := xc κ lam with hX
  have hs : ∀ τ ∈ pathSet X, pp κ lam τ / τ ^ 2 ∈ Complex.slitPlane := fun τ hτ =>
    pp_div_mem_slitPlane hκ.le hκ2.le hl hl1.le h le_rfl hτ
  have hc (a b : ℕ) (m : ℤ) := G2.continuousOn_mono a b m hκ.le hκ2.le hl hl1.le h le_rfl
  have hc1 : ContinuousOn (fun τ => -(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5)) (pathSet X) := by
    refine ContinuousOn.div ?_ ?_ fun τ hτ => ?_
    · unfold dpp; fun_prop
    · refine continuousOn_const.mul (ContinuousOn.pow (fun τ hτ => ?_) 5)
      exact (G2.hasDerivAt_rp (G2.ne_zero h8 hτ) (hs τ hτ)).continuousAt.continuousWithinAt
    · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (G2.rp_ne_zero (G2.ne_zero h8 hτ) (hs τ hτ)))
  have hc2 : ContinuousOn (fun τ => ((1 / 6 : ℝ) : ℂ) * mono 2 1 (-3) κ lam τ +
      ((-1 / 12 : ℝ) : ℂ) * mono 3 1 (-3) κ lam τ) (pathSet X) :=
    (continuousOn_const.mul (hc _ _ _)).add (continuousOn_const.mul (hc _ _ _))
  -- the primitive is real at both ends
  have hreal (x : ℝ) (hx : 0 ≤ (pp κ lam x / (x : ℂ) ^ 2).re) :
      (1 / (12 * rp κ lam x) + dpp κ x / (48 * rp κ lam x ^ 3)).im = 0 := by
    have h1 : dpp κ x = ((2 * x * (κ - Real.exp (-x) * (1 - x)) : ℝ) : ℂ) := by
      rw [dpp]; push_cast; rfl
    rw [h1, G2.rp_ofReal hx]
    norm_cast
  have h1 := G2.side_deriv (X := X) (by linarith)
    (F := fun τ => 1 / (12 * rp κ lam τ) + dpp κ τ / (48 * rp κ lam τ ^ 3))
    (fun τ hτ => G2.hasDerivAt_primitive (G2.ne_zero h8 hτ) (hs τ hτ))
    (G2.continuousOn_div h8 ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)))
  have h2 : perAt (fun τ => ((1 : ℝ) : ℂ) * (-(dpp κ τ) ^ 2 / (32 * rp κ lam τ ^ 5)) +
      ((1 : ℝ) : ℂ) * (((1 / 6 : ℝ) : ℂ) * mono 2 1 (-3) κ lam τ +
        ((-1 / 12 : ℝ) : ℂ) * mono 3 1 (-3) κ lam τ)) X = 0 := by
    rw [perAt, Complex.ofReal_one, h1, Complex.sub_im,
      hreal X (re_pp_div_pos hκ.le hκ2.le hl hl1.le h (τ := X) (by simp [hX])
        (by simpa using Real.pi_pos.le)).le,
      show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, hreal (-2) (G2.re_left_pos hκ2.le hl).le]
    simp
  rw [G2.perAt_comb h8 _ _ hc1 hc2, G2.perAt_comb h8 _ _ (hc _ _ _) (hc _ _ _)] at h2
  rw [act2, per, per, per]
  linarith

/-- F2'.  `I₂ = ∂_κ Ξ`. -/
theorem xi_deriv {κ lam : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hl : 0 ≤ lam) (hl1 : lam < 1) :
    HasDerivAt (fun κ => xi κ lam) (act2 κ lam) κ := by
  have h1 := ((per_deriv 1 1 (-1) hκ.le hκ2 hl hl1).1 hκ).div_const 3
  have h2 := ((per_deriv 2 1 (-1) hκ.le hκ2 hl hl1).1 hκ).div_const 6
  refine ((h1.sub h2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hκ hκ2] with x hx
    exact xi_eq hx.1.le hx.2.le hl hl1.le (by linarith [hx.1])
  · rw [act2_eq hκ hκ2 hl hl1]
    norm_num
    ring

end NextOrder.Fourth.Gauss

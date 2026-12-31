import Results.Wall.Defs

/-! The one-electron cut-offs `χ₀`, `χ` and the bounds of their derivatives (package A43). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Wts

/-- The partial derivative of a one-electron function. -/
def dd (a : Fin 3) (g : E3 → ℝ) (y : E3) : ℝ := fderiv ℝ g y (EuclideanSpace.single a 1)

/-- The Laplacian. -/
def lapF (g : E3 → ℝ) (y : E3) : ℝ := ∑ a, dd a (dd a g) y

/-- `|∇g|²`. -/
def sqF (g : E3 → ℝ) (y : E3) : ℝ := ∑ a, dd a g y ^ 2

/-- Smooth and zero outside the open ball of radius `s`. -/
def Loc (s : ℝ) (g : E3 → ℝ) : Prop := ContDiff ℝ ∞ g ∧ ∀ y, s ≤ ‖y‖ → g y = 0

/-- A derivative of a smooth function is smooth. -/
theorem dd_smooth {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (a : Fin 3) : ContDiff ℝ ∞ (dd a g) :=
  (hg.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- If `g` is constant outside the closed ball, its derivatives are local. -/
theorem loc_dd_of_const {s c : ℝ} (hs : 0 < s) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ y, s ≤ ‖y‖ → g y = c) (a : Fin 3) : Loc s (dd a g) := by
  refine ⟨dd_smooth hg a, fun y hy => ?_⟩
  have h1 : Set.EqOn (dd a g) (fun _ => 0) (Metric.closedBall (0 : E3) s)ᶜ := by
    intro w hw
    have hw' : s < ‖w‖ := by simpa using hw
    have e : g =ᶠ[𝓝 w] fun _ => c := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw'] with v hv
      exact h v (le_of_lt hv)
    simp [dd, e.fderiv_eq]
  have h2 := h1.closure (dd_smooth hg a).continuous continuous_const
  rw [closure_compl, interior_closedBall _ hs.ne'] at h2
  exact h2 (by simpa using hy)

/-- Derivatives of local functions are local. -/
theorem Loc.d {s : ℝ} (hs : 0 < s) {g : E3 → ℝ} (h : Loc s g) (a : Fin 3) : Loc s (dd a g) :=
  loc_dd_of_const hs h.1 h.2 a

/-- Sums of local functions are local. -/
theorem Loc.sum {s : ℝ} {ι : Type} (t : Finset ι) {g : ι → E3 → ℝ} (h : ∀ i ∈ t, Loc s (g i)) :
    Loc s fun y => ∑ i ∈ t, g i y :=
  ⟨ContDiff.sum fun i hi => (h i hi).1, fun y hy => Finset.sum_eq_zero fun i hi => (h i hi).2 y hy⟩

/-- Squares of local functions are local. -/
theorem Loc.sq {s : ℝ} {g : E3 → ℝ} (h : Loc s g) : Loc s fun y => g y ^ 2 :=
  ⟨h.1.pow 2, fun y hy => by simp [h.2 y hy]⟩

/-- Local functions are bounded. -/
theorem Loc.bdd {s : ℝ} {g : E3 → ℝ} (h : Loc s g) : ∃ B, ∀ y, |g y| ≤ B := by
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) s)
      fun y hy => ?_
    by_contra hn
    refine hy (h.2 y ?_)
    have : s < ‖y‖ := by simpa using hn
    exact this.le
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous h.1.continuous
  exact ⟨B, fun y => by simpa using hB y⟩

/-- A common bound for finitely many bounded functions. -/
theorem bdd_fin {ι : Type} [Fintype ι] {g : ι → E3 → ℝ} (h : ∀ i, ∃ B, ∀ y, |g i y| ≤ B) :
    ∃ B, 0 ≤ B ∧ ∀ i y, |g i y| ≤ B := by
  choose B hB using h
  refine ⟨∑ i, |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i y => ?_⟩
  exact (hB i y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ i)))

/-- A nonnegative smooth function with derivatives that vanish far away. -/
structure Cut (s : ℝ) (f : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ y, 0 ≤ f y
  loc : ∀ a, Loc s (dd a f)

/-- All derivatives of a cut-off that are used are bounded. -/
theorem Cut.bounds {s : ℝ} (hs : 0 < s) {f : E3 → ℝ} (h : Cut s f) : ∃ B, 0 ≤ B ∧
    ∀ y, (∀ a, |dd a f y| ≤ B) ∧ (∀ a b, |dd a (dd b f) y| ≤ B) ∧ |lapF f y| ≤ B
      ∧ (∀ a, |dd a (lapF f) y| ≤ B) ∧ |lapF (lapF f) y| ≤ B
      ∧ (∀ a, |dd a (sqF f) y| ≤ B) ∧ |lapF (sqF f) y| ≤ B := by
  have h1 : ∀ a, Loc s (dd a f) := h.loc
  have h2 : ∀ a b, Loc s (dd a (dd b f)) := fun a b => (h1 b).d hs a
  have h3 : Loc s (lapF f) := Loc.sum _ fun a _ => h2 a a
  have h4 : ∀ a, Loc s (dd a (lapF f)) := fun a => h3.d hs a
  have h5 : Loc s (lapF (lapF f)) := Loc.sum _ fun a _ => (h4 a).d hs a
  have h6 : Loc s (sqF f) := Loc.sum _ fun a _ => (h1 a).sq
  have h7 : ∀ a, Loc s (dd a (sqF f)) := fun a => h6.d hs a
  have h8 : Loc s (lapF (sqF f)) := Loc.sum _ fun a _ => (h7 a).d hs a
  obtain ⟨B1, n1, b1⟩ := bdd_fin fun a => (h1 a).bdd
  obtain ⟨B2, n2, b2⟩ := bdd_fin fun p : Fin 3 × Fin 3 => (h2 p.1 p.2).bdd
  obtain ⟨B3, b3⟩ := h3.bdd
  obtain ⟨B4, n4, b4⟩ := bdd_fin fun a => (h4 a).bdd
  obtain ⟨B5, b5⟩ := h5.bdd
  obtain ⟨B7, n7, b7⟩ := bdd_fin fun a => (h7 a).bdd
  obtain ⟨B8, b8⟩ := h8.bdd
  have n3 : 0 ≤ B3 := (abs_nonneg _).trans (b3 0)
  have n5 : 0 ≤ B5 := (abs_nonneg _).trans (b5 0)
  have n8 : 0 ≤ B8 := (abs_nonneg _).trans (b8 0)
  refine ⟨B1 + B2 + B3 + B4 + B5 + B7 + B8, by linarith, fun y => ⟨fun a => ?_, fun a b => ?_,
    ?_, fun a => ?_, ?_, fun a => ?_, ?_⟩⟩
  · linarith [b1 a y]
  · linarith [b2 (a, b) y]
  · linarith [b3 y]
  · linarith [b4 a y]
  · linarith [b5 y]
  · linarith [b7 a y]
  · linarith [b8 y]

/-- The derivatives of a cut-off that are used vanish outside the ball. -/
theorem Cut.zeros {s : ℝ} (hs : 0 < s) {f : E3 → ℝ} (h : Cut s f) {y : E3} (hy : s ≤ ‖y‖) :
    (∀ a, dd a f y = 0) ∧ (∀ a b, dd a (dd b f) y = 0) ∧ lapF f y = 0
      ∧ (∀ a, dd a (lapF f) y = 0) ∧ lapF (lapF f) y = 0
      ∧ (∀ a, dd a (sqF f) y = 0) ∧ lapF (sqF f) y = 0 := by
  have h1 : ∀ a, Loc s (dd a f) := h.loc
  have h2 : ∀ a b, Loc s (dd a (dd b f)) := fun a b => (h1 b).d hs a
  have h3 : Loc s (lapF f) := Loc.sum _ fun a _ => h2 a a
  have h4 : ∀ a, Loc s (dd a (lapF f)) := fun a => h3.d hs a
  have h5 : Loc s (lapF (lapF f)) := Loc.sum _ fun a _ => (h4 a).d hs a
  have h6 : Loc s (sqF f) := Loc.sum _ fun a _ => (h1 a).sq
  have h7 : ∀ a, Loc s (dd a (sqF f)) := fun a => h6.d hs a
  have h8 : Loc s (lapF (sqF f)) := Loc.sum _ fun a _ => (h7 a).d hs a
  exact ⟨fun a => (h1 a).2 y hy, fun a b => (h2 a b).2 y hy, h3.2 y hy, fun a => (h4 a).2 y hy,
    h5.2 y hy, fun a => (h7 a).2 y hy, h8.2 y hy⟩

/-- A nonnegative function on the line with second derivative `≤ K` has `g'² ≤ 2 K g`. -/
theorem glaeser_line {g g' g'' : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (h0 : ∀ t, 0 ≤ g t)
    (h1 : ∀ t, HasDerivAt g (g' t) t) (h2 : ∀ t, HasDerivAt g' (g'' t) t) (h3 : ∀ t, g'' t ≤ K) :
    g' 0 ^ 2 ≤ 2 * K * g 0 := by
  have hk' : ∀ t, HasDerivAt (fun t => g' 0 + K * t - g' t) (K - g'' t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul K).const_add (g' 0)).sub (h2 t)
    rw [mul_one] at this
    exact this
  have mono : Monotone fun t => g' 0 + K * t - g' t :=
    monotone_of_hasDerivAt_nonneg hk' fun t => sub_nonneg.2 (h3 t)
  have hk : ∀ t, HasDerivAt (fun t => g 0 + g' 0 * t + K / 2 * t ^ 2 - g t)
      (g' 0 + K * t - g' t) t := fun t => by
    have := ((((hasDerivAt_id t).const_mul (g' 0)).const_add (g 0)).add
      ((hasDerivAt_pow 2 t).const_mul (K / 2))).sub (h1 t)
    refine this.congr_deriv ?_
    norm_num; ring
  have key : ∀ t, 0 ≤ g 0 + g' 0 * t + K / 2 * t ^ 2 - g t := by
    intro t
    have z0 : g 0 + g' 0 * 0 + K / 2 * 0 ^ 2 - g 0 = 0 := by ring
    have d0 : g' 0 + K * 0 - g' 0 = 0 := by ring
    have cont : Continuous fun t => g 0 + g' 0 * t + K / 2 * t ^ 2 - g t :=
      continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
    rcases le_total 0 t with ht | ht
    · have m : MonotoneOn (fun t => g 0 + g' 0 * t + K / 2 * t ^ 2 - g t) (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) cont.continuousOn
          (fun x _ => (hk x).hasDerivWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have := mono (le_of_lt hx : (0 : ℝ) ≤ x)
        simp only at this
        linarith
      have := m Set.self_mem_Ici ht ht
      simp only at this
      linarith
    · have m : AntitoneOn (fun t => g 0 + g' 0 * t + K / 2 * t ^ 2 - g t) (Set.Iic 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) cont.continuousOn
          (fun x _ => (hk x).hasDerivWithinAt) fun x hx => ?_
        rw [interior_Iic] at hx
        have := mono (le_of_lt hx : x ≤ (0 : ℝ))
        simp only at this
        linarith
      have := m ht Set.self_mem_Iic ht
      simp only at this
      linarith
  have := key (-g' 0 / K)
  have e : g 0 + g' 0 * (-g' 0 / K) + K / 2 * (-g' 0 / K) ^ 2 = g 0 - g' 0 ^ 2 / (2 * K) := by
    field_simp; ring
  rw [e] at this
  have h4 : g' 0 ^ 2 / (2 * K) ≤ g 0 := by linarith [h0 (-g' 0 / K)]
  rw [div_le_iff₀ (by positivity)] at h4
  linarith

/-- `|∂_a f|² ≤ 2 K f` for a nonnegative smooth `f` with `∂_a² f ≤ K`. -/
theorem glaeser {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ y, 0 ≤ f y) {K : ℝ} (hK : 0 < K)
    (a : Fin 3) (h2 : ∀ y, dd a (dd a f) y ≤ K) (y : E3) : dd a f y ^ 2 ≤ 2 * K * f y := by
  set v : E3 := EuclideanSpace.single a 1
  have line : ∀ (u : E3 → ℝ), ContDiff ℝ ∞ u → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => u (y + t • v)) (dd a u (y + t • v)) t := by
    intro u hu t
    have l : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact ((hu.differentiable (by simp) (y + t • v)).hasFDerivAt).comp_hasDerivAt t l
  have := glaeser_line (g := fun t => f (y + t • v)) (g' := fun t => dd a f (y + t • v))
    (g'' := fun t => dd a (dd a f) (y + t • v)) hK (fun t => h0 _) (line f hf)
    (line _ (dd_smooth hf a)) (fun t => h2 _)
  simpa using this

/-! ### The two cut-offs -/

/-- `χ₀` is smooth. -/
theorem chi0_smooth (ρ : ℝ) : ContDiff ℝ ∞ (chi0 ρ) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- `χ` is smooth. -/
theorem chi_smooth (ρ : ℝ) : ContDiff ℝ ∞ (chi ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- `χ₀ = 1` for `|c| ≥ 2ρ`. -/
theorem chi0_one {ρ : ℝ} (hρ : 0 < ρ) {c : E3} (h : 2 * ρ ≤ ‖c‖) : chi0 ρ c = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `χ = 1` for `|y| ≤ 5ρ`. -/
theorem chi_one {ρ : ℝ} (hρ : 0 < ρ) {y : E3} (h : ‖y‖ ≤ 5 * ρ) : chi ρ y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg y) h 2
  nlinarith

/-- `χ = 0` for `|y| ≥ 6ρ`. -/
theorem chi_zero {ρ : ℝ} (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) : chi ρ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- `χ₀` is a cut-off. -/
theorem chi0_cut {ρ : ℝ} (hρ : 0 < ρ) : Cut (6 * ρ) (chi0 ρ) :=
  ⟨chi0_smooth ρ, fun _ => Real.smoothTransition.nonneg _, fun a =>
    loc_dd_of_const (c := 1) (by positivity) (chi0_smooth ρ)
      (fun _ h => chi0_one hρ (le_trans (by linarith) h)) a⟩

/-- `χ` is a cut-off. -/
theorem chi_cut {ρ : ℝ} (hρ : 0 < ρ) : Cut (6 * ρ) (chi ρ) :=
  ⟨chi_smooth ρ, fun _ => Real.smoothTransition.nonneg _, fun a =>
    loc_dd_of_const (c := 0) (by positivity) (chi_smooth ρ) (fun _ h => chi_zero hρ h) a⟩

end Results.Wall.Wts

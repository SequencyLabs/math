module

public import NextOrder.Fourth.DefsGauss

/-!
# The argument principle on a rectangle

Finished proofs of the plan `notes/plan4/GAUSS-A.md`: the number of zeros on a segment is at most
the
winding number along the boundary of a rectangle that contains it.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth.Gauss

section Winding

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

noncomputable def rectInt (f : ℂ → ℂ) (a b c e : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) + I * (∫ y : ℝ in c..e, f (b + y * I))
    - (∫ x : ℝ in a..b, f (x + e * I)) - I * ∫ y : ℝ in c..e, f (a + y * I)

theorem integral_inv_hor {u : ℂ} {a b s : ℝ} (k : ℂ) (hk : k ≠ 0)
    (h : ∀ x : ℝ, k * ((x : ℂ) + s * I - u) ∈ slitPlane) :
    ∫ x : ℝ in a..b, ((x : ℂ) + s * I - u)⁻¹ =
      log (k * (b + s * I - u)) - log (k * (a + s * I - u)) := by
  have hne (x : ℝ) : (x : ℂ) + s * I - u ≠ 0 := fun h0 => by
    have := h x; rw [h0, mul_zero] at this; exact zero_notMem_slitPlane this
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => log (k * ((x : ℂ) + s * I - u)))
      (((x : ℂ) + s * I - u)⁻¹) x := by
    have h1 : HasDerivAt (fun x : ℝ => k * ((x : ℂ) + s * I - u)) (k * 1) x :=
      ((((hasDerivAt_id x).ofReal_comp).add_const _).sub_const _).const_mul k
    refine (h1.clog_real (h x)).congr_deriv ?_
    have := hne x; field_simp
  refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (k * ((x : ℂ) + s * I - u)))
    (fun x _ => hd x) (Continuous.intervalIntegrable ?_ _ _)
  exact Continuous.inv₀ (by fun_prop) hne

theorem integral_inv_ver {u : ℂ} {a c e : ℝ} (k : ℂ) (hk : k ≠ 0)
    (h : ∀ y ∈ uIcc c e, k * ((a : ℂ) + y * I - u) ∈ slitPlane) :
    I * ∫ y : ℝ in c..e, ((a : ℂ) + y * I - u)⁻¹ =
      log (k * (a + e * I - u)) - log (k * (a + c * I - u)) := by
  have hne (y : ℝ) (hy : y ∈ uIcc c e) : (a : ℂ) + y * I - u ≠ 0 := fun h0 => by
    have := h y hy; rw [h0, mul_zero] at this; exact zero_notMem_slitPlane this
  rw [← intervalIntegral.integral_const_mul]
  refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => log (k * ((a : ℂ) + y * I - u)))
    (fun y hy => ?_) (ContinuousOn.intervalIntegrable ?_)
  · have h1 : HasDerivAt (fun y : ℝ => k * ((a : ℂ) + y * I - u)) (k * (1 * I)) y :=
      ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add _ |>.sub_const _).const_mul k
    refine (h1.clog_real (h y hy)).congr_deriv ?_
    have := hne y hy; field_simp
  · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) hne)

/-- **Winding number of a rectangle.** -/
theorem rectInt_inv {u : ℂ} {a b c e : ℝ} (h1 : a < u.re) (h2 : u.re < b) (h3 : c < u.im)
    (h4 : u.im < e) : rectInt (fun z => (z - u)⁻¹) a b c e = 2 * Real.pi * I := by
  have spl (x : ℝ) (hx : x ≠ u.re) : (∫ y : ℝ in c..e, ((x : ℂ) + y * I - u)⁻¹) =
      (∫ y : ℝ in c..u.im, ((x : ℂ) + y * I - u)⁻¹) + ∫ y : ℝ in u.im..e,
          ((x : ℂ) + y * I - u)⁻¹ := by
    have hc : Continuous fun y : ℝ => ((x : ℂ) + y * I - u)⁻¹ := by
      refine Continuous.inv₀ (by fun_prop) fun y h0 => hx ?_
      have := congrArg re h0; simp at this; linarith
    exact (integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
  unfold rectInt
  rw [spl b h2.ne', spl a h1.ne, mul_add, mul_add]
  rw [integral_inv_hor (s := c) I I_ne_zero fun x => ?_,
      integral_inv_hor (s := e) (-I) (by simp) fun x => ?_,
    integral_inv_ver (a := b) (c := c) (e := u.im) I I_ne_zero fun y hy => ?_,
    integral_inv_ver (a := b) (c := u.im) (e := e) (-I) (by simp) fun y hy => ?_,
    integral_inv_ver (a := a) (c := c) (e := u.im) I I_ne_zero fun y hy => ?_,
    integral_inv_ver (a := a) (c := u.im) (e := e) (-I) (by simp) fun y hy => ?_]
  · have eB : (b : ℂ) + u.im * I - u = ((b - u.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have eA : (a : ℂ) + u.im * I - u = -((u.re - a : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have p1 : 0 < b - u.re := by linarith
    have p2 : 0 < u.re - a := by linarith
    rw [eB, eA]
    have l1 : log (I * ((b - u.re : ℝ) : ℂ)) = Real.log (b - u.re) + Real.pi / 2 * I := by
      rw [mul_comm, log_ofReal_mul p1 I_ne_zero, log_I]
    have l2 : log (I * -((u.re - a : ℝ) : ℂ)) = Real.log (u.re - a) - Real.pi / 2 * I := by
      rw [show I * -((u.re - a : ℝ) : ℂ) = ((u.re - a : ℝ) : ℂ) * (-I) by ring,
        log_ofReal_mul p2 (by simp), log_neg_I]; ring
    have l3 : log (-I * ((b - u.re : ℝ) : ℂ)) = Real.log (b - u.re) - Real.pi / 2 * I := by
      rw [mul_comm, log_ofReal_mul p1 (by simp), log_neg_I]; ring
    have l4 : log (-I * -((u.re - a : ℝ) : ℂ)) = Real.log (u.re - a) + Real.pi / 2 * I := by
      rw [show -I * -((u.re - a : ℝ) : ℂ) = ((u.re - a : ℝ) : ℂ) * I by ring,
        log_ofReal_mul p2 I_ne_zero, log_I]
    rw [l1, l2, l3, l4]; ring
  all_goals first
    | (rw [mem_slitPlane_iff]; left; simp; linarith)
    | (rw [uIcc_of_le (by linarith)] at hy
       rw [mem_slitPlane_iff]; right; simp; intro h0; linarith)

/-- An entire function that is not identically zero: split off one zero completely. -/
theorem exists_factor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z w : ℂ) (hw : F w ≠ 0) :
    ∃ (n : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g z ≠ 0 ∧ (F z = 0 → 1 ≤ n) ∧
        ∀ u, F u = (u - z) ^ n * g u := by
  have hA : AnalyticAt ℂ F z := hF.analyticAt z
  have hne : analyticOrderAt F z ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    have := (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      (g := 0) (fun _ _ => analyticAt_const) h
    exact hw (by rw [this]; rfl)
  obtain ⟨g₀, hg₀, hg₀z, hg₀e⟩ := (hA.analyticOrderAt_ne_top).1 hne
  set n := analyticOrderNatAt F z
  let g : ℂ → ℂ := fun u => if u = z then g₀ z else F u / (u - z) ^ n
  have hgn : g =ᶠ[𝓝 z] g₀ := by
    filter_upwards [hg₀e] with u hu
    by_cases h : u = z
    · simp [g, h]
    · have : u - z ≠ 0 := sub_ne_zero.2 h
      simp only [g, ite_eq_right h]; rw [hu, smul_eq_mul]; field_simp
  refine ⟨n, g, fun u => ?_, ?_, fun h0 => ?_, fun u => ?_⟩
  · by_cases h : u = z
    · rw [h]; exact hg₀.differentiableAt.congr_of_eventuallyEq hgn
    · have e : g =ᶠ[𝓝 u] fun u => F u / (u - z) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with x hx using ite_eq_right hx
      refine DifferentiableAt.congr_of_eventuallyEq ?_ e
      exact (hF u).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))
  · simpa [g] using hg₀z
  · by_contra hn
    have : n = 0 := by omega
    have h1 := hg₀e.self_of_nhds
    simp only [this, h0, pow_zero, one_smul] at h1
    exact hg₀z h1.symm
  · by_cases h : u = z
    · have := hg₀e.self_of_nhds
      rw [h]; simp only [g, ite_true]; simpa using this
    · have : u - z ≠ 0 := sub_ne_zero.2 h
      simp only [g, ite_eq_right h]; field_simp

/-- **Argument principle on a rectangle**, with the number of distinct zeros as a lower bound. -/
theorem winding {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    ∀ (Z : Finset ℂ) (F : ℂ → ℂ), Differentiable ℂ F →
      (∀ z, F z = 0 → z ∈ [[a, b]] ×ℂ [[c, e]] → z ∈ Z) → (∀ z ∈ Z, F z = 0 ∧
          z ∈ Ioo a b ×ℂ Ioo c e) →
      ∃ m : ℕ, Z.card ≤ m ∧ rectInt (fun z => deriv F z / F z) a b c e = m * (2 * Real.pi * I) := by
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro F hF h1 _
    refine ⟨0, le_rfl, ?_⟩
    have := integral_boundary_rect_eq_zero_of_differentiableOn (fun z => deriv F z / F z) (a +
        c * I) (b + e * I) ?_
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero,
        add_im, mul_im, zero_add, smul_eq_mul] at this
      rw [rectInt, Nat.cast_zero, zero_mul, ← this]; ring
    · intro z hz
      have hz' : F z ≠ 0 := fun h0 => by
        have := h1 z h0 (by simpa using hz); simp at this
      have d : Differentiable ℂ (deriv F) := (hF.contDiff (n := 2)).differentiable_deriv_two
      exact ((d z).div (hF z) hz').differentiableWithinAt
  | insert z₀ Z hz₀ ih =>
    intro F hF h1 h2
    obtain ⟨hF0, hin⟩ := h2 z₀ (Finset.mem_insert_self _ _)
    -- a point where `F ≠ 0`
    have hw : F (a + c * I) ≠ 0 := fun h0 => by
      have := (h2 _ (h1 _ h0 (by simp [mem_reProdIm]))).2
      simp [mem_reProdIm] at this
    obtain ⟨n, g, hg, hgz, hn, hfac⟩ := exists_factor hF z₀ _ hw
    have hgF (z : ℂ) (h : z ≠ z₀) : g z = 0 ↔ F z = 0 := by
      rw [hfac z]; simp [sub_ne_zero.2 h]
    obtain ⟨m, hm, hmI⟩ := ih g hg (fun z hz hzK => by
      have hne : z ≠ z₀ := fun h => hgz (h ▸ hz)
      exact (Finset.mem_insert.1 (h1 z ((hgF z hne).1 hz) hzK)).resolve_left hne) (fun z hz => by
      have hne : z ≠ z₀ := fun h => hz₀ (h ▸ hz)
      have := h2 z (Finset.mem_insert_of_mem hz)
      exact ⟨(hgF z hne).2 this.1, this.2⟩)
    refine ⟨n + m, by rw [Finset.card_insert_of_notMem hz₀]; have := hn hF0; omega, ?_⟩
    -- the logarithmic derivative splits on the boundary
    have hld (z : ℂ) (hz : z ∈ [[a, b]] ×ℂ [[c, e]]) (hz' : z ∉ Ioo a b ×ℂ Ioo c e) :
        deriv F z / F z = n * (z - z₀)⁻¹ + deriv g z / g z := by
      have hne : z ≠ z₀ := fun h => hz' (h ▸ hin)
      have hz0 : z - z₀ ≠ 0 := sub_ne_zero.2 hne
      have hFz : F z ≠ 0 := fun h0 => hz' (h2 z (h1 z h0 hz)).2
      have hgz' : g z ≠ 0 := fun h0 => hFz ((hgF z hne).1 h0)
      have e1 : F = fun u => (u - z₀) ^ n * g u := funext hfac
      have e2 : HasDerivAt F (n * (z - z₀) ^ (n - 1) * 1 * g z + (z - z₀) ^ n * deriv g z) z := by
        rw [e1]
        exact (((hasDerivAt_id z).sub_const z₀).pow n).mul (hg z).hasDerivAt
      rw [e2.deriv, hfac z]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have : (z - z₀) ^ n = (z - z₀) ^ (n - 1) * (z - z₀) := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [this]; field_simp
    have cont : ContinuousOn (fun z => (n : ℂ) * (z - z₀)⁻¹) (([[a, b]] ×ℂ [[c,
        e]]) \ (Ioo a b ×ℂ Ioo c e)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h => hz.2 ?_)
      rw [sub_eq_zero.1 h]; exact hin
    have contg : ContinuousOn (fun z => deriv g z / g z) (([[a, b]] ×ℂ [[c,
        e]]) \ (Ioo a b ×ℂ Ioo c e)) := by
      have d : Differentiable ℂ (deriv g) := (hg.contDiff (n := 2)).differentiable_deriv_two
      refine d.continuous.continuousOn.div hg.continuous.continuousOn fun z hz h => hz.2 ?_
      have hne : z ≠ z₀ := fun h' => hgz (h' ▸ h)
      exact (h2 z (h1 z ((hgF z hne).1 h) hz.1)).2
    have hor (s : ℝ) (hs : s = c ∨ s = e) : MapsTo (fun x : ℝ => (x : ℂ) + s * I) [[a, b]]
        (([[a, b]] ×ℂ [[c, e]]) \ (Ioo a b ×ℂ Ioo c e)) := fun x hx => by
      refine ⟨?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp [mem_reProdIm, hx]
      · rcases hs with rfl | rfl <;> simp [mem_reProdIm]
    have ver (s : ℝ) (hs : s = a ∨ s = b) : MapsTo (fun y : ℝ => (s : ℂ) + y * I) [[c, e]]
        (([[a, b]] ×ℂ [[c, e]]) \ (Ioo a b ×ℂ Ioo c e)) := fun x hx => by
      refine ⟨?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp [mem_reProdIm, hx]
      · rcases hs with rfl | rfl <;> simp [mem_reProdIm]
    have H (s : ℝ) (hs : s = c ∨ s = e) : ∫ x : ℝ in a..b, deriv F (x + s * I) / F (x + s * I) =
        n * (∫ x : ℝ in a..b, ((x : ℂ) + s * I - z₀)⁻¹) + ∫ x : ℝ in a..b,
            deriv g (x + s * I) / g (x + s * I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun x hx => hld _ (hor s hs hx).1 (hor s hs hx).2
      · exact (cont.comp (by fun_prop) (hor s hs)).intervalIntegrable
      · exact (contg.comp (by fun_prop) (hor s hs)).intervalIntegrable
    have Vv (s : ℝ) (hs : s = a ∨ s = b) : ∫ y : ℝ in c..e, deriv F (s + y * I) / F (s + y * I) =
        n * (∫ y : ℝ in c..e, ((s : ℂ) + y * I - z₀)⁻¹) + ∫ y : ℝ in c..e,
            deriv g (s + y * I) / g (s + y * I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun x hx => hld _ (ver s hs hx).1 (ver s hs hx).2
      · exact (cont.comp (by fun_prop) (ver s hs)).intervalIntegrable
      · exact (contg.comp (by fun_prop) (ver s hs)).intervalIntegrable
    have w1 := rectInt_inv (u := z₀) (a := a) (b := b) (c := c) (e :=
        e) hin.1.1 hin.1.2 hin.2.1 hin.2.2
    rw [rectInt] at w1 hmI ⊢
    rw [H c (Or.inl rfl), H e (Or.inr rfl), Vv a (Or.inl rfl), Vv b (Or.inr rfl)]
    push_cast
    linear_combination (n : ℂ) * w1 + hmI

end Winding

end NextOrder.Fourth.Gauss

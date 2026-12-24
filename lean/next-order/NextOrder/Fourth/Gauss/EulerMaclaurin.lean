module

public import NextOrder.Fourth.DefsGauss

/-!
# Euler-Maclaurin with two kinds of end points (S2)

On one cell the error is written as a function of the length of the cell; its derivative is a
combination of Taylor remainders.  The function is `C³` only inside `(0,x₀)`, with continuity of
`g`, `g'` at the end points.  The last cell contains `x₀`; there `|g| ≤ V (x₀-x)²/2` is enough.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss

/-- A derivative of size `C t^k` gives a difference of size `C t^(k+1)/(k+1)`. -/
theorem G6.bound_pow {E E' : ℝ → ℝ} {T C : ℝ} (k : ℕ) (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t) (hb : ∀ t ∈ Ioo 0 T, |E' t| ≤ C * t ^ k)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |E t - E 0| ≤ C * t ^ (k + 1) / (k + 1) := by
  have hP : ∀ s : ℝ, HasDerivAt (fun s : ℝ => C * s ^ (k + 1) / (k + 1)) (C * s ^ k) s := by
    intro s
    refine (((hasDerivAt_pow (k + 1) s).const_mul C).div_const _).congr_deriv ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hPc : Continuous fun s : ℝ => C * s ^ (k + 1) / (k + 1) :=
    continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have m1 : MonotoneOn (fun s => C * s ^ (k + 1) / (k + 1) - E s) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hPc.continuousOn.sub hc) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hP s).sub (hd s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h' : HasDerivAt (fun s => C * s ^ (k + 1) / (k + 1) - E s) (C * s ^ k - E' s) s :=
        (hP s).sub (hd s hs)
      rw [h'.deriv]
      linarith [(abs_le.1 (hb s hs)).2]
  have m2 : MonotoneOn (fun s => C * s ^ (k + 1) / (k + 1) + E s) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hPc.continuousOn.add hc) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hP s).add (hd s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h' : HasDerivAt (fun s => C * s ^ (k + 1) / (k + 1) + E s) (C * s ^ k + E' s) s :=
        (hP s).add (hd s hs)
      rw [h'.deriv]
      linarith [(abs_le.1 (hb s hs)).1]
  have h1 := m1 h0 ht ht.1
  have h2 := m2 h0 ht ht.1
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero, zero_div] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Taylor with the third derivative, from an interior point `m` to `m + σ u`, `σ = ±1`. -/
theorem G6.taylor {g g₁ g₂ g₃ : ℝ → ℝ} {a b V : ℝ} (c₀ : ContinuousOn g (Icc a b))
    (c₁ : ContinuousOn g₁ (Icc a b)) (h₁ : ∀ x ∈ Ioo a b, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₂ x) x) (h₃ : ∀ x ∈ Ioo a b, HasDerivAt g₂ (g₃ x) x)
    (hV : ∀ x ∈ Ioo a b, |g₃ x| ≤ V) {m σ u : ℝ} (hm : m ∈ Ioo a b) (hσ : σ = 1 ∨ σ = -1)
    (hu : 0 ≤ u) (hmu : m + σ * u ∈ Icc a b) :
    (m + σ * u ∈ Ioo a b → |g₂ (m + σ * u) - g₂ m| ≤ V * u) ∧
    |g₁ (m + σ * u) - g₁ m - σ * u * g₂ m| ≤ V * u ^ 2 / 2 ∧
    |g (m + σ * u) - g m - σ * u * g₁ m - u ^ 2 / 2 * g₂ m| ≤ V * u ^ 3 / 6 := by
  have hs2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hin : ∀ s ∈ Ioo 0 u, m + σ * s ∈ Ioo a b := by
    rintro s ⟨h0, h1⟩
    obtain ⟨p1, p2⟩ := hm
    obtain ⟨p3, p4⟩ := hmu
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hin' : ∀ s ∈ Icc 0 u, m + σ * s ∈ Icc a b := by
    rintro s ⟨h0, h1⟩
    obtain ⟨p1, p2⟩ := hm
    obtain ⟨p3, p4⟩ := hmu
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hl : ∀ s : ℝ, HasDerivAt (fun s => m + σ * s) σ s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul σ).const_add m
  have hlc : Continuous fun s : ℝ => m + σ * s := by fun_prop
  -- second derivative
  have A : ∀ s ∈ Icc 0 u, m + σ * s ∈ Ioo a b → |g₂ (m + σ * s) - g₂ m| ≤ V * s := by
    intro s hs hs'
    have hin2 : ∀ r ∈ Icc 0 s, m + σ * r ∈ Ioo a b := by
      rintro r ⟨h0, h1⟩
      obtain ⟨p1, p2⟩ := hm
      obtain ⟨p3, p4⟩ := hs'
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    have := G6.bound_pow (E := fun r => g₂ (m + σ * r)) (E' := fun r => g₃ (m + σ * r) * σ)
      (T := s) (C := V) 0
      (fun r hr => ((h₃ _ (hin2 r hr)).continuousAt.comp_of_eq hlc.continuousAt
        rfl).continuousWithinAt)
      (fun r hr => (h₃ _ (hin2 r ⟨hr.1.le, hr.2.le⟩)).comp r (hl r))
      (fun r hr => by
        have h := hV _ (hin2 r ⟨hr.1.le, hr.2.le⟩)
        rcases hσ with rfl | rfl <;> simpa using h) (t := s) ⟨hs.1, le_rfl⟩
    simpa using this
  have B : ∀ s ∈ Icc 0 u, |g₁ (m + σ * s) - g₁ m - σ * s * g₂ m| ≤ V * s ^ 2 / 2 := by
    intro s hs
    have := G6.bound_pow (E := fun r => g₁ (m + σ * r) - σ * r * g₂ m)
      (E' := fun r => g₂ (m + σ * r) * σ - σ * g₂ m) (T := u) (C := V) 1
      ((c₁.comp hlc.continuousOn hin').sub (by fun_prop))
      (fun r hr => ((h₂ _ (hin r hr)).comp r (hl r)).sub
        (by simpa using ((hasDerivAt_id r).const_mul σ).mul_const (g₂ m)))
      (fun r hr => by
        have h := A r ⟨hr.1.le, hr.2.le⟩ (hin r hr)
        have e : g₂ (m + σ * r) * σ - σ * g₂ m = σ * (g₂ (m + σ * r) - g₂ m) := by ring
        rw [e]
        rcases hσ with rfl | rfl <;> simpa [abs_sub_comm] using h) hs
    norm_num at this
    have e : g₁ (m + σ * s) - g₁ m - σ * s * g₂ m = g₁ (m + σ * s) - σ * s * g₂ m - g₁ m := by
      ring
    rwa [e]
  refine ⟨A u ⟨hu, le_rfl⟩, B u ⟨hu, le_rfl⟩, ?_⟩
  have := G6.bound_pow (E := fun r => g (m + σ * r) - σ * r * g₁ m - r ^ 2 / 2 * g₂ m)
    (E' := fun r => g₁ (m + σ * r) * σ - σ * g₁ m - r * g₂ m) (T := u) (C := V / 2) 2
    (((c₀.comp hlc.continuousOn hin').sub (by fun_prop)).sub (by fun_prop))
    (fun r hr => (((h₁ _ (hin r hr)).comp r (hl r)).sub
        (by simpa using ((hasDerivAt_id r).const_mul σ).mul_const (g₁ m))).sub
        (by simpa using ((hasDerivAt_pow 2 r).div_const 2).mul_const (g₂ m)))
    (fun r hr => by
      have h := B r ⟨hr.1.le, hr.2.le⟩
      have e : g₁ (m + σ * r) * σ - σ * g₁ m - r * g₂ m =
          σ * (g₁ (m + σ * r) - g₁ m - σ * r * g₂ m) := by linear_combination r * g₂ m * hs2
      rw [e]
      have e2 : |σ * (g₁ (m + σ * r) - g₁ m - σ * r * g₂ m)| =
          |g₁ (m + σ * r) - g₁ m - σ * r * g₂ m| := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
      rw [e2]; linarith) (t := u) ⟨hu, le_rfl⟩
  norm_num at this
  have e : g (m + σ * u) - g m - σ * u * g₁ m - u ^ 2 / 2 * g₂ m =
      g (m + σ * u) - σ * u * g₁ m - u ^ 2 / 2 * g₂ m - g m := by ring
  rw [e]
  linarith

section Cell

variable {g g₁ g₂ g₃ : ℝ → ℝ} {a h V : ℝ}

theorem G6.prim_deriv (c₀ : ContinuousOn g (Icc a (a + h)))
    (h₁ : ∀ x ∈ Ioo a (a + h), HasDerivAt g (g₁ x) x) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun t => ∫ x in a..a + t, g x) (g (a + t)) t := by
  have hm : a + t ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hi : IntervalIntegrable g volume a (a + t) := by
    refine (c₀.mono ?_).intervalIntegrable
    rw [uIcc_of_le hm.1.le]
    exact Icc_subset_Icc_right hm.2.le
  have hc : ContinuousOn g (Ioo a (a + h)) := c₀.mono Ioo_subset_Icc_self
  have := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hm) (h₁ _ hm).continuousAt
  exact this.comp_const_add a t

theorem G6.prim_cont (hh : 0 ≤ h) (c₀ : ContinuousOn g (Icc a (a + h))) :
    ContinuousOn (fun t => ∫ x in a..a + t, g x) (Icc 0 h) := by
  have hi : IntegrableOn g (uIcc a (a + h)) := by
    rw [uIcc_of_le (by linarith)]
    exact c₀.integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le (by linarith)] at this
  exact this.comp (f := fun t => a + t) (by fun_prop)
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The midpoint rule on one cell. -/
theorem G6.cell_mid (hh : 0 < h) (c₀ : ContinuousOn g (Icc a (a + h)))
    (c₁ : ContinuousOn g₁ (Icc a (a + h))) (h₁ : ∀ x ∈ Ioo a (a + h), HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo a (a + h), HasDerivAt g₁ (g₂ x) x)
    (h₃ : ∀ x ∈ Ioo a (a + h), HasDerivAt g₂ (g₃ x) x)
    (hV : ∀ x ∈ Ioo a (a + h), |g₃ x| ≤ V) :
    |(∫ x in a..a + h, g x) - h * g (a + h / 2) - h ^ 2 / 24 * (g₁ (a + h) - g₁ a)| ≤
      V * h ^ 4 / 24 := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV (a + h / 2) ⟨by linarith, by linarith⟩)
  have hc' : ContinuousOn (fun t : ℝ => a + t) (Icc 0 h) := by fun_prop
  have hc'' : ContinuousOn (fun t : ℝ => a + t / 2) (Icc 0 h) := by fun_prop
  have := G6.bound_pow (E := fun t => (∫ x in a..a + t, g x) - t * g (a + t / 2) -
      t ^ 2 / 24 * (g₁ (a + t) - g₁ a))
    (E' := fun t => g (a + t) - (g (a + t / 2) + t * (g₁ (a + t / 2) * (1 / 2))) -
      (t / 12 * (g₁ (a + t) - g₁ a) + t ^ 2 / 24 * g₂ (a + t))) (T := h) (C := V / 6) 3
    (((G6.prim_cont hh.le c₀).sub (continuousOn_id.mul (c₀.comp hc'' fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩))).sub
      ((by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2 / 24) _).mul
        ((c₁.comp hc' fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
          continuousOn_const)))
    (fun t ht => by
      have p1 : a + t ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have p2 : a + t / 2 ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
      have d1 := G6.prim_deriv c₀ h₁ ht
      have d2 : HasDerivAt (fun t => g (a + t / 2)) (g₁ (a + t / 2) * (1 / 2)) t :=
        (h₁ _ p2).comp t (((hasDerivAt_id t).div_const 2).const_add a)
      have d3 : HasDerivAt (fun t => g₁ (a + t)) (g₂ (a + t)) t := (h₂ _ p1).comp_const_add a t
      have d4 := ((hasDerivAt_pow 2 t).div_const 24).mul (d3.sub_const (g₁ a))
      refine ((d1.sub ((hasDerivAt_id t).mul d2)).sub d4).congr_deriv ?_
      simp only [id]
      push_cast
      ring)
    (fun t ht => by
      have h0 := ht.1
      have p1 : a + t / 2 + 1 * (t / 2) ∈ Ioo a (a + h) := by
        constructor <;> linarith [ht.1, ht.2]
      have p2 : a + t / 2 ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
      have p3 : a + t / 2 + -1 * (t / 2) ∈ Icc a (a + h) := by
        constructor <;> linarith [ht.1, ht.2]
      have T1 := G6.taylor c₀ c₁ h₁ h₂ h₃ hV p2 (Or.inl rfl) (u := t / 2) (by linarith)
        (Ioo_subset_Icc_self p1)
      have T2 := G6.taylor c₀ c₁ h₁ h₂ h₃ hV p2 (Or.inr rfl) (u := t / 2) (by linarith) p3
      have e1 : a + t / 2 + 1 * (t / 2) = a + t := by ring
      have e2 : a + t / 2 + -1 * (t / 2) = a := by ring
      rw [e1] at T1 p1
      rw [e2] at T2
      have k1 := abs_le.1 (T1.1 p1)
      have k2 := abs_le.1 T1.2.1
      have k3 := abs_le.1 T1.2.2
      have k4 := abs_le.1 T2.2.1
      have q1 := mul_le_mul_of_nonneg_left k1.1 (by positivity : 0 ≤ t ^ 2 / 24)
      have q2 := mul_le_mul_of_nonneg_left k1.2 (by positivity : 0 ≤ t ^ 2 / 24)
      have q3 := mul_le_mul_of_nonneg_left k2.1 (by positivity : 0 ≤ t / 12)
      have q4 := mul_le_mul_of_nonneg_left k2.2 (by positivity : 0 ≤ t / 12)
      have q5 := mul_le_mul_of_nonneg_left k4.1 (by positivity : 0 ≤ t / 12)
      have q6 := mul_le_mul_of_nonneg_left k4.2 (by positivity : 0 ≤ t / 12)
      have hp : 0 ≤ V * t ^ 3 := by positivity
      rw [abs_le]
      constructor <;> nlinarith [k3.1, k3.2]) (t := h) ⟨hh.le, le_rfl⟩
  norm_num at this
  linarith

/-- The trapezoidal rule on one cell. -/
theorem G6.cell_trap (hh : 0 < h) (c₀ : ContinuousOn g (Icc a (a + h)))
    (c₁ : ContinuousOn g₁ (Icc a (a + h))) (h₁ : ∀ x ∈ Ioo a (a + h), HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo a (a + h), HasDerivAt g₁ (g₂ x) x)
    (h₃ : ∀ x ∈ Ioo a (a + h), HasDerivAt g₂ (g₃ x) x)
    (hV : ∀ x ∈ Ioo a (a + h), |g₃ x| ≤ V) :
    |(∫ x in a..a + h, g x) - h / 2 * (g a + g (a + h)) + h ^ 2 / 12 * (g₁ (a + h) - g₁ a)| ≤
      V * h ^ 4 / 24 := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV (a + h / 2) ⟨by linarith, by linarith⟩)
  have hc' : ContinuousOn (fun t : ℝ => a + t) (Icc 0 h) := by fun_prop
  have hmap : ∀ t ∈ Icc 0 h, a + t ∈ Icc a (a + h) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := G6.bound_pow (E := fun t => (∫ x in a..a + t, g x) - t / 2 * (g a + g (a + t)) +
      t ^ 2 / 12 * (g₁ (a + t) - g₁ a))
    (E' := fun t => g (a + t) - (1 / 2 * (g a + g (a + t)) + t / 2 * g₁ (a + t)) +
      (t / 6 * (g₁ (a + t) - g₁ a) + t ^ 2 / 12 * g₂ (a + t))) (T := h) (C := V / 6) 3
    (((G6.prim_cont hh.le c₀).sub ((by fun_prop : ContinuousOn (fun t : ℝ => t / 2) _).mul
      (continuousOn_const.add (c₀.comp hc' hmap)))).add
      ((by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2 / 12) _).mul
        ((c₁.comp hc' hmap).sub continuousOn_const)))
    (fun t ht => by
      have p1 : a + t ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have d1 := G6.prim_deriv c₀ h₁ ht
      have d2 : HasDerivAt (fun t => g (a + t)) (g₁ (a + t)) t := (h₁ _ p1).comp_const_add a t
      have d3 : HasDerivAt (fun t => g₁ (a + t)) (g₂ (a + t)) t := (h₂ _ p1).comp_const_add a t
      have d4 := ((hasDerivAt_pow 2 t).div_const 12).mul (d3.sub_const (g₁ a))
      refine ((d1.sub (((hasDerivAt_id t).div_const 2).mul (d2.const_add (g a)))).add
        d4).congr_deriv ?_
      simp only [id]
      push_cast
      ring)
    (fun t ht => by
      have h0 := ht.1
      have p2 : a + t ∈ Ioo a (a + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have p3 : a + t + -1 * t ∈ Icc a (a + h) := by
        constructor <;> linarith [ht.1, ht.2]
      have T2 := G6.taylor c₀ c₁ h₁ h₂ h₃ hV p2 (Or.inr rfl) (u := t) h0.le p3
      have e2 : a + t + -1 * t = a := by ring
      rw [e2] at T2
      have k3 := abs_le.1 T2.2.2
      have k4 := abs_le.1 T2.2.1
      have q5 := mul_le_mul_of_nonneg_left k4.1 (by positivity : 0 ≤ t / 6)
      have q6 := mul_le_mul_of_nonneg_left k4.2 (by positivity : 0 ≤ t / 6)
      have hp : 0 ≤ V * t ^ 3 := by positivity
      rw [abs_le]
      constructor <;> nlinarith [k3.1, k3.2]) (t := h) ⟨hh.le, le_rfl⟩
  norm_num at this
  linarith

end Cell

/-- Near `x₀` the function is small of second order. -/
theorem G6.near_end {g g₁ g₂ : ℝ → ℝ} {x₀ V : ℝ} (c₀ : ContinuousOn g (Icc 0 x₀))
    (c₁ : ContinuousOn g₁ (Icc 0 x₀)) (h₁ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g₁ (g₂ x) x) (hV : ∀ x ∈ Ioo 0 x₀, |g₂ x| ≤ V)
    (e0 : g x₀ = 0) (e1 : g₁ x₀ = 0) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    |g₁ x| ≤ V * (x₀ - x) ∧ |g x| ≤ V * (x₀ - x) ^ 2 / 2 := by
  have hc : Continuous fun t : ℝ => x₀ - t := by fun_prop
  have hm : ∀ t ∈ Icc 0 x₀, x₀ - t ∈ Icc 0 x₀ := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm' : ∀ t ∈ Ioo 0 x₀, x₀ - t ∈ Ioo 0 x₀ := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hl : ∀ t : ℝ, HasDerivAt (fun t => x₀ - t) (-1) t := fun t =>
    (hasDerivAt_id t).const_sub x₀
  have A : ∀ t ∈ Icc 0 x₀, |g₁ (x₀ - t)| ≤ V * t := by
    intro t ht
    have := G6.bound_pow (E := fun t => g₁ (x₀ - t)) (E' := fun t => g₂ (x₀ - t) * -1)
      (T := x₀) (C := V) 0 (c₁.comp hc.continuousOn hm)
      (fun t ht => (h₂ _ (hm' t ht)).comp t (hl t))
      (fun t ht => by simpa using hV _ (hm' t ht)) ht
    simpa [e1] using this
  have B : ∀ t ∈ Icc 0 x₀, |g (x₀ - t)| ≤ V * t ^ 2 / 2 := by
    intro t ht
    have := G6.bound_pow (E := fun t => g (x₀ - t)) (E' := fun t => g₁ (x₀ - t) * -1)
      (T := x₀) (C := V) 1 (c₀.comp hc.continuousOn hm)
      (fun t ht => (h₁ _ (hm' t ht)).comp t (hl t))
      (fun t ht => by simpa using A _ (Ioo_subset_Icc_self ht)) ht
    norm_num [e0] at this
    exact this
  have e : x₀ - (x₀ - x) = x := by ring
  have := hm x hx
  exact ⟨by simpa [e] using A _ this, by simpa [e] using B _ this⟩

/-- S2.  Euler-Maclaurin with two kinds of end points, for `g ∈ C³(0,x₀)` that vanishes to second
order at `x₀`.  One-sided at `0` and at `x₀`: `L ↦ A_δ(L²)` has a kink at `0`. -/
theorem euler_mac {g g₁ g₂ g₃ : ℝ → ℝ} {x₀ V : ℝ} (hx : 0 < x₀) (c₀ : ContinuousOn g (Icc 0 x₀))
    (c₁ : ContinuousOn g₁ (Icc 0 x₀)) (h₁ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g₁ (g₂ x) x) (h₃ : ∀ x ∈ Ioo 0 x₀, HasDerivAt g₂ (g₃ x) x)
    (hV : ∀ x ∈ Ioo 0 x₀, |g₂ x| ≤ V ∧ |g₃ x| ≤ V) (e0 : g x₀ = 0) (e1 : g₁ x₀ = 0)
    (e2 : ∀ x ≥ x₀, g x = 0) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    |h * (∑ n ∈ Finset.range ⌈x₀ / h⌉₊, g (h * (n + 1 / 2))) -
        ((∫ x in (0 : ℝ)..x₀, g x) + h ^ 2 / 24 * g₁ 0)| ≤ (1 + x₀) * V * h ^ 3 ∧
    |h * (∑ n ∈ Finset.range ⌈x₀ / h⌉₊, g (h * (n + 1))) -
        ((∫ x in (0 : ℝ)..x₀, g x) - h / 2 * g 0 - h ^ 2 / 12 * g₁ 0)| ≤
      (1 + x₀) * V * h ^ 3 := by
  have _ := hh'
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV (x₀ / 2) ⟨by linarith, by linarith⟩).1
  have hend := fun x (hx' : x ∈ Icc 0 x₀) =>
    G6.near_end c₀ c₁ h₁ h₂ (fun x hx => (hV x hx).1) e0 e1 hx'
  obtain ⟨M, hM⟩ : ∃ M, ⌈x₀ / h⌉₊ = M + 1 :=
    ⟨⌈x₀ / h⌉₊ - 1, by have := Nat.ceil_pos.2 (div_pos hx hh); omega⟩
  have hM1 : h * M < x₀ := by
    have : (M : ℝ) < x₀ / h := Nat.lt_ceil.1 (by omega)
    rw [lt_div_iff₀ hh] at this
    linarith
  have hM2 : x₀ ≤ h * M + h := by
    have := Nat.le_ceil (x₀ / h)
    rw [hM, div_le_iff₀ hh] at this
    push_cast at this
    linarith
  rw [hM]
  have hcell : ∀ n < M, 0 ≤ h * n ∧ h * n + h ≤ x₀ := fun n hn => by
    have : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
    exact ⟨by positivity, by nlinarith⟩
  have hint : ∀ a b, 0 ≤ a → a ≤ x₀ → 0 ≤ b → b ≤ x₀ → IntervalIntegrable g volume a b := by
    intro a b h1 h2 h3 h4
    refine (c₀.mono ?_).intervalIntegrable
    exact uIcc_subset_Icc ⟨h1, h2⟩ ⟨h3, h4⟩
  have e3 : ∀ n : ℕ, h * ((n + 1 : ℕ) : ℝ) = h * n + h := fun n => by push_cast; ring
  have hsum : ∀ n ≤ M, |h * (∑ k ∈ Finset.range n, g (h * (k + 1 / 2))) -
      ((∫ x in (0 : ℝ)..h * n, g x) - h ^ 2 / 24 * (g₁ (h * n) - g₁ 0))| ≤
        n * (V * h ^ 4 / 24) ∧
      |h * (∑ k ∈ Finset.range n, g (h * (k + 1))) -
      ((∫ x in (0 : ℝ)..h * n, g x) + h / 2 * (g (h * n) - g 0) +
        h ^ 2 / 12 * (g₁ (h * n) - g₁ 0))| ≤ n * (V * h ^ 4 / 24) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨p1, p2⟩ := hcell n (by omega)
      have s1 : Icc (h * n) (h * n + h) ⊆ Icc 0 x₀ := Icc_subset_Icc p1 p2
      have s2 : Ioo (h * n) (h * n + h) ⊆ Ioo 0 x₀ := Ioo_subset_Ioo p1 p2
      have r1 := G6.cell_mid hh (c₀.mono s1) (c₁.mono s1) (fun x hx => h₁ x (s2 hx))
        (fun x hx => h₂ x (s2 hx)) (fun x hx => h₃ x (s2 hx)) fun x hx => (hV x (s2 hx)).2
      have r2 := G6.cell_trap hh (c₀.mono s1) (c₁.mono s1) (fun x hx => h₁ x (s2 hx))
        (fun x hx => h₂ x (s2 hx)) (fun x hx => h₃ x (s2 hx)) fun x hx => (hV x (s2 hx)).2
      have hadd : (∫ x in (0 : ℝ)..h * n + h, g x) =
          (∫ x in (0 : ℝ)..h * n, g x) + ∫ x in (h * n)..h * n + h, g x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ le_rfl hx.le p1 (by linarith))
          (hint _ _ p1 (by linarith) (by linarith) p2)).symm
      have f1 : h * ((n : ℝ) + 1 / 2) = h * n + h / 2 := by ring
      have f2 : h * ((n : ℝ) + 1) = h * n + h := by ring
      rw [e3, Finset.sum_range_succ, Finset.sum_range_succ, hadd, f1, f2, mul_add, mul_add]
      rw [abs_le] at i1 i2 r1 r2 ⊢
      rw [abs_le]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [i1.1, i1.2, i2.1, i2.2, r1.1, r1.2, r2.1, r2.2]
  obtain ⟨i1, i2⟩ := hsum M le_rfl
  have hM0 : 0 ≤ h * M := by positivity
  have b1 := (hend (h * M) ⟨hM0, hM1.le⟩).1
  have b2 := (hend (h * M) ⟨hM0, hM1.le⟩).2
  have hle : x₀ - h * M ≤ h := by linarith
  have hge : 0 ≤ x₀ - h * M := by linarith
  have hsq : (x₀ - h * M) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hge hle 2
  have b1' : |g₁ (h * M)| ≤ V * h := b1.trans (mul_le_mul_of_nonneg_left hle hV0)
  have b2' : |g (h * M)| ≤ V * h ^ 2 / 2 :=
    b2.trans (by linarith [mul_le_mul_of_nonneg_left hsq hV0])
  have b3 : |∫ x in (h * M)..x₀, g x| ≤ V * h ^ 2 / 2 * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := h * M) (b := x₀)
      (C := V * h ^ 2 / 2) fun x hx' => by
        rw [uIoc_of_le hM1.le] at hx'
        have h1 := (hend x ⟨hM0.trans hx'.1.le, hx'.2⟩).2
        have h2 : (x₀ - x) ^ 2 ≤ h ^ 2 :=
          pow_le_pow_left₀ (by linarith [hx'.2]) (by linarith [hx'.1]) 2
        rw [Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_left h2 hV0]
    rw [Real.norm_eq_abs, abs_of_nonneg hge] at this
    exact this.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have b4 : |g (h * M + h / 2)| ≤ V * h ^ 2 / 8 := by
    by_cases hc : h * M + h / 2 ≤ x₀
    · have h1 := (hend (h * M + h / 2) ⟨by linarith, hc⟩).2
      have h2 : (x₀ - (h * M + h / 2)) ^ 2 ≤ (h / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith [mul_le_mul_of_nonneg_left h2 hV0]
    · rw [e2 _ (not_le.1 hc).le, abs_zero]
      positivity
  have hadd : (∫ x in (0 : ℝ)..x₀, g x) =
      (∫ x in (0 : ℝ)..h * M, g x) + ∫ x in (h * M)..x₀, g x :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hx.le hM0 hM1.le)
      (hint _ _ hM0 hM1.le hx.le le_rfl)).symm
  have f1 : h * ((M : ℝ) + 1 / 2) = h * M + h / 2 := by ring
  have f2 : g (h * ((M : ℝ) + 1)) = 0 := e2 _ (by linarith)
  have hcnt : (M : ℝ) * (V * h ^ 4 / 24) ≤ x₀ * (V * h ^ 3) / 24 := by
    have := mul_le_mul_of_nonneg_right hM1.le (by positivity : 0 ≤ V * h ^ 3 / 24)
    linarith
  have hp : 0 ≤ V * h ^ 3 := by positivity
  have hp' : 0 ≤ x₀ * (V * h ^ 3) := by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd, f1, f2, mul_add, add_zero]
  rw [abs_le] at i1 i2 b1' b2' b3 b4
  have a1 := mul_le_mul_of_nonneg_left b1'.1 (by positivity : 0 ≤ h ^ 2)
  have a2 := mul_le_mul_of_nonneg_left b1'.2 (by positivity : 0 ≤ h ^ 2)
  have a3 := mul_le_mul_of_nonneg_left b2'.1 hh.le
  have a4 := mul_le_mul_of_nonneg_left b2'.2 hh.le
  have a5 := mul_le_mul_of_nonneg_left b4.1 hh.le
  have a6 := mul_le_mul_of_nonneg_left b4.2 hh.le
  have b3' : V * h ^ 2 / 2 * h = V * h ^ 3 / 2 := by ring
  rw [b3'] at b3
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [i1.1, i1.2, i2.1, i2.2, b3.1, b3.2]

end NextOrder.Fourth.Gauss

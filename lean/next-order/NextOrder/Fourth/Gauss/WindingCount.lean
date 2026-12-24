module

public import NextOrder.Fourth.Gauss.ToolsWinding
public import NextOrder.Fourth.Stub.G1
public import NextOrder.Fourth.Stub.G5

/-!
# The quantisation rule: counting zeros with the argument principle (Q2c, Q2)

The regular solution `φ` is real on the real axis.  So the integral of `φ'/φ` over the lower half of
the boundary of `[-2,X'] × [-π,π]` is minus the conjugate of the integral over the upper half, and
the number of zeros in the rectangle is `(1/π) Im ∫ φ'/φ` over the path `C_{X'}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Interval

namespace NextOrder.Fourth.Gauss

namespace G4

/-- `φ` has real coefficients. -/
theorem phi_conj (m ħ κ : ℝ) (τ : ℂ) : phi m ħ κ (conj τ) = conj (phi m ħ κ τ) := by
  simp only [phi, Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

theorem deriv_phi_conj (m ħ κ : ℝ) (τ : ℂ) :
    deriv (phi m ħ κ) (conj τ) = conj (deriv (phi m ħ κ) τ) := by
  have h : phi m ħ κ = conj ∘ phi m ħ κ ∘ conj := by
    funext z
    simp only [Function.comp_apply, phi_conj, Complex.conj_conj]
  conv_lhs => rw [h, deriv_conj_conj]
  simp

/-- A function that is not identically zero has finitely many zeros in a compact set. -/
theorem finite_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) {w : ℂ} (hw : F w ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {z | F z = 0 ∧ z ∈ K}.Finite := by
  by_contra hinf
  obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun z hz => hz.2
  have hfr : ∃ᶠ z in 𝓝[≠] x, F z = 0 := by
    rw [accPt_iff_frequently] at hx
    refine frequently_nhdsWithin_iff.2 (hx.mono fun y hy => ⟨hy.2.1, hy.1⟩)
  have hA := hF.differentiableOn.analyticOnNhd isOpen_univ
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hfr
  exact hw (this (mem_univ w))

/-- For a function with `f(conj z) = conj f(z)` the integral over the boundary of the rectangle
`[-2,X] × [-π,π]` is `S - conj S`, with the integral `S` over the upper half. -/
theorem rectInt_eq_side {f : ℂ → ℂ} (hf : ∀ z, f (conj z) = conj (f z)) {X : ℝ}
    (h1 : ContinuousOn (fun y : ℝ => f (X + y * Complex.I)) (Icc (-Real.pi) Real.pi))
    (h2 : ContinuousOn (fun y : ℝ => f (((-2 : ℝ) : ℂ) + y * Complex.I)) (Icc (-Real.pi) Real.pi)) :
    rectInt f (-2) X (-Real.pi) Real.pi = side f X - conj (side f X) := by
  have hpi := Real.pi_pos
  have vert (a : ℝ)
      (h : ContinuousOn (fun y : ℝ => f (a + y * Complex.I)) (Icc (-Real.pi) Real.pi)) :
      ∫ y : ℝ in (-Real.pi)..Real.pi, f (a + y * Complex.I) =
        conj (∫ y : ℝ in (0 : ℝ)..Real.pi, f (a + y * Complex.I)) +
          ∫ y : ℝ in (0 : ℝ)..Real.pi, f (a + y * Complex.I) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (ContinuousOn.intervalIntegrable (h.mono (by
        rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hpi.le)))
      (ContinuousOn.intervalIntegrable (h.mono (by
        rw [uIcc_of_le hpi.le]; exact Icc_subset_Icc (by linarith) le_rfl)))]
    congr 1
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      (fun y : ℝ => f (a + y * Complex.I))
    rw [neg_zero] at this
    rw [← this, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [← hf]
    congr 1
    simp
  have hor : ∫ x : ℝ in (-2 : ℝ)..X, f (x + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
      conj (∫ x : ℝ in (-2 : ℝ)..X, f (x + Real.pi * Complex.I)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [← hf]
    congr 1
    simp
  rw [rectInt, vert X h1, vert (-2) h2, hor, side]
  simp only [map_sub, map_mul, Complex.conj_I]
  ring

/-- **The argument principle for the regular solution.** -/
theorem zeros_le_side {m ħ κ : ℝ} (hm : 0 ≤ m) (hħ : 0 < ħ) {X : ℝ} (hX : 0 < X)
    (hpath : ∀ τ ∈ pathSet X, phi m ħ κ τ ≠ 0) {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (hz' : ∀ i, z i ∈ Ioo 0 X ∧ phi m ħ κ (z i) = 0) :
    (n : ℝ) ≤ (side (fun τ => deriv (phi m ħ κ) τ / phi m ħ κ τ) X).im / Real.pi := by
  have hpi := Real.pi_pos
  have hF : Differentiable ℂ (phi m ħ κ) := (phi_facts hm hħ).1 κ
  have hdF : Differentiable ℂ (deriv (phi m ħ κ)) := (hF.contDiff (n := 2)).differentiable_deriv_two
  have h0 : phi m ħ κ 0 ≠ 0 := by rw [(phi_facts hm hħ).2.1 κ]; exact one_ne_zero
  -- no zero on the boundary, also on the lower half
  have hconj (τ : ℂ) (h : conj τ ∈ pathSet X) : phi m ħ κ τ ≠ 0 := fun e => by
    refine hpath _ h ?_
    rw [phi_conj, e, map_zero]
  have hbd (τ : ℂ) (hτ : τ ∈ [[(-2 : ℝ), X]] ×ℂ [[-Real.pi, Real.pi]])
      (hτ' : τ ∉ Ioo (-2 : ℝ) X ×ℂ Ioo (-Real.pi) Real.pi) : phi m ħ κ τ ≠ 0 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hτ
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hτ
    have key : (τ.re = X ∨ τ.re = -2) ∨ (τ.im = Real.pi ∨ τ.im = -Real.pi) := by
      by_contra hc
      push Not at hc
      exact hτ' ⟨⟨lt_of_le_of_ne a1 fun e => hc.1.2 e.symm, lt_of_le_of_ne a2 hc.1.1⟩,
        lt_of_le_of_ne b1 fun e => hc.2.2 e.symm, lt_of_le_of_ne b2 hc.2.1⟩
    rcases le_total 0 τ.im with hi | hi
    · refine hpath τ ?_
      rcases key with (h | h) | (h | h)
      · exact Or.inl ⟨h, hi, b2⟩
      · exact Or.inr (Or.inr ⟨h, hi, b2⟩)
      · exact Or.inr (Or.inl ⟨h, a1, a2⟩)
      · linarith
    · refine hconj τ ?_
      have e1 : (conj τ).re = τ.re := Complex.conj_re τ
      have e2 : (conj τ).im = -τ.im := Complex.conj_im τ
      rcases key with (h | h) | (h | h)
      · exact Or.inl ⟨e1.trans h, by rw [e2]; constructor <;> linarith⟩
      · exact Or.inr (Or.inr ⟨e1.trans h, by rw [e2]; constructor <;> linarith⟩)
      · linarith
      · exact Or.inr (Or.inl ⟨by rw [e2, h, neg_neg], by rw [e1]; exact ⟨a1, a2⟩⟩)
  -- the finite set of all zeros in the rectangle
  have hK : IsCompact ([[(-2 : ℝ), X]] ×ℂ [[-Real.pi, Real.pi]]) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin := finite_zeros hF h0 hK
  obtain ⟨M, hM, hMI⟩ := winding (a := -2) (b := X) (c := -Real.pi) (e := Real.pi) (by linarith)
    (by linarith) hfin.toFinset (phi m ħ κ) hF (fun τ h h' => hfin.mem_toFinset.2 ⟨h, h'⟩)
    fun τ h => by
      have h := hfin.mem_toFinset.1 h
      refine ⟨h.1, ?_⟩
      by_contra hc
      exact hbd τ h.2 hc h.1
  -- the given zeros are among them
  have hcard : n ≤ hfin.toFinset.card := by
    have hinj : Function.Injective fun i : Fin n => ((z i : ℝ) : ℂ) := fun i j h =>
      hz.injective (Complex.ofReal_injective h)
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
      (t := hfin.toFinset) (fun i => ((z i : ℝ) : ℂ)) (fun i _ => by
        refine hfin.mem_toFinset.2 ⟨(hz' i).2, ?_⟩
        have := (hz' i).1
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact ⟨by simp; constructor <;> linarith [this.1, this.2], by simp [hpi.le]⟩)
      hinj.injOn
    simpa using this
  -- both halves
  have cont (a : ℝ) (ha : a = -2 ∨ a = X) : ContinuousOn
      (fun y : ℝ => deriv (phi m ħ κ) (a + y * Complex.I) / phi m ħ κ (a + y * Complex.I))
      (Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.div (hdF.continuous.comp (by fun_prop)).continuousOn
      (hF.continuous.comp (by fun_prop)).continuousOn fun y hy => hbd _ ?_ ?_
    · rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      refine ⟨?_, by simpa using hy⟩
      rcases ha with rfl | rfl
      · simp; linarith
      · simp; linarith
    · rintro ⟨h, _⟩
      rcases ha with rfl | rfl <;> simp at h
  have hs := rectInt_eq_side (f := fun τ => deriv (phi m ħ κ) τ / phi m ħ κ τ) (X := X)
    (fun τ => by simp only [phi_conj, deriv_phi_conj, map_div₀]) (cont X (Or.inr rfl))
    (cont (-2) (Or.inl rfl))
  rw [hs, Complex.sub_conj] at hMI
  have him := congrArg Complex.im hMI
  simp at him
  rw [le_div_iff₀ hpi]
  have : (n : ℝ) ≤ M := by exact_mod_cast hcard.trans hM
  nlinarith

end G4

/-- Q2.  **The quantisation rule** for a solution with a zero at a distant point `X`. -/
theorem quant : ∃ (K : ℕ) (s₀ : ℝ), ∀ s ≥ s₀, ∀ m ≥ 0, (m / s) ^ 2 ≤ 1 → ∀ X₀ : ℝ,
    ∃ X₁ ≥ X₀, ∀ X ≥ X₁, ∀ κ ∈ Icc (del s) 1, ∀ n : ℕ, phi m (1 / s) κ X = 0 →
    (∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo 0 X ∧ phi m (1 / s) κ (z i) = 0) →
    (n : ℝ) + 1 / 2 ≤
      s * act κ ((m / s) ^ 2) + act2 κ ((m / s) ^ 2) / s + err K s κ ((m / s) ^ 2) := by
  obtain ⟨K, s₀, H⟩ := wkb_phase
  refine ⟨K, max s₀ 1, fun s hs m hm hms X₀ => ?_⟩
  have hs1 : (0 : ℝ) < s := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hs)
  obtain ⟨X₁, hX₁, H⟩ := H s ((le_max_left _ _).trans hs) m hm hms (max X₀ 1)
  refine ⟨X₁, (le_max_left _ _).trans hX₁, fun X hX κ hκ n h0 hz => ?_⟩
  obtain ⟨X', h1, h2, h3, h4, h5⟩ := H X hX κ hκ h0
  obtain ⟨z, hzm, hz⟩ := hz
  have hX' : 0 < X' := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h1)
  have := G4.zeros_le_side hm (one_div_pos.2 hs1) hX' h3 hzm fun i => by
    refine ⟨⟨(hz i).1.1, ?_⟩, (hz i).2⟩
    by_contra hc
    exact h4 _ ⟨not_lt.1 hc, (hz i).1.2⟩ (hz i).2
  linarith

end NextOrder.Fourth.Gauss

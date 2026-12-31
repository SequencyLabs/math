import Results.Wall.Defs

/-! Bounded smooth functions, and functions of one variable that are constant outside `[0,1]`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.SS

/-- Smooth with bounded derivatives of orders one to three. -/
structure BddDer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bdd : ∀ k, 1 ≤ k → k ≤ 3 → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C

/-- Constant on `(-∞, 0]` and on `[1, ∞)`. -/
structure Flat (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  lo : ∀ t ≤ 0, φ t = φ 0
  hi : ∀ t, 1 ≤ t → φ t = φ 1

/-- `smoothTransition` is flat. -/
theorem flat_st : Flat Real.smoothTransition where
  smooth := Real.smoothTransition.contDiff
  lo t ht := by
    rw [Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]
  hi t ht := by
    rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]

/-- A function of a flat function is flat. -/
theorem Flat.comp {φ : ℝ → ℝ} (h : Flat φ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun t => g (φ t))) :
    Flat fun t => g (φ t) :=
  ⟨hg, fun t ht => by rw [h.lo t ht], fun t ht => by rw [h.hi t ht]⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of a smooth function is smooth. -/
theorem contDiff_deriv_of {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.1 h).2

/-- The derivative of a flat function vanishes outside `(0, 1)`. -/
theorem Flat.deriv_zero {φ : ℝ → ℝ} (h : Flat φ) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    deriv φ t = 0 := by
  have hc : Continuous (deriv φ) := (contDiff_deriv_of h.smooth).continuous
  have key : ∀ (s : Set ℝ) (c : ℝ), IsOpen s → (∀ x ∈ s, φ x = c) →
      closure s ⊆ {x | deriv φ x = 0} := by
    intro s c hs hsc
    refine closure_minimal (fun x hx => ?_) (isClosed_eq hc continuous_const)
    have : φ =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact hsc y hy
    simp [this.deriv_eq]
  rcases ht with ht | ht
  · have := key (Set.Iio 0) (φ 0) isOpen_Iio fun x hx => h.lo x (le_of_lt hx)
    rw [closure_Iio] at this
    exact this ht
  · have := key (Set.Ioi 1) (φ 1) isOpen_Ioi fun x hx => h.hi x (le_of_lt hx)
    rw [closure_Ioi] at this
    exact this ht

/-- The derivative of a flat function is flat. -/
theorem Flat.deriv {φ : ℝ → ℝ} (h : Flat φ) : Flat (deriv φ) := by
  refine ⟨contDiff_deriv_of h.smooth, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h.deriv_zero (Or.inl ht), h.deriv_zero (Or.inl le_rfl)]
  · rw [h.deriv_zero (Or.inr ht), h.deriv_zero (Or.inr le_rfl)]

/-- A flat function is bounded. -/
theorem Flat.bounded {φ : ℝ → ℝ} (h : Flat φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖φ t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  have h0 := hC 0 (by simp)
  refine ⟨C, (norm_nonneg _).trans h0, fun t => ?_⟩
  by_cases h1 : t ≤ 0
  · rw [h.lo t h1]; exact h0
  by_cases h2 : 1 ≤ t
  · rw [h.hi t h2]; exact hC 1 (by simp)
  exact hC t ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩

/-- The derivatives of a flat function are flat. -/
theorem Flat.iterated {φ : ℝ → ℝ} (h : Flat φ) (k : ℕ) : Flat (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The derivatives of a flat function are bounded. -/
theorem Flat.bddIter {φ : ℝ → ℝ} (h : Flat φ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ k φ t‖ ≤ C := by
  obtain ⟨C, h0, hC⟩ := (h.iterated k).bounded
  exact ⟨C, h0, fun t => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC t⟩

/-- A flat function of a function with bounded derivatives has bounded derivatives. -/
theorem Flat.comp_bdd {φ : ℝ → ℝ} (h : Flat φ) {f : X → ℝ} (hf : BddDer f) (k : ℕ) (hk : k ≤ 3) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (fun y => φ (f y)) z‖ ≤ C := by
  obtain ⟨C0, h0, hC0⟩ := h.bddIter 0
  obtain ⟨C1, h1, hC1⟩ := h.bddIter 1
  obtain ⟨C2, h2, hC2⟩ := h.bddIter 2
  obtain ⟨C3, h3, hC3⟩ := h.bddIter 3
  obtain ⟨D1, hD1⟩ := hf.bdd 1 le_rfl (by norm_num)
  obtain ⟨D2, hD2⟩ := hf.bdd 2 (by norm_num) (by norm_num)
  obtain ⟨D3, hD3⟩ := hf.bdd 3 (by norm_num) le_rfl
  set D : ℝ := 1 + |D1| + |D2| + |D3| with hD
  have hD1' : 1 ≤ D := by
    have := abs_nonneg D1; have := abs_nonneg D2; have := abs_nonneg D3; rw [hD]; linarith
  have hb : ∀ z i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f z‖ ≤ D ^ i := by
    intro z i hi1 hi2
    have hDi : D ≤ D ^ i := le_self_pow₀ hD1' (by omega)
    refine le_trans ?_ hDi
    have a1 := abs_nonneg D1
    have a2 := abs_nonneg D2
    have a3 := abs_nonneg D3
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl
    · have := (hD1 z).trans (le_abs_self D1); rw [hD]; linarith
    · have := (hD2 z).trans (le_abs_self D2); rw [hD]; linarith
    · have := (hD3 z).trans (le_abs_self D3); rw [hD]; linarith
  refine ⟨k.factorial * (C0 + C1 + C2 + C3) * D ^ k, fun z => ?_⟩
  refine norm_iteratedFDeriv_comp_le (g := φ) (f := f) (n := k) (N := ∞) h.smooth hf.smooth
    (mod_cast le_top) z (C := C0 + C1 + C2 + C3) (D := D) (fun i hi => ?_)
    (fun i hi1 hi2 => hb z i hi1 hi2)
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact (hC0 _).trans (by linarith)
  · exact (hC1 _).trans (by linarith)
  · exact (hC2 _).trans (by linarith)
  · exact (hC3 _).trans (by linarith)

/-- A flat function of a function with bounded derivatives is `SmoothBdd`. -/
theorem Flat.smoothBdd {φ : ℝ → ℝ} (h : Flat φ) {m : ℕ} {f : Pos m → ℝ} (hf : BddDer f) :
    SmoothBdd fun z => φ (f z) :=
  ⟨h.smooth.comp hf.smooth, fun k hk => h.comp_bdd hf k hk⟩

/-- Products of `SmoothBdd` functions. -/
theorem SmoothBdd.mul {m : ℕ} {f g : Pos m → ℝ} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun z => f z * g z := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  choose F hF using fun i : Fin 4 => hf.2 i (by omega)
  choose G hG using fun i : Fin 4 => hg.2 i (by omega)
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |F (Fin.ofNat 4 i)|
    * |G (Fin.ofNat 4 (k - i))|, fun z => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hf.1 hg.1 z (mod_cast le_top)).trans
    (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  have e : ∀ j ≤ 3, ((Fin.ofNat 4 j : Fin 4) : ℕ) = j := by
    intro j hj
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
    omega
  have h1 := hF (Fin.ofNat 4 i) z
  have h2 := hG (Fin.ofNat 4 (k - i)) z
  rw [e i (by omega)] at h1
  rw [e (k - i) (by omega)] at h2
  gcongr
  · exact h1.trans (le_abs_self _)
  · exact h2.trans (le_abs_self _)

/-- A smooth function on `ℝ³` that is constant outside a compact set. -/
theorem bddDer_of_compact {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (hc : HasCompactSupport fun x => g x - c) : BddDer g := by
  refine ⟨hg, fun k hk _ => ?_⟩
  have e : iteratedFDeriv ℝ k g = iteratedFDeriv ℝ k (fun x => g x - c) := by
    have e1 : g = (fun x => g x - c) + fun _ => c := by funext x; simp
    conv_lhs => rw [e1]
    funext z
    rw [iteratedFDeriv_add_apply ((hg.sub contDiff_const).contDiffAt.of_le (mod_cast le_top))
      contDiffAt_const, iteratedFDeriv_const_of_ne (by omega)]
    simp
  rw [e]
  have h1 := (hc.iteratedFDeriv (𝕜 := ℝ) k)
  exact h1.exists_bound_of_continuous
    ((hg.sub contDiff_const).continuous_iteratedFDeriv (mod_cast le_top))

/-- Bounded derivatives survive composition with a linear map. -/
theorem BddDer.comp_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → ℝ}
    (h : BddDer g) (L : Y →L[ℝ] X) : BddDer fun y => g (L y) := by
  refine ⟨h.smooth.comp L.contDiff, fun k h1 h3 => ?_⟩
  obtain ⟨C, hC⟩ := h.bdd k h1 h3
  refine ⟨|C| * ‖L‖ ^ k, fun z => ?_⟩
  have e := L.iteratedFDeriv_comp_right (f := g) h.smooth z (i := k) (mod_cast le_top)
  rw [show (fun y => g (L y)) = g ∘ L from rfl, e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self _)) (by positivity)

/-- Sums keep bounded derivatives. -/
theorem BddDer.sum {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (h : ∀ i ∈ s, BddDer (g i)) :
    BddDer fun y => ∑ i ∈ s, g i y := by
  have hs : ∀ i ∈ s, ContDiff ℝ ∞ (g i) := fun i hi => (h i hi).smooth
  refine ⟨ContDiff.sum hs, fun k h1 h3 => ?_⟩
  have hb : ∀ i : s, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C :=
    fun i => (h i i.2).bdd k h1 h3
  choose C hC using hb
  refine ⟨∑ i : s, C i, fun z => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i hi => (hs i hi).contDiffAt.of_le (mod_cast le_top),
    ← Finset.sum_coe_sort s]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i z)

/-- `c₀ - c₁ g` keeps bounded derivatives. -/
theorem BddDer.const_sub_mul {g : X → ℝ} (h : BddDer g) (c₀ c₁ : ℝ) :
    BddDer fun y => c₀ - c₁ * g y := by
  refine ⟨contDiff_const.sub (contDiff_const.mul h.smooth), fun k h1 h3 => ?_⟩
  obtain ⟨C, hC⟩ := h.bdd k h1 h3
  refine ⟨|c₁| * |C|, fun z => ?_⟩
  have e : (fun y => c₀ - c₁ * g y) = (fun _ => c₀) + fun y => (-c₁) • g y := by
    funext y
    simp [sub_eq_add_neg]
  have hg : ContDiffAt ℝ k g z := h.smooth.contDiffAt.of_le (mod_cast le_top)
  have hg' : ContDiffAt ℝ k (fun y => (-c₁) • g y) z := hg.const_smul _
  rw [e, iteratedFDeriv_add_apply contDiffAt_const hg', iteratedFDeriv_const_of_ne (by omega),
    iteratedFDeriv_const_smul_apply' hg]
  simp only [Pi.zero_apply, zero_add, norm_smul, norm_neg, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC z).trans (le_abs_self _)) (abs_nonneg _)

/-- A nonnegative function with `|f''| ≤ M` has `f'(0)² ≤ 2 M f(0)`. -/
theorem sq_deriv_le {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : ∀ t, HasDerivAt f' (f'' t) t) (h3 : ∀ t, f'' t ≤ M) (h0 : ∀ t, 0 ≤ f t) :
    f' 0 ^ 2 ≤ 2 * M * f 0 := by
  set h : ℝ → ℝ := fun t => f 0 + f' 0 * t + M / 2 * t ^ 2 - f t with hh
  set h' : ℝ → ℝ := fun t => f' 0 + M * t - f' t with hh'
  have d1 : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have a := (((hasDerivAt_id t).const_mul (f' 0)).const_add (f 0)).add
      (((hasDerivAt_id t).pow 2).const_mul (M / 2))
    refine (a.sub (h1 t)).congr_deriv ?_
    simp only [hh', id_eq]
    push_cast
    ring
  have d2 : ∀ t, HasDerivAt h' (M - f'' t) t := by
    intro t
    have a := ((hasDerivAt_id t).const_mul M).const_add (f' 0)
    refine (a.sub (h2 t)).congr_deriv ?_
    ring
  have mono : Monotone h' :=
    monotone_of_hasDerivAt_nonneg d2 fun t => sub_nonneg.2 (h3 t)
  have h'0 : h' 0 = 0 := by simp [hh']
  have key : ∀ t, 0 ≤ h t := by
    intro t
    have h00 : h 0 = 0 := by simp [hh]
    have hc : Continuous h := continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt
    rcases le_total 0 t with ht | ht
    · have m : MonotoneOn h (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
          (fun s _ => (d1 s).hasDerivWithinAt) fun s hs => ?_
        rw [interior_Ici] at hs
        rw [← h'0]
        exact mono (le_of_lt hs)
      have := m Set.self_mem_Ici ht ht
      rwa [h00] at this
    · have m : AntitoneOn h (Set.Iic 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
          (fun s _ => (d1 s).hasDerivWithinAt) fun s hs => ?_
        rw [interior_Iic] at hs
        rw [← h'0]
        exact mono (le_of_lt hs)
      have := m ht Set.self_mem_Iic ht
      rwa [h00] at this
  have k := (key (-(f' 0) / M)).trans (show h (-(f' 0) / M) ≤ f 0 - f' 0 ^ 2 / (2 * M) by
    have e : h (-(f' 0) / M) = f 0 - f' 0 ^ 2 / (2 * M) - f (-(f' 0) / M) := by
      simp only [hh]
      field_simp
      ring
    rw [e]
    linarith [h0 (-(f' 0) / M)])
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 (sub_nonneg.1 k)
  linarith

end Results.Wall.SS

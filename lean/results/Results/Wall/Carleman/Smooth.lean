import Results.Wall.Defs

/-! Closure properties of `SmoothBdd` and a smooth lower floor (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {m : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth function of a smooth map with bounded derivatives is again such a map. -/
theorem sb_comp [ProperSpace E] {g : E → F} (hg : ContDiff ℝ ∞ g) {f : Pos m → E}
    (hf : SmoothBdd f) : SmoothBdd fun z => g (f z) := by
  refine ⟨hg.comp hf.1, fun k hk => ?_⟩
  obtain ⟨C0, h0⟩ := hf.2 0 (by omega)
  obtain ⟨C1, h1⟩ := hf.2 1 (by omega)
  obtain ⟨C2, h2⟩ := hf.2 2 (by omega)
  obtain ⟨C3, h3⟩ := hf.2 3 (by omega)
  set D : ℝ := 1 + |C1| + |C2| + |C3| with hD
  have hD1 : 1 ≤ D := by
    have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3; linarith
  have hfi : ∀ z, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f z‖ ≤ D ^ i := by
    intro z i hi hi3
    have hb : ‖iteratedFDeriv ℝ i f z‖ ≤ D := by
      have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3
      interval_cases i
      · exact (h1 z).trans ((le_abs_self _).trans (by linarith))
      · exact (h2 z).trans ((le_abs_self _).trans (by linarith))
      · exact (h3 z).trans ((le_abs_self _).trans (by linarith))
    exact hb.trans (le_self_pow₀ hD1 (by omega))
  have hK : IsCompact (Metric.closedBall (0 : E) C0) := isCompact_closedBall _ _
  have hbd : ∀ i : ℕ, ∃ B : ℝ, ∀ y ∈ Metric.closedBall (0 : E) C0,
      ‖iteratedFDeriv ℝ i g y‖ ≤ B := fun i =>
    hK.exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hbd
  set C : ℝ := |B 0| + |B 1| + |B 2| + |B 3| with hC
  refine ⟨(Nat.factorial k) * C * D ^ k, fun z => ?_⟩
  have hfz : f z ∈ Metric.closedBall (0 : E) C0 := by
    have := h0 z
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  refine norm_iteratedFDeriv_comp_le hg hf.1 (by exact_mod_cast le_top) z (fun i hi => ?_)
    (fun i hi hik => hfi z i hi (hik.trans hk))
  refine (hB i _ hfz).trans ((le_abs_self _).trans ?_)
  have := abs_nonneg (B 0); have := abs_nonneg (B 1); have := abs_nonneg (B 2)
  have := abs_nonneg (B 3)
  have : i ≤ 3 := hi.trans hk
  interval_cases i <;> linarith

/-- A compactly supported smooth function of a linear map. -/
theorem sb_clm {g : E → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (L : Pos m →L[ℝ] E) : SmoothBdd fun z => g (L z) := by
  refine ⟨hg.comp L.contDiff, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := (hg.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
    ).bounded_above_of_compact_support (hc.iteratedFDeriv k)
  refine ⟨C * ‖L‖ ^ k, fun z => ?_⟩
  have e : (fun z => g (L z)) = g ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- A constant. -/
theorem sb_const (c : E) : SmoothBdd fun _ : Pos m => c := by
  refine ⟨contDiff_const, fun k _ => ⟨‖c‖, fun z => ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hk]; simp

/-- Pairs. -/
theorem sb_pair {f : Pos m → E} {g : Pos m → F} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun z => (f z, g z) := by
  refine ⟨hf.1.prodMk hg.1, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk
  obtain ⟨D, hD⟩ := hg.2 k hk
  refine ⟨max C D, fun z => ?_⟩
  rw [iteratedFDeriv_prodMk hf.1.contDiffAt hg.1.contDiffAt (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hC z) (hD z)

/-- Products. -/
theorem sb_mul {f g : Pos m → ℝ} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun z => f z * g z :=
  sb_comp (g := fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.mul contDiff_snd) (sb_pair hf hg)

/-- Sums. -/
theorem sb_add [ProperSpace E] {f g : Pos m → E} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun z => f z + g z :=
  sb_comp (g := fun p : E × E => p.1 + p.2) (contDiff_fst.add contDiff_snd) (sb_pair hf hg)

/-- Scalar times vector. -/
theorem sb_smul [ProperSpace E] {f : Pos m → ℝ} {g : Pos m → E} (hf : SmoothBdd f)
    (hg : SmoothBdd g) : SmoothBdd fun z => f z • g z :=
  sb_comp (g := fun p : ℝ × E => p.1 • p.2) (contDiff_fst.smul contDiff_snd) (sb_pair hf hg)

/-- Finite sums. -/
theorem sb_sum [ProperSpace E] {ι : Type} (s : Finset ι) {f : ι → Pos m → E}
    (hf : ∀ i ∈ s, SmoothBdd (f i)) : SmoothBdd fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sb_const (m := m) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact sb_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A vector field with smooth bounded components. -/
theorem sb_pi {n : ℕ} {f : Fin n → Pos m → E3} (hf : ∀ i, SmoothBdd (f i)) :
    SmoothBdd fun z => fun i => f i z := by
  have e : (fun z => fun i => f i z)
      = fun z => ∑ i, ContinuousLinearMap.single ℝ (fun _ : Fin n => E3) i (f i z) := by
    funext z
    exact (Finset.univ_sum_single fun i => f i z).symm
  rw [e]
  exact sb_sum _ fun i _ =>
    sb_comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => E3) i).contDiff (hf i)

/-- The bound of the function itself. -/
theorem sb_bound {f : Pos m → E} (hf : SmoothBdd f) : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.2 0 (by omega)
  exact ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero] using h z⟩

/-- The bound of the derivative. -/
theorem sb_fderiv {f : Pos m → E} (hf : SmoothBdd f) : ∃ C : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.2 1 (by omega)
  exact ⟨C, fun z => by simpa [norm_iteratedFDeriv_one] using h z⟩

/-! ### A smooth floor -/

/-- A smooth function that is at least `c/2` and equals `t` for `t ≥ c`. -/
def fl (c t : ℝ) : ℝ := c / 2 + (t - c / 2) * Real.smoothTransition ((t - c / 2) / (c / 2))

/-- The smooth floor is smooth. -/
theorem fl_contDiff (c : ℝ) : ContDiff ℝ ∞ (fl c) := by
  refine contDiff_const.add ((contDiff_id.sub contDiff_const).mul ?_)
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The smooth floor is the identity above the threshold. -/
theorem fl_eq {c t : ℝ} (hc : 0 < c) (h : c ≤ t) : fl c t = t := by
  rw [fl, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith)]; linarith

/-- The smooth floor is positive. -/
theorem fl_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < fl c t := by
  unfold fl
  rcases le_total (t - c / 2) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by linarith))]
    linarith
  · have := Real.smoothTransition.nonneg ((t - c / 2) / (c / 2))
    have := mul_nonneg h this
    linarith

end Results.Wall.Carl

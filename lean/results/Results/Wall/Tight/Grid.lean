import Results.Wall.Slices

/-! The open cubes of side `s` that meet the window. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3)

noncomputable section

namespace Results.Wall.TightAux

/-- The corner `s k`. -/
def corner (s : ℝ) (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun a => s * (k a : ℝ)

/-- Membership in the cube with corner `s k`. -/
theorem mem_cell_corner {s : ℝ} {k : Fin 3 → ℤ} {y : E3} :
    y ∈ cell s (corner s k) ↔ ∀ a, s * (k a : ℝ) < y a ∧ y a < s * (k a : ℝ) + s :=
  Iff.rfl

/-- Cubes with different corners are disjoint. -/
theorem corner_eq_of_mem {s : ℝ} (hs : 0 < s) {k l : Fin 3 → ℤ} {y : E3}
    (hk : y ∈ cell s (corner s k)) (hl : y ∈ cell s (corner s l)) : k = l := by
  funext a
  have h : ∀ k l : Fin 3 → ℤ, y ∈ cell s (corner s k) → y ∈ cell s (corner s l) →
      k a < l a + 1 := by
    intro k l hk hl
    have h1 := (mem_cell_corner.1 hk a).1
    have h2 := (mem_cell_corner.1 hl a).2
    have h3 : s * (k a : ℝ) < s * ((l a : ℝ) + 1) := by
      rw [mul_add, mul_one]
      exact h1.trans h2
    exact_mod_cast lt_of_mul_lt_mul_left h3 hs.le
  have h1 := h k l hk hl
  have h2 := h l k hl hk
  omega

/-- Almost every point has no coordinate in `s ℤ`. -/
theorem ae_coord_ne (s : ℝ) : ∀ᵐ x : E3, ∀ (a : Fin 3) (j : ℤ), x a ≠ s * (j : ℝ) := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ f : Fin 3 → ℝ, f a ≠ s * (j : ℝ) :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) a _
  have hq : QuasiMeasurePreserving (fun (x : E3) (b : Fin 3) => x b) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving
  exact hq.ae (p := fun f : Fin 3 → ℝ => f a ≠ s * (j : ℝ)) h

/-- Finitely many disjoint cubes of side `s ≤ ρ/2` cover the window up to a null set, lie in the
ball of radius `5ρ`, and each meets the window in a set of positive measure. -/
theorem exists_grid {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hsρ : s ≤ ρ / 2) :
    ∃ (N : ℕ) (q : Fin N → E3),
      (∀ k, cell s (q k) ⊆ Metric.ball 0 (5 * ρ)) ∧
      (∀ k, 0 < volume.real (Metric.ball (0 : E3) (4 * ρ) ∩ cell s (q k))) ∧
      Pairwise (Function.onFun Disjoint fun k => cell s (q k)) ∧
      ∀ᵐ x : E3, x ∈ Metric.ball (0 : E3) (4 * ρ) → ∃ k, x ∈ cell s (q k) := by
  classical
  set M : ℤ := ⌈4 * ρ / s⌉ + 1 with hM
  set K : Finset (Fin 3 → ℤ) := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-M) M).filter
    fun k => (Metric.ball (0 : E3) (4 * ρ) ∩ cell s (corner s k)).Nonempty with hK
  have hne : ∀ k ∈ K, (Metric.ball (0 : E3) (4 * ρ) ∩ cell s (corner s k)).Nonempty :=
    fun k hk => (Finset.mem_filter.1 hk).2
  refine ⟨K.card, fun i => corner s (K.equivFin.symm i).1, fun i => ?_, fun i => ?_,
    fun i j hij => ?_, ?_⟩
  · obtain ⟨x, hx, hxc⟩ := hne _ (K.equivFin.symm i).2
    intro y hy
    have h1 := SlicesAux.norm_sq_sub_le_of_mem hy hxc
    have h2 : ‖y - x‖ < ρ := by
      have h3 : ‖y - x‖ ^ 2 < ρ ^ 2 := by
        have h4 : s ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ hs.le hsρ 2
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hρ.le h3
    rw [mem_ball_zero_iff] at hx ⊢
    have h5 := norm_le_norm_sub_add y x
    linarith
  · have ho : IsOpen (Metric.ball (0 : E3) (4 * ρ) ∩ cell s (corner s (K.equivFin.symm i).1)) :=
      Metric.isOpen_ball.inter (SlicesAux.isOpen_cell _ _)
    refine ENNReal.toReal_pos (ho.measure_pos volume (hne _ (K.equivFin.symm i).2)).ne' ?_
    exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top).ne
  · refine Set.disjoint_left.2 fun y h1 h2 => hij ?_
    exact K.equivFin.symm.injective (Subtype.ext (corner_eq_of_mem hs h1 h2))
  · filter_upwards [ae_coord_ne s] with x hx hxJ
    set k : Fin 3 → ℤ := fun a => ⌊x a / s⌋ with hk
    have hc : x ∈ cell s (corner s k) := by
      refine mem_cell_corner.2 fun a => ?_
      have h1 : (k a : ℝ) ≤ x a / s := Int.floor_le _
      have h2 : x a / s < (k a : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hs, mul_comm] at h1
      rw [div_lt_iff₀ hs, add_mul, one_mul, mul_comm] at h2
      exact ⟨lt_of_le_of_ne h1 (hx a (k a)).symm, h2⟩
    have hkK : k ∈ K := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 ?_,
        ⟨x, hxJ, hc⟩⟩
      have h1 : |x a| ≤ 4 * ρ := by
        rw [mem_ball_zero_iff] at hxJ
        exact (PiLp.norm_apply_le x a).trans hxJ.le
      have h2 : |x a / s| ≤ 4 * ρ / s := by
        rw [abs_div, abs_of_pos hs]
        exact div_le_div_of_nonneg_right h1 hs.le
      obtain ⟨h3, h4⟩ := abs_le.1 (h2.trans (Int.le_ceil _))
      have h5 : -⌈4 * ρ / s⌉ ≤ k a := Int.le_floor.2 (by exact_mod_cast h3)
      have h6 : k a ≤ ⌈4 * ρ / s⌉ := by
        have := Int.floor_le_floor h4
        rwa [Int.floor_intCast] at this
      omega
    refine ⟨K.equivFin ⟨k, hkK⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hc

end Results.Wall.TightAux

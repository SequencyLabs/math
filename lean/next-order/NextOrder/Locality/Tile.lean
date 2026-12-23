module

public import NextOrder.Locality.Defs

/-!
# Tilings: unfolding of integrals, the lattice `Λℤ^d` and its cell
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Tile

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

theorem IsTiling.countable (h : IsTiling v Q) : Countable A := by
  have h1 : (⋃ n : ℕ, {a : A | ‖v a‖ ≤ n}) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖v a‖
    exact mem_iUnion.2 ⟨n, hn⟩
  exact countable_univ_iff.1 (h1 ▸ countable_iUnion fun n => (h.finite n).countable)

/-- Unfolding: `∫ f = ∑_a ∫_Q f(x + v a)`; no measurability of `f` is needed. -/
theorem IsTiling.lintegral_eq (h : IsTiling v Q) (f : Pos d → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' a, ∫⁻ x in Q, f (x + v a) := by
  have := h.countable
  have hm : ∀ a, MeasurableSet ((fun x => x + v a) ⁻¹' Q) := fun a =>
    (measurable_add_const (v a)) h.measurableSet
  have hU : (⋃ a, (fun x => x + v a) ⁻¹' Q) = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha, -⟩ := h.existsUnique x
    exact mem_iUnion.2 ⟨a, ha⟩
  have hD : Pairwise (Function.onFun Disjoint fun a => (fun x => x + v a) ⁻¹' Q) :=
    fun a b hab => Set.disjoint_left.2 fun x hx hy => hab ((h.existsUnique x).unique hx hy)
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hD, ← (Equiv.neg A).tsum_eq]
  refine tsum_congr fun a => ?_
  have h2 := (measurePreserving_add_right (volume : Measure (Pos d))
    (-v a)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (-v a))
      (fun x => f (x + v a)) Q
  simp only [neg_add_cancel_right, Equiv.neg_apply, map_neg] at h2 ⊢
  exact h2

/-- Integrals of periodic functions do not depend on the choice of the cell. -/
theorem IsTiling.setLIntegral_eq (h : IsTiling v Q) {Q' : Set (Pos d)} (h' : IsTiling v Q')
    {f : Pos d → ℝ≥0∞} (hf : ∀ a, ∀ᵐ x, f (x + v a) = f x) :
    ∫⁻ x in Q, f x = ∫⁻ x in Q', f x := by
  have := h.countable
  classical
  rw [← lintegral_indicator h.measurableSet, h'.lintegral_eq]
  have e : ∀ a, ∫⁻ x in Q', Q.indicator f (x + v a) =
      ∫⁻ x in Q' ∩ (fun x => x + v a) ⁻¹' Q, f x := fun a => by
    rw [Set.inter_comm, ← setLIntegral_indicator (measurable_add_const (v a) h.measurableSet)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hf a] with x hx
    by_cases hxQ : x + v a ∈ Q
    · rw [Set.indicator_of_mem hxQ, Set.indicator_of_mem (by exact hxQ), hx]
    · rw [Set.indicator_of_notMem hxQ, Set.indicator_of_notMem (by exact hxQ)]
  simp_rw [e]
  rw [← lintegral_iUnion (fun a => h'.measurableSet.inter
    (measurable_add_const (v a) h.measurableSet)) fun a b hab => Set.disjoint_left.2
      fun x hx hy => hab ((h.existsUnique x).unique hx.2 hy.2), ← Set.inter_iUnion]
  have hU : (⋃ a, (fun x => x + v a) ⁻¹' Q) = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha, -⟩ := h.existsUnique x
    exact mem_iUnion.2 ⟨a, ha⟩
  rw [hU, Set.inter_univ]

/-- The lattice of the whole space: one translation, and the cell is everything. -/
theorem isTiling_univ : IsTiling (0 : PUnit →+ Pos d) univ :=
  ⟨.univ, fun x => ⟨0, by simp, fun y _ => Subsingleton.elim _ _⟩, fun r => Set.toFinite _⟩

theorem measurableSet_cell (Λ : ℝ) : MeasurableSet (cell d Λ) := by
  have : cell d Λ = ⋂ i, (fun x : Pos d => x i) ⁻¹' Ico (-Λ / 2) (Λ / 2) := by
    ext x; simp [cell]
  rw [this]
  exact .iInter fun i => (by fun_prop : Measurable fun x : Pos d => x i) measurableSet_Ico

theorem isTiling_latt {Λ : ℝ} (hΛ : 0 < Λ) : IsTiling (latt (d := d) Λ) (cell d Λ) := by
  refine ⟨measurableSet_cell Λ, fun x => ?_, fun r => ?_⟩
  · refine ⟨fun i => -⌊x i / Λ + 1 / 2⌋, fun i => ?_, fun b hb => ?_⟩
    · have h1 := Int.floor_le (x i / Λ + 1 / 2)
      have h2 := Int.lt_floor_add_one (x i / Λ + 1 / 2)
      have e : x i = x i / Λ * Λ := by field_simp
      simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply, Int.cast_neg]
      constructor <;> nlinarith
    · funext i
      have h1 := hb i
      simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply, mem_Ico] at h1
      have e : x i = x i / Λ * Λ := by field_simp
      have : ⌊x i / Λ + 1 / 2⌋ = -b i := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> nlinarith [h1.1, h1.2]
      omega
  · have hsub : {a : Fin d → ℤ | ‖latt (d := d) Λ a‖ ≤ r} ⊆
        Set.pi univ fun _ => Icc (-⌈r / Λ⌉) ⌈r / Λ⌉ := fun a ha i _ => by
      have h1 : |Λ * (a i : ℝ)| ≤ r := (PiLp.norm_apply_le (latt (d := d) Λ a) i).trans ha
      rw [abs_mul, abs_of_pos hΛ] at h1
      have h2 : |(a i : ℝ)| ≤ r / Λ := by rw [le_div_iff₀ hΛ]; linarith
      have h3 := abs_le.1 (h2.trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub

/-- The lattice points have distance at least `Λ`. -/
theorem le_norm_latt {Λ : ℝ} (hΛ : 0 < Λ) {a : Fin d → ℤ} (ha : a ≠ 0) :
    Λ ≤ ‖latt (d := d) Λ a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  refine le_trans ?_ (PiLp.norm_apply_le (latt (d := d) Λ a) i)
  change Λ ≤ |Λ * (a i : ℝ)|
  rw [abs_mul, abs_of_pos hΛ]
  have : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  nlinarith

theorem ball_subset_cell {Λ R : ℝ} (h : 4 * R ≤ Λ) :
    Metric.ball (0 : Pos d) (2 * R) ⊆ cell d Λ := by
  intro x hx i
  have h1 := abs_lt.1 ((PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.1 hx))
  constructor <;> linarith [h1.1, h1.2]

end Tile

end NextOrder.Loc

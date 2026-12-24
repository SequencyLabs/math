/-
States without vanishing occupation numbers.
-/
module

public import Determinant.Round
public import Determinant.Slack.Energy

/-!
# Dropping the components with occupation number zero

The components of a state with `lam i = 0` vanish almost everywhere.  `exists_pos_state` removes
them: the new state has positive occupation numbers, the same energy, and the same slack.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant.RoundStep

variable {d n m : ℕ} {ρ : Rd d → ℝ} {W : Rd d → Vec n} {lam : Fin n → ℝ}

/-- A sum over the indices with `0 < lam i`. -/
theorem sum_comp_pos {β : Type*} [AddCommMonoid β] (e : Fin m ≃ {i // 0 < lam i}) {f : Fin n → β}
    (h0 : ∀ i, ¬ 0 < lam i → f i = 0) : ∑ k, f (e k) = ∑ i, f i := by
  classical
  rw [Equiv.sum_comp e fun i => f i,
    ← Finset.sum_subtype (Finset.univ.filter fun i => 0 < lam i) (by simp) f]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i ?_
  simpa using hi

/-- A measurable field of length `√ρ` is in `L²` if `√ρ` is. -/
theorem memLp_of_isState (hs : MemLp (fun x => √(ρ x)) 2 volume) (h : IsState ρ W lam) :
    MemLp W 2 volume :=
  MemLp.mono hs h.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [h.norm_eq x]; exact le_abs_self _)

/-- Components with occupation number zero vanish almost everywhere. -/
theorem ae_component_eq_zero (hs : MemLp (fun x => √(ρ x)) 2 volume) (h : IsState ρ W lam) :
    ∀ᵐ x, ∀ i, ¬ 0 < lam i → W x i = 0 := by
  rw [ae_all_iff]
  intro i
  by_cases hi : 0 < lam i
  · exact .of_forall fun x h1 => absurd hi h1
  have h0 : lam i = 0 := le_antisymm (not_lt.1 hi) (h.nonneg i)
  have h1 := h.gram i i
  rw [ite_eq_left rfl, h0] at h1
  have hW := memLp_component (memLp_of_isState hs h) i
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (W x i))
    (hW.integrable_mul hW)).1 h1
  filter_upwards [h2] with x hx _
  exact mul_self_eq_zero.1 hx

/-- **Removal of the components with occupation number zero.** -/
theorem exists_pos_state (hρm : Measurable ρ) (hs : MemLp (fun x => √(ρ x)) 2 volume)
    (h : IsState ρ W lam) (hf : 1 ≤ frac lam) :
    ∃ (m : ℕ) (Y : Rd d → Vec m) (mu : Fin m → ℝ), IsState ρ Y mu ∧ (∀ i, 0 < mu i) ∧
      frac mu = frac lam ∧ energy Y = energy W ∧ energy (slack mu Y) = energy (slack lam W) ∧
      ∀ᵐ x, ‖slack mu Y x‖ = ‖slack lam W x‖ := by
  classical
  set e := (Fintype.equivFin {i // 0 < lam i}).symm with he
  set m := Fintype.card {i // 0 < lam i} with hm
  have hz (i : Fin n) (hi : ¬ 0 < lam i) : lam i = 0 := le_antisymm (not_lt.1 hi) (h.nonneg i)
  obtain ⟨k₀⟩ : Nonempty (Fin m) := by
    by_contra hne
    have h1 (i : Fin n) : lam i = 0 := hz i fun hi => hne ⟨e.symm ⟨i, hi⟩⟩
    have h2 : frac lam = 0 := by simp [frac, h1]
    linarith
  have hW := memLp_of_isState hs h
  have hc (i : Fin n) : Measurable fun x => W x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h.measurable
  set good : Set (Rd d) := {x | ∀ i, ¬ 0 < lam i → W x i = 0} with hgood
  have hgm : MeasurableSet good := by
    have h1 : good = ⋂ i, {x | ¬ 0 < lam i → W x i = 0} := by ext x; simp [hgood]
    rw [h1]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : 0 < lam i
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_imp_iff]
      exact hc i (measurableSet_singleton 0)
  have hae : ∀ᵐ x, x ∈ good := ae_component_eq_zero hs h
  set Y : Rd d → Vec m := fun x => if x ∈ good then WithLp.toLp 2 fun k => W x (e k)
    else √(ρ x) • EuclideanSpace.single k₀ 1 with hY
  have hYg {x : Rd d} (hx : x ∈ good) (k : Fin m) : Y x k = W x (e k) := by simp [hY, hx]
  have hYm : Measurable Y := by
    refine Measurable.ite hgm ?_ (hρm.sqrt.smul_const _)
    exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.2 fun k => hc _)
  have hinj (i j : Fin m) : ((e i : Fin n) = e j) ↔ i = j := by
    rw [Subtype.coe_inj, e.apply_eq_iff_eq]
  have hYn (x : Rd d) : ‖Y x‖ = √(ρ x) := by
    by_cases hx : x ∈ good
    · rw [← h.norm_eq x, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp_rw [hYg hx]
      exact sum_comp_pos e (f := fun i => W x i ^ 2) fun i hi => by simp [hx i hi]
    · simp [hY, hx, norm_smul]
  have hmu : IsState ρ Y fun k => lam (e k) := by
    refine ⟨hYm, hYn, fun i j => ?_, fun i => h.nonneg _, fun i => h.le_one _⟩
    have h1 : ∫ x, Y x i * Y x j = ∫ x, W x (e i) * W x (e j) :=
      integral_congr_ae (hae.mono fun x hx => by simp only [hYg hx])
    rw [h1, h.gram]
    simp only [hinj]
  have hYL := memLp_of_isState hs hmu
  have hen (a : Fin n → ℝ) : energy (scale (fun k => a (e k)) Y) = energy (scale a W) := by
    rw [energy_scale hYL, energy_scale hW]
    have h1 (k : Fin m) : (dirichlet fun x => Y x k) = dirichlet fun x => W x (e k) := by
      rw [dirichlet_eq (memLp_component hYL k), dirichlet_eq (memLp_component hW _)]
      exact Kinetic.dirichlet_congr (hae.mono fun x hx => hYg hx k)
    simp_rw [h1]
    refine sum_comp_pos e (f := fun i => ENNReal.ofReal (a i ^ 2) * dirichlet fun x => W x i)
      fun i hi => ?_
    have h2 : (dirichlet fun x => W x i) = 0 := by
      rw [dirichlet_eq (memLp_component hW i),
        Kinetic.dirichlet_congr (f' := fun _ => (0 : ℝ)) (hae.mono fun x hx => hx i hi)]
      exact Kinetic.dirichlet_zero
    rw [h2, mul_zero]
  have hone {l : ℕ} (V : Rd d → Vec l) : scale (fun _ => 1) V = V := by
    funext x
    ext i
    rw [scale_apply, one_mul]
  refine ⟨m, Y, fun k => lam (e k), hmu, fun k => (e k).2, ?_, ?_, ?_, ?_⟩
  · exact sum_comp_pos e (f := fun i => lam i * (1 - lam i)) fun i hi => by simp [hz i hi]
  · have h1 := hen fun _ => 1
    rwa [hone, hone] at h1
  · rw [slack_eq_scale, slack_eq_scale]
    exact hen fun i => √(1 - lam i)
  · filter_upwards [hae] with x hx
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), slack_eq_scale, slack_eq_scale,
      norm_scale_sq, norm_scale_sq]
    simp_rw [hYg hx]
    exact sum_comp_pos e (f := fun i => √(1 - lam i) ^ 2 * W x i ^ 2) fun i hi => by
      simp [hx i hi]

/-- The occupation numbers of a state add up to the mass of the density. -/
theorem sum_lam_eq (h0 : ∀ x, 0 ≤ ρ x) (hs : MemLp (fun x => √(ρ x)) 2 volume)
    (h : IsState ρ W lam) : ∑ i, lam i = ∫ x, ρ x := by
  have hW := memLp_of_isState hs h
  have h1 (i : Fin n) : lam i = ∫ x, W x i * W x i := by rw [h.gram i i, ite_eq_left rfl]
  simp_rw [h1]
  have h3 (i : Fin n) : Integrable fun x => W x i * W x i :=
    (memLp_component hW i).integrable_mul (memLp_component hW i)
  rw [← integral_finsetSum _ fun i _ => h3 i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 := EuclideanSpace.real_norm_sq_eq (W x)
  rw [h.norm_eq x, Real.sq_sqrt (h0 x)] at h2
  simp only
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

end Determinant.RoundStep

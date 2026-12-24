/-
The pair of two vector fields as one field, and multiples of a field.
-/
module

public import Determinant.Energy.Basic

/-!
# The pair field

`joinV a b ∈ ℝ^(n+m)` has the components of `a ∈ ℝⁿ` and of `b ∈ ℝᵐ`; `joinF U V x` is the vector
`joinV (U x) (V x)`.  Squares of lengths, inner products, squared differences and energies add up.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

variable {d n m : ℕ}

/-! ## Pairs of vectors -/

/-- The vector `(a, b) ∈ ℝ^(n+m)`. -/
def joinV (a : Vec n) (b : Vec m) : Vec (n + m) := WithLp.toLp 2 (Fin.append a.ofLp b.ofLp)

/-- The first components of `joinV a b`. -/
@[simp] theorem joinV_castAdd (a : Vec n) (b : Vec m) (i : Fin n) :
    joinV a b (Fin.castAdd m i) = a i := Fin.append_left _ _ i

/-- The last components of `joinV a b`. -/
@[simp] theorem joinV_natAdd (a : Vec n) (b : Vec m) (j : Fin m) :
    joinV a b (Fin.natAdd n j) = b j := Fin.append_right _ _ j

/-- Two vectors of `ℝ^(n+m)` are equal if the first and the last components are equal. -/
theorem ext_joinV {v w : Vec (n + m)} (h1 : ∀ i, v (Fin.castAdd m i) = w (Fin.castAdd m i))
    (h2 : ∀ j, v (Fin.natAdd n j) = w (Fin.natAdd n j)) : v = w := by
  ext k
  exact Fin.addCases h1 h2 k

/-- Every vector of `ℝ^(n+m)` is a pair. -/
theorem exists_eq_joinV (w : Vec (n + m)) : ∃ (a : Vec n) (b : Vec m), w = joinV a b :=
  ⟨WithLp.toLp 2 fun i => w (Fin.castAdd m i), WithLp.toLp 2 fun j => w (Fin.natAdd n j),
    ext_joinV (fun i => by simp) fun j => by simp⟩

/-- Sums of pairs. -/
theorem joinV_add (a a' : Vec n) (b b' : Vec m) :
    joinV (a + a') (b + b') = joinV a b + joinV a' b' :=
  ext_joinV (fun i => by simp) fun j => by simp

/-- Differences of pairs. -/
theorem joinV_sub (a a' : Vec n) (b b' : Vec m) :
    joinV (a - a') (b - b') = joinV a b - joinV a' b' :=
  ext_joinV (fun i => by simp) fun j => by simp

/-- Multiples of a pair. -/
theorem joinV_smul (c : ℝ) (a : Vec n) (b : Vec m) : joinV (c • a) (c • b) = c • joinV a b :=
  ext_joinV (fun i => by simp) fun j => by simp

/-- A pair is the sum of its two parts. -/
theorem joinV_eq_add (a : Vec n) (b : Vec m) : joinV a b = joinV a 0 + joinV 0 b := by
  rw [← joinV_add, add_zero, zero_add]

/-- The inner product of two pairs. -/
theorem inner_joinV (a a' : Vec n) (b b' : Vec m) :
    ⟪joinV a b, joinV a' b'⟫_ℝ = ⟪a, a'⟫_ℝ + ⟪b, b'⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, joinV_castAdd, joinV_natAdd]

/-- The square of the length of a pair. -/
theorem norm_joinV_sq (a : Vec n) (b : Vec m) : ‖joinV a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_joinV]

/-- The square of the length of a pair, in `[0, ∞]`. -/
theorem enorm_joinV_sq (a : Vec n) (b : Vec m) : ‖joinV a b‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  simp only [enorm_sq_eq_sum, Fin.sum_univ_add, joinV_castAdd, joinV_natAdd]

/-! ## Pairs of fields -/

/-- The pair field `x ↦ (U x, V x)`. -/
def joinF (U : Rd d → Vec n) (V : Rd d → Vec m) (x : Rd d) : Vec (n + m) := joinV (U x) (V x)

/-- The first components of the pair field. -/
@[simp] theorem joinF_castAdd (U : Rd d → Vec n) (V : Rd d → Vec m) (x : Rd d) (i : Fin n) :
    joinF U V x (Fin.castAdd m i) = U x i := joinV_castAdd _ _ i

/-- The last components of the pair field. -/
@[simp] theorem joinF_natAdd (U : Rd d → Vec n) (V : Rd d → Vec m) (x : Rd d) (j : Fin m) :
    joinF U V x (Fin.natAdd n j) = V x j := joinV_natAdd _ _ j

/-- The square of the length of the pair field. -/
theorem norm_joinF_sq (U : Rd d → Vec n) (V : Rd d → Vec m) (x : Rd d) :
    ‖joinF U V x‖ ^ 2 = ‖U x‖ ^ 2 + ‖V x‖ ^ 2 := norm_joinV_sq _ _

/-- The inner product of a pair with the pair field. -/
theorem inner_joinV_joinF (a : Vec n) (b : Vec m) (U : Rd d → Vec n) (V : Rd d → Vec m)
    (x : Rd d) : ⟪joinV a b, joinF U V x⟫_ℝ = ⟪a, U x⟫_ℝ + ⟪b, V x⟫_ℝ := inner_joinV _ _ _ _

/-- The inner product of the values of the pair field at two points. -/
theorem inner_joinF (U : Rd d → Vec n) (V : Rd d → Vec m) (x y : Rd d) :
    ⟪joinF U V x, joinF U V y⟫_ℝ = ⟪U x, U y⟫_ℝ + ⟪V x, V y⟫_ℝ := inner_joinV _ _ _ _

/-- The pair field of measurable fields is measurable. -/
theorem measurable_joinF {U : Rd d → Vec n} {V : Rd d → Vec m} (hU : Measurable U)
    (hV : Measurable V) : Measurable (joinF U V) := by
  refine (WithLp.measurable_toLp 2 (Fin (n + m) → ℝ)).comp (measurable_pi_iff.2 fun k => ?_)
  have hc {l : ℕ} {W : Rd d → Vec l} (hW : Measurable W) (i : Fin l) :
      Measurable fun x => W x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hW
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [Fin.append_left] using hc hU i
  · simpa only [Fin.append_right] using hc hV j

/-- The pair field of fields in `L²` is in `L²`. -/
theorem memLp_joinF {U : Rd d → Vec n} {V : Rd d → Vec m} (hU : MemLp U 2 volume)
    (hV : MemLp V 2 volume) : MemLp (joinF U V) 2 volume := by
  refine MemLp.of_eval_piLp fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [joinF_castAdd] using memLp_component hU i
  · simpa only [joinF_natAdd] using memLp_component hV j

/-- The squared differences of the pair field. -/
theorem diffSq_joinF {U : Rd d → Vec n} (hU : AEStronglyMeasurable U) (V : Rd d → Vec m)
    (z : Rd d) : Kinetic.diffSq (joinF U V) z = Kinetic.diffSq U z + Kinetic.diffSq V z := by
  unfold Kinetic.diffSq
  rw [← lintegral_add_left' (Kinetic.aemeasurable_diff hU z)]
  refine lintegral_congr fun x => ?_
  rw [joinF, joinF, ← joinV_sub, enorm_joinV_sq]

/-- The energy of the pair field. -/
theorem energy_joinF (U : Rd d → Vec n) (V : Rd d → Vec m) :
    energy (joinF U V) = energy U + energy V := by
  simp only [energy, Fin.sum_univ_add, joinF_castAdd, joinF_natAdd]

/-- The energy of a multiple of a field. -/
theorem energy_const_smul {V : Rd d → Vec n} (hV : MemLp V 2 volume) (c : ℝ) :
    energy (fun x => c • V x) = ENNReal.ofReal (c ^ 2) * energy V := by
  rw [energy, energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Kinetic.dirichlet_const_smul (fun x => V x k) c
  have h1 : ‖c‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h1] at h
  rw [dirichlet_eq (memLp_component hV k)]
  exact (dirichlet_eq ((memLp_component hV k).const_mul c)).trans h

end Determinant

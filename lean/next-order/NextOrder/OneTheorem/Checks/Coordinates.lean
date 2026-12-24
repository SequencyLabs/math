module

public import NextOrder.OneTheorem.Statement
public import NextOrder.OneTheorem.Checks.PartialInner

/-!
# Functions of `n` positions: one position and the others

`cut i` is the map `x ↦ (x_i, (x_k)_{k ≠ i})`, which preserves the Lebesgue measure, and
`split Ψ i (a, y)` is the value of `Ψ` at the point with `x_i = a` and the other positions `y`.

`hasCompactSupport_section`, `fderiv_section`: test functions as functions of one position;
`contDiff_tensor`, `fderiv_tensor`: products `φ(x_i) χ(y)` are test functions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d m : ℕ}

/-- `x ↦ (x_i, (x_k)_{k ≠ i})`. -/
def cut (i : Fin (m + 1)) : (Fin (m + 1) → Pos d) ≃ᵐ Pos d × (Fin m → Pos d) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Pos d) i

theorem cut_apply (i : Fin (m + 1)) (x : Fin (m + 1) → Pos d) :
    cut i x = (x i, i.removeNth x) := rfl

theorem cut_symm_apply (i : Fin (m + 1)) (w : Pos d × (Fin m → Pos d)) :
    (cut i).symm w = i.insertNth w.1 w.2 := rfl

theorem measurePreserving_cut (i : Fin (m + 1)) :
    MeasurePreserving (cut i : (Fin (m + 1) → Pos d) ≃ᵐ Pos d × (Fin m → Pos d)) :=
  volume_preserving_piFinSuccAbove (fun _ => Pos d) i

/-- `Ψ` at the point with `x_i = a` and the other positions `y`. -/
def split {E : Type*} (Ψ : (Fin (m + 1) → Pos d) → E) (i : Fin (m + 1))
    (w : Pos d × (Fin m → Pos d)) : E := Ψ (i.insertNth w.1 w.2)

theorem split_cut {E : Type*} (Ψ : (Fin (m + 1) → Pos d) → E) (i : Fin (m + 1))
    (x : Fin (m + 1) → Pos d) : split Ψ i (cut i x) = Ψ x := by
  rw [split, cut_apply, Fin.insertNth_self_removeNth]

theorem memLp_split {Ψ : (Fin (m + 1) → Pos d) → ℂ} (h : MemLp Ψ 2 volume) (i : Fin (m + 1)) :
    MemLp (split Ψ i) 2 ((volume : Measure (Pos d)).prod (volume : Measure (Fin m → Pos d))) :=
  h.comp_measurePreserving (measurePreserving_cut i).symm

theorem integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (m + 1) → Pos d) → E) (i : Fin (m + 1)) :
    ∫ w, split g i w ∂(volume : Measure (Pos d)).prod (volume : Measure (Fin m → Pos d)) =
      ∫ x, g x :=
  (measurePreserving_cut i).symm.integral_comp' g

theorem lintegral_split (g : (Fin (m + 1) → Pos d) → ℝ≥0∞) (i : Fin (m + 1)) :
    ∫⁻ w, split g i w ∂(volume : Measure (Pos d)).prod (volume : Measure (Fin m → Pos d)) =
      ∫⁻ x, g x :=
  (measurePreserving_cut i).symm.lintegral_comp_emb (cut i).symm.measurableEmbedding g

theorem integrable_split {E : Type*} [NormedAddCommGroup E] {g : (Fin (m + 1) → Pos d) → E}
    (h : Integrable g) (i : Fin (m + 1)) : Integrable (split g i)
      ((volume : Measure (Pos d)).prod (volume : Measure (Fin m → Pos d))) :=
  ((measurePreserving_cut i).symm.integrable_comp_emb
    (cut i).symm.measurableEmbedding).2 h

/-! ## Test functions -/

/-- The points with `x_i = a`, as a function of `a`, is an affine function. -/
theorem insertNth_eq (i : Fin (m + 1)) (a : Pos d) (y : Fin m → Pos d) :
    (i.insertNth a y : Fin (m + 1) → Pos d) = i.insertNth 0 y + Pi.single i a := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

theorem hasFDerivAt_insertNth (i : Fin (m + 1)) (a : Pos d) (y : Fin m → Pos d) :
    HasFDerivAt (fun a : Pos d => (i.insertNth a y : Fin (m + 1) → Pos d))
      (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => Pos d) i) a := by
  rw [show (fun a : Pos d => (i.insertNth a y : Fin (m + 1) → Pos d)) = fun a =>
    i.insertNth 0 y + ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => Pos d) i a from
    funext fun a => insertNth_eq i a y]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

theorem contDiff_insertNth (i : Fin (m + 1)) (y : Fin m → Pos d) :
    ContDiff ℝ ∞ fun a : Pos d => (i.insertNth a y : Fin (m + 1) → Pos d) := by
  rw [show (fun a : Pos d => (i.insertNth a y : Fin (m + 1) → Pos d)) = fun a =>
    i.insertNth 0 y + ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => Pos d) i a from
    funext fun a => insertNth_eq i a y]
  exact contDiff_const.add (ContinuousLinearMap.contDiff _)

variable {φ : (Fin (m + 1) → Pos d) → ℝ}

/-- A test function, as a function of one position. -/
theorem contDiff_section (hφ : ContDiff ℝ ∞ φ) (i : Fin (m + 1)) (y : Fin m → Pos d) :
    ContDiff ℝ ∞ fun a : Pos d => split φ i (a, y) := hφ.comp (contDiff_insertNth i y)

theorem hasCompactSupport_section (hc : HasCompactSupport φ) (i : Fin (m + 1))
    (y : Fin m → Pos d) : HasCompactSupport fun a : Pos d => split φ i (a, y) := by
  refine .intro (hc.isCompact.image (continuous_apply i)) fun a ha => ?_
  by_contra h
  refine ha ⟨i.insertNth a y, subset_tsupport _ h, ?_⟩
  simp

theorem fderiv_section (hφ : ContDiff ℝ ∞ φ) (i : Fin (m + 1)) (a : Pos d) (y : Fin m → Pos d)
    (v : Pos d) : fderiv ℝ (fun a : Pos d => split φ i (a, y)) a v =
      split (fun x => fderiv ℝ φ x (Pi.single i v)) i (a, y) := by
  have h := ((hφ.differentiable (by simp) (i.insertNth a y)).hasFDerivAt).comp a
    (hasFDerivAt_insertNth i a y)
  have h1 : fderiv ℝ (fun a : Pos d => split φ i (a, y)) a = _ := h.fderiv
  rw [h1]
  rfl

/-- Products of test functions. -/
theorem contDiff_tensor {φ : Pos d → ℝ} {χ : (Fin m → Pos d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hχ : ContDiff ℝ ∞ χ) (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun x : Fin (m + 1) → Pos d => φ (x i) * χ (i.removeNth x) := by
  have h1 : ContDiff ℝ ∞ fun x : Fin (m + 1) → Pos d => i.removeNth x := by
    unfold Fin.removeNth; fun_prop
  have h2 : ContDiff ℝ ∞ fun x : Fin (m + 1) → Pos d => x i := by fun_prop
  exact (hφ.comp h2).mul (hχ.comp h1)

theorem hasCompactSupport_tensor {φ : Pos d → ℝ} {χ : (Fin m → Pos d) → ℝ}
    (hφ : HasCompactSupport φ) (hχ : HasCompactSupport χ) (i : Fin (m + 1)) :
    HasCompactSupport fun x : Fin (m + 1) → Pos d => φ (x i) * χ (i.removeNth x) := by
  have hc : Continuous fun w : Pos d × (Fin m → Pos d) =>
      (i.insertNth w.1 w.2 : Fin (m + 1) → Pos d) := by
    refine continuous_pi fun k => ?_
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · simpa using continuous_fst
    · simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply l).comp continuous_snd
  refine .intro ((hφ.isCompact.prod hχ.isCompact).image hc) fun x hx => ?_
  by_contra h
  refine hx ⟨(x i, i.removeNth x), ⟨subset_tsupport _ (left_ne_zero_of_mul h),
    subset_tsupport _ (right_ne_zero_of_mul h)⟩, ?_⟩
  exact Fin.insertNth_self_removeNth i x

theorem fderiv_tensor {φ : Pos d → ℝ} {χ : (Fin m → Pos d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hχ : ContDiff ℝ ∞ χ) (i : Fin (m + 1)) (x : Fin (m + 1) → Pos d) (v : Pos d) :
    fderiv ℝ (fun x : Fin (m + 1) → Pos d => φ (x i) * χ (i.removeNth x)) x (Pi.single i v) =
      fderiv ℝ φ (x i) v * χ (i.removeNth x) := by
  have h1 := fderiv_section (contDiff_tensor hφ hχ i) i (x i) (i.removeNth x) v
  rw [split, Fin.insertNth_self_removeNth] at h1
  rw [← h1]
  have h2 : (fun a : Pos d => split (fun x : Fin (m + 1) → Pos d => φ (x i) * χ (i.removeNth x)) i
      (a, i.removeNth x)) = fun a => φ a * χ (i.removeNth x) := by
    funext a
    simp only [split, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  rw [h2, fderiv_mul_const (hφ.differentiable (by simp) _), smul_apply, smul_eq_mul, mul_comm]

end NextOrder.OneTheorem

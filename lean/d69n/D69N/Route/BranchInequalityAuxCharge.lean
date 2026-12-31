/-
D69N formalization, the route to `WitnessHartree`: node M5, second auxiliary file.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.BranchInequalityAuxMean
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Node M5, auxiliary file 2: interaction energies as functions of the configuration

A charge that depends on the configuration through finitely many measurable points is called a
moving charge (`PC`).  The charges `chg Y S x` and `defects Y Z lab x` are of this kind.  For a
kernel `w`:

* `x ↦ D_w(ρ(x), σ(x))` is bounded and measurable for moving charges (`PC.bm_Dw`);
* `x ↦ ∫ F dρ(x)` is bounded and measurable if `F` is (`PC.bm_sum`);
* `D_w(ρ, ρ) ≥ 0` (`PC.Dw_self_nonneg`);
* the mean potential `refPot_i` of a site is bounded and measurable (`bm_refPot`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N.M5

variable {n k r : ℕ} {α : Type} [MeasurableSpace α]

/-! ## Finite sums of point charges -/

theorem sum_sum_single {ι : Type} (t : Finset ι) (p : ι → E3) (c : ι → ℝ) (F : E3 → ℝ) :
    (∑ i ∈ t, Finsupp.single (p i) (c i)).sum (fun a q => q * F a) = ∑ i ∈ t, c i * F (p i) := by
  rw [← Finsupp.sum_finsetSum_index (fun a => zero_mul (F a)) fun a q q' => add_mul q q' (F a)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

theorem Dw_sum_single (w : E3 → ℝ) {ι ι' : Type} (t : Finset ι) (t' : Finset ι') (p : ι → E3)
    (p' : ι' → E3) (c : ι → ℝ) (c' : ι' → ℝ) :
    Dw w (∑ i ∈ t, Finsupp.single (p i) (c i)) (∑ j ∈ t', Finsupp.single (p' j) (c' j))
      = ∑ i ∈ t, ∑ j ∈ t', c i * c' j * w (p i - p' j) := by
  rw [Dw, sum_sum_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pot, sum_sum_single t' p' c' fun a => w (p i - a), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- A charge made of finitely many points that move measurably with `x`. -/
def PC (ρ : α → Charge) : Prop := ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (p : ι → α → E3),
  (∀ i, Measurable (p i)) ∧ ∀ x, ρ x = ∑ i, Finsupp.single (p i x) (c i)

theorem pc_single {p : α → E3} (hp : Measurable p) (c : ℝ) :
    PC fun x => Finsupp.single (p x) c :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => p, fun _ => hp, fun x => by simp⟩

theorem PC.add {ρ σ : α → Charge} (hρ : PC ρ) (hσ : PC σ) : PC fun x => ρ x + σ x := by
  obtain ⟨ι, _, c, p, hp, h⟩ := hρ
  obtain ⟨ι', _, c', p', hp', h'⟩ := hσ
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', fun i x => Sum.elim (p · x) (p' · x) i,
    fun i => ?_, fun x => by simp [h, h']⟩
  rcases i with i | i
  · exact hp i
  · exact hp' i

theorem PC.neg {ρ : α → Charge} (hρ : PC ρ) : PC fun x => -ρ x := by
  obtain ⟨ι, _, c, p, hp, h⟩ := hρ
  exact ⟨ι, inferInstance, fun i => -c i, p, hp, fun x => by simp [h]⟩

theorem PC.sub {ρ σ : α → Charge} (hρ : PC ρ) (hσ : PC σ) : PC fun x => ρ x - σ x := by
  simpa only [sub_eq_add_neg] using hρ.add hσ.neg

theorem PC.sum {ι : Type} (t : Finset ι) {ρ : ι → α → Charge} (h : ∀ i ∈ t, PC (ρ i)) :
    PC fun x => ∑ i ∈ t, ρ i x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.rec, fun x => by simp⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pc_chg (Y : Finset E3) (S : Finset (Fin n)) : PC fun x : Pos n => chg Y S x :=
  (PC.sum Y fun _ _ => pc_single measurable_const 1).sub
    (PC.sum S fun j _ => pc_single (measurable_pi_apply j) 1)

theorem pc_defects {m : ℕ} (Y : Fin m → Finset E3) (Z : Fin m → ℕ)
    (lab : Fin n → Option (Fin m)) : PC fun x : Pos n => defects Y Z lab x :=
  (PC.sum _ fun i _ => pc_chg (Y i) _).sub
    (PC.sum _ fun j _ => pc_single (measurable_pi_apply j) 1)

/-! ## Energies of moving charges -/

theorem IsKernel_bm {c₀ s : ℝ} {w : E3 → ℝ} (h : IsKernel c₀ s w) : BM w :=
  ⟨h.meas, c₀ / s, fun x => by rw [abs_of_nonneg (h.nonneg x)]; exact h.le_const x⟩

theorem PC.bm_sum {ρ : α → Charge} (hρ : PC ρ) {F : E3 → ℝ} (hF : BM F) :
    BM fun x => (ρ x).sum fun a q => q * F a := by
  obtain ⟨ι, _, c, p, hp, h⟩ := hρ
  simp only [h, sum_sum_single]
  exact BM.sum _ fun i _ => (hF.comp (hp i)).const_mul (c i)

theorem PC.bm_Dw {ρ σ : α → Charge} (hρ : PC ρ) (hσ : PC σ) {w : E3 → ℝ} (hw : BM w) :
    BM fun x => Dw w (ρ x) (σ x) := by
  obtain ⟨ι, _, c, p, hp, h⟩ := hρ
  obtain ⟨ι', _, c', p', hp', h'⟩ := hσ
  simp only [h, h', Dw_sum_single]
  exact BM.sum _ fun i _ => BM.sum _ fun j _ => (hw.comp ((hp i).sub (hp' j))).const_mul _

/-- `D_w(ρ, ρ) ≥ 0`. -/
theorem PC.Dw_self_nonneg {ρ : α → Charge} (hρ : PC ρ) {c₀ s : ℝ} {w : E3 → ℝ}
    (hw : IsKernel c₀ s w) (x : α) : 0 ≤ Dw w (ρ x) (ρ x) := by
  obtain ⟨ι, _, c, p, hp, h⟩ := hρ
  rw [h, Dw_sum_single, ← (Fintype.equivFin ι).symm.sum_comp]
  simp only [← (Fintype.equivFin ι).symm.sum_comp fun j => _ * c j * w (_ - p j x)]
  exact hw.posDef _ _ _

/-! ## The mean potential of a site -/

/-- The mean potential of the electrons of a site is measurable and bounded. -/
theorem bm_mean_pot {v : Wavefn k} (hv : L2 v) {w : E3 → ℝ} (hw : BM w) :
    BM fun z => mean v fun x => ∑ j, w (z - x j) := by
  obtain ⟨hwm, M, hM⟩ := hw
  have hsum : ∀ z (x : Pos k), |∑ j, w (z - x j)| ≤ k * M := fun z x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hM _).trans ?_)
    simp
  refine BM.sum _ fun s _ => ⟨?_, k * M * ∫ x, ‖v s x‖ ^ 2, fun z => ?_⟩
  · have hs := (hv s).aestronglyMeasurable
    have e : (fun z => ∫ x, (∑ j, w (z - x j)) * ‖v s x‖ ^ 2)
        = fun z => ∫ x, (∑ j, w (z - x j)) * ‖hs.mk (v s) x‖ ^ 2 := by
      funext z
      refine integral_congr_ae ?_
      filter_upwards [hs.ae_eq_mk] with x hx
      rw [← hx]
    rw [e]
    refine (StronglyMeasurable.integral_prod_right (f := fun (z : E3) (x : Pos k) =>
      (∑ j, w (z - x j)) * ‖hs.mk (v s) x‖ ^ 2) (Measurable.stronglyMeasurable ?_)).measurable
    refine Measurable.mul (Finset.measurable_sum _ fun j _ => hwm.comp
      (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))) ?_
    exact (hs.stronglyMeasurable_mk.measurable.comp measurable_snd).norm.pow_const 2
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_sq (hv s)).const_mul _)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖v s x‖)]
    exact mul_le_mul_of_nonneg_right (hsum z x) (by positivity)

/-- The mean potential `refPot_i` is measurable and bounded. -/
theorem bm_refPot (A : Arr) {w : E3 → ℝ} (hw : BM w) (i : Fin A.m) (hu : L2 (A.u i 0)) :
    BM (A.refPot w i) := by
  have h1 : BM fun z => ∑ a ∈ A.Y i, w (z - a) :=
    BM.sum _ fun a _ => hw.comp (measurable_id.sub_const a)
  have h := h1.add ((bm_mean_pot hu hw).const_mul (-1))
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

end D69N.M5

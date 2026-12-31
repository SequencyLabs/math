/-
D69N formalization, the route to `WitnessHartree`: node A11, transport of cells by isometries.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Route.Transport

/-!
# A11, transport of cells

`A11_CellTransport_holds` proves `A11_CellTransport` (`D69N/Route/Statements.lean`): the map
`x ↦ v + O x`, `O` a linear isometry of `ℝ³`, takes a cell at `0` to a cell at `v` with the same
constants and the same energy.  The input is node A6 (`D69N/Route/Transport.lean`), which is proved.

The states of the moved cell are `tp O v f`, `(tp O v f)(s, x) = f(s, (O⁻¹ (x_j - v))_j)`.  The
estimates of `IsCell` are for test functions at the new place; they are pulled back with the inverse
motion `A11.itp O v`, together with the debit `D` (`D ∘ (v + O ·)`) and the density observable `F`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n : ℕ}

namespace A11

/-- The moved state is square integrable if the state is. -/
theorem l2_tp {f : Wavefn n} (hf : L2 f) (O : Isom3) (v : E3) : L2 (tp O v f) :=
  fun s => (hf s).comp_measurePreserving (measurePreserving_pull (fun _ => O) (fun _ => v) 1)

/-- The moved state is antisymmetric if the state is. -/
theorem antisymm_tp {f : Wavefn n} (hf : Antisymm f) (O : Isom3) (v : E3) :
    Antisymm (tp O v f) :=
  fun π hπ s x => hf π hπ s fun j => O.symm (x j - v)

/-- `‖f ∘ T‖ = ‖f‖`. -/
theorem nSq_tp (O : Isom3) (v : E3) (f : Wavefn n) : nSq (tp O v f) = nSq f := by
  have h : ∀ g : Wavefn n, nSq g = mean g fun _ => 1 := fun g => by simp only [nSq, mean, one_mul]
  rw [h, h, mean_tp]

/-- `defect` is invariant if the frame and the state are moved together. -/
theorem defect_tp {r : ℕ} (O : Isom3) (v : E3) (u : Fin r → Wavefn n) (f : Wavefn n) :
    defect (fun i => tp O v (u i)) (tp O v f) = defect u f := by
  simp only [defect, ovl_tp, nSq_tp]

/-- The Coulomb form is invariant if protons and electrons are moved together. -/
theorem formOn_tp (O : Isom3) (v : E3) (Y : Finset E3) {f : Wavefn n} (hf : Smooth f) :
    formOn (Y.image fun a => v + O a) Finset.univ (tp O v f) = formOn Y Finset.univ f := by
  unfold formOn
  rw [kinOn_tp hf, mean_tp]
  exact congrArg (fun F => 1 / 2 * kinOn Finset.univ f + mean f F)
    (funext fun x => coulOn_isom O v Y Finset.univ x)

/-- The motion takes states in the ball of radius `ρ` about `0` to states in the ball about `v`. -/
theorem suppIn_tp (O : Isom3) (v : E3) {ρ : ℝ} {f : Wavefn n}
    (h : SuppIn (Metric.closedBall 0 ρ) Finset.univ f) :
    SuppIn (Metric.closedBall v ρ) Finset.univ (tp O v f) := by
  intro s x hx j hj
  have h1 := h s _ hx j hj
  rw [mem_closedBall_iff_norm, sub_zero, LinearIsometryEquiv.norm_map] at h1
  exact mem_closedBall_iff_norm.2 h1

/-! ## The inverse motion -/

/-- The inverse motion: `(itp O v f)(s, x) = f(s, (v + O x_j)_j)`. -/
noncomputable def itp (O : Isom3) (v : E3) (f : Wavefn n) : Wavefn n := tp O.symm (-(O.symm v)) f

/-- `O (x + O⁻¹ v) = v + O x`. -/
theorem isom_sub_neg (O : Isom3) (v x : E3) : O (x - -(O.symm v)) = v + O x := by
  rw [sub_neg_eq_add, map_add, O.apply_symm_apply, add_comm]

theorem itp_apply (O : Isom3) (v : E3) (f : Wavefn n) (s : Spin n) (x : Pos n) :
    itp O v f s x = f s fun j => v + O (x j) :=
  congrArg (f s) (funext fun j => isom_sub_neg O v (x j))

/-- The motion undoes the inverse motion. -/
theorem tp_itp (O : Isom3) (v : E3) (f : Wavefn n) : tp O v (itp O v f) = f := by
  funext s x
  refine (itp_apply O v f s _).trans (congrArg (f s) (funext fun j => ?_))
  rw [O.apply_symm_apply, add_sub_cancel]

/-- The inverse motion takes states in the ball of radius `ρ` about `v` to states in the ball about
`0`. -/
theorem suppIn_itp (O : Isom3) (v : E3) {ρ : ℝ} {f : Wavefn n}
    (h : SuppIn (Metric.closedBall v ρ) Finset.univ f) :
    SuppIn (Metric.closedBall 0 ρ) Finset.univ (itp O v f) := by
  intro s x hx j hj
  rw [itp_apply] at hx
  have h1 := h s _ hx j hj
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, O.norm_map] at h1
  exact mem_closedBall_zero_iff.2 h1

theorem nSq_itp (O : Isom3) (v : E3) (f : Wavefn n) : nSq (itp O v f) = nSq f := nSq_tp _ _ f

/-- The form of a state at the new place is the form of the state moved back. -/
theorem formOn_eq_itp (O : Isom3) (v : E3) (Y : Finset E3) {f : Wavefn n} (hf : Smooth f) :
    formOn (Y.image fun a => v + O a) Finset.univ f = formOn Y Finset.univ (itp O v f) := by
  have h := formOn_tp O v Y (f := itp O v f) (hf.tp _ _)
  rwa [tp_itp] at h

/-- `x ↦ v + O x` is measurable. -/
theorem measurable_move (O : Isom3) (v : E3) : Measurable fun x => v + O x :=
  O.continuous.measurable.const_add v

/-- Symmetric functions are scalars on the span of the moved frame. -/
theorem scalarOn_tp {r : ℕ} {u : Fin r → Wavefn n} (h : ScalarOn u) (O : Isom3) (v : E3) :
    ScalarOn fun i => tp O v (u i) := by
  intro F hF hb hs
  obtain ⟨a, ha⟩ := h (fun x => F fun j => v + O (x j))
    (hF.comp (Measurable.of_eval fun j => (measurable_move O v).comp (measurable_pi_apply j)))
    (hb.imp fun M hM x => hM _) fun π x => hs π fun j => v + O (x j)
  refine ⟨a, fun i j => (Finset.sum_congr rfl fun s _ => ?_).trans (ha i j)⟩
  refine Eq.trans ?_ (integral_comp_pull (fun _ => O) (fun _ => v) 1
    fun x => conj (u i s x) * (F fun j => v + O (x j) : ℂ) * u j s x)
  simp only [add_isom_pull, tp_eq_pull]

end A11

open A11 in
/-- **A11, transport of cells.**  Let `O` be a linear isometry of `ℝ³` and `v ∈ ℝ³`.  If `(Y, u)` is
a cell at `0` with constants `q, b, η` and energy `e`, then the protons `v + O a`, `a ∈ Y`, and the
states `u_i` moved by `x ↦ v + O x` form a cell at `v` with the same constants and energy. -/
theorem A11_CellTransport_holds : A11_CellTransport := by
  intro q b η e Y Z r u h O v
  refine ⟨?_, h.pos, h.card_le, ?_, ⟨fun i => l2_tp (h.frame.1 i) O v, fun i j => ?_⟩,
    scalarOn_tp h.scalar O v, fun i => suppIn_tp O v (h.supp i), ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective Y ((add_right_injective v).comp O.injective)).trans
      h.card_eq
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    have h1 := h.near a' ha'
    rwa [sub_zero, ← O.norm_map, ← add_sub_cancel_left v (O a')] at h1
  · rw [ovl_tp]
    exact h.frame.2 i j
  · intro D hD hD1 hD2 f hf ha hs
    have h1 := h.neutral (fun x => D (v + O x)) (hD.comp (measurable_move O v)) (fun x => hD1 _)
      (fun x hx => hD2 _ (by rwa [add_sub_cancel_left, O.norm_map, ← sub_zero x])) (itp O v f)
      (hf.tp _ _) (antisymm_tp ha _ _) (suppIn_itp O v hs)
    have h2 := defect_tp O v u (itp O v f)
    have h3 := mean_tp O v (itp O v f) fun x => ∑ j, D (x j)
    rw [tp_itp] at h2 h3
    rwa [h2, h3, formOn_eq_itp O v Y hf, ← nSq_itp O v f]
  · intro k hk t ht f hf ha hs
    have h1 := h.charged k hk t ht (itp O v f) (hf.tp _ _) (antisymm_tp ha _ _)
      (suppIn_itp O v hs)
    rwa [formOn_eq_itp O v Y hf, ← nSq_itp O v f]
  · intro ε hε
    obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := h.upper ε hε
    refine ⟨tp O v f, h1.tp O v, antisymm_tp h2 O v, by rw [nSq_tp, h3], suppIn_tp O v h4,
      by rwa [formOn_tp O v Y h1], fun F hF hF1 => ?_⟩
    rw [mean_tp, mean_tp]
    exact h6 (fun x => F (v + O x)) (hF.comp (measurable_move O v)) fun x => hF1 _

end D69N

import Results.Wall.Resolvent.Form
import Results.Wall.SmoothStep.Weak

/-! Package A57, helpers: integral operators in `x` on `ZState`s. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule HasWeakPartial)
open Results.Wall.SS (ten xint)

noncomputable section

namespace Results.Wall.Res

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ} {χ θ : E3 → ℂ}

/-- Replacing `x` commutes with permuting the spectators. -/
theorem update_lift (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) (x : E3) :
    Function.update (z ∘ liftP π) 0 x = Function.update z 0 x ∘ liftP π := by
  have h0 : ∀ i, liftP π i = 0 ↔ i = 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ i =>
      induction i using Fin.cases with
      | zero => exact Iff.rfl
      | succ i =>
        have e : liftP π i.succ.succ = (π i).succ.succ := rfl
        simp [e, Fin.succ_ne_zero]
  funext i
  by_cases hi : i = 0
  · subst hi
    have : liftP π 0 = 0 := rfl
    simp [this]
  · rw [Function.comp_apply, Function.update_of_ne hi,
      Function.update_of_ne (mt (h0 i).1 hi), Function.comp_apply]

/-- `ten` keeps the antisymmetry. -/
theorem anti_ten {w : Lab r n → Pos (n + 2) → ℂ} (hw : TailAnti w) (χ θ : E3 → ℂ) :
    TailAnti fun l => ten χ θ (w l) := by
  intro π a s
  have h1 := SS.xint_congr (θ := θ) (hw π a s)
  filter_upwards [h1] with z hz
  have e0 : (z ∘ liftP π) 0 = z 0 := rfl
  have e1 : xint θ (w (a, s ∘ liftP π)) (z ∘ liftP π)
      = xint θ (fun y => w (a, s ∘ liftP π) (y ∘ liftP π)) z := by
    simp only [xint, update_lift]
  have e2 : xint θ (fun y => ((Equiv.Perm.sign π : ℤ) : ℂ) * w (a, s) y) z
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * xint θ (w (a, s)) z := by
    simp only [xint]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [ten, e0]
  rw [e1, hz, e2]
  ring

/-- `χ(x) ∫ θ(x') w(x', c, y) dx'` for a `ZState`. -/
def tenS (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume) (w : ZState r n) : ZState r n where
  w l := ten χ θ (w.w l)
  g j a l := ten χ θ (w.g j a l)
  w_memLp l := (SS.ten_bound hχ hθ (w.w_memLp l)).1
  g_memLp j a l := (SS.ten_bound hχ hθ (w.g_memLp j a l)).1
  weak j a l := SS.weak_ten hχ hθ (w.w_memLp l) (w.g_memLp j a l) (w.weak j a l)
  anti := anti_ten w.anti χ θ

/-- The support in `c` is kept. -/
theorem supp_tenS (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume) {w : ZState r n}
    (hs : ∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) :
    ∀ l z, (tenS hχ hθ w).w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ := by
  intro l z hz
  by_contra h
  apply hz
  have e : ∀ x, w.w l (Function.update z 0 x) = 0 := by
    intro x
    by_contra hx
    have := hs l _ hx
    rw [Function.update_of_ne (one_ne_zero)] at this
    exact h this
  simp [tenS, ten, xint, e]

/-- The inner product with the class of a `ZState`. -/
theorem inner_toZL (w : ZState r n) (b : ZL r n) :
    (inner ℂ w.toZL b : ℂ) = ∑ l, ∫ z, conj (w.w l z) * b l z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(w.w_memLp l).coeFn_toLp] with z hz
  change inner ℂ (((w.w_memLp l).toLp (w.w l)) z) (b l z) = _
  rw [hz, RCLike.inner_apply, mul_comm]

/-- The adjoint of `tenS` in the inner product with any element of `L²`. -/
theorem inner_tenS {θ θ' : E3 → ℂ} (hθ : MemLp θ 2 volume) (hθ' : MemLp θ' 2 volume)
    (w : ZState r n) (b c : ZL r n)
    (h : ∀ l, (c l : Pos (n + 2) → ℂ) =ᵐ[volume] ten θ θ' (b l)) :
    (inner ℂ (tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) w).toZL b : ℂ) = inner ℂ w.toZL c := by
  rw [inner_toZL, inner_toZL]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (SS.adj1 hθ hθ' (w.w_memLp l) (Lp.memLp (b l))).symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [h l] with z hz
  rw [hz]

/-- The class of `tenS` is represented by `ten` of the class. -/
theorem toZL_tenS (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume) (w : ZState r n) (l : Lab r n) :
    ((tenS hχ hθ w).toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] ten χ θ (w.toZL l) := by
  refine (MemLp.coeFn_toLp ((tenS hχ hθ w).w_memLp l)).trans ?_
  exact SS.ten_congr (MemLp.coeFn_toLp (w.w_memLp l)).symm

/-- The class of a `ZState` is antisymmetric in the spectators. -/
theorem anti_toZL (w : ZState r n) : TailAnti fun l => (w.toZL l : Pos (n + 2) → ℂ) := by
  intro π a s
  have e : ∀ l, (w.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] w.w l := fun l =>
    MemLp.coeFn_toLp (w.w_memLp l)
  filter_upwards [w.anti π a s, (mp_lift π).quasiMeasurePreserving.ae (e (a, s ∘ liftP π)),
    e (a, s)] with z h h1 h2
  rw [h1, h2, h]

/-- The potential energy of a `ZState` at `x = 0` converges absolutely. -/
theorem int_vpot (mol : Molecule) (E C₁ : ℝ) (w : ZState r n) (l : Lab r n) :
    Integrable fun z => |vpot mol E C₁ z| * ‖w.w l z‖ ^ 2 := by
  obtain ⟨K₁, K₂, -, -, h⟩ := good_vpot (n := n) mol E C₁
  exact (h (w.w l) (fun j a => w.g j a l) (w.w_memLp l) (fun j a => w.g_memLp j a l)
    (fun j a => w.weak j a l) 1 one_pos).1

/-- The adjoint of `tenS` in `qf`. -/
theorem qf_tenS (A : PairSys ρ R C₁ K₀ ε u) {θ θ' : E3 → ℂ} (hθ : MemLp θ 2 volume)
    (hθ' : MemLp θ' 2 volume) (w v : ZState r n) :
    A.qf (tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) w) v = A.qf w (tenS hθ hθ' v) := by
  set w' := tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) w with hw'
  have kin : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      ∫ z, conj (w'.g j a l z) * v.g j a l z
        = ∫ z, conj (w.g j a l z) * (tenS hθ hθ' v).g j a l z := fun j a l =>
    (SS.adj1 hθ hθ' (w.g_memLp j a l) (v.g_memLp j a l)).symm
  have pot : ∀ l, ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (conj (w'.w l z) * v.w l z)
      = ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (conj (w.w l z) * (tenS hθ hθ' v).w l z) := by
    intro l
    have mV : AEStronglyMeasurable (fun z : Pos (n + 2) => (vpot A.mol A.E C₁ z : ℂ)) volume :=
      (Complex.measurable_ofReal.comp (meas_vpot A.mol A.E C₁)).aestronglyMeasurable
    have xf : SS.XFree (fun z : Pos (n + 2) => (vpot A.mol A.E C₁ z : ℂ)) := by
      intro z x
      have h1 : Function.update z 0 x 1 = z 1 := Function.update_of_ne one_ne_zero _ _
      have h2 : spec (Function.update z 0 x) = spec z := by
        funext i
        exact Function.update_of_ne (Fin.succ_ne_zero _) _ _
      simp only [vpot, h1, h2]
    have i1 : ∀ z : ZState r n,
        Integrable fun y => ‖(vpot A.mol A.E C₁ y : ℂ)‖ * ‖z.w l y‖ ^ 2 := by
      intro z
      simpa only [Complex.norm_real, Real.norm_eq_abs] using int_vpot A.mol A.E C₁ z l
    have h := SS.adj (V := fun z => (vpot A.mol A.E C₁ z : ℂ)) hθ hθ'
      (w.w_memLp l).aestronglyMeasurable (v.w_memLp l).aestronglyMeasurable mV xf (i1 w) (i1 v)
    have e : ∀ f g : Pos (n + 2) → ℂ,
        ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ) * (conj (f z) * g z)
          = ∫ z, conj (f z) * (vpot A.mol A.E C₁ z : ℂ) * g z := by
      intro f g
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (vpot A.mol A.E C₁ z : ℂ) * _ = _
      ring
    rw [e, e]
    exact h.symm
  have rem : (inner ℂ w'.toZL (A.𝔇 v.toZL) : ℂ)
      = inner ℂ w.toZL (A.𝔇 (tenS hθ hθ' v).toZL) :=
    inner_tenS hθ hθ' w _ _ (A.remote.comm_x θ θ' hθ hθ' v.toZL (tenS hθ hθ' v).toZL
      (anti_toZL v) (toZL_tenS hθ hθ' v))
  unfold PairSys.qf
  simp only [kin, pot, rem]

end Results.Wall.Res

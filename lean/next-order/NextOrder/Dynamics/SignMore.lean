module

public import NextOrder.Dynamics.Nodes

/-!
# The sign exponent at the good closed orbits

`GoodReturn W z` (the normal form of Lemma 4.2 for `dΦ^τ(z)`) implies `IsGood W z`, that is
`(dΦ^τ(z) - 1)² = 0`, the assumption of `Dynamics/Sign.lean`.  This file states the results on the
sign exponent for `GoodReturn` and with the shared definitions `linFlow`, `returnPath`,
`IsRootAlong`:

* `isSympl_returnPath`: the path `s ↦ 1 + s(dΦ^τ(z) - 1)` consists of symplectic maps;
* `signExp_roots`: the continuous square roots of `det(A+iB)` along `t ↦ dΦ^t(z)` and along
  `returnPath W z` satisfy `r₁(kτ) = (-1)^{kμ} r₂(k)` for every integer `k`;
* `signExp_flow`: `GoodReturn` and `μ` are constant along orbits;
* `aemeasurable_signExp`, `signExp_const`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ} {W : Pos d → ℝ}

namespace Dyn

/-- The normal form of the return map gives `(dΦ^τ(z) - 1)² = 0`. -/
theorem _root_.NextOrder.GoodReturn.isGood {z : Phase d} (hz : GoodReturn W z) : IsGood W z := by
  obtain ⟨m, c, h⟩ := hz.isReturnForm
  exact ⟨hz.closed, isUnip_of_isReturnForm h⟩

/-- C4 (written: `isSympl_line`). -/
theorem isSympl_returnPath (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) (s : ℝ) :
    IsSympl (returnPath W z s) :=
  isSympl_line (isSympl_monodromy hW z) hz.isGood.unip s

/-- `det(A+iB)` has no zeros on the path `returnPath W z`. -/
theorem gaussDet_returnPath_ne_zero (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z)
    (s : ℝ) : gaussDet (returnPath W z s) ≠ 0 :=
  gaussDet_ne_zero (isSympl_returnPath hW hz s)

/-- `dΦ^{kτ}(z) = 1 + k(dΦ^τ(z) - 1)` for every integer `k`. -/
theorem linFlow_int_mul (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) (k : ℤ) :
    linFlow W (k * period W z) z = returnPath W z k :=
  orbPath_int_mul hW hz.isGood k

/-- The continuous square root of `det(A+iB)` along `t ↦ dΦ^t(z)` exists, for every `z`. -/
theorem isRootAlong_linFlow (hW : IsPotential W) (z : Phase d) :
    IsRootAlong (fun t => linFlow W t z) (pathRoot (orbPath W z) (orbVel W z) 0) where
  continuous := continuous_pathRoot (isRootPath_orbPath hW z) 0
  start := pathRoot_self _ _ _
  sq t := by
    have h := pathRoot_sq (isRootPath_orbPath hW z) 0 t
    rwa [orbPath_zero hW, gaussDet_one, mul_one] at h

/-- The continuous square root of `det(A+iB)` along `returnPath W z`. -/
theorem isRootAlong_returnPath (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) :
    IsRootAlong (returnPath W z)
      (pathRoot (linePath (monodromy W z)) (fun _ => monodromy W z - 1) 0) := by
  have h := isRootPath_linePath (isSympl_monodromy hW z) hz.isGood.unip
  refine ⟨continuous_pathRoot h 0, pathRoot_self _ _ _, fun t => ?_⟩
  have h1 := pathRoot_sq h 0 t
  rwa [linePath_zero, gaussDet_one, mul_one] at h1

/-- The continuous square root with `r(0) = 1` is unique if `det(A+iB)` has no zeros on the path. -/
theorem _root_.NextOrder.IsRootAlong.unique {M : ℝ → Phase d →L[ℝ] Phase d} {r r' : ℝ → ℂ}
    (hr : IsRootAlong M r) (hr' : IsRootAlong M r') (h0 : ∀ t, gaussDet (M t) ≠ 0) : r = r' := by
  funext t
  refine isPreconnected_univ.eq_of_sq_eq hr.continuous.continuousOn hr'.continuous.continuousOn
    (fun t _ => ?_) (fun {t} _ h => h0 t (by rw [← hr'.sq, h, zero_pow two_ne_zero]))
    (mem_univ 0) (by rw [hr.start, hr'.start]) (mem_univ t)
  rw [Pi.pow_apply, Pi.pow_apply, hr.sq, hr'.sq]

/-- SIGN (RETURNS `SGN_powers`) with the definition of `signExp` in the statement file. -/
theorem signExp_roots (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) :
    ∃ r₁ r₂ : ℝ → ℂ, IsRootAlong (fun t => linFlow W t z) r₁ ∧ IsRootAlong (returnPath W z) r₂ ∧
      ∀ k : ℤ, linFlow W (k * period W z) z = returnPath W z k ∧
        r₁ (k * period W z) = (-1 : ℂ) ^ (k * signExp W z) * r₂ k :=
  ⟨_, _, isRootAlong_linFlow hW z, isRootAlong_returnPath hW hz, fun k =>
    ⟨linFlow_int_mul hW hz k, pathRoot_int_mul hW hz.isGood k⟩⟩

/-- The same for arbitrary continuous square roots along the two paths. -/
theorem root_int_mul (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) {r₁ r₂ : ℝ → ℂ}
    (h₁ : IsRootAlong (fun t => linFlow W t z) r₁) (h₂ : IsRootAlong (returnPath W z) r₂) (k : ℤ) :
    r₁ (k * period W z) = (-1 : ℂ) ^ (k * signExp W z) * r₂ k := by
  rw [h₁.unique (isRootAlong_linFlow hW z) fun t => gaussDet_ne_zero (isSympl_linFlow hW t z),
    h₂.unique (isRootAlong_returnPath hW hz) (gaussDet_returnPath_ne_zero hW hz)]
  exact pathRoot_int_mul hW hz.isGood k

/-- `dΦ^t` carries the field to itself. -/
theorem linFlow_hamField (hW : IsPotential W) (t : ℝ) (z : Phase d) :
    linFlow W t z (hamField W z) = hamField W (flow W t z) :=
  fderiv_flow_field hW.isGlobalFlow hW.contDiff_field_one t z

/-- The normal form of the return map holds on the whole orbit, with `dΦ^t(z)Y` in place of `Y`. -/
theorem goodReturn_flow (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) (t : ℝ) :
    GoodReturn W (flow W t z) := by
  obtain ⟨Y, hY, hM⟩ := hz.form
  have hS : IsSympl (linFlow W t z) := isSympl_linFlow hW t z
  have hX := linFlow_hamField hW t z
  refine ⟨(flow_mem_closedPts hW t z).2 hz.closed, linFlow W t z Y, ?_, fun a => ?_⟩
  · rw [← hX, hS, hY]
  -- `a = dΦ^t(z) u`
  obtain ⟨u, rfl⟩ : ∃ u, linFlow W t z u = a := by
    refine ⟨orbPath W (flow W t z) (-t) a, ?_⟩
    have h1 := orbPath_add hW (flow W t z) t (-t)
    rw [flow_neg_flow hW, add_neg_cancel, orbPath_zero hW] at h1
    exact (congrArg (fun L : PMap d => L a) h1).symm
  have h2 : linFlow W (period W (flow W t z)) (flow W t z) (linFlow W t z u) =
      linFlow W t z (linFlow W (period W z) z u) :=
    congrArg (fun L : PMap d => L u) (monodromy_flow_comp hW hz.closed t)
  rw [h2, hM, map_add, map_add, map_smul, map_smul, ← hX, hS, hS]

/-- C5.  The sign exponent is constant along orbits. -/
theorem signExp_flow (hW : IsPotential W) {z : Phase d} (hz : GoodReturn W z) (t : ℝ) :
    GoodReturn W (flow W t z) ∧ signExp W (flow W t z) = signExp W z :=
  ⟨goodReturn_flow hW hz t, signExp_flow_of_isGood hW hz.isGood t⟩

/-- C5.  Measurability only up to null sets: `signExp` has no meaning outside the good points. -/
theorem aemeasurable_signExp (hd : 2 ≤ d) (hW : IsPotential W) :
    AEMeasurable (signExp W) ((liouvilleOn W univ).restrict (closedPts W)) :=
  aemeasurable_signExp_liouville (by omega) hW .whole

/-- C5. -/
theorem signExp_const (hW : IsPotential W) {S : Set (Phase d)} (hS : ∀ z ∈ S, GoodReturn W z)
    (hc : IsPreconnected S) (hp : ContinuousOn (period W) S) {z z' : Phase d} (hz : z ∈ S)
    (hz' : z' ∈ S) : signExp W z = signExp W z' :=
  signExp_const_of_isGood hW (fun z hz => (hS z hz).isGood) hc hp hz hz'

end Dyn

end NextOrder

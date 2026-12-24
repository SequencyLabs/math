module

public import NextOrder.Fourth.DefsRods
public import NextOrder.Stub.D1

/-!
# The phase is critical at the closed points of the energy surface (node T4a)

Let `f(z,t) = ∫_0^t (|p|² + W) + p_t·(q - q_t)` with `(q_t,p_t) = Φ^t z`, `z = (q,p)`
(`phaseF`).  The first variation of the action, `Dyn.fderiv_act`, gives

`df(z,t)(u,τ) = (p_t - p)·u_q - H(z) τ + ((dΦ^t u)_p + τ∇W(q_t))·(q - q_t)`

(`R7.fderiv_phaseF`).  At a point with `H(z) = 0` and `Φ^t z = z` all terms vanish.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R7

/-- The flow is smooth in `(z,t)`. -/
theorem contDiff_flow_swap {W : Pos d → ℝ} (hW : IsPotential W) :
    ContDiff ℝ ∞ fun y : Phase d × ℝ => flow W y.2 y.1 :=
  (Dyn.contDiff_flow' hW (n := ∞) hW.smooth).comp (contDiff_snd.prodMk contDiff_fst)

/-- The energy is smooth. -/
theorem contDiff_energyH {W : Pos d → ℝ} (hW : IsPotential W) : ContDiff ℝ ∞ (energyH W) :=
  (contDiff_snd.norm_sq ℝ).sub (hW.smooth.comp contDiff_fst)

/-- `actG` is smooth in `(z,t)`. -/
theorem contDiff_actG {W : Pos d → ℝ} (hW : IsPotential W) :
    ContDiff ℝ ∞ fun y : Phase d × ℝ => actG W y.2 y.1 :=
  ((Dyn.contDiff_act hW (n := ∞) hW.smooth).comp (contDiff_snd.prodMk contDiff_fst)).sub
    (contDiff_snd.mul ((contDiff_energyH hW).comp contDiff_fst))

/-- The phase is smooth. -/
theorem contDiff_phaseF {W : Pos d → ℝ} (hW : IsPotential W) : ContDiff ℝ ∞ (phaseF W) := by
  have h := contDiff_flow_swap hW
  exact (contDiff_actG hW).add ((contDiff_snd.comp h).inner ℝ
    ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp h)))

/-- `dH(z) u = ω(X_H(z), u)`. -/
theorem fderiv_energyH {W : Pos d → ℝ} (hW : IsPotential W) (z u : Phase d) :
    fderiv ℝ (energyH W) z u = omega (hamField W z) u := by
  have h1 := (Dyn.hasGradientAt_of_contDiff (Dyn.IsPotential.contDiff_one hW) z.1).comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos d) (F := Pos d) (p := z)).norm_sq.sub h1
  have h3 : fderiv ℝ (energyH W) z = _ := h2.fderiv
  rw [h3]
  simp [omega, hamField, inner_smul_left]

/-- **The derivative of the phase** at every point of phase space and every time. -/
theorem fderiv_phaseF {W : Pos d → ℝ} (hW : IsPotential W) (z : Phase d) (t : ℝ) (u : Phase d)
    (τ : ℝ) : fderiv ℝ (phaseF W) (z, t) (u, τ) =
      ⟪(flow W t z).2 - z.2, u.1⟫_ℝ - energyH W z * τ +
        ⟪(linFlow W t z u).2 + τ • gradient W (flow W t z).1, z.1 - (flow W t z).1⟫_ℝ := by
  have hΦ := Dyn.isGlobalFlow hW
  have hF := ((contDiff_phaseF hW).differentiable (by simp) (z, t)).hasFDerivAt
  -- the derivative in the time
  have h1 : HasDerivAt (fun s => phaseF W (z, s)) (fderiv ℝ (phaseF W) (z, t) (0, 1)) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have h2 : HasDerivAt (fun s => phaseF W (z, s)) (-energyH W z +
      ⟪gradient W (flow W t z).1, z.1 - (flow W t z).1⟫_ℝ) t := by
    have h3 : HasDerivAt (fun s => (flow W s z).1) ((2 : ℝ) • (flow W t z).2) t :=
      (hΦ.hasDerivAt t z).fst
    have h3' : HasDerivAt (fun s => (flow W s z).2) (gradient W (flow W t z).1) t :=
      (hΦ.hasDerivAt t z).snd
    refine (((Dyn.hasDerivAt_act hW t z).fun_sub
      ((hasDerivAt_id' t).mul_const (energyH W z))).fun_add
        (h3'.inner ℝ (h3.const_sub z.1))).congr_deriv ?_
    simp only [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  -- the derivative in the point
  have h4 : HasFDerivAt (fun w => phaseF W (w, t))
      ((fderiv ℝ (phaseF W) (z, t)).comp (.inl ℝ (Phase d) ℝ)) z :=
    HasFDerivAt.comp (g := phaseF W) z hF (hasFDerivAt_prodMk_left z t)
  have h5 := (Dyn.differentiableAt_flow hΦ (Dyn.IsPotential.contDiff_field_one hW) t z).hasFDerivAt
  have h6 := ((Dyn.hasFDerivAt_act hW t z).fun_sub
    (((contDiff_energyH hW).differentiable (by simp) z).hasFDerivAt.const_mul t)).fun_add
      (h5.snd.inner ℝ (hasFDerivAt_fst.fun_sub h5.fst))
  have h7 := congrArg (fun L : Phase d →L[ℝ] ℝ => L u) (h4.unique h6)
  have h8 : (u, τ) = (u, (0 : ℝ)) + τ • ((0 : Phase d), (1 : ℝ)) := by ext <;> simp
  rw [h8, map_add, map_smul, h1.unique h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h7
  rw [h7]
  simp only [add_apply, sub_apply, smul_apply, Dyn.fderiv_act hW, fderiv_energyH hW,
    fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, inner_add_left,
    inner_sub_left, inner_sub_right, inner_smul_left, conj_trivial, linFlow]
  ring

end R7

/-- T4a.  The phase is critical at the closed points of the shell. -/
theorem phaseF_critical {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d} (hz : z ∈ shell W)
    {T : ℝ} (hT : flow W T z = z) : ContDiff ℝ ∞ (phaseF W) ∧ fderiv ℝ (phaseF W) (z, T) = 0 := by
  refine ⟨R7.contDiff_phaseF hW, ContinuousLinearMap.ext fun y => ?_⟩
  have h : energyH W z = 0 := Dyn.mem_shell_iff.1 hz
  rw [show y = (y.1, y.2) from rfl, R7.fderiv_phaseF hW, hT, h]
  simp

end NextOrder.Fourth.Rods

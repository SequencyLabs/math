module

public import NextOrder.Fourth.Rods.ClosedOrbits

/-!
# The circles are non-degenerate (X4, T6)

* `sectionBound_of_injective` (T6): if `(σ,u) ↦ ((dΦ^T - 1) Lσ + u X, dH(Lσ))` is injective, then
  the displacement and the energy control the distance from the family of circles;
* `eq_zero_of_kernel`: let `(ξ,π)` be a solution of the linearised equation along the circle, with
  `dH = 0`.  Then the variation `δ = 2 x'·ξ` of `|x'|²` solves `δ'' = 8 F''(r₀) δ`, `F''(r₀) > 0`.
  If the solution returns up to a multiple of the field, then `δ` is periodic, hence `0`; so
  `x'·ξ = 0`, `p·ξ + x'·π = 0`, and `π` lies in the plane, because `ξ - ξ'` grows like `2t(π - π')`;
* `sectionBound_circle` (X4).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ContDiff InnerProductSpace

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R12

/-! ### From the kernel to the bound -/

/-- The section as a linear map. -/
def secLM (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] Phase d :=
  LinearMap.toContinuousLinearMap
    { toFun := secL d
      map_add' := fun σ τ => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => rfl)
        change ite _ (σ 0 + τ 0) 0 = ite _ (σ 0) 0 + ite _ (τ 0) 0
        split_ifs <;> simp
      map_smul' := fun c σ => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => rfl)
        change ite _ (c * σ 0) 0 = c * ite _ (σ 0) 0
        split_ifs <;> simp }

theorem secLM_apply (σ : Fin (d + 1) → ℝ) : secLM d σ = secL d σ := rfl

/-- T6.  The bound follows from the injectivity of the linear map. -/
theorem sectionBound_of_injective {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d} {T : ℝ}
    (hz : z ∈ shell W) (hc : flow W T z = z)
    (hinj : ∀ (σ : Fin (d + 1) → ℝ) (u : ℝ),
      linFlow W T z (secL d σ) - secL d σ + u • hamField W z = 0 →
      ⟪z.2, (secL d σ).2⟫_ℝ * 2 - ⟪gradient W z.1, (secL d σ).1⟫_ℝ = 0 → σ = 0 ∧ u = 0) :
    SectionBound W z T := by
  let N : (Fin (d + 1) → ℝ) × ℝ → Phase d × ℝ := fun y =>
    (flow W y.2 (z + secLM d y.1) - (z + secLM d y.1), energyH W (z + secLM d y.1))
  -- the derivative
  let e₁ : (Fin (d + 1) → ℝ) × ℝ →L[ℝ] (Fin (d + 1) → ℝ) := .fst ℝ _ _
  let e₂ : (Fin (d + 1) → ℝ) × ℝ →L[ℝ] ℝ := .snd ℝ _ _
  let A₁ : (Fin (d + 1) → ℝ) × ℝ →L[ℝ] Phase d :=
    e₂.smulRight (hamField W z) + (linFlow W T z).comp ((secLM d).comp e₁) - (secLM d).comp e₁
  let A₂ : (Fin (d + 1) → ℝ) × ℝ →L[ℝ] ℝ :=
    ((2 : ℝ) • innerSL ℝ z.2).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((secLM d).comp e₁)) -
      (innerSL ℝ (gradient W z.1)).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((secLM d).comp e₁))
  have h1 : HasFDerivAt N (A₁.prod A₂) (0, T) := by
    have hs : HasFDerivAt (fun y : (Fin (d + 1) → ℝ) × ℝ => z + secLM d y.1)
        ((secLM d).comp e₁) (0, T) :=
      ((secLM d).hasFDerivAt.comp ((0 : Fin (d + 1) → ℝ), T) hasFDerivAt_fst).const_add z
    have hz0 : z + secLM d (0 : Fin (d + 1) → ℝ) = z := by rw [map_zero, add_zero]
    refine HasFDerivAt.prodMk (HasFDerivAt.sub ?_ hs) ?_
    · have h2 := Dyn.hasFDerivAt_flow (Dyn.isGlobalFlow hW) (Dyn.IsPotential.contDiff_field_one hW)
        T z
      rw [hc] at h2
      have h3 : HasFDerivAt (fun y : (Fin (d + 1) → ℝ) × ℝ => (y.2, z + secLM d y.1))
          (e₂.prod ((secLM d).comp e₁)) (0, T) := e₂.hasFDerivAt.prodMk hs
      have h4 : HasFDerivAt (fun q : ℝ × Phase d => flow W q.1 q.2)
          ((ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight (hamField W z) +
            (fderiv ℝ (flow W T) z).comp (.snd ℝ ℝ (Phase d)))
          ((fun y : (Fin (d + 1) → ℝ) × ℝ => (y.2, z + secLM d y.1)) (0, T)) := by
        simp only [hz0]; exact h2
      have h5 := HasFDerivAt.comp (g := fun q : ℝ × Phase d => flow W q.1 q.2)
        ((0 : Fin (d + 1) → ℝ), T) h4 h3
      exact h5.congr_fderiv rfl
    · have h2 : HasFDerivAt (energyH W) (((2 : ℝ) • innerSL ℝ z.2).comp (.snd ℝ _ _) -
          (innerSL ℝ (gradient W z.1)).comp (.fst ℝ _ _)) z := by
        have h3 := Dyn.hasGradientAt_of_contDiff (Dyn.IsPotential.contDiff_one hW) z.1
        have h4 := (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt
        exact ((h4.comp z hasFDerivAt_snd).sub (h3.comp z hasFDerivAt_fst)).congr_fderiv (by
          ext <;> simp)
      have h4 : HasFDerivAt (energyH W) (((2 : ℝ) • innerSL ℝ z.2).comp (.snd ℝ _ _) -
          (innerSL ℝ (gradient W z.1)).comp (.fst ℝ _ _))
          ((fun y : (Fin (d + 1) → ℝ) × ℝ => z + secLM d y.1) (0, T)) := by
        simp only [hz0]; exact h2
      have h5 := HasFDerivAt.comp (g := energyH W) ((0 : Fin (d + 1) → ℝ), T) h4 hs
      exact h5.congr_fderiv rfl
  have hN0 : N (0, T) = 0 := by
    have h2 : energyH W z = 0 := sub_eq_zero.2 hz
    simp [N, hc, h2]
  -- the derivative is injective
  have h2 : Function.Injective (A₁.prod A₂).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h3 : A₁ y = 0 := congrArg Prod.fst hy
    have h4 : A₂ y = 0 := congrArg Prod.snd hy
    have h5 := hinj y.1 y.2 (by rw [← h3]; simp [A₁, e₁, e₂, secLM_apply]; abel)
      (by rw [← h4]; simp [A₂, e₁, secLM_apply]; ring)
    exact Prod.ext h5.1 h5.2
  obtain ⟨C, hC, h3⟩ := (h1.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 h2)).isInducing).2.exists_pos
  rw [Asymptotics.isBigOWith_iff, Metric.eventually_nhds_iff] at h3
  obtain ⟨ε, hε, h4⟩ := h3
  refine ⟨(2 * C)⁻¹, ε / 2, by positivity, by positivity, fun σ hσ t ht => ?_⟩
  have h5 : ‖((σ, t) : (Fin (d + 1) → ℝ) × ℝ) - (0, T)‖ = max ‖σ‖ |t - T| := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, Real.norm_eq_abs]
  have h6 := h4 (y := (σ, t)) (by
    rw [dist_eq_norm, h5]; exact max_lt (by linarith) (by linarith))
  rw [h5, hN0, sub_zero, Prod.norm_def, Real.norm_eq_abs] at h6
  have h7 : ‖σ‖ + |t - T| ≤ 2 * max ‖σ‖ |t - T| := by
    linarith [le_max_left ‖σ‖ |t - T|, le_max_right ‖σ‖ |t - T|]
  have h8 : max ‖(N (σ, t)).1‖ |(N (σ, t)).2| ≤ ‖(N (σ, t)).1‖ + |(N (σ, t)).2| :=
    max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)
  rw [inv_mul_le_iff₀ (by positivity)]
  change _ ≤ 2 * C * (‖(N (σ, t)).1‖ + |(N (σ, t)).2|)
  calc ‖σ‖ + |t - T| ≤ 2 * (C * max ‖(N (σ, t)).1‖ |(N (σ, t)).2|) := by linarith
    _ ≤ 2 * (C * (‖(N (σ, t)).1‖ + |(N (σ, t)).2|)) := by gcongr
    _ = _ := by ring

/-! ### The linearised equation along the circle -/

section circle

variable (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀)

theorem inner_circ (r₀ t : ℝ) : ⟪circX hd r₀ t, circP hd r₀ t⟫_ℝ = 0 := by
  have h3 := i₀_ne hd
  simp only [circX, circP, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, h3, h3.symm, ite_true, ite_false]
  simp
  ring

include hr

/-- **The linearised equation along the circle.**  `ξ`, `π` solve `ξ' = 2π`, `π' = D∇W(x) ξ`, and
`dH(ξ,π) = 0` at the time `0`.  If the solution returns up to a multiple of the field, then
`x'·ξ`, `p·ξ + x'·π`, `p·π` and the part of `π` outside of the plane vanish at the time `0`. -/
theorem eq_zero_of_kernel {ξ π : ℝ → Pos d} {T u : ℝ} (hT : 0 < T)
    (h1 : ∀ t, HasDerivAt ξ ((2 : ℝ) • π t) t)
    (h2 : ∀ t, HasDerivAt π ((2 * deriv GB r₀) • prj d (ξ t) +
      (4 * deriv (deriv GB) r₀ * ⟪circX hd r₀ t, ξ t⟫_ℝ) • circX hd r₀ t) t)
    (h3 : ⟪circP hd r₀ 0, π 0⟫_ℝ = deriv GB r₀ * ⟪circX hd r₀ 0, ξ 0⟫_ℝ)
    (hX : circX hd r₀ T = circX hd r₀ 0) (hP : circP hd r₀ T = circP hd r₀ 0)
    (hξ : ξ T = ξ 0 - u • (2 : ℝ) • circP hd r₀ 0)
    (hπ : π T = π 0 - u • (2 * deriv GB r₀) • circX hd r₀ 0) :
    ⟪circX hd r₀ 0, ξ 0⟫_ℝ = 0 ∧ ⟪circP hd r₀ 0, ξ 0⟫_ℝ + ⟪circX hd r₀ 0, π 0⟫_ℝ = 0 ∧
      ⟪circP hd r₀ 0, π 0⟫_ℝ = 0 ∧ prj d (π 0) = π 0 := by
  set g₁ := deriv GB r₀ with hg₁
  set g₂ := deriv (deriv GB) r₀ with hg₂
  have hW := isPotential_solo d
  -- the circle solves the equation
  have hc : ∀ t, HasDerivAt (circX hd r₀) ((2 : ℝ) • circP hd r₀ t) t ∧
      HasDerivAt (circP hd r₀) ((2 * g₁) • circX hd r₀ t) t := fun t => by
    have h4 := (Dyn.isGlobalFlow hW).hasDerivAt t (circPt d r₀)
    have e : (fun t => flow (soloW d) t (circPt d r₀)) = fun t => (circX hd r₀ t, circP hd r₀ t) :=
      funext (flow_circ hd hr)
    rw [e, flow_circ hd hr] at h4
    refine ⟨(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t h4,
      HasDerivAt.congr_deriv
        ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t h4) ?_⟩
    change gradient (soloW d) (circX hd r₀ t) = _
    rw [gradient_solo, sqR_circX hd hr, prj_circX]
  have hxx : ∀ t, ⟪circX hd r₀ t, circX hd r₀ t⟫_ℝ = r₀ := fun t => by
    have h4 := sqR_eq (circX hd r₀ t)
    rw [prj_circX, sqR_circX hd hr] at h4
    exact h4.symm
  have hpp : ⟪circP hd r₀ 0, circP hd r₀ 0⟫_ℝ = GB r₀ := by
    rw [circP_zero, inner_smul_left, inner_smul_right]
    have := q_sq hr
    simp
    rw [← this]; ring
  have hxp := inner_circ hd r₀
  have hpx : ∀ t, ⟪circP hd r₀ t, circX hd r₀ t⟫_ℝ = 0 := fun t => by
    rw [real_inner_comm]; exact hxp t
  have hprj : ∀ t (v : Pos d), ⟪circX hd r₀ t, prj d v⟫_ℝ = ⟪circX hd r₀ t, v⟫_ℝ := fun t v => by
    rw [← inner_prj_comm, prj_circX]
  have hprj' : ∀ t (v : Pos d), ⟪circP hd r₀ t, prj d v⟫_ℝ = ⟪circP hd r₀ t, v⟫_ℝ := fun t v => by
    rw [← inner_prj_comm, prj_circP]
  -- conservation of `dH`
  have h4 : ∀ t, ⟪circP hd r₀ t, π t⟫_ℝ - g₁ * ⟪circX hd r₀ t, ξ t⟫_ℝ = 0 := fun t => by
    have h5 : ∀ t, HasDerivAt (fun t => ⟪circP hd r₀ t, π t⟫_ℝ - g₁ * ⟪circX hd r₀ t, ξ t⟫_ℝ)
        0 t := fun t => by
      refine (((hc t).2.inner ℝ (h2 t)).sub
        (((hc t).1.inner ℝ (h1 t)).const_mul g₁)).congr_deriv ?_
      simp only [inner_add_right, inner_smul_left, inner_smul_right, hpx, hprj',
        RCLike.conj_to_real]
      ring
    have h6 := is_const_of_deriv_eq_zero (fun t => (h5 t).differentiableAt)
      (fun t => (h5 t).deriv) t 0
    rw [h6, h3, sub_self]
  -- the variation of `|x'|²`
  have h5 : ∀ t, HasDerivAt (fun t => ⟪circX hd r₀ t, ξ t⟫_ℝ)
      (2 * (⟪circP hd r₀ t, ξ t⟫_ℝ + ⟪circX hd r₀ t, π t⟫_ℝ)) t := fun t => by
    refine ((hc t).1.inner ℝ (h1 t)).congr_deriv ?_
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hK : 0 < 8 * deriv (deriv FB) r₀ := by linarith [hr.conv]
  have h6 : ∀ t, HasDerivAt (fun t => 2 * (⟪circP hd r₀ t, ξ t⟫_ℝ + ⟪circX hd r₀ t, π t⟫_ℝ))
      (√(8 * deriv (deriv FB) r₀) ^ 2 * ⟪circX hd r₀ t, ξ t⟫_ℝ) t := fun t => by
    refine ((((hc t).2.inner ℝ (h1 t)).add ((hc t).1.inner ℝ (h2 t))).const_mul 2).congr_deriv ?_
    rw [Real.sq_sqrt hK.le, deriv_deriv_FB]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, hprj, hxx, RCLike.conj_to_real]
    linear_combination 8 * h4 t
  have h7 := periodic_hyperbolic (Real.sqrt_pos.2 hK).ne' hT h5 h6
    (by
      simp only [hX, hξ, inner_sub_right, inner_smul_right, hxp]; ring)
    (by
      simp only [hX, hP, hξ, hπ, inner_sub_right, inner_smul_right, hxx, hpp]
      linear_combination -4 * u * deriv_GB_r₀ hr)
  -- the other coordinates
  have h8 : ∀ t, HasDerivAt (fun t => π t - prj d (π t)) 0 t := fun t => by
    refine ((h2 t).sub ((prj d).hasFDerivAt.comp_hasDerivAt t (h2 t))).congr_deriv ?_
    simp only [map_add, map_smul, prj_prj, prj_circX, sub_self]
  have h9 : ∀ t, π t - prj d (π t) = π 0 - prj d (π 0) := fun t =>
    is_const_of_deriv_eq_zero (fun t => (h8 t).differentiableAt) (fun t => (h8 t).deriv) t 0
  have h10 : ∀ t, HasDerivAt (fun t => ξ t - prj d (ξ t) - t • (2 : ℝ) • (π 0 - prj d (π 0)))
      0 t := fun t => by
    refine (((h1 t).sub ((prj d).hasFDerivAt.comp_hasDerivAt t (h1 t))).sub
      ((hasDerivAt_id t).smul_const _)).congr_deriv ?_
    rw [map_smul, ← smul_sub, h9, one_smul, sub_self]
  have h11 := is_const_of_deriv_eq_zero (fun t => (h10 t).differentiableAt)
    (fun t => (h10 t).deriv) T 0
  simp only [hξ, map_sub, map_smul, prj_circP, zero_smul, sub_zero] at h11
  have h12 : T • (2 : ℝ) • (π 0 - prj d (π 0)) = 0 := by
    have h13 := sub_eq_zero.2 h11
    rw [← neg_eq_zero, ← h13]
    abel
  have h13 : π 0 - prj d (π 0) = 0 := by
    rw [smul_smul] at h12
    exact (smul_eq_zero.1 h12).resolve_left (by positivity)
  refine ⟨h7.1, by linarith [h7.2], ?_, (sub_eq_zero.1 h13).symm⟩
  have := h4 0
  rw [h7.1] at this
  linarith

end circle

end R12

open R12

/-- X4, T6.  The circles are non-degenerate. -/
theorem sectionBound_circle (hd : 2 ≤ d) {r₁ r₀ : ℝ} (hr : IsShape r₁ r₀) :
    SectionBound (soloW d) (circPt d r₀) (circT r₀) := by
  have hW := isPotential_solo d
  have hf := Dyn.isGlobalFlow hW
  obtain ⟨hz, hc, -⟩ := circPt_closed hd hr
  have h0 := r₀_pos hr
  have hs0 := Real.sqrt_pos.2 h0
  have hq0 := q_pos hr
  have hT : 0 < circT r₀ :=
    div_pos (mul_pos Real.pi_pos h0) (Real.sqrt_pos.2 (FB_pos hr))
  refine sectionBound_of_injective hW hz hc fun σ u h1 h2 => ?_
  have hz1 := circPt_eq hd r₀
  have hx0 : gradient (soloW d) (circPt d r₀).1 = (2 * deriv GB r₀) • circX hd r₀ 0 := by
    rw [hz1, gradient_solo, sqR_circX hd hr, prj_circX]
  -- the solution of the linearised equation
  let M : ℝ → Phase d := fun t => linFlow (soloW d) t (circPt d r₀) (secL d σ)
  have hM : ∀ t, HasDerivAt M (fderiv ℝ (hamField (soloW d)) (flow (soloW d) t (circPt d r₀))
      (M t)) t := fun t => by
    have h3 := Dyn.hasDerivAt_fderiv_flow hf
      (by exact_mod_cast Dyn.IsPotential.contDiff_field hW 2) t (circPt d r₀)
    exact (ContinuousLinearMap.apply ℝ (Phase d) (secL d σ)).hasFDerivAt.comp_hasDerivAt t h3
  have hD : ∀ t (v : Phase d), fderiv ℝ (hamField (soloW d)) (flow (soloW d) t (circPt d r₀)) v =
      ((2 : ℝ) • v.2, (2 * deriv GB r₀) • prj d v.1 +
        (4 * deriv (deriv GB) r₀ * ⟪circX hd r₀ t, v.1⟫_ℝ) • circX hd r₀ t) := fun t v => by
    rw [flow_circ hd hr]
    have h3 := (hasFDerivAt_gradient_solo (circX hd r₀ t)).comp
      (circX hd r₀ t, circP hd r₀ t) hasFDerivAt_fst
    have h4 : HasFDerivAt (hamField (soloW d)) _ (circX hd r₀ t, circP hd r₀ t) :=
      (hasFDerivAt_snd.const_smul (2 : ℝ)).prodMk h3
    rw [h4.fderiv, sqR_circX hd hr, prj_circX]
    simp
  have hM0 : M 0 = secL d σ := by
    have h3 : flow (soloW d) 0 = id := funext hf.zero
    simp only [M, linFlow, h3, fderiv_id]
    rfl
  have hMT : M (circT r₀) = secL d σ - u • hamField (soloW d) (circPt d r₀) := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h1]; simp only [M]; abel
  have hper := hc
  rw [flow_circ hd hr, hz1] at hper
  have hP0 : (circPt d r₀).2 = circP hd r₀ 0 := by rw [hz1]
  obtain ⟨k1, k2, k3, k4⟩ := eq_zero_of_kernel hd hr (ξ := fun t => (M t).1) (π := fun t => (M t).2)
    (T := circT r₀) (u := u) hT
    (fun t => by have h3 := (hM t).fst; rwa [hD] at h3)
    (fun t => by have h3 := (hM t).snd; rwa [hD] at h3)
    (by
      rw [hM0, ← hP0]
      rw [hx0, inner_smul_left, RCLike.conj_to_real] at h2
      linarith)
    (congrArg Prod.fst hper) (congrArg Prod.snd hper)
    (by simp only [hMT, hM0, hamField, hP0]; rfl)
    (by simp only [hMT, hM0, hamField, hx0]; rfl)
  simp only [hM0] at k1 k2 k3 k4
  -- the coordinates of `σ`
  have c0 : (secL d σ).1 (i₀ hd) = σ 0 := rfl
  have c1 : (secL d σ).1 (i₁ hd) = 0 := rfl
  rw [circX_zero, inner_smul_left, EuclideanSpace.inner_single_left, c0] at k1
  rw [circX_zero, circP_zero, inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, c1] at k2
  rw [circP_zero, inner_smul_left, EuclideanSpace.inner_single_left] at k3
  simp only [map_one, one_mul, RCLike.conj_to_real, mul_zero, zero_add, mul_eq_zero, hs0.ne',
    hq0.ne', false_or] at k1 k2 k3
  have hσ : σ = 0 := by
    funext j
    refine Fin.cases k1 (fun i => ?_) j
    change (secL d σ).2 i = 0
    by_cases hi : (i : ℕ) < 2
    · by_cases hi0 : (i : ℕ) = 0
      · rw [show i = i₀ hd from Fin.ext hi0]; exact k2
      · rw [show i = i₁ hd from Fin.ext (by simp only [i₁]; omega)]; exact k3
    · rw [← k4, prj_apply, ite_eq_right hi]
  refine ⟨hσ, ?_⟩
  have h3 : secL d σ = 0 := by rw [hσ, ← secLM_apply, map_zero]
  rw [h3, map_zero, sub_zero, zero_add] at h1
  have h4 : u • (2 : ℝ) • (circPt d r₀).2 = 0 := congrArg Prod.snd (congrArg Prod.swap h1)
  rw [smul_smul, hP0, circP_zero, smul_smul] at h4
  have h5 := (smul_eq_zero.1 h4).resolve_right (by simp)
  have h6 : √(FB r₀ / r₀) ≠ 0 := hq0.ne'
  simpa [h6] using h5

end NextOrder.Fourth.Rods

module

public import NextOrder.Returns.ReturnLimit

/-!
# One arrival: the phase, the position, and the limit on the scale `√h` in time (package C2)

Let `z = (y,ξ₀)` be on the energy shell, `z₁ = Φ^τ z = (x,p)`, and `s = τ + √h t'`.  This is
`Ret.return_limit` without the condition `Φ^τ z = z`: the lemmas on the phase and on the position
near a return are used at the end point `z₁`, for the return at the time `0`.

* `orbInt_add`: integrals along the orbit from `z` are additive in the time;
* `phase_arrival`: `δ_s + p_s·(x - q_s) = δ_τ - h t'² p·∇W(x) + o(h)`, `δ_s = ∫_0^s 2W(q)`;
* `tendsto_position_arrival`: `h^{-1/2}(x - q_s) → -2t'p`;
* `arrival_limit`: `e^{-iδ_τ/h} h^{d/4} ⟨f₁(hD)δ_x, e^{-isH/h} f₂(hD) U_z g_η⟩ →
  conj(f₁(p)) f₂(ξ₀) e^{i∫V} e^{-it'² p·∇W(x)} G_{τ,η}(-2t'p)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.C2

variable {d : ℕ} {W V : Pos d → ℝ}

/-- Integrals along an orbit are additive in the time. -/
theorem orbInt_add (hW : IsPotential W) {F : Pos d → ℝ} (hF : Continuous F) (z : Phase d)
    (τ s : ℝ) : orbInt W F z (τ + s) = orbInt W F z τ + orbInt W F (flow W τ z) s := by
  have hc : Continuous fun s => F (flow W s z).1 :=
    hF.comp (continuous_fst.comp (Dyn.continuous_flow_left hW z))
  have h1 : orbInt W F (flow W τ z) s = ∫ u in τ..τ + s, F (flow W u z).1 := by
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := s)
      (fun u => F (flow W u z).1) τ
    rw [zero_add, add_comm s τ] at h2
    rw [← h2, orbInt]
    simp only [(Dyn.isGlobalFlow hW).add]
  rw [h1, orbInt, orbInt]
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

/-- The flow after the arrival. -/
theorem flow_after (hW : IsPotential W) (z : Phase d) (τ s : ℝ) :
    flow W (0 + s) (flow W τ z) = flow W (τ + s) z := by
  rw [zero_add, add_comm τ s, (Dyn.isGlobalFlow hW).add]

/-- The phase near an arrival, on the scale `√h` in time. -/
theorem phase_arrival {v₀ B : ℝ} (hW : Pots W V v₀ B) {z : Phase d} (hz : z ∈ shell W)
    (τ t' : ℝ) :
    Tendsto (fun h : ℝ => (orbInt W (fun x => 2 * W x) z (τ + √h * t') -
        orbInt W (fun x => 2 * W x) z τ +
        ⟪(flow W (τ + √h * t') z).2, (flow W τ z).1 - (flow W (τ + √h * t') z).1⟫_ℝ) / h)
      (𝓝[>] 0) (𝓝 (-(t' ^ 2 * ⟪(flow W τ z).2, gradient W (flow W τ z).1⟫_ℝ))) := by
  have hP := hW.isPotential
  have hWc : Continuous fun x => 2 * W x := by have := hP.smooth.continuous; fun_prop
  refine (Ret.phase_return hW ((Dyn.flow_mem_shell hP τ z).2 hz)
    ((Dyn.isGlobalFlow hP).zero (flow W τ z)) t').congr fun h => ?_
  rw [flow_after hP, orbInt_add hP hWc z τ, zero_add]
  simp only [orbInt, intervalIntegral.integral_same, sub_zero, add_sub_cancel_left]

/-- Near an arrival the position moves with the velocity `2p`. -/
theorem tendsto_position_arrival (hW : IsPotential W) (z : Phase d) (τ t' : ℝ) :
    Tendsto (fun h : ℝ => (√h)⁻¹ • ((flow W τ z).1 - (flow W (τ + √h * t') z).1)) (𝓝[>] 0)
      (𝓝 (-(2 * t') • (flow W τ z).2)) := by
  refine (Ret.tendsto_position hW ((Dyn.isGlobalFlow hW).zero (flow W τ z)) t').congr fun h => ?_
  rw [flow_after hW]

/-- **The limit at one arrival**, on the scale `√h` in time. -/
theorem arrival_limit {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {z : Phase d} (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r)
    (τ : ℝ) (η : Pos d) (t' : ℝ) :
    Tendsto (fun h : ℝ => cexp (-(I * ((orbInt W (fun x => 2 * W x) z τ / h : ℝ) : ℂ))) *
        ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h (flow W τ z).1 f₁, Ug h C.m (fun x => W x + h * V x)
          (-(τ + √h * t')) (pkf h z f₂ (gau0 η))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (conj (f₁ (flow W τ z).2) * f₂ z.2 * cexp (I * (orbInt W V z τ : ℂ)) *
        cexp (-(I * ((t' ^ 2 * ⟪(flow W τ z).2, gradient W (flow W τ z).1⟫_ℝ : ℝ) : ℂ))) *
        gau (r τ) (cornerP (linFlow W τ z)) (cornerR (linFlow W τ z)) η
          (-(2 * t') • (flow W τ z).2))) := by
  have hP := hW.isPotential
  have hflow := Dyn.continuous_flow_left hP z
  have hsympl (s : ℝ) : IsSympl (linFlow W s z) := Dyn.isSympl_linFlow hP s z
  have hst := Ret.tendsto_time τ t'
  have hpos := tendsto_position_arrival hP z τ t'
  have hph := phase_arrival hW hz τ t'
  have k1 : Tendsto (fun h : ℝ => (flow W (τ + √h * t') z).2) (𝓝[>] 0) (𝓝 (flow W τ z).2) :=
    ((continuous_snd.comp hflow).tendsto τ).comp hst
  set z₁ : Phase d := flow W τ z
  -- the explicit part converges
  have hmain : Tendsto (fun h : ℝ => conj (f₁ z₁.2) * f₂ z.2 *
      cexp (I * (orbInt W V z (τ + √h * t') : ℂ)) *
      cexp (I * (((orbInt W (fun x => 2 * W x) z (τ + √h * t') -
        orbInt W (fun x => 2 * W x) z τ +
        ⟪(flow W (τ + √h * t') z).2, z₁.1 - (flow W (τ + √h * t') z).1⟫_ℝ) / h : ℝ) : ℂ)) *
      gau (r (τ + √h * t')) (cornerP (linFlow W (τ + √h * t') z))
        (cornerR (linFlow W (τ + √h * t') z)) η
          ((√h)⁻¹ • (z₁.1 - (flow W (τ + √h * t') z).1))) (𝓝[>] 0)
      (𝓝 (conj (f₁ z₁.2) * f₂ z.2 * cexp (I * (orbInt W V z τ : ℂ)) *
        cexp (I * ((-(t' ^ 2 * ⟪z₁.2, gradient W z₁.1⟫_ℝ) : ℝ) : ℂ)) *
        gau (r τ) (cornerP (linFlow W τ z)) (cornerR (linFlow W τ z)) η
          (-(2 * t') • z₁.2))) := by
    refine Tendsto.mul (Tendsto.mul (tendsto_const_nhds.mul ?_) ?_) ?_
    · have : Continuous fun s => cexp (I * (orbInt W V z s : ℂ)) := by
        have := Ret.continuous_orbInt hP hW.V_smooth.continuous z
        fun_prop
      exact (this.tendsto τ).comp hst
    · have : Continuous fun a : ℝ => cexp (I * (a : ℂ)) := by fun_prop
      exact (this.tendsto _).comp hph
    · have hlin : Continuous fun s => linFlow W s z :=
        (Dyn.continuous_orbPath hP).comp (by fun_prop : Continuous fun t : ℝ => (z, t))
      have hc : Continuous fun q : ℝ × Pos d => gau (r q.1) (cornerP (linFlow W q.1 z))
          (cornerR (linFlow W q.1 z)) η q.2 :=
        Ret.continuous_gau_param (r := fun q : ℝ × Pos d => r q.1)
          (P := fun q : ℝ × Pos d => cornerP (linFlow W q.1 z))
          (R := fun q : ℝ × Pos d => cornerR (linFlow W q.1 z)) (η := fun _ => η)
          (y := fun q : ℝ × Pos d => q.2) (hr.continuous.comp continuous_fst)
          (fun q => Ret.isRootAlong_ne_zero hr hsympl q.1)
          (fun i j => (Ret.continuous_cornerP_apply i j).comp (hlin.comp continuous_fst))
          (fun i j => (Ret.continuous_cornerR_apply i j).comp (hlin.comp continuous_fst))
          (fun q => (hsympl q.1).isLagr.isUnit) continuous_const continuous_snd
      exact (hc.tendsto (τ, -(2 * t') • z₁.2)).comp (hst.prodMk_nhds hpos)
  -- the error
  obtain ⟨E, hE, hb⟩ := Ret.exists_bound_linFlow hP hr (|τ| + |t'|) ‖η‖
  obtain ⟨A, hA⟩ := Ret.inner_pt_pk_gauS f₁ E
  have herr : Tendsto (fun h : ℝ => h ^ (d / 4 : ℝ) * ‖⟪pt h z₁.1 f₁,
      Ug h C.m (fun x => W x + h * V x) (-(τ + √h * t')) (pkf h z f₂ (gau0 η)) -
        (f₂ z.2 * cexp (I * ((orbInt W (fun x => 2 * W x) z (τ + √h * t') / h +
          orbInt W V z (τ + √h * t') : ℝ) : ℂ))) • pk h (flow W (τ + √h * t') z)
            (gauS (r (τ + √h * t')) (cornerP (linFlow W (τ + √h * t') z))
              (cornerR (linFlow W (τ + √h * t') z)) η)⟫_ℂ‖ +
        ‖f₂ z.2‖ * (A * (‖(flow W (τ + √h * t') z).2 - z₁.2‖ + √h))) (𝓝[>] 0) (𝓝 0) := by
    have k2 : Tendsto (fun h : ℝ => ‖(flow W (τ + √h * t') z).2 - z₁.2‖ + √h) (𝓝[>] 0)
        (𝓝 0) := by
      simpa using (k1.sub_const z₁.2).norm.add
        (Ret.tendsto_sqrt_right.mono_right nhdsWithin_le_nhds)
    simpa using (Ret.return_replace C hW f₁ f₂ hz hr z₁.1 τ η t').add
      ((k2.const_mul A).const_mul ‖f₂ z.2‖)
  -- conclusion
  rw [show -(I * ((t' ^ 2 * ⟪z₁.2, gradient W z₁.1⟫_ℝ : ℝ) : ℂ)) =
    I * ((-(t' ^ 2 * ⟪z₁.2, gradient W z₁.1⟫_ℝ) : ℝ) : ℂ) by push_cast; ring]
  refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun h => dist_nonneg) ?_ herr)).2 hmain
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with h hh hh1
  have hh : 0 < h := hh
  have hs : |τ + √h * t'| ≤ |τ| + |t'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hh1)
  set s := τ + √h * t'
  obtain ⟨b1, b2, b3⟩ := hb s hs
  have h1 := hA (r s) _ _ η (hsympl s).isLagr (hr.sq s) b1 b2 b3 hE h hh z₁.1 z₁.2 (flow W s z)
  set G := gauS (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η
  set u := Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η))
  set δ₀ := orbInt W (fun x => 2 * W x) z τ
  set δ := orbInt W (fun x => 2 * W x) z s
  set ν := orbInt W V z s
  set g := gau (r s) (cornerP (linFlow W s z)) (cornerR (linFlow W s z)) η
    ((√h)⁻¹ • (z₁.1 - (flow W s z).1))
  set b := ⟪(flow W s z).2, z₁.1 - (flow W s z).1⟫_ℝ
  have e1 : cexp (I * (((δ - δ₀ + b) / h : ℝ) : ℂ)) * cexp (I * (ν : ℂ)) =
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * cexp (I * ((δ / h + ν : ℝ) : ℂ)) *
        cexp (I * ((b / h : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have e2 : cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * ((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
        ⟪pt h z₁.1 f₁, u⟫_ℂ - conj (f₁ z₁.2) * f₂ z.2 * cexp (I * (ν : ℂ)) *
          cexp (I * (((δ - δ₀ + b) / h : ℝ) : ℂ)) * g =
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
        ⟪pt h z₁.1 f₁, u - (f₂ z.2 * cexp (I * ((δ / h + ν : ℝ) : ℂ))) •
          pk h (flow W s z) G⟫_ℂ) +
      cexp (-(I * ((δ₀ / h : ℝ) : ℂ))) * cexp (I * ((δ / h + ν : ℝ) : ℂ)) * (f₂ z.2 *
        (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) * ⟪pt h z₁.1 f₁, pk h (flow W s z) G⟫_ℂ -
          cexp (I * ((b / h : ℝ) : ℂ)) * (conj (f₁ z₁.2) * g))) := by
    rw [inner_sub_right, inner_smul_right]
    linear_combination (-(conj (f₁ z₁.2) * f₂ z.2 * g)) * e1
  have n1 (a : ℝ) : ‖cexp (I * (a : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have n2 : ‖cexp (-(I * ((δ₀ / h : ℝ) : ℂ)))‖ = 1 := by
    rw [← mul_neg, ← ofReal_neg, n1]
  rw [dist_eq_norm, e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2, one_mul, one_mul, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

end NextOrder.OneTheorem.C2

module

public import NextOrder.Fourth.Stub.R7
public import NextOrder.Fourth.Rods.ToolsPackets

/-!
# The limit of the matrix elements at a closed point

Node T4b of `notes/plan4/PERIODIC.md`.  For fixed `(ζ,u)` and `h → 0` the matrix element
`⟨U_{z+√hζ} g, e^{-i(T+√hu)H/h} U_{z+√hζ} g⟩`, times `e^{-iS/h}`, tends to `e^{i∫V} matLim(ζ,u)`.

* `inner_pk_pk`: the scalar product of two packets as an integral over the profile variable;
* `tendsto_second`: Taylor's formula of order two at a critical point;
* `tendsto_displacement`: `(Φ^{T+δu}(z+δζ) - (z+δζ))/δ → (dΦ^T-1)ζ + uX`;
* `continuousAt_profile`: the integral over the profile variable is continuous in the initial point,
  the time and the displacement.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R8

/-! ### The scalar product of two packets -/

/-- `⟨U_z v, U_{z'} w⟩ = e^{ip'·(q-q')/h} ∫ conj(v(y)) e^{i(p'-p)·y/√h} w(y-(q'-q)/√h) dy`. -/
theorem inner_pk_pk {h : ℝ} (hh : 0 < h) (z z' : Phase d) (v w : 𝓢(Pos d, ℂ)) :
    ⟪pk h z v, pk h z' w⟫_ℂ = cexp (I * ((⟪z'.2, z.1 - z'.1⟫_ℝ / h : ℝ) : ℂ)) *
      ∫ y : Pos d, conj (v y) * cexp (I * ((⟪(√h)⁻¹ • (z'.2 - z.2), y⟫_ℝ : ℝ) : ℂ)) *
        w (y - (√h)⁻¹ • (z'.1 - z.1)) := by
  have ha : 0 < √h := Real.sqrt_pos.2 hh
  have hs : √h * √h = h := Real.mul_self_sqrt hh.le
  rw [pk, pk, Op.inner_toLp]
  let G : Pos d → ℂ := fun y => cexp (I * ((⟪z'.2, z.1 - z'.1⟫_ℝ / h : ℝ) : ℂ)) *
    (conj (v y) * cexp (I * ((⟪(√h)⁻¹ • (z'.2 - z.2), y⟫_ℝ : ℝ) : ℂ)) *
        w (y - (√h)⁻¹ • (z'.1 - z.1)))
  have h1 : ∀ x, conj (pkt (cen h z) v x) * pkt (cen h z') w x =
      (((√h ^ d)⁻¹ : ℝ) : ℂ) * G ((√h)⁻¹ • (x - z.1)) := fun x => by
    have e2 : ((√h ^ d)⁻¹ : ℝ) = √h ^ (-(d / 2 : ℝ)) * √h ^ (-(d / 2 : ℝ)) := by
      rw [← Real.rpow_add ha, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]
      congr 1; ring
    have e3 : (√h)⁻¹ • (x - z.1) - (√h)⁻¹ • (z'.1 - z.1) = (√h)⁻¹ • (x - z'.1) := by
      rw [← smul_sub]; congr 1; abel
    have e4 : conj (cexp (I * ((⟪z.2, x - z.1⟫_ℝ / (√h * √h) : ℝ) : ℂ))) *
        cexp (I * ((⟪z'.2, x - z'.1⟫_ℝ / (√h * √h) : ℝ) : ℂ)) =
        cexp (I * ((⟪z'.2, z.1 - z'.1⟫_ℝ / h : ℝ) : ℂ)) *
          cexp (I * ((⟪(√h)⁻¹ • (z'.2 - z.2), (√h)⁻¹ • (x - z.1)⟫_ℝ : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_mul, conj_I, conj_ofReal,
        neg_mul, neg_add_eq_sub, ← mul_sub, ← mul_add, ← ofReal_sub, ← ofReal_add]
      congr 3
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, hs,
        show x - z'.1 = (x - z.1) + (z.1 - z'.1) by abel, inner_add_right, inner_sub_left]
      ring
    simp only [G]
    rw [Op.pkt_apply (c := cen h z) ha, Op.pkt_apply (c := cen h z') ha, map_mul, map_mul,
      conj_ofReal, e2, ofReal_mul, e3]
    simp only [cen]
    linear_combination (((√h ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) * ((√h ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
      conj (v ((√h)⁻¹ • (x - z.1))) * w ((√h)⁻¹ • (x - z'.1))) * e4
  simp_rw [h1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => G ((√h)⁻¹ • x)) z.1,
    Measure.integral_comp_inv_smul_of_nonneg _ _ ha.le, finrank_euclideanSpace_fin, real_smul,
    ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), ofReal_one, one_mul,
    integral_const_mul]

/-! ### The phase and the displacement -/

/-- Taylor's formula of order two at a critical point. -/
theorem tendsto_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : E} (h0 : fderiv ℝ f x = 0) (e : E) :
    Tendsto (fun δ : ℝ => (f (x + δ • e) - f x) / δ ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) x e e / 2)) := by
  let g : ℝ → ℝ := fun δ => f (x + δ • e)
  have hl : ∀ δ : ℝ, HasDerivAt (fun δ : ℝ => x + δ • e) e δ := fun δ => by
    simpa using ((hasDerivAt_id δ).smul_const e).const_add x
  have hg : ContDiff ℝ 2 g := (hf.of_le (by norm_cast)).comp (by fun_prop)
  have h1 : ∀ δ, HasDerivAt g (fderiv ℝ f (x + δ • e) e) δ := fun δ =>
    ((hf.differentiable (by simp) (x + δ • e)).hasFDerivAt).comp_hasDerivAt δ (hl δ)
  have d1 : deriv g = fun δ => fderiv ℝ f (x + δ • e) e := funext fun δ => (h1 δ).deriv
  have h2 : HasDerivAt (fun δ : ℝ => fderiv ℝ f (x + δ • e) e)
      (fderiv ℝ (fderiv ℝ f) x e e) 0 := by
    have hf' : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero
    have k : HasDerivAt (fun δ : ℝ => fderiv ℝ f (x + δ • e)) (fderiv ℝ (fderiv ℝ f) x e) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) (f := fun δ : ℝ => x + δ • e) (0 : ℝ) ?_
        (hl 0)
      rw [zero_smul, add_zero]; exact (hf' x).hasFDerivAt
    simpa using k.clm_apply (hasDerivAt_const (0 : ℝ) e)
  have d2 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) x e e := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1]; exact h2.deriv
  have h3 := (taylor_isLittleO_univ (x₀ := 0) hg).tendsto_div_nhds_zero
  have h4 : Tendsto (fun δ : ℝ => (g δ - taylorWithinEval g 2 univ 0 δ) / (δ - 0) ^ 2 +
      fderiv ℝ (fderiv ℝ f) x e e / 2) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ f) x e e / 2)) := by
    simpa using (h3.mono_left nhdsWithin_le_nhds).add_const (fderiv ℝ (fderiv ℝ f) x e e / 2)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ : δ ≠ 0 := ne_of_gt hδ
  have h5 : taylorWithinEval g 2 univ 0 δ = f x + δ ^ 2 * (fderiv ℝ (fderiv ℝ f) x e e / 2) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ]
    rw [show (1 + 1 : ℕ) = 2 from rfl, d2, zero_add, iteratedDeriv_one, d1]
    simp [g, h0]
    ring
  rw [h5, sub_zero]
  simp only [g]
  field_simp
  ring

/-- The displacement along the flow, for the initial point `z + δζ` and the time `T + δu`. -/
theorem tendsto_displacement {W : Pos d → ℝ} (hW : IsPotential W) {z : Phase d} {T : ℝ}
    (hT : flow W T z = z) (ζ : Phase d) (u : ℝ) :
    Tendsto (fun δ : ℝ => δ⁻¹ • (flow W (T + δ * u) (z + δ • ζ) - (z + δ • ζ))) (𝓝[>] 0)
      (𝓝 (linFlow W T z ζ - ζ + u • hamField W z)) := by
  have hl : HasDerivAt (fun δ : ℝ => (T + δ * u, z + δ • ζ)) (u, ζ) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add T
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
  have hC1 : ContDiff ℝ (1 + 1) W := hW.smooth.of_le (by norm_cast)
  have h1 := Dyn.hasFDerivAt_flow (Dyn.isGlobalFlow hW) (Dyn.contDiff_hamField hC1) T z
  have h2 : HasDerivAt (fun δ : ℝ => flow W (T + δ * u) (z + δ • ζ))
      (u • hamField W z + linFlow W T z ζ) 0 := by
    have h3 := HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × Phase d => flow W q.1 q.2)
      (f := fun δ : ℝ => (T + δ * u, z + δ • ζ)) (0 : ℝ) (by simpa using h1) hl
    refine h3.congr_deriv ?_
    simp [linFlow, hT]
  have h4 : HasDerivAt (fun δ : ℝ => z + δ • ζ) ζ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
  have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 (h2.sub h4)).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun a ha => ne_of_gt ha)
  rw [show linFlow W T z ζ - ζ + u • hamField W z = u • hamField W z + linFlow W T z ζ - ζ by abel]
  refine h5.congr fun δ => ?_
  simp [hT]

/-! ### Continuity of the integral over the profile variable -/

/-- The integral over the profile variable: `∫ e^{-|y|²/2 + iw_p·y} G(y-w_q) dy`, `G` the Gaussian
of the linearised flow with the initial point `a.1` and the time `a.2`. -/
def profile (W : Pos d → ℝ) (r : Phase d → ℝ → ℂ) (a : Phase d × ℝ) (w : Phase d) : ℂ :=
  ∫ x : Pos d, cexp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ) + I * ((⟪w.2, x⟫_ℝ : ℝ) : ℂ)) *
    gau (r a.1 a.2) (cornerP (linFlow W a.2 a.1)) (cornerR (linFlow W a.2 a.1)) 0 (x - w.1)

theorem continuous_linFlow {W : Pos d → ℝ} (hW : IsPotential W) :
    Continuous fun a : Phase d × ℝ => linFlow W a.2 a.1 :=
  (Dyn.continuous_fderiv_flow (Dyn.isGlobalFlow hW)
    (Dyn.contDiff_hamField (hW.smooth.of_le (by norm_cast)))).comp continuous_swap

theorem continuousAt_profile {W : Pos d → ℝ} (hW : IsPotential W) {r : Phase d → ℝ → ℂ}
    (hr : ∀ z, IsRootAlong (fun t => linFlow W t z) (r z)) (a : Phase d × ℝ) (w : Phase d) :
    ContinuousAt (fun q : (Phase d × ℝ) × Phase d => profile W r q.1 q.2) (a, w) := by
  have cM := continuous_linFlow hW
  have cr := continuous_root hW hr
  have hs : ∀ a : Phase d × ℝ, IsSympl (linFlow W a.2 a.1) := fun a => Dyn.isSympl_linFlow hW _ _
  have h0 : ∀ a : Phase d × ℝ, r a.1 a.2 ≠ 0 := fun a =>
    Ret.isRootAlong_ne_zero (hr a.1) (fun t => Dyn.isSympl_linFlow hW t a.1) a.2
  obtain ⟨A, hA, hb⟩ := Ret.exists_bound_path (isCompact_closedBall a 1) cM.continuousOn
    cr.continuousOn (fun x _ => h0 x) 0
  obtain ⟨c, D, hc, hD, hdec⟩ := Ret.gau_decay d A
  have hg : Continuous fun q : ((Phase d × ℝ) × Phase d) × Pos d =>
      cexp (-((‖q.2‖ ^ 2 / 2 : ℝ) : ℂ) + I * ((⟪q.1.2.2, q.2⟫_ℝ : ℝ) : ℂ)) *
        gau (r q.1.1.1 q.1.1.2) (cornerP (linFlow W q.1.1.2 q.1.1.1))
          (cornerR (linFlow W q.1.1.2 q.1.1.1)) 0 (q.2 - q.1.2.1) := by
    have c1 : Continuous fun q : ((Phase d × ℝ) × Phase d) × Pos d => q.1.1 := by fun_prop
    refine Continuous.mul (by fun_prop) ?_
    exact Ret.continuous_gau_param (r := fun q : ((Phase d × ℝ) × Phase d) × Pos d =>
        r q.1.1.1 q.1.1.2) (P := fun q => cornerP (linFlow W q.1.1.2 q.1.1.1))
      (R := fun q => cornerR (linFlow W q.1.1.2 q.1.1.1)) (η := fun _ => 0)
      (y := fun q => q.2 - q.1.2.1) (cr.comp c1) (fun q => h0 q.1.1)
      (fun i j => (Ret.continuous_cornerP_apply i j).comp (cM.comp c1))
      (fun i j => (Ret.continuous_cornerR_apply i j).comp (cM.comp c1))
      (fun q => (hs q.1.1).isLagr.isUnit) continuous_const (by fun_prop)
  refine continuousAt_of_dominated (bound := fun x : Pos d => ‖gau0 (d := d) 0 x‖ * D)
    (.of_forall fun q => (hg.comp (Continuous.prodMk_right q)).aestronglyMeasurable) ?_
    ((gau0 0).integrable.norm.mul_const D)
    (.of_forall fun x => (hg.comp (Continuous.prodMk_left x)).continuousAt)
  have hball : ∀ᶠ q : (Phase d × ℝ) × Phase d in 𝓝 (a, w), q.1 ∈ Metric.closedBall a 1 :=
    continuousAt_fst.eventually (Metric.closedBall_mem_nhds a one_pos)
  filter_upwards [hball] with q hq
  refine .of_forall fun x => ?_
  obtain ⟨b1, b2, b3⟩ := hb q.1 hq
  rw [norm_mul]
  refine mul_le_mul (le_of_eq ?_) ((hdec _ _ _ 0 (hs q.1).isLagr ((hr q.1.1).sq q.1.2) b1 b2 b3
    (by simpa using hA) _).trans (mul_le_of_le_one_right hD ?_)) (norm_nonneg _) (norm_nonneg _)
  · rw [Ret.gau0_apply, Complex.norm_exp, Complex.norm_exp]
    simp
  · rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖x - q.2.1‖]

/-- `∫_0^t V` along the orbit is jointly continuous in the initial point and the time. -/
theorem continuous_orbInt {W V : Pos d → ℝ} (hW : IsPotential W) (hV : Continuous V) :
    Continuous fun a : Phase d × ℝ => orbInt W V a.1 a.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (a : Phase d × ℝ) s => V (flow W s a.1).1) ?_ continuous_snd
  exact hV.comp (continuous_fst.comp ((Dyn.isGlobalFlow hW).cont.comp
    (by fun_prop : Continuous fun x : (Phase d × ℝ) × ℝ => (x.2, x.1.1))))

end R8

/-! ### The limit -/

open R8 in
/-- T4b.  **The limit at a closed point**, for all displacements `√h ζ` and times `T + √h u`. -/
theorem matrix_limit {v₀ B : ℝ} {W V : Pos d → ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {z : Phase d}
    (hz : z ∈ shell W) {T : ℝ} (hT : flow W T z = z) {r : ℝ → ℂ}
    (hr : IsRootAlong (fun t => linFlow W t z) r) (ζ : Phase d) (u : ℝ) :
    Tendsto (fun h : ℝ => cexp (-(I * ((act W T z / h : ℝ) : ℂ))) *
      ⟪pk h (z + √h • ζ) (gau0 0), Ug h C.m (fun x => W x + h * V x) (-(T + √h * u))
        (pk h (z + √h • ζ) (gau0 0))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (cexp (I * (orbInt W V z T : ℂ)) * matLim W z T (r T) (ζ, u))) := by
  have hP := hW.isPotential
  have hsym : ∀ t z, IsSympl (linFlow W t z) := fun t z => Dyn.isSympl_linFlow hP t z
  have cH : Continuous (fderiv ℝ (hamField W)) :=
    (Dyn.contDiff_hamField (hP.smooth.of_le (by norm_cast))).continuous_fderiv one_ne_zero
  -- one root for all initial points
  choose R hR using fun z : Phase d =>
    Ret.exists_isRootAlong (M := fun t => linFlow W t z)
      (Dyn.isRootPath_orbPath hP z).hasDerivAt
      ((cH.comp (Dyn.continuous_flow_left hP z)).clm_comp ((continuous_linFlow hP).comp
          (Continuous.prodMk_right z))) (Dyn.orbPath_zero hP z) (fun t => hsym t z)
  have hRr : R z = r := Ret.isRootAlong_unique (fun t => hsym t z) (hR z) hr
  obtain ⟨hf, hcrit⟩ := phaseF_critical hP hz hT
  have hE : energyH W z = 0 := by
    have : ‖z.2‖ ^ 2 = W z.1 := hz
    rw [energyH, this, sub_self]
  have hph : phaseF W (z, T) = act W T z := by simp [phaseF, actG, hT, hE]
  -- the point and the time that move
  let y : ℝ → Phase d × ℝ := fun h => (z + √h • ζ, T + √h * u)
  have hy : ∀ h, y h = (z, T) + √h • (ζ, u) := fun h => rfl
  let w : ℝ → Phase d := fun h => (√h)⁻¹ • (flow W (y h).2 (y h).1 - (y h).1)
  let w₀ : Phase d := linFlow W T z ζ - ζ + u • hamField W z
  have hyc : Continuous y := by fun_prop
  have hyt : Tendsto y (𝓝[>] 0) (𝓝 (z, T)) := by
    have := (hyc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [y] using this
  have hwt : Tendsto w (𝓝[>] 0) (𝓝 w₀) :=
    (tendsto_displacement hP hT ζ u).comp Ret.tendsto_sqrt_right
  -- the explicit part converges
  have hmain : Tendsto (fun h : ℝ => cexp (I * (orbInt W V (y h).1 (y h).2 : ℂ)) *
      (cexp (I * (((phaseF W (y h) - phaseF W (z, T)) / h : ℝ) : ℂ)) * profile W R (y h) (w h)))
      (𝓝[>] 0) (𝓝 (cexp (I * (orbInt W V z T : ℂ)) * matLim W z T (r T) (ζ, u))) := by
    refine Tendsto.mul ?_ (Tendsto.mul ?_ ?_)
    · have : Continuous fun a : Phase d × ℝ => cexp (I * (orbInt W V a.1 a.2 : ℂ)) := by
        have := R8.continuous_orbInt hP hW.V_smooth.continuous
        fun_prop
      exact (this.tendsto (z, T)).comp hyt
    · have : Continuous fun a : ℝ => cexp (I * (a : ℂ)) := by fun_prop
      refine (this.tendsto _).comp ?_
      refine ((tendsto_second hf hcrit (ζ, u)).comp Ret.tendsto_sqrt_right).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Function.comp_apply, Real.sq_sqrt (le_of_lt hh), hy]
    · have h1 := (continuousAt_profile hP hR (z, T) w₀).tendsto.comp (hyt.prodMk_nhds hwt)
      have h2 : profile W R (z, T) w₀ = ∫ x : Pos d,
          cexp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ) + I * ((⟪w₀.2, x⟫_ℝ : ℝ) : ℂ)) *
            gau (r T) (cornerP (linFlow W T z)) (cornerR (linFlow W T z)) 0 (x - w₀.1) := by
        rw [profile]; simp only [hRr]
      rw [← h2]
      exact h1
  -- the error
  obtain ⟨A, e₀, he₀, hA⟩ := approx_packet_uniform C hW (|T| + |u|)
  let N : ℝ := ‖(gau0 (d := d) 0).toLp 2 (volume : Measure (Pos d))‖
  have herr : Tendsto (fun h : ℝ => N * (A * √h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Ret.tendsto_sqrt_right.mono_right nhdsWithin_le_nhds).const_mul A).const_mul N
  refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun h => dist_nonneg) ?_ herr)).2 hmain
  have hen : ∀ᶠ h : ℝ in 𝓝[>] 0, |energyH W (y h).1| ≤ e₀ := by
    have c : Continuous fun a : Phase d × ℝ => |energyH W a.1| := by
      have := hP.smooth.continuous
      unfold energyH
      fun_prop
    have := (c.tendsto (z, T)).comp hyt
    simp only [hE, abs_zero] at this
    exact (this.eventually (gt_mem_nhds he₀)).mono fun h hh => le_of_lt hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos), hen]
    with h hh hh1 hen
  have hh : 0 < h := hh
  have hs : |T + √h * u| ≤ |T| + |u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 hh1)
  have h1 := hA (y h).1 hen (R (y h).1) (hR _) h hh hh1 (T + √h * u) hs
  set G := gauS (R (y h).1 (T + √h * u)) (cornerP (linFlow W (T + √h * u) (y h).1))
    (cornerR (linFlow W (T + √h * u) (y h).1)) 0
  set U := Ug h C.m (fun x => W x + h * V x) (-(T + √h * u)) (pk h (y h).1 (gau0 0))
  set z' := flow W (T + √h * u) (y h).1
  have h2 : ⟪pk h (y h).1 (gau0 0), pk h z' G⟫_ℂ =
      cexp (I * ((⟪z'.2, (y h).1.1 - z'.1⟫_ℝ / h : ℝ) : ℂ)) * profile W R (y h) (w h) := by
    rw [inner_pk_pk hh, profile]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e1 : conj (gau0 (d := d) 0 x) = cexp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [Ret.gau0_apply, inner_zero_left, ofReal_zero, mul_zero, zero_sub, ← Complex.exp_conj,
        map_neg, conj_ofReal]
    simp only
    rw [e1, Complex.exp_add]
    congr 1
    exact Ret.gauS_apply (hsym _ _).isLagr ((hR (y h).1).sq _) 0 _
  have n1 (a : ℝ) : ‖cexp (I * (a : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have n2 (a : ℝ) : ‖cexp (-(I * (a : ℂ)))‖ = 1 := by rw [← mul_neg, ← ofReal_neg, n1]
  have e1 : cexp (I * (orbInt W V (y h).1 (y h).2 : ℂ)) *
      cexp (I * (((phaseF W (y h) - phaseF W (z, T)) / h : ℝ) : ℂ)) =
      cexp (-(I * ((act W T z / h : ℝ) : ℂ))) *
        (cexp (I * ((actG W (T + √h * u) (y h).1 / h + orbInt W V (y h).1 (T + √h * u) : ℝ) : ℂ)) *
          cexp (I * ((⟪z'.2, (y h).1.1 - z'.1⟫_ℝ / h : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hph]
    congr 1
    have : phaseF W (y h) = actG W (T + √h * u) (y h).1 + ⟪z'.2, (y h).1.1 - z'.1⟫_ℝ := rfl
    rw [this]
    push_cast; ring
  have hpk : ‖pk h (y h).1 (gau0 (d := d) 0)‖ = N :=
    Op.norm_pkt (c := cen h (y h).1) (Real.sqrt_pos.2 hh) _
  rw [dist_eq_norm, ← mul_assoc, e1, mul_assoc, mul_assoc, ← h2, ← mul_sub, ← inner_smul_right,
    ← inner_sub_right, norm_mul, n2, one_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hpk]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

end NextOrder.Fourth.Rods

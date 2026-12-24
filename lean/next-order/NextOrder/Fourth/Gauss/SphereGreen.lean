module

public import NextOrder.Fourth.Gauss.HarmonicCount
public import NextOrder.Dynamics.Polar
public import NextOrder.Sphere.Parts

/-!
# Green's formula on the sphere and Bessel's inequality for the gradient (A3a, A3c)

For a smooth function `f` on `ℝ^d` and a homogeneous harmonic polynomial `p` of degree `l` let
`φ(r) = ∫_S p(ω) f(rω) dω`.  Then `∫_S ∇p(ω)·∇f(rω) dω = l (φ'(r) + (d+l-2) φ(r)/r)` (`green`).
The proof tests with radial functions.  The fields `P_a ω` and `∇P_a` give

`∑_a (u_a'(r)² + l(l+d-2) u_a(r)²/r²) ≤ ∫_S |∇f(rω)|² dω` (`bessel_gradient`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology MvPolynomial
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss.G12

variable {d : ℕ}

/-! ### Polar coordinates and parameters -/

/-- Polar coordinates with the radius outside. -/
theorem integral_polar_sph (hd : 0 < d) {F : Pos d → ℝ} (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => r ^ (d - 1) * sph fun x => F (r • x)) (Ioi 0) ∧
      ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * sph fun x => F (r • x) := by
  have hP := Dyn.measurePreserving_polar hd
  have h1 : Integrable (fun y : Sph d × Ioi (0 : ℝ) => F ((y.2 : ℝ) • (y.1 : Pos d)))
      ((sphMeas d).prod (Measure.volumeIoiPow (d - 1))) := hP.integrable_comp_of_integrable hF
  have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (d - 1)) := by fun_prop
  have h2 := h1.integral_prod_right
  constructor
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
    refine h2.congr (.of_forall fun r => ?_)
    simp only [smul_eq_mul, Function.comp]
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)]; rfl
  · rw [← hP.map_eq, integral_map hP.measurable.aemeasurable (by rw [hP.map_eq]; exact hF.1),
      integral_prod_symm _ h1, Measure.volumeIoiPow,
      integral_withDensity_eq_integral_toReal_smul hm
        (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_subtype_comap measurableSet_Ioi
        fun r : ℝ => r ^ (d - 1) * sph fun x => F (r • x)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)]; rfl

theorem continuous_sph {F : ℝ → Pos d → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun r => sph (F r) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (Pos d)).toSphere)
    (f := fun (r : ℝ) (e : Metric.sphere (0 : Pos d) 1) => F r e)
    (hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    (isCompact_univ (X := Metric.sphere (0 : Pos d) 1))
  simpa [sph] using h

theorem hasDerivAt_sph {F F' : ℝ → Pos d → ℝ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (h : ∀ r x, HasDerivAt (fun r => F r x) (F' r x) r) (r : ℝ) :
    HasDerivAt (fun r => sph (F r)) (sph (F' r)) r := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_sphere (0 : Pos d) 1)).exists_bound_of_continuousOn hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (e : Metric.sphere (0 : Pos d) 1) => F r e)
    (F' := fun r (e : Metric.sphere (0 : Pos d) 1) => F' r e)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds r one_pos) (.of_forall fun s => ?_) ?_ ?_
    (.of_forall fun e s hs => hC (s, e) ⟨hs, e.2⟩) (integrable_const _)
    (.of_forall fun e s _ => h s e)).2
  · exact (integrable_sph (hF.comp (by fun_prop : Continuous fun x => (s, x)))).1
  · exact integrable_sph (hF.comp (by fun_prop : Continuous fun x => (r, x)))
  · exact (integrable_sph (hF'.comp (by fun_prop : Continuous fun x => (r, x)))).1

/-! ### Polynomials -/

theorem contDiff_ev (p : MvPolynomial (Fin d) ℝ) : ContDiff ℝ ∞ (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).contDiff

theorem pd_ev (p : MvPolynomial (Fin d) ℝ) (j : Fin d) (x : Pos d) :
    Sphere.pd (ev p) j x = ev (pderiv j p) x := by
  have hd (p : MvPolynomial (Fin d) ℝ) : DifferentiableAt ℝ (ev p) x :=
    (contDiff_ev p).differentiable (by simp) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : ev (C a : MvPolynomial (Fin d) ℝ) = fun _ => a := by ext; simp [ev]
    simp [Sphere.pd, this, ev]
  | add p q hp hq =>
    have : ev (p + q) = fun x => ev p x + ev q x := by ext; simp [ev]
    simp only [Sphere.pd] at hp hq ⊢
    rw [this, fderiv_fun_add (hd p) (hd q), add_apply, hp, hq]
    simp [ev]
  | mul_X p i hp =>
    have h1 : ev (p * X i) = fun x => ev p x * x i := by ext; simp [ev]
    have h2 : HasFDerivAt (fun x : Pos d => x i) (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).hasFDerivAt
    simp only [Sphere.pd] at hp ⊢
    rw [h1, fderiv_fun_mul (hd p) h2.differentiableAt, h2.fderiv]
    simp only [add_apply, smul_apply, hp, smul_eq_mul, pderiv_mul, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp [ev]; ring
    · simp [ev, hij]; ring

theorem ev_smul {p : MvPolynomial (Fin d) ℝ} {l : ℕ} (hp : p.IsHomogeneous l) (r : ℝ) (x : Pos d) :
    ev p (r • x) = r ^ l * ev p x := hp.eval_smul r _

theorem euler {p : MvPolynomial (Fin d) ℝ} {l : ℕ} (hp : p.IsHomogeneous l) (x : Pos d) :
    ∑ j, x j * ev (pderiv j p) x = l * ev p x := by
  have h := congrArg (MvPolynomial.eval fun i => x i) hp.sum_X_mul_pderiv
  simpa [ev, map_sum] using h

theorem continuous_pd {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    Continuous (Sphere.pd f j) :=
  (Sphere.contDiff_pd hf j).continuous

/-- The derivative in the direction of the radius. -/
theorem hasDerivAt_ray {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : Pos d) :
    HasDerivAt (fun r : ℝ => f (r • x)) (∑ j, x j * Sphere.pd f j (r • x)) r := by
  have h1 := (hf.differentiable (by simp) (r • x)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const x)
  have h2 : (1 : ℝ) • x = ∑ j, x j • (EuclideanSpace.single j (1 : ℝ) : Pos d) := by
    rw [one_smul]; ext i; simp [Pi.single_apply]
  rw [h2, map_sum] at h1
  simpa [Sphere.pd, Function.comp_def] using h1

/-! ### Radial test functions -/

theorem contDiff_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : tsupport χ ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun x : Pos d => χ ‖x‖ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h1 : χ =ᶠ[𝓝 ‖(0 : Pos d)‖] 0 := by
      rw [← notMem_tsupport_iff_eventuallyEq, norm_zero]
      exact fun h => lt_irrefl _ (h0 h)
    have h2 : (fun x : Pos d => χ ‖x‖) =ᶠ[𝓝 0] fun _ => 0 :=
      (continuous_norm (E := Pos d)).continuousAt.eventually h1
    exact contDiffAt_const.congr_of_eventuallyEq h2
  · exact hχ.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem hasCompactSupport_radial {χ : ℝ → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport fun x : Pos d => χ ‖x‖ := by
  obtain ⟨R, hR⟩ := hχ.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun x hx => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
  simpa using hR h

theorem pd_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : Pos d} (hx : x ≠ 0) (j : Fin d) :
    Sphere.pd (fun x : Pos d => χ ‖x‖) j x = deriv χ ‖x‖ / ‖x‖ * x j := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 := ((hχ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x h1).fderiv
  have h3 : fderiv ℝ (fun x : Pos d => χ ‖x‖) x = _ := h2
  rw [Sphere.pd, h3]
  simp [EuclideanSpace.inner_single_right]
  field_simp

/-! ### Green's formula -/

/-- **Green's formula on the sphere** for a harmonic polynomial. -/
theorem green (hd : 2 ≤ d) {p : MvPolynomial (Fin d) ℝ} {l : ℕ} (hp : p.IsHomogeneous l)
    (hh : ∑ j, pderiv j (pderiv j p) = 0) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ}
    (hr : 0 < r) :
    sph (fun x => ∑ j, ev (pderiv j p) x * Sphere.pd f j (r • x)) =
      l * (sph (fun x => ev p x * ∑ j, x j * Sphere.pd f j (r • x)) +
        (d + l - 2) * sph (fun x => ev p x * f (r • x)) / r) := by
  have cp (q : MvPolynomial (Fin d) ℝ) := continuous_ev q
  have cf := hf.continuous
  have cg := fun j => continuous_pd hf j
  set S : ℝ → ℝ := fun r => sph fun x => ∑ j, ev (pderiv j p) x * Sphere.pd f j (r • x) with hS
  set φ : ℝ → ℝ := fun r => sph fun x => ev p x * f (r • x) with hφ
  set φ' : ℝ → ℝ := fun r => sph fun x => ev p x * ∑ j, x j * Sphere.pd f j (r • x) with hφ'
  have cS : Continuous S := continuous_sph (by simp only [Function.uncurry_def]; fun_prop)
  have cφ' : Continuous φ' := continuous_sph (by simp only [Function.uncurry_def]; fun_prop)
  have dφ (r : ℝ) : HasDerivAt φ (φ' r) r :=
    hasDerivAt_sph (by simp only [Function.uncurry_def]; fun_prop)
      (by simp only [Function.uncurry_def]; fun_prop)
      (fun r x => (hasDerivAt_ray hf r x).const_mul _) r
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun r => (dφ r).continuousAt
  set m : ℕ := d - 1 + (l - 1) with hm
  have dΦ (r : ℝ) : HasDerivAt (fun r => l * (r ^ m * φ r))
      (l * (m * r ^ (m - 1) * φ r + r ^ m * φ' r)) r :=
    ((hasDerivAt_pow m r).mul (dφ r)).const_mul _
  -- the identity tested with radial functions
  have key (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχ0 : tsupport χ ⊆ Ioi 0) :
      ∫ r, χ r • (r ^ m * S r - l * (m * r ^ (m - 1) * φ r + r ^ m * φ' r)) = 0 := by
    have cχ := hχ.continuous
    have cχ' : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
    have hχc' : HasCompactSupport (deriv χ) := hχc.deriv
    set ψ : Pos d → ℝ := fun x => χ ‖x‖ with hψ
    have sψ : ContDiff ℝ ∞ ψ := contDiff_radial hχ hχ0
    have cψ := sψ.continuous
    have cψc : HasCompactSupport ψ := hasCompactSupport_radial hχc
    have hz (r : ℝ) (hr : r ∉ Ioi 0) : χ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hr (hχ0 h)
    have hz' (r : ℝ) (hr : r ∉ Ioi 0) : deriv χ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hr (hχ0 (tsupport_deriv_subset h))
    -- integration by parts in space
    have sφ (j : Fin d) : ContDiff ℝ ∞ fun x => ψ x * ev (pderiv j p) x := sψ.mul (contDiff_ev _)
    have cφc (j : Fin d) : HasCompactSupport fun x => ψ x * ev (pderiv j p) x := cψc.mul_right
    have h1 (j : Fin d) := (Sphere.LocalGrad.of_contDiff hf).2 j _ (sφ j) (cφc j)
    have iA (j : Fin d) :
        Integrable fun x => Sphere.pd (fun x => ψ x * ev (pderiv j p) x) j x * f x :=
      ((continuous_pd (sφ j) j).mul cf).integrable_of_hasCompactSupport
        ((cφc j).fderiv_apply ℝ _).mul_right
    have iB (j : Fin d) : Integrable fun x => ψ x * ev (pderiv j p) x * Sphere.pd f j x :=
      ((sφ j).continuous.mul (cg j)).integrable_of_hasCompactSupport (cφc j).mul_right
    have h2 : ∫ x, ∑ j, Sphere.pd (fun x => ψ x * ev (pderiv j p) x) j x * f x =
        -∫ x, ∑ j, ψ x * ev (pderiv j p) x * Sphere.pd f j x := by
      rw [integral_finsetSum _ fun j _ => iA j, integral_finsetSum _ fun j _ => iB j,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => h1 j
    rw [(integral_polar_sph (by omega) (integrable_finsetSum _ fun j _ => iA j)).2,
      (integral_polar_sph (by omega) (integrable_finsetSum _ fun j _ => iB j)).2] at h2
    have hA : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * (sph fun x =>
        ∑ j, Sphere.pd (fun x => ψ x * ev (pderiv j p) x) j (r • x) * f (r • x)) =
        ∫ r, deriv χ r * (l * (r ^ m * φ r)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
        (f := fun r => deriv χ r * (l * (r ^ m * φ r))) fun r hr => by rw [hz' r hr, zero_mul]]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      have e (x : Pos d) (hx : ‖x‖ = 1) :
          ∑ j, Sphere.pd (fun x => ψ x * ev (pderiv j p) x) j (r • x) * f (r • x) =
          deriv χ r / r * l * r ^ l * (ev p x * f (r • x)) := by
        have hn : ‖r • x‖ = r := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]
        have h0 : r • x ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact hr.ne')
        have e1 (j : Fin d) : Sphere.pd (fun x => ψ x * ev (pderiv j p) x) j (r • x) =
            ψ (r • x) * ev (pderiv j (pderiv j p)) (r • x) +
              deriv χ r / r * ((r • x) j * ev (pderiv j p) (r • x)) := by
          rw [Sphere.pd_mul (sψ.differentiable (by simp) _)
            ((contDiff_ev _).differentiable (by simp) _), pd_ev, hψ, pd_radial hχ h0, hn]
          ring
        have e2 : ∑ j, ev (pderiv j (pderiv j p)) (r • x) = 0 := by
          have := congrArg (MvPolynomial.eval fun i => (r • x) i) hh
          simpa [ev, map_sum] using this
        rw [← Finset.sum_mul]
        simp_rw [e1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2, euler hp, ev_smul hp]
        ring
      rw [sph_congr e, sph_const_mul]
      rcases Nat.eq_zero_or_pos l with h | h
      · simp [h]
      · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        have hm' : r ^ m = r ^ (d - 1) * r ^ k := by rw [hm, pow_add, Nat.add_sub_cancel]
        rw [hm', pow_succ, show (sph fun x => ev p x * f (r • x)) = φ r from rfl]
        field_simp
    have hB : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * (sph fun x =>
        ∑ j, ψ (r • x) * ev (pderiv j p) (r • x) * Sphere.pd f j (r • x)) =
        ∫ r, χ r * (r ^ m * S r) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
        (f := fun r => χ r * (r ^ m * S r)) fun r hr => by rw [hz r hr, zero_mul]]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      have e (x : Pos d) (hx : ‖x‖ = 1) :
          ∑ j, ψ (r • x) * ev (pderiv j p) (r • x) * Sphere.pd f j (r • x) =
          χ r * r ^ (l - 1) * ∑ j, ev (pderiv j p) x * Sphere.pd f j (r • x) := by
        have hn : ‖r • x‖ = r := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hψ]; simp only
        rw [hn, ev_smul hp.pderiv]; ring
      rw [sph_congr e, sph_const_mul, hm, pow_add]; ring
    rw [hA, hB] at h2
    -- integration by parts in the radius
    have cΦ : Continuous fun r => (l : ℝ) * (r ^ m * φ r) := by fun_prop
    have cΦ' : Continuous fun r => (l : ℝ) * (m * r ^ (m - 1) * φ r + r ^ m * φ' r) := by fun_prop
    have h3 := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hχ.differentiable (by simp) x).hasDerivAt) (fun x _ => dΦ x)
      ((cχ.mul cΦ').integrable_of_hasCompactSupport hχc.mul_right)
      ((cχ'.mul cΦ).integrable_of_hasCompactSupport hχc'.mul_right)
      ((cχ.mul cΦ).integrable_of_hasCompactSupport hχc.mul_right)
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub, h3, h2]
    · ring
    · exact (cχ.mul (by fun_prop)).integrable_of_hasCompactSupport hχc.mul_right
    · exact (cχ.mul cΦ').integrable_of_hasCompactSupport hχc.mul_right
  have cQ : Continuous fun r => r ^ m * S r - l * (m * r ^ (m - 1) * φ r + r ^ m * φ' r) := by
    fun_prop
  have h1 := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (cQ.locallyIntegrable.locallyIntegrableOn (Ioi 0)) key
  have h2 := Measure.eqOn_open_of_ae_eq (μ := volume)
    ((ae_restrict_iff' measurableSet_Ioi).2 h1) isOpen_Ioi cQ.continuousOn
    continuousOn_const hr
  have h3 : r ^ m * (S r - l * (φ' r + (d + l - 2) * φ r / r)) = 0 := by
    simp only at h2
    rw [← h2]
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h4 : (l : ℝ) * m = l * (d + l - 2) := by
      rcases Nat.eq_zero_or_pos l with h | h
      · simp [h]
      · have : m + 2 = d + l := by omega
        have : (m : ℝ) + 2 = d + l := by exact_mod_cast this
        rw [← this]; ring
    have h5 : r ^ m = r ^ (m - 1) * r := by rw [hn, pow_succ, Nat.add_sub_cancel]
    rw [h5]
    field_simp
    linear_combination φ r * h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hr.ne'))

/-! ### Bessel's inequality -/

/-- Bessel's inequality for vector fields on the sphere. -/
theorem bessel_sph {ι : Type*} [DecidableEq ι] (F : Finset ι) {g : Fin d → Pos d → ℝ}
    {W : ι → Fin d → Pos d → ℝ} {N : ι → ℝ} (hg : ∀ j, Continuous (g j))
    (hW : ∀ a j, Continuous (W a j)) (h1 : ∀ a, sph (fun x => ∑ j, W a j x * g j x) = N a)
    (h2 : ∀ a b, sph (fun x => ∑ j, W a j x * W b j x) = if a = b then N a else 0) :
    ∑ a ∈ F, N a ≤ sph fun x => ∑ j, g j x ^ 2 := by
  have h3 : 0 ≤ sph fun x => ∑ j, (g j x - ∑ a ∈ F, W a j x) ^ 2 :=
    sph_nonneg fun x => by positivity
  have e (x : Pos d) : ∑ j, (g j x - ∑ a ∈ F, W a j x) ^ 2 =
      ∑ j, g j x ^ 2 - 2 * ∑ a ∈ F, ∑ j, W a j x * g j x +
        ∑ a ∈ F, ∑ b ∈ F, ∑ j, W a j x * W b j x := by
    have e1 : ∑ a ∈ F, ∑ j, W a j x * g j x = ∑ j, (∑ a ∈ F, W a j x) * g j x := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    have e2 : ∑ a ∈ F, ∑ b ∈ F, ∑ j, W a j x * W b j x =
        ∑ j, (∑ a ∈ F, W a j x) * ∑ a ∈ F, W a j x := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e] at h3
  rw [sph_add (by fun_prop) (by fun_prop), sph_sub (by fun_prop) (by fun_prop), sph_const_mul,
    sph_sum (f := fun a x => ∑ j, W a j x * g j x) F fun a => by fun_prop,
    sph_sum (f := fun a x => ∑ b ∈ F, ∑ j, W a j x * W b j x) F fun a => by fun_prop] at h3
  have e3 (a : ι) : sph (fun x => ∑ b ∈ F, ∑ j, W a j x * W b j x) = if a ∈ F then N a else 0 := by
    rw [sph_sum (f := fun b x => ∑ j, W a j x * W b j x) F fun b => by fun_prop]
    simp_rw [h2, Finset.sum_ite_eq]
  simp_rw [h1, e3] at h3
  rw [Finset.sum_ite_mem, Finset.inter_self] at h3
  linarith

end NextOrder.Fourth.Gauss.G12

namespace NextOrder.Fourth.Gauss

open G12

variable {d : ℕ}

/-- The radial part `u_a(r) = ∫_S P_a(ω) f(rω) dω`. -/
noncomputable def Harmonics.rad (H : Harmonics d) (f : Pos d → ℝ) (a : Σ l, Fin (H.D l))
    (r : ℝ) : ℝ := sph fun x => ev (H.P a.1 a.2) x * f (r • x)

/-- The derivative of the radial part. -/
noncomputable def Harmonics.rad' (H : Harmonics d) (f : Pos d → ℝ) (a : Σ l, Fin (H.D l))
    (r : ℝ) : ℝ := sph fun x => ev (H.P a.1 a.2) x * ∑ j, x j * Sphere.pd f j (r • x)

namespace G12

theorem hasDerivAt_rad (H : Harmonics d) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : Σ l, Fin (H.D l)) (r : ℝ) : HasDerivAt (H.rad f a) (H.rad' f a r) r := by
  have cp := continuous_ev (H.P a.1 a.2)
  have cf := hf.continuous
  have cg := fun j => continuous_pd hf j
  exact hasDerivAt_sph (by simp only [Function.uncurry_def]; fun_prop)
    (by simp only [Function.uncurry_def]; fun_prop)
    (fun r x => (hasDerivAt_ray hf r x).const_mul _) r

theorem continuous_rad' (H : Harmonics d) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : Σ l, Fin (H.D l)) : Continuous (H.rad' f a) := by
  have cp := continuous_ev (H.P a.1 a.2)
  have cg := fun j => continuous_pd hf j
  exact continuous_sph (by simp only [Function.uncurry_def]; fun_prop)

/-- The gradients of the harmonics are orthogonal, `∫_S ∇P_a·∇P_b = l(2l+d-2) δ_{ab}`. -/
theorem gram (hd : 2 ≤ d) (H : Harmonics d) (a b : Σ l, Fin (H.D l)) :
    sph (fun x => ∑ j, ev (pderiv j (H.P a.1 a.2)) x * ev (pderiv j (H.P b.1 b.2)) x) =
      if a = b then (a.1 : ℝ) * (2 * a.1 + d - 2) else 0 := by
  have h := green hd (H.homog a.1 a.2) (H.harm a.1 a.2) (contDiff_ev (H.P b.1 b.2)) one_pos
  simp only [one_smul, pd_ev, euler (H.homog b.1 b.2), div_one] at h
  rw [h]
  have e : sph (fun x => ev (H.P a.1 a.2) x * (b.1 * ev (H.P b.1 b.2) x)) =
      b.1 * sph (fun x => ev (H.P a.1 a.2) x * ev (H.P b.1 b.2) x) := by
    rw [← sph_const_mul]; exact sph_congr fun x _ => by ring
  rw [e, H.orth]
  split_ifs with hab
  · subst hab; ring
  · ring

/-- **Bessel's inequality for the gradient** on the sphere of radius `r`. -/
theorem bessel_gradient (hd : 2 ≤ d) (H : Harmonics d) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : 0 < r) (F : Finset (Σ l, Fin (H.D l))) :
    ∑ a ∈ F, (H.rad' f a r ^ 2 + a.1 * (a.1 + d - 2) * (H.rad f a r / r) ^ 2) ≤
      sph fun x => ∑ j, Sphere.pd f j (r • x) ^ 2 := by
  classical
  have cg := fun j => continuous_pd hf j
  have cp (q : MvPolynomial (Fin d) ℝ) := continuous_ev q
  let q (a : Σ l, Fin (H.D l)) : ℝ := H.rad f a r / r
  let α (a : Σ l, Fin (H.D l)) : ℝ := H.rad' f a r - a.1 * q a
  refine bessel_sph F (g := fun j x => Sphere.pd f j (r • x))
    (W := fun a j x => α a * (ev (H.P a.1 a.2) x * x j) + q a * ev (pderiv j (H.P a.1 a.2)) x)
    (fun j => by fun_prop) (fun a j => by fun_prop) (fun a => ?_) fun a b => ?_
  · have e (x : Pos d) : ∑ j, (α a * (ev (H.P a.1 a.2) x * x j) +
        q a * ev (pderiv j (H.P a.1 a.2)) x) * Sphere.pd f j (r • x) =
        α a * (ev (H.P a.1 a.2) x * ∑ j, x j * Sphere.pd f j (r • x)) +
          q a * ∑ j, ev (pderiv j (H.P a.1 a.2)) x * Sphere.pd f j (r • x) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [sph_add (by fun_prop) (by fun_prop), sph_const_mul, sph_const_mul,
      green hd (H.homog a.1 a.2) (H.harm a.1 a.2) hf hr]
    change α a * H.rad' f a r + q a * (a.1 * (H.rad' f a r + (d + a.1 - 2) * H.rad f a r / r)) = _
    simp only [α, q]; ring
  · have e (x : Pos d) (hx : ‖x‖ = 1) : ∑ j, (α a * (ev (H.P a.1 a.2) x * x j) +
        q a * ev (pderiv j (H.P a.1 a.2)) x) * (α b * (ev (H.P b.1 b.2) x * x j) +
        q b * ev (pderiv j (H.P b.1 b.2)) x) =
        (α a * α b + α a * q b * b.1 + q a * α b * a.1) *
            (ev (H.P a.1 a.2) x * ev (H.P b.1 b.2) x) +
          q a * q b * ∑ j, ev (pderiv j (H.P a.1 a.2)) x * ev (pderiv j (H.P b.1 b.2)) x := by
      have e1 : ∑ j, x j * x j = 1 := by
        have := EuclideanSpace.real_norm_sq_eq x
        rw [hx] at this; simp_rw [← pow_two]; linarith
      have e2 := euler (H.homog a.1 a.2) x
      have e3 := euler (H.homog b.1 b.2) x
      calc _ = α a * α b * (ev (H.P a.1 a.2) x * ev (H.P b.1 b.2) x) * ∑ j, x j * x j +
            α a * q b * ev (H.P a.1 a.2) x * ∑ j, x j * ev (pderiv j (H.P b.1 b.2)) x +
            q a * α b * ev (H.P b.1 b.2) x * ∑ j, x j * ev (pderiv j (H.P a.1 a.2)) x +
            q a * q b * ∑ j, ev (pderiv j (H.P a.1 a.2)) x * ev (pderiv j (H.P b.1 b.2)) x := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [e1, e2, e3]; ring
    rw [sph_congr e, sph_add (by fun_prop) (by fun_prop), sph_const_mul, sph_const_mul, H.orth,
      gram hd]
    split_ifs with hab
    · subst hab; simp only [α, q]; ring
    · ring

/-- The harmonics of positive degree have mean zero. -/
theorem sph_ev_eq_zero (hd : 2 ≤ d) (H : Harmonics d) (a : Σ l, Fin (H.D l)) (ha : a.1 ≠ 0) :
    sph (ev (H.P a.1 a.2)) = 0 := by
  have h := green hd (H.homog a.1 a.2) (H.harm a.1 a.2)
    (contDiff_const (c := (1 : ℝ))) one_pos
  have e (j : Fin d) (x : Pos d) : Sphere.pd (fun _ : Pos d => (1 : ℝ)) j x = 0 := by
    simp [Sphere.pd]
  simp only [e, mul_zero, Finset.sum_const_zero, mul_one, div_one] at h
  have h0 : sph (fun _ : Pos d => (0 : ℝ)) = 0 := by simp [sph]
  rw [h0, zero_add] at h
  have h1 : (1 : ℝ) ≤ a.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (a.1 : ℝ) * (d + a.1 - 2) ≠ 0 := by
    have : 0 < (d : ℝ) + a.1 - 2 := by linarith
    positivity
  exact (mul_eq_zero.1 (by rw [mul_assoc, ← h])).resolve_left h3

end G12

end NextOrder.Fourth.Gauss

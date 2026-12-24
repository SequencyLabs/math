module

public import NextOrder.Fourth.DefsGauss

/-!
# Homogeneous polynomials on the unit sphere of `ℝ^d` (A3a)

Values and derivatives of polynomials, polar coordinates for homogeneous functions, and the
orthogonality on the sphere of homogeneous harmonic polynomials of different degrees.

The weight `(1 - |x|²)₊²` replaces the Gaussian: with compact support every integral converges for
a trivial reason.  Its gradient is `-4 (1 - |x|²)₊ x`, so that
`∫ ∇p·∇q (1-|x|²)₊² = 4 k ∫ p q (1-|x|²)₊` for harmonic `q` of degree `k`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology MvPolynomial
open Kinetic (Pos)

namespace NextOrder.Fourth.Gauss.G11

variable {d : ℕ}

/-! ### Values and derivatives of polynomials -/

theorem ev_add (p q : MvPolynomial (Fin d) ℝ) (x : Pos d) : ev (p + q) x = ev p x + ev q x := by
  simp [ev]

theorem ev_mul (p q : MvPolynomial (Fin d) ℝ) (x : Pos d) : ev (p * q) x = ev p x * ev q x := by
  simp [ev]

theorem ev_C (a : ℝ) (x : Pos d) : ev (C a) x = a := by simp [ev]

theorem ev_X (i : Fin d) (x : Pos d) : ev (X i) x = x i := by simp [ev]

theorem ev_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin d) ℝ) (x : Pos d) :
    ev (∑ i ∈ s, p i) x = ∑ i ∈ s, ev (p i) x := by simp [ev]

theorem continuous_ev (p : MvPolynomial (Fin d) ℝ) : Continuous (ev p) :=
  (MvPolynomial.continuous_eval p).comp (by fun_prop)

/-- The derivative of a polynomial function. -/
theorem hasFDerivAt_ev (p : MvPolynomial (Fin d) ℝ) (x : Pos d) :
    HasFDerivAt (ev p) (∑ j, ev (pderiv j p) x • (EuclideanSpace.proj j : Pos d →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [show (ev (C a) : Pos d → ℝ) = fun _ => a from funext (ev_C a),
      show ∀ y : Pos d, ev 0 y = 0 from fun y => by simp [ev]] using hasFDerivAt_const a x
  | add p q hp hq =>
    rw [show (ev (p + q) : Pos d → ℝ) = fun y => ev p y + ev q y from funext (ev_add p q)]
    refine (hp.add hq).congr_fderiv ?_
    simp [ev_add, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [show (ev (p * X i) : Pos d → ℝ) = fun y => ev p y * y i from
      funext fun y => by rw [ev_mul, ev_X]]
    refine (hp.mul (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
    have h1 : (∑ j, (ev p x * ev (pderiv j (X i : MvPolynomial (Fin d) ℝ)) x) •
        (EuclideanSpace.proj j : Pos d →L[ℝ] ℝ)) = ev p x • EuclideanSpace.proj i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X_of_ne hj.symm, ev]) (by simp)]
      simp [ev]
    simp only [pderiv_mul, ev_add, ev_mul, ev_X, add_smul, Finset.sum_add_distrib, h1]
    rw [add_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; simp [mul_comm]

theorem hasLineDerivAt_ev (p : MvPolynomial (Fin d) ℝ) (x : Pos d) (j : Fin d) :
    HasLineDerivAt ℝ (ev p) (ev (pderiv j p) x) x (EuclideanSpace.single j 1) := by
  convert (hasFDerivAt_ev p x).hasLineDerivAt (EuclideanSpace.single j 1) using 1
  simp

theorem ev_smul_of_homogeneous {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (h : p.IsHomogeneous n)
    (r : ℝ) (x : Pos d) : ev p (r • x) = r ^ n * ev p x := by
  rw [ev, ev, ← h.eval_smul]; rfl

/-- Euler's identity. -/
theorem euler {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (h : p.IsHomogeneous n) (x : Pos d) :
    ∑ j, x j * ev (pderiv j p) x = n * ev p x := by
  have := congrArg (fun q => ev q x) h.sum_X_mul_pderiv
  simpa [ev_sum, ev_mul, ev_X, nsmul_eq_mul, ev] using this

/-! ### The weight -/

/-- `(1 - |x|²)₊`. -/
noncomputable def ww (x : Pos d) : ℝ := max (1 - ‖x‖ ^ 2) 0

theorem ww_nonneg (x : Pos d) : 0 ≤ ww x := le_max_right _ _

theorem continuous_ww : Continuous (ww : Pos d → ℝ) := by unfold ww; fun_prop

theorem ww_eq_zero {x : Pos d} (h : 1 ≤ ‖x‖) : ww x = 0 :=
  max_eq_right (by nlinarith)

theorem ww_pos {x : Pos d} (h : ‖x‖ < 1) : 0 < ww x :=
  lt_max_of_lt_left (by nlinarith [norm_nonneg x])

theorem hasCompactSupport_ww : HasCompactSupport (ww : Pos d → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx =>
    ww_eq_zero (by simpa using (not_le.1 (fun h => hx (by simpa using h))).le)

theorem hasDerivAt_max_sq (t : ℝ) : HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun s hs => by simp [max_eq_right (le_of_lt hs)])
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    have hs' : |s| < c := by simpa using hs
    have h1 : |max s 0| ≤ |s| := by
      rcases le_total s 0 with h | h <;> simp [h]
    simp only [max_self, sub_zero, smul_zero, Real.norm_eq_abs, abs_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    nlinarith [abs_nonneg s, abs_nonneg (max s 0)]
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact h1.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun s hs => by simp [max_eq_left (le_of_lt hs)])

theorem hasLineDerivAt_ww_sq (x : Pos d) (j : Fin d) :
    HasLineDerivAt ℝ (fun x : Pos d => ww x ^ 2) (-4 * x j * ww x) x
      (EuclideanSpace.single j 1) := by
  have h1 : HasFDerivAt (fun x : Pos d => 1 - ‖x‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h2 := ((hasDerivAt_max_sq (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x h1).hasLineDerivAt
    (EuclideanSpace.single j 1)
  have h3 : ((2 * max (1 - ‖x‖ ^ 2) 0) • -(2 • innerSL ℝ x)) (EuclideanSpace.single j 1) =
      -4 * x j * ww x := by
    simp [ww, EuclideanSpace.inner_single_right]
    ring
  rw [h3] at h2
  exact h2

theorem integrable_mul_ww {f : Pos d → ℝ} (hf : Continuous f) : Integrable fun x => f x * ww x :=
  (hf.mul continuous_ww).integrable_of_hasCompactSupport hasCompactSupport_ww.mul_left

theorem integrable_mul_ww_sq {f : Pos d → ℝ} (hf : Continuous f) :
    Integrable fun x => f x * ww x ^ 2 :=
  (integrable_mul_ww (hf.mul continuous_ww)).congr (.of_forall fun x => by simp; ring)

/-! ### Green's identity with the weight -/

/-- `∫ ∇p·∇q (1-|x|²)₊² = 4 k ∫ p q (1-|x|²)₊` for harmonic `q` of degree `k`. -/
theorem green {k : ℕ} (p : MvPolynomial (Fin d) ℝ) {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) (h : ∑ j, pderiv j (pderiv j q) = 0) :
    ∑ j, ∫ x : Pos d, ev (pderiv j p) x * ev (pderiv j q) x * ww x ^ 2 =
      4 * k * ∫ x : Pos d, ev p x * ev q x * ww x := by
  have key (j : Fin d) : ∫ x : Pos d, ev p x * ev (pderiv j (pderiv j q)) x * ww x ^ 2 =
      -(∫ x : Pos d, ev (pderiv j p) x * ev (pderiv j q) x * ww x ^ 2) +
        ∫ x : Pos d, 4 * (x j * ev (pderiv j q) x) * ev p x * ww x := by
    have hd1 (x : Pos d) : HasLineDerivAt ℝ (fun x : Pos d => ev p x * ww x ^ 2)
        (ev (pderiv j p) x * ww x ^ 2 + ev p x * (-4 * x j * ww x)) x
        (EuclideanSpace.single j 1) := by
      have h1 := HasDerivAt.mul (hasLineDerivAt_ev p x j) (hasLineDerivAt_ww_sq x j)
      simp only [zero_smul, add_zero] at h1
      exact h1
    have c0 := continuous_ev p
    have c1 := continuous_ev (pderiv j p)
    have c2 := continuous_ev (pderiv j q)
    have c3 := continuous_ev (pderiv j (pderiv j q))
    have i1 : Integrable fun x : Pos d => ev (pderiv j p) x * ev (pderiv j q) x * ww x ^ 2 :=
      integrable_mul_ww_sq (c1.mul c2)
    have i2 : Integrable fun x : Pos d => 4 * (x j * ev (pderiv j q) x) * ev p x * ww x :=
      integrable_mul_ww (f := fun x : Pos d => 4 * (x j * ev (pderiv j q) x) * ev p x)
        (by fun_prop)
    have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (Pos d))) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := fun x : Pos d => ev p x * ww x ^ 2) (g := ev (pderiv j q))
      (f' := fun x => ev (pderiv j p) x * ww x ^ 2 + ev p x * (-4 * x j * ww x))
      (g' := ev (pderiv j (pderiv j q))) (v := EuclideanSpace.single j 1)
      ((i1.sub i2).congr (.of_forall fun x => by simp; ring))
      ((integrable_mul_ww_sq (c0.mul c3)).congr (.of_forall fun x => by simp; ring))
      ((integrable_mul_ww_sq (c0.mul c2)).congr (.of_forall fun x => by simp; ring))
      (fun x _ => hd1 x) (fun x _ => hasLineDerivAt_ev _ x j)
    calc _ = _ := integral_congr_ae (.of_forall fun x => by simp; ring)
      _ = _ := h1
      _ = -∫ x : Pos d, (ev (pderiv j p) x * ev (pderiv j q) x * ww x ^ 2 -
            4 * (x j * ev (pderiv j q) x) * ev p x * ww x) :=
          congrArg Neg.neg (integral_congr_ae (.of_forall fun x => by simp; ring))
      _ = _ := by rw [integral_sub i1 i2]; ring
  have h1 : ∑ j, ∫ x : Pos d, ev p x * ev (pderiv j (pderiv j q)) x * ww x ^ 2 = 0 := by
    have h3 (j : Fin d) (_ : j ∈ Finset.univ) :
        Integrable fun x : Pos d => ev p x * ev (pderiv j (pderiv j q)) x * ww x ^ 2 :=
      integrable_mul_ww_sq ((continuous_ev p).mul (continuous_ev (pderiv j (pderiv j q))))
    rw [← integral_finsetSum _ h3]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have h2 := congrArg (fun q => ev q x) h
    simp only [ev_sum] at h2
    simp only [← Finset.sum_mul, ← Finset.mul_sum, h2]
    simp [ev]
  have h2 : ∑ j, ∫ x : Pos d, 4 * (x j * ev (pderiv j q) x) * ev p x * ww x =
      4 * k * ∫ x : Pos d, ev p x * ev q x * ww x := by
    rw [← integral_finsetSum, ← integral_const_mul]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [← Finset.sum_mul, ← Finset.mul_sum, euler hq]
      ring
    · intro j _
      have c0 := continuous_ev p
      have c2 := continuous_ev (pderiv j q)
      exact integrable_mul_ww (f := fun x : Pos d => 4 * (x j * ev (pderiv j q) x) * ev p x)
        (by fun_prop)
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, h2,
    Finset.sum_neg_distrib] at h1
  linarith

/-! ### Polar coordinates -/

/-- Polar coordinates for the product of a homogeneous and a radial function. -/
theorem integral_homog_mul_radial (hd : 1 ≤ d) {n : ℕ} {F : Pos d → ℝ}
    (hF : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r ^ n * F x) (g : ℝ → ℝ) :
    ∫ x : Pos d, F x * g ‖x‖ =
      sph F * ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ n * g r ∂(Measure.volumeIoiPow (d - 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ (Pos d) = d := by simp
  calc ∫ x : Pos d, F x * g ‖x‖
      = ∫ x : ({(0 : Pos d)}ᶜ : Set (Pos d)), F x * g ‖x.val‖ 
          ∂((volume : Measure (Pos d)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : Pos d => F x * g ‖x‖,
          restrict_compl_singleton]
    _ = ∫ z, F z.1 * ((z.2 : ℝ) ^ n * g z.2)
          ∂(volume : Measure (Pos d)).toSphere.prod (.volumeIoiPow (d - 1)) := by
        have h := (volume : Measure (Pos d)).measurePreserving_homeomorphUnitSphereProd
        rw [hdim] at h
        rw [← h.integral_comp (Homeomorph.measurableEmbedding _)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        have hx : 0 < ‖(x : Pos d)‖ := norm_pos_iff.2 x.2
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        rw [hF _ (inv_pos.2 hx), inv_pow]
        field_simp
    _ = _ := integral_prod_mul (fun e : Metric.sphere (0 : Pos d) 1 => F e)
        fun r : Ioi (0 : ℝ) => (r : ℝ) ^ n * g r

/-- The integral over the ball with the weight `(1-|x|²)₊` is a positive multiple of the integral
over the sphere. -/
theorem exists_radial (hd : 1 ≤ d) (n : ℕ) : ∃ c : ℝ, c ≠ 0 ∧ ∀ F : Pos d → ℝ,
    (∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r ^ n * F x) → ∫ x : Pos d, F x * ww x = sph F * c := by
  refine ⟨∫ r : Ioi (0 : ℝ), (r : ℝ) ^ n * max (1 - (r : ℝ) ^ 2) 0
    ∂(Measure.volumeIoiPow (d - 1)), fun hc => ?_, fun F hF =>
      integral_homog_mul_radial hd hF fun r => max (1 - r ^ 2) 0⟩
  have h1 : ∫ x : Pos d, ‖x‖ ^ n * ww x = 0 := by
    have h2 := integral_homog_mul_radial (d := d) hd (n := n) (F := fun x => ‖x‖ ^ n)
      (fun r hr x => by rw [norm_smul, mul_pow, Real.norm_of_nonneg hr.le])
      fun r => max (1 - r ^ 2) 0
    rw [hc, mul_zero] at h2
    exact h2
  have hx : ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 / 2 : ℝ) : Pos d)‖ = 1 / 2 := by
    simp
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := (volume : Measure (Pos d))) (f := fun x : Pos d => ‖x‖ ^ n * ww x)
    (x := EuclideanSpace.single ⟨0, hd⟩ (1 / 2)) ((continuous_norm.pow n).mul continuous_ww)
    hasCompactSupport_ww.mul_left (fun x => mul_nonneg (by positivity) (ww_nonneg x)) ?_).ne' h1
  exact (mul_pos (by rw [hx]; positivity) (ww_pos (by rw [hx]; norm_num))).ne'

/-- **Orthogonality on the sphere** of homogeneous harmonic polynomials of different degrees. -/
theorem sph_mul_eq_zero (hd : 1 ≤ d) {k l : ℕ} (hkl : k ≠ l) {p q : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous l)
    (hp' : ∑ j, pderiv j (pderiv j p) = 0) (hq' : ∑ j, pderiv j (pderiv j q) = 0) :
    sph (fun x => ev p x * ev q x) = 0 := by
  obtain ⟨c, hc, H⟩ := exists_radial hd (k + l)
  have h1 := H (fun x => ev p x * ev q x) fun r _ x => by
    rw [ev_smul_of_homogeneous hp, ev_smul_of_homogeneous hq]; ring
  have h2 := green p hq hq'
  have h3 := green q hp hp'
  simp only [mul_comm (ev (pderiv _ q) _), mul_comm (ev q _)] at h3
  rw [h2] at h3
  have h4 : ((l : ℝ) - k) * ∫ x : Pos d, ev p x * ev q x * ww x = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (by exact_mod_cast hkl.symm))
  exact (mul_eq_zero.1 (h1.symm.trans h5)).resolve_right hc

/-- A homogeneous polynomial that vanishes in the mean square on the sphere is zero. -/
theorem eq_zero_of_sph (hd : 1 ≤ d) {k : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous k)
    (h : sph (fun x => ev p x * ev p x) = 0) : p = 0 := by
  obtain ⟨c, -, H⟩ := exists_radial hd (k + k)
  have h1 := H (fun x => ev p x * ev p x) fun r _ x => by
    rw [ev_smul_of_homogeneous hp]; ring
  rw [h, zero_mul] at h1
  have h2 (x : Pos d) (hx : ‖x‖ < 1) : ev p x = 0 := by
    by_contra h3
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := (volume : Measure (Pos d))) (f := fun x : Pos d => ev p x * ev p x * ww x) (x := x)
      (((continuous_ev p).mul (continuous_ev p)).mul continuous_ww)
      hasCompactSupport_ww.mul_left (fun x => mul_nonneg (mul_self_nonneg _) (ww_nonneg x))
      ?_).ne' h1
    exact mul_ne_zero (mul_self_ne_zero.2 h3) (ww_pos hx).ne'
  refine MvPolynomial.funext fun y => ?_
  let x : Pos d := WithLp.toLp 2 y
  have hr : 0 < (1 + ‖x‖)⁻¹ := by positivity
  have h3 := h2 ((1 + ‖x‖)⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ (by positivity)]; linarith)
  rw [ev_smul_of_homogeneous hp] at h3
  rw [map_zero]
  exact (mul_eq_zero.1 h3).resolve_left (by positivity)

end NextOrder.Fourth.Gauss.G11

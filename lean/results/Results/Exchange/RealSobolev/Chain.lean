import D69N.Route.TwoElectron
import D69N.Route.TwoElectronAux

/-! Weak derivatives: closedness under `L²` limits and the chain rule for a real `H¹` function. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.RealSob

variable {n : ℕ}

/-- The pairing with a fixed `L²` function passes to `L²` limits. -/
theorem tendsto_integral_mul_of_eLpNorm {F : ℕ → Pos n → ℂ} {f h : Pos n → ℂ}
    (hF : ∀ k, MemLp (F k) 2 volume) (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (t : Tendsto (fun k => eLpNorm (F k - f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, F k x * h x) atTop (𝓝 (∫ x, f x * h x)) := by
  have l : Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF _ hf).2 t
  have c := ((continuous_integral_mul hh).tendsto _).comp l
  have e : ∀ {g : Pos n → ℂ} (hg : MemLp g 2 volume),
      ∫ x, (hg.toLp g : Pos n → ℂ) x * h x = ∫ x, g x * h x := fun hg =>
    integral_congr_ae (hg.coeFn_toLp.mono fun x hx => congrArg (· * h x) hx)
  simpa only [Function.comp_def, e] using c

/-- The weak derivative relation is closed under convergence in `L²`. -/
theorem hasWeakPartial_of_tendsto {F G : ℕ → Pos n → ℂ} {f g : Pos n → ℂ} {j : Fin n} {b : Fin 3}
    (hF : ∀ k, MemLp (F k) 2 volume) (hG : ∀ k, MemLp (G k) 2 volume) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (h : ∀ k, HasWeakPartial (F k) (G k) j b)
    (tF : Tendsto (fun k => eLpNorm (F k - f) 2 volume) atTop (𝓝 0))
    (tG : Tendsto (fun k => eLpNorm (G k - g) 2 volume) atTop (𝓝 0)) :
    HasWeakPartial f g j b := by
  intro φ hφ
  have h1 := tendsto_integral_mul_of_eLpNorm hF hf (hφ.partialDeriv j b).memLp_two tF
  have h2 := (tendsto_integral_mul_of_eLpNorm hG hg hφ.memLp_two tG).neg
  exact tendsto_nhds_unique h1 (h2.congr fun k => (h k φ hφ).symm)

/-- The derivative of a real part is the real part of the derivative. -/
theorem fderiv_re_apply {φ : Pos n → ℂ} (hφ : Differentiable ℝ φ) (x v : Pos n) :
    fderiv ℝ (fun y => (φ y).re) x v = (fderiv ℝ φ x v).re := by
  have : HasFDerivAt (fun y => (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt
  simp [this.fderiv]

/-- The classical derivative of `G (Re φ)`. -/
theorem partialDeriv_comp_re {G G' : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (G' t) t) {φ : Pos n → ℂ}
    (hφ : Differentiable ℝ φ) (j : Fin n) (b : Fin 3) (x : Pos n) :
    partialDeriv (fun y => (G (φ y).re : ℂ)) j b x
      = ((G' (φ x).re * (partialDeriv φ j b x).re : ℝ) : ℂ) := by
  have hr : Differentiable ℝ fun y => (φ y).re := Complex.reCLM.differentiable.comp hφ
  have hGd : Differentiable ℝ G := fun t => (hG t).differentiableAt
  rw [partialDeriv_ofReal (φ := fun y => G (φ y).re) (hGd.comp hr)]
  have h := (hG (φ x).re).comp_hasFDerivAt x (hr x).hasFDerivAt
  rw [Function.comp_def] at h
  rw [h.fderiv]
  simp [fderiv_re_apply hφ, partialDeriv]

/-- Chain rule in `H¹`: `∂ G(f) = G'(f) ∂f` for `C¹` functions `G` with `|G'| ≤ 1`, `G 0 = 0`. -/
theorem chain (u : H1Fun n) (f : Pos n → ℝ) (hf : ∀ x, u.ψ x = f x) {G G' : ℝ → ℝ}
    (hG : ∀ t, HasDerivAt G (G' t) t) (hG' : Continuous G') (h1 : ∀ t, |G' t| ≤ 1)
    (h0 : G 0 = 0) (j : Fin n) (b : Fin 3) :
    MemLp (fun x => (G (f x) : ℂ)) 2 volume ∧
      MemLp (fun x => ((G' (f x) * (u.grad j b x).re : ℝ) : ℂ)) 2 volume ∧
      HasWeakPartial (fun x => (G (f x) : ℂ))
        (fun x => ((G' (f x) * (u.grad j b x).re : ℝ) : ℂ)) j b := by
  have hGd : Differentiable ℝ G := fun t => (hG t).differentiableAt
  have hGc : Continuous G := hGd.continuous
  have hC1 : ContDiff ℝ 1 G := by
    refine contDiff_one_iff_deriv.2 ⟨hGd, ?_⟩
    rwa [show deriv G = G' from funext fun t => (hG t).deriv]
  have hlip : ∀ s t, |G s - G t| ≤ |s - t| := fun s t => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun x (_ : x ∈ Set.univ) => (hG x).hasDerivWithinAt) (fun x _ => h1 x) convex_univ
      (Set.mem_univ t) (Set.mem_univ s)
    simpa only [one_mul, Real.norm_eq_abs] using h
  have hfe : f = fun x => (u.ψ x).re := funext fun x => by rw [hf, Complex.ofReal_re]
  have hfm : AEStronglyMeasurable f volume := by
    rw [hfe]
    exact Complex.continuous_re.comp_aestronglyMeasurable u.ψ_memLp.aestronglyMeasurable
  have hrm : AEStronglyMeasurable (fun x => (u.grad j b x).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable (u.grad_memLp j b).aestronglyMeasurable
  have m1 : MemLp (fun x => (G (f x) : ℂ)) 2 volume := by
    refine u.ψ_memLp.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hGc.comp_aestronglyMeasurable hfm)) (.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, hf, Complex.norm_real, Real.norm_eq_abs]
    simpa [h0] using hlip (f x) 0
  have m2 : MemLp (fun x => ((G' (f x) * (u.grad j b x).re : ℝ) : ℂ)) 2 volume := by
    refine (u.grad_memLp j b).mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hG'.comp_aestronglyMeasurable hfm).mul hrm)) (.of_forall fun x => ?_)
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1 _)).trans (Complex.abs_re_le_norm _)
  refine ⟨m1, m2, ?_⟩
  obtain ⟨φ, hφ, t0, t1⟩ := ScalarSpace.exists_testFunction_approx u
  -- a subsequence that converges almost everywhere
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    t0).exists_seq_tendsto_ae
  have hd : ∀ k, Differentiable ℝ (φ k) := fun k => (hφ k).1.differentiable (by simp)
  set F : ℕ → Pos n → ℂ := fun k x => (G (φ (ns k) x).re : ℂ) with hF
  have hF1 : ∀ k, ContDiff ℝ 1 (F k) := fun k =>
    Complex.ofRealCLM.contDiff.comp (hC1.comp
      (Complex.reCLM.contDiff.comp ((hφ (ns k)).1.of_le (by norm_cast))))
  have hFc : ∀ k, HasCompactSupport (F k) := fun k =>
    (hφ (ns k)).2.comp_left (g := fun z : ℂ => (G z.re : ℂ)) (by simp [h0])
  let V : ℕ → H1Fun n := fun k => F5.ofC1 (F k) (hF1 k) (hFc k)
  have hD : ∀ k x, partialDeriv (F k) j b x
      = ((G' (φ (ns k) x).re * (partialDeriv (φ (ns k)) j b x).re : ℝ) : ℂ) := fun k x =>
    partialDeriv_comp_re hG (hd _) j b x
  refine hasWeakPartial_of_tendsto (F := F) (G := fun k => partialDeriv (F k) j b)
    (fun k => (V k).ψ_memLp) (fun k => (V k).grad_memLp j b) m1 m2
    (fun k => (V k).weak j b) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (t0.comp hns.tendsto_atTop) (fun _ => zero_le) fun k => ?_
    refine eLpNorm_mono ((V k).ψ_memLp.sub m1).aestronglyMeasurable fun x => ?_
    simp only [Pi.sub_apply, hF]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hf]
    refine (hlip _ _).trans ?_
    simpa using Complex.abs_re_le_norm (φ (ns k) x - f x)
  · set r : ℕ → Pos n → ℂ := fun k x =>
      (((G' (φ (ns k) x).re - G' (f x)) * (u.grad j b x).re : ℝ) : ℂ) with hr
    have hrs : ∀ k, AEStronglyMeasurable (r k) volume := fun k =>
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((hG'.comp (Complex.continuous_re.comp (hφ (ns k)).1.continuous)).aestronglyMeasurable.sub
          (hG'.comp_aestronglyMeasurable hfm)).mul hrm)
    have t2 : Tendsto (fun k => eLpNorm (r k) 2 volume) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_two_of_dominated (b := fun x => (2 : ℝ) * ‖u.grad j b x‖)
        ((u.grad_memLp j b).norm.const_mul 2) hrs (fun k => .of_forall fun x => ?_) ?_
      · simp only [hr]
        rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg (u.grad j b x)))]
        refine mul_le_mul ?_ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_two
        exact (abs_sub _ _).trans ((add_le_add (h1 _) (h1 _)).trans_eq one_add_one_eq_two)
      · filter_upwards [hae] with x hx
        have h2 : Tendsto (fun k => (φ (ns k) x).re) atTop (𝓝 (f x)) := by
          have h := (Complex.continuous_re.tendsto _).comp hx
          rwa [hf, Complex.ofReal_re] at h
        have h3 := (((hG'.tendsto _).comp h2).sub_const (G' (f x))).mul_const (u.grad j b x).re
        rw [sub_self, zero_mul] at h3
        exact (Complex.continuous_ofReal.tendsto 0).comp h3
    have t3 := ((t1 j b).comp hns.tendsto_atTop).add t2
    rw [add_zero] at t3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3
      (fun _ => zero_le) fun k => ?_
    set q : Pos n → ℂ := fun x => ((G' (φ (ns k) x).re
      * (partialDeriv (φ (ns k)) j b x - u.grad j b x).re : ℝ) : ℂ) with hq
    have e : partialDeriv (F k) j b - (fun x => ((G' (f x) * (u.grad j b x).re : ℝ) : ℂ))
        = q + r k := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, hD, hq, hr, Complex.sub_re]
      push_cast
      ring
    have hm : MemLp (partialDeriv (φ (ns k)) j b - u.grad j b) 2 volume :=
      ((hφ (ns k)).partialDeriv j b).memLp_two.sub (u.grad_memLp j b)
    have hqs : AEStronglyMeasurable q volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hG'.comp (Complex.continuous_re.comp
          (hφ (ns k)).1.continuous)).aestronglyMeasurable.mul
          (Complex.continuous_re.comp_aestronglyMeasurable hm.aestronglyMeasurable))
    change eLpNorm (partialDeriv (F k) j b - _) 2 volume ≤ _
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine eLpNorm_mono hqs fun x => ?_
    simp only [hq, Pi.sub_apply]
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1 _)).trans (Complex.abs_re_le_norm _)

/-- The weak gradient of a real function is real. -/
theorem grad_ae_re (u : H1Fun n) (f : Pos n → ℝ) (hf : ∀ x, u.ψ x = f x) (j : Fin n)
    (b : Fin 3) : ∀ᵐ x, u.grad j b x = ((u.grad j b x).re : ℂ) := by
  obtain ⟨_, m2, w⟩ := chain u f hf (G := id) (G' := fun _ => 1) (fun t => hasDerivAt_id t)
    continuous_const (fun _ => by simp) rfl j b
  simp only [id, one_mul] at m2 w
  have e : (fun x => (f x : ℂ)) = u.ψ := funext fun x => (hf x).symm
  rw [e] at w
  exact (u.weak j b).ae_eq w ((u.grad_memLp j b).locallyIntegrable one_le_two)
    (m2.locallyIntegrable one_le_two)

end Results.Exchange.RealSob

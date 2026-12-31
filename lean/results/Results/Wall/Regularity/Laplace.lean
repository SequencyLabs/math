import Results.Wall.Regularity.Conv

/-! Package A37, helpers: `Δu = g` with `u, g ∈ L²` gives `u ∈ H²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos IsTestFunction partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {m : ℕ}

/-- The `L²` norm of a function. -/
def n2 (f : Pos m → ℂ) : ℝ := (eLpNorm f 2 volume).toReal

/-- `n2` of an `L²` function is the norm of its class. -/
theorem n2_eq_norm {f : Pos m → ℂ} (hf : MemLp f 2 volume) : n2 f = ‖hf.toLp f‖ :=
  (Lp.norm_toLp f hf).symm

/-- `n2` of a difference is the distance of the classes. -/
theorem n2_sub {f h : Pos m → ℂ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    n2 (f - h) = ‖hf.toLp f - hh.toLp h‖ := by
  rw [n2_eq_norm (hf.sub hh)]
  rfl

/-- The square of `n2`. -/
theorem n2_sq {f : Pos m → ℂ} (hf : MemLp f 2 volume) : n2 f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  D69N.toReal_eLpNorm_two_sq hf

/-- `n2` is nonnegative. -/
theorem n2_nonneg (f : Pos m → ℂ) : 0 ≤ n2 f := ENNReal.toReal_nonneg

/-- Cauchy–Schwarz. -/
theorem norm_integral_conj_mul_le {f h : Pos m → ℂ} (hf : MemLp f 2 volume)
    (hh : MemLp h 2 volume) : ‖∫ x, conj (f x) * h x‖ ≤ n2 f * n2 h := by
  have e : ∫ x, conj (f x) * h x = inner ℂ (hf.toLp f) (hh.toLp h) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [e, n2_eq_norm hf, n2_eq_norm hh]
  exact norm_inner_le_norm _ _

/-- The integrand of an `L²` pairing is integrable. -/
theorem integrable_conj_mul {f h : Pos m → ℂ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    Integrable fun x => conj (f x) * h x :=
  hf.star.integrable_mul hh

/-- Integration by parts for smooth `L²` functions with `L²` derivative. -/
theorem ibp {f h : Pos m → ℂ} {j : Fin m} {a : Fin 3} (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (f2 : MemLp f 2 volume) (h2 : MemLp h 2 volume)
    (df2 : MemLp (partialDeriv f j a) 2 volume) (dh2 : MemLp (partialDeriv h j a) 2 volume) :
    ∫ x, conj (f x) * partialDeriv h j a x = -∫ x, conj (partialDeriv f j a x) * h x := by
  set v : Pos m := Pi.single j (EuclideanSpace.single a (1 : ℝ)) with hv
  have hd : ∀ x, fderiv ℝ (fun y => conj (f y)) x v = conj (partialDeriv f j a x) := by
    intro x
    have h1 : HasFDerivAt (fun y => conj (f y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        ((hf.differentiable (by simp)) x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hfc : Differentiable ℝ (fun y => conj (f y)) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf).differentiable (n := ∞) (by simp)
  have i1 : Integrable fun x => fderiv ℝ (fun y => conj (f y)) x v * h x := by
    simp only [hd]
    exact integrable_conj_mul df2 h2
  have i2 : Integrable fun x => conj (f x) * fderiv ℝ h x v := integrable_conj_mul f2 dh2
  have i3 : Integrable fun x => conj (f x) * h x := integrable_conj_mul f2 h2
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y => conj (f y)) (g := h) (v := v) i1 i2 i3 (fun x _ => hfc x)
    (fun x _ => (hh.differentiable (by simp)) x)
  simp only [hd] at this
  exact this

/-- A partial derivative of a smooth complex function is smooth. -/
theorem contDiff_partialDeriv {w : Pos m → ℂ} (hw : ContDiff ℝ ∞ w) (j : Fin m) (a : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv w j a) :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Partial derivatives of smooth functions commute. -/
theorem partialDeriv_comm {w : Pos m → ℂ} (hw : ContDiff ℝ ∞ w) (j : Fin m) (a : Fin 3)
    (k : Fin m) (b : Fin 3) :
    partialDeriv (partialDeriv w j a) k b = partialDeriv (partialDeriv w k b) j a := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have e : ∀ (v v' : Pos m), fderiv ℝ (fun y => fderiv ℝ w y v) x v'
      = fderiv ℝ (fderiv ℝ w) x v' v := by
    intro v v'
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hs : IsSymmSndFDerivAt ℝ w x := by
    refine (hw.contDiffAt (x := x)).isSymmSndFDerivAt ?_
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  change fderiv ℝ (fun y => fderiv ℝ w y _) x _ = fderiv ℝ (fun y => fderiv ℝ w y _) x _
  rw [e, e]
  exact hs _ _

/-- Smooth, with all derivatives up to order three in `L²`. -/
structure Sm3 (w : Pos m → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  l0 : MemLp w 2 volume
  l1 : ∀ j a, MemLp (partialDeriv w j a) 2 volume
  l2 : ∀ j a k b, MemLp (partialDeriv (partialDeriv w j a) k b) 2 volume
  l3 : ∀ j a k b l c,
    MemLp (partialDeriv (partialDeriv (partialDeriv w j a) k b) l c) 2 volume

/-- The Laplacian of an `Sm3` function is in `L²`. -/
theorem Sm3.memLp_lap {w : Pos m → ℂ} (hw : Sm3 w) : MemLp (lapC w) 2 volume :=
  memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ => hw.l2 j a j a

/-- The first derivatives are controlled by the function and its Laplacian. -/
theorem Sm3.grad_le {w : Pos m → ℂ} (hw : Sm3 w) (j : Fin m) (a : Fin 3) :
    ∫ x, ‖partialDeriv w j a x‖ ^ 2 ≤ n2 w * n2 (lapC w) := by
  have key : ∑ i, ∑ c, (∫ x, conj (partialDeriv w i c x) * partialDeriv w i c x)
      = -∫ x, conj (w x) * lapC w x := by
    have e : ∫ x, conj (w x) * lapC w x
        = ∑ i, ∑ c, ∫ x, conj (w x) * partialDeriv (partialDeriv w i c) i c x := by
      simp only [lapC, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ =>
        integrable_conj_mul hw.l0 (hw.l2 i c i c)]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun c _ => integrable_conj_mul hw.l0 (hw.l2 i c i c)
    rw [e, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ibp hw.smooth (contDiff_partialDeriv hw.smooth i c) hw.l0 (hw.l1 i c) (hw.l1 i c)
      (hw.l2 i c i c), neg_neg]
  have hr : ∀ i c, ∫ x, conj (partialDeriv w i c x) * partialDeriv w i c x
      = ((∫ x, ‖partialDeriv w i c x‖ ^ 2 : ℝ) : ℂ) := by
    intro i c
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  simp only [hr, ← Complex.ofReal_sum] at key
  have h1 : ∫ x, ‖partialDeriv w j a x‖ ^ 2
      ≤ ∑ i, ∑ c, ∫ x, ‖partialDeriv w i c x‖ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ c, ∫ x, ‖partialDeriv w i c x‖ ^ 2)
      (fun i _ => Finset.sum_nonneg fun c _ => integral_nonneg fun x => by positivity)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun c => ∫ x, ‖partialDeriv w j c x‖ ^ 2)
      (fun c _ => integral_nonneg fun x => by positivity) (Finset.mem_univ a)
  refine h1.trans ?_
  have h2 := congrArg norm key
  rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun c _ => integral_nonneg fun x => by positivity)] at h2
  rw [h2]
  exact norm_integral_conj_mul_le hw.l0 hw.memLp_lap

/-- The second derivatives are controlled by the Laplacian. -/
theorem Sm3.hess_le {w : Pos m → ℂ} (hw : Sm3 w) (j : Fin m) (a : Fin 3) (k : Fin m)
    (b : Fin 3) : ∫ x, ‖partialDeriv (partialDeriv w j a) k b x‖ ^ 2
      ≤ ∫ x, ‖lapC w x‖ ^ 2 := by
  have pair : ∀ i c l d, ∫ x, conj (partialDeriv (partialDeriv w i c) l d x)
        * partialDeriv (partialDeriv w i c) l d x
      = ∫ x, conj (partialDeriv (partialDeriv w i c) i c x)
        * partialDeriv (partialDeriv w l d) l d x := by
    intro i c l d
    have hc := hw.smooth
    have hi := contDiff_partialDeriv hc i c
    have hl := contDiff_partialDeriv hc l d
    -- move the derivative in `(l, d)`
    have s1 := ibp (j := l) (a := d) hi (contDiff_partialDeriv hi l d) (hw.l1 i c)
      (hw.l2 i c l d) (hw.l2 i c l d) (hw.l3 i c l d l d)
    have e : partialDeriv (partialDeriv (partialDeriv w i c) l d) l d
        = partialDeriv (partialDeriv (partialDeriv w l d) l d) i c := by
      rw [partialDeriv_comm hc i c l d, partialDeriv_comm hl i c l d]
    have s2 := ibp (j := i) (a := c) hi (contDiff_partialDeriv hl l d) (hw.l1 i c)
      (hw.l2 l d l d) (hw.l2 i c i c) (e ▸ hw.l3 i c l d l d)
    rw [e, s2] at s1
    exact (neg_injective s1).symm
  have hr : ∀ i c l d, ∫ x, conj (partialDeriv (partialDeriv w i c) l d x)
        * partialDeriv (partialDeriv w i c) l d x
      = ((∫ x, ‖partialDeriv (partialDeriv w i c) l d x‖ ^ 2 : ℝ) : ℂ) := by
    intro i c l d
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have key : ∑ p : Fin m × Fin 3, ∑ q : Fin m × Fin 3,
        (∫ x, ‖partialDeriv (partialDeriv w p.1 p.2) q.1 q.2 x‖ ^ 2)
      = ∫ x, ‖lapC w x‖ ^ 2 := by
    have hl : ∫ x, conj (lapC w x) * lapC w x = ((∫ x, ‖lapC w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Complex.conj_mul', Complex.ofReal_pow]
    have hsum : lapC w = fun x => ∑ p : Fin m × Fin 3,
        partialDeriv (partialDeriv w p.1 p.2) p.1 p.2 x := by
      funext x
      rw [Fintype.sum_prod_type]
      rfl
    have hi : ∀ p q : Fin m × Fin 3, Integrable fun x =>
        conj (partialDeriv (partialDeriv w p.1 p.2) p.1 p.2 x)
          * partialDeriv (partialDeriv w q.1 q.2) q.1 q.2 x := fun p q =>
      integrable_conj_mul (hw.l2 _ _ _ _) (hw.l2 _ _ _ _)
    have : ∫ x, conj (lapC w x) * lapC w x = ∑ p : Fin m × Fin 3, ∑ q : Fin m × Fin 3,
        ∫ x, conj (partialDeriv (partialDeriv w p.1 p.2) p.1 p.2 x)
          * partialDeriv (partialDeriv w q.1 q.2) q.1 q.2 x := by
      simp only [hsum, map_sum, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
      exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => hi p q
    rw [hl] at this
    have e : ∀ p q : Fin m × Fin 3,
        ∫ x, conj (partialDeriv (partialDeriv w p.1 p.2) p.1 p.2 x)
          * partialDeriv (partialDeriv w q.1 q.2) q.1 q.2 x
        = ((∫ x, ‖partialDeriv (partialDeriv w p.1 p.2) q.1 q.2 x‖ ^ 2 : ℝ) : ℂ) := fun p q =>
      (pair p.1 p.2 q.1 q.2).symm.trans (hr p.1 p.2 q.1 q.2)
    simp only [e, ← Complex.ofReal_sum] at this
    exact (Complex.ofReal_injective this).symm
  have single : ∀ (F : Fin m × Fin 3 → Fin m × Fin 3 → ℝ), (∀ p q, 0 ≤ F p q) →
      ∀ p q, F p q ≤ ∑ p', ∑ q', F p' q' := by
    intro F hF p q
    refine le_trans (Finset.single_le_sum (fun q' _ => hF p q') (Finset.mem_univ q)) ?_
    exact Finset.single_le_sum (f := fun p' => ∑ q', F p' q')
      (fun p' _ => Finset.sum_nonneg fun q' _ => hF p' q') (Finset.mem_univ p)
  rw [← key]
  exact single (fun p q => ∫ x, ‖partialDeriv (partialDeriv w p.1 p.2) q.1 q.2 x‖ ^ 2)
    (fun _ _ => integral_nonneg fun x => by positivity) (j, a) (k, b)

/-- A convolution of an `L²` function with a kernel is `Sm3`. -/
theorem sm3_conv {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ} (hf : MemLp f 2 volume) :
    Sm3 (conv k f) := by
  have hl : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  refine ⟨conv_contDiff hk hl, conv_memLp hk hf, fun j a => ?_, fun j a k' b => ?_,
    fun j a k' b l c => ?_⟩
  · rw [partialDeriv_conv hk hl]
    exact conv_memLp (hk.pd j a) hf
  · rw [partialDeriv_conv hk hl, partialDeriv_conv (hk.pd j a) hl]
    exact conv_memLp ((hk.pd j a).pd k' b) hf
  · rw [partialDeriv_conv hk hl, partialDeriv_conv (hk.pd j a) hl,
      partialDeriv_conv ((hk.pd j a).pd k' b) hl]
    exact conv_memLp (((hk.pd j a).pd k' b).pd l c) hf

/-- The Laplacian of a convolution. -/
theorem lapC_conv {k : Pos m → ℝ} (hk : Ker k) {f : Pos m → ℂ}
    (hf : LocallyIntegrable f volume) : lapC (conv k f) = conv (lapR k) f := by
  funext x
  rw [← sum_conv_pd_pd hk hf]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_conv hk hf, partialDeriv_conv (hk.pd j a) hf]

/-- `pd` of a difference. -/
theorem pd_sub {k l : Pos m → ℝ} (hk : Ker k) (hl : Ker l) (j : Fin m) (a : Fin 3) :
    pd (k - l) j a = pd k j a - pd l j a := by
  funext y
  change fderiv ℝ (k - l) y _ = fderiv ℝ k y _ - fderiv ℝ l y _
  rw [fderiv_sub ((hk.smooth.differentiable (by simp)) y) ((hl.smooth.differentiable (by simp)) y)]
  rfl

/-- A sequence in `L²` whose differences are dominated by those of convergent sequences has a
limit. -/
theorem exists_lim {D : ℕ → Pos m → ℂ} (hD : ∀ n, MemLp (D n) 2 volume)
    {b : ℕ → ℕ → ℝ} (hb : Tendsto (fun p : ℕ × ℕ => b p.1 p.2) atTop (𝓝 0))
    (h : ∀ n n', ‖(hD n).toLp _ - (hD n').toLp _‖ ≤ b n n') :
    ∃ d : Pos m → ℂ, MemLp d 2 volume ∧
      Tendsto (fun n => eLpNorm (D n - d) 2 volume) atTop (𝓝 0) := by
  have hc : CauchySeq fun n => (hD n).toLp (D n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hb
    rw [dist_eq_norm]
    exact h p.1 p.2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, Lp.memLp L, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD (L : Pos m → ℂ) (Lp.memLp L)).1
    (by rwa [Lp.toLp_coeFn L (Lp.memLp L)])
  exact this

/-- `Δu = g` with `u, g ∈ L²` implies `u ∈ H²`. -/
theorem h2_of_lap {u g : Pos m → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ φ : Pos m → ℂ, IsTestFunction φ → ∫ x, u x * lapC φ x = ∫ x, g x * φ x) :
    ∃ H : H2Fun m, H.u = u ∧ ∀ᵐ x, ∑ j, ∑ a, H.dd j a j a x = g x := by
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable one_le_two
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable one_le_two
  set ρ : ℕ → Pos m → ℝ := D69N.mollifier m with hρ
  have kρ : ∀ n, Ker (ρ n) := ker_mollifier
  -- the mollifications and their limits
  have hW : ∀ n, MemLp (conv (ρ n) u) 2 volume := fun n => conv_memLp (kρ n) hu
  have hG : ∀ n, MemLp (conv (ρ n) g) 2 volume := fun n => conv_memLp (kρ n) hg
  have tW : Tendsto (fun n => eLpNorm (conv (ρ n) u - u) 2 volume) atTop (𝓝 0) :=
    D69N.tendsto_eLpNorm_mollify_sub hu
  have tG : Tendsto (fun n => eLpNorm (conv (ρ n) g - g) 2 volume) atTop (𝓝 0) :=
    D69N.tendsto_eLpNorm_mollify_sub hg
  have lW : Tendsto (fun n => (hW n).toLp _) atTop (𝓝 (hu.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hW _ hu).2 tW
  have lG : Tendsto (fun n => (hG n).toLp _) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hG _ hg).2 tG
  set bW : ℕ → ℕ → ℝ := fun n n' => ‖(hW n).toLp _ - (hW n').toLp _‖ with hbW
  set bG : ℕ → ℕ → ℝ := fun n n' => ‖(hG n).toLp _ - (hG n').toLp _‖ with hbG
  have tbW : Tendsto (fun p : ℕ × ℕ => bW p.1 p.2) atTop (𝓝 0) := by
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 lW.cauchySeq
    simpa only [dist_eq_norm] using this
  have tbG : Tendsto (fun p : ℕ × ℕ => bG p.1 p.2) atTop (𝓝 0) := by
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 lG.cauchySeq
    simpa only [dist_eq_norm] using this
  -- the differences are convolutions with a kernel
  have nW : ∀ n n', n2 (conv (ρ n - ρ n') u) = bW n n' := by
    intro n n'
    rw [n2_eq_norm (conv_memLp ((kρ n).sub (kρ n')) hu)]
    rw [hbW, ← n2_eq_norm (conv_memLp ((kρ n).sub (kρ n')) hu), conv_sub_ker (kρ n) (kρ n') hul,
      n2_sub (hW n) (hW n')]
  have nG : ∀ n n', n2 (lapC (conv (ρ n - ρ n') u)) = bG n n' := by
    intro n n'
    have e : lapC (conv (ρ n - ρ n') u) = conv (ρ n) g - conv (ρ n') g := by
      rw [lapC_conv ((kρ n).sub (kρ n')) hul, conv_lap_eq h ((kρ n).sub (kρ n')),
        conv_sub_ker (kρ n) (kρ n') hgl]
    rw [e, n2_sub (hG n) (hG n')]
  -- first derivatives
  have hD : ∀ j a n, MemLp (conv (pd (ρ n) j a) u) 2 volume := fun j a n =>
    conv_memLp ((kρ n).pd j a) hu
  have D : ∀ j a, ∃ d : Pos m → ℂ, MemLp d 2 volume ∧
      Tendsto (fun n => eLpNorm (conv (pd (ρ n) j a) u - d) 2 volume) atTop (𝓝 0) := by
    intro j a
    refine exists_lim (hD j a) (b := fun n n' => Real.sqrt (bW n n' * bG n n')) ?_ fun n n' => ?_
    · simpa using (tbW.mul tbG).sqrt
    · have k := (kρ n).sub (kρ n')
      have hs := (sm3_conv k hu).grad_le j a
      rw [nW, nG, partialDeriv_conv k hul, ← n2_sq (conv_memLp (k.pd j a) hu),
        pd_sub (kρ n) (kρ n'), conv_sub_ker ((kρ n).pd j a) ((kρ n').pd j a) hul,
        n2_sub (hD j a n) (hD j a n')] at hs
      exact Real.le_sqrt_of_sq_le hs
  -- second derivatives
  have hDD : ∀ j a k b n, MemLp (conv (pd (pd (ρ n) j a) k b) u) 2 volume := fun j a k b n =>
    conv_memLp (((kρ n).pd j a).pd k b) hu
  have DD : ∀ j a k b, ∃ d : Pos m → ℂ, MemLp d 2 volume ∧
      Tendsto (fun n => eLpNorm (conv (pd (pd (ρ n) j a) k b) u - d) 2 volume) atTop (𝓝 0) := by
    intro j a k b
    refine exists_lim (hDD j a k b) tbG fun n n' => ?_
    have K := (kρ n).sub (kρ n')
    have hs := (sm3_conv K hu).hess_le j a k b
    rw [← n2_sq (sm3_conv K hu).memLp_lap, nG, partialDeriv_conv K hul,
      partialDeriv_conv (K.pd j a) hul, ← n2_sq (conv_memLp ((K.pd j a).pd k b) hu),
      pd_sub (kρ n) (kρ n'), pd_sub ((kρ n).pd j a) ((kρ n').pd j a),
      conv_sub_ker (((kρ n).pd j a).pd k b) (((kρ n').pd j a).pd k b) hul,
      n2_sub (hDD j a k b n) (hDD j a k b n')] at hs
    exact le_of_sq_le_sq hs (norm_nonneg _)
  choose d hd td using D
  choose dd hdd tdd using DD
  have cl : ∀ (k : Pos m → ℝ), Ker k → ∀ j a,
      HasWeakPartial (conv k u) (conv (pd k j a) u) j a := by
    intro k hk j a
    rw [← partialDeriv_conv hk hul]
    exact D69N.hasWeakPartial_of_contDiff ((conv_contDiff hk hul).of_le (by simp)) j a
  let H : H2Fun m :=
    { u := u
      d := d
      dd := dd
      u_memLp := hu
      d_memLp := hd
      weak := fun j a => weak_lim hW (hD j a) hu (hd j a) (fun n => cl _ (kρ n) j a) tW (td j a)
      dd_memLp := hdd
      weak2 := fun j a k b => weak_lim (hD j a) (hDD j a k b) (hd j a) (hdd j a k b)
        (fun n => cl _ ((kρ n).pd j a) k b) (td j a) (tdd j a k b) }
  refine ⟨H, rfl, ?_⟩
  change ∀ᵐ x, ∑ j, ∑ a, dd j a j a x = g x
  have L : Tendsto (fun n => ∑ j, ∑ a, (hDD j a j a n).toLp _) atTop
      (𝓝 (∑ j, ∑ a, (hdd j a j a).toLp _)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hDD j a j a) _ (hdd j a j a)).2 (tdd j a j a)
  have coe : ∀ (f : Fin m → Fin 3 → Lp ℂ 2 (volume : Measure (Pos m))),
      (⇑(∑ j, ∑ a, f j a) : Pos m → ℂ) =ᵐ[volume] fun x => ∑ j, ∑ a, f j a x := by
    intro f
    have s : ∀ {ι : Type} (t : Finset ι) (F : ι → Lp ℂ 2 (volume : Measure (Pos m))),
        (⇑(∑ i ∈ t, F i) : Pos m → ℂ) =ᵐ[volume] fun x => ∑ i ∈ t, F i x := by
      intro ι t F
      filter_upwards [Lp.coeFn_finsetSum t F] with x hx
      rw [hx, Finset.sum_apply]
    refine (s _ _).trans ?_
    have : ∀ᵐ x, ∀ j, (⇑(∑ a, f j a) : Pos m → ℂ) x = ∑ a, f j a x :=
      ae_all_iff.2 fun j => s _ _
    filter_upwards [this] with x hx
    exact Finset.sum_congr rfl fun j _ => hx j
  have e : ∀ n, ∑ j, ∑ a, (hDD j a j a n).toLp _ = (hG n).toLp _ := by
    intro n
    refine Lp.ext ?_
    have hall : ∀ᵐ x, ∀ j a, ((hDD j a j a n).toLp _ : Pos m → ℂ) x
        = conv (pd (pd (ρ n) j a) j a) u x :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun a => (hDD j a j a n).coeFn_toLp
    filter_upwards [coe (fun j a => (hDD j a j a n).toLp _), hall, (hG n).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h3]
    simp only [h2]
    rw [sum_conv_pd_pd (kρ n) hul, conv_lap_eq h (kρ n)]
  simp only [e] at L
  have E := tendsto_nhds_unique L lG
  have hall : ∀ᵐ x, ∀ j a, ((hdd j a j a).toLp _ : Pos m → ℂ) x = dd j a j a x :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => (hdd j a j a).coeFn_toLp
  filter_upwards [coe (fun j a => (hdd j a j a).toLp _), hall, hg.coeFn_toLp] with x h1 h2 h3
  rw [E, h3] at h1
  simp only [h2] at h1
  exact h1.symm

end Results.Wall.Reg

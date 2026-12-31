import Results.Wall.Regularity.Laplace

/-! Package A37, helpers: test functions are dense in `H²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos IsTestFunction partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {m : ℕ}

/-! ### The cut-off -/

/-- The cut-off at scale `n + 1`. -/
def chiN (m n : ℕ) (x : Pos m) : ℝ := D69N.cutoff m 1 (((n : ℝ) + 1)⁻¹ • x)

/-- `chiN` is the cut-off of D69N at radius `n + 1`. -/
theorem chiN_eq (n : ℕ) : chiN m n = D69N.cutoff m ((n : ℝ) + 1) := by
  funext x
  simp [chiN, D69N.cutoff]

/-- A smooth compactly supported function is `SmoothBdd`. -/
theorem smoothBdd_of_ker {k : Pos m → ℝ} (hk : Ker k) : SmoothBdd k := by
  refine ⟨hk.smooth, fun i _ => ?_⟩
  exact (hk.comp.iteratedFDeriv i).exists_bound_of_continuous
    (hk.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- The scaled cut-offs are kernels. -/
theorem ker_chiN (m n : ℕ) : Ker (chiN m n) := by
  rw [chiN_eq]
  exact ⟨D69N.cutoff_contDiff' m _, D69N.cutoff_hasCompactSupport m (by positivity)⟩

/-- The cut-off at scale one is a kernel. -/
theorem ker_cutoff_one (m : ℕ) : Ker (D69N.cutoff m 1) :=
  ⟨D69N.cutoff_contDiff' m _, D69N.cutoff_hasCompactSupport m one_pos⟩

/-- The partial derivative of a rescaled function. -/
theorem pd_comp_smul (F : Pos m → ℝ) (c : ℝ) (j : Fin m) (a : Fin 3) :
    pd (fun x => F (c • x)) j a = fun x => c * pd F j a (c • x) := by
  funext x
  simp only [pd]
  rw [fderiv_comp_smul]
  rfl

/-- A constant factor passes through `pd`. -/
theorem pd_const_mul {F : Pos m → ℝ} (hF : Differentiable ℝ F) (c : ℝ) (j : Fin m) (a : Fin 3) :
    pd (fun x => c * F x) j a = fun x => c * pd F j a x := by
  funext x
  simp only [pd]
  rw [fderiv_const_mul (hF x)]
  rfl

/-- The first derivatives of the scaled cut-off. -/
theorem pd_chiN (n : ℕ) (j : Fin m) (a : Fin 3) : pd (chiN m n) j a
    = fun x => ((n : ℝ) + 1)⁻¹ * pd (D69N.cutoff m 1) j a (((n : ℝ) + 1)⁻¹ • x) :=
  pd_comp_smul _ _ j a

/-- The second derivatives of the scaled cut-off. -/
theorem pd_pd_chiN (n : ℕ) (j : Fin m) (a : Fin 3) (k : Fin m) (b : Fin 3) :
    pd (pd (chiN m n) j a) k b = fun x => ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹
      * pd (pd (D69N.cutoff m 1) j a) k b (((n : ℝ) + 1)⁻¹ • x)) := by
  rw [pd_chiN, pd_const_mul, pd_comp_smul (pd (D69N.cutoff m 1) j a)]
  exact ((contDiff_pd (ker_cutoff_one m).smooth j a).comp
    (contDiff_const_smul _)).differentiable (n := ∞) (by simp)

/-- `(n + 1)⁻¹` tends to zero. -/
theorem tendsto_inv_succ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The cut-offs are eventually one at each point. -/
theorem chiN_eventually_one (x : Pos m) : ∀ᶠ n in atTop, chiN m n x = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  rw [chiN_eq]
  refine D69N.cutoff_eq_one m (by positivity) x fun j => (norm_le_pi_norm x j).trans ?_
  exact (Nat.le_ceil ‖x‖).trans ((Nat.cast_le.2 hn).trans (by linarith))

/-- The cut-off is within one of the constant one. -/
theorem norm_chiN_sub_one (n : ℕ) (x : Pos m) : ‖(chiN m n x : ℂ) - 1‖ ≤ 1 := by
  have h := D69N.cutoff_mem_Icc' m 1 (((n : ℝ) + 1)⁻¹ • x)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  unfold chiN
  constructor <;> linarith [h.1, h.2]

/-- The error of the cut-off tends to zero at each point. -/
theorem tendsto_chiN_sub_one (x : Pos m) (z : ℂ) :
    Tendsto (fun n => ((chiN m n x : ℂ) - 1) * z) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [chiN_eventually_one x] with n hn
  simp [hn]

/-- The norm of a function times a small factor tends to zero. -/
theorem tendsto_small_mul {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)⁻¹)
    (z : ℂ) : Tendsto (fun n => (c n : ℂ) * z) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ => C * ((n : ℝ) + 1)⁻¹ * ‖z‖) (fun n => ?_) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  · simpa using (tendsto_inv_succ.const_mul C).mul_const ‖z‖

/-! ### Cutting off an `H²` function -/

/-- `H` cut off at scale `n + 1`. -/
def cutH2 (H : H2Fun m) (n : ℕ) : H2Fun m := mulH2 H (chiN m n) (smoothBdd_of_ker (ker_chiN m n))

/-- Uniform bounds for the derivatives of the cut-offs. -/
theorem chiN_bounds (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ n j a (x : Pos m), |pd (chiN m n) j a x| ≤ C * ((n : ℝ) + 1)⁻¹) ∧
    (∀ n j a k b (x : Pos m), |pd (pd (chiN m n) j a) k b x| ≤ C * ((n : ℝ) + 1)⁻¹) := by
  have hb := smoothBdd_of_ker (ker_cutoff_one m)
  obtain ⟨C₁, hC₁⟩ := bdd_pd hb
  obtain ⟨C₂, hC₂⟩ := bdd_pd_pd hb
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun n j a x => ?_, fun n j a k b x => ?_⟩
  · have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [pd_chiN, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hC₁ j a _).trans ((le_max_left _ _).trans (le_max_right _ _))) h0
  · have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [pd_pd_chiN, abs_mul, abs_mul, abs_of_nonneg h0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) ?_
    exact (hC₂ j a k b _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The cut-off functions converge in `L²`. -/
theorem tendsto_cut_u (H : H2Fun m) :
    Tendsto (fun n => eLpNorm ((cutH2 H n).u - H.u) 2 volume) atTop (𝓝 0) := by
  refine D69N.tendsto_eLpNorm_two_of_dominated H.u_memLp
    (fun n => ((cutH2 H n).u_memLp.sub H.u_memLp).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have e : ((cutH2 H n).u - H.u) x = ((chiN m n x : ℂ) - 1) * H.u x := by
      change (chiN m n x : ℂ) * H.u x - H.u x = _
      ring
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_sub_one n x)
  · refine (tendsto_chiN_sub_one x (H.u x)).congr fun n => ?_
    change _ = (chiN m n x : ℂ) * H.u x - H.u x
    ring

/-- The first derivatives of the cut-off functions converge in `L²`. -/
theorem tendsto_cut_d (H : H2Fun m) (j : Fin m) (a : Fin 3) :
    Tendsto (fun n => eLpNorm ((cutH2 H n).d j a - H.d j a) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC0, h1, -⟩ := chiN_bounds m
  have hb : MemLp (fun x => ‖H.d j a x‖ + C * ‖H.u x‖) 2 volume :=
    (H.d_memLp j a).norm.add (H.u_memLp.norm.const_mul C)
  have e : ∀ n x, ((cutH2 H n).d j a - H.d j a) x
      = ((chiN m n x : ℂ) - 1) * H.d j a x + (pd (chiN m n) j a x : ℂ) * H.u x := by
    intro n x
    change (chiN m n x : ℂ) * H.d j a x + (pd (chiN m n) j a x : ℂ) * H.u x - H.d j a x = _
    ring
  refine D69N.tendsto_eLpNorm_two_of_dominated hb
    (fun n => (((cutH2 H n).d_memLp j a).sub (H.d_memLp j a)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [e]
    refine le_trans ?_ (le_abs_self _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_sub_one n x)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((h1 n j a x).trans ?_) (norm_nonneg _)
      exact mul_le_of_le_one_right hC0
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  · simp only [e]
    simpa using (tendsto_chiN_sub_one x (H.d j a x)).add
      (tendsto_small_mul (fun n => h1 n j a x) (H.u x))

/-- The second derivatives of the cut-off functions converge in `L²`. -/
theorem tendsto_cut_dd (H : H2Fun m) (j : Fin m) (a : Fin 3) (k : Fin m) (b : Fin 3) :
    Tendsto (fun n => eLpNorm ((cutH2 H n).dd j a k b - H.dd j a k b) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC0, h1, h2⟩ := chiN_bounds m
  have hb : MemLp (fun x => ‖H.dd j a k b x‖ + C * ‖H.d j a x‖ + C * ‖H.d k b x‖ + C * ‖H.u x‖)
      2 volume :=
    (((H.dd_memLp j a k b).norm.add ((H.d_memLp j a).norm.const_mul C)).add
      ((H.d_memLp k b).norm.const_mul C)).add (H.u_memLp.norm.const_mul C)
  have e : ∀ n x, ((cutH2 H n).dd j a k b - H.dd j a k b) x
      = ((chiN m n x : ℂ) - 1) * H.dd j a k b x + (pd (chiN m n) k b x : ℂ) * H.d j a x
        + (pd (chiN m n) j a x : ℂ) * H.d k b x
        + (pd (pd (chiN m n) j a) k b x : ℂ) * H.u x := by
    intro n x
    change (chiN m n x : ℂ) * H.dd j a k b x + (pd (chiN m n) k b x : ℂ) * H.d j a x
        + (pd (chiN m n) j a x : ℂ) * H.d k b x
        + (pd (pd (chiN m n) j a) k b x : ℂ) * H.u x - H.dd j a k b x = _
    ring
  have hle : ∀ n : ℕ, C * ((n : ℝ) + 1)⁻¹ ≤ C := fun n => mul_le_of_le_one_right hC0
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have bnd : ∀ (c : ℝ) (z : ℂ), |c| ≤ C → ‖(c : ℂ) * z‖ ≤ C * ‖z‖ := by
    intro c z hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  refine D69N.tendsto_eLpNorm_two_of_dominated hb
    (fun n => (((cutH2 H n).dd_memLp j a k b).sub (H.dd_memLp j a k b)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [e]
    refine le_trans ?_ (le_abs_self _)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiN_sub_one n x)
    · exact bnd _ _ ((h1 n k b x).trans (hle n))
    · exact bnd _ _ ((h1 n j a x).trans (hle n))
    · exact bnd _ _ ((h2 n j a k b x).trans (hle n))
  · simp only [e]
    simpa using (((tendsto_chiN_sub_one x (H.dd j a k b x)).add
      (tendsto_small_mul (fun n => h1 n k b x) (H.d j a x))).add
      (tendsto_small_mul (fun n => h1 n j a x) (H.d k b x))).add
      (tendsto_small_mul (fun n => h2 n j a k b x) (H.u x))

/-! ### Mollification -/

/-- The support of a mollification. -/
theorem tsupport_mollify (k : ℕ) (f : Pos m → ℂ) :
    tsupport (D69N.mollify k f)
      ⊆ Metric.cthickening (1 / ((k : ℝ) + 1)) (Function.support f) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
  have : ∃ t, (D69N.mollifier m k (x - t) : ℂ) * f t ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (by simp only [D69N.mollify, h, integral_zero])
  obtain ⟨t, ht⟩ := this
  refine Metric.mem_cthickening_of_dist_le x t _ _ (right_ne_zero_of_mul ht) ?_
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  by_contra hj
  have := D69N.mollifier_eq_zero_of_lt m k (x - t) j (not_le.1 hj)
  exact ht (by simp [this])

/-- The second derivatives of a mollified `H²` function. -/
theorem pd2_mollify (V : H2Fun m) (n : ℕ) (j : Fin m) (a : Fin 3) (k : Fin m) (b : Fin 3) :
    partialDeriv (partialDeriv (D69N.mollify n V.u) j a) k b = D69N.mollify n (V.dd j a k b) := by
  rw [D69N.partialDeriv_mollify_of_hasWeakPartial n (V.u_memLp.locallyIntegrable one_le_two)
      (V.weak j a),
    D69N.partialDeriv_mollify_of_hasWeakPartial n ((V.d_memLp j a).locallyIntegrable one_le_two)
      (V.weak2 j a k b)]

/-- From two norm limits to a bound for the square integral. -/
theorem sq_le_of_two {f g h : Pos m → ℂ} (hf : MemLp f 2 volume) (_hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) {ε : ℝ} (hε : 0 < ε)
    (h1 : eLpNorm (f - g) 2 volume < ENNReal.ofReal (Real.sqrt ε / 2))
    (h2 : eLpNorm (g - h) 2 volume < ENNReal.ofReal (Real.sqrt ε / 2)) :
    ∫ x, ‖f x - h x‖ ^ 2 ≤ ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have e : eLpNorm (f - h) 2 volume ≤ ENNReal.ofReal (Real.sqrt ε) := by
    have : f - h = (f - g) + (g - h) := by abel
    rw [this]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add h1.le h2.le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have e' : n2 (f - h) ≤ Real.sqrt ε := ENNReal.toReal_le_of_le_ofReal hs.le e
  calc ∫ x, ‖f x - h x‖ ^ 2 = n2 (f - h) ^ 2 := (n2_sq (hf.sub hh)).symm
    _ ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (n2_nonneg _) e' 2
    _ = ε := Real.sq_sqrt hε.le

/-- Test functions are dense in `H²`, with control of the support. -/
theorem h2_dense (H : H2Fun m) {ε : ℝ} (hε : 0 < ε) : ∃ φ : Pos m → ℂ, IsTestFunction φ ∧
    (∫ x, ‖φ x - H.u x‖ ^ 2) ≤ ε ∧ (∀ j a, (∫ x, ‖partialDeriv φ j a x - H.d j a x‖ ^ 2) ≤ ε) ∧
    (∀ j a k b, (∫ x, ‖partialDeriv (partialDeriv φ j a) k b x - H.dd j a k b x‖ ^ 2) ≤ ε) ∧
    tsupport φ ⊆ Metric.cthickening ε (Function.support H.u) := by
  set δ : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ε / 2) with hδ
  have δ0 : 0 < δ := ENNReal.ofReal_pos.2 (by
    have := Real.sqrt_pos.2 hε
    positivity)
  have ev : ∀ {F : ℕ → ℝ≥0∞}, Tendsto F atTop (𝓝 0) → ∀ᶠ n in atTop, F n < δ :=
    fun h => h.eventually (gt_mem_nhds δ0)
  have A : ∀ᶠ n in atTop, eLpNorm ((cutH2 H n).u - H.u) 2 volume < δ ∧
      (∀ j a, eLpNorm ((cutH2 H n).d j a - H.d j a) 2 volume < δ) ∧
      ∀ j a k b, eLpNorm ((cutH2 H n).dd j a k b - H.dd j a k b) 2 volume < δ := by
    refine (ev (tendsto_cut_u H)).and ((eventually_all.2 fun j => eventually_all.2 fun a =>
      ev (tendsto_cut_d H j a)).and (eventually_all.2 fun j => eventually_all.2 fun a =>
      eventually_all.2 fun k => eventually_all.2 fun b => ev (tendsto_cut_dd H j a k b)))
  obtain ⟨n, hn⟩ := A.exists
  set V := cutH2 H n with hV
  have B : ∀ᶠ k : ℕ in atTop, eLpNorm (D69N.mollify k V.u - V.u) 2 volume < δ ∧
      (∀ j a, eLpNorm (D69N.mollify k (V.d j a) - V.d j a) 2 volume < δ) ∧
      (∀ j a k' b, eLpNorm (D69N.mollify k (V.dd j a k' b) - V.dd j a k' b) 2 volume < δ) ∧
      1 / ((k : ℝ) + 1) ≤ ε := by
    refine (ev (D69N.tendsto_eLpNorm_mollify_sub V.u_memLp)).and ((eventually_all.2 fun j =>
      eventually_all.2 fun a => ev (D69N.tendsto_eLpNorm_mollify_sub (V.d_memLp j a))).and
      ((eventually_all.2 fun j => eventually_all.2 fun a => eventually_all.2 fun k' =>
        eventually_all.2 fun b => ev (D69N.tendsto_eLpNorm_mollify_sub (V.dd_memLp j a k' b))).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε))))
  obtain ⟨k, hk, hkd, hkdd, hkε⟩ := B.exists
  have Vc : HasCompactSupport V.u := by
    have := (ker_chiN m n).comp.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact this.mul_right
  refine ⟨D69N.mollify k V.u,
    D69N.isTestFunction_mollify k (V.u_memLp.locallyIntegrable one_le_two) Vc,
    ?_, fun j a => ?_, fun j a k' b => ?_, ?_⟩
  · exact sq_le_of_two (D69N.mollify_memLp k V.u_memLp) V.u_memLp H.u_memLp hε hk hn.1
  · rw [D69N.partialDeriv_mollify_of_hasWeakPartial k (V.u_memLp.locallyIntegrable one_le_two)
      (V.weak j a)]
    exact sq_le_of_two (D69N.mollify_memLp k (V.d_memLp j a)) (V.d_memLp j a) (H.d_memLp j a) hε
      (hkd j a) (hn.2.1 j a)
  · rw [pd2_mollify]
    exact sq_le_of_two (D69N.mollify_memLp k (V.dd_memLp j a k' b)) (V.dd_memLp j a k' b)
      (H.dd_memLp j a k' b) hε (hkdd j a k' b) (hn.2.2 j a k' b)
  · refine (tsupport_mollify k V.u).trans ((Metric.cthickening_mono hkε _).trans
      (Metric.cthickening_subset_of_subset ε fun x hx => ?_))
    exact right_ne_zero_of_mul (a := (chiN m n x : ℂ)) hx

end Results.Wall.Reg

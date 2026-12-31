import Results.Wall.Regularity.Basic
import D69N.Foundations.Mollify
import D69N.Route.OperatorCoreAuxHardy

/-! Package A37, helpers: functions with weak derivatives in all variables but the first. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Molecule coulomb nuclearRepulsion partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Reg

variable {n : ℕ}

/-! ### Splitting off the first variable -/

/-- `(x, y) ↦ (x, y)` as a point of `(ℝ³)^(n+1)` preserves the volume. -/
theorem mp_cons : MeasurePreserving
    (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1))) volume volume ∧
    MeasurableEmbedding (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1))) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm := by
    funext p
    change _ = Fin.insertNth (α := fun _ => E3) 0 p.1 p.2
    rw [Fin.insertNth_zero']
  rw [e]
  exact ⟨h, MeasurableEquiv.measurableEmbedding _⟩

/-- Fubini for `z = (x, y)`, for nonnegative functions. -/
theorem lintegral_cons {F : Pos (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ x : E3, ∫⁻ y : Pos n, F (Fin.cons x y) := by
  have h := (mp_cons (n := n)).1
  rw [← h.lintegral_comp hF, Measure.volume_eq_prod, lintegral_prod]
  exact (hF.comp h.measurable).aemeasurable

/-- Fubini for `z = (x, y)`, for integrable functions. -/
theorem integral_cons {F : Pos (n + 1) → ℂ} (hF : Integrable F) :
    Integrable (fun x : E3 => ∫ y : Pos n, F (Fin.cons x y)) ∧
      ∫ z, F z = ∫ x : E3, ∫ y : Pos n, F (Fin.cons x y) := by
  have h := mp_cons (n := n)
  have hi : Integrable (fun p : E3 × Pos n => F (Fin.cons p.1 p.2)) (volume.prod volume) :=
    (h.1.integrable_comp_emb h.2).2 hF
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← h.1.integral_comp h.2 F, Measure.volume_eq_prod]
  exact integral_prod _ hi

/-! ### A factor depending on the first variable -/

/-- A rough bounded function of the first variable commutes with the other weak derivatives. -/
theorem weak_first {f g : Pos (n + 1) → ℂ} {j : Fin n} {a : Fin 3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (h : HasWeakPartial f g j.succ a) {θ : E3 → ℂ} (hθ : Measurable θ)
    {C : ℝ} (hC : ∀ x, ‖θ x‖ ≤ C) :
    HasWeakPartial (fun z => θ (z 0) * f z) (fun z => θ (z 0) * g z) j.succ a := by
  intro φ hφ
  set P : Pos (n + 1) → ℂ := fun z => f z * partialDeriv φ j.succ a z + g z * φ z with hP
  have i1 : Integrable fun z => f z * partialDeriv φ j.succ a z :=
    hf.integrable_mul (hφ.partialDeriv j.succ a).memLp_two
  have i2 : Integrable fun z => g z * φ z := hg.integrable_mul hφ.memLp_two
  have iP : Integrable P := i1.add i2
  have mθ : AEStronglyMeasurable (fun z : Pos (n + 1) => θ (z 0)) volume :=
    (hθ.comp (measurable_pi_apply 0)).aestronglyMeasurable
  have iθ : Integrable fun z => θ (z 0) * P z :=
    iP.bdd_mul mθ (ae_of_all _ fun z => hC _)
  set K : E3 → ℂ := fun x => ∫ y : Pos n, P (Fin.cons x y) with hK
  have zero : ∀ᵐ x, K x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (integral_cons iP).1.locallyIntegrable
      fun ψ hψ hψc => ?_
    obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ.continuous
    have hψ0 : ContDiff ℝ ∞ fun z : Pos (n + 1) => (ψ (z 0) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (hψ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0).contDiff)
    have htest : IsTestFunction fun z => (ψ (z 0) : ℂ) * φ z :=
      ⟨hψ0.mul hφ.1, hφ.2.mul_left⟩
    have hd : ∀ z, partialDeriv (fun z => (ψ (z 0) : ℂ) * φ z) j.succ a z
        = (ψ (z 0) : ℂ) * partialDeriv φ j.succ a z := by
      intro z
      rw [D69N.partialDeriv_mul ((hψ0.differentiable (by simp)) z)
        ((hφ.1.differentiable (by simp)) z)]
      have e0 : partialDeriv (fun z : Pos (n + 1) => (ψ (z 0) : ℂ)) j.succ a z = 0 := by
        have h1 : HasFDerivAt (fun z : Pos (n + 1) => (ψ (z 0) : ℂ))
            (Complex.ofRealCLM.comp ((fderiv ℝ ψ (z 0)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0))) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z
            (((hψ.differentiable (by simp)) (z 0)).hasFDerivAt.comp z
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0).hasFDerivAt)
        unfold partialDeriv
        rw [h1.fderiv]
        simp
      rw [e0]
      ring
    have w := h _ htest
    simp only [hd] at w
    have iψ : Integrable fun z => (ψ (z 0) : ℂ) * P z :=
      iP.bdd_mul (c := B) hψ0.continuous.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa using hB (z 0))
    have e1 : ∫ x, ψ x • K x = ∫ z, (ψ (z 0) : ℂ) * P z := by
      rw [(integral_cons iψ).2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hK, Complex.real_smul, Fin.cons_zero]
      rw [integral_const_mul]
    rw [e1]
    have j1 : Integrable fun z => f z * ((ψ (z 0) : ℂ) * partialDeriv φ j.succ a z) := by
      have := i1.bdd_mul (c := B) hψ0.continuous.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa using hB (z 0))
      exact this.congr (ae_of_all _ fun z => by ring)
    have j2 : Integrable fun z => g z * ((ψ (z 0) : ℂ) * φ z) := by
      have := i2.bdd_mul (c := B) hψ0.continuous.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa using hB (z 0))
      exact this.congr (ae_of_all _ fun z => by ring)
    have e2 : (fun z => (ψ (z 0) : ℂ) * P z) = fun z =>
        f z * ((ψ (z 0) : ℂ) * partialDeriv φ j.succ a z) + g z * ((ψ (z 0) : ℂ) * φ z) := by
      funext z
      simp only [hP]
      ring
    rw [e2, integral_add j1 j2, w, neg_add_cancel]
  have total : ∫ z, θ (z 0) * P z = 0 := by
    rw [(integral_cons iθ).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [zero] with x hx
    simp only [Fin.cons_zero, Pi.zero_apply]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ hx
  have k1 : Integrable fun z => θ (z 0) * f z * partialDeriv φ j.succ a z := by
    have := i1.bdd_mul mθ (ae_of_all _ fun z => hC (z 0))
    exact this.congr (ae_of_all _ fun z => by ring)
  have k2 : Integrable fun z => θ (z 0) * g z * φ z := by
    have := i2.bdd_mul mθ (ae_of_all _ fun z => hC (z 0))
    exact this.congr (ae_of_all _ fun z => by ring)
  have e3 : (fun z => θ (z 0) * P z) = fun z =>
      θ (z 0) * f z * partialDeriv φ j.succ a z + θ (z 0) * g z * φ z := by
    funext z
    simp only [hP]
    ring
  rw [e3, integral_add k1 k2] at total
  exact eq_neg_of_add_eq_zero_left total

/-! ### Hardy's inequality in the variables with derivatives -/

/-- Hardy's inequality for the mollification, slice by slice. -/
theorem hardy_mollify {w : Pos (n + 1) → ℂ} {g : Fin n → Fin 3 → Pos (n + 1) → ℂ}
    (hw : MemLp w 2 volume) (hg : ∀ j a, MemLp (g j a) 2 volume)
    (hd : ∀ j a, HasWeakPartial w (g j a) j.succ a) {R : E3 → Pos n → E3}
    (hR : Measurable fun z : Pos (n + 1) => R (z 0) (Fin.tail z)) (j : Fin n)
    (hr : ∀ x, Differentiable ℝ (R x))
    (hrv : ∀ x (y : Pos n) (a : Fin 3), fderiv ℝ (R x) y
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖D69N.mollify k w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)
      ≤ ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2) := by
  have hl : LocallyIntegrable w volume := hw.locallyIntegrable one_le_two
  set W := D69N.mollify k w with hW
  have sW : ContDiff ℝ ∞ W := D69N.mollify_contDiff k hl
  have dW : ∀ a, partialDeriv W j.succ a = D69N.mollify k (g j a) := fun a =>
    D69N.partialDeriv_mollify_of_hasWeakPartial k hl (hd j a)
  have mW : MemLp W 2 volume := D69N.mollify_memLp k hw
  have mG : ∀ a, MemLp (D69N.mollify k (g j a)) 2 volume := fun a =>
    D69N.mollify_memLp k (hg j a)
  -- squares of the slices
  have sq : ∀ {F : Pos (n + 1) → ℂ}, MemLp F 2 volume → Continuous F →
      (∀ᵐ x : E3, MemLp (fun y : Pos n => F (Fin.cons x y)) 2 volume) ∧
      ∫⁻ x : E3, ∫⁻ y : Pos n, ENNReal.ofReal (‖F (Fin.cons x y)‖ ^ 2)
        = ENNReal.ofReal (∫ z, ‖F z‖ ^ 2) := by
    intro F hF hFc
    have hi : Integrable fun z => ‖F z‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
    have m : Measurable fun z => ENNReal.ofReal (‖F z‖ ^ 2) :=
      (hFc.norm.pow 2).measurable.ennreal_ofReal
    have e : ∫⁻ x : E3, ∫⁻ y : Pos n, ENNReal.ofReal (‖F (Fin.cons x y)‖ ^ 2)
        = ENNReal.ofReal (∫ z, ‖F z‖ ^ 2) := by
      rw [← lintegral_cons m, ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun z => by positivity)]
    refine ⟨?_, e⟩
    have fin : ∀ᵐ x : E3, ∫⁻ y : Pos n, ENNReal.ofReal (‖F (Fin.cons x y)‖ ^ 2) < ⊤ := by
      refine ae_lt_top ?_ (by rw [e]; exact ENNReal.ofReal_ne_top)
      exact Measurable.lintegral_prod_right' (ν := (volume : Measure (Pos n)))
        (f := fun p : E3 × Pos n => ENNReal.ofReal (‖F (Fin.cons p.1 p.2)‖ ^ 2))
        (m.comp (mp_cons (n := n)).1.measurable)
    filter_upwards [fin] with x hx
    have c : Continuous fun y : Pos n => F (Fin.cons x y) :=
      hFc.comp (Continuous.finCons continuous_const continuous_id)
    refine (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2
      ⟨(c.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
    exact hx
  have s0 := sq mW sW.continuous
  have sa := fun a => sq (mG a) (D69N.mollify_continuous k ((hg j a).locallyIntegrable one_le_two))
  have m1 : Measurable fun z : Pos (n + 1) =>
      ENNReal.ofReal (‖W z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2) :=
    ((sW.continuous.norm.pow 2).measurable.div (hR.norm.pow_const 2)).ennreal_ofReal
  rw [lintegral_cons m1]
  have slice : ∀ᵐ x : E3, ∫⁻ y : Pos n, ENNReal.ofReal
        (‖W (Fin.cons x y)‖ ^ 2 / ‖R ((Fin.cons x y : Pos (n + 1)) 0)
          (Fin.tail (Fin.cons x y : Pos (n + 1)))‖ ^ 2)
      ≤ ENNReal.ofReal 4 * ∑ a : Fin 3, ∫⁻ y : Pos n,
          ENNReal.ofReal (‖D69N.mollify k (g j a) (Fin.cons x y)‖ ^ 2) := by
    filter_upwards [s0.1, ae_all_iff.2 fun a => (sa a).1] with x h0 ha
    simp only [Fin.cons_zero, Fin.tail_cons]
    set u : Pos n → ℂ := fun y => W (Fin.cons x y) with hu
    set L : Pos n →L[ℝ] Pos (n + 1) := ContinuousLinearMap.pi fun i =>
      Fin.cases (motive := fun _ => Pos n →L[ℝ] E3) 0
        (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i) i with hL
    have eL : ∀ y : Pos n, (Fin.cons x y : Pos (n + 1)) = L y + Fin.cons x 0 := by
      intro y
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [hL]
    have hc : ∀ y : Pos n, HasFDerivAt (fun y : Pos n => (Fin.cons x y : Pos (n + 1))) L y := by
      intro y
      have : (fun y : Pos n => (Fin.cons x y : Pos (n + 1))) = fun y => L y + Fin.cons x 0 :=
        funext eL
      rw [this]
      exact L.hasFDerivAt.add_const _
    have hu1 : ∀ y, HasFDerivAt u ((fderiv ℝ W (Fin.cons x y)).comp L) y := fun y =>
      (((sW.differentiable (by simp)) _).hasFDerivAt).comp y (hc y)
    have cu : ContDiff ℝ 1 u := by
      have : ContDiff ℝ 1 fun y : Pos n => (Fin.cons x y : Pos (n + 1)) := by
        rw [funext eL]
        exact L.contDiff.add contDiff_const
      exact (sW.of_le (by exact_mod_cast le_top)).comp this
    have du : ∀ a, partialDeriv u j a = fun y => D69N.mollify k (g j a) (Fin.cons x y) := by
      intro a
      funext y
      rw [← dW a]
      unfold partialDeriv
      rw [(hu1 y).fderiv]
      change fderiv ℝ W _ (L _) = fderiv ℝ W _ _
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hL]
      · by_cases hi : i = j
        · subst hi
          simp [hL]
        · simp [hL, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne hi)]
    have H := D69N.integral_norm_sq_div_norm_sq_le cu j h0 (fun a => by rw [du a]; exact ha a)
      (hr x) (hrv x)
    have ia : ∀ a, Integrable fun y : Pos n => ‖D69N.mollify k (g j a) (Fin.cons x y)‖ ^ 2 :=
      fun a => (memLp_two_iff_integrable_sq_norm (ha a).aestronglyMeasurable).1 (ha a)
    have e1 : ∫⁻ y : Pos n, ENNReal.ofReal (‖W (Fin.cons x y)‖ ^ 2 / ‖R x y‖ ^ 2)
        = ENNReal.ofReal (∫ y, ‖u y‖ ^ 2 / ‖R x y‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal H.1 (ae_of_all _ fun y => by positivity)).symm
    have e2 : ∀ a, ∫⁻ y : Pos n, ENNReal.ofReal (‖D69N.mollify k (g j a) (Fin.cons x y)‖ ^ 2)
        = ENNReal.ofReal (∫ y, ‖partialDeriv u j a y‖ ^ 2) := by
      intro a
      rw [du a]
      exact (ofReal_integral_eq_lintegral_ofReal (ia a) (ae_of_all _ fun y => by positivity)).symm
    simp only [e1, e2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun y => by positivity,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal H.2
  refine (lintegral_mono_ae slice).trans ?_
  have mx : ∀ a, Measurable fun x : E3 => ∫⁻ y : Pos n,
      ENNReal.ofReal (‖D69N.mollify k (g j a) (Fin.cons x y)‖ ^ 2) := by
    intro a
    have m : Measurable fun z => ENNReal.ofReal (‖D69N.mollify k (g j a) z‖ ^ 2) :=
      ((D69N.mollify_continuous k ((hg j a).locallyIntegrable one_le_two)).norm.pow
        2).measurable.ennreal_ofReal
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure (Pos n)))
      (f := fun p : E3 × Pos n =>
        ENNReal.ofReal (‖D69N.mollify k (g j a) (Fin.cons p.1 p.2)‖ ^ 2))
      (m.comp (mp_cons (n := n)).1.measurable)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun a _ => mx a,
    ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun z => by positivity]
  refine mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _
  rw [(sa a).2]
  exact ENNReal.ofReal_le_ofReal (D69N.integral_norm_mollify_sq_le k (hg j a))

/-- `|w|² / |r|²` is integrable if `w` has derivatives in the variables on which `r` depends. -/
theorem integrable_hardy {w : Pos (n + 1) → ℂ} {g : Fin n → Fin 3 → Pos (n + 1) → ℂ}
    (hw : MemLp w 2 volume) (hg : ∀ j a, MemLp (g j a) 2 volume)
    (hd : ∀ j a, HasWeakPartial w (g j a) j.succ a) {R : E3 → Pos n → E3}
    (hR : Measurable fun z : Pos (n + 1) => R (z 0) (Fin.tail z)) (j : Fin n)
    (hr : ∀ x, Differentiable ℝ (R x))
    (hrv : ∀ x (y : Pos n) (a : Fin 3), fderiv ℝ (R x) y
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable fun z => ‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2 := by
  obtain ⟨σ, -, hσ⟩ := D69N.exists_subseq_ae_tendsto_mollify hw
  set F : ℕ → Pos (n + 1) → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal (‖D69N.mollify (σ k) w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2) with hF
  have mF : ∀ k, Measurable (F k) := fun k =>
    (((D69N.mollify_continuous (σ k) (hw.locallyIntegrable one_le_two)).norm.pow
      2).measurable.div (hR.norm.pow_const 2)).ennreal_ofReal
  have m : AEStronglyMeasurable (fun z => ‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2) volume :=
    (hw.aestronglyMeasurable.norm.pow 2).div₀ (hR.norm.pow_const 2).aestronglyMeasurable
  refine ⟨m, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by positivity)]
  have lim : ∀ᵐ z, ENNReal.ofReal (‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)
      = liminf (fun k => F k z) atTop := by
    filter_upwards [hσ] with z hz
    exact (ENNReal.tendsto_ofReal ((hz.norm.pow 2).div_const _)).liminf_eq.symm
  rw [lintegral_congr_ae lim]
  refine lt_of_le_of_lt (lintegral_liminf_le mF) (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := 4 * ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2)))
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
  exact hardy_mollify hw hg hd hR j hr hrv (σ k)

/-- `|w|² / |r|` is integrable. -/
theorem integrable_cou {w : Pos (n + 1) → ℂ} {g : Fin n → Fin 3 → Pos (n + 1) → ℂ}
    (hw : MemLp w 2 volume) (hg : ∀ j a, MemLp (g j a) 2 volume)
    (hd : ∀ j a, HasWeakPartial w (g j a) j.succ a) {R : E3 → Pos n → E3}
    (hR : Measurable fun z : Pos (n + 1) => R (z 0) (Fin.tail z)) (j : Fin n)
    (hr : ∀ x, Differentiable ℝ (R x))
    (hrv : ∀ x (y : Pos n) (a : Fin 3), fderiv ℝ (R x) y
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable fun z => (1 / ‖R (z 0) (Fin.tail z)‖) * ‖w z‖ ^ 2 := by
  have h2 := integrable_hardy hw hg hd hR j hr hrv
  have h0 : Integrable fun z => ‖w z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  refine (h0.add h2).mono'
    (((measurable_const.div hR.norm).aestronglyMeasurable).mul
      (hw.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set t := ‖R (z 0) (Fin.tail z)‖
  have ht : 1 / t ≤ 1 + 1 / t ^ 2 := by
    have : 1 / t ^ 2 = (1 / t) ^ 2 := by rw [div_pow, one_pow]
    rw [this]
    nlinarith [sq_nonneg (1 / t - 1)]
  calc 1 / t * ‖w z‖ ^ 2 ≤ (1 + 1 / t ^ 2) * ‖w z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = ‖w z‖ ^ 2 + ‖w z‖ ^ 2 / t ^ 2 := by ring

/-! ### The potential of a `ZState` -/

/-- The potential energy of a `ZState` converges. -/
theorem zpot_int (mol : Molecule) (E : ℝ) {T : E3 → E3} (hT : Measurable T) {r : ℕ}
    (w : ZState r n) (l : Lab r n) :
    Integrable fun z => zpot mol E (T (z 0)) (z 1) (spec z) * ‖w.w l z‖ ^ 2 := by
  have hw := w.w_memLp l
  have h0 : Integrable fun z => ‖w.w l z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have key : ∀ (R : E3 → Pos (n + 1) → E3),
      (Measurable fun z : Pos (n + 2) => R (z 0) (Fin.tail z)) → ∀ j : Fin (n + 1),
      (∀ x, Differentiable ℝ (R x)) →
      (∀ x (y : Pos (n + 1)) (a : Fin 3), fderiv ℝ (R x) y
        (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) →
      Integrable fun z => (1 / ‖R (z 0) (Fin.tail z)‖) * ‖w.w l z‖ ^ 2 :=
    fun R hR j hr hrv => integrable_cou (g := fun j a => w.g j a l) hw
      (fun j a => w.g_memLp j a l) (fun j a => w.weak j a l) hR j hr hrv
  have mT : Measurable fun z : Pos (n + 2) => T (z 0) := hT.comp (measurable_pi_apply 0)
  have mt : ∀ i : Fin (n + 1), Measurable fun z : Pos (n + 2) => Fin.tail (α := fun _ => E3) z i :=
    fun i => measurable_pi_apply i.succ
  -- the centre `c ± x/2` against a spectator or a nucleus
  have centre : ∀ (s : ℝ) (a : Fin n),
      Integrable fun z => cou (z 1 + s • T (z 0) - spec z a) * ‖w.w l z‖ ^ 2 := by
    intro s a
    refine key (fun x y => y 0 + s • T x - y a.succ)
      (((mt 0).add (mT.const_smul s)).sub (mt a.succ)) 0 (fun x => by fun_prop) fun x y b => ?_
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 1)) y).add_const (s • T x)).sub
      (hasFDerivAt_apply (𝕜 := ℝ) a.succ y)
    have e : (fun y : Pos (n + 1) => y 0 + s • T x - y a.succ)
        = (fun y : Pos (n + 1) => y 0 + s • T x) - fun y : Pos (n + 1) => y a.succ := rfl
    rw [e, h.fderiv]
    simp
  have nucl : ∀ (s : ℝ) (m : Fin mol.M),
      Integrable fun z => cou (z 1 + s • T (z 0) - mol.pos m) * ‖w.w l z‖ ^ 2 := by
    intro s m
    refine key (fun x y => y 0 + s • T x - mol.pos m)
      (((mt 0).add (mT.const_smul s)).sub_const _) 0 (fun x => by fun_prop) fun x y b => ?_
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 1)) y).add_const (s • T x)).sub_const
      (mol.pos m)
    rw [h.fderiv]
    simp
  have spn : ∀ (a : Fin n) (m : Fin mol.M),
      Integrable fun z => (1 / ‖spec z a - mol.pos m‖) * ‖w.w l z‖ ^ 2 := by
    intro a m
    refine key (fun _ y => y a.succ - mol.pos m) ((mt a.succ).sub_const _) a.succ
      (fun x => by fun_prop) fun x y b => ?_
    rw [fderiv_sub_const, (hasFDerivAt_apply (𝕜 := ℝ) a.succ y).fderiv]
    simp
  have spp : ∀ (a b : Fin n), a ≠ b →
      Integrable fun z => (1 / ‖spec z a - spec z b‖) * ‖w.w l z‖ ^ 2 := by
    intro a b hab
    refine key (fun _ y => y a.succ - y b.succ) ((mt a.succ).sub (mt b.succ)) a.succ
      (fun x => by fun_prop) fun x y c => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) a.succ y).sub (hasFDerivAt_apply (𝕜 := ℝ) b.succ y)
    have e : (fun y : Pos (n + 1) => y a.succ - y b.succ)
        = (fun y : Pos (n + 1) => y a.succ) - fun y : Pos (n + 1) => y b.succ := rfl
    rw [e, h.fderiv]
    have : b.succ ≠ a.succ := (Fin.succ_injective _).ne hab.symm
    simp [Pi.single_eq_of_ne this]
  -- assembly
  have A : Integrable fun z => (∑ a, (cou (z 1 + (1 / 2 : ℝ) • T (z 0) - spec z a)
        + cou (z 1 - (1 / 2 : ℝ) • T (z 0) - spec z a))) * ‖w.w l z‖ ^ 2 := by
    simp only [Finset.sum_mul, add_mul]
    refine integrable_finsetSum _ fun a _ => (centre (1 / 2) a).add ?_
    simpa only [neg_smul, ← sub_eq_add_neg] using centre (-(1 / 2)) a
  have B : ∀ s : ℝ,
      Integrable fun z => npot cou mol (z 1 + s • T (z 0)) * ‖w.w l z‖ ^ 2 := by
    intro s
    simp only [npot, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun m _ => (nucl s m).const_mul _
  have B' : Integrable fun z => npot cou mol (z 1 - (1 / 2 : ℝ) • T (z 0)) * ‖w.w l z‖ ^ 2 := by
    simpa only [neg_smul, ← sub_eq_add_neg] using B (-(1 / 2))
  have C : Integrable fun z => coulomb mol n (spec z) * ‖w.w l z‖ ^ 2 := by
    have e : (fun z : Pos (n + 2) => coulomb mol n (spec z) * ‖w.w l z‖ ^ 2) = fun z =>
        (-(∑ a, ∑ m, (mol.charge m : ℝ) * ((1 / ‖spec z a - mol.pos m‖) * ‖w.w l z‖ ^ 2))
          + ∑ a, ∑ b with a < b, (1 / ‖spec z a - spec z b‖) * ‖w.w l z‖ ^ 2)
          + nuclearRepulsion mol * ‖w.w l z‖ ^ 2 := by
      funext z
      simp only [coulomb, add_mul, neg_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg ?_) rfl) rfl
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    have s1 : Integrable fun z => ∑ a, ∑ m,
        (mol.charge m : ℝ) * ((1 / ‖spec z a - mol.pos m‖) * ‖w.w l z‖ ^ 2) :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ => (spn a m).const_mul _
    have s2 : Integrable fun z => ∑ a, ∑ b with a < b,
        (1 / ‖spec z a - spec z b‖) * ‖w.w l z‖ ^ 2 :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b hb =>
        spp a b (ne_of_lt (Finset.mem_filter.1 hb).2)
    rw [e]
    exact (s1.neg.add s2).add (h0.const_mul (nuclearRepulsion mol))
  have D := (((A.sub (B (1 / 2))).sub B').add C).sub (h0.const_mul E)
  refine D.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, zpot, wpot]
  ring

end Results.Wall.Reg

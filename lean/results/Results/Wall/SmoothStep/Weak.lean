import Results.Wall.SmoothStep.Adjoint

/-! Weak derivatives of `ten χ θ G`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.SS

variable {n : ℕ} {χ θ : E3 → ℂ} {G G' : Pos (n + 1) → ℂ}

/-- The last `n` positions, as a linear map. -/
def tailL : Pos (n + 1) →L[ℝ] Pos n :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ

/-- `w ↦ (0, w)`, as a linear map. -/
def consL : Pos n →L[ℝ] Pos (n + 1) :=
  ContinuousLinearMap.pi (Fin.cases 0 fun k => ContinuousLinearMap.proj k)

/-- `Fin.cons` as a sum of two linear maps. -/
theorem cons_eq (x : E3) (w : Pos n) :
    (Fin.cons x w : Pos (n + 1)) = Pi.single 0 x + consL w := by
  funext k
  induction k using Fin.cases with
  | zero => simp [consL]
  | succ k => simp [consL]

/-- `consL` on a single coordinate. -/
theorem consL_single (j : Fin n) (v : E3) :
    consL (Pi.single j v) = (Pi.single j.succ v : Pos (n + 1)) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [consL, (Fin.succ_ne_zero j).symm]
  | succ k =>
    by_cases h : k = j
    · subst h; simp [consL]
    · simp [consL, h]

/-- `tailL` on a single coordinate. -/
theorem tailL_single_succ (j : Fin n) (v : E3) :
    tailL (Pi.single j.succ v : Pos (n + 1)) = Pi.single j v := by
  funext k
  by_cases h : k = j
  · subst h; simp [tailL]
  · simp [tailL, h]

/-- A test function restricted to fixed `x` is a test function. -/
theorem isTest_sect {φ : Pos (n + 1) → ℂ} (hφ : IsTestFunction φ) (x : E3) :
    IsTestFunction fun w : Pos n => φ (Fin.cons x w) := by
  constructor
  · simp only [cons_eq x]
    exact hφ.1.comp (contDiff_const.add consL.contDiff)
  · refine HasCompactSupport.of_support_subset_isCompact (hφ.2.image tailL.continuous) ?_
    intro w hw
    exact ⟨Fin.cons x w, subset_tsupport _ hw, by funext k; simp [tailL]⟩

/-- The derivatives of a section of a test function. -/
theorem partialDeriv_sect {φ : Pos (n + 1) → ℂ} (hφ : IsTestFunction φ) (x : E3) (w : Pos n)
    (j : Fin n) (a : Fin 3) :
    partialDeriv (fun v : Pos n => φ (Fin.cons x v)) j a w
      = partialDeriv φ j.succ a (Fin.cons x w) := by
  have h1 : HasFDerivAt (fun v : Pos n => (Fin.cons x v : Pos (n + 1))) consL w := by
    simp only [cons_eq x]
    exact consL.hasFDerivAt.const_add _
  have h2 := ((hφ.1.differentiable (by simp)) (Fin.cons x w)).hasFDerivAt.comp w h1
  have e : fderiv ℝ (fun v : Pos n => φ (Fin.cons x v)) w
      = (fderiv ℝ φ (Fin.cons x w)).comp consL := h2.fderiv
  simp only [partialDeriv, e, ContinuousLinearMap.comp_apply, consL_single]

/-- The weak derivative in `(c, y)` holds for almost every `x`. -/
theorem weak_ae {j : Fin n} {a : Fin 3} (hG : MemLp G 2 volume) (hG' : MemLp G' 2 volume)
    (h : HasWeakPartial G G' j.succ a) {Φ : Pos n → ℂ} (hΦ : IsTestFunction Φ) :
    ∀ᵐ x : E3, ∫ w, G (Fin.cons x w) * partialDeriv Φ j a w
      = -∫ w, G' (Fin.cons x w) * Φ w := by
  have hΦ2 : MemLp Φ 2 volume := hΦ.1.continuous.memLp_of_hasCompactSupport hΦ.2
  have hd2 : MemLp (partialDeriv Φ j a) 2 volume := memLp_partialDeriv hΦ j a
  set g : E3 → ℂ := fun x => (∫ w, G (Fin.cons x w) * partialDeriv Φ j a w)
    + ∫ w, G' (Fin.cons x w) * Φ w with hg
  suffices hz : ∀ᵐ x : E3, g x = 0 by
    filter_upwards [hz] with x hx
    exact eq_neg_of_add_eq_zero_left hx
  have hloc : LocallyIntegrable g := by
    have key : ∀ (H : Pos (n + 1) → ℂ) (Ψ : Pos n → ℂ), MemLp H 2 volume → MemLp Ψ 2 volume →
        LocallyIntegrable fun x : E3 => ∫ w, H (Fin.cons x w) * Ψ w := by
      intro H Ψ hH hΨ
      have hi : Integrable (fun p : E3 × Pos n => ‖H (Fin.cons p.1 p.2)‖ ^ 2)
          (volume.prod volume) := integrable_cons.2 (sq_int hH)
      have hae : ∀ᵐ x : E3, MemLp (fun w => H (Fin.cons x w)) 2 volume := by
        filter_upwards [hi.prod_right_ae, (aesm_cons hH.aestronglyMeasurable).prodMk_left]
          with x h1 h2
        exact (memLp_two_iff_integrable_sq_norm h2).2 h1
      have hm : AEStronglyMeasurable (fun x : E3 => ∫ w, H (Fin.cons x w) * Ψ w) volume :=
        ((aesm_cons hH.aestronglyMeasurable).mul
          hΨ.aestronglyMeasurable.comp_snd).integral_prod_right'
      have hb : ∀ᵐ x : E3, ‖∫ w, H (Fin.cons x w) * Ψ w‖
          ≤ (∫ w, ‖H (Fin.cons x w)‖ ^ 2) + ∫ w, ‖Ψ w‖ ^ 2 := by
        filter_upwards [hae] with x hx
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_add (sq_int hx) (sq_int hΨ)]
        refine integral_mono (hx.integrable_mul hΨ).norm ((sq_int hx).add (sq_int hΨ))
          fun w => ?_
        simp only [norm_mul]
        nlinarith [sq_nonneg (‖H (Fin.cons x w)‖ - ‖Ψ w‖),
          mul_nonneg (norm_nonneg (H (Fin.cons x w))) (norm_nonneg (Ψ w))]
      intro x0
      refine ⟨Metric.ball x0 1, Metric.ball_mem_nhds x0 one_pos, ?_⟩
      have hfin : IsFiniteMeasure (volume.restrict (Metric.ball x0 1)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      exact (hi.integral_prod_left.integrableOn.add (integrable_const _)).mono' hm.restrict
        (ae_restrict_of_ae hb)
    exact (key G _ hG hd2).add (key G' _ hG' hΦ2)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun η hη hηc => ?_
  set φ : Pos (n + 1) → ℂ := fun z => (η (z 0) : ℂ) * Φ (tailL z) with hφd
  have hs : ContDiff ℝ ∞ φ := by
    refine ContDiff.mul ?_ (hΦ.1.comp tailL.contDiff)
    exact Complex.ofRealCLM.contDiff.comp
      (hη.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0).contDiff)
  have hφ : IsTestFunction φ := by
    refine ⟨hs, HasCompactSupport.of_support_subset_isCompact
      ((hηc.prod hΦ.2).image (f := fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
        (by exact Continuous.finCons continuous_fst continuous_snd)) ?_⟩
    intro z hz
    have h1 : η (z 0) ≠ 0 := by
      intro h0
      exact hz (by simp [hφd, h0])
    have h2 : Φ (tailL z) ≠ 0 := by
      intro h0
      exact hz (by simp [hφd, h0])
    refine ⟨(z 0, tailL z), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, ?_⟩
    funext k
    induction k using Fin.cases with
    | zero => simp
    | succ k => simp [tailL]
  have hcons : ∀ (x : E3) (w : Pos n), φ (Fin.cons x w) = (η x : ℂ) * Φ w := by
    intro x w
    have e : tailL (Fin.cons x w : Pos (n + 1)) = w := by funext k; simp [tailL]
    simp [hφd, e]
  have hdc : ∀ (x : E3) (w : Pos n), partialDeriv φ j.succ a (Fin.cons x w)
      = (η x : ℂ) * partialDeriv Φ j a w := by
    intro x w
    rw [← partialDeriv_sect hφ x w j a]
    have e : (fun v : Pos n => φ (Fin.cons x v)) = fun v => (η x : ℂ) * Φ v := by
      funext v; exact hcons x v
    rw [e]
    simp only [partialDeriv]
    rw [fderiv_const_mul (hΦ.1.differentiable (by simp) w)]
    simp
  have key := h φ hφ
  have m1 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have m2 := memLp_partialDeriv hφ j.succ a
  have i1 := integrable_cons.2 (hG.integrable_mul m2)
  have i2 := integrable_cons.2 (hG'.integrable_mul m1)
  simp only [Pi.mul_apply] at i1 i2
  rw [int_cons, int_cons (fun z => G' z * φ z), integral_prod _ i1, integral_prod _ i2] at key
  have l1 : ∀ x : E3, (∫ w : Pos n, G (Fin.cons x w) * partialDeriv φ j.succ a (Fin.cons x w))
      = (η x : ℂ) * ∫ w, G (Fin.cons x w) * partialDeriv Φ j a w := by
    intro x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [hdc]; ring)
  have l2 : ∀ x : E3, (∫ w : Pos n, G' (Fin.cons x w) * φ (Fin.cons x w))
      = (η x : ℂ) * ∫ w, G' (Fin.cons x w) * Φ w := by
    intro x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [hcons]; ring)
  have j1 := i1.integral_prod_left
  have j2 := i2.integral_prod_left
  simp only [l1] at key j1
  simp only [l2] at key j2
  have e : ∀ x : E3, η x • g x
      = ((η x : ℂ) * ∫ w, G (Fin.cons x w) * partialDeriv Φ j a w)
        + (η x : ℂ) * ∫ w, G' (Fin.cons x w) * Φ w := by
    intro x
    rw [hg, Complex.real_smul]
    ring
  simp only [e]
  rw [integral_add j1 j2, key, neg_add_cancel]

/-- The weak derivative in `(c, y)` passes through the integral over `x`. -/
theorem weak_xint {j : Fin n} {a : Fin 3} (hθ : MemLp θ 2 volume) (hG : MemLp G 2 volume)
    (hG' : MemLp G' 2 volume) (h : HasWeakPartial G G' j.succ a) {Φ : Pos n → ℂ}
    (hΦ : IsTestFunction Φ) :
    ∫ w, (∫ x, θ x * G (Fin.cons x w)) * partialDeriv Φ j a w
      = -∫ w, (∫ x, θ x * G' (Fin.cons x w)) * Φ w := by
  have hΦ2 : MemLp Φ 2 volume := hΦ.1.continuous.memLp_of_hasCompactSupport hΦ.2
  have hd2 : MemLp (partialDeriv Φ j a) 2 volume := memLp_partialDeriv hΦ j a
  have key : ∀ (H : Pos (n + 1) → ℂ) (Ψ : Pos n → ℂ), MemLp H 2 volume → MemLp Ψ 2 volume →
      (∫ w, (∫ x, θ x * H (Fin.cons x w)) * Ψ w)
        = ∫ x, θ x * ∫ w, H (Fin.cons x w) * Ψ w := by
    intro H Ψ hH hΨ
    have m : MemLp (fun p : E3 × Pos n => θ p.1 * Ψ p.2) 2 (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : E3 × Pos n => θ p.1 * Ψ p.2)
          (volume.prod volume) :=
        hθ.aestronglyMeasurable.comp_fst.mul hΨ.aestronglyMeasurable.comp_snd
      refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
      simp only [norm_mul, mul_pow]
      exact (sq_int hθ).mul_prod (sq_int hΨ)
    have hi : Integrable (fun p : E3 × Pos n => θ p.1 * H (Fin.cons p.1 p.2) * Ψ p.2)
        (volume.prod volume) := by
      have h1 : MemLp (fun p : E3 × Pos n => H (Fin.cons p.1 p.2)) 2 (volume.prod volume) :=
        hH.comp_measurePreserving mp_cons
      refine (h1.integrable_mul m).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.mul_apply]
      ring
    have e1 : (∫ w, (∫ x, θ x * H (Fin.cons x w)) * Ψ w)
        = ∫ w, ∫ x, θ x * H (Fin.cons x w) * Ψ w :=
      integral_congr_ae (Eventually.of_forall fun w => (integral_mul_const _ _).symm)
    have e2 : (∫ x, θ x * ∫ w, H (Fin.cons x w) * Ψ w)
        = ∫ x, ∫ w, θ x * H (Fin.cons x w) * Ψ w := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    rw [e1, e2]
    exact (integral_integral_swap hi).symm
  rw [key G _ hG hd2, key G' _ hG' hΦ2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [weak_ae hG hG' h hΦ] with x hx
  rw [hx]
  ring

/-- `ten χ θ` commutes with the weak derivatives in `(c, y)`. -/
theorem weak_ten {j : Fin n} {a : Fin 3} (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    (hG : MemLp G 2 volume) (hG' : MemLp G' 2 volume) (h : HasWeakPartial G G' j.succ a) :
    HasWeakPartial (ten χ θ G) (ten χ θ G') j.succ a := by
  intro φ hφ
  have m1 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have m2 := memLp_partialDeriv hφ j.succ a
  have i1 := integrable_cons.2 ((ten_bound hχ hθ hG).1.integrable_mul m2)
  have i2 := integrable_cons.2 ((ten_bound hχ hθ hG').1.integrable_mul m1)
  simp only [Pi.mul_apply] at i1 i2
  rw [int_cons, int_cons (fun z => ten χ θ G' z * φ z), integral_prod _ i1, integral_prod _ i2,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have l : ∀ (H : Pos (n + 1) → ℂ) (Ψ : Pos n → ℂ),
      (∫ w : Pos n, ten χ θ H (Fin.cons x w) * Ψ w)
        = χ x * ∫ w : Pos n, (∫ x', θ x' * H (Fin.cons x' w)) * Ψ w := by
    intro H Ψ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [ten_cons]; ring)
  have k := weak_xint hθ hG hG' h (isTest_sect hφ x)
  simp only [partialDeriv_sect hφ] at k
  dsimp only
  rw [l G fun w => partialDeriv φ j.succ a (Fin.cons x w), l G' fun w => φ (Fin.cons x w), k,
    mul_neg]

/-- A smooth compactly supported `θ(x)` in front: the derivative in `x` falls on `θ`. -/
theorem weak_x {a : Fin 3} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hχ : MemLp χ 2 volume) (hG : MemLp G 2 volume) :
    HasWeakPartial (ten θ χ G)
      (ten (fun x => fderiv ℝ θ x (EuclideanSpace.single a 1)) χ G) 0 a := by
  intro φ hφ
  set θ' : E3 → ℂ := fun x => fderiv ℝ θ x (EuclideanSpace.single a 1) with hθ'
  have hθ2 : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  have hθ'c : Continuous θ' := (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hθ'2 : MemLp θ' 2 volume :=
    hθ'c.memLp_of_hasCompactSupport (hθc.fderiv_apply ℝ _)
  have m1 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have m2 := memLp_partialDeriv hφ 0 a
  have i1 := integrable_cons.2 ((ten_bound hθ2 hχ hG).1.integrable_mul m2)
  have i2 := integrable_cons.2 ((ten_bound hθ'2 hχ hG).1.integrable_mul m1)
  simp only [Pi.mul_apply] at i1 i2
  rw [int_cons, int_cons (fun z => ten θ' χ G z * φ z), integral_prod_symm _ i1,
    integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  set X : ℂ := ∫ x', χ x' * G (Fin.cons x' w) with hX
  set f : E3 → ℂ := fun x => φ (Fin.cons x w) with hf
  have hfs : ContDiff ℝ ∞ f := by
    have e : f = fun x => φ (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => E3) 0 x
        + consL w) := by
      funext x
      rw [hf]
      dsimp only
      rw [cons_eq x]
      rfl
    rw [e]
    exact hφ.1.comp ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => E3) 0).contDiff.add
      contDiff_const)
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hφ.2.image (continuous_apply 0)) fun x hx => ?_
    exact ⟨Fin.cons x w, subset_tsupport _ hx, rfl⟩
  have hfd : ∀ x, fderiv ℝ f x (EuclideanSpace.single a 1)
      = partialDeriv φ 0 a (Fin.cons x w) := by
    intro x
    have h1 : HasFDerivAt (fun v : E3 => (Fin.cons v w : Pos (n + 1)))
        (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => E3) 0) x := by
      simp only [cons_eq _ w]
      exact (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => E3) 0).hasFDerivAt.add_const _
    have h2 := ((hφ.1.differentiable (by simp)) (Fin.cons x w)).hasFDerivAt.comp x h1
    have e : fderiv ℝ f x = (fderiv ℝ φ (Fin.cons x w)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => E3) 0) := h2.fderiv
    rw [e]
    rfl
  have ibp1 : (∫ x, θ x * partialDeriv φ 0 a (Fin.cons x w))
      = -∫ x, θ' x * φ (Fin.cons x w) := by
    have hfd1 : Differentiable ℝ f := hfs.differentiable (by simp)
    have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
    have cf : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single a 1) :=
      (hfs.continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ)
      (μ := (volume : Measure E3))
      (f := θ) (g := f) (v := EuclideanSpace.single a 1)
      ((hθ'c.mul hfs.continuous).integrable_of_hasCompactSupport hfc.mul_left)
      ((hθ.continuous.mul cf).integrable_of_hasCompactSupport hθc.mul_right)
      ((hθ.continuous.mul hfs.continuous).integrable_of_hasCompactSupport hfc.mul_left)
      (fun x _ => hθd x) (fun x _ => hfd1 x)
    simpa only [hfd] using h
  have l1 : (∫ x, ten θ χ G (Fin.cons x w) * partialDeriv φ 0 a (Fin.cons x w))
      = X * ∫ x, θ x * partialDeriv φ 0 a (Fin.cons x w) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ten_cons, ← hX]; ring)
  have l2 : (∫ x, ten θ' χ G (Fin.cons x w) * φ (Fin.cons x w))
      = X * ∫ x, θ' x * φ (Fin.cons x w) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ten_cons, ← hX]; ring)
  dsimp only
  rw [l1, l2, ibp1, mul_neg]

end Results.Wall.SS

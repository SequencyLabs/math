import Results.Wall.SmoothStep.Energy
import Results.Wall.SmoothStep.Weak

/-! `ten χ θ` on states, differences of states, and sums of Cauchy–Schwarz. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- Replacing `x` commutes with permuting the spectators. -/
theorem update_liftP (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)) (x : E3) :
    Function.update (z ∘ liftP π) 0 x = Function.update z 0 x ∘ liftP π := by
  have h0 : ∀ i, liftP π i = 0 ↔ i = 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ i =>
      induction i using Fin.cases with
      | zero => exact Iff.rfl
      | succ i =>
        have e : liftP π i.succ.succ = (π i).succ.succ := rfl
        simp [e, Fin.succ_ne_zero]
  funext i
  by_cases hi : i = 0
  · subst hi
    have : liftP π 0 = 0 := rfl
    simp [this]
  · rw [Function.comp_apply, Function.update_of_ne hi,
      Function.update_of_ne (mt (h0 i).1 hi), Function.comp_apply]

/-- `ten` keeps the antisymmetry. -/
theorem tailAnti_ten {w : Lab r n → Pos (n + 2) → ℂ} (hw : TailAnti w) (χ θ : E3 → ℂ) :
    TailAnti fun l => ten χ θ (w l) := by
  intro π a s
  have h1 := xint_congr (θ := θ) (hw π a s)
  filter_upwards [h1] with z hz
  have e0 : (z ∘ liftP π) 0 = z 0 := rfl
  have e1 : xint θ (w (a, s ∘ liftP π)) (z ∘ liftP π)
      = xint θ (fun y => w (a, s ∘ liftP π) (y ∘ liftP π)) z := by
    simp only [xint, update_liftP]
  have e2 : xint θ (fun y => ((Equiv.Perm.sign π : ℤ) : ℂ) * w (a, s) y) z
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * xint θ (w (a, s)) z := by
    simp only [xint]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [ten, e0]
  rw [e1, hz, e2]
  ring

/-- `ten χ θ` of a state. -/
def tenZ (χ θ : E3 → ℂ) (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume) (w : ZState r n) :
    ZState r n where
  w l := ten χ θ (w.w l)
  g j a l := ten χ θ (w.g j a l)
  w_memLp l := (ten_bound hχ hθ (w.w_memLp l)).1
  g_memLp j a l := (ten_bound hχ hθ (w.g_memLp j a l)).1
  weak j a l := weak_ten hχ hθ (w.w_memLp l) (w.g_memLp j a l) (w.weak j a l)
  anti := tailAnti_ten w.anti χ θ

/-- The difference of two states. -/
def subZ (w s : ZState r n) : ZState r n where
  w l z := w.w l z - s.w l z
  g j a l z := w.g j a l z - s.g j a l z
  w_memLp l := (w.w_memLp l).sub (s.w_memLp l)
  g_memLp j a l := (w.g_memLp j a l).sub (s.g_memLp j a l)
  weak j a l := by
    have h1 := (s.weak j a l).const_mul (-1)
    have h := HasWeakPartial.add ((w.w_memLp l).locallyIntegrable one_le_two)
      ((w.g_memLp j a l).locallyIntegrable one_le_two)
      (((s.w_memLp l).const_mul (-1)).locallyIntegrable one_le_two)
      (((s.g_memLp j a l).const_mul (-1)).locallyIntegrable one_le_two) (w.weak j a l) h1
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  anti π a s' := by
    filter_upwards [w.anti π a s', s.anti π a s'] with z h1 h2
    rw [h1, h2, mul_sub]

/-- The polar form is additive in the second argument. -/
theorem qf_sub_right (A : PairSys ρ R C₁ K₀ ε u) (w a b : ZState r n) :
    A.qf w (subZ a b) = A.qf w a - A.qf w b := by
  have hz : (subZ a b).toZL = a.toZL - b.toZL := by
    refine PiLp.ext fun l => Lp.ext ?_
    rw [PiLp.sub_apply]
    filter_upwards [toZL_ae (subZ a b) l, toZL_ae a l, toZL_ae b l,
      Lp.coeFn_sub (a.toZL l) (b.toZL l)] with z h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3]
    rfl
  have i1 : ∀ (j : Fin (n + 1)) (i : Fin 3) (l : Lab r n),
      ∫ z, conj (w.g j i l z) * (subZ a b).g j i l z
        = (∫ z, conj (w.g j i l z) * a.g j i l z) - ∫ z, conj (w.g j i l z) * b.g j i l z := by
    intro j i l
    rw [← integral_sub (int_conj_mul (w.g_memLp j i l) (a.g_memLp j i l))
      (int_conj_mul (w.g_memLp j i l) (b.g_memLp j i l))]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_sub _ _ _)
  have i2 : ∀ l : Lab r n,
      ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * (subZ a b).w l z)
        = (∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * a.w l z))
          - ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * b.w l z) := by
    intro l
    have h : ∀ c : ZState r n,
        Integrable fun z => ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * c.w l z) := by
      intro c
      refine (int_weight (w.w_memLp l).aestronglyMeasurable (c.w_memLp l).aestronglyMeasurable
        (aesm_V0 A.mol A.E C₁) (V0_int _ _ _ w l) (V0_int _ _ _ c l)).congr
        (Eventually.of_forall fun z => by ring)
    rw [← integral_sub (h a) (h b)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (_ * (a.w l z - b.w l z)) = _
    ring
  rw [qf_eq, qf_eq, qf_eq, hz, _root_.map_sub, inner_sub_right]
  simp only [i1, i2, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The form of a difference. -/
theorem q0_sub (A : PairSys ρ R C₁ K₀ ε u) (w s : ZState r n) :
    A.q (fun _ => 0) (subZ w s)
      = A.q (fun _ => 0) w - 2 * (A.qf w s).re + A.q (fun _ => 0) s := by
  have h1 : ∀ c : ZState r n, A.qf (subZ w s) c = A.qf w c - A.qf s c := by
    intro c
    rw [qf_conj, qf_sub_right, _root_.map_sub, ← qf_conj, ← qf_conj]
  rw [← qf_self_re, ← qf_self_re, ← qf_self_re, h1, qf_sub_right, qf_sub_right]
  have h2 : (A.qf s w).re = (A.qf w s).re := by rw [qf_conj, Complex.conj_re]
  simp only [Complex.sub_re, h2]
  ring

/-- Derivatives up to order two of a bounded smooth function are bounded. -/
theorem pd_bounds {m : ℕ} {F : Pos m → ℝ} (hF : SmoothBdd F) : ∃ C : ℝ,
    (∀ j a z, |pd F j a z| ≤ C) ∧ (∀ j a, ContDiff ℝ ∞ (pd F j a)) ∧
      ∀ j a k b z, |pd (pd F j a) k b z| ≤ C := by
  obtain ⟨C1, h1⟩ := hF.2 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hF.2 2 (by norm_num)
  have hv : ∀ (j : Fin m) (a : Fin 3),
      ‖(Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos m)‖ ≤ 1 := by
    intro j a
    rw [Pi.norm_single]
    simp
  have hf1 : ∀ z, ‖fderiv ℝ F z‖ ≤ |C1| := by
    intro z
    rw [← norm_iteratedFDeriv_one]
    exact (h1 z).trans (le_abs_self _)
  have hf2 : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ |C2| := by
    intro z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (h2 z).trans (le_abs_self _)
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.1.fderiv_right (m := ∞) le_rfl
  refine ⟨|C1| + |C2|, fun j a z => ?_, fun j a => hd.clm_apply contDiff_const,
    fun j a k b z => ?_⟩
  · have h := (fderiv ℝ F z).le_opNorm (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
    have h' := h.trans (mul_le_mul (hf1 z) (hv j a) (norm_nonneg _) (abs_nonneg _))
    rw [Real.norm_eq_abs, mul_one] at h'
    exact h'.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have e : fderiv ℝ (pd F j a) z
        = (fderiv ℝ (fderiv ℝ F) z).flip (Pi.single j (EuclideanSpace.single a (1 : ℝ))) := by
      have h := ((hd.differentiable (by simp)) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const (Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos m) z)
      rw [ContinuousLinearMap.comp_zero, zero_add] at h
      exact h.fderiv
    have hk : |pd (pd F j a) k b z| = ‖fderiv ℝ (fderiv ℝ F) z
        (Pi.single k (EuclideanSpace.single b (1 : ℝ)))
        (Pi.single j (EuclideanSpace.single a (1 : ℝ)))‖ := by
      rw [show pd (pd F j a) k b z
        = fderiv ℝ (pd F j a) z (Pi.single k (EuclideanSpace.single b (1 : ℝ))) from rfl, e]
      rfl
    rw [hk]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have h3 := mul_le_mul (mul_le_mul (hf2 z) (hv k b) (norm_nonneg _) (abs_nonneg _))
      (hv j a) (norm_nonneg _) (by positivity)
    rw [mul_one, mul_one] at h3
    exact h3.trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Cauchy–Schwarz for a weighted sum of integrals. -/
theorem sum_cs {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (c : ι → ℝ)
    (F G : ι → α → ℂ) (hc : ∀ i ∈ s, 0 ≤ c i) (hF : ∀ i ∈ s, MemLp (F i) 2 μ)
    (hG : ∀ i ∈ s, MemLp (G i) 2 μ) {a b : ℝ}
    (ha : ∑ i ∈ s, c i * ∫ x, ‖F i x‖ ^ 2 ∂μ ≤ a)
    (hb : ∑ i ∈ s, c i * ∫ x, ‖G i x‖ ^ 2 ∂μ ≤ b) :
    ‖∑ i ∈ s, (c i : ℂ) * ∫ x, conj (F i x) * G i x ∂μ‖ ≤ Real.sqrt a * Real.sqrt b := by
  classical
  have i0 : ∀ H : α → ℂ, 0 ≤ ∫ x, ‖H x‖ ^ 2 ∂μ := fun H => integral_nonneg fun x => sq_nonneg _
  have key : ∀ i ∈ s, ‖(c i : ℂ) * ∫ x, conj (F i x) * G i x ∂μ‖
      ≤ Real.sqrt (c i * ∫ x, ‖F i x‖ ^ 2 ∂μ) * Real.sqrt (c i * ∫ x, ‖G i x‖ ^ 2 ∂μ) := by
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i hi), Real.sqrt_mul (hc i hi),
      Real.sqrt_mul (hc i hi)]
    have h := mul_le_mul_of_nonneg_left (norm_int_conj_mul_le (hF i hi) (hG i hi)) (hc i hi)
    refine h.trans_eq ?_
    conv_lhs => rw [← Real.mul_self_sqrt (hc i hi)]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun i => if i ∈ s then c i * ∫ x, ‖F i x‖ ^ 2 ∂μ else 0)
    (g := fun i => if i ∈ s then c i * ∫ x, ‖G i x‖ ^ 2 ∂μ else 0) s
    (fun i => by
      by_cases hi : i ∈ s
      · simp only [ite_eq_left hi]; exact mul_nonneg (hc i hi) (i0 _)
      · simp [hi])
    (fun i => by
      by_cases hi : i ∈ s
      · simp only [ite_eq_left hi]; exact mul_nonneg (hc i hi) (i0 _)
      · simp [hi])
  simp only [Finset.sum_ite_mem, Finset.inter_self] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => by simp only [ite_eq_left hi]))
    (h.trans ?_)
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- `sum_cs` without weights. -/
theorem sum_cs1 {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (F G : ι → α → ℂ) (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 μ) {a b : ℝ}
    (ha : ∑ i, ∫ x, ‖F i x‖ ^ 2 ∂μ ≤ a) (hb : ∑ i, ∫ x, ‖G i x‖ ^ 2 ∂μ ≤ b) :
    ‖∑ i, ∫ x, conj (F i x) * G i x ∂μ‖ ≤ Real.sqrt a * Real.sqrt b := by
  have h := sum_cs (μ := μ) Finset.univ (fun _ => (1 : ℝ)) F G (fun _ _ => zero_le_one)
    (fun i _ => hF i) (fun i _ => hG i) (a := a) (b := b) (by simpa using ha) (by simpa using hb)
  simpa using h

end Results.Wall.SS

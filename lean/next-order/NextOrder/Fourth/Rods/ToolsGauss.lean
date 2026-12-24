module

public import NextOrder.Fourth.DefsRods

/-!
# Gaussian integrals with parameters

Finished proofs of the plan `notes/plan4/PERIODIC.md` (Appendix A).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace NextOrder.Fourth.Rods

section Gauss

open MeasureTheory Complex Set Filter Topology

/-- `q` is a complex-valued quadratic form on the real vector space `E`. -/
def IsCQ {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → ℂ) : Prop :=
  ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ, (∀ x y, B x y = B y x) ∧ ∀ x, q x = B x x

/-- `Re (l²/a) ≤ (Re l)²/Re a` for `Re a > 0`. -/
theorem re_sq_div_le {a l : ℂ} (ha : 0 < a.re) : (l ^ 2 / a).re ≤ l.re ^ 2 / a.re := by
  have h0 : 0 < normSq a := normSq_pos.2 fun h => by simp [h] at ha
  have h1 : (l ^ 2 / a).re = ((l.re ^ 2 - l.im ^ 2) * a.re +
      2 * l.re * l.im * a.im) / normSq a := by
    rw [div_re, sq]
    simp only [mul_re, mul_im]
    ring
  rw [h1, div_le_div_iff₀ h0 ha, normSq_apply]
  nlinarith [sq_nonneg (l.im * a.re - l.re * a.im)]

/-- The one-dimensional step. -/
theorem integral_line {a : ℂ} (ha : 0 < a.re) (l c : ℂ) :
    ∫ t : ℝ, cexp (-(a * t ^ 2 + 2 * t * l + c)) =
      (Real.pi / a) ^ (1 / 2 : ℂ) * cexp (-(c - l ^ 2 / a)) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hn : (-a).re < 0 := by simpa using ha
  have e : (fun t : ℝ => cexp (-(a * t ^ 2 + 2 * t * l + c))) =
      fun t : ℝ => cexp (-a * (t : ℂ) ^ 2 + (-2 * l) * t + -c) := by
    funext t; congr 1; ring
  rw [e, integral_cexp_quadratic hn]
  congr 1
  · rw [neg_neg]
  · congr 1; field_simp; ring

/-- The real part of `Q(y,η)` for fixed `η`: quadratic part, linear part, constant. -/
theorem IsCQ.expand {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {Q : F × E → ℂ} (hQ : IsCQ Q) (η : E) : ∃ l : F →ₗ[ℝ] ℂ, ∀ y,
      Q (y, η) = Q (y, 0) + l y + Q (0, η) := by
  obtain ⟨B, hs, hB⟩ := hQ
  refine ⟨(2 : ℝ) • (B (0, η)).comp (LinearMap.inl ℝ F E), fun y => ?_⟩
  have e : ((y, η) : F × E) = (y, 0) + (0, η) := by simp
  rw [hB, hB, hB, e]
  simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.inl_apply, real_smul, hs (y, 0) (0, η)]
  push_cast
  ring

theorem linear_eq_sum {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (l : (Fin n → ℝ) →ₗ[ℝ] F)
    (y : Fin n → ℝ) : l y = ∑ i, y i • l (Pi.single i 1) := by
  conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul]

theorem integrable_gauss {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : (Fin n → ℝ) × E → ℂ} (hQ : IsCQ Q) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ∑ i, y i ^ 2 ≤ (Q (y, 0)).re) (η : E) :
    Integrable fun y => cexp (-Q (y, η)) := by
  obtain ⟨l, hl⟩ := hQ.expand η
  have hcont : Continuous fun y => Q (y, η) := by
    obtain ⟨B, -, hB⟩ := hQ
    have e : (fun y => Q (y, η)) = fun y : Fin n → ℝ => (B.compl₁₂ (LinearMap.inl ℝ _ E)
        (LinearMap.inl ℝ _ E)) y y + l y + Q (0, η) := by
      funext y; rw [hl, hB (y, 0)]; rfl
    rw [e]
    have h2 : Continuous fun y : Fin n → ℝ => (B.compl₁₂ (LinearMap.inl ℝ (Fin n → ℝ) E)
        (LinearMap.inl ℝ (Fin n → ℝ) E)) y y := by
      set B' := B.compl₁₂ (LinearMap.inl ℝ (Fin n → ℝ) E) (LinearMap.inl ℝ (Fin n → ℝ) E)
      have h3 : ∀ y : Fin n → ℝ, B' y y = ∑ i, (y i : ℂ) * B' (Pi.single i 1) y := fun y => by
        conv_lhs => rw [linear_eq_sum B' y]
        simp [LinearMap.sum_apply]
      simp_rw [h3]
      exact continuous_finsetSum _ fun i _ => (continuous_ofReal.comp (continuous_apply i)).mul
        (LinearMap.continuous_of_finiteDimensional _)
    exact (h2.add (LinearMap.continuous_of_finiteDimensional l)).add continuous_const
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sum_add (b := (c : ℂ)) (by simpa using hc)
    fun i : Fin n => (-(l (Pi.single i 1)).re : ℂ)).norm.mul_const (Real.exp (-(Q (0, η)).re))
  refine h1.mono' (Complex.continuous_exp.comp hcont.neg).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, hl]
  have e2 : (l y).re = ∑ i, y i * (l (Pi.single i 1)).re := by
    conv_lhs => rw [linear_eq_sum l y]
    simp
  have e3 : (-(c : ℂ) * ∑ i, (y i : ℂ) ^ 2 + ∑ i, (-(l (Pi.single i 1)).re : ℂ) * y i).re =
      -c * ∑ i, y i ^ 2 - ∑ i, y i * (l (Pi.single i 1)).re := by
    rw [show (-(c : ℂ) * ∑ i, (y i : ℂ) ^ 2 + ∑ i, (-(l (Pi.single i 1)).re : ℂ) * y i) =
      ((-c * ∑ i, y i ^ 2 - ∑ i, y i * (l (Pi.single i 1)).re : ℝ) : ℂ) by
        push_cast
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring, ofReal_re]
  rw [e3, neg_re, add_re, add_re, e2]
  linarith [h y]

/-- **Gaussian integrals with a parameter.**  If `Q` is a complex quadratic form in `(y,η)` and
`Re Q(y,0)` is positive definite, then `∫ e^{-Q(y,η)} dy = C e^{-q(η)}` with `C ≠ 0` and a quadratic
form `q`. -/
theorem gaussian_param (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (Q : (Fin n → ℝ) × E → ℂ), IsCQ Q →
      (∃ c : ℝ, 0 < c ∧ ∀ y, c * ∑ i, y i ^ 2 ≤ (Q (y, 0)).re) →
      ∃ C : ℂ, C ≠ 0 ∧ ∃ q : E → ℂ, IsCQ q ∧
        ∀ η, ∫ y, cexp (-Q (y, η)) = C * cexp (-q η) := by
  induction n with
  | zero =>
    rintro Q ⟨B, hs, hB⟩ -
    refine ⟨1, one_ne_zero, fun η => Q (0, η), ⟨B.compl₁₂ (LinearMap.inr ℝ _ E)
      (LinearMap.inr ℝ _ E), fun x y => hs _ _, fun x => hB _⟩, fun η => ?_⟩
    rw [one_mul]
    have e : (fun y : Fin 0 → ℝ => cexp (-Q (y, η))) = fun _ => cexp (-Q (0, η)) :=
      funext fun y => by rw [Subsingleton.elim y 0]
    rw [e, integral_const, Measure.real, volume_pi, Measure.pi_univ]; simp
  | succ n ih =>
    rintro Q hQ ⟨c, hc, hpos⟩
    obtain ⟨B, hs, hB⟩ := hQ
    -- the coordinate that is integrated first
    let e₀ : (Fin (n + 1) → ℝ) × E := (Pi.single 0 1, 0)
    let j : (Fin n → ℝ) × E →ₗ[ℝ] (Fin (n + 1) → ℝ) × E :=
      LinearMap.prodMap (LinearMap.pi fun i => Fin.cases 0 (fun i => LinearMap.proj i) i)
        LinearMap.id
    have hj : ∀ y η, j (y, η) = (Fin.cons 0 y, η) := fun y η => by
      refine Prod.ext (funext fun i => ?_) rfl
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [j]
    have hcons : ∀ (t : ℝ) y η, ((Fin.cons t y, η) : (Fin (n + 1) → ℝ) × E) =
        t • e₀ + j (y, η) := fun t y η => by
      rw [hj]
      refine Prod.ext (funext fun i => ?_) (by simp [e₀])
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [e₀]
    set a : ℂ := B e₀ e₀ with ha
    let l : (Fin n → ℝ) × E →ₗ[ℝ] ℂ := (B e₀).comp j
    have hexp : ∀ (t : ℝ) y η, Q (Fin.cons t y, η) =
        a * (t : ℂ) ^ 2 + 2 * t * l (y, η) + Q (j (y, η)) := fun t y η => by
      rw [hcons, hB, hB]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hs (j (y, η)) e₀,
        real_smul, l, LinearMap.comp_apply, ← ha]
      ring
    have ha' : c ≤ a.re := by
      have h := hpos (Fin.cons 1 0)
      rw [Fin.sum_univ_succ, hexp] at h
      have h0 : ((0 : Fin n → ℝ), (0 : E)) = 0 := rfl
      simp only [Fin.cons_zero, Fin.cons_succ, h0, map_zero, hB] at h
      simpa using h
    have ha0 : 0 < a.re := hc.trans_le ha'
    let Q₁ : (Fin n → ℝ) × E → ℂ := fun x => Q (j x) - l x ^ 2 / a
    have hQ₁ : IsCQ Q₁ := by
      refine ⟨B.compl₁₂ j j - (a⁻¹ • LinearMap.mul ℝ ℂ).compl₁₂ l l, fun x y => ?_, fun x => ?_⟩
      · simp [hs (j x) (j y), mul_comm (l x)]
      · simp [Q₁, hB]; ring
    have hpos₁ : ∀ y, c * ∑ i, y i ^ 2 ≤ (Q₁ (y, 0)).re := fun y => by
      have h2 := hpos (Fin.cons (-(l (y, 0)).re / a.re) y)
      rw [hexp, Fin.sum_univ_succ] at h2
      simp only [Fin.cons_zero, Fin.cons_succ, add_re] at h2
      have h3 := re_sq_div_le (l := l (y, 0)) ha0
      have h4 : (a * ((-(l (y, 0)).re / a.re : ℝ) : ℂ) ^ 2).re +
          (2 * ((-(l (y, 0)).re / a.re : ℝ) : ℂ) * l (y, 0)).re = -((l (y, 0)).re ^ 2 / a.re) := by
        rw [← ofReal_pow, re_mul_ofReal, mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp,
          re_ofReal_mul, re_ofReal_mul]
        field_simp; ring
      have h5 : (Q₁ (y, 0)).re = (Q (j (y, 0))).re - (l (y, 0) ^ 2 / a).re := by simp [Q₁]
      rw [h5]
      have h6 : 0 ≤ c * (-(l (y, 0)).re / a.re) ^ 2 := by positivity
      rw [mul_add] at h2
      linarith
    obtain ⟨C, hC, q, hq, h1⟩ := ih Q₁ hQ₁ ⟨c, hc, hpos₁⟩
    · refine ⟨C * (Real.pi / a) ^ (1 / 2 : ℂ), mul_ne_zero hC ?_, q, hq, fun η => ?_⟩
      · have : (Real.pi : ℂ) / a ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
          fun h => by simp [h] at ha0
        rw [Complex.cpow_def_of_ne_zero this]; exact Complex.exp_ne_zero _
      · have hi := integrable_gauss ⟨B, hs, hB⟩ hc hpos η
        have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
        rw [← hm.integral_comp' fun y => cexp (-Q (y, η))]
        rw [← hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hi
        rw [Measure.volume_eq_prod] at hi ⊢
        refine (integral_prod_symm _ hi).trans ?_
        simp only [Function.comp_apply]
        have e : ∀ y : Fin n → ℝ, ∫ t : ℝ, cexp (-Q ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y), η)) =
              (Real.pi / a) ^ (1 / 2 : ℂ) * cexp (-Q₁ (y, η)) := fun y => by
          rw [← integral_line ha0]
          refine integral_congr_ae (.of_forall fun t => ?_)
          simp only
          rw [← hexp]
          have e1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y) =
              Fin.cons t y :=
            Fin.insertNth_zero' t y
          rw [e1]
        simp_rw [e]
        rw [integral_const_mul, h1]
        ring

theorem gaussian_ne_zero {n : ℕ} {q : (Fin n → ℝ) → ℂ} (hq : IsCQ q) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ∑ i, y i ^ 2 ≤ (q y).re) : ∫ y, cexp (-q y) ≠ 0 := by
  obtain ⟨B, hs, hB⟩ := hq
  obtain ⟨C, hC, q', -, h1⟩ := gaussian_param n (E := PUnit) (fun x => q x.1)
    ⟨B.compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _), fun x y => hs _ _, fun x => hB _⟩
    ⟨c, hc, h⟩
  rw [h1 PUnit.unit]
  exact mul_ne_zero hC (Complex.exp_ne_zero _)

/-- Decay along every ray gives positivity.  So the positivity of the reduced quadratic form comes
from the bound that is needed for dominated convergence anyway. -/
theorem pos_of_decay {n : ℕ} {q : (Fin n → ℝ) → ℂ} (hq : IsCQ q)
    (h : ∀ y, y ≠ 0 → Tendsto (fun r : ℝ => ‖cexp (-q (r • y))‖) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, c * ∑ i, y i ^ 2 ≤ (q y).re := by
  obtain ⟨B, hs, hB⟩ := hq
  have hsm : ∀ (r : ℝ) y, q (r • y) = (r ^ 2 : ℝ) * q y := fun r y => by
    rw [hB, hB, map_smul, map_smul, LinearMap.smul_apply, smul_smul, real_smul]
    push_cast; ring
  have hpos : ∀ y, y ≠ 0 → 0 < (q y).re := fun y hy => by
    by_contra hn
    push Not at hn
    have h1 : ∀ r : ℝ, 1 ≤ ‖cexp (-q (r • y))‖ := fun r => by
      rw [norm_exp, hsm, neg_re, re_ofReal_mul, Real.one_le_exp_iff]
      nlinarith [sq_nonneg r]
    exact absurd (ge_of_tendsto' (h y hy) h1) (by norm_num)
  have hcont : Continuous q := by
    have h3 : q = fun y => ∑ i, (y i : ℂ) * B (Pi.single i 1) y := funext fun y => by
      rw [hB]
      conv_lhs => rw [linear_eq_sum B y]
      simp [LinearMap.sum_apply]
    rw [h3]
    exact continuous_finsetSum _ fun i _ => (continuous_ofReal.comp (continuous_apply i)).mul
      (LinearMap.continuous_of_finiteDimensional _)
  rcases isEmpty_or_nonempty (Fin n) with he | hne
  · refine ⟨1, one_pos, fun y => ?_⟩
    have : q y = 0 := by rw [Subsingleton.elim y 0]; have := hsm 0 0; simpa using this
    simp [this]
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere _ _
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one)
    (Complex.continuous_re.comp hcont).continuousOn
  have hy00 : y₀ ≠ 0 := fun h => by simp [h] at hy₀
  have hm := hpos y₀ hy00
  refine ⟨(q y₀).re / n, div_pos hm (by exact_mod_cast Fin.pos_iff_nonempty.2 hne), fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · have : q 0 = 0 := by have := hsm 0 0; simpa using this
    simp [this]
  have hn0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : (q y₀).re ≤ (q (‖y‖⁻¹ • y)).re := hmin (by simp [norm_smul, hn0.ne'])
  rw [hsm, re_ofReal_mul, inv_pow] at h1
  have h2 : (q y₀).re * ‖y‖ ^ 2 ≤ (q y).re := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)
    rwa [mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul] at this
  refine le_trans ?_ h2
  have h3 : ∑ i, y i ^ 2 ≤ n * ‖y‖ ^ 2 := by
    calc _ ≤ ∑ _i : Fin n, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) 2
      _ = _ := by simp
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos_iff_nonempty.2 hne
  calc _ ≤ (q y₀).re / n * (n * ‖y‖ ^ 2) := by gcongr
    _ = _ := by field_simp

end Gauss

end NextOrder.Fourth.Rods

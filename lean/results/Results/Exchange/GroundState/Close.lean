import Results.Exchange.GroundState.Exist

/-! Package B5: Lemma 3 (form positivity) and the distance of `φ` from `U`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ScalarSpace
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ}

/-- `R_s → ∞`. -/
theorem tendsto_Rs : Tendsto Rs atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by norm_num)

/-- A function that vanishes on `K_s` has a small overlap with `U`. -/
theorem overlap_outside (C : Fin n → E3) (a : ℝ) (w : H1Fun n)
    (hw : ∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) :
    ‖∫ x, (Uprod C x : ℂ) * w.ψ x‖ ^ 2 ≤ n * tail (2 * Rs a) * w.nSq := by
  have hK : MeasurableSet (Ks C a) := by
    unfold Ks
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  set g : Pos n → ℂ := (Ks C a)ᶜ.indicator fun x => (Uprod C x : ℂ) with hg
  have hgm : MemLp g 2 volume := (memLp_Uprod C).indicator hK.compl.nullMeasurableSet
  have e : ∫ x, (Uprod C x : ℂ) * w.ψ x
      = inner ℂ (hgm.toLp g) (scalarIncl n w.toS) := by
    rw [incl_toS, inner_toLp hgm w.ψ_memLp]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    by_cases h : x ∈ Ks C a
    · rw [hx h, mul_zero, mul_zero]
    · have : g x = (Uprod C x : ℂ) := Set.indicator_of_mem (show x ∈ (Ks C a)ᶜ from h) _
      rw [this, Complex.conj_ofReal]
  have hgn : ‖hgm.toLp g‖ ^ 2 ≤ n * tail (2 * Rs a) := by
    rw [norm_toLp_sq]
    refine le_of_eq_of_le ?_ (integral_Uprod_sq_outside C (2 * Rs a))
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ‖g x‖ ^ 2 = (Ks C a)ᶜ.indicator (fun x => Uprod C x ^ 2) x
    by_cases h : x ∈ (Ks C a)ᶜ
    · rw [hg, Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · simp only [hg, Set.indicator_of_notMem h, norm_zero]
      ring
  rw [e, ← norm_incl_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hgn (sq_nonneg _)

/-- Lemma 3. -/
theorem form_pos' (hn : n = 2 ∨ n = 3) : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ w : H1Fun n, (∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) →
      (E1 C a + 1 / 10) * w.nSq ≤ sform (pot1 C a) w := by
  obtain ⟨A, hA⟩ := gapped hn
  have h0 : Tendsto (fun a => |A| * (n * tail (2 * Rs a))) atTop (𝓝 0) := by
    have h := ((tendsto_tail.comp (tendsto_Rs.const_mul_atTop two_pos)).const_mul
      (n : ℝ)).const_mul |A|
    rwa [mul_zero, mul_zero] at h
  filter_upwards [hA, h0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 10)] with a ha hsmall
  intro C hC w hw
  have h := (ha C hC).gap w.toS
  rw [norm_incl_sq, inner_Uprod, h1Form_self] at h
  have h1 := overlap_outside C a w hw
  have h2 : A * ‖∫ x, (Uprod C x : ℂ) * w.ψ x‖ ^ 2 ≤ 1 / 10 * w.nSq :=
    calc _ ≤ |A| * ‖∫ x, (Uprod C x : ℂ) * w.ψ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)
      _ ≤ |A| * (n * tail (2 * Rs a) * w.nSq) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
      _ = |A| * (n * tail (2 * Rs a)) * w.nSq := by ring
      _ ≤ 1 / 10 * w.nSq := mul_le_mul_of_nonneg_right hsmall (nSq_nonneg w)
  linarith

/-- The equation of a ground state in the form used by `IsGS`. -/
theorem isGS_of_ground {C : Fin n → E3} {a : ℝ} (G : Ground C a) : IsGS C a G.u.toS := by
  intro v
  obtain ⟨t, rfl⟩ := exists_h1Fun v
  rw [h1Form_toS, G.eq, incl_toS, incl_toS, inner_toLp t.ψ_memLp G.u.ψ_memLp]
  rfl

/-- A ground state has norm `1`. -/
theorem norm_incl_ground {C : Fin n → E3} {a : ℝ} (G : Ground C a) :
    ‖scalarIncl n G.u.toS‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_incl_sq, G.unit, one_pow]

/-- The distance of a ground state from `U`, in terms of the energy of `U`. -/
theorem dist_le {C : Fin n → E3} {a A : ℝ} (h : Gapped C a A) (G : Ground C a) (t : H1Fun n)
    (ht : ∀ x, t.ψ x = (Uprod C x : ℂ)) :
    ∫ x, (G.φ x - Uprod C x) ^ 2 ≤ 10 * (sform (pot1 C a) t - E1 C a) := by
  have hu := isGS_of_ground G
  have h1 := norm_incl_ground G
  set u := G.u.toS with hudef
  set c : ℝ := ∫ x, G.φ x * Uprod C x with hcdef
  have hφ : MemLp G.φ 2 volume := by
    refine G.u.ψ_memLp.re.ae_eq (.of_forall fun x => ?_)
    change (G.u.ψ x).re = G.φ x
    rw [G.u_eq, Complex.ofReal_re]
  have hU : MemLp (Uprod C) 2 volume :=
    (memLp_two_iff_integrable_sq (measurable_Uprod C).aestronglyMeasurable).2
      (integrable_Uprod_sq C)
  have htn : ‖scalarIncl n t.toS‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_incl_sq, one_pow,
      H1Fun.nSq, ← integral_Uprod_sq C]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ‖t.ψ x‖ ^ 2 = _
    rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc : inner ℂ (scalarIncl n u) (scalarIncl n t.toS) = (c : ℂ) := by
    rw [hudef, incl_toS, incl_toS, inner_toLp G.u.ψ_memLp t.ψ_memLp, hcdef,
      ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change conj (G.u.ψ x) * t.ψ x = ((G.φ x * Uprod C x : ℝ) : ℂ)
    rw [G.u_eq, ht, Complex.conj_ofReal, Complex.ofReal_mul]
  have hc0 : 0 ≤ c := integral_nonneg fun x => mul_nonneg (G.nonneg x) (Uprod_pos C x).le
  have hc1 : c ≤ 1 := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (scalarIncl n u) (scalarIncl n t.toS)
    rwa [hc, h1, htn, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0] at h2
  set f := t.toS - (c : ℂ) • u with hf
  have horth : inner ℂ (scalarIncl n u) (scalarIncl n f) = 0 := by
    rw [hf, map_sub, map_smul, inner_sub_right, inner_smul_right, hc,
      inner_self_eq_norm_sq_to_K, h1]
    simp
  have horth' : inner ℂ (scalarIncl n f) (scalarIncl n u) = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have htf : t.toS = f + (c : ℂ) • u := by rw [hf, sub_add_cancel]
  have hc2 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnf : ‖scalarIncl n f‖ ^ 2 = 1 - c ^ 2 := by
    have h2 : ‖scalarIncl n t.toS‖ ^ 2
        = ‖scalarIncl n f‖ ^ 2 + ‖scalarIncl n ((c : ℂ) • u)‖ ^ 2 := by
      rw [htf, map_add, sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (by
        rw [map_smul, inner_smul_right, horth', mul_zero])
    rw [incl_smul_sq, h1, htn, hc2] at h2
    linarith
  have hF : (h1Form C a t.toS t.toS).re = (h1Form C a f f).re + c ^ 2 * E1 C a := by
    have c1 : h1Form C a f u = 0 := by rw [hu f, horth', mul_zero]
    have c2 : h1Form C a u f = 0 := by rw [hu.left, horth, mul_zero]
    have e : h1Form C a t.toS t.toS
        = h1Form C a f f + (conj (c : ℂ) * c) * h1Form C a u u := by
      rw [htf]
      simp only [map_add, map_smulₛₗ, add_apply, smul_apply, smul_eq_mul, RingHom.id_apply,
        c1, c2]
      ring
    rw [e, conj_mul_self_eq, Complex.add_re, Complex.re_ofReal_mul, hu.form_self, h1, hc2]
    ring
  have hgap := gap_orth h hu h1 horth
  rw [hnf] at hgap
  rw [h1Form_self] at hF
  have hint : ∫ x, (G.φ x - Uprod C x) ^ 2 = 2 - 2 * c := by
    have i1 : Integrable fun x => G.φ x ^ 2 := hφ.integrable_sq
    have i2 : Integrable fun x => 2 * (G.φ x * Uprod C x) := (hφ.integrable_mul hU).const_mul 2
    have i3 : Integrable fun x => Uprod C x ^ 2 := integrable_Uprod_sq C
    have e : ∀ x, (G.φ x - Uprod C x) ^ 2
        = G.φ x ^ 2 - 2 * (G.φ x * Uprod C x) + Uprod C x ^ 2 := fun x => by ring
    have i4 : Integrable fun x => G.φ x ^ 2 - 2 * (G.φ x * Uprod C x) := i1.sub i2
    have n1 : ∫ x, G.φ x ^ 2 = 1 := by
      rw [← G.unit, H1Fun.nSq]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change G.φ x ^ 2 = ‖G.u.ψ x‖ ^ 2
      rw [G.u_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e]
    rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, n1, integral_Uprod_sq, ← hcdef]
    ring
  rw [hint]
  have hcc : 0 ≤ c - c ^ 2 := by
    have := mul_nonneg hc0 (sub_nonneg.2 hc1)
    nlinarith
  nlinarith

/-- Lemma 2, distance from the product of the atomic functions. -/
theorem ground_close' (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a,
      ∫ x, (G.φ x - Uprod C x) ^ 2 ≤ A * a ^ (-(4 / 3) : ℝ) := by
  obtain ⟨A, hA⟩ := gapped hn
  obtain ⟨A1, h1⟩ := form_gap hn
  obtain ⟨A2, h2⟩ := trial_energy hn
  refine ⟨10 * (|A1| + |A2|), by positivity, ?_⟩
  filter_upwards [hA, h1, h2, eventually_gt_atTop 0] with a ha hb hc ha0
  intro C hC G
  obtain ⟨t, ht, _, hle⟩ := hc C hC
  have h3 := dist_le (ha C hC) G t ht
  have h4 := (abs_le.1 (hb C hC).1).1
  have hp : (0 : ℝ) ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self A1) hp
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self A2) hp
  nlinarith

end Results.Exchange.GS

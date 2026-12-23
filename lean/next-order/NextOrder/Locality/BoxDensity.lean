module

public import NextOrder.Locality.Whole
public import NextOrder.Locality.Box
public import NextOrder.Locality.IMS

/-!
# Densities with a box cutoff
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

theorem gradSq_nonneg (χ : Pos d → ℝ) (x : Pos d) : 0 ≤ gradSq χ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem young {δ : ℝ} (hδ : 0 < δ) (p q : ℝ) :
    (p + q) ^ 2 ≤ (1 + δ) * p ^ 2 + (1 + 1 / δ) * q ^ 2 := by
  have h2 : (1 + δ) * p ^ 2 + (1 + 1 / δ) * q ^ 2 - (p + q) ^ 2 = (δ * p - q) ^ 2 / δ := by
    field_simp; ring
  have h3 : 0 ≤ (δ * p - q) ^ 2 / δ := by positivity
  linarith

theorem dirichlet_mulR_le {χ : Pos d → ℝ} (hχ : ContDiff ℝ ∞ χ) {c c' : ℝ} (hc : ∀ x, |χ x| ≤ c)
    (hc' : ∀ j x, |pd χ j x| ≤ c') {δ : ℝ} (hδ : 0 < δ) {f : L2 d} {G : Fin d → Pos d → ℂ}
    (hG : IsWeakGradient (f : Pos d → ℂ) G) : dirichlet (mulR χ f) ≤
      ENNReal.ofReal (1 + δ) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * ∑ j, ‖G j x‖ₑ ^ 2) +
        ENNReal.ofReal (1 + 1 / δ) * ∫⁻ x, ENNReal.ofReal (gradSq χ x) * ‖f x‖ₑ ^ 2 := by
  have h := isWeakGradient_mulR hχ hc hc' hG
  have m1 : ∀ j, AEMeasurable (fun x => ‖(χ x : ℂ) * G j x + (pd χ j x : ℂ) * f x‖ₑ ^ 2) := fun j =>
    (h.memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2
  have m2 : ∀ j, AEMeasurable (fun x => ‖G j x‖ₑ ^ 2) := fun j =>
    (hG.memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2
  have m3 : AEMeasurable fun x => ENNReal.ofReal (χ x ^ 2) * ∑ j, ‖G j x‖ₑ ^ 2 :=
    ((hχ.continuous.measurable.pow_const 2).ennreal_ofReal.aemeasurable).mul
      (Finset.aemeasurable_fun_sum _ fun j _ => m2 j)
  rw [dirichlet_eq h, ← lintegral_finsetSum' _ fun j _ => m1 j,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (m3.const_mul _)]
  refine lintegral_mono fun x => ?_
  simp_rw [← ofReal_norm_sq]
  have n1 : 0 ≤ ∑ j, ‖G j x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ gradSq χ x := gradSq_nonneg χ x
  have n3 : 0 ≤ (1 + δ) * (χ x ^ 2 * ∑ j, ‖G j x‖ ^ 2) := by positivity
  have n4 : 0 ≤ (1 + 1 / δ) * (gradSq χ x * ‖f x‖ ^ 2) := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul n2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add n3 n4]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gradSq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ‖(χ x : ℂ) * G j x + (pd χ j x : ℂ) * f x‖ ≤ |χ x| * ‖G j x‖ + |pd χ j x| * ‖f x‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [← sq_abs (χ x), ← sq_abs (pd χ j x)]
  refine (young hδ _ _).trans (le_of_eq ?_)
  ring

/-- The cells `p ≤ a_i < p + n`. -/
def box (d : ℕ) (p : ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico p (p + n)

theorem card_box (p : ℤ) (n : ℕ) : (box d p n).card = n ^ d := by simp [box]

theorem mem_box {p : ℤ} {n : ℕ} {a : Fin d → ℤ} : a ∈ box d p n ↔ ∀ i, a i ∈ Ico p (p + n) := by
  simp [box, Fintype.mem_piFinset]

variable {Λ : ℝ}

theorem lintegral_box_le (hΛ : 0 < Λ) {W F : Pos d → ℝ≥0∞} (hF : ∀ a, ∀ᵐ x, F (x + latt Λ a) = F x)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {p : ℤ} {n : ℕ} (h1 : ∀ x, W x ≤ c)
    (h0 : ∀ x ∈ cell d Λ, ∀ a ∉ box d p n, W (x + latt Λ a) = 0) :
    ∫⁻ x, W x * F x ≤ (n : ℝ≥0∞) ^ d * (c * ∫⁻ x in cell d Λ, F x) := by
  have hQ := isTiling_latt (d := d) hΛ
  rw [hQ.lintegral_eq, tsum_eq_sum (s := box d p n) fun a ha => ?_]
  · refine (Finset.sum_le_card_nsmul _ _ (c * ∫⁻ x in cell d Λ, F x) fun a _ => ?_).trans_eq
      (by rw [card_box, nsmul_eq_mul]; push_cast; rfl)
    rw [← lintegral_const_mul' _ _ hc]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [hF a] with x hx
    rw [hx]; gcongr; exact h1 _
  · rw [setLIntegral_congr_fun hQ.measurableSet (g := fun _ => 0) fun x hx => by
      simp only [h0 x hx a ha, zero_mul]]
    simp

theorem le_lintegral_box (hΛ : 0 < Λ) {W F : Pos d → ℝ≥0∞} (hF : ∀ a, ∀ᵐ x, F (x + latt Λ a) = F x)
    {p : ℤ} {n : ℕ} (h1 : ∀ x ∈ cell d Λ, ∀ a ∈ box d p n, 1 ≤ W (x + latt Λ a)) :
    (n : ℝ≥0∞) ^ d * ∫⁻ x in cell d Λ, F x ≤ ∫⁻ x, W x * F x := by
  have hQ := isTiling_latt (d := d) hΛ
  rw [hQ.lintegral_eq]
  refine le_trans ?_ (sum_le_tsum (box d p n))
  have e : (n : ℝ≥0∞) ^ d * ∫⁻ x in cell d Λ, F x = ∑ a ∈ box d p n, ∫⁻ x in cell d Λ, F x := by
    rw [Finset.sum_const, card_box, nsmul_eq_mul]; push_cast; rfl
  rw [e]
  refine Finset.sum_le_sum fun a ha => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hQ.measurableSet, ae_restrict_of_ae (hF a)] with x hx h2
  rw [h2]
  exact le_mul_of_one_le_left' (h1 x hx a ha)

/-- A cutoff with support in the box of the cells `p ≤ a_i < p + n`. -/
structure IsBoxCut (Λ : ℝ) (ζ : Pos d → ℝ) (p : ℤ) (n : ℕ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1
  zero : ∀ x ∈ cell d Λ, ∀ a ∉ box d p n, ζ (x + latt Λ a) = 0
  slope : ∀ j x, |pd ζ j x| ≤ c

variable {ζ : Pos d → ℝ} {p : ℤ} {n : ℕ} {c : ℝ} {ρ : Pos d → ℝ}

theorem IsBoxCut.gradSq_le (h : IsBoxCut Λ ζ p n c) (x : Pos d) : gradSq ζ x ≤ d * c ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun j _ => ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.slope j x) 2

theorem IsBoxCut.gradSq_zero (h : IsBoxCut Λ ζ p n c) : ∀ x ∈ cell d Λ, ∀ a ∉ box d p n,
    gradSq ζ (x + latt Λ a) = 0 := fun x hx a ha =>
  Finset.sum_eq_zero fun j _ => by
    rw [pd_eq_zero_of_min (fun y => (h.bd y).1) (h.zero x hx a ha)]; simp

/-- The mass of `ζ² ρ` is at most `n^d` masses per cell. -/
theorem IsBoxCut.mass_le (hΛ : 0 < Λ) (h : IsBoxCut Λ ζ p n c)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) :
    ∫⁻ x, ENNReal.ofReal (ζ x ^ 2 * ρ x) ≤
      (n : ℝ≥0∞) ^ d * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x) := by
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  refine (lintegral_box_le hΛ (W := fun x => ENNReal.ofReal (ζ x ^ 2)) (c := 1) (p := p) (n := n)
    (fun a => (hρ.periodic a).mono fun x hx => by rw [hx]) ENNReal.one_ne_top (fun x => ?_)
    fun x hx a ha => by rw [h.zero x hx a ha]; simp).trans_eq (by rw [one_mul])
  exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (h.bd x).1 (h.bd x).2)

theorem IsBoxCut.err_le (hΛ : 0 < Λ) (h : IsBoxCut Λ ζ p n c)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) :
    ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ρ x) ≤
      (n : ℝ≥0∞) ^ d * (ENNReal.ofReal (d * c ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x)) :=
  lintegral_box_le hΛ (W := fun x => ENNReal.ofReal (gradSq ζ x))
    (fun a => (hρ.periodic a).mono fun x hx => by rw [hx]) ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal_le_ofReal (h.gradSq_le x))
    fun x hx a ha => by rw [h.gradSq_zero x hx a ha]; simp

/-- The gradient of a periodic function is periodic. -/
theorem IsLocWeakGradient.periodic {f : Pos d → ℝ} {G : Fin d → Pos d → ℝ}
    (h : IsLocWeakGradient f G) {a : Pos d} (hf : ∀ᵐ x, f (x + a) = f x) (j : Fin d) :
    ∀ᵐ x, G j (x + a) = G j x := by
  have tr : ∀ {g : Pos d → ℝ}, (∀ K, IsCompact K → MemLp g 2 (volume.restrict K)) →
      ∀ K, IsCompact K → MemLp (fun x => g (x + a)) 2 (volume.restrict K) := fun {g} hg K hK => by
    have h1 := (measurePreserving_add_right (volume : Measure (Pos d)) a).restrict_preimage_emb
      (measurableEmbedding_addRight a) ((fun x => x + a) '' K)
    rw [Set.preimage_image_eq _ (add_left_injective a)] at h1
    exact (hg _ (hK.image (continuous_add_const a))).comp_measurePreserving h1
  have h2 : IsLocWeakGradient (fun x => f (x + a)) fun j x => G j (x + a) := by
    refine ⟨tr h.memLp, fun j => tr (h.memLp_grad j), fun j φ hφ hc => ?_⟩
    have key := h.integral_eq j (fun y => φ (y - a)) (hφ.comp (contDiff_id.sub contDiff_const))
      (hc.comp_homeomorph (Homeomorph.subRight a))
    have e1 : ∀ y, fderiv ℝ (fun y => φ (y - a)) y = fderiv ℝ φ (y - a) := fun y => by
      simp_rw [sub_eq_add_neg]; rw [fderiv_comp_add_right]
    simp_rw [e1] at key
    rw [← integral_add_right_eq_self _ a] at key
    rw [← integral_add_right_eq_self (fun y => φ (y - a) • G j y) a] at key
    simpa only [add_sub_cancel_right] using key
  exact (h2.congr hf).unique h j

/-- `ζ² ρ` as a density on `ℝ^d`, with a bound for its gradient energy. -/
theorem IsBoxCut.density (hΛ : 0 < Λ) (h : IsBoxCut Λ ζ p n c)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) {δ : ℝ} (hδ : 0 < δ) :
    IsLatDensity (triv d) univ (fun x => ζ x ^ 2 * ρ x) ∧
      gradOn univ (fun x => ζ x ^ 2 * ρ x) ≤ (n : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (1 + δ) * gradOn (cell d Λ) ρ + ENNReal.ofReal (1 + 1 / δ) *
          (ENNReal.ofReal (d * c ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x))) := by
  obtain ⟨G, hG⟩ := exists_grad_of_gradOn hρ.grad
  have hG' : IsLocWeakGradient (fun x => √(ζ x ^ 2 * ρ x))
      fun j x => ζ x * G j x + pd ζ j x * √(ρ x) := by
    have e1 : ∀ x, ζ x * √(ρ x) = √(ζ x ^ 2 * ρ x) := fun x => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (h.bd x).1]
    have := hG.mul h.smooth
    simp_rw [e1] at this
    exact this
  have mG : ∀ j, AEMeasurable (fun x => ‖G j x‖ₑ ^ 2) := fun j =>
    (aestronglyMeasurable_of_loc (hG.memLp_grad j)).eNorm.pow_const 2
  have mG' : ∀ j, AEMeasurable (fun x => ‖ζ x * G j x + pd ζ j x * √(ρ x)‖ₑ ^ 2) := fun j =>
    (aestronglyMeasurable_of_loc (hG'.memLp_grad j)).eNorm.pow_const 2
  have mz : Measurable fun x => ENNReal.ofReal (ζ x ^ 2) :=
    (h.smooth.continuous.measurable.pow_const 2).ennreal_ofReal
  have hle : gradOn univ (fun x => ζ x ^ 2 * ρ x) ≤ (n : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (1 + δ) * gradOn (cell d Λ) ρ + ENNReal.ofReal (1 + 1 / δ) *
          (ENNReal.ofReal (d * c ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x))) := by
    have s1 : gradOn univ (fun x => ζ x ^ 2 * ρ x) ≤
        ENNReal.ofReal (1 + δ) * (∫⁻ x, ENNReal.ofReal (ζ x ^ 2) * ∑ j, ‖G j x‖ₑ ^ 2) +
          ENNReal.ofReal (1 + 1 / δ) *
            ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ρ x) := by
      have m3 : AEMeasurable fun x => ENNReal.ofReal (1 + δ) *
          (ENNReal.ofReal (ζ x ^ 2) * ∑ j, ‖G j x‖ₑ ^ 2) :=
        (mz.aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun j _ => mG j)).const_mul _
      rw [gradOn_eq hG', Measure.restrict_univ, ← lintegral_finsetSum' _ fun j _ => mG' j,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' m3]
      refine lintegral_mono_ae ?_
      filter_upwards [hρ.nonneg] with x h0
      simp_rw [← ofReal_norm_sq, Real.norm_eq_abs, sq_abs]
      have n1 : 0 ≤ ∑ j, G j x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have n2 : 0 ≤ gradSq ζ x := gradSq_nonneg ζ x
      have n3 : 0 ≤ (1 + δ) * (ζ x ^ 2 * ∑ j, G j x ^ 2) := by positivity
      have n4 : 0 ≤ (1 + 1 / δ) * (gradSq ζ x * ρ x) := by positivity
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul n2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add n3 n4]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gradSq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => (young hδ _ _).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt h0]
    refine s1.trans ?_
    have s2 := lintegral_box_le hΛ (W := fun x => ENNReal.ofReal (ζ x ^ 2))
      (F := fun x => ∑ j, ‖G j x‖ₑ ^ 2) (c := 1) (p := p) (n := n) (fun a => by
        filter_upwards [ae_all_iff.2 fun j => hG.periodic (a := latt Λ a)
          ((hρ.periodic a).mono fun x hx => by rw [hx]) j] with x hx
        simp_rw [hx]) ENNReal.one_ne_top
      (fun x => ENNReal.ofReal_le_one.2 (pow_le_one₀ (h.bd x).1 (h.bd x).2))
      fun x hx a ha => by rw [h.zero x hx a ha]; simp
    rw [one_mul, lintegral_finsetSum' _ fun j _ => (mG j).restrict, ← gradOn_eq hG] at s2
    refine (add_le_add (mul_le_mul_right s2 _) (mul_le_mul_right (h.err_le hΛ hρ) _)).trans
      (le_of_eq ?_)
    ring
  have hn : (n : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  refine ⟨⟨hρ.nonneg.mono fun x hx => mul_nonneg (sq_nonneg _) hx, fun a => by simp,
    ne_top_of_le_ne_top ?_ hle, ?_⟩, hle⟩
  · have := hρ.grad
    have := hρ.mass
    finiteness
  · rw [Measure.restrict_univ]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hn hρ.mass) (h.mass_le hΛ hρ)

theorem TwoSidedOn.le {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)} {C : ℝ≥0}
    (h : TwoSidedOn v Q C) {σ : Pos d → ℝ} (hσ : IsLatDensity v Q σ) :
    latInf v σ ≤ bulkOn Q σ + C * gradOn Q σ ∧ bulkOn Q σ ≤ latInf v σ + C * gradOn Q σ := by
  obtain ⟨h1, h2, h3⟩ := h σ hσ
  have h4 := hσ.grad
  rw [excOn, abs_le] at h3
  constructor
  · rw [← ENNReal.toReal_le_toReal h1 (by finiteness), ENNReal.toReal_add h2 (by finiteness),
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    linarith [h3.2]
  · rw [← ENNReal.toReal_le_toReal h2 (by finiteness), ENNReal.toReal_add h1 (by finiteness),
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    linarith [h3.1]

end NextOrder.Loc

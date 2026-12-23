module

public import NextOrder.Locality.BoxDensity
public import NextOrder.Locality.Split

/-!
# Lemma 6.2, upper bound at one scale
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ} {Λ : ℝ}

variable {ζ : Pos d → ℝ} {p : ℤ} {n : ℕ} {c : ℝ} {ρ : Pos d → ℝ}

/-- The two cutoffs for the scale `K`, `L = K²`. -/
theorem exists_boxCuts (d : ℕ) (hΛ : 0 < Λ) {K : ℕ} (hK : 1 ≤ K) : ∃ ζ ξ : Pos d → ℝ,
    IsBoxCut Λ ζ 0 (K ^ 2 + K) (7 / (K * Λ)) ∧ IsBoxCut Λ ξ (-K) (K ^ 2 + 3 * K) (7 / (K * Λ)) ∧
      (∀ x ∈ cell d Λ, ∀ a ∈ box d 0 (K ^ 2 + K), ξ (x + latt Λ a) = 1) ∧
      (∀ x ∈ cell d Λ, ∀ a ∈ box d K (K ^ 2 - K), ζ (x + latt Λ a) = 1) ∧
      ∀ x, ∑' a : Fin d → ℤ, ENNReal.ofReal (ζ (x + latt Λ a) ^ 2) = ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d := by
  have hK2 : K ≤ K ^ 2 := by nlinarith
  obtain ⟨ζ, a1, a2, a3, a4, a5, a6⟩ := exists_box d K (K ^ 2) hK hK2 hΛ
  obtain ⟨ξ, b1, b2, b3, b4, b5, -⟩ := exists_box d K (K ^ 2 + 2 * K) hK (by omega) hΛ
  let k : Fin d → ℤ := fun _ => K
  have e : ∀ x a, x + latt Λ a + latt Λ k = x + latt Λ (a + k) := fun x a => by
    rw [map_add, add_assoc]
  refine ⟨ζ, fun x => ξ (x + latt Λ k), ⟨a1, a2, fun x hx a ha => a4 x hx a ?_, a5⟩,
    ⟨b1.comp (contDiff_id.add contDiff_const), fun x => b2 _, fun x hx a ha => ?_, fun j x => ?_⟩,
    fun x hx a ha => ?_, fun x hx a ha => a3 x hx a fun i => ?_, a6⟩
  · rw [mem_box] at ha; push Not at ha
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, by simp only [mem_Ico] at hi ⊢; push_cast at hi ⊢; omega⟩
  · rw [mem_box] at ha; push Not at ha
    obtain ⟨i, hi⟩ := ha
    simp only [e]
    refine b4 x hx _ ⟨i, ?_⟩
    simp only [mem_Ico, Pi.add_apply, k] at hi ⊢; push_cast at hi ⊢; omega
  · rw [pd_comp_add]; exact b5 _ _
  · simp only [e]
    refine b3 x hx _ fun i => ?_
    have := mem_box.1 ha i
    simp only [mem_Ico, Pi.add_apply, k] at this ⊢; push_cast at this ⊢; omega
  · have := mem_box.1 ha i
    simp only [mem_Ico] at this ⊢
    rw [Nat.cast_sub hK2] at this; push_cast at this ⊢; omega

theorem outerInf_zero {A : Type} [AddCommGroup A] {v : A →+ Pos d} {ρ : Pos d → ℝ} :
    outerInf v (fun _ => 0) ρ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (fun _ => 0) (iInf_le_of_le (fun h => ?_) (iInf_le_of_le ?_ ?_))
  · simp [orbit]
  · exact .of_forall fun x hx => absurd rfl hx
  · have : ∀ f : Pos d → ℂ, dirichlet (mulR (fun _ => 0) f) = 0 := fun f => by
      rw [show mulR (fun _ => 0) f = fun _ => 0 from funext fun x => by simp [mulR]]
      exact dirichlet_zero
    simp [this]

/-- The energy of a cut-off family. -/
theorem tsum_dirichlet_mulR_le {ι : Type} [Countable ι] {ζ : Pos d → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {c c' : ℝ} (h1 : ∀ x, |ζ x| ≤ c) (h2 : ∀ j x, |pd ζ j x| ≤ c') {δ : ℝ} (hδ : 0 < δ)
    {ψ : ι → L2 d}
    (hψ : ∀ n, MemH1 (ψ n : Pos d → ℂ)) {σ : Pos d → ℝ}
    (hσ : ∀ᵐ x, ∑' n, ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal (σ x)) (W : ι → ℝ≥0∞)
    (hW : ∀ n G, IsWeakGradient (ψ n : Pos d → ℂ) G →
      ∫⁻ x, ENNReal.ofReal (ζ x ^ 2) * ∑ j, ‖G j x‖ₑ ^ 2 ≤ W n) :
    ∑' n, dirichlet (mulR ζ (ψ n)) ≤ ENNReal.ofReal (1 + δ) * ∑' n, W n +
      ENNReal.ofReal (1 + 1 / δ) * ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (σ x) := by
  have e1 : ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (σ x) =
      ∑' n, ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ‖ψ n x‖ₑ ^ 2 := by
    rw [← lintegral_tsum fun n => aemeasurable_gradSq_mul hζ _]
    refine lintegral_congr_ae ?_
    filter_upwards [hσ] with x hx
    rw [ENNReal.tsum_mul_left, hx]
  rw [e1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n => ?_
  obtain ⟨G, hG⟩ := hψ n
  refine (dirichlet_mulR_le hζ h1 h2 hδ hG).trans ?_
  gcongr
  exact hW n G hG

theorem bulk_split (ζ ρ : Pos d → ℝ) : bulkOn univ (fun x => ζ x ^ 2 * ρ x) =
    ENNReal.ofReal (tfConst d) * ∫⁻ x, ENNReal.ofReal (ζ x ^ 2) ^ (1 + 2 / d : ℝ) *
      ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) := by
  rw [bulkOn, Measure.restrict_univ]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem IsBoxCut.bulk_le (hΛ : 0 < Λ) (h : IsBoxCut Λ ζ p n c)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) :
    bulkOn univ (fun x => ζ x ^ 2 * ρ x) ≤ (n : ℝ≥0∞) ^ d * bulkOn (cell d Λ) ρ := by
  have hp : (0 : ℝ) < 1 + 2 / d := by positivity
  rw [bulk_split, bulkOn, mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (lintegral_box_le hΛ (c := 1) (p := p) (n := n)
    (fun a => (hρ.periodic a).mono fun x hx => by rw [hx]) ENNReal.one_ne_top (fun x => ?_)
    fun x hx a ha => ?_).trans_eq (by rw [one_mul])
  · exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (pow_le_one₀ (h.bd x).1 (h.bd x).2)) hp.le
  · rw [h.zero x hx a ha]; simp [ENNReal.zero_rpow_of_pos hp]

theorem le_bulk (hΛ : 0 < Λ) (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) {q : ℤ} {k : ℕ}
    (h1 : ∀ x ∈ cell d Λ, ∀ a ∈ box d q k, ζ (x + latt Λ a) = 1) :
    (k : ℝ≥0∞) ^ d * bulkOn (cell d Λ) ρ ≤ bulkOn univ (fun x => ζ x ^ 2 * ρ x) := by
  rw [bulk_split, bulkOn, mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine le_lintegral_box hΛ (fun a => (hρ.periodic a).mono fun x hx => by rw [hx])
    (p := q) fun x hx a ha => ?_
  rw [h1 x hx a ha]; simp

/-- One scale of the upper bound. -/
theorem percell_upper {C : ℝ≥0} (hC : TwoSidedWith d C) (hΛ : 0 < Λ)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    bulkOn (cell d Λ) ρ ≠ ⊤ ∧
    ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * latInf (latt Λ) ρ ≤ ENNReal.ofReal (1 + δ) *
      (((K ^ 2 + 3 * K : ℕ) : ℝ≥0∞) ^ d * bulkOn (cell d Λ) ρ +
        C * (((K ^ 2 + 3 * K : ℕ) : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (1 + δ) * gradOn (cell d Λ) ρ + ENNReal.ofReal (1 + 1 / δ) *
          (ENNReal.ofReal (d * (7 / (K * Λ)) ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x)))) + 1) +
      ENNReal.ofReal (1 + 1 / δ) * (((K ^ 2 + K : ℕ) : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (d * (7 / (K * Λ)) ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x))) := by
  obtain ⟨ζ, ξ, hζ, hξ, ξ1, -, hsum⟩ := exists_boxCuts d hΛ hK
  have hQ := isTiling_latt (d := d) hΛ
  obtain ⟨D, DP⟩ := hξ.density hΛ hρ hδ
  obtain ⟨Yt, Bt, -⟩ := hC.triv _ D
  have hB0 := le_bulk hΛ hρ ξ1
  have hB1 : bulkOn (cell d Λ) ρ ≠ ⊤ := by
    refine ne_top_of_le_ne_top Bt (le_trans (le_mul_of_one_le_left' ?_) hB0)
    exact one_le_pow₀ (by exact_mod_cast (by nlinarith : 1 ≤ K ^ 2 + K))
  refine ⟨hB1, ?_⟩
  set Y := latInf (triv d) fun x => ξ x ^ 2 * ρ x with hY
  have hYle := (hC.triv.le D).1.trans (add_le_add (hξ.bulk_le hΛ hρ) (mul_le_mul_right DP _))
  -- a family with almost minimal energy
  have hlt : Y < Y + 1 := ENNReal.lt_add_right Yt one_ne_zero
  rw [hY] at hlt
  conv_lhs at hlt => rw [latInf]
  obtain ⟨ψ, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hψ1, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hψ2, hlt⟩ := iInf_lt_iff.1 hlt
  rw [← hY] at hlt
  simp_rw [tsum_orbit_triv] at hψ2
  have hH : ∀ n, MemH1 (ψ n : Pos d → ℂ) := fun n => dirichlet_lt_top_iff.1
    (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top (ne_top_of_lt hlt) n))
  -- the normalised cutoff
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ) ^ d with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ hK)
  have hN0 : 0 < N := by linarith
  have hNe : ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d = ENNReal.ofReal N := by
    rw [hN, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set κ : ℝ := √N⁻¹ with hκ
  have hκ2 : κ ^ 2 = N⁻¹ := Real.sq_sqrt (inv_nonneg.2 hN0.le)
  have hκ1 : κ ≤ 1 := Real.sqrt_le_one.2 (inv_le_one_of_one_le₀ hN1)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hg : latInf (latt Λ) ρ ≤
      innerInf (fun x => κ * ζ x) ρ + outerInf (latt Λ) (fun _ => 0) ρ := by
    refine latInf_le_inner_add_outer hQ (hζ.smooth.continuous.measurable.const_mul κ)
      measurable_const (fun x => ?_) (fun x => by simp) (fun _ _ => rfl) (fun x => ?_) hρ.periodic
    · rw [abs_of_nonneg (mul_nonneg hκ0 (hζ.bd x).1)]
      exact (mul_le_of_le_one_left (hζ.bd x).1 hκ1).trans (hζ.bd x).2
    · simp_rw [mul_pow, hκ2, ENNReal.ofReal_mul (inv_nonneg.2 hN0.le)]
      rw [ENNReal.tsum_mul_left, hsum, hNe, ← ENNReal.ofReal_mul (inv_nonneg.2 hN0.le),
        inv_mul_cancel₀ hN0.ne']
      simp
  rw [outerInf_zero, add_zero] at hg
  have hone : ∀ x, ζ x ≠ 0 → ξ x = 1 := fun x hx => by
    obtain ⟨a, ha, -⟩ := hQ.existsUnique x
    have e : x + latt Λ a + latt Λ (-a) = x := by rw [map_neg, add_neg_cancel_right]
    have h1 : -a ∈ box d 0 (K ^ 2 + K) := by
      by_contra h2; exact hx (e ▸ hζ.zero _ ha _ h2)
    exact e ▸ ξ1 _ ha _ h1
  have hin : innerInf (fun x => κ * ζ x) ρ ≤ ∑' j, dirichlet (mulR (fun x => κ * ζ x) (ψ j)) :=
    innerInf_le (isBessel_orbit_triv.1 hψ1) (hψ2.mono fun x hx h1 => by
      rw [hx, hone x fun h2 => h1 (by rw [h2, mul_zero])]; simp)
  have hsc : ∀ j, dirichlet (mulR (fun x => κ * ζ x) (ψ j)) =
      ENNReal.ofReal N⁻¹ * dirichlet (mulR ζ (ψ j)) := fun j => by
    have := dirichlet_const_smul (mulR ζ (ψ j)) (κ : ℂ)
    rw [← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, hκ2] at this
    rw [← this]
    congr 1; funext x; simp [mulR]; ring
  have hen := tsum_dirichlet_mulR_le hζ.smooth (c := 1)
    (fun x => by rw [abs_of_nonneg (hζ.bd x).1]; exact (hζ.bd x).2) hζ.slope hδ hH hψ2
    (fun n => dirichlet (ψ n : Pos d → ℂ)) fun n G hG => by
      rw [dirichlet_eq hG, ← lintegral_finsetSum' _ fun j _ =>
        (hG.memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2]
      refine lintegral_mono fun x => mul_le_of_le_one_left' ?_
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (hζ.bd x).1 (hζ.bd x).2)
  have herr : ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ξ x ^ 2 * ρ x) ≤
      ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ρ x) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hρ.nonneg] with x h0
    gcongr
    exact mul_le_of_le_one_left h0 (pow_le_one₀ (hξ.bd x).1 (hξ.bd x).2)
  calc ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * latInf (latt Λ) ρ
      ≤ ENNReal.ofReal N * ∑' j, ENNReal.ofReal N⁻¹ * dirichlet (mulR ζ (ψ j)) := by
        rw [hNe]
        refine mul_le_mul_right (hg.trans (hin.trans_eq ?_)) _
        exact tsum_congr hsc
    _ = ∑' j, dirichlet (mulR ζ (ψ j)) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hN0.le,
          mul_inv_cancel₀ hN0.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := hen.trans (add_le_add (mul_le_mul_right (hlt.le.trans (add_le_add hYle le_rfl)) _)
        (mul_le_mul_right (herr.trans (hζ.err_le hΛ hρ)) _))

end NextOrder.Loc

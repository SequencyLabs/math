/-
Kinetic energy at prescribed density: small mass, and relations between the headlines.
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Constants
public import Kinetic.Sanity.Orbitals

/-!
# The infimum `T`, small mass, and relations between the headlines

1. `T < ∞` exactly if some admissible operator has finite kinetic energy (`kineticInf_ne_top_iff`).
2. **Small mass.**  If `∫ ρ ≤ q`, then `√ρ` in each of the `q` spin states, with equal weights,
   is admissible and has energy exactly `P` (`exists_admissible_gradCost`).  So `T ≤ P`.
3. The class of densities contains `φ²` for every test function `φ ≥ 0`, and for the zero density
   `T = B = P = 0`.
4. **Relations.**  The lower bound implies `∫ ρ^{1+2/d} < ∞` (`lintegral_ne_top_of_lowerBound`).
   The lower and the upper bound together imply the two-sided bound
   (`TwoSidedHeadline.of_lower_of_upper`), and the two-sided bound implies the lower bound
   (`TwoSidedBound.lowerBound`).

These relations are implications between propositions.  No headline is proved here.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic

/-! ## The function `√ρ` as an orbital -/

section SqrtOrbital

variable {d q : ℕ} {ρ : Pos d → ℝ}

theorem IsH1Density.integrable (h : IsH1Density ρ) : Integrable ρ := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  refine ((memLp_two_iff_integrable_sq hG.memLp.aestronglyMeasurable).1 hG.memLp).congr ?_
  filter_upwards [h.nonneg] with x hx
  exact Real.sq_sqrt hx

theorem IsH1Density.memLp_sqrt_smul (h : IsH1Density ρ) (v : EuclideanSpace ℂ (Fin q)) :
    MemLp (fun x => √(ρ x) • v) 2 volume := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  exact (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hG.memLp

/-- The orbital `x ↦ √ρ(x) v` with a fixed spin vector `v ∈ ℂ^q`. -/
noncomputable def sqrtOrbital (h : IsH1Density ρ) (v : EuclideanSpace ℂ (Fin q)) : OneBody d q :=
  (h.memLp_sqrt_smul v).toLp

theorem coeFn_sqrtOrbital (h : IsH1Density ρ) (v : EuclideanSpace ℂ (Fin q)) :
    sqrtOrbital h v =ᵐ[volume] fun x => √(ρ x) • v := MemLp.coeFn_toLp _

/-- `∫ |∇(√ρ v)|² = ∫ |∇√ρ|²` for a unit vector `v`. -/
theorem dirichlet_sqrtOrbital (h : IsH1Density ρ) {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1) :
    dirichlet (sqrtOrbital h v) = gradCost ρ := by
  obtain ⟨G, hG⟩ := h.sqrt_memH1
  let L : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin q) :=
    { toLinearMap := LinearMap.toSpanSingleton ℝ _ v
      norm_map' := fun r => by simp [norm_smul, hv] }
  have h1 : IsWeakGradient (fun x => √(ρ x) • v) fun j x => L (G j x) := hG.comp_isometry L
  rw [dirichlet_congr (coeFn_sqrtOrbital h v), dirichlet_eq h1, gradCost, dirichlet_eq hG]
  refine Finset.sum_congr rfl fun j _ => lintegral_congr fun x => ?_
  rw [← ofReal_norm, L.norm_map, ofReal_norm]

theorem memH1_sqrtOrbital (h : IsH1Density ρ) {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1) :
    MemH1 (sqrtOrbital h v : Pos d → EuclideanSpace ℂ (Fin q)) :=
  dirichlet_lt_top_iff.1 (dirichlet_sqrtOrbital h hv ▸ h.gradCost_lt_top)

/-- `|√ρ(x) v|² = ρ(x)` for a unit vector `v`. -/
theorem norm_sqrtOrbital_sq (h : IsH1Density ρ) {v : EuclideanSpace ℂ (Fin q)} (hv : ‖v‖ = 1) :
    ∀ᵐ x, ‖sqrtOrbital h v x‖ ^ 2 = ρ x := by
  filter_upwards [coeFn_sqrtOrbital h v, h.nonneg] with x hx h0
  rw [hx, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]

/-- `⟨√ρ v, √ρ w⟩ = (∫ ρ) ⟨v, w⟩`. -/
theorem inner_sqrtOrbital (h : IsH1Density ρ) (v w : EuclideanSpace ℂ (Fin q)) :
    ⟪sqrtOrbital h v, sqrtOrbital h w⟫_ℂ = ((∫ x, ρ x : ℝ) : ℂ) * ⟪v, w⟫_ℂ := by
  rw [L2.inner_def, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtOrbital h v, coeFn_sqrtOrbital h w, h.nonneg] with x h1 h2 h0
  rw [h1, h2, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]

end SqrtOrbital

section Infimum

variable {d q : ℕ}

theorem kineticInf_le {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ} (h : Admissible γ ρ) :
    kineticInf q ρ ≤ kinetic γ := iInf₂_le γ h

/-- The infimum is finite exactly if some admissible `γ` has finite kinetic energy. So the first
conclusion of `TwoSidedBound` contains the statement that the infimum is over a nonempty set. -/
theorem kineticInf_ne_top_iff {ρ : Pos d → ℝ} :
    kineticInf q ρ ≠ ⊤ ↔ ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧ kinetic γ ≠ ⊤ := by
  simp [kineticInf, iInf_eq_top]

/-! ## Small mass -/

open InnerProductSpace in
/-- **Small mass.** If `∫ ρ ≤ q`, the operator `q^{-1} ∑_σ |√ρ e_σ⟩⟨√ρ e_σ|` is admissible for
`ρ` and has the kinetic energy `∫ |∇√ρ|²`. For `q = 1` this is the single orbital `√ρ`. -/
theorem exists_admissible_gradCost (hq : 1 ≤ q) {ρ : Pos d → ℝ} (h : IsH1Density ρ)
    (hm : ∫ x, ρ x ≤ q) :
    ∃ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ ∧ kinetic γ = gradCost ρ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm0 : 0 ≤ ∫ x, ρ x := integral_nonneg_of_ae h.nonneg
  let e (s : Fin q) : EuclideanSpace ℂ (Fin q) := EuclideanSpace.single s 1
  have he (s : Fin q) : ‖e s‖ = 1 := by simp [e]
  let c : ℂ := ((√(q : ℝ))⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = (q : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hq0.le]
  let f (s : Fin q) : OneBody d q := c • sqrtOrbital h (e s)
  have hgram (s : Fin q) : ∑ t, ‖⟪f s, f t⟫_ℂ‖ ≤ 1 := by
    have h1 (t : Fin q) : ‖⟪f s, f t⟫_ℂ‖ = if s = t then (q : ℝ)⁻¹ * ∫ x, ρ x else 0 := by
      have h2 : ‖⟪e s, e t⟫_ℂ‖ = if s = t then 1 else 0 := by
        rw [EuclideanSpace.inner_single_left]
        by_cases hst : s = t
        · simp [e, hst]
        · simp [e, hst]
      have h3 : ‖((∫ x, ρ x : ℝ) : ℂ)‖ = ∫ x, ρ x := by
        rw [Complex.norm_real, Real.norm_of_nonneg hm0]
      rw [inner_smul_left, inner_smul_right, inner_sqrtOrbital, norm_mul, norm_mul, norm_mul,
        RCLike.norm_conj, h2, h3, ← mul_assoc, ← sq, hc]
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_ite_eq Finset.univ s, ite_eq_left (Finset.mem_univ s), inv_mul_le_iff₀ hq0,
      mul_one]
    exact hm
  have hle := sum_rankOne_le_one (norm_sum_smul_sq_le hgram)
  have hH (s : Fin q) : MemH1 (f s : Pos d → EuclideanSpace ℂ (Fin q)) := by
    rw [← dirichlet_lt_top_iff, dirichlet_smul_coe, dirichlet_sqrtOrbital h (he s)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) h.gradCost_lt_top
  refine ⟨∑ s, rankOne ℂ (f s) (f s), (admissible_sum_rankOne hle).congr ?_, ?_⟩
  · have h3 : ∀ᵐ x, ∀ s, ‖f s x‖ ^ 2 = (q : ℝ)⁻¹ * ρ x := by
      rw [ae_all_iff]
      intro s
      filter_upwards [Lp.coeFn_smul c (sqrtOrbital h (e s)), norm_sqrtOrbital_sq h (he s)]
        with x h1 h2
      rw [h1, Pi.smul_apply, norm_smul, mul_pow, hc, h2]
    filter_upwards [h3] with x hx
    simp_rw [hx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hq0.ne', one_mul]
  · rw [kinetic_sum_rankOne hH]
    have h4 : ‖c‖ₑ ^ 2 = ENNReal.ofReal (q : ℝ)⁻¹ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hc]
    simp_rw [f, dirichlet_smul_coe, dirichlet_sqrtOrbital h (he _), h4]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq0.le, mul_inv_cancel₀ hq0.ne',
      ENNReal.ofReal_one, one_mul]

/-- `T ≤ P`, with coefficient one, for mass at most `q`. -/
theorem kineticInf_le_gradCost (hq : 1 ≤ q) {ρ : Pos d → ℝ} (h : IsH1Density ρ)
    (hm : ∫ x, ρ x ≤ q) : kineticInf q ρ ≤ gradCost ρ := by
  obtain ⟨γ, hγ, hk⟩ := exists_admissible_gradCost hq h hm
  exact (kineticInf_le hγ).trans hk.le

/-! ## Examples of densities -/

/-- The hypothesis of the headlines is satisfiable: `φ²` is an `H¹` density for every test function
`φ ≥ 0`, with `P = ∫ |∇φ|²`. -/
theorem isH1Density_sq {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x, 0 ≤ φ x) :
    IsH1Density (fun x => φ x ^ 2) ∧ gradCost (fun x => φ x ^ 2) =
      ∑ j, ∫⁻ x, ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ₑ ^ 2 := by
  have h : (fun x => √(φ x ^ 2)) = φ := funext fun x => Real.sqrt_sq (h0 x)
  refine ⟨⟨.of_forall fun x => sq_nonneg _, ⟨_, h ▸ isWeakGradient_of_contDiff hφ hc⟩⟩, ?_⟩
  rw [gradCost, h, dirichlet_eq (isWeakGradient_of_contDiff hφ hc)]

/-- The vacuum: `T = B = P = 0`. -/
theorem zero_density (hq : 1 ≤ q) :
    IsH1Density (fun _ : Pos d => (0 : ℝ)) ∧ gradCost (fun _ : Pos d => (0 : ℝ)) = 0 ∧
      bulk q (fun _ : Pos d => (0 : ℝ)) = 0 ∧ kineticInf q (fun _ : Pos d => (0 : ℝ)) = 0 := by
  have hP : gradCost (fun _ : Pos d => (0 : ℝ)) = 0 := by simp [gradCost]
  have h1 : IsH1Density (fun _ : Pos d => (0 : ℝ)) :=
    ⟨.of_forall fun _ => le_rfl, ⟨_, by simpa using isWeakGradient_zero (d := d) (F := ℝ)⟩⟩
  refine ⟨h1, hP, ?_, ?_⟩
  · have : (0 : ℝ) < 1 + 2 / d := by positivity
    simp [bulk, ENNReal.zero_rpow_of_pos this]
  · exact le_antisymm ((kineticInf_le_gradCost hq h1 (by simp)).trans hP.le) bot_le

/-! ## Relations between the headlines -/

theorem LowerBound.le_kineticInf (H : LowerBound d) : ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ,
    IsH1Density ρ →
    bulk q ρ ≤ kineticInf q ρ + C * gradCost ρ := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hρ => ?_⟩
  rw [← tsub_le_iff_right]
  exact le_iInf₂ fun γ h => tsub_le_iff_right.2 (hC q hq ρ hρ γ h)

theorem UpperBound.kineticInf_le (H : UpperBound d) : ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ,
    IsH1Density ρ →
    kineticInf q ρ ≤ bulk q ρ + C * gradCost ρ := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hρ => ?_⟩
  obtain ⟨γ, h, hle⟩ := hC q hq ρ hρ
  exact (iInf₂_le γ h).trans hle

/-- The two-sided bound follows from the one-sided bounds and `B < ∞`. -/
theorem TwoSidedBound.of_bounds (hl : LowerBound d) (hu : UpperBound d)
    (hB : ∀ q : ℕ, 1 ≤ q → ∀ ρ : Pos d → ℝ, IsH1Density ρ → bulk q ρ ≠ ⊤) : TwoSidedBound d := by
  obtain ⟨C, hC⟩ := hl.le_kineticInf
  obtain ⟨C', hC'⟩ := hu.kineticInf_le
  refine ⟨max C C', fun q hq ρ hρ => ?_⟩
  have hP := hρ.gradCost_lt_top.ne
  have hBt := hB q hq ρ hρ
  have hT : kineticInf q ρ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hC' q hq ρ hρ)
  refine ⟨hT, hBt, hP, ?_⟩
  have h1 := ENNReal.toReal_mono (by finiteness) (hC q hq ρ hρ)
  have h2 := ENNReal.toReal_mono (by finiteness) (hC' q hq ρ hρ)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.coe_toReal]
      at h1 h2
  have h0 : 0 ≤ (gradCost ρ).toReal := ENNReal.toReal_nonneg
  have h3 : (C : ℝ) * (gradCost ρ).toReal ≤ (max C C' : ℝ≥0) * (gradCost ρ).toReal :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C C') h0
  have h4 : (C' : ℝ) * (gradCost ρ).toReal ≤ (max C C' : ℝ≥0) * (gradCost ρ).toReal :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right C C') h0
  rw [abs_le]
  constructor <;> linarith

/-- Conversely the third headline contains the first. -/
theorem TwoSidedBound.lowerBound (H : TwoSidedBound d) : LowerBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hρ γ h => ?_⟩
  obtain ⟨hT, hB, hP, hle⟩ := hC q hq ρ hρ
  refine le_trans ?_ (add_le_add_left (Kinetic.kineticInf_le h) _)
  rw [← ENNReal.toReal_le_toReal hB (by finiteness), ENNReal.toReal_add hT (by finiteness),
      ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  linarith [(abs_le.1 hle).1]

/-- **`B < ∞` follows from the lower bound.** Use `q' ≥ ∫ ρ` spin states: there `T ≤ P`, so the
lower bound gives `B_{q'}(ρ) ≤ (1 + C) P`. This works because the constant `C` does not depend on
the number of spin states, and it avoids the Sobolev inequality. -/
theorem lintegral_ne_top_of_lowerBound (hd : 1 ≤ d) (H : LowerBound d) {ρ : Pos d → ℝ}
    (hρ : IsH1Density ρ) : ∫⁻ x, ENNReal.ofReal (ρ x) ^ (1 + 2 / d : ℝ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := H
  obtain ⟨n, hn⟩ := exists_nat_ge (∫ x, ρ x)
  have hn1 : 1 ≤ n + 1 := by omega
  obtain ⟨γ, hγ, hk⟩ := exists_admissible_gradCost (q := n + 1) hn1 hρ
    (hn.trans (by push_cast; linarith))
  have h := hC (n + 1) hn1 ρ hρ γ hγ
  intro htop
  have hc : 0 < tfConst d * ((n + 1 : ℕ) : ℝ) ^ (-(2 / d) : ℝ) :=
    mul_pos (tfConst_pos hd) (by positivity)
  have hP := hρ.gradCost_lt_top
  rw [bulk, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_le_iff, hk] at h
  exact (ENNReal.add_lt_top.2 ⟨hP, ENNReal.mul_lt_top ENNReal.coe_lt_top hP⟩).ne h

/-- The two one-sided bounds in dimension `d` give the two-sided bound, including the finiteness of
`T`, `B` and `P`. -/
theorem TwoSidedBound.of_lower_of_upper (hd : 1 ≤ d) (hl : LowerBound d) (hu : UpperBound d) :
    TwoSidedBound d :=
  .of_bounds hl hu fun _ _ _ hρ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ne_top_of_lowerBound hd hl hρ)

end Infimum

/-- **The third headline follows from the first two.** -/
theorem TwoSidedHeadline.of_lower_of_upper (hl : LowerHeadline) (hu : UpperHeadline) :
    TwoSidedHeadline := fun d hd => .of_lower_of_upper (by omega) (hl d hd) (hu d hd)

/-- The third headline contains the first. -/
theorem TwoSidedHeadline.lowerHeadline (H : TwoSidedHeadline) : LowerHeadline :=
  fun d hd => (H d hd).lowerBound

/-- The first headline for finite orthonormal families without spin (F, p. 7, with the gradient
term squared), for families whose density has `√ρ ∈ H¹`. By the Hoffmann-Ostenhof inequality this
holds whenever all `u_n` are in `H¹`. `FrankBound.of_lowerBound` in `Kinetic/Sanity/Frank.lean` proves
that, and is the version without the assumption. -/
theorem LowerBound.orthonormal {d : ℕ} (H : LowerBound d) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (u : Fin N → OneBody d 1), Orthonormal ℂ u →
      IsH1Density (fun x => ∑ n, ‖u n x‖ ^ 2) →
        ENNReal.ofReal (tfConst d) *
            ∫⁻ x, ENNReal.ofReal (∑ n, ‖u n x‖ ^ 2) ^ (1 + 2 / d : ℝ) ≤
          ∑ n, dirichlet (u n) + C * gradCost fun x => ∑ n, ‖u n x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun N u hu hρ => ?_⟩
  obtain ⟨ha, hk⟩ := orthonormal_family hu
  have h := hC 1 le_rfl _ hρ _ ha
  rw [hk] at h
  simpa [bulk] using h

end Kinetic

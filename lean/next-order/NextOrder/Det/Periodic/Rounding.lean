module

public import NextOrder.Det.Periodic.Traces
public import NextOrder.Det.Periodic.Projection
public import NextOrder.Det.Periodic.Digits

/-!
# Rounding: from `0 ≤ γ ≤ 1` to a projection (Steps 4, 5, 6)

Let `0 ≤ γ ≤ 1` commute with the lattice `Λℤ^d`, let `γ = ∑_l 2^{-(l+1)} D_l` be its binary digits
(`Digits.lean`), and `W_0, W_1, …` the family of `Family.lean` with the parameter `M`.  Then

`P = ∑_l W_l* D_l W_l`

is a projection that commutes with the lattice and has exactly the density of `γ`, and for every
`δ > 0` its kinetic energy per cell is at most

`(1+δ) E(γ) + (1+1/δ) (2π/(ΛM))² m`,

where `E(γ)` is the energy and `m` the mass of `γ` per cell (`exists_rounding`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace NextOrder.PerDet

open Loc (mom)

variable {d : ℕ} {κ : Type}

/-! ## The mass and the energy in terms of the square root -/

/-- `∑_k ∫ |∇ X 1_E b_k|²`. -/
def muGrad (b : HilbertBasis κ ℂ (Loc.L2 d)) (X : Loc.L2 d →L[ℂ] Loc.L2 d) (E : Set (Pos d)) :
    ℝ≥0∞ := ∑' k, dirichlet (X (Loc.cut E (b k)) : Pos d → ℂ)

/-- The gradient as a limit of bounded functions `mom d m` of the momentum. -/
theorem muGrad_eq_iSup (b : HilbertBasis κ ℂ (Loc.L2 d)) (X : Loc.L2 d →L[ℂ] Loc.L2 d)
    (E : Set (Pos d)) : muGrad b X E = ⨆ m : ℕ, mu b (mom d m ∘L X) E :=
  Loc.tsum_dirichlet_eq_iSup _

theorem mu_mom_mono (b : HilbertBasis κ ℂ (Loc.L2 d)) (X : Loc.L2 d →L[ℂ] Loc.L2 d)
    (E : Set (Pos d)) : Monotone fun m : ℕ => mu b (mom d m ∘L X) E := fun m m' hm =>
  tsum_le_tsum fun k => by
    simp only [ContinuousLinearMap.comp_apply, Loc.enorm_mom]
    exact cutGrad_mono _ hm

theorem commLatt_mom (Λ : ℝ) (m : ℕ) : CommLatt Λ (mom d m) := fun _ _ => Loc.mom_shift _ _ _

theorem CommLatt.comp {Λ : ℝ} {X Y : Loc.L2 d →L[ℂ] Loc.L2 d} (hX : CommLatt Λ X)
    (hY : CommLatt Λ Y) : CommLatt Λ (X ∘L Y) := fun a f => by
  simp only [ContinuousLinearMap.comp_apply]; rw [hY, hX]

/-- `Tr 1_E T = μ_{√T}(E)`. -/
theorem formTrace_eq_mu (b : HilbertBasis κ ℂ (Loc.L2 d)) (T : Loc.L2 d →L[ℂ] Loc.L2 d)
    {E : Set (Pos d)} (hE : MeasurableSet E) :
    formTrace T (fun f => ∫⁻ x in E, ‖f x‖ₑ ^ 2) = mu b (opSqrt T) E := by
  simp_rw [← Loc.enorm_cut_sq hE]
  rw [formTrace_eq_tsum T (Loc.cut E) b]
  refine (tsum_sq_eq_adjoint (Loc.cut E ∘L opSqrt T) b b).trans (tsum_congr fun k => ?_)
  congr 2
  refine ext_inner_right ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    ← Loc.inner_cut_left, sqrt_symm]

/-! ## The energy of one function -/

variable {i₀ : Fin d} {Λ : ℝ} {M : ℕ} {W : ℕ → Loc.L2 d →L[ℂ] Loc.L2 d}

/-- Two functions with the same `W_l f` for all `l` are equal. -/
theorem IsSpread.ext (h : IsSpread i₀ Λ M W) {f g : Loc.L2 d} (hfg : ∀ l, W l f = W l g) :
    f = g := by
  have h1 := h.parseval (f - g)
  simp only [map_sub, hfg, sub_self] at h1
  rw [← sub_eq_zero, ← eNorm_eq_zero]
  simpa using h1.symm

/-- `|σ_l(ζ)|² ≤ (1+δ)|ζ|² + (1+1/δ)ε²`, up to factors `(2π)²`. -/
theorem sq_sig_le {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (l : ℕ) (ζ : Pos d) :
    (2 * Real.pi * ‖sig i₀ ε (ql l) ζ‖) ^ 2 ≤
      (1 + δ) * (2 * Real.pi * ‖ζ‖) ^ 2 + (1 + 1 / δ) * (2 * Real.pi * ε) ^ 2 := by
  have h1 : ‖sig i₀ ε (ql l) ζ‖ ≤ ‖ζ‖ + ε := by
    have h2 := norm_sig_sub_le i₀ hε (ql_pos l).le (ql_le l) ζ
    have h3 := norm_add_le ζ (sig i₀ ε (ql l) ζ - ζ)
    rw [add_sub_cancel] at h3
    linarith
  have h4 : (2 * Real.pi * ‖sig i₀ ε (ql l) ζ‖) ^ 2 ≤ (2 * Real.pi * (‖ζ‖ + ε)) ^ 2 := by gcongr
  refine h4.trans ?_
  set a := 2 * Real.pi * ‖ζ‖
  set e := 2 * Real.pi * ε
  have h5 : (2 * Real.pi * (‖ζ‖ + ε)) ^ 2 = (a + e) ^ 2 := by simp only [a, e]; ring
  have h6 : 0 ≤ (δ * a - e) ^ 2 / δ := by positivity
  have h7 : (δ * a - e) ^ 2 / δ = δ * a ^ 2 - 2 * a * e + 1 / δ * e ^ 2 := by field_simp; ring
  rw [h5]
  nlinarith

/-- The energy of `P f`, if `W_l P = D_l W_l`. -/
theorem IsSpread.dirichlet_le (h : IsSpread i₀ Λ M W) {P : Loc.L2 d →L[ℂ] Loc.L2 d}
    {D : ℕ → Loc.L2 d →L[ℂ] Loc.L2 d} (hP : ∀ l f, W l (P f) = D l (W l f)) {δ : ℝ} (hδ : 0 < δ)
    (f : Loc.L2 d) :
    dirichlet (P f : Pos d → ℂ) ≤
      ENNReal.ofReal (1 + δ) * ∑' l, dirichlet (D l (W l f) : Pos d → ℂ) +
        ENNReal.ofReal ((1 + 1 / δ) * (2 * Real.pi * (1 / (Λ * M))) ^ 2) *
          ∑' l, ‖D l (W l f)‖ₑ ^ 2 := by
  have hε := h.eps_pos
  set ε : ℝ := 1 / (Λ * M)
  set c : ℝ := (1 + 1 / δ) * (2 * Real.pi * ε) ^ 2
  have hc0 : 0 ≤ c := by positivity
  set w : Pos d → ℝ≥0∞ := fun ζ => ENNReal.ofReal ((2 * Real.pi * ‖ζ‖) ^ 2) with hw
  have mw : Measurable w := by rw [hw]; fun_prop
  have ptw (l : ℕ) (ζ : Pos d) : w (sig i₀ ε (ql l) ζ) ≤
      ENNReal.ofReal (1 + δ) * w ζ + ENNReal.ofReal c := by
    rw [hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hc0]
    exact ENNReal.ofReal_le_ofReal (sq_sig_le hε hδ l ζ)
  rw [dirichlet_eq_fourier, ← h.lintegral (P f) mw, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun l => ?_
  set g := D l (W l f)
  rw [hP l f, dirichlet_eq_fourier]
  have m1 : Measurable fun ζ => ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2
  have n1 : ‖g‖ₑ ^ 2 = ∫⁻ ζ, ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2 := by
    rw [← lp_enorm_sq, ← ofReal_norm_sq, ← ofReal_norm_sq, Lp.norm_fourier_eq]
  have m3 : Measurable fun ζ => w ζ * ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2 := mw.mul m1
  change _ ≤ ENNReal.ofReal (1 + δ) * (∫⁻ ζ, w ζ * ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2) + _
  rw [n1, ← lintegral_const_mul _ m3, ← lintegral_const_mul _ m1,
    ← lintegral_add_left (m3.const_mul _)]
  refine lintegral_mono fun ζ => ?_
  calc w (sig i₀ ε (ql l) ζ) * ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2
      ≤ (ENNReal.ofReal (1 + δ) * w ζ + ENNReal.ofReal c) * ‖(𝓕 g : Loc.L2 d) ζ‖ₑ ^ 2 := by
        gcongr; exact ptw l ζ
    _ = _ := by rw [add_mul, mul_assoc]

/-! ## The digits -/

/-- The digits of an operator that commutes with the lattice commute with the lattice. -/
theorem commLatt_of_commStar {γ D : Loc.L2 d →L[ℂ] Loc.L2 d} (hγ : CommLatt Λ γ)
    (hD : ∀ C, CommStar C γ → CommStar C D) : CommLatt Λ D := fun a f => by
  let U : (Fin d → ℤ) → Loc.L2 d →L[ℂ] Loc.L2 d := fun a =>
    (Kinetic.shift (K := ℂ) (Loc.latt Λ a)).toLinearIsometry.toContinuousLinearMap
  have hU : star (U a) = U (-a) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext1 f
    refine ext_inner_right ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪f, Kinetic.shift (Loc.latt Λ a) g⟫_ℂ = ⟪Kinetic.shift (Loc.latt Λ (-a)) f, g⟫_ℂ
    rw [inner_shift_left, map_neg, neg_neg]
  have hc (a : Fin d → ℤ) : Commute (U a) γ := ContinuousLinearMap.ext fun f => (hγ a f).symm
  exact (congrArg (fun T : Loc.L2 d →L[ℂ] Loc.L2 d => T f)
    (hD (U a) ⟨hc a, by rw [hU]; exact hc (-a)⟩).1).symm

/-! ## The result -/

/-- **Rounding.**  For every `0 ≤ γ ≤ 1` that commutes with the lattice, every `δ > 0` and `M ≥ 1`
there is a projection `P` that commutes with the lattice, has the same density, and has at most the
energy `(1+δ) E(γ) + (1+1/δ) (2π/(ΛM))² m` per cell. -/
theorem exists_rounding (hd : 0 < d) (hΛ : 0 < Λ) {γ : Loc.L2 d →L[ℂ] Loc.L2 d} (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) (hc : CommLatt Λ γ) (b : HilbertBasis κ ℂ (Loc.L2 d)) {δ : ℝ} (hδ : 0 < δ)
    {M : ℕ} (hM : 0 < M) :
    ∃ P : Loc.L2 d →L[ℂ] Loc.L2 d, 0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧ CommLatt Λ P ∧
      (∀ E, MeasurableSet E → mu b P E = mu b (opSqrt γ) E) ∧
      muGrad b P (Geom.cell d (.periodic Λ)) ≤
        ENNReal.ofReal (1 + δ) * muGrad b (opSqrt γ) (Geom.cell d (.periodic Λ)) +
          ENNReal.ofReal ((1 + 1 / δ) * (2 * Real.pi * (1 / (Λ * M))) ^ 2) *
            mu b (opSqrt γ) (Geom.cell d (.periodic Λ)) := by
  obtain ⟨W, hW⟩ := exists_spread (⟨0, hd⟩ : Fin d) hΛ hM
  obtain ⟨D, D1, D2, D3, D4⟩ := exists_digits h0 h1
  set Q := Geom.cell d (.periodic Λ)
  have Dc (l : ℕ) : CommLatt Λ (D l) := commLatt_of_commStar hc fun C hC => D3 C hC l
  obtain ⟨P, P0, P1, PP, WP, Pn⟩ := exists_projection (fun l => (hW.coisometry l).apply_adjoint)
    hW.parseval D1 D2
  -- the sum over the digits
  have G (g : κ → Loc.L2 d) :
      ∑' l : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (l + 1) * ∑' k, ‖D l (g k)‖ₑ ^ 2 = ∑' k, ‖opSqrt γ (g k)‖ₑ ^ 2 := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun k => D4 (g k)
  have dens (E : Set (Pos d)) (hE : MeasurableSet E) :
      ∑' k, ∑' l, ‖D l (W l (Loc.cut E (b k)))‖ₑ ^ 2 = mu b (opSqrt γ) E := by
    rw [tsum_comm, mu, ← G]
    exact tsum_congr fun l => hW.density l (Dc l) b hE
  refine ⟨P, P0, P1, PP, fun a f => hW.ext fun l => ?_, fun E hE => ?_, ?_⟩
  · -- translations
    rw [WP, hW.shift, hW.shift, WP]
    exact fourierMul_comm_of_shift hΛ (Dc l) (measurable_wChar _ _ _ _)
      (fun x => (norm_wChar _ _ _ _ x).le) (wChar_periodic _ hΛ hM _ a) _
  · -- the density
    rw [← dens E hE]
    exact tsum_congr fun k => Pn _
  · -- the energy
    have e2 (l m : ℕ) : mu b (mom d m ∘L D l ∘L W l) Q = (2 : ℝ≥0∞)⁻¹ ^ (l + 1) *
        ∑' k, ‖D l (ContinuousLinearMap.adjoint (mom d m) (Loc.cut Q (b k)))‖ₑ ^ 2 := by
      have hY := (commLatt_mom Λ m).comp (Dc l)
      refine (hW.trace l hY b).trans ?_
      rw [mu_adjoint_cell hΛ hY, ContinuousLinearMap.adjoint_comp, (D2 l).adjoint_eq]
      rfl
    have e3 (m : ℕ) : ∑' k, ‖opSqrt γ (ContinuousLinearMap.adjoint (mom d m)
        (Loc.cut Q (b k)))‖ₑ ^ 2 = mu b (mom d m ∘L opSqrt γ) Q := by
      have hY := (commLatt_mom Λ m).comp (Y := opSqrt γ) fun a f => Loc.opSqrt_shift h0 (hc a) f
      rw [mu_adjoint_cell hΛ hY, ContinuousLinearMap.adjoint_comp,
        (IsSelfAdjoint.of_nonneg (opSqrt_nonneg γ)).adjoint_eq]
      rfl
    have e1 : ∑' l, muGrad b (D l ∘L W l) Q = muGrad b (opSqrt γ) Q := by
      simp_rw [muGrad_eq_iSup]
      rw [tsum_iSup_mono _ fun l => mu_mom_mono b (D l ∘L W l) Q]
      refine iSup_congr fun m => ?_
      simp_rw [e2]
      rw [G, e3]
    calc ∑' k, dirichlet (P (Loc.cut Q (b k)) : Pos d → ℂ)
        ≤ ∑' k, (ENNReal.ofReal (1 + δ) *
            ∑' l, dirichlet (D l (W l (Loc.cut Q (b k))) : Pos d → ℂ) +
          ENNReal.ofReal ((1 + 1 / δ) * (2 * Real.pi * (1 / (Λ * M))) ^ 2) *
            ∑' l, ‖D l (W l (Loc.cut Q (b k)))‖ₑ ^ 2) :=
          tsum_le_tsum fun k => hW.dirichlet_le WP hδ _
      _ = _ := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            dens Q (Loc.isTiling_geomCell hΛ).measurableSet, ← e1, tsum_comm]
          rfl

end NextOrder.PerDet

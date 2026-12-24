module

public import NextOrder.OneTheorem.Checks.Coordinates
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Kinetic.Sanity.Frank
public import Kinetic.Sanity.Infimum

/-!
# `T ≤ T_pure`: the one-particle density matrix of an antisymmetric function

Let `Ψ` be antisymmetric and normalised, and `(e_k)` an orthonormal basis of the functions of the
other positions.  The functions `g_{ik}(a) = ∫ conj(e_k(y)) Ψ(x_i = a, y) dy` have the following
properties:

* `pauli`: `∑_{ik} |⟨g_{ik}, h⟩|² ≤ ‖h‖²`.  For `c_i(y) = ∫ conj(h(a)) Ψ(x_i = a, y) da` the sum is
  `∑_i ‖c_i‖²`.  Let `F_i(x) = h(x_i) c_i(x without x_i)`.  Then `⟨F_i, Ψ⟩ = ‖c_i‖²`,
  `‖F_i‖² = ‖h‖² ‖c_i‖²`, and `⟨F_i, F_j⟩ ≤ 0` for `i ≠ j`, because `F_j(x) = -F_i(x')`, where `x'`
  is `x` with `x_i` and `x_j` exchanged (`exchange_nonneg`).  So
  `0 ≤ ‖ ‖h‖² Ψ - ∑ F_i ‖² ≤ ‖h‖⁴ - ‖h‖² ∑ ‖c_i‖²`.
* the density `∑ |g_{ik}|²` is that of `Ψ`, and `∑ ∫|∇g_{ik}|² = ∑_i ∫|∇_i Ψ|²` (`tsum_enorm_pin`,
  `isWeakGradient_pin`).

By `Kinetic.exists_admissible_of_scalar_bessel` the operator `∑ |g_{ik}⟩⟨g_{ik}|` is a mixed state.

Main result: `kineticE_le_pure`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet IsBessel IsWeakGradient)
open scoped ENNReal ContDiff ComplexConjugate

namespace NextOrder.OneTheorem

variable {d m : ℕ}

/-! ## The Pauli principle -/

/-- `c_i(y) = ∫ conj(h(a)) Ψ(x_i = a, y) da`. -/
noncomputable def contr (Ψ : (Fin (m + 1) → Pos d) → ℂ) (h : Pos d → ℂ) (i : Fin (m + 1)) :
    (Fin m → Pos d) → ℂ := pin volume (split Ψ i ∘ Prod.swap) h

/-- `F_i(x) = h(x_i) c_i(x without x_i)`. -/
noncomputable def back (Ψ : (Fin (m + 1) → Pos d) → ℂ) (h : Pos d → ℂ) (i : Fin (m + 1))
    (x : Fin (m + 1) → Pos d) : ℂ := h (x i) * contr Ψ h i (i.removeNth x)

section Pauli

variable {Ψ : (Fin (m + 1) → Pos d) → ℂ} {h : Pos d → ℂ}

theorem contr_apply (i : Fin (m + 1)) (y : Fin m → Pos d) :
    contr Ψ h i y = ∫ a, conj (h a) * Ψ (i.insertNth a y) := rfl

theorem memLp_contr (hΨ : MemLp Ψ 2 volume) (hh : MemLp h 2 volume) (i : Fin (m + 1)) :
    MemLp (contr Ψ h i) 2 volume := memLp_pin (memLp_swap (memLp_split hΨ i)) hh

theorem memLp_back (hΨ : MemLp Ψ 2 volume) (hh : MemLp h 2 volume) (i : Fin (m + 1)) :
    MemLp (back Ψ h i) 2 volume :=
  (memLp_tensor hh (memLp_contr hΨ hh i)).comp_measurePreserving (measurePreserving_cut i)

theorem split_back (i : Fin (m + 1)) (w : Pos d × (Fin m → Pos d)) :
    split (back Ψ h i) i w = h w.1 * contr Ψ h i w.2 := by
  rw [split, back, Fin.insertNth_apply_same, Fin.removeNth_insertNth]

/-- `∫ conj(h(x_i) c(x without x_i)) Ψ(x) dx = ∫ conj(c(y)) c_i(y) dy`. -/
theorem integral_tensor_mul (hΨ : MemLp Ψ 2 volume) (hh : MemLp h 2 volume)
    {c : (Fin m → Pos d) → ℂ} (hc : MemLp c 2 volume) (i : Fin (m + 1)) :
    ∫ x, conj (h (x i) * c (i.removeNth x)) * Ψ x = ∫ y, conj (c y) * contr Ψ h i y := by
  have h1 := integrable_conj_mul (memLp_tensor hh hc) (memLp_split hΨ i)
  rw [← integral_split _ i]
  have e : split (fun x => conj (h (x i) * c (i.removeNth x)) * Ψ x) i =
      fun w => conj (h w.1 * c w.2) * split Ψ i w := funext fun w => by
    simp only [split, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  rw [e, integral_prod_symm _ h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [contr_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [map_mul, split]
  ring

/-- `⟨F_i, Ψ⟩ = ‖c_i‖²`. -/
theorem integral_back_mul (hΨ : MemLp Ψ 2 volume) (hh : MemLp h 2 volume) (i : Fin (m + 1)) :
    ∫ x, conj (back Ψ h i x) * Ψ x = ((∫ y, ‖contr Ψ h i y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine (integral_tensor_mul hΨ hh (memLp_contr hΨ hh i) i).trans
    (integral_congr_ae (.of_forall fun y => ?_))
  beta_reduce
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖F_i‖² = ‖h‖² ‖c_i‖²`. -/
theorem integral_back_sq (i : Fin (m + 1)) :
    ∫ x, ‖back Ψ h i x‖ ^ 2 = (∫ a, ‖h a‖ ^ 2) * ∫ y, ‖contr Ψ h i y‖ ^ 2 := by
  rw [← integral_split _ i, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change ‖split (back Ψ h i) i w‖ ^ 2 = _
  rw [split_back, norm_mul, mul_pow]

/-- `F_j(x) = -F_i(x')`, where `x'` is `x` with `x_i` and `x_j` exchanged. -/
theorem back_swap (ha : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ᵐ x : Fin (m + 1) → Pos d,
      Ψ (fun k => x (π k)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ x) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∀ᵐ x, back Ψ h j x = -back Ψ h i (x ∘ Equiv.swap i j) := by
  have h1 : ∀ᵐ x : Fin (m + 1) → Pos d, Ψ (x ∘ Equiv.swap i j) = -Ψ x := by
    filter_upwards [ha (Equiv.swap i j)] with x hx
    rw [Equiv.Perm.sign_swap hij] at hx
    simpa [Function.comp_def] using hx
  -- the same for almost all positions `x_j = b`
  have h2 : ∀ᵐ y : Fin m → Pos d, ∀ᵐ b : Pos d,
      Ψ ((j.insertNth b y : Fin (m + 1) → Pos d) ∘ Equiv.swap i j) = -Ψ (j.insertNth b y) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap.quasiMeasurePreserving).ae
      ((measurePreserving_cut j).symm.quasiMeasurePreserving.ae h1))
  have h3 : ∀ᵐ x : Fin (m + 1) → Pos d, ∀ᵐ b : Pos d,
      Ψ ((j.insertNth b (j.removeNth x) : Fin (m + 1) → Pos d) ∘ Equiv.swap i j) =
        -Ψ (j.insertNth b (j.removeNth x)) :=
    (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_cut j).quasiMeasurePreserving).ae h2
  filter_upwards [h3] with x hx
  have e : ∀ b : Pos d, (i.insertNth b (i.removeNth (x ∘ Equiv.swap i j)) :
      Fin (m + 1) → Pos d) =
        (j.insertNth b (j.removeNth x) : Fin (m + 1) → Pos d) ∘ Equiv.swap i j := fun b => by
    rw [Fin.insertNth_removeNth, Fin.insertNth_removeNth, Function.update_comp_equiv,
      Equiv.symm_swap, Equiv.swap_apply_right]
  rw [back, back, contr_apply, contr_apply, Function.comp_apply, Equiv.swap_apply_left,
    ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hx] with b hb
  rw [e, hb, mul_neg, neg_neg]

/-- `Re ⟨F_i, F_j⟩ ≤ 0` for `i ≠ j`. -/
theorem integral_back_back_le (hΨ : MemLp Ψ 2 volume) (hh : MemLp h 2 volume)
    (ha : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ᵐ x : Fin (m + 1) → Pos d,
      Ψ (fun k => x (π k)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ x) {i j : Fin (m + 1)}
    (hij : i ≠ j) : (∫ x, conj (back Ψ h i x) * back Ψ h j x).re ≤ 0 := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := j'.pos; omega⟩
  set j := i.succAbove j' with hj
  rw [integral_congr_ae (g := fun x => -(conj (back Ψ h i x) *
    back Ψ h i (x ∘ Equiv.swap i j))) ((back_swap (h := h) ha hij).mono fun x hx => by
      simp only [hx, mul_neg]), integral_neg, Complex.neg_re, neg_nonpos]
  -- the coordinates `x_i`, `x_j`, and the others
  let p : Pos d × (Fin m → Pos d) → ℂ := split (contr Ψ h i) j'
  have hp : MemLp p 2 _ := memLp_split (memLp_contr hΨ hh i) j'
  let E : (Fin (m + 1 + 1) → Pos d) ≃ᵐ Pos d × (Pos d × (Fin m → Pos d)) :=
    (cut i).trans (MeasurableEquiv.prodCongr (.refl _) (cut j'))
  have hE : MeasurePreserving E :=
    ((MeasurePreserving.id volume).prod (measurePreserving_cut j')).comp (measurePreserving_cut i)
  have h1 := exchange_nonneg hh hp
  have h2 : ∫ x, conj (back Ψ h i x) * back Ψ h i (x ∘ Equiv.swap i j) =
      ∫ w : Pos d × (Pos d × (Fin m → Pos d)),
        conj (h w.1 * p w.2) * (h w.2.1 * p (w.1, w.2.2)) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (hE.integral_comp' _)
    have e1 : E x = (x i, x j, j'.removeNth (i.removeNth x)) := rfl
    beta_reduce
    rw [e1]
    have e2 : i.removeNth (x ∘ Equiv.swap i j) = Function.update (i.removeNth x) j' (x i) := by
      funext k
      rcases eq_or_ne k j' with rfl | hk
      · rw [Function.update_self, Fin.removeNth, Function.comp_apply, ← hj,
          Equiv.swap_apply_right]
      · rw [Function.update_of_ne hk, Fin.removeNth, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)
            (fun h => hk (Fin.succAbove_right_injective h))]
        rfl
    congr 1
    · rw [back]
      congr 2
      exact congrArg _ (Fin.insertNth_self_removeNth j' (i.removeNth x)).symm
    · rw [back, Function.comp_apply, Equiv.swap_apply_left, e2, ← Fin.insertNth_removeNth]
      rfl
  rw [h2]
  exact h1

/-- **The Pauli principle** for antisymmetric functions: `∑_i ‖c_i‖² ≤ ‖h‖²`. -/
theorem pauli (hΨ : MemLp Ψ 2 volume) (hn : ∫⁻ x, ‖Ψ x‖ₑ ^ 2 = 1)
    (ha : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ᵐ x : Fin (m + 1) → Pos d,
      Ψ (fun k => x (π k)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ x) (hh : MemLp h 2 volume) :
    ∑ i, ∫⁻ y, ‖contr Ψ h i y‖ₑ ^ 2 ≤ ∫⁻ a, ‖h a‖ₑ ^ 2 := by
  have hc := memLp_contr hΨ hh
  set t : ℝ := ∫ a, ‖h a‖ ^ 2
  have ht : 0 ≤ t := integral_nonneg fun x => sq_nonneg _
  have hs : ∀ i, 0 ≤ ∫ y, ‖contr Ψ h i y‖ ^ 2 := fun i => integral_nonneg fun x => sq_nonneg _
  have key : t * ∑ i, ∫ y, ‖contr Ψ h i y‖ ^ 2 ≤ t ^ 2 := by
    have nrm : ∀ {f : (Fin (m + 1) → Pos d) → ℂ} (hf : MemLp f 2 volume),
        ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := fun {f} hf => by
      have h1 := (enorm_toLp_sq hf).trans (lintegral_sq_eq hf)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun x => sq_nonneg _)).1 h1
    refine mul_sum_le_of_inner (ψ := hΨ.toLp Ψ) (f := fun i => (memLp_back hΨ hh i).toLp _)
      ?_ (fun i => ?_) (fun i => ?_) fun i j hij => ?_
    · have h1 := (enorm_toLp_sq hΨ).trans hn
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_eq_one] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · rw [inner_toLp, integral_back_mul hΨ hh]
    · rw [nrm, integral_back_sq]
    · rw [inner_toLp]; exact integral_back_back_le hΨ hh ha hij
  simp_rw [fun i => lintegral_sq_eq (hc i)]
  rw [lintegral_sq_eq hh, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hs i]
  rcases ht.eq_or_lt with h0 | h0
  · -- `h = 0`
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Finset.sum_nonpos fun i _ => ?_).trans ht
    have h1 := lintegral_pin_sq_le (memLp_swap (memLp_split hΨ i)) hh
    rw [lintegral_sq_eq hh] at h1
    change ∫⁻ y, ‖contr Ψ h i y‖ₑ ^ 2 ≤ ENNReal.ofReal t * _ at h1
    rw [← h0, ENNReal.ofReal_zero, zero_mul, lintegral_sq_eq (hc i)] at h1
    exact ENNReal.ofReal_eq_zero.1 (le_antisymm h1 zero_le)
  · refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (key.trans_eq (pow_two t)) h0)

end Pauli

/-! ## The weak gradient of a partial inner product -/

theorem memLp_ofReal {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsFiniteMeasureOnCompacts μ] {f : V → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : MemLp (fun x => (f x : ℂ)) 2 μ := by
  have h1 : HasCompactSupport fun x => (f x : ℂ) :=
    hc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  exact (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport h1

section Gradient

variable {Ψ : (Fin (m + 1) → Pos d) → ℂ}
  {G : Fin (m + 1) → Fin d → (Fin (m + 1) → Pos d) → ℂ}

/-- The weak derivative with respect to one position, for almost all values of the others. -/
theorem contr_fderiv (hG : IsWaveGradient Ψ G) (i : Fin (m + 1)) (j : Fin d) {φ : Pos d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ᵐ y, contr Ψ (fun a => (fderiv ℝ φ a (EuclideanSpace.single j 1) : ℂ)) i y =
      -contr (G i j) (fun a => (φ a : ℂ)) i y := by
  have h1 : MemLp (fun a => (fderiv ℝ φ a (EuclideanSpace.single j 1) : ℂ)) 2 volume :=
    memLp_ofReal ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have h2 : MemLp (fun a => (φ a : ℂ)) 2 volume := memLp_ofReal hφ.continuous hc
  have h3 := memLp_contr hG.memLp h1 i
  have h4 := memLp_contr (hG.memLp_grad i j) h2 i
  have h5 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure (Fin m → Pos d)))
    ((h3.add h4).locallyIntegrable one_le_two) fun χ hχ hχc => by
      have h6 : MemLp (fun y => (χ y : ℂ)) 2 volume := memLp_ofReal hχ.continuous hχc
      have h7 := integral_tensor_mul hG.memLp h1 h6 i
      have h8 := integral_tensor_mul (hG.memLp_grad i j) h2 h6 i
      have h9 := hG.integral_eq i j _ (contDiff_tensor hφ hχ i) (hasCompactSupport_tensor hc hχc i)
      simp only [fderiv_tensor hφ hχ, Complex.real_smul, Complex.ofReal_mul] at h9
      simp only [map_mul, Complex.conj_ofReal] at h7 h8
      have i1 := integrable_conj_mul h6 h3
      have i2 := integrable_conj_mul h6 h4
      simp only [Complex.conj_ofReal] at i1 i2
      simp only [Pi.add_apply, Complex.real_smul, mul_add]
      rw [integral_add i1 i2, ← h7, ← h8, h9, neg_add_cancel]
  filter_upwards [h5] with y hy
  exact eq_neg_of_add_eq_zero_left hy

/-- **The weak gradient of `a ↦ ∫ conj(e(y)) Ψ(x_i = a, y) dy`.** -/
theorem isWeakGradient_pin (hG : IsWaveGradient Ψ G) (i : Fin (m + 1)) {e : (Fin m → Pos d) → ℂ}
    (he : MemLp e 2 volume) :
    IsWeakGradient (pin volume (split Ψ i) e) fun j => pin volume (split (G i j) i) e := by
  refine ⟨memLp_pin (memLp_split hG.memLp i) he,
    fun j => memLp_pin (memLp_split (hG.memLp_grad i j) i) he, fun j φ hφ hc => ?_⟩
  have h1 : MemLp (fun a => (fderiv ℝ φ a (EuclideanSpace.single j 1) : ℂ)) 2 volume :=
    memLp_ofReal ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have h2 : MemLp (fun a => (φ a : ℂ)) 2 volume := memLp_ofReal hφ.continuous hc
  have h3 := integral_pin (memLp_split hG.memLp i) h1 he
  have h4 := integral_pin (memLp_split (hG.memLp_grad i j) i) h2 he
  simp only [Complex.conj_ofReal] at h3 h4
  simp only [Complex.real_smul]
  rw [h3, h4, ← integral_neg]
  refine integral_congr_ae ((contr_fderiv hG i j hφ hc).mono fun y hy => ?_)
  change conj (e y) * contr Ψ _ i y = -(conj (e y) * contr (G i j) _ i y)
  rw [hy, mul_neg]

end Gradient

/-! ## From a family of functions to a mixed state -/

/-- If `(g_j)` is a Bessel family with density `ρ`, then `T(ρ) ≤ ∑ ∫ |∇g_j|²`.  The density is given
by integrals over sets, and there is no condition on `ρ`. -/
theorem kineticInf_le_of_bessel {ι : Type*} [Countable ι]
    {g : ι → Lp ℂ 2 (volume : Measure (Pos d))} (hg : IsBessel g) {ρ : Pos d → ℝ}
    (hρ : ∀ A : Set (Pos d), MeasurableSet A →
      ∑' j, ∫⁻ x in A, ‖g j x‖ₑ ^ 2 = ∫⁻ x in A, ENNReal.ofReal (ρ x))
    (hm : ∑' j, ‖g j‖ₑ ^ 2 ≠ ⊤) :
    Kinetic.kineticInf 1 ρ ≤ ∑' j, dirichlet (g j : Pos d → ℂ) := by
  by_cases hk : ∑' j, dirichlet (g j : Pos d → ℂ) = ⊤
  · rw [hk]; exact le_top
  set σ : Pos d → ℝ := fun x => (∑' j, ‖g j x‖ₑ ^ 2).toReal with hσ
  have h1 : ∀ᵐ x, ∑' j, ‖g j x‖ₑ ^ 2 = ENNReal.ofReal (σ x) :=
    (Kinetic.ae_tsum_enorm_sq_lt_top hm).mono fun x hx => (ENNReal.ofReal_toReal hx.ne).symm
  have h2 : ∀ᵐ x, HasSum (fun j => ‖g j x‖ ^ 2) (σ x) :=
    h1.mono fun x hx => (Kinetic.tsum_enorm_sq_eq_ofReal_iff ENNReal.toReal_nonneg).1 hx
  have h3 := (Kinetic.isH1Density_of_columns h2 hm hk).1
  obtain ⟨γ, h4, h5⟩ := Kinetic.exists_admissible_of_scalar_bessel (q := 1) le_rfl hg h3
    (by simpa using h1)
  have h6 : Kinetic.Admissible γ ρ := ⟨h4.nonneg, h4.le_one, h4.traceClass, fun A hA => by
    rw [h4.density A hA, ← hρ A hA, ← lintegral_tsum fun j =>
      (Kinetic.aemeasurable_enorm_sq (g j)).restrict]
    exact lintegral_congr_ae (ae_restrict_of_ae (h1.mono fun x hx => hx.symm))⟩
  refine (Kinetic.kineticInf_le h6).trans_eq ?_
  rw [h5, Nat.cast_one, one_mul]

/-- **`T ≤ T_pure`.** -/
theorem kineticE_le_pure (d : ℕ) (ρ : Pos d → ℝ) : kineticE .whole ρ ≤ kineticPureE ρ := by
  refine le_iInf fun n => le_iInf₂ fun Ψ hP => le_iInf₂ fun G hG => ?_
  change Kinetic.kineticInf 1 ρ ≤ _
  cases n with
  | zero =>
    -- no particles
    refine (kineticInf_le_of_bessel (ι := Empty) (g := fun j => j.elim) (fun h => by simp)
      (fun A hA => ?_) (by simp)).trans (by simp)
    rw [← hP.density A hA]
    simp
  | succ m =>
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure (Fin m → Pos d)))
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    have : SecondCountableTopology (Lp ℂ 2 (volume : Measure (Fin m → Pos d))) :=
      Lp.SecondCountableTopology
    have hw : Countable w := Kinetic.countable_basis b
    have hb : ∀ k, MemLp (b k) 2 volume := fun k => Lp.memLp (b k)
    have hg : ∀ p : Fin (m + 1) × w, MemLp (pin volume (split Ψ p.1) (b p.2)) 2 volume := fun p =>
      memLp_pin (memLp_split hP.memLp p.1) (hb p.2)
    let g : Fin (m + 1) × w → Lp ℂ 2 (volume : Measure (Pos d)) := fun p => (hg p).toLp _
    -- the Pauli principle
    have h1 : IsBessel g := fun h => by
      have e : ∀ p : Fin (m + 1) × w, ‖inner ℂ (g p) h‖ₑ =
          ‖∫ a, conj (h a) * pin volume (split Ψ p.1) (b p.2) a‖ₑ := fun p => by
        rw [← inner_toLp (Lp.memLp h) (hg p), Lp.toLp_coeFn, ← inner_conj_symm, RCLike.eNorm_conj]
      simp_rw [e]
      rw [tsum_prod' (f := fun p : Fin (m + 1) × w =>
        ‖∫ a, conj (h a) * pin volume (split Ψ p.1) (b p.2) a‖ₑ ^ 2), tsum_fintype]
      simp_rw [fun i => tsum_enorm_inner_pin (memLp_split hP.memLp i) (Lp.memLp h) b]
      rw [Kinetic.lp_enorm_sq]
      exact pauli hP.memLp hP.normalized hP.antisymm (Lp.memLp h)
    -- sums of the squares, for `Ψ` and for the derivatives
    have h2 : ∀ {Φ : (Fin (m + 1) → Pos d) → ℂ}, MemLp Φ 2 volume → ∀ (i : Fin (m + 1))
        (A : Set (Pos d)), MeasurableSet A →
        ∑' k : w, ∫⁻ a in A, ‖pin volume (split Φ i) (b k) a‖ₑ ^ 2 =
          ∫⁻ x in {x : Fin (m + 1) → Pos d | x i ∈ A}, ‖Φ x‖ₑ ^ 2 := fun {Φ} hΦ i A hA => by
      have hs := memLp_split hΦ i
      have a1 : AEMeasurable (fun x => ‖Φ x‖ₑ ^ 2) := hΦ.aestronglyMeasurable.eNorm.pow_const 2
      have a2 : MeasurableSet {x : Fin (m + 1) → Pos d | x i ∈ A} := measurable_pi_apply i hA
      rw [← lintegral_tsum fun k =>
        ((memLp_pin hs (hb k)).aestronglyMeasurable.eNorm.pow_const 2).restrict,
        setLIntegral_congr_fun_ae hA ((tsum_enorm_pin hs b).mono fun x hx _ => hx),
        ← lintegral_indicator a2, ← lintegral_split _ i,
        ← lintegral_indicator hA]
      have a3 : split ({x : Fin (m + 1) → Pos d | x i ∈ A}.indicator fun x => ‖Φ x‖ₑ ^ 2) i =
          fun w : Pos d × (Fin m → Pos d) => (Prod.fst ⁻¹' A).indicator
            (fun w => ‖split Φ i w‖ₑ ^ 2) w := funext fun w => by
        by_cases hw : w.1 ∈ A
        · rw [split, indicator_of_mem (show w ∈ Prod.fst ⁻¹' A from hw), indicator_of_mem
            (by simpa using hw)]
          rfl
        · rw [split, indicator_of_notMem (show w ∉ Prod.fst ⁻¹' A from hw), indicator_of_notMem
            (by simpa using hw)]
      rw [a3, lintegral_prod _ ((hs.aestronglyMeasurable.eNorm.pow_const 2).indicator
        (measurable_fst hA))]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha]
        exact lintegral_congr fun y => (indicator_of_mem (s := Prod.fst ⁻¹' A)
          (a := (a, y)) ha fun w => ‖split Φ i w‖ₑ ^ 2).symm
      · rw [indicator_of_notMem ha]
        refine (lintegral_zero.symm.trans (lintegral_congr fun y => ?_))
        exact (indicator_of_notMem (show (a, y) ∉ Prod.fst ⁻¹' A from ha) _).symm
    have hae : ∀ p, (g p : Pos d → ℂ) =ᵐ[volume] pin volume (split Ψ p.1) (b p.2) := fun p =>
      (hg p).coeFn_toLp
    -- the density
    have h3 : ∀ A : Set (Pos d), MeasurableSet A →
        ∑' p, ∫⁻ x in A, ‖g p x‖ₑ ^ 2 = ∫⁻ x in A, ENNReal.ofReal (ρ x) := fun A hA => by
      rw [← hP.density A hA]
      simp_rw [fun p => lintegral_congr_ae (ae_restrict_of_ae (s := A) ((hae p).mono
        fun x hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx))]
      rw [tsum_prod' (f := fun p : Fin (m + 1) × w =>
        ∫⁻ x in A, ‖pin volume (split Ψ p.1) (b p.2) x‖ₑ ^ 2), tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => h2 hP.memLp i A hA
    have h4 : ∑' p, ‖g p‖ₑ ^ 2 ≠ ⊤ := by
      simp_rw [Kinetic.lp_enorm_sq]
      have a1 := h3 univ MeasurableSet.univ
      rw [Measure.restrict_univ, ← setLIntegral_univ (fun x => ENNReal.ofReal (ρ x)),
        ← hP.density univ MeasurableSet.univ] at a1
      rw [a1]
      simp only [mem_univ, ofPred_true, Measure.restrict_univ, hP.normalized]
      simp
    refine (kineticInf_le_of_bessel h1 h3 h4).trans_eq ?_
    -- the energy
    have h5 : ∀ p : Fin (m + 1) × w, dirichlet (g p : Pos d → ℂ) =
        ∑ j, ∫⁻ a, ‖pin volume (split (G p.1 j) p.1) (b p.2) a‖ₑ ^ 2 := fun p => by
      rw [Kinetic.dirichlet_congr (hae p),
        Kinetic.dirichlet_eq (isWeakGradient_pin hG p.1 (hb p.2))]
    simp_rw [h5]
    rw [tsum_prod' (f := fun p : Fin (m + 1) × w =>
      ∑ j, ∫⁻ a, ‖pin volume (split (G p.1 j) p.1) (b p.2) a‖ₑ ^ 2), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h2 (hG.memLp_grad i j) i univ MeasurableSet.univ
    simpa only [mem_univ, ofPred_true, Measure.restrict_univ] using this

end NextOrder.OneTheorem

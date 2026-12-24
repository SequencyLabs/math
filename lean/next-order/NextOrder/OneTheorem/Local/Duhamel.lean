module

public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B1
public import NextOrder.Assembly.Calculus
public import NextOrder.Profile.Functional
public import NextOrder.Op.Group

/-!
# Duhamel's formula for the coefficients (package B3, first part)

Setting: `LocalAt B K v₀ q ℓ k z u u' e φ`.  `W_i = cb(·-z)φ_i` is a vector of `L²(ℝ^d)`, `v` stands
for the localised point `pt k y χ`, `ψ(t) = e^{itK'/k}v`, `K' = m(kD) - u'`.  On the support of
`cb(·-z)` the potentials `u`, `u'` agree, so that by `prop_pt_weak`

    ⟨W_i, K'ψ(t)⟩ = e_i ⟨W_i, ψ(t)⟩ - ⟨φ_i, r(t)⟩,        r(t) = O(k^∞) in L², supported near z.

* `duhamel_dual`: hence `⟨W_i, ψ(t)⟩ = e^{ite_i/k}⟨W_i, v⟩ + O(|t| k^∞)` in `ℓ²(i)`, (B3.1).  The
  proof is the mean value inequality for the sum with arbitrary coefficients `a_i`.
* `Cmp T C F`: the same comparison for `F(e_i/k)` and `F(K'/k)` costs a factor `C`.  It holds for
  band-limited functions, uniformly under translations (`cmp_band`), and for the smoothed step
  function (`cmp_gSm`).
* `err_le`: `∑_i |F(e_i/k)⟨W_i, v⟩ - ⟨W_i, F(K'/k)v⟩|² = O(k^∞)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.B3

/-! ## 1. Finite sums -/

/-- The inequality of Cauchy and Schwarz for finite sums of complex numbers. -/
theorem norm_sum_mul_le (S : Finset ℕ) (a b : ℕ → ℂ) :
    ‖∑ i ∈ S, a i * b i‖ ≤ √(∑ i ∈ S, ‖a i‖ ^ 2) * √(∑ i ∈ S, ‖b i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- Duality in `ℓ²`: a bound for all sums `∑ a_i b_i` gives a bound for `∑ |b_i|²`. -/
theorem sum_sq_le_of_dual (S : Finset ℕ) {b : ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : ℕ → ℂ, ‖∑ i ∈ S, a i * b i‖ ≤ R * √(∑ i ∈ S, ‖a i‖ ^ 2)) :
    ∑ i ∈ S, ‖b i‖ ^ 2 ≤ R ^ 2 := by
  set s := ∑ i ∈ S, ‖b i‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => by positivity
  have h1 := h fun i => conj (b i)
  have h2 : ∑ i ∈ S, conj (b i) * b i = ((s : ℝ) : ℂ) := by
    rw [hs, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conj_mul']; push_cast; rfl
  simp only [RCLike.norm_conj] at h1
  rw [h2, Complex.norm_real, Real.norm_of_nonneg hs0, ← hs] at h1
  have h3 : √s * √s = s := Real.mul_self_sqrt hs0
  have h4 : √s ≤ R := by
    rcases (Real.sqrt_nonneg s).eq_or_lt with h5 | h5
    · rw [← h5]; exact hR
    · exact le_of_mul_le_mul_right (by rw [h3]; exact h1) h5
  calc s = √s ^ 2 := by rw [sq, h3]
    _ ≤ R ^ 2 := by gcongr

/-! ## 2. Duhamel's formula -/

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem hasDerivAt_inner_prop (A : E →L[ℂ] E) (w v : E) (s : ℝ) :
    HasDerivAt (fun s => ⟪w, prop A s v⟫_ℂ) ⟪w, I • A (prop A s v)⟫_ℂ s := by
  simpa using (hasDerivAt_const s w).inner ℂ (Op.hasDerivAt_prop_apply A v s)

/-- **Duhamel's formula in dual form.**  If `⟨W_i, Aψ(s)⟩ = λ_i⟨W_i, ψ(s)⟩ - ρ_i(s)`, `ψ(s) =
e^{isA}v`, and `∑|ρ_i(s)|² ≤ R²`, then `⟨W_i, ψ(t)⟩ = e^{itλ_i}⟨W_i, v⟩` up to an error of norm
`|t|R` in `ℓ²`. -/
theorem duhamel_dual (A : E →L[ℂ] E) (v : E) (W : ℕ → E) (lam : ℕ → ℝ) (S : Finset ℕ)
    (ρ : ℝ → ℕ → ℂ) {T R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ s, |s| ≤ T → ∀ i ∈ S,
      ⟪W i, A (prop A s v)⟫_ℂ = lam i * ⟪W i, prop A s v⟫_ℂ - ρ s i)
    (h2 : ∀ s, |s| ≤ T → ∑ i ∈ S, ‖ρ s i‖ ^ 2 ≤ R ^ 2) (a : ℕ → ℂ) {t : ℝ} (ht : |t| ≤ T) :
    ‖∑ i ∈ S, a i * (cexp (I * t * lam i) * ⟪W i, v⟫_ℂ - ⟪W i, prop A t v⟫_ℂ)‖ ≤
      |t| * (R * √(∑ i ∈ S, ‖a i‖ ^ 2)) := by
  set g : ℝ → ℂ := fun s => ∑ i ∈ S, a i * (cexp (I * (t - s : ℝ) * lam i) * ⟪W i, prop A s v⟫_ℂ)
    with hg
  set c : ℝ → ℕ → ℂ := fun s i => a i * (-I * cexp (I * (t - s : ℝ) * lam i)) with hc
  have hd : ∀ s, |s| ≤ T → HasDerivAt g (∑ i ∈ S, c s i * ρ s i) s := by
    intro s hs
    refine (HasDerivAt.fun_sum fun i hi => ?_)
    have e1 : HasDerivAt (fun s : ℝ => I * ((t - s : ℝ) : ℂ) * lam i) (-(I * lam i)) s := by
      have := ((((hasDerivAt_id' s).const_sub t).ofReal_comp).const_mul I).mul_const (lam i : ℂ)
      refine this.congr_deriv ?_
      push_cast; ring
    have e2 := hasDerivAt_inner_prop A (W i) v s
    refine ((e1.cexp.mul e2).const_mul (a i)).congr_deriv ?_
    rw [inner_smul_right, h1 s hs i hi, hc]
    ring
  have hb : ∀ s, |s| ≤ T → ‖∑ i ∈ S, c s i * ρ s i‖ ≤ R * √(∑ i ∈ S, ‖a i‖ ^ 2) := by
    intro s hs
    have e3 : ∀ i, ‖c s i‖ = ‖a i‖ := fun i => by
      have : I * ((t - s : ℝ) : ℂ) * lam i = (((t - s) * lam i : ℝ) : ℂ) * I := by push_cast; ring
      rw [hc]
      simp only
      rw [this, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_neg, norm_I, mul_one,
        mul_one]
    refine (norm_sum_mul_le S _ _).trans ?_
    simp_rw [e3]
    rw [mul_comm]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hR, h2 s hs⟩
  have hu : ∀ s ∈ uIcc 0 t, |s| ≤ T := fun s hs => by
    have := abs_sub_left_of_mem_uIcc hs
    simp only [sub_zero] at this
    exact this.trans ht
  have h3 := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun s hs => (hd s (hu s hs)).hasDerivWithinAt) (fun s hs => hb s (hu s hs)) left_mem_uIcc
    right_mem_uIcc
  have h4 : g 0 - g t = ∑ i ∈ S, a i *
      (cexp (I * t * lam i) * ⟪W i, v⟫_ℂ - ⟪W i, prop A t v⟫_ℂ) := by
    rw [hg]
    simp only [sub_zero, sub_self, Op.prop_zero, one_apply_eq_self, ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← h4, norm_sub_rev]
  refine h3.trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, mul_comm]

/-! ## 3. From the propagator to functions of the energy -/

/-- `Cmp T C F`: if `∑ b_i e^{itλ_i}` and `⟨u, e^{itA}v⟩` agree up to `|t|R` for `|t| ≤ T`, then `∑
b_i F(λ_i)` and `⟨u, F(A)v⟩` agree up to `CR`. -/
def Cmp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T C : ℝ)
    (F : ℝ → ℝ) : Prop :=
  ∀ A : E →L[ℂ] E, IsSelfAdjoint A → ∀ (S : Finset ℕ) (b : ℕ → ℂ) (lam : ℕ → ℝ) (u v : E) (R : ℝ),
    0 ≤ R → (∀ t, |t| ≤ T →
      ‖∑ i ∈ S, b i * cexp (I * t * lam i) - ⟪u, prop A t v⟫_ℂ‖ ≤ |t| * R) →
    ‖∑ i ∈ S, b i * F (lam i) - ⟪u, fcal F A v⟫_ℂ‖ ≤ C * R

/-- Translations of band-limited functions are band-limited. -/
theorem hatR_shift (Q : ℝ → ℝ) (c t : ℝ) :
    hatR (fun s => Q (s - c)) t = cexp (-(I * t * c)) * hatR Q t := by
  have h1 := integral_sub_right_eq_self
    (fun s : ℝ => cexp (-(I * t * c)) * ((Q s : ℂ) * cexp (-(I * t * s)))) (μ := volume) c
  rw [hatR, hatR, ← integral_const_mul, ← h1]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem band_shift {Q : ℝ → ℝ} (hQ : Band Q) (c : ℝ) : Band fun s => Q (s - c) where
  cont := hQ.cont.comp (continuous_id.sub continuous_const)
  moments n := by
    have h1 : Integrable fun s => 2 ^ (n - 1) * (|s| ^ n * |Q s| + |c| ^ n * |Q s|) := by
      have h0 := hQ.moments 0
      simp only [pow_zero, one_mul] at h0
      exact ((hQ.moments n).add (h0.const_mul _)).const_mul _
    have hc := hQ.cont
    refine (h1.comp_sub_right c).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← add_mul, ← mul_assoc]
    gcongr
    refine le_trans ?_ (add_pow_le (abs_nonneg _) (abs_nonneg _) n)
    gcongr
    calc |s| = |(s - c) + c| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  compact := by
    have : hatR (fun s => Q (s - c)) = fun t : ℝ => cexp (-(I * t * c)) * hatR Q t :=
      funext fun t => hatR_shift Q c t
    rw [this]
    exact hQ.compact.mul_left

theorem norm_hatR_shift (Q : ℝ → ℝ) (c t : ℝ) : ‖hatR (fun s => Q (s - c)) t‖ = ‖hatR Q t‖ := by
  have : -(I * (t : ℂ) * c) = ((-(t * c) : ℝ) : ℂ) * I := by push_cast; ring
  rw [hatR_shift, norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem integrable_hatR_mul {Q : ℝ → ℝ} (hQ : Band Q) {w : ℝ → ℂ} (hw : Continuous w) :
    Integrable fun t => hatR Q t * w t :=
  (hQ.continuous_hatR.mul hw).integrable_of_hasCompactSupport hQ.compact.mul_right

/-- Band-limited functions of the energy, uniformly under translations. -/
theorem cmp_band {Q : ℝ → ℝ} (hQ : Band Q) {T : ℝ} (hs : ∀ t, T ≤ |t| → hatR Q t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, Cmp E T C fun s => Q (s - c) := by
  refine ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖hatR Q t‖ * |t|, by positivity,
    fun c A hA S b lam u v R hR h => ?_⟩
  have hQc := band_shift hQ c
  set F : ℝ → ℝ := fun s => Q (s - c) with hF
  have hi : ∀ i, Integrable fun t : ℝ => hatR F t * (b i * cexp (I * t * lam i)) := fun i =>
    integrable_hatR_mul hQc (by fun_prop)
  have hj : Integrable fun t : ℝ => hatR F t * ⟪u, prop A t v⟫_ℂ :=
    integrable_hatR_mul hQc (continuous_const.inner (Op.continuous_prop_apply A v))
  have h1 : ∑ i ∈ S, b i * F (lam i) - ⟪u, fcal F A v⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, hatR F t * (∑ i ∈ S, b i * cexp (I * t * lam i) - ⟪u, prop A t v⟫_ℂ) := by
    simp_rw [mul_sub, Finset.mul_sum]
    rw [integral_sub (integrable_finsetSum S fun i _ => hi i) hj, mul_sub,
      Op.inner_fcal_band hQc hA, integral_finsetSum S fun i _ => hi i, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Op.band_inversion hQc (lam i), mul_left_comm, ← integral_const_mul]
    congr 2
    funext t; ring
  have h2 : Integrable fun t : ℝ => ‖hatR Q t‖ * |t| * R := by
    have h3 : Integrable fun t : ℝ => hatR Q t * (t : ℂ) := integrable_hatR_mul hQ (by fun_prop)
    simpa using h3.norm.mul_const R
  have h3 := norm_integral_le_of_norm_le h2 (f := fun t : ℝ => hatR F t *
    (∑ i ∈ S, b i * cexp (I * t * lam i) - ⟪u, prop A t v⟫_ℂ)) (.of_forall fun t => by
      rw [norm_mul, hF, norm_hatR_shift, mul_assoc]
      rcases le_total T |t| with h4 | h4
      · rw [hs t h4]; simp
      · gcongr; exact h t h4)
  rw [integral_mul_const] at h3
  rw [h1, norm_mul, mul_assoc]
  have h4 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp
  rw [h4]
  gcongr

/-- The smoothed step function.  The singularity `1/t` of the integral over the time is compensated
by the factor `|t|`. -/
theorem cmp_gSm {T : ℝ} {κ : ℝ → ℝ} (hκ : IsSmoother T κ) :
    ∃ C : ℝ, 0 ≤ C ∧ Cmp E T C (gSm κ) := by
  obtain ⟨C, hC, H⟩ := Op.norm_Lam_le hκ
  have hT := hκ.pos
  refine ⟨C * (T * 2), by positivity, fun A hA S b lam u v R hR h => ?_⟩
  set w₁ : ℕ → ℝ → ℂ := fun i s => b i * cexp (I * ((s * lam i : ℝ) : ℂ)) with hw₁
  set w₂ : ℝ → ℂ := fun s => ⟪u, prop A s v⟫_ℂ with hw₂
  have hi : ∀ i, Op.LamInt κ 1 (w₁ i) := fun i => by
    refine (Op.lamInt_of_hasDerivAt hκ one_pos
      (w' := fun s => cexp (I * ((s * lam i : ℝ) : ℂ)) * (I * lam i)) (fun s => ?_)
      (by fun_prop)).const_mul (b i)
    have := (((hasDerivAt_id' s).mul_const (lam i)).ofReal_comp.const_mul I).cexp
    simpa using this
  have hj : Op.LamInt κ 1 w₂ := by
    refine Op.lamInt_of_hasDerivAt hκ one_pos (w' := fun s => ⟪u, I • A (prop A s v)⟫_ℂ)
      (fun s => ?_) ?_
    · exact hasDerivAt_inner_prop A u v s
    · exact continuous_const.inner
        ((A.continuous.comp (Op.continuous_prop_apply A v)).const_smul I)
  have e1 : ∑ i ∈ S, b i * (gSm κ (lam i) : ℂ) - ⟪u, fcal (gSm κ) A v⟫_ℂ =
      Lam κ 1 fun s => ∑ i ∈ S, w₁ i s - w₂ s := by
    have e2 := Op.inner_fcal_gSm hκ one_pos hA u v
    simp only [inv_one, ofReal_one, one_smul] at e2
    rw [Op.Lam_sub (Op.LamInt.sum S fun i _ => hi i) hj, Op.Lam_sum S fun i _ => hi i, e2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw₁, Op.Lam_const_mul, Op.Lam_exp κ one_pos, div_one]
  have e3 : ∀ t : ℝ, |t| ≤ T → ‖∑ i ∈ S, w₁ i t - w₂ t‖ ≤ |t| * R := fun t ht => by
    refine le_of_eq_of_le ?_ (h t ht)
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw₁]
    simp only
    congr 2
    push_cast; ring
  have e4 := e3 0 (by simpa using hT.le)
  rw [abs_zero, zero_mul] at e4
  have e5 := H 1 one_pos (fun s => ∑ i ∈ S, w₁ i s - w₂ s) (fun _ => 2 * R)
    (integrableOn_const (by simp)) fun s hs => by
      rw [div_one] at hs
      have hs0 : 0 < s := hs.1
      refine (norm_sub_le _ _).trans ?_
      have e6 := e3 s (by rw [abs_of_pos hs0]; exact hs.2)
      have e7 := e3 (-s) (by rw [abs_neg, abs_of_pos hs0]; exact hs.2)
      rw [abs_neg] at e7
      rw [abs_of_pos hs0] at e6 e7
      linarith
  rw [e1]
  refine e5.trans ?_
  simp only [div_one, setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
  have e6 : ‖∑ i ∈ S, w₁ i 0 - w₂ 0‖ = 0 := le_antisymm e4 (norm_nonneg _)
  rw [e6]
  linarith

/-- Localisation is preserved by band-limited functions of `A`: if `‖P e^{itA}v‖ ≤ R` for `|t| ≤ T`,
then `‖P F(A)v‖ ≤ CR`. -/
theorem norm_comp_band {Q : ℝ → ℝ} (hQ : Band Q) {T : ℝ} (hs : ∀ t, T ≤ |t| → hatR Q t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (A P : E →L[ℂ] E), IsSelfAdjoint A → ∀ (v : E) (R : ℝ), 0 ≤ R →
      (∀ t, |t| ≤ T → ‖P (prop A t v)‖ ≤ R) → ‖P (fcal (fun s => Q (s - c)) A v)‖ ≤ C * R := by
  refine ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖hatR Q t‖, by positivity, fun c A P hA v R hR h => ?_⟩
  have hQc := band_shift hQ c
  set F : ℝ → ℝ := fun s => Q (s - c) with hF
  set g := P (fcal F A v) with hg
  have h1 : ⟪g, g⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, hatR F t * ⟪g, P (prop A t v)⟫_ℂ := by
    have h0 := Op.inner_fcal_band hQc hA (ContinuousLinearMap.adjoint P g) v
    simp only [ContinuousLinearMap.adjoint_inner_left P] at h0
    exact h0
  have h2 : Integrable fun t : ℝ => ‖hatR Q t‖ * (‖g‖ * R) :=
    (hQ.continuous_hatR.integrable_of_hasCompactSupport hQ.compact).norm.mul_const _
  have h3 := norm_integral_le_of_norm_le h2 (f := fun t : ℝ => hatR F t * ⟪g, P (prop A t v)⟫_ℂ)
    (.of_forall fun t => by
      rw [norm_mul, hF, norm_hatR_shift]
      rcases le_total T |t| with h4 | h4
      · rw [hs t h4]; simp
      · gcongr
        exact (norm_inner_le_norm _ _).trans (by gcongr; exact h t h4))
  rw [integral_mul_const] at h3
  have h4 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp
  have h5 : ‖g‖ * ‖g‖ ≤ (2 * Real.pi)⁻¹ * (∫ t, ‖hatR Q t‖) * R * ‖g‖ := by
    have h6 : ‖⟪g, g⟫_ℂ‖ = ‖g‖ * ‖g‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]; simp
    rw [← h6, h1, norm_mul, h4]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    ring
  rcases (norm_nonneg g).eq_or_lt with h7 | h7
  · rw [← h7]; positivity
  · exact le_of_mul_le_mul_right h5 h7

end Hilbert

end NextOrder.OneTheorem.Upper.B3

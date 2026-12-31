import Results.Wall.TwoPair.Bounds
import Results.Wall.TwoPair.Scalar

/-! Package A15: the second-order bound for the short pairs. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open TwoPairAux TwoKinAux

namespace TwoPairAux

/-- Two integrable functions that are ordered in the iterated sense have ordered integrals. -/
theorem integral_le_of_ae_ae {u v : E3 × E3 → ℝ} (hu : Integrable u) (hv : Integrable v)
    (h : ∀ᵐ x : E3, ∀ᵐ y : E3, u (x, y) ≤ v (x, y)) : ∫ z, u z ≤ ∫ z, v z := by
  rw [Measure.volume_eq_prod] at hu hv ⊢
  rw [integral_prod u hu, integral_prod v hv]
  refine integral_mono_ae hu.integral_prod_left hv.integral_prod_left ?_
  filter_upwards [h, hu.prod_right_ae, hv.prod_right_ae] with x a b c
  exact integral_mono_ae b c a

/-- The same for a two-sided bound. -/
theorem abs_integral_le_of_ae_ae {u v : E3 × E3 → ℝ} (hu : Integrable u) (hv : Integrable v)
    (h : ∀ᵐ x : E3, ∀ᵐ y : E3, |u (x, y)| ≤ v (x, y)) : |∫ z, u z| ≤ ∫ z, v z := by
  rw [abs_le, ← integral_neg]
  refine ⟨integral_le_of_ae_ae hv.neg hu ?_, integral_le_of_ae_ae hu hv ?_⟩
  · filter_upwards [h] with x hx
    filter_upwards [hx] with y hy
    exact (abs_le.1 hy).1
  · filter_upwards [h] with x hx
    filter_upwards [hx] with y hy
    exact (abs_le.1 hy).2

/-- There are no short pairs among fewer than two electrons. -/
theorem vshort_zero (σ : Smear) {n : ℕ} (hn : n < 2) (x : Pos n) : vshort σ x = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  have h : (i : ℕ) < j := (Finset.mem_filter.1 hj).2
  have := j.2
  omega

/-- The expectation of `𝕍°` as a complex integral. -/
theorem avg_vshort (σ : Smear) {n : ℕ} (Φ : H1State n) :
    avg (vshort σ) Φ.ψ
      = (∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Φ.ψ s x)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (fun x => (vshort σ x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Φ.ψ s x))
      = fun x => ((vshort σ x * ‖Φ.ψ s x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [RCLike.conj_mul]
    push_cast
    rfl
  rw [e, integral_complex_ofReal, Complex.ofReal_re]

/-- The estimate for `n + 2` electrons, with the constants of the modes named. -/
theorem two_pair_core {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital}
    (he : IsBasis T e) (σ : Smear) (f : Fin 2 → Fin q → E3 → ℂ)
    (hf : ∀ a i x, f a i x ≠ 0 → ‖x‖ < 4 * ρ) (hfi : ∀ a, Integrable (dens (f a)))
    {M I : ℝ} (M0 : 0 ≤ M) (Mf : ∀ a x, dens (f a) x ≤ M) (If : ∀ a, ∫ x, dens (f a) x ≤ I)
    {p : Fin m → E3} (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {w : Fin m → Fin k → ℝ}
    (hw : IsWeight w) (ea : ∀ a, ∀ᵐ x : E3, ∀ j i, (shiftOrb (p j) (e i)) x a
      = Coef p (f a) j i x) {N : ℕ} (Φ Φp Φm : H1State (N + 2)) {t : ℝ} (ht : |t| ≤ 1)
    (hΦp : Φp.toL2 = expOp t (siteOp T p w) (N + 2) Φ.toL2)
    (hΦm : Φm.toL2 = expOp (-t) (siteOp T p w) (N + 2) Φ.toL2) :
    |(∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φp.ψ s x) * Φm.ψ s x) : ℂ).re
        - avg (vshort σ) Φ.ψ|
      ≤ (1 + 3 * (25600 * q ^ 2 * (1 + 100 * q) * M) * (∫ x, σ.g0 x) * (1 + I)) * t ^ 2
        * (avg (vshort σ) Φ.ψ + ((N + 2 : ℕ) : ℝ) * Φ.normSq) := by
  set Ψ : Sec (N + 2) := Φ.toL2 with hΨ
  set K : ℝ := 25600 * q ^ 2 * (1 + 100 * q) * M with hK
  set G : ℝ := ∫ x, σ.g0 x with hG
  set c : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2) with hc
  have c0 : 0 < c := by positivity
  have K0 : 0 ≤ K := by positivity
  have ae0 : ∀ᵐ x : E3, x ≠ 0 := Measure.ae_ne volume 0
  have G0 : 0 ≤ G :=
    integral_nonneg_of_ae (ae0.mono fun x hx => g0_nonneg σ hx)
  have I0 : 0 ≤ I := (integral_nonneg fun x => dens_nonneg (f 0) x).trans (If 0)
  set n2 : ℝ := ((N : ℝ) + 2) * ‖Ψ‖ ^ 2 with hn2
  have n20 : 0 ≤ n2 := by positivity
  -- the fields of one electron
  have mv : ∀ a, MemLp (fun x => fld Ψ x a) 2 volume := fun a => (isFld_fld Ψ).memLp a
  set X : Fin 2 → ℝ := fun a => ∫ x, ‖fld Ψ x a‖ ^ 2 with hX
  have iv : ∀ a, Integrable (fun x => ‖fld Ψ x a‖ ^ 2) := fun a =>
    (memLp_two_iff_integrable_sq_norm (mv a).aestronglyMeasurable).1 (mv a)
  have sumX : ∑ a, X a = n2 := by
    have h := integral_fld_sq Ψ (χ := fun _ => (1 : ℝ)) measurable_const (C := 1)
      (fun _ => by simp)
    simp only [one_mul] at h
    rw [hX, h]
    have h1 := avg_one Ψ
    have e1 : avg (fun x : Pos (N + 2) => ∑ _i : Fin (N + 2), (1 : ℝ)) (wf Ψ)
        = ((N : ℝ) + 2) * avg (fun _ => (1 : ℝ)) (wf Ψ) := by
      simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, one_mul, Finset.mul_sum, integral_const_mul]
      push_cast
      rfl
    rw [e1, h1]
  have socc : ∑ j, occ e p j Ψ ≤ n2 := by
    have h := sum_modes_le he hp Ψ
    refine h.trans_eq ?_
    rw [hn2]
    push_cast
    ring
  -- the majorant
  set Z : Fin 2 → Fin 2 → E3 × E3 → ℝ := fun a b z =>
    K * (‖fld Ψ z.1 a‖ ^ 2 + ‖fld Ψ z.2 b‖ ^ 2
      + ∑ j, occ e p j Ψ * dens (f a) (z.1 - p j)) with hZ
  have iZ : ∀ a b, Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * Z a b z) ∧
      ∫ z : E3 × E3, σ.g0 (z.1 - z.2) * Z a b z ≤ K * G * (X a + X b + n2 * I) := by
    intro a b
    have h1 := integrable_g0_fst σ (iv a)
    have h2 := integrable_g0_snd σ (iv b)
    have h3 := fun j => integrable_g0_fst σ (f := fun x => dens (f a) (x - p j))
      ((hfi a).comp_sub_right (p j))
    have h4 : Integrable (fun z : E3 × E3 => ∑ j, occ e p j Ψ
        * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))) :=
      integrable_finsetSum _ fun j _ => (h3 j).1.const_mul _
    have split : (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * Z a b z)
        = fun z => K * (σ.g0 (z.1 - z.2) * ‖fld Ψ z.1 a‖ ^ 2
          + σ.g0 (z.1 - z.2) * ‖fld Ψ z.2 b‖ ^ 2
          + ∑ j, occ e p j Ψ * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))) := by
      funext z
      have s : ∑ j, occ e p j Ψ * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))
          = σ.g0 (z.1 - z.2) * ∑ j, occ e p j Ψ * dens (f a) (z.1 - p j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [s]
      simp only [hZ]
      ring
    rw [split]
    have h12 : Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * ‖fld Ψ z.1 a‖ ^ 2
        + σ.g0 (z.1 - z.2) * ‖fld Ψ z.2 b‖ ^ 2) := h1.1.add h2.1
    have h124 : Integrable (fun z : E3 × E3 => σ.g0 (z.1 - z.2) * ‖fld Ψ z.1 a‖ ^ 2
        + σ.g0 (z.1 - z.2) * ‖fld Ψ z.2 b‖ ^ 2
        + ∑ j, occ e p j Ψ * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))) := h12.add h4
    refine ⟨h124.const_mul K, ?_⟩
    rw [integral_const_mul, integral_add h12 h4, integral_add h1.1 h2.1,
      integral_finsetSum _ fun j _ => (h3 j).1.const_mul _, h1.2, h2.2, mul_assoc K G]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have each : ∀ j, ∫ z : E3 × E3, occ e p j Ψ * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))
        ≤ occ e p j Ψ * (G * I) := by
      intro j
      rw [integral_const_mul, (h3 j).2, ← hG,
        integral_sub_right_eq_self (dens (f a)) (p j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (If a) G0) (occ_nonneg _ _)
    have s : ∑ j, ∫ z : E3 × E3, occ e p j Ψ * (σ.g0 (z.1 - z.2) * dens (f a) (z.1 - p j))
        ≤ n2 * (G * I) := by
      refine (Finset.sum_le_sum fun j _ => each j).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right socc (mul_nonneg G0 I0)
    refine (add_le_add le_rfl s).trans_eq ?_
    simp only [← hG, hX]
    ring
  -- the pair integrals
  set P0 : Fin 2 → Fin 2 → E3 × E3 → ℝ := fun a b z =>
    ((σ.g0 (z.1 - z.2) : ℂ) * fr Φ Φ a b z).re with hP0
  set P1 : Fin 2 → Fin 2 → E3 × E3 → ℝ := fun a b z =>
    ((σ.g0 (z.1 - z.2) : ℂ) * fr Φp Φm a b z).re with hP1
  have s0 := pairI_split σ Φ Φ
  have s1 := pairI_split σ Φp Φm
  have i0 : ∀ a b, Integrable (P0 a b) := fun a b => (s0.1 a b).re
  have i1 : ∀ a b, Integrable (P1 a b) := fun a b => (s1.1 a b).re
  have r0 : (pairI σ Φ Φ 0 1).re = ∑ a, ∑ b, ∫ z, P0 a b z := by
    rw [s0.2, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => (integral_re (s0.1 a b)).symm
  have r1 : (pairI σ Φp Φm 0 1).re = ∑ a, ∑ b, ∫ z, P1 a b z := by
    rw [s1.2, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => (integral_re (s1.1 a b)).symm
  -- the pointwise bound
  have point : ∀ a b, ∀ᵐ x : E3, ∀ᵐ y : E3, 0 ≤ P0 a b (x, y) ∧
      |P1 a b (x, y) - P0 a b (x, y)|
        ≤ t ^ 2 / 2 * P0 a b (x, y) + 3 / 2 * t ^ 2 / c * (σ.g0 (x - y) * Z a b (x, y)) := by
    intro a b
    filter_upwards [two_fld_rot he hp hw t Ψ a b (f a) (f b) (ea a) (ea b),
      two_fld_rot he hp hw (-t) Ψ a b (f a) (f b) (ea a) (ea b),
      inner_two_fld Φp Φm a b, inner_two_fld Φ Φ a b] with x h1 h2 h3 h4
    filter_upwards [h1, h2, h3, h4, Measure.ae_ne volume x] with y a1 a2 a3 a4 ne
    have g00 : 0 ≤ σ.g0 (x - y) := g0_nonneg σ (sub_ne_zero.2 (Ne.symm ne))
    set W : Sec N := fld (fld Ψ x a) y b with hW
    set D := corr T e p w (f a) (f b) t x y Ψ (fld Ψ x a) (fld Ψ y b) with hD
    set D' := corr T e p w (f a) (f b) (-t) x y Ψ (fld Ψ x a) (fld Ψ y b) with hD'
    obtain ⟨b1, b2, b3⟩ := corr_le he hp hw (hf a) (hf b) M0 (Mf a) (Mf b) ht x y Ψ
      (fld Ψ x a) (fld Ψ y b)
    rw [← hD] at b1 b3
    rw [← hD'] at b2 b3
    have eZ : 25600 * q ^ 2 * (1 + 100 * q) * M * (‖fld Ψ x a‖ ^ 2 + ‖fld Ψ y b‖ ^ 2
        + ∑ j, occ e p j Ψ * dens (f a) (x - p j)) = Z a b (x, y) := by
      simp only [hZ, hK]
    rw [eZ] at b1 b2 b3
    have Z0 : 0 ≤ Z a b (x, y) := mul_nonneg K0
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun j _ => mul_nonneg (occ_nonneg _ _) (dens_nonneg _ _)))
    have E0 : (c : ℂ) * fr Φ Φ a b (x, y) = ⟪W, W⟫_ℂ := a4.symm
    have E1 : (c : ℂ) * fr Φp Φm a b (x, y) = ⟪W + D, W + D'⟫_ℂ := by
      rw [← a3, hΦp, hΦm, a1, a2]
      exact inner_exp (siteOp_sa T p w N) t _ _
    have R0 : c * (fr Φ Φ a b (x, y)).re = ‖W‖ ^ 2 := by
      have h := congrArg Complex.re E0
      rw [Complex.re_ofReal_mul] at h
      rw [h]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) W).symm
    have R1 : c * (fr Φp Φm a b (x, y)).re = (⟪W + D, W + D'⟫_ℂ).re := by
      have h := congrArg Complex.re E1
      rwa [Complex.re_ofReal_mul] at h
    have zero : t ^ 2 = 0 → D + D' = 0 := by
      intro h
      have t4 : t ^ 4 = 0 := by
        have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        rw [this, h, zero_mul]
      rw [t4, zero_mul] at b3
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm b3 (sq_nonneg _)))
    have cr := cross_le W D D' (sq_nonneg t) zero
    have q1 : ‖D + D'‖ ^ 2 / t ^ 2 ≤ t ^ 2 * Z a b (x, y) := by
      rcases eq_or_ne t 0 with t0 | t0
      · have z : t ^ 2 = 0 := by rw [t0]; ring
        rw [z]
        simp
      · rw [div_le_iff₀ (by positivity)]
        exact b3.trans_eq (by ring)
    have key : |(⟪W + D, W + D'⟫_ℂ).re - ‖W‖ ^ 2|
        ≤ t ^ 2 / 2 * ‖W‖ ^ 2 + 3 / 2 * t ^ 2 * Z a b (x, y) := by
      refine cr.trans ?_
      linarith
    rw [← R0, ← R1, ← mul_sub, abs_mul, abs_of_pos c0] at key
    have key' : |(fr Φp Φm a b (x, y)).re - (fr Φ Φ a b (x, y)).re|
        ≤ t ^ 2 / 2 * (fr Φ Φ a b (x, y)).re + 3 / 2 * t ^ 2 / c * Z a b (x, y) := by
      refine le_of_mul_le_mul_left (key.trans_eq ?_) c0
      field_simp
    have F0 : 0 ≤ (fr Φ Φ a b (x, y)).re :=
      nonneg_of_mul_nonneg_right (le_of_le_of_eq (sq_nonneg ‖W‖) R0.symm) c0
    simp only [hP0, hP1, Complex.re_ofReal_mul]
    refine ⟨mul_nonneg g00 F0, ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg g00]
    exact (mul_le_mul_of_nonneg_left key' g00).trans_eq (by ring)
  have Pnn : ∀ a b, 0 ≤ ∫ z, P0 a b z := by
    intro a b
    have h := integral_le_of_ae_ae (u := fun _ => 0) (v := P0 a b) (integrable_zero _ _ _)
      (i0 a b) ((point a b).mono fun x hx => hx.mono fun y hy => hy.1)
    simpa using h
  have each : ∀ a b, |(∫ z, P1 a b z) - ∫ z, P0 a b z|
      ≤ t ^ 2 / 2 * (∫ z, P0 a b z)
        + 3 / 2 * t ^ 2 / c * (K * G * (X a + X b + n2 * I)) := by
    intro a b
    have iv1 : Integrable (fun z => t ^ 2 / 2 * P0 a b z) := (i0 a b).const_mul _
    have iv2 : Integrable (fun z : E3 × E3 => 3 / 2 * t ^ 2 / c
        * (σ.g0 (z.1 - z.2) * Z a b z)) := (iZ a b).1.const_mul _
    have id1 : Integrable (fun z => P1 a b z - P0 a b z) := (i1 a b).sub (i0 a b)
    have iv12 : Integrable (fun z : E3 × E3 => t ^ 2 / 2 * P0 a b z
        + 3 / 2 * t ^ 2 / c * (σ.g0 (z.1 - z.2) * Z a b z)) := iv1.add iv2
    have h := abs_integral_le_of_ae_ae id1 iv12
      ((point a b).mono fun x hx => hx.mono fun y hy => hy.2)
    rw [integral_sub (i1 a b) (i0 a b), integral_add iv1 iv2, integral_const_mul,
      integral_const_mul] at h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (iZ a b).2 (by positivity)))
  have total : |(pairI σ Φp Φm 0 1).re - (pairI σ Φ Φ 0 1).re|
      ≤ t ^ 2 / 2 * (pairI σ Φ Φ 0 1).re
        + 3 / 2 * t ^ 2 / c * (K * G * (4 * (1 + I) * n2)) := by
    rw [r0, r1]
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => each a b)).trans ?_)
    have s : (∑ a : Fin 2, ∑ b : Fin 2, (X a + X b + n2 * I)) = 4 * (1 + I) * n2 := by
      simp only [Fin.sum_univ_two] at sumX ⊢
      linear_combination 4 * sumX
    refine le_of_eq ?_
    rw [← s]
    simp only [Fin.sum_univ_two]
    ring
  have P00 : 0 ≤ (pairI σ Φ Φ 0 1).re := by
    rw [r0]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Pnn a b
  -- assembly
  have av : avg (vshort σ) Φ.ψ = c / 2 * (pairI σ Φ Φ 0 1).re := by
    rw [avg_vshort, vshort_eq, Complex.re_ofReal_mul, hc]
    ring
  have vp : (∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φp.ψ s x) * Φm.ψ s x) : ℂ).re
      = c / 2 * (pairI σ Φp Φm 0 1).re := by
    rw [vshort_eq, Complex.re_ofReal_mul, hc]
    ring
  have nΦ : ((N + 2 : ℕ) : ℝ) * Φ.normSq = n2 := by
    rw [hn2, hΨ, H1State.norm_toL2_sq, Nat.cast_add, Nat.cast_two]
  have A0 : 0 ≤ avg (vshort σ) Φ.ψ := by
    rw [av]
    exact mul_nonneg (by positivity) P00
  rw [vp, nΦ]
  have h : |c / 2 * (pairI σ Φp Φm 0 1).re - avg (vshort σ) Φ.ψ|
      ≤ t ^ 2 / 2 * avg (vshort σ) Φ.ψ + 3 * t ^ 2 * (K * G * (1 + I) * n2) := by
    rw [av, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
    refine (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq ?_
    field_simp
    ring
  refine h.trans ?_
  have t2 := sq_nonneg t
  have KG : 0 ≤ K * G * (1 + I) := mul_nonneg (mul_nonneg K0 G0) (by linarith)
  nlinarith [mul_nonneg t2 A0, mul_nonneg t2 n20, mul_nonneg KG (mul_nonneg t2 A0)]

end TwoPairAux

/-- The short pairs change in second order only. -/
theorem two_pair {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) (σ : Smear) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (p : Fin m → E3), (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) →
      ∀ w : Fin m → Fin k → ℝ, IsWeight w → ∀ (n : ℕ) (Φ Φp Φm : H1State n) (t : ℝ), |t| ≤ 1 →
        Φp.toL2 = expOp t (siteOp T p w) n Φ.toL2 → Φm.toL2 = expOp (-t) (siteOp T p w) n Φ.toL2 →
          |(∑ s, ∫ x, (vshort σ x : ℂ) * (starRingEnd ℂ (Φp.ψ s x) * Φm.ψ s x) : ℂ).re
              - avg (vshort σ) Φ.ψ| ≤ C * t ^ 2 * (avg (vshort σ) Φ.ψ + n * Φ.normSq) := by
  obtain ⟨q, e, he⟩ := exists_basis T
  choose e' h1 h2 h3 h4 using he.smooth
  set f : Fin 2 → Fin q → E3 → ℂ := fun a i x => e' i x a with hfd
  have fc : ∀ a i, Continuous (f a i) := fun a i =>
    (EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp (h1 i).continuous
  have fk : ∀ a i, HasCompactSupport (f a i) := fun a i =>
    (h2 i).comp_left (g := fun v : EuclideanSpace ℂ (Fin 2) => v a) rfl
  have fs : ∀ a i x, f a i x ≠ 0 → ‖x‖ < 4 * ρ := by
    intro a i x hx
    have h : x ∈ tsupport (e' i) := subset_tsupport _ fun c => hx (by
      simp only [hfd, c, PiLp.zero_apply])
    have := h3 i h
    rwa [win, Metric.mem_ball, dist_zero_right] at this
  have dc : ∀ a, Continuous (dens (f a)) := fun a =>
    continuous_finsetSum _ fun i _ => (fc a i).norm.pow 2
  have dk : ∀ a i, HasCompactSupport (fun x => ‖f a i x‖ ^ 2) := fun a i =>
    (fk a i).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have di : ∀ a, Integrable (dens (f a)) := fun a =>
    integrable_finsetSum _ fun i _ =>
      ((fc a i).norm.pow 2).integrable_of_hasCompactSupport (dk a i)
  have db : ∀ a, ∃ M : ℝ, ∀ x, dens (f a) x ≤ M := by
    intro a
    have hk : HasCompactSupport (dens (f a)) := by
      have : ∀ s : Finset (Fin q), HasCompactSupport (fun x => ∑ i ∈ s, ‖f a i x‖ ^ 2) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact HasCompactSupport.zero
        | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (dk a i).add ih
      exact this Finset.univ
    obtain ⟨M, hM⟩ := (dc a).bounded_above_of_compact_support hk
    exact ⟨M, fun x => (le_abs_self _).trans (hM x)⟩
  choose Mb hMb using db
  have Mb0 : ∀ a, 0 ≤ Mb a := fun a => (dens_nonneg _ 0).trans (hMb a 0)
  set M : ℝ := ∑ a, Mb a with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun a _ => Mb0 a
  have Mf : ∀ a x, dens (f a) x ≤ M := fun a x =>
    (hMb a x).trans (Finset.single_le_sum (fun a _ => Mb0 a) (Finset.mem_univ a))
  set I : ℝ := ∑ a, ∫ x, dens (f a) x with hI
  have d0 : ∀ a, 0 ≤ ∫ x, dens (f a) x := fun a => integral_nonneg fun x => dens_nonneg _ _
  have I0 : 0 ≤ I := Finset.sum_nonneg fun a _ => d0 a
  have If : ∀ a, ∫ x, dens (f a) x ≤ I := fun a =>
    Finset.single_le_sum (fun a _ => d0 a) (Finset.mem_univ a)
  have G0 : 0 ≤ ∫ x, σ.g0 x :=
    integral_nonneg_of_ae ((Measure.ae_ne volume (0 : E3)).mono fun x hx => g0_nonneg σ hx)
  set C : ℝ := 1 + 3 * (25600 * q ^ 2 * (1 + 100 * q) * M) * (∫ x, σ.g0 x) * (1 + I) with hC
  have C0 : 0 ≤ C := by
    have : 0 ≤ 3 * (25600 * (q : ℝ) ^ 2 * (1 + 100 * q) * M) * (∫ x, σ.g0 x) * (1 + I) :=
      mul_nonneg (mul_nonneg (by positivity) G0) (by linarith)
    linarith
  refine ⟨C, C0, ?_⟩
  intro m p hp w hw n Φ Φp Φm t ht hΦp hΦm
  rcases lt_or_ge n 2 with hn | hn
  · have v0 : ∀ x : Pos n, vshort σ x = 0 := vshort_zero σ hn
    have a0 : avg (vshort σ) Φ.ψ = 0 := by
      simp only [avg, v0, zero_mul, integral_zero, Finset.sum_const_zero]
    have n0 : 0 ≤ Φ.normSq :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
    simp only [v0, Complex.ofReal_zero, zero_mul, integral_zero, Finset.sum_const_zero,
      Complex.zero_re, a0, sub_zero, abs_zero, zero_add]
    exact mul_nonneg (mul_nonneg C0 (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) n0)
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    have ea : ∀ a, ∀ᵐ x : E3, ∀ j i, (shiftOrb (p j) (e i)) x a = Coef p (f a) j i x := by
      intro a
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
      filter_upwards [shiftOrb_ae (p j) (e i),
        (measurePreserving_sub_right volume (p j)).quasiMeasurePreserving.ae_eq_comp (h4 i)]
        with x a1 a2
      rw [a1]
      exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v a) a2
    exact two_pair_core he σ f fs di M0 Mf If hp hw ea Φ Φp Φm ht hΦp hΦm

end Results.Wall

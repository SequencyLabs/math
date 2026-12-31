import Results.Wall.Insertion
import Results.Wall.SliceEnergy
import Results.Wall.LocalBounds.Hardy
import Results.Wall.LocalBounds.Comm

/-! The localized energy inequality for an almost-ground state. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.LocalBounds

variable {n : ℕ}

/-- The density weighted by `χ²`: `⟨Σ_i χ(x_i)²⟩`. -/
def wmass (φ : H1State (n + 1)) (z : E3) : ℝ := avg (fun x => ∑ i, wgt z (x i) ^ 2) φ.ψ

/-- The kinetic energy weighted by `χ²`. -/
def grad0 (φ : H1State (n + 1)) (z : E3) : ℝ :=
  ((n : ℝ) + 1) * ∑ s, ∑ a, ∫ x : Pos (n + 1), wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2

/-- The indicator of the close pairs in the ball `D`. -/
def closeInd (P : Par) (x y : E3) : ℝ :=
  {u : E3 × E3 | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧ ‖u.1 - u.2‖ ≤ P.σ.η / 2}.indicator
    (fun _ => (1 : ℝ)) (x, y)

/-- The number of close pairs weighted by `χ²`. -/
def pairs (P : Par) (φ : H1State (n + 1)) (z : E3) : ℝ :=
  ((n : ℝ) + 1) * avg (fun x => wgt z (x 0) ^ 2 * ∑ j : Fin n, closeInd P (x 0) (x j.succ)) φ.ψ

/-- The set of close pairs is measurable. -/
theorem measurable_closeInd (P : Par) : Measurable (Function.uncurry (closeInd P)) := by
  refine measurable_const.indicator ?_
  refine (measurableSet_lt measurable_fst.norm measurable_const).inter
    ((measurableSet_lt measurable_snd.norm measurable_const).inter
      (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const))

/-- The indicator is between zero and one. -/
theorem closeInd_bounds (P : Par) (x y : E3) : 0 ≤ closeInd P x y ∧ closeInd P x y ≤ 1 :=
  ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩

attribute [irreducible] closeInd

/-- The squared weight is measurable and bounded by one. -/
theorem wgt_sq_meas (z : E3) : Measurable (fun x => wgt z x ^ 2) ∧ ∀ x, |wgt z x ^ 2| ≤ 1 :=
  ⟨(wgt_contDiff z).continuous.measurable.pow_const 2, fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (wgt_pos z x).le (wgt_le_one z x)⟩

/-- The mass is `n + 1` times the mass of the first electron. -/
theorem mass_eq (φ : H1State (n + 1)) (z : E3) :
    wmass φ z = ((n : ℝ) + 1) * ∑ s, ∫ x : Pos (n + 1), wgt z (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2 :=
  avg_one_body φ (f := fun x => wgt z x ^ 2) (wgt_sq_meas z).1 (wgt_sq_meas z).2

/-- The average of the state and of its class in `L²` agree. -/
theorem avg_wf_toL2 {m : ℕ} (φ : H1State m) (F : Pos m → ℝ) :
    avg F (wf φ.toL2) = avg F φ.ψ := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  refine (φ.coeFn_toL2 s).mono fun x hx => ?_
  simp only [wf, hx]

/-- The mass through the field. -/
theorem mass_fld (φ : H1State (n + 1)) (z : E3) :
    ∑ σ, ∫ x, wgt z x ^ 2 * ‖fld φ.toL2 x σ‖ ^ 2 = wmass φ z := by
  rw [integral_fld_sq φ.toL2 (wgt_sq_meas z).1 (wgt_sq_meas z).2, avg_wf_toL2, wmass]

/-- The mass is not negative. -/
theorem mass_nonneg (φ : H1State (n + 1)) (z : E3) : 0 ≤ wmass φ z :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- The scalar product of `(Σχ²)φ` with `φ` is the mass, and `(Σχ²)φ` has norm at most `n + 1`. -/
theorem test_vector (φ Φ' : H1State (n + 1)) (hφ : φ.normSq = 1) (z : E3)
    (h : ∀ s x, Φ'.ψ s x = ((∑ i, wgt z (x i) ^ 2 : ℝ) : ℂ) * φ.ψ s x) :
    (inner ℂ Φ'.toL2 φ.toL2 : ℂ) = (wmass φ z : ℂ) ∧ ‖Φ'.toL2‖ ≤ (n : ℝ) + 1 := by
  constructor
  · have e : (inner ℂ Φ'.toL2 φ.toL2 : ℂ)
        = ∑ s, inner ℂ ((Φ'.toL2 : L2Spin (n + 1)) s) ((φ.toL2 : L2Spin (n + 1)) s) :=
      PiLp.inner_apply (𝕜 := ℂ) (Φ'.toL2 : L2Spin (n + 1)) (φ.toL2 : L2Spin (n + 1))
    rw [e, wmass, avg, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [Φ'.coeFn_toL2 s, φ.coeFn_toL2 s] with x h1 h2
    rw [h1, h2, h s x, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    rw [show (φ.ψ s x) * (((∑ i, wgt z (x i) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (φ.ψ s x))
        = ((∑ i, wgt z (x i) ^ 2 : ℝ) : ℂ) * (φ.ψ s x * (starRingEnd ℂ) (φ.ψ s x)) by ring,
      Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  · have hle : Φ'.normSq ≤ ((n : ℝ) + 1) ^ 2 * φ.normSq := by
      unfold H1State.normSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← integral_const_mul]
      have i1 : ∀ Ψ : H1State (n + 1), Integrable fun x => ‖Ψ.ψ s x‖ ^ 2 := fun Ψ =>
        (memLp_two_iff_integrable_sq_norm (Ψ.ψ_memLp s).aestronglyMeasurable).1 (Ψ.ψ_memLp s)
      refine integral_mono (i1 Φ') ((i1 φ).const_mul _) fun x => ?_
      have h0 : 0 ≤ ∑ i, wgt z (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : ∑ i, wgt z (x i) ^ 2 ≤ (n : ℝ) + 1 := by
        refine (Finset.sum_le_sum fun i _ =>
          pow_le_one₀ (n := 2) (wgt_pos z (x i)).le (wgt_le_one z (x i))).trans (le_of_eq ?_)
        simp
      simp only
      rw [h s x, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
    rw [hφ, mul_one, ← H1State.norm_toL2_sq] at hle
    exact le_of_sq_le_sq hle (by positivity)

/-- The kinetic term of the first electron, with the derivative of the weight. -/
theorem kinetic_first {P : Par} (A : Adm P) (φ : H1State (n + 1)) (z : E3) :
    grad0 φ z / 8 - wmass φ z
      ≤ ((n : ℝ) + 1) * (∑ s, ∑ a, ∫ x : Pos (n + 1), A.α (x 0) / 2
          * (wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2
            + 2 * wgt z (x 0) * fderiv ℝ (wgt z) (x 0) (EuclideanSpace.single a 1)
              * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re)) := by
  have hwm := (wgt_sq_meas z).1
  have hwb := (wgt_sq_meas z).2
  have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
  have hs : ∀ s, (1 / 8) * (∑ a, ∫ x : Pos (n + 1), wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2)
        - ∫ x : Pos (n + 1), wgt z (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2
      ≤ ∑ a, ∫ x : Pos (n + 1), A.α (x 0) / 2
          * (wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2
            + 2 * wgt z (x 0) * fderiv ℝ (wgt z) (x 0) (EuclideanSpace.single a 1)
              * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re) := by
    intro s
    set d : Fin 3 → E3 → ℝ := fun a y => fderiv ℝ (wgt z) y (EuclideanSpace.single a 1) with hd
    have hdm : ∀ a, Measurable (d a) := fun a =>
      (((wgt_contDiff z).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have hdsum : ∀ y, ∑ a, d a y ^ 2 ≤ wgt z y ^ 2 := fun y => sum_fderiv_wgt_sq_le z y
    have hdb : ∀ a y, |d a y ^ 2| ≤ 1 := by
      intro a y
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (Finset.single_le_sum (f := fun a => d a y ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)).trans ((hdsum y).trans ?_)
      exact pow_le_one₀ (wgt_pos z y).le (wgt_le_one z y)
    have hdab : ∀ a y, |d a y| ≤ 1 := fun a y => by
      have h := hdb a y
      rw [abs_pow] at h
      exact (pow_le_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h
    have ig : ∀ a, Integrable fun x : Pos (n + 1) => wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2 :=
      fun a => integrable_weight (φ.grad_memLp 0 a s) (hwm.comp h0m) fun x => hwb _
    have iψ : Integrable fun x : Pos (n + 1) => wgt z (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2 :=
      integrable_weight (φ.ψ_memLp s) (hwm.comp h0m) fun x => hwb _
    have idψ : ∀ a, Integrable fun x : Pos (n + 1) => d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2 :=
      fun a => integrable_weight (φ.ψ_memLp s) (((hdm a).pow_const 2).comp h0m) fun x => hdb a _
    set T : Fin 3 → Pos (n + 1) → ℝ := fun a x => A.α (x 0) / 2
        * (wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2
          + 2 * wgt z (x 0) * d a (x 0) * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re) with hT
    have hcross : ∀ a x, |2 * wgt z (x 0) * d a (x 0)
          * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re|
        ≤ wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2 / 2 + 2 * (d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2) := by
      intro a x
      have h1 : |(starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re|
          ≤ ‖φ.ψ s x‖ * ‖φ.grad 0 a s x‖ := by
        refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, RCLike.norm_conj]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos (wgt_pos z (x 0))]
      have hw := (wgt_pos z (x 0)).le
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      have h2 := two_mul_le_add_sq (wgt z (x 0) * ‖φ.grad 0 a s x‖)
        (2 * (|d a (x 0)| * ‖φ.ψ s x‖))
      rw [mul_pow, mul_pow, mul_pow, sq_abs] at h2
      nlinarith [h2]
    have iT : ∀ a, Integrable (T a) := by
      intro a
      have hcm : AEStronglyMeasurable (fun x : Pos (n + 1) =>
          (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re) volume :=
        Complex.continuous_re.comp_aestronglyMeasurable
          ((continuous_star.comp_aestronglyMeasurable (φ.ψ_memLp s).aestronglyMeasurable).mul
            (φ.grad_memLp 0 a s).aestronglyMeasurable)
      have hmid : Integrable fun x : Pos (n + 1) => wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2
          + 2 * wgt z (x 0) * d a (x 0)
            * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re := by
        refine (ig a).add ?_
        refine (((ig a).div_const 2).add ((idψ a).const_mul 2)).mono' ?_
          (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hcross a x))
        refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hcm
        exact ((((wgt_contDiff z).continuous.measurable.comp h0m).const_mul 2).mul
          ((hdm a).comp h0m))
      refine hmid.bdd_mul (c := 1)
        (((A.α_smooth.continuous.measurable.comp h0m).div_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      have h1 := A.α_ge (x 0)
      have h2 := A.α_le (x 0)
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    have hlow : ∀ a, ∫ x : Pos (n + 1), ((1 / 8) * (wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2)
        - d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2) ≤ ∫ x, T a x := by
      intro a
      refine integral_mono (((ig a).const_mul _).sub (idψ a)) (iT a) fun x => ?_
      have h1 := A.α_ge (x 0)
      have h2 := A.α_le (x 0)
      have h3 := (abs_le.1 (hcross a x)).1
      set X := wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2 with hX
      set Y := d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2 with hY
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ Y := by positivity
      have h4 : X / 2 - 2 * Y ≤ X + 2 * wgt z (x 0) * d a (x 0)
          * (starRingEnd ℂ (φ.ψ s x) * φ.grad 0 a s x).re := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ A.α (x 0) / 2 by linarith)
      have h6 : (1 / 8) * X - Y ≤ A.α (x 0) / 2 * (X / 2 - 2 * Y) := by
        have h7 := mul_le_mul_of_nonneg_right h1 hX0
        have h8 := mul_le_mul_of_nonneg_right h2 hY0
        nlinarith
      exact h6.trans h5
    refine le_trans ?_ (Finset.sum_le_sum fun a _ => hlow a)
    have e : ∀ a, ∫ x : Pos (n + 1), ((1 / 8) * (wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2)
          - d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2)
        = (1 / 8) * (∫ x : Pos (n + 1), wgt z (x 0) ^ 2 * ‖φ.grad 0 a s x‖ ^ 2)
          - ∫ x : Pos (n + 1), d a (x 0) ^ 2 * ‖φ.ψ s x‖ ^ 2 := by
      intro a
      rw [integral_sub ((ig a).const_mul _) (idψ a), integral_const_mul]
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_sub_distrib, ← Finset.mul_sum]
    refine sub_le_sub_left ?_ _
    rw [← integral_finsetSum _ fun a _ => idψ a]
    refine integral_mono (integrable_finsetSum _ fun a _ => idψ a) iψ fun x => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hdsum _) (sq_nonneg _)
  have h := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hs s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  rw [mass_eq, grad0]
  refine le_trans (le_of_eq ?_) h'
  ring

/-- The repulsion `G - g` of the first electron is at least `κ` times the number of close pairs. -/
theorem repulsion_slice {P : Par} {κ : ℝ} (A : Adm P)
    (hG : ∀ x y, x ≠ y → ‖x‖ < P.R → ‖y‖ < P.R → ‖x - y‖ ≤ P.σ.η / 2 →
      P.σ.g (x - y) + κ ≤ A.G x y) (Ξ : H1State n) (x : E3) :
    κ * avg (fun y => ∑ i, closeInd P x (y i)) Ξ.ψ
      ≤ avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) Ξ.ψ := by
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hsq : Integrable fun y => ‖Ξ.ψ s y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Ξ.ψ_memLp s).aestronglyMeasurable).1 (Ξ.ψ_memLp s)
  have hne : ∀ᵐ y : Pos n, ∀ i, y i ≠ x :=
    ae_all_iff.2 fun i => Measure.ae_eval_ne (μ := fun _ : Fin n => (volume : Measure E3)) i x
  have hbounds : ∀ᵐ y : Pos n, ∀ i, 0 ≤ A.G x (y i) - P.σ.g (x - y i) ∧
      A.G x (y i) - P.σ.g (x - y i) ≤ 1 / ‖y i - x‖ ∧
      κ * closeInd P x (y i) ≤ A.G x (y i) - P.σ.g (x - y i) := by
    refine hne.mono fun y hy i => ?_
    have hxy : x ≠ y i := (hy i).symm
    have h1 := A.G_ge x (y i) hxy
    have h2 := A.G_le x (y i) hxy
    have h3 := (P.σ.g_bounds (x - y i)).1
    rw [cou, norm_sub_rev] at h2
    refine ⟨by linarith, by linarith, ?_⟩
    unfold closeInd
    by_cases h : (x, y i) ∈ {u : E3 × E3 | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧ ‖u.1 - u.2‖ ≤ P.σ.η / 2}
    · rw [Set.indicator_of_mem h, mul_one]
      have := hG x (y i) hxy h.1 h.2.1 h.2.2
      linarith
    · rw [Set.indicator_of_notMem h, mul_zero]
      linarith
  have hgm : Measurable fun y : Pos n => ∑ i, (A.G x (y i) - P.σ.g (x - y i)) := by
    refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ ?_
    · have h : Measurable fun y : Pos n => (x, y i) :=
        measurable_const.prodMk (measurable_pi_apply i)
      exact A.G_meas.comp h
    · exact P.σ.g_smooth.continuous.measurable.comp
        (measurable_const.sub (measurable_pi_apply i))
  have hi : Integrable fun y => (∑ i, (A.G x (y i) - P.σ.g (x - y i))) * ‖Ξ.ψ s y‖ ^ 2 := by
    have hdom : Integrable fun y => ∑ i, ‖Ξ.ψ s y‖ ^ 2 / ‖y i - x‖ :=
      integrable_finsetSum _ fun i _ => (Ξ.coulomb_integrable s).1 i x
    refine hdom.mono' (hgm.aestronglyMeasurable.mul
      ((Ξ.ψ_memLp s).aestronglyMeasurable.norm.pow 2)) (hbounds.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => (hy i).1) (sq_nonneg _)),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_right (hy i).2.1 (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have hcm : Measurable fun y : Pos n => ∑ i, closeInd P x (y i) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h : Measurable fun y : Pos n => (x, y i) :=
      measurable_const.prodMk (measurable_pi_apply i)
    exact Measurable.comp (g := Function.uncurry (closeInd P)) (measurable_closeInd P) h
  have hci : Integrable fun y => (∑ i, closeInd P x (y i)) * ‖Ξ.ψ s y‖ ^ 2 := by
    refine integrable_weight (Ξ.ψ_memLp s) hcm (C := (n : ℝ)) fun y => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (closeInd_bounds P x (y i)).1)]
    refine (Finset.sum_le_sum fun i _ => (closeInd_bounds P x (y i)).2).trans (le_of_eq ?_)
    simp
  rw [← integral_const_mul]
  refine integral_mono_ae (hci.const_mul _) hi (hbounds.mono fun y hy => ?_)
  simp only
  rw [← mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => (hy i).2.2) (sq_nonneg _)

/-- **The localized energy inequality.** -/
theorem energy_bound (P : Par) (κ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Adm P,
    A.extra = none → (∀ x y, x ≠ y → ‖x‖ < P.R → ‖y‖ < P.R → ‖x - y‖ ≤ P.σ.η / 2 →
      P.σ.g (x - y) + κ ≤ A.G x y) → ∀ (n : ℕ) (φ : H1State (n + 1)), φ.normSq = 1 →
        (∀ v : H1State (n + 1), ‖(A.ham (n + 1)).form v φ
          - ((A.ham (n + 1)).inf : ℂ) * inner ℂ v.toL2 φ.toL2‖ ≤ 1 / ((n : ℝ) + 1) * ‖v.toL2‖) →
          ∀ z, grad0 φ z / 16 + κ * pairs P φ z ≤ 1 + C * wmass φ z := by
  obtain ⟨C1, hC1, hins⟩ := insert_one P
  obtain ⟨C4, hC4, hhardy⟩ := hardy_bound P
  have hC5 : (0 : ℝ) ≤ 1 / 2 + 2 * Real.exp 2 := by positivity
  refine ⟨C1 + 1 + C4 + (1 / 2 + 2 * Real.exp 2), by positivity,
    fun A hA hG n φ hφ heq z => ?_⟩
  obtain ⟨Ξ, hΞ⟩ := exists_slice φ
  have hC : ∀ x, |wgt z x| ≤ 1 ∧ ‖fderiv ℝ (wgt z) x‖ ≤ 1 := fun x =>
    ⟨(abs_of_pos (wgt_pos z x)).le.trans (wgt_le_one z x),
      (norm_fderiv_wgt_le z x).trans (wgt_le_one z x)⟩
  obtain ⟨hint, Φ', hΦ', hform⟩ := slice_energy A hA φ hΞ (wgt_contDiff z) hC
  obtain ⟨hinner, hnorm⟩ := test_vector φ Φ' hφ z hΦ'
  have hN0 := mass_nonneg φ z
  -- the almost-eigenvalue equation
  have hA1 : ((A.ham (n + 1)).form Φ' φ).re - (A.ham (n + 1)).inf * wmass φ z ≤ 1 := by
    have h := (Complex.re_le_norm _).trans (heq Φ')
    rw [hinner, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    refine h.trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hnorm
  -- the norm of a slice
  have hnsq : ∀ σ, ∀ᵐ x, (Ξ x σ).normSq = ‖fld φ.toL2 x σ‖ ^ 2 := fun σ =>
    (slice_toL2 hΞ σ).mono fun x hx => by rw [← H1State.norm_toL2_sq, hx]
  have hfi : ∀ σ, Integrable fun x => wgt z x ^ 2 * ‖fld φ.toL2 x σ‖ ^ 2 := fun σ =>
    integrable_weight (memLp_fld _ σ) (wgt_sq_meas z).1 (wgt_sq_meas z).2
  -- insertion of an electron
  have h1 : ((A.ham (n + 1)).inf - C1) * wmass φ z
      ≤ ∑ σ, ∫ x, wgt z x ^ 2 * (A.hamAt x n).en (Ξ x σ) := by
    rw [← mass_fld, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_mono_ae ((hfi σ).const_mul _) (hint σ).1 ((hnsq σ).mono fun x hx => ?_)
    have h := mul_le_mul_of_nonneg_left (hins A n x (Ξ x σ)) (sq_nonneg (wgt z x))
    rw [hx] at h
    simp only
    linarith
  -- kinetic energy of the first electron
  have h2 := kinetic_first A φ z
  -- repulsion
  have h3 : κ * pairs P φ z ≤ ∑ σ, ∫ x, wgt z x ^ 2
      * avg (fun y => ∑ i, (A.G x (y i) - P.σ.g (x - y i))) (Ξ x σ).ψ := by
    set F : Pos (n + 1) → ℝ := fun x =>
      wgt z (x 0) ^ 2 * ∑ j : Fin n, closeInd P (x 0) (x j.succ) with hF
    have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
    have hFm : Measurable F := by
      refine ((wgt_sq_meas z).1.comp h0m).mul (Finset.measurable_sum _ fun j _ => ?_)
      have h : Measurable fun x : Pos (n + 1) => (x 0, x j.succ) :=
        h0m.prodMk (measurable_pi_apply _)
      exact Measurable.comp (g := Function.uncurry (closeInd P)) (measurable_closeInd P) h
    have hFb : ∀ x, |F x| ≤ (n : ℝ) := by
      intro x
      have hs0 : 0 ≤ ∑ j : Fin n, closeInd P (x 0) (x j.succ) :=
        Finset.sum_nonneg fun j _ => (closeInd_bounds P _ _).1
      have hs1 : ∑ j : Fin n, closeInd P (x 0) (x j.succ) ≤ n := by
        refine (Finset.sum_le_sum fun j _ => (closeInd_bounds P _ _).2).trans (le_of_eq ?_)
        simp
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hs0)]
      exact (mul_le_of_le_one_left hs0
        (pow_le_one₀ (wgt_pos z _).le (wgt_le_one z _))).trans hs1
    obtain ⟨hFi, hFs⟩ := avg_slice hΞ hFm fun s => integrable_weight (φ.ψ_memLp s) hFm hFb
    have hcons : ∀ σ x, avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ
        = wgt z x ^ 2 * avg (fun y => ∑ i, closeInd P x (y i)) (Ξ x σ).ψ := by
      intro σ x
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hF, Fin.cons_zero, Fin.cons_succ]
      ring
    have e : κ * pairs P φ z = ∑ σ, ∫ x, κ * avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ := by
      unfold pairs
      rw [← hF, ← hFs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => (integral_const_mul _ _).symm
    rw [e]
    refine Finset.sum_le_sum fun σ _ => ?_
    refine integral_mono ((hFi σ).const_mul _) (hint σ).2.1 fun x => ?_
    have h := mul_le_mul_of_nonneg_left (repulsion_slice A hG (Ξ x σ) x) (sq_nonneg (wgt z x))
    simp only
    rw [hcons]
    linarith
  -- the short attraction
  have h4 : ∑ σ, ∫ x, wgt z x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq)
      ≤ grad0 φ z / 16 + C4 * wmass φ z := by
    set F : Pos (n + 1) → ℝ := fun x => wgt z (x 0) ^ 2 * npot P.σ.g0 A.mol (x 0) with hF
    have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
    have hFm : Measurable F :=
      ((wgt_sq_meas z).1.comp h0m).mul ((measurable_npot_g0 P.σ A.mol).comp h0m)
    obtain ⟨-, hFs⟩ := avg_slice hΞ hFm fun s => (hhardy A n φ s z).1
    have hcons : ∀ σ x, avg (fun y => F (Fin.cons x y)) (Ξ x σ).ψ
        = wgt z x ^ 2 * (npot P.σ.g0 A.mol x * (Ξ x σ).normSq) := by
      intro σ x
      unfold avg H1State.normSq
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hF, Fin.cons_zero]
      ring
    simp only [hcons] at hFs
    rw [hFs]
    have h := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => (hhardy A n φ s z).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    rw [mass_eq, grad0]
    refine h'.trans (le_of_eq ?_)
    ring
  -- the commutator
  have h5 := comm_bound P.ρ0 P.ρ1 A.W φ.toL2 z
  rw [mass_fld] at h5
  have h6 : -((1 / 2 + 2 * Real.exp 2) * wmass φ z)
      ≤ A.γ * ∑ σ, ∫ x, wgt z x ^ 2 * (inner ℂ (fld φ.toL2 x σ)
        (fld (A.W.tot (n + 1) φ.toL2) x σ - A.W.tot n (fld φ.toL2 x σ)) : ℂ).re := by
    set T := ∑ σ, ∫ x, wgt z x ^ 2 * (inner ℂ (fld φ.toL2 x σ)
        (fld (A.W.tot (n + 1) φ.toL2) x σ - A.W.tot n (fld φ.toL2 x σ)) : ℂ).re with hT
    have hb := mul_nonneg hC5 hN0
    have h := mul_le_mul_of_nonneg_left (abs_le.1 h5).1 A.γ0
    have h' := mul_le_mul_of_nonneg_right A.γ1 hb
    linarith
  rw [hform] at hA1
  linarith

end Results.Wall.LocalBounds

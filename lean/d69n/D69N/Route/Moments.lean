/-
D69N formalization, node H7 (`H7_Moments`): the radial moments of the hydrogen density and the
angular averages of even monomials of degree `≤ 6` against a radial weight.  Proved here.
-/
module

public import D69N.Route.Statements
public import D69N.Foundations.HydrogenTrial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# H7: moments of the hydrogen density and spherical averages of monomials

`H7_Moments` has two clauses.

* **Radial moments.**  `∫_{ℝ³} |z|^m φ(z)² dz = (m+2)!/2^{m+1}`, with integrability, where
  `φ(z) = π^{-1/2} e^{-|z|}` is the normalised 1s function (`hyd`).
* **Angular averages.**  For `a + b + c ≤ 3` and a radial weight `g(|z|)` with `|z|^{2(a+b+c)} g`
  integrable,
  `∫ z₁^{2a} z₂^{2b} z₃^{2c} g(|z|) = (2a-1)‼ (2b-1)‼ (2c-1)‼ / (2(a+b+c)+1)‼ · ∫ |z|^{2(a+b+c)} g`.

## Method

The radial clause is the polar-coordinate reduction `integral_comp_norm_E3` followed by the
one-dimensional moment `∫₀^∞ r^{n} e^{-cr} dr = n!/c^{n+1}` (`integral_pow_mul_exp_Ioi`, from the
Gamma function).

For the angular clause, the generalised polar decomposition of Lebesgue measure
(`MeasureTheory.Measure.toSphere`, `measurePreserving_homeomorphUnitSphereProd`) factors the
monomial integral into a sphere integral `sphereMoment a b c` times the radial integral
`∫₀^∞ r^{2(a+b+c)+2} g(r) dr` (`sphereSplit`); the same radial integral appears in
`∫ |z|^{2(a+b+c)} g` via `integral_comp_norm_E3`.  Hence the ratio is
`sphereMoment a b c / (4π)`, a constant independent of `g`.  Its value is pinned by
evaluating at the Gaussian `g = e^{-r²}`, where the
monomial integral factors over the three Cartesian coordinates into a product of one-dimensional
Gaussian moments `∫_ℝ t^{2m} e^{-t²} = (2m-1)‼ √π / 2^m` (`fullGauss`, from
`Real.Gamma_nat_add_half`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Metric Module Real
open scoped Nat

namespace D69N

/-! ## The even monomial and its integral over the unit sphere -/

/-- The even monomial `z₀^{2a} z₁^{2b} z₂^{2c}` on `ℝ³`. -/
noncomputable def evenMon (a b c : ℕ) (z : E3) : ℝ :=
  z 0 ^ (2 * a) * z 1 ^ (2 * b) * z 2 ^ (2 * c)

/-- `evenMon a b c` is continuous. -/
theorem continuous_evenMon (a b c : ℕ) : Continuous (evenMon a b c) := by
  unfold evenMon; fun_prop

/-- `evenMon` is homogeneous of degree `2(a+b+c)`: `evenMon (s • v) = s^{2(a+b+c)} evenMon v`. -/
theorem evenMon_smul (a b c : ℕ) (s : ℝ) (v : E3) :
    evenMon a b c (s • v) = s ^ (2 * (a + b + c)) * evenMon a b c v := by
  simp only [evenMon, PiLp.smul_apply, smul_eq_mul, mul_pow]
  ring

/-- The integral of the monomial over the unit sphere (not normalised):
`∫_{S²} ω₀^{2a} ω₁^{2b} ω₂^{2c} dμ_S`. -/
noncomputable def sphereMoment (a b c : ℕ) : ℝ :=
  ∫ ω : sphere (0 : E3) 1, evenMon a b c (ω : E3) ∂(volume : Measure E3).toSphere

/-! ## One-dimensional integrals of `rⁿ e^{-cr}` and `t^{2m} e^{-t²}` -/

/-- `r ↦ rⁿ e^{-cr}` is integrable on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_pow_mul_exp_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(c * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := c)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos hc
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0:ℝ) < x := mem_Ioi.1 hx
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `∫₀^∞ rⁿ e^{-cr} dr = n!/c^{n+1}` for `c > 0`. -/
theorem integral_pow_mul_exp_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ r in Ioi (0:ℝ), r ^ n * Real.exp (-(c * r)) = (n ! : ℝ) / c ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := c)
    (by positivity) hc
  rw [Real.Gamma_nat_eq_factorial] at h
  have hint : (∫ r in Ioi (0:ℝ), r ^ n * Real.exp (-(c * r)))
      = ∫ t in Ioi (0:ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(c * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
  rw [hint, h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div, inv_pow]
  ring

/-- Half-line even Gaussian moment: `∫₀^∞ t^{2m} e^{-t²} dt = (2m-1)‼ √π / 2^{m+1}`. -/
theorem halfGauss (m : ℕ) :
    ∫ t in Ioi (0:ℝ), t ^ (2 * m) * Real.exp (-t ^ 2)
      = (2 * m - 1)‼ * Real.sqrt Real.pi / 2 ^ (m + 1) := by
  have key : Real.Gamma ((m : ℝ) + 1 / 2)
      = ∫ t in Ioi (0:ℝ), 2 * (t ^ (2 * m) * Real.exp (-t ^ 2)) := by
    rw [Real.Gamma_eq_integral (by positivity : (0:ℝ) < (m : ℝ) + 1 / 2),
      ← integral_comp_rpow_Ioi_of_pos (g := fun x => Real.exp (-x) * x ^ ((m : ℝ) + 1 / 2 - 1))
        zero_lt_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0:ℝ) < x := mem_Ioi.1 hx
    have pcomb : x ^ ((2:ℝ) - 1) * (x ^ (2:ℝ)) ^ ((m : ℝ) + 1 / 2 - 1) = x ^ (2 * m) := by
      rw [← Real.rpow_natCast x (2 * m), ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      push_cast; ring
    rw [smul_eq_mul]
    rw [show ((2:ℝ) * x ^ ((2:ℝ) - 1))
          * (Real.exp (-x ^ (2:ℝ)) * (x ^ (2:ℝ)) ^ ((m : ℝ) + 1 / 2 - 1))
        = 2 * (x ^ ((2:ℝ) - 1) * (x ^ (2:ℝ)) ^ ((m : ℝ) + 1 / 2 - 1))
            * Real.exp (-x ^ (2:ℝ)) from by ring]
    rw [pcomb, Real.rpow_two]
    ring
  rw [integral_const_mul, Real.Gamma_nat_add_half m] at key
  have e : (↑(2 * m - 1)‼ * Real.sqrt Real.pi / 2 ^ (m + 1) : ℝ)
      = (↑(2 * m - 1)‼ * Real.sqrt Real.pi / 2 ^ m) / 2 := by
    rw [pow_succ]; ring
  rw [e, key]; ring

/-- Full-line even Gaussian moment: `∫_ℝ t^{2m} e^{-t²} dt = (2m-1)‼ √π / 2^m`. -/
theorem fullGauss (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m) * Real.exp (-t ^ 2)
      = (2 * m - 1)‼ * Real.sqrt Real.pi / 2 ^ m := by
  have hdbl : ∫ t : ℝ, t ^ (2 * m) * Real.exp (-t ^ 2)
      = 2 * ∫ r in Ioi (0:ℝ), r ^ (2 * m) * Real.exp (-r ^ 2) := by
    have h := integral_fun_norm_addHaar (volume : Measure ℝ)
      (fun r => r ^ (2 * m) * Real.exp (-r ^ 2))
    rw [finrank_self] at h
    simp only [Nat.sub_self, pow_zero, one_smul, smul_eq_mul, one_mul] at h
    have hvol : (volume : Measure ℝ).real (ball (0:ℝ) 1) = 2 := by
      rw [Real.volume_real_ball (by norm_num : (0:ℝ) ≤ 1)]; norm_num
    have hL : ∫ t : ℝ, t ^ (2 * m) * Real.exp (-t ^ 2)
        = ∫ x : ℝ, ‖x‖ ^ (2 * m) * Real.exp (-‖x‖ ^ 2) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, (even_two_mul m).pow_abs]
    rw [hL, h, hvol]
  rw [hdbl, halfGauss, pow_succ]
  ring

/-! ## The sphere/radial split and the Gaussian evaluation of `sphereMoment` -/

/-- `∫_{(0,∞)} w(r) dr` against `volumeIoiPow n` is `∫_{(0,∞)} rⁿ w(r) dr`. -/
theorem integral_volumeIoiPow (n : ℕ) (w : ℝ → ℝ) :
    ∫ r : Ioi (0:ℝ), w r.val ∂(Measure.volumeIoiPow n)
      = ∫ r in Ioi (0:ℝ), r ^ n * w r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi (fun r => (r ^ n).toNNReal • w r)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.1 hr).le _), smul_eq_mul]

/-- **Sphere/radial split.**  For an integrable integrand, the monomial integral factors as the
sphere integral `sphereMoment a b c` times the radial integral `∫₀^∞ r^{2(a+b+c)+2} g(r) dr`. -/
theorem sphereSplit (a b c : ℕ) (g : ℝ → ℝ)
    (hF : Integrable (fun z : E3 => evenMon a b c z * g ‖z‖)) :
    ∫ z : E3, evenMon a b c z * g ‖z‖
      = sphereMoment a b c * ∫ r in Ioi (0:ℝ), r ^ (2 * (a + b + c) + 2) * g r := by
  set F : E3 → ℝ := fun z => evenMon a b c z * g ‖z‖ with hF_def
  set G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => p.2.val ^ (2 * (a + b + c)) * evenMon a b c (p.1 : E3) * g p.2.val with hG_def
  have hdim : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have hpt : ∀ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = F x.val := by
    rintro ⟨x, hx⟩
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [hG_def, hF_def, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, evenMon_smul, inv_pow]
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hxn)]
  have hms : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton _).compl
  have hFcomap : Integrable (F ∘ (Subtype.val : ({0}ᶜ : Set E3) → E3))
      ((volume : Measure E3).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hms).1 (hF.integrableOn)
  have hGcomp : Integrable (G ∘ homeomorphUnitSphereProd E3)
      ((volume : Measure E3).comap Subtype.val) :=
    hFcomap.congr (ae_of_all _ fun x => (hpt x).symm)
  have hGint : Integrable G (volume.toSphere.prod (Measure.volumeIoiPow 2)) :=
    (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).1 hGcomp
  have hinner : ∀ ω : sphere (0:E3) 1,
      (∫ r : Ioi (0:ℝ), G (ω, r) ∂Measure.volumeIoiPow 2)
        = evenMon a b c (ω:E3) * ∫ r in Ioi (0:ℝ), r ^ (2 * (a + b + c) + 2) * g r := by
    intro ω
    have he : (fun r : Ioi (0:ℝ) => G (ω, r))
        = fun r => evenMon a b c (ω:E3) * (r.val ^ (2 * (a + b + c)) * g r.val) := by
      funext r; simp only [hG_def]; ring
    rw [he, integral_const_mul, integral_volumeIoiPow 2 (fun t => t ^ (2 * (a + b + c)) * g t)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    ring
  have step1 : (∫ z, F z)
      = ∫ p, G p ∂(volume.toSphere.prod (Measure.volumeIoiPow 2)) := by
    calc ∫ z, F z
        = ∫ x : ({0}ᶜ : Set E3), F x.val ∂((volume : Measure E3).comap Subtype.val) := by
          rw [integral_subtype_comap hms F, restrict_compl_singleton]
      _ = ∫ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x)
            ∂((volume : Measure E3).comap Subtype.val) :=
          integral_congr_ae (ae_of_all _ fun x => (hpt x).symm)
      _ = ∫ p, G p ∂(volume.toSphere.prod (Measure.volumeIoiPow 2)) :=
          hmp.integral_comp (Homeomorph.measurableEmbedding _) G
  rw [step1, integral_prod G hGint]
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

/-- **Cartesian factorisation of the Gaussian moment.**  `∫ z₀^{2a} z₁^{2b} z₂^{2c} e^{-|z|²}`
factors over the three coordinates. -/
theorem cartesianGauss (a b c : ℕ) :
    ∫ z : E3, evenMon a b c z * Real.exp (-‖z‖ ^ 2)
      = (∫ t : ℝ, t ^ (2 * a) * Real.exp (-t ^ 2))
        * (∫ t : ℝ, t ^ (2 * b) * Real.exp (-t ^ 2))
        * (∫ t : ℝ, t ^ (2 * c) * Real.exp (-t ^ 2)) := by
  set f : Fin 3 → ℝ → ℝ :=
    ![fun t => t ^ (2 * a) * Real.exp (-t ^ 2), fun t => t ^ (2 * b) * Real.exp (-t ^ 2),
      fun t => t ^ (2 * c) * Real.exp (-t ^ 2)] with hf
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hcongr : ∫ z : E3, evenMon a b c z * Real.exp (-‖z‖ ^ 2)
      = ∫ z : E3, ∏ i, f i (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm z) i) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [MeasurableEquiv.coe_toLp_symm, evenMon, hf, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neg_add, neg_add,
      Real.exp_add, Real.exp_add]
    ring
  rw [hcongr, he.integral_comp' (fun w => ∏ i, f i (w i)),
    integral_fintype_prod_volume_eq_prod f, Fin.prod_univ_three]
  simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

/-- `z ↦ |z|^{2k} e^{-|z|²}` is integrable on `ℝ³`. -/
theorem integrable_normPow_gauss (k : ℕ) :
    Integrable (fun z : E3 => ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2)) := by
  refine (integrable_comp_norm_E3_iff (fun r => r ^ (2 * k) * Real.exp (-r ^ 2))).2 ?_
  have h : IntegrableOn (fun r : ℝ => r ^ (2 * k + 2) * Real.exp (-r ^ 2)) (Ioi 0) := by
    have hr := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
      (s := ((2 * k + 2 : ℕ) : ℝ))
      (by have : (0:ℝ) ≤ (2 * k + 2 : ℕ) := Nat.cast_nonneg _; linarith)
    refine hr.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, neg_one_mul]
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  dsimp only
  ring

/-- `|evenMon a b c z| ≤ ‖z‖^{2(a+b+c)}`: the monomial is dominated by the radial power. -/
theorem abs_evenMon_le (a b c : ℕ) (z : E3) : |evenMon a b c z| ≤ ‖z‖ ^ (2 * (a + b + c)) := by
  rw [evenMon, abs_mul, abs_mul]
  have hb : ∀ (i : Fin 3) (j : ℕ), |z i ^ (2 * j)| ≤ ‖z‖ ^ (2 * j) := fun i j => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z i) _
  calc |z 0 ^ (2 * a)| * |z 1 ^ (2 * b)| * |z 2 ^ (2 * c)|
      ≤ ‖z‖ ^ (2 * a) * ‖z‖ ^ (2 * b) * ‖z‖ ^ (2 * c) := by
        gcongr <;> [exact hb 0 a; exact hb 1 b; exact hb 2 c]
    _ = ‖z‖ ^ (2 * (a + b + c)) := by rw [← pow_add, ← pow_add]; ring_nf

/-- `z ↦ evenMon a b c z · e^{-|z|²}` is integrable on `ℝ³`
(dominated by `|z|^{2(a+b+c)} e^{-|z|²}`). -/
theorem integrable_evenMon_gauss (a b c : ℕ) :
    Integrable (fun z : E3 => evenMon a b c z * Real.exp (-‖z‖ ^ 2)) := by
  have hcont : Continuous (fun z : E3 => evenMon a b c z * Real.exp (-‖z‖ ^ 2)) :=
    (continuous_evenMon a b c).mul (by fun_prop)
  refine (integrable_normPow_gauss (a + b + c)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (abs_evenMon_le a b c z) (Real.exp_pos _).le

/-- If `|z|^{2(a+b+c)} g(|z|)` is integrable, so is `evenMon a b c z · g(|z|)` (an arbitrary radial
weight `g`). -/
theorem integrable_evenMon (a b c : ℕ) (g : ℝ → ℝ)
    (hg : Integrable (fun z : E3 => ‖z‖ ^ (2 * (a + b + c)) * g ‖z‖)) :
    Integrable (fun z : E3 => evenMon a b c z * g ‖z‖) := by
  have hmeas : Measurable (fun z : E3 => evenMon a b c z / ‖z‖ ^ (2 * (a + b + c))) :=
    (continuous_evenMon a b c).measurable.div (by fun_prop)
  have hbd : Integrable (fun z : E3 =>
      (evenMon a b c z / ‖z‖ ^ (2 * (a + b + c))) * (‖z‖ ^ (2 * (a + b + c)) * g ‖z‖)) := by
    refine hg.bdd_mul (c := 1) hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : ‖z‖ ^ (2 * (a + b + c)) = 0
    · rw [hz, div_zero, norm_zero]; exact zero_le_one
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg z) _),
        div_le_one (lt_of_le_of_ne (pow_nonneg (norm_nonneg z) _) (Ne.symm hz))]
      exact abs_evenMon_le a b c z
  refine hbd.congr (ae_of_all _ fun z => ?_)
  dsimp only
  by_cases hz : ‖z‖ ^ (2 * (a + b + c)) = 0
  · have hmon0 : evenMon a b c z = 0 := by
      have h := abs_evenMon_le a b c z; rw [hz] at h; exact abs_nonpos_iff.1 h
    rw [hz, div_zero, zero_mul, hmon0, zero_mul]
  · rw [div_mul_eq_mul_div, mul_comm (‖z‖ ^ (2 * (a + b + c))) (g ‖z‖), ← mul_assoc,
      mul_div_assoc, div_self hz, mul_one]

/-- The Gaussian radial integral `∫₀^∞ r^{2k+2} e^{-r²} dr = (2k+1)‼ √π / 2^{k+2}`. -/
theorem gaussRadial (k : ℕ) :
    ∫ r in Ioi (0:ℝ), r ^ (2 * k + 2) * Real.exp (-r ^ 2)
      = (2 * k + 1)‼ * Real.sqrt Real.pi / 2 ^ (k + 2) := by
  have h := halfGauss (k + 1)
  rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by ring] at h

/-- **Value of the sphere integral.**
`sphereMoment a b c = 4π · (2a-1)‼ (2b-1)‼ (2c-1)‼ / (2(a+b+c)+1)‼`. -/
theorem sphereMoment_eq (a b c : ℕ) :
    sphereMoment a b c = 4 * Real.pi *
      ((((2 * a - 1)‼ * (2 * b - 1)‼ * (2 * c - 1)‼ : ℕ) : ℝ)
        / (((2 * (a + b + c) + 1)‼ : ℕ) : ℝ)) := by
  set k := a + b + c with hk
  have hsplit := sphereSplit a b c (fun r => Real.exp (-r ^ 2)) (integrable_evenMon_gauss a b c)
  rw [cartesianGauss a b c, fullGauss a, fullGauss b, fullGauss c] at hsplit
  rw [show 2 * (a + b + c) + 2 = 2 * k + 2 by rw [hk], gaussRadial k] at hsplit
  -- hsplit : Na√π/2^a * Nb√π/2^b * Nc√π/2^c = sphereMoment · ((2k+1)‼√π/2^(k+2))
  set Rg : ℝ := (2 * k + 1)‼ * Real.sqrt Real.pi / 2 ^ (k + 2) with hRg
  have hRgpos : 0 < Rg := by
    rw [hRg]
    have : (0:ℝ) < ((2 * k + 1)‼ : ℝ) := by exact_mod_cast (Nat.doubleFactorial_pos _)
    positivity
  have hsqrt : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hDne : ((2 * k + 1)‼ : ℝ) ≠ 0 := by
    have : (0:ℝ) < ((2 * k + 1)‼ : ℝ) := by exact_mod_cast (Nat.doubleFactorial_pos _)
    linarith
  refine mul_right_cancel₀ (ne_of_gt hRgpos) ?_
  rw [← hsplit]
  push_cast
  rw [hRg, hk]
  field_simp
  rw [hsqrt]
  ring

/-! ## The two clauses of H7 -/

/-- **Radial moments.**  `∫ |z|^m φ² = (m+2)!/2^{m+1}`, with integrability. -/
theorem radial_moment (m : ℕ) :
    Integrable (fun z : E3 => ‖z‖ ^ m * hyd z ^ 2) ∧
      ∫ z : E3, ‖z‖ ^ m * hyd z ^ 2 = ((m + 2).factorial : ℝ) / 2 ^ (m + 1) := by
  have hf : (fun z : E3 => ‖z‖ ^ m * hyd z ^ 2)
      = fun z : E3 => ‖z‖ ^ m * (Real.exp (-(2 * ‖z‖)) / Real.pi) := by
    funext z
    simp only [hyd]
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul]
    congr 3
    push_cast
    ring
  have hr : ∀ r : ℝ, r ^ 2 * (r ^ m * (Real.exp (-(2 * r)) / Real.pi))
      = Real.pi⁻¹ * (r ^ (m + 2) * Real.exp (-(2 * r))) := fun r => by
    rw [div_eq_mul_inv, pow_add]; ring
  constructor
  · rw [hf, integrable_comp_norm_E3_iff fun r => r ^ m * (Real.exp (-(2 * r)) / Real.pi)]
    simp_rw [hr]
    exact (integrableOn_pow_mul_exp_Ioi (m + 2) two_pos).const_mul _
  · rw [hf, integral_comp_norm_E3 fun r => r ^ m * (Real.exp (-(2 * r)) / Real.pi)]
    simp_rw [hr]
    rw [integral_const_mul, integral_pow_mul_exp_Ioi (m + 2) two_pos]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

/-- **Angular averages.**  `∫ z₁^{2a} z₂^{2b} z₃^{2c} g(|z|) = (2a-1)‼ (2b-1)‼ (2c-1)‼ /
(2(a+b+c)+1)‼ · ∫ |z|^{2(a+b+c)} g(|z|)`, for all exponents (no bound on the degree). -/
theorem angular_average (a b c : ℕ) (g : ℝ → ℝ)
    (hg : Integrable (fun z : E3 => ‖z‖ ^ (2 * (a + b + c)) * g ‖z‖)) :
    ∫ z : E3, z 0 ^ (2 * a) * z 1 ^ (2 * b) * z 2 ^ (2 * c) * g ‖z‖ =
      ((2 * a - 1)‼ * (2 * b - 1)‼ * (2 * c - 1)‼ : ℕ)
        / ((2 * (a + b + c) + 1)‼ : ℝ)
        * ∫ z : E3, ‖z‖ ^ (2 * (a + b + c)) * g ‖z‖ := by
  have h1 := sphereSplit a b c g (integrable_evenMon a b c g hg)
  have h2 := integral_comp_norm_E3 (fun r => r ^ (2 * (a + b + c)) * g r)
  simp only [evenMon] at h1
  rw [h1, h2, sphereMoment_eq]
  have h3 : ∀ r : ℝ, r ^ 2 * (r ^ (2 * (a + b + c)) * g r)
      = r ^ (2 * (a + b + c) + 2) * g r := fun r => by rw [pow_add]; ring
  simp_rw [h3]
  ring

/-- **H7** (`H7_Moments`): the moments `∫ |z|^m φ² = (m+2)!/2^{m+1}` of the hydrogen density, and
the averages of even monomials of degree `≤ 6` against a radial weight. -/
theorem H7_Moments_holds : H7_Moments :=
  ⟨radial_moment, fun a b c g _ hg => angular_average a b c g hg⟩

end D69N

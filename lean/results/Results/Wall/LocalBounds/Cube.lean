import Results.Wall.LocalBounds.Energy

/-! Poincaré's inequality on small cubes and the Pauli principle. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.LocalBounds

variable {n : ℕ}

/-- **Pauli principle on a cube.**  The integral of the field over a cube of side `s` has norm at
most `s^(3/2)`. -/
theorem norm_sq_integral_fld_le (Ψ : Sec (n + 1)) (hΨ : ‖Ψ‖ = 1) (σ : Fin 2) {s : ℝ}
    (hs : 0 ≤ s) (q : E3) : ‖∫ x in cell s q, fld Ψ x σ‖ ^ 2 ≤ s ^ 3 := by
  set f : Orbital := indicatorConstLp 2 (measurableSet_cell s q) (volume_cell_ne_top s q)
    (EuclideanSpace.single σ (1 : ℂ)) with hf
  have hnorm : ‖f‖ ^ 2 = s ^ 3 := by
    rw [hf, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, PiLp.norm_single, norm_one,
      one_mul, volume_real_cell hs, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (pow_nonneg hs 3)]
  have hae : ∀ τ : Fin 2, ∀ᵐ x, starRingEnd ℂ ((f x) τ) • fld Ψ x τ
      = (cell s q).indicator (fun x => if τ = σ then fld Ψ x τ else 0) x := by
    intro τ
    have h := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_cell s q)
      (hμs := volume_cell_ne_top s q) (c := (EuclideanSpace.single σ (1 : ℂ)))
    refine h.mono fun x hx => ?_
    rw [hf, hx]
    by_cases hxc : x ∈ cell s q
    · rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hxc, PiLp.single_apply]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hxc, Set.indicator_of_notMem hxc]
      simp
  have hann : ann f Ψ = ∫ x in cell s q, fld Ψ x σ := by
    rw [(isFld_fld Ψ).ann_eq f, Finset.sum_eq_single σ]
    · rw [integral_congr_ae (hae σ), integral_indicator (measurableSet_cell s q)]
      simp only [ite_true]
    · intro τ _ hτ
      rw [integral_congr_ae (hae τ)]
      simp only [ite_eq_right hτ, Set.indicator_zero, integral_zero]
    · simp
  have h := norm_ann_apply_le f Ψ
  rw [hann, hΨ, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hnorm.le

/-- If a function is close to its mean on a cube of side `s` and its integral has norm at most
`s^(3/2)`, then the integral of its square is at most `2` plus twice the deviation. -/
theorem sq_le_of_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E3 → E}
    (hu : MemLp u 2 volume) {s : ℝ} (hs : 0 < s) (q : E3)
    (hI : ‖∫ y in cell s q, u y‖ ^ 2 ≤ s ^ 3) {X : ℝ}
    (hX : ∫ x in cell s q, ‖u x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, u y‖ ^ 2 ≤ X) :
    ∫ x in cell s q, ‖u x‖ ^ 2 ≤ 2 + 2 * X := by
  set I := ∫ y in cell s q, u y with hIdef
  set c : E := (((s ^ 3)⁻¹ : ℝ) : ℂ) • I with hc
  have hs3 : (0 : ℝ) < s ^ 3 := pow_pos hs 3
  have hfin : IsFiniteMeasure (volume.restrict (cell s q)) :=
    isFiniteMeasure_restrict.2 (volume_cell_ne_top s q)
  have hdiff : MemLp (fun x => u x - c) 2 (volume.restrict (cell s q)) :=
    (hu.restrict _).sub (memLp_const c)
  have i1 : Integrable (fun x => ‖u x - c‖ ^ 2) (volume.restrict (cell s q)) :=
    (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
  have i2 : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict (cell s q)) :=
    (memLp_two_iff_integrable_sq_norm (hu.restrict _).aestronglyMeasurable).1 (hu.restrict _)
  have hsplit : ∫ x in cell s q, ‖u x‖ ^ 2
      ≤ 2 * (∫ x in cell s q, ‖u x - c‖ ^ 2) + 2 * (‖c‖ ^ 2 * s ^ 3) := by
    have i3 : Integrable (fun _ : E3 => 2 * ‖c‖ ^ 2) (volume.restrict (cell s q)) :=
      integrable_const _
    have i4 : Integrable (fun x => 2 * ‖u x - c‖ ^ 2 + 2 * ‖c‖ ^ 2)
        (volume.restrict (cell s q)) := (i1.const_mul 2).add i3
    have e : ∫ x in cell s q, (2 * ‖u x - c‖ ^ 2 + 2 * ‖c‖ ^ 2)
        = 2 * (∫ x in cell s q, ‖u x - c‖ ^ 2) + 2 * (‖c‖ ^ 2 * s ^ 3) := by
      rw [integral_add (i1.const_mul 2) i3, integral_const_mul, setIntegral_const,
        volume_real_cell hs.le, smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono i2 i4 fun x => ?_
    have h := norm_add_le (u x - c) c
    rw [sub_add_cancel] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (add_sq_le.trans (le_of_eq ?_))
    ring
  have hcn : ‖c‖ ^ 2 * s ^ 3 ≤ 1 := by
    rw [hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs3.le), mul_pow]
    calc ((s ^ 3)⁻¹) ^ 2 * ‖I‖ ^ 2 * s ^ 3 ≤ ((s ^ 3)⁻¹) ^ 2 * s ^ 3 * s ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (sq_nonneg _)) hs3.le
      _ = 1 := by field_simp
  linarith

/-- **A small cube.**  The mass in it is at most `2` plus the Poincaré bound, for each spin. -/
theorem small_cube : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (n : ℕ) (Ψ : Sec (n + 1)), ‖Ψ‖ = 1 →
    ∀ (σ : Fin 2) (G : Fin 3 → E3 → Sec n), (∀ a, MemLp (G a) 2 volume) →
    (∀ a (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Ψ x σ
        = -∫ x, ((η x : ℝ) : ℂ) • G a x) →
    ∀ (s : ℝ) (q : E3), 0 < s →
      ∫ x in cell s q, ‖fld Ψ x σ‖ ^ 2
        ≤ 2 + 2 * CP * s ^ 2 * ∑ a, ∫ x in cell s q, ‖G a x‖ ^ 2 := by
  obtain ⟨CP, hCP, hP⟩ := poincare_cell
  refine ⟨CP, hCP, fun n Ψ hΨ σ G hG hw s q hs => ?_⟩
  have hu := memLp_fld Ψ σ
  have h1 := hP n _ G hu hG hw s q hs
  refine (sq_le_of_mean hu hs q (norm_sq_integral_fld_le Ψ hΨ σ hs.le q) h1).trans (le_of_eq ?_)
  ring

end Results.Wall.LocalBounds

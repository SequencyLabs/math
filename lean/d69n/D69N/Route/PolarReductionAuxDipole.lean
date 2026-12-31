/-
D69N formalization, node C9 (`C9_PolarReduction`): the dipole of a ground state of the trimer as a
sum over the pieces.  Inputs: C1, C4, as visible hypotheses.
-/
module

public import D69N.Route.Localisation
public import D69N.Route.PolarReductionAuxPieces
public import D69N.Route.PolarReductionAuxResponse
public import D69N.Route.UnionMargins

/-!
# C9: the dipole of the trimer in terms of the pieces

`exists_dipole`: `p₃ = -3 ∑_s ∫ W |ψ_s|² + O(b² R⁻⁶)`, `W = (x₁)₃ + (x₂)₃ - L + X₃`, for every
partition of unity.  The three neutral labellings give the same contribution; the other labellings
have weight `ε_b` (C4), and the second moment of the positions is `O(R²)`, uniformly in `b` (T1,
with the charge margin of C1).  All errors are written as powers of `1/b`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace D69N

namespace C9

/-! ## A uniform second moment -/

/-- Exponential tails with constant `C` bound the second moment by a number that depends on `C`
only. -/
theorem second_moment_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ρ g : α → ℝ} (hρ : Integrable ρ μ) (hρ0 : ∀ x, 0 ≤ ρ x) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 < C)
    (h : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < g x}, ρ x ∂μ ≤ C * Real.exp (-a / C)) :
    ∫ x, g x ^ 2 * ρ x ∂μ ≤ 2 * ∫ t in Ioi (0 : ℝ), C * (t ^ 1 * Real.exp (-(1 / C * t))) := by
  have hρm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) μ := hρ.1.aemeasurable.ennreal_ofReal
  set ν : Measure α := μ.withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hg0) hg.aemeasurable
    (two_pos : (0 : ℝ) < 2)
  have hset : ∀ t : ℝ, MeasurableSet {x | t < g x} := fun t => measurableSet_lt measurable_const hg
  have hI : IntegrableOn (fun t : ℝ => C * (t ^ 1 * Real.exp (-(1 / C * t)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_Ioi 1 (by positivity : 0 < 1 / C)).const_mul C
  have hI0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ C * (t ^ 1 * Real.exp (-(1 / C * t))) := fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity
  set I : ℝ := ∫ t in Ioi (0 : ℝ), C * (t ^ 1 * Real.exp (-(1 / C * t))) with hIdef
  have hInn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi hI0
  have hle : ∫⁻ x, ENNReal.ofReal (g x ^ (2 : ℝ)) ∂ν ≤ ENNReal.ofReal (2 * I) := by
    rw [hlc, ENNReal.ofReal_mul two_pos.le]
    refine mul_le_mul_right ?_ _
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal hI
      ((ae_restrict_mem measurableSet_Ioi).mono hI0)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ν {x | t < g x} ≤ ENNReal.ofReal (C * Real.exp (-t / C)) := by
      rw [hν, withDensity_apply _ (hset t),
        ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (ae_of_all _ hρ0)]
      exact ENNReal.ofReal_le_ofReal (h t ht0.le)
    calc ν {x | t < g x} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))
        ≤ ENNReal.ofReal (C * Real.exp (-t / C)) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by gcongr
      _ = ENNReal.ofReal (C * (t ^ 1 * Real.exp (-(1 / C * t)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one,
            show -t / C = -(1 / C * t) by ring]
          ring
  rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hρm
    ((hg.pow_const _).ennreal_ofReal.aemeasurable)] at hle
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hρ0 x))
    ((hg.pow_const _).aestronglyMeasurable.mul hρ.1)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) hle)
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ0 x), Real.rpow_two, mul_comm]

/-! ## The ground states of the trimer -/

section

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

/-- The density of a state, summed over the spins. -/
noncomputable def rho (Φ : Wavefn 3) (x : Pos 3) : ℝ := ∑ s, ‖Φ s x‖ ^ 2

theorem integrable_sq3 (Φ : H1State 3) (s : Spin 3) : Integrable fun x => ‖Φ.ψ s x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Φ.ψ_memLp s).aestronglyMeasurable).1 (Φ.ψ_memLp s)

theorem integrable_rho (Φ : H1State 3) : Integrable (rho Φ.ψ) :=
  integrable_finsetSum _ fun s _ => integrable_sq3 Φ s

theorem rho_nonneg (Φ : Wavefn 3) (x : Pos 3) : 0 ≤ rho Φ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The part of the positions beyond `R`: `max(0, (|x₁| + |x₂| + |x₃|)/3 - R)`. -/
noncomputable def ext (R : ℝ) (x : Pos 3) : ℝ := max 0 ((‖x 0‖ + ‖x 1‖ + ‖x 2‖) / 3 - R)

/-- `F = ∑_j (x_j)₃ - L - R`: the dipole of the electrons minus that of the protons. -/
noncomputable def Fd (L R : ℝ) (x : Pos 3) : ℝ := ∑ j, x j 2 - (L + R)

theorem continuous_Fd (L R : ℝ) : Continuous (Fd L R) := by
  unfold Fd
  fun_prop

theorem Fd_sq_le {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R) (x : Pos 3) :
    Fd L R x ^ 2 ≤ 18 * ext R x ^ 2 + 50 * R ^ 2 := by
  have h0 := abs_le.1 (C10.abs_apply_le (x 0) 2)
  have h1 := abs_le.1 (C10.abs_apply_le (x 1) 2)
  have h2 := abs_le.1 (C10.abs_apply_le (x 2) 2)
  have h3 : (‖x 0‖ + ‖x 1‖ + ‖x 2‖) / 3 - R ≤ ext R x := le_max_right _ _
  have h4 : 0 ≤ ext R x := le_max_left _ _
  have h5 : |Fd L R x| ≤ 3 * ext R x + 5 * R := by
    rw [Fd, Fin.sum_univ_three, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [sq_abs] at h6
  nlinarith [sq_nonneg (3 * ext R x - 5 * R)]

/-- **The second moment of the ground states of the trimer is `O(R²)`**, uniformly in `b`. -/
theorem exists_second_moment (h1 : C1_UnionMargins) (hD : IsDimerUnit L g c u f) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b → ∀ Φ : H1State 3, IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
      (∀ s, Integrable fun x => Fd L ((b : ℝ) ^ 8) x ^ 2 * ‖Φ.ψ s x‖ ^ 2) ∧
      ∑ s, ∫ x, Fd L ((b : ℝ) ^ 8) x ^ 2 * ‖Φ.ψ s x‖ ^ 2 ≤ C * ((b : ℝ) ^ 8) ^ 2 := by
  obtain ⟨γ, hγ, b₁, H1⟩ := trimer_margin_of h1 H9_HydrogenUnit_holds hD
  obtain ⟨C, hC, HT⟩ := T1_Tails_holds 3 (46 / 100) (by norm_num) (by norm_num)
  set I : ℝ := 2 * ∫ t in Ioi (0 : ℝ), C * (t ^ 1 * Real.exp (-(1 / C * t))) with hI
  have hI0 : 0 ≤ I := mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity)
  have hb₁ : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
  have hL := hD.pos
  refine ⟨18 * I + 50 + b₁ + L, by positivity, fun b hb Φ hΦ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hR1 : (b : ℝ) ≤ (b : ℝ) ^ 8 := le_self_pow₀ hb1 (by norm_num)
  obtain ⟨hcard, H1⟩ := H1 b (by exact_mod_cast (by linarith : (b₁ : ℝ) ≤ b))
  set R : ℝ := (b : ℝ) ^ 8 with hR
  have hLR : L ≤ R := by linarith
  have hE : 46 / 100 ≤ gsE (3 - 1) (trimer L R) - gsE 3 (trimer L R) := by
    have h2 := H1 2 (46 / 100) ⟨by norm_num, le_rfl⟩
    have h3 : |((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)| = 1 := by norm_num
    rw [h3] at h2
    push_cast at h2
    change _ ≤ gsE 2 (trimer L R) - _
    linarith
  have HT := HT (trimer L R) hcard hE Φ hΦ.1 hΦ.2
  have hgm : Measurable (ext R) := by
    unfold ext
    fun_prop
  have hρ := integrable_rho Φ
  have htail : ∀ a : ℝ, 0 ≤ a → ∫ x in {x | a < ext R x}, rho Φ.ψ x ≤ C * Real.exp (-a / C) := by
    intro a ha
    refine le_trans ?_ (HT a ha)
    rw [← integral_finsetSum _ fun s _ => (integrable_sq3 Φ s).integrableOn]
    refine setIntegral_mono_set hρ.integrableOn (ae_of_all _ (rho_nonneg Φ.ψ))
      (ae_of_all _ fun x hx => ?_)
    have hx1 : a < (‖x 0‖ + ‖x 1‖ + ‖x 2‖) / 3 - R := by
      have hx' : a < max 0 ((‖x 0‖ + ‖x 1‖ + ‖x 2‖) / 3 - R) := hx
      rcases lt_max_iff.1 hx' with h | h
      · exact absurd ha h.not_ge
      · exact h
    have hj : ∃ j, a + R < ‖x j‖ := by
      by_contra hj
      push Not at hj
      linarith [hj 0, hj 1, hj 2]
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, fun y hy => ?_⟩
    have hyR : ‖y‖ ≤ R := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [norm_zero]
        linarith
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · rwa [norm_ax, abs_of_pos hL]
        · rw [Finset.mem_singleton.1 hy, norm_ax, abs_of_nonneg (by linarith)]
    linarith [norm_sub_norm_le (x j) y]
  have hmom := C10.integrable_pow_mul_of_tail hρ (rho_nonneg Φ.ψ) hgm (fun x => le_max_left _ _)
    hC htail 2
  have hle := second_moment_le hρ (rho_nonneg Φ.ψ) hgm (fun x => le_max_left _ _) hC htail
  have hdom : Integrable fun x => 18 * (ext R x ^ 2 * rho Φ.ψ x) + 50 * R ^ 2 * rho Φ.ψ x :=
    (hmom.const_mul 18).add (hρ.const_mul _)
  have hpt : ∀ x, Fd L R x ^ 2 * rho Φ.ψ x
      ≤ 18 * (ext R x ^ 2 * rho Φ.ψ x) + 50 * R ^ 2 * rho Φ.ψ x := fun x => by
    have h2 := mul_le_mul_of_nonneg_right (Fd_sq_le hL hLR x) (rho_nonneg Φ.ψ x)
    linarith
  have hint : ∀ s, Integrable fun x => Fd L R x ^ 2 * ‖Φ.ψ s x‖ ^ 2 := fun s => by
    refine hdom.mono' (((continuous_Fd L R).pow 2).aestronglyMeasurable.mul
      (integrable_sq3 Φ s).1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hpt x)
    exact Finset.single_le_sum (f := fun s => ‖Φ.ψ s x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ s)
  refine ⟨hint, ?_⟩
  rw [← integral_finsetSum _ fun s _ => hint s]
  have h5 : ∫ x, rho Φ.ψ x = 1 := by
    rw [← hΦ.1]
    exact integral_finsetSum _ fun s _ => integrable_sq3 Φ s
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ (hb1.trans hR1)
  calc ∫ x, ∑ s, Fd L R x ^ 2 * ‖Φ.ψ s x‖ ^ 2
      ≤ ∫ x, (18 * (ext R x ^ 2 * rho Φ.ψ x) + 50 * R ^ 2 * rho Φ.ψ x) := by
        refine integral_mono (integrable_finsetSum _ fun s _ => hint s) hdom fun x => ?_
        change ∑ s, Fd L R x ^ 2 * ‖Φ.ψ s x‖ ^ 2 ≤ _
        rw [← Finset.mul_sum]
        exact hpt x
    _ = 18 * (∫ x, ext R x ^ 2 * rho Φ.ψ x) + 50 * R ^ 2 := by
        rw [integral_add (hmom.const_mul 18) (hρ.const_mul _), integral_const_mul,
          integral_const_mul, h5, mul_one]
    _ ≤ 18 * I * R ^ 2 + 50 * R ^ 2 := by
        have h6 : 18 * (∫ x, ext R x ^ 2 * rho Φ.ψ x) ≤ 18 * I := by linarith
        have h7 : 18 * I ≤ 18 * I * R ^ 2 := le_mul_of_one_le_right (by positivity) hR2
        linarith
    _ ≤ _ := by
        have h8 : 0 ≤ (b₁ + L) * R ^ 2 := by positivity
        nlinarith

/-! ## Sum over the labellings -/

/-- `F(x ∘ π) = F(x)`. -/
theorem Fd_comp (L R : ℝ) (π : Equiv.Perm (Fin 3)) (x : Pos 3) : Fd L R (x ∘ π) = Fd L R x := by
  rw [Fd, Fd]
  congr 1
  exact Equiv.sum_comp π fun j => x j 2

/-- The neutral pieces give the same mean of `F`. -/
theorem mean_branch_eq {lab lab' : Fin (2 + 1) → Option (Fin 2)} (h : NeutralLab 2 1 lab)
    (h' : NeutralLab 2 1 lab') (χ : Option (Fin 2) → E3 → ℝ) {Φ : Wavefn 3} (hΦ : Antisymm Φ)
    (L R : ℝ) : mean (branch χ lab' Φ) (Fd L R) = mean (branch χ lab Φ) (Fd L R) := by
  obtain ⟨π, rfl⟩ := h.exists_perm h'
  refine (Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) _ _ fun s => ?_).symm
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => E3) π).symm.integral_comp'
    fun x : Pos 3 => Fd L R x * ‖branch χ (lab ∘ π) Φ (s ∘ π) x‖ ^ 2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h1
  have h2 := branch_comp_perm χ lab hΦ π s x
  have h3 : ‖branch χ (lab ∘ π) Φ (s ∘ π) (x ∘ π)‖ = ‖branch χ lab Φ s x‖ := by
    rw [h2, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  change Fd L R x * ‖branch χ lab Φ s x‖ ^ 2
    = Fd L R (x ∘ π) * ‖branch χ (lab ∘ π) Φ (s ∘ π) (x ∘ π)‖ ^ 2
  rw [Fd_comp, h3]

theorem card_neutral : (Finset.univ.filter (NeutralLab (n := 3) 2 1)).card = 3 := by decide

/-- The mean of `F` in the piece with the electrons `1, 2` at the dimer is `∑_s ∫ W |ψ_s|²`. -/
theorem mean_labP (χ : Option (Fin 2) → E3 → ℝ) (Φ : Wavefn 3) (L R : ℝ) :
    mean (branch χ labP Φ) (Fd L R) = ∑ s, ∫ x, obs L x * ‖polPiece χ R Φ s x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add_right_eq_self (fun x : Pos 3 => Fd L R x * ‖branch χ labP Φ s x‖ ^ 2)
    ![0, 0, ax R]]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : Fd L R (x + ![0, 0, ax R]) = obs L x := by
    rw [vec3, Fd, Fin.sum_univ_three, obs]
    simp [ax]
    ring
  change Fd L R (x + ![0, 0, ax R]) * ‖branch χ labP Φ s (x + ![0, 0, ax R])‖ ^ 2 = _
  rw [h, vec3]
  rfl

/-- `p₃ = - ⟨F⟩_Φ`. -/
theorem dip_eq {R : ℝ} (hL : 0 < L) (hLR : L < R) (Φ : H1State 3) (h1 : Φ.normSq = 1)
    (hi : ∀ s, Integrable fun x => Fd L R x * ‖Φ.ψ s x‖ ^ 2) :
    dip (trimer L R) Φ.ψ 2 = -mean Φ.ψ (Fd L R) := by
  have hne : ∀ a b : ℝ, a ≠ b → ax a ≠ ax b := fun a b hab h => hab (by
    simpa [ax] using congrArg (fun v : E3 => v 2) h)
  have ha0 : (0 : E3) = ax 0 := by
    ext i
    simp [ax]
  have e1 : ∑ y ∈ trimer L R, y 2 = L + R := by
    rw [trimer, Finset.sum_insert, Finset.sum_pair (hne L R hLR.ne)]
    · simp [ax]
    · rw [Finset.mem_insert, Finset.mem_singleton, ha0]
      push Not
      exact ⟨hne 0 L hL.ne, hne 0 R (hL.trans hLR).ne⟩
  have e2 : mean Φ.ψ (fun x => ∑ j, x j 2) = mean Φ.ψ (Fd L R) + (L + R) := by
    have h2 : (L + R) = ∑ s, ∫ x, (L + R) * ‖Φ.ψ s x‖ ^ 2 := by
      simp only [integral_const_mul]
      rw [← Finset.mul_sum]
      have h3 : ∑ s, ∫ x, ‖Φ.ψ s x‖ ^ 2 = 1 := h1
      rw [h3, mul_one]
    rw [mean, mean]
    conv_rhs => rw [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_add (hi s) ((integrable_sq3 Φ s).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Fd]
    ring
  rw [dip, e1, e2]
  ring

/-- `|⟨F⟩_Ψ| ≤ t ‖Ψ‖² + ⟨F²⟩_Ψ / t`. -/
theorem abs_mean_le {Ψ : Wavefn 3} {F : Pos 3 → ℝ} {t : ℝ} (ht : 0 < t)
    (i0 : ∀ s, Integrable fun x => ‖Ψ s x‖ ^ 2) (i1 : ∀ s, Integrable fun x => F x * ‖Ψ s x‖ ^ 2)
    (i2 : ∀ s, Integrable fun x => F x ^ 2 * ‖Ψ s x‖ ^ 2) :
    |mean Ψ F| ≤ t * nSq Ψ + 1 / t * ∑ s, ∫ x, F x ^ 2 * ‖Ψ s x‖ ^ 2 := by
  rw [mean, nSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i0 s).const_mul t) ((i2 s).const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (i1 s).abs
    (((i0 s).const_mul t).add ((i2 s).const_mul _)) fun x => ?_)
  change |F x * ‖Ψ s x‖ ^ 2| ≤ t * ‖Ψ s x‖ ^ 2 + 1 / t * (F x ^ 2 * ‖Ψ s x‖ ^ 2)
  rw [abs_mul, abs_sq, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : |F x| * t ≤ t ^ 2 + F x ^ 2 := by
    nlinarith [sq_nonneg (|F x| - t), sq_abs (F x), abs_nonneg (F x)]
  have h2 : t + 1 / t * F x ^ 2 = (t ^ 2 + F x ^ 2) / t := by
    field_simp
  rw [h2, le_div_iff₀ ht]
  exact h

/-- **The dipole as a sum over the pieces**: `p₃ = -3 ∑_s ∫ W |ψ_s|² + O(b² R⁻⁶)`. -/
theorem exists_dipole (h1 : C1_UnionMargins) (h4 : C4_LocalEquation) (hD : IsDimerUnit L g c u f)
    {A₀ : ℝ} (hA : 0 < A₀) : ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
      ∀ χ, IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
      ∀ Φ : H1State 3, IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
        |dip (trimer L ((b : ℝ) ^ 8)) Φ.ψ 2
          + 3 * ∑ s, ∫ x, obs L x * ‖polPiece χ ((b : ℝ) ^ 8) Φ.ψ s x‖ ^ 2|
          ≤ C * (b : ℝ) ^ 2 / ((b : ℝ) ^ 8) ^ 6 := by
  obtain ⟨C₂, hC₂, H2⟩ := exists_second_moment h1 hD
  obtain ⟨C₄, hC₄, H4⟩ := local_of h4 hD hA
  obtain ⟨D, hDpos, HD⟩ := exp_small hC₄ 108
  have hL := hD.pos
  refine ⟨1 + L + C₂ + C₄ + D, by positivity, fun b hb χ hχ Φ hΦ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hR1 : (b : ℝ) ≤ (b : ℝ) ^ 8 := le_self_pow₀ hb1 (by norm_num)
  obtain ⟨i2, m2⟩ := H2 b (by linarith) Φ hΦ
  obtain ⟨-, H4⟩ := H4 b (by linarith)
  obtain ⟨n4, -⟩ := H4 χ hχ Φ hΦ
  have n4 := n4.trans (HD b hb1)
  set R : ℝ := (b : ℝ) ^ 8 with hR
  have hLR : L < R := by linarith
  have i0 := fun s => integrable_sq3 Φ s
  have i1 : ∀ s, Integrable fun x => Fd L R x * ‖Φ.ψ s x‖ ^ 2 := fun s => by
    refine ((i0 s).add (i2 s)).mono' ((continuous_Fd L R).aestronglyMeasurable.mul (i0 s).1)
      (ae_of_all _ fun x => ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_sq]
    have h5 : |Fd L R x| ≤ 1 + Fd L R x ^ 2 := by
      nlinarith [sq_nonneg (|Fd L R x| - 1), sq_abs (Fd L R x)]
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖Φ.ψ s x‖)
    linarith
  have hanti : Antisymm Φ.ψ := fun π _ s x => Φ.antisymm π s x
  rw [dip_eq hL hLR Φ hΦ.1 i1, mean_eq_sum_branch hχ i1,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (NeutralLab (n := 3) 2 1),
    Finset.sum_congr rfl (fun lab h' => mean_branch_eq (lab := labP) (by decide)
      (Finset.mem_filter.1 h').2 χ hanti L R),
    Finset.sum_const, card_neutral, nsmul_eq_mul, mean_labP]
  set S : ℝ := ∑ s, ∫ x, obs L x * ‖polPiece χ R Φ.ψ s x‖ ^ 2
  set N : ℝ := ∑ lab : Fin 3 → Option (Fin 2) with ¬NeutralLab 2 1 lab,
    mean (branch χ lab Φ.ψ) (Fd L R)
  have e : -(((3 : ℕ) : ℝ) * S + N) + 3 * S = -N := by
    push_cast
    ring
  rw [e, abs_neg]
  have ht : (0 : ℝ) < (b : ℝ) ^ 62 := by positivity
  have hsq : ∑ lab : Fin 3 → Option (Fin 2) with ¬NeutralLab 2 1 lab,
      ∑ s, ∫ x, Fd L R x ^ 2 * ‖branch χ lab Φ.ψ s x‖ ^ 2 ≤ C₂ * R ^ 2 := by
    refine le_trans ?_ m2
    have h5 := mean_eq_sum_branch hχ (Ψ := Φ.ψ) (F := fun x => Fd L R x ^ 2) i2
    simp only [mean] at h5
    rw [h5]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun lab _ _ =>
      Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity
  calc |N| ≤ ∑ lab : Fin 3 → Option (Fin 2) with ¬NeutralLab 2 1 lab,
        |mean (branch χ lab Φ.ψ) (Fd L R)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ lab : Fin 3 → Option (Fin 2) with ¬NeutralLab 2 1 lab,
        ((b : ℝ) ^ 62 * nSq (branch χ lab Φ.ψ)
          + 1 / (b : ℝ) ^ 62 * ∑ s, ∫ x, Fd L R x ^ 2 * ‖branch χ lab Φ.ψ s x‖ ^ 2) := by
      refine Finset.sum_le_sum fun lab _ => abs_mean_le ht (fun s => ?_)
        (fun s => integrable_mul_branch hχ lab (i1 s))
        fun s => integrable_mul_branch (F := fun x => Fd L R x ^ 2) hχ lab (i2 s)
      have h6 := integrable_mul_branch (F := fun _ => 1) hχ lab (s := s) (Ψ := Φ.ψ)
        (by simpa only [one_mul] using i0 s)
      simpa only [one_mul] using h6
    _ ≤ (b : ℝ) ^ 62 * (D / (b : ℝ) ^ 108) + 1 / (b : ℝ) ^ 62 * (C₂ * R ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      gcongr
    _ = (D + C₂) * (b : ℝ) ^ 2 / R ^ 6 := by
      rw [hR]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

end

end C9

end D69N

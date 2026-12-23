module

public import NextOrder.Locality.Upper

/-!
# Lemma 6.2, lower bound at one scale
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ} {Λ : ℝ}

variable {ζ : Pos d → ℝ} {p : ℤ} {n : ℕ} {c : ℝ} {ρ : Pos d → ℝ}

/-- One scale of the lower bound. -/
theorem percell_lower {C : ℝ≥0} (hC : TwoSidedWith d C) (hΛ : 0 < Λ)
    (hρ : IsLatDensity (latt Λ) (cell d Λ) ρ) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ((K ^ 2 - K : ℕ) : ℝ≥0∞) ^ d * bulkOn (cell d Λ) ρ ≤ ENNReal.ofReal (1 + δ) *
      (((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * latInf (latt Λ) ρ) + ENNReal.ofReal (1 + 1 / δ) *
        (((K ^ 2 + K : ℕ) : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (d * (7 / (K * Λ)) ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x))) +
      C * (((K ^ 2 + K : ℕ) : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (1 + δ) * gradOn (cell d Λ) ρ + ENNReal.ofReal (1 + 1 / δ) *
          (ENNReal.ofReal (d * (7 / (K * Λ)) ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x)))) := by
  obtain ⟨ζ, -, hζ, -, -, ζ1, hsum⟩ := exists_boxCuts d hΛ hK
  have hQ := isTiling_latt (d := d) hΛ
  have := hQ.countable
  obtain ⟨D, DP⟩ := hζ.density hΛ hρ hδ
  set R := ENNReal.ofReal (1 + 1 / δ) * (((K ^ 2 + K : ℕ) : ℝ≥0∞) ^ d *
    (ENNReal.ofReal (d * (7 / (K * Λ)) ^ 2) * ∫⁻ x in cell d Λ, ENNReal.ofReal (ρ x))) with hR
  have hN0 : ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.pow_pos hK).ne')
  have hNt : ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  have hδ0 : ENNReal.ofReal (1 + δ) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have m1 : Measurable ζ := hζ.smooth.continuous.measurable
  have b1 : ∀ x, |ζ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hζ.bd x).1]; exact (hζ.bd x).2
  -- the estimate for one family
  have key : latInf (triv d) (fun x => ζ x ^ 2 * ρ x) ≤
      ENNReal.ofReal (1 + δ) * (((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * latInf (latt Λ) ρ) + R := by
    rw [← mul_assoc, ← tsub_le_iff_right,
      ← ENNReal.div_le_iff' (mul_ne_zero hδ0 hN0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNt)]
    refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
    rw [ENNReal.div_le_iff' (mul_ne_zero hδ0 hN0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNt),
      tsub_le_iff_right]
    rcases eq_or_ne (∑' n, dirichlet (g n : Pos d → ℂ)) ⊤ with htop | hfin
    · rw [htop, ENNReal.mul_top (mul_ne_zero hδ0 hN0), top_add]; exact le_top
    have hH : ∀ n, MemH1 (g n : Pos d → ℂ) := fun n =>
      dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top hfin n))
    choose Γ hΓ using hH
    have hb : IsBessel fun p => mulL ζ (orbit (latt Λ) g p) :=
      hg.of_dual_single (mulL ζ) (fun j k => inner_mulL_left _ _ _) fun k => by
        refine (ContinuousLinearMap.le_opNorm _ k).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
        exact norm_mulFn_le zero_le_one (.of_forall fun x => by simpa using b1 x)
    have h1 : latInf (triv d) (fun x => ζ x ^ 2 * ρ x) ≤
        ∑' p, dirichlet (mulR ζ (orbit (latt Λ) g p)) := by
      refine (latInf_le (isBessel_orbit_triv.2 hb) ?_).trans_eq
        (tsum_congr fun p => dirichlet_congr (mulL_ae m1 b1 _))
      filter_upwards [hd, ae_all_iff.2 fun p => mulL_ae m1 b1 (orbit (latt Λ) g p)] with x hx h2
      rw [tsum_orbit_triv]
      simp_rw [h2, mulR, eNorm_mul, mul_pow, ENNReal.tsum_mul_left]
      rw [hx, ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm_sq, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hsm : ∀ a, ContDiff ℝ ∞ fun x => ζ (x + latt Λ a) := fun a =>
      hζ.smooth.comp (contDiff_id.add contDiff_const)
    have h2 : ∀ a n, dirichlet (mulR ζ (orbit (latt Λ) g (a, n))) ≤
        ENNReal.ofReal (1 + δ) *
          (∫⁻ x, ENNReal.ofReal (ζ (x + latt Λ a) ^ 2) * ∑ j, ‖Γ n j x‖ₑ ^ 2) +
        ENNReal.ofReal (1 + 1 / δ) *
          ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ‖orbit (latt Λ) g (a, n) x‖ₑ ^ 2 := fun a n => by
      have m2 : Measurable fun x => ζ (x + latt Λ a) := m1.comp (measurable_add_const _)
      have e1 := shift_mulL m2 (fun x => b1 _) (latt Λ a) (g n)
      simp only [sub_add_cancel] at e1
      rw [← dirichlet_congr (mulL_ae m1 b1 (orbit (latt Λ) g (a, n))), orbit, ← e1, dirichlet_shift,
        dirichlet_congr (mulL_ae m2 (fun x => b1 _) (g n))]
      refine (dirichlet_mulR_le (hsm a) (fun x => b1 _) (fun j x => by
        rw [pd_comp_add]; exact hζ.slope _ _) hδ (hΓ n)).trans (add_le_add le_rfl (le_of_eq ?_))
      congr 1
      have e2 : ∀ x, gradSq (fun y => ζ (y + latt Λ a)) x = gradSq ζ (x + latt Λ a) := fun x =>
        Finset.sum_congr rfl fun j _ => by rw [pd_comp_add]
      simp_rw [e2]
      rw [← lintegral_sub_right_eq_self _ (latt Λ a)]
      refine lintegral_congr_ae ?_
      filter_upwards [shift_ae (latt Λ a) (g n)] with x hx
      rw [hx, sub_add_cancel]
    have h3 : ∑' n, ∑' a, ∫⁻ x, ENNReal.ofReal (ζ (x + latt Λ a) ^ 2) * ∑ j, ‖Γ n j x‖ₑ ^ 2 =
        ((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * ∑' n, dirichlet (g n : Pos d → ℂ) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      have mG : AEMeasurable fun x => ∑ j, ‖Γ n j x‖ₑ ^ 2 :=
        Finset.aemeasurable_fun_sum _ fun j _ =>
        ((hΓ n).memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2
      have mz : ∀ a, AEMeasurable (fun x => ENNReal.ofReal (ζ (x + latt Λ a) ^ 2) *
          ∑ j, ‖Γ n j x‖ₑ ^ 2) := fun a =>
        (((hsm a).continuous.measurable.pow_const 2).ennreal_ofReal.aemeasurable).mul mG
      rw [← lintegral_tsum mz, dirichlet_eq (hΓ n), ← lintegral_finsetSum' _ fun j _ =>
        ((hΓ n).memLp_grad j).aestronglyMeasurable.eNorm.pow_const 2,
        ← lintegral_const_mul' _ _ hNt]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.tsum_mul_right, hsum]
    have h4 : ∑' p, ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ‖orbit (latt Λ) g p x‖ₑ ^ 2 =
        ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ρ x) := by
      rw [← lintegral_tsum fun p => aemeasurable_gradSq_mul hζ.smooth _]
      refine lintegral_congr_ae ?_
      filter_upwards [hd] with x hx
      rw [ENNReal.tsum_mul_left, hx]
    calc latInf (triv d) (fun x => ζ x ^ 2 * ρ x)
        ≤ ∑' p : (Fin d → ℤ) × ℕ, (ENNReal.ofReal (1 + δ) *
          (∫⁻ x, ENNReal.ofReal (ζ (x + latt Λ p.1) ^ 2) * ∑ j, ‖Γ p.2 j x‖ₑ ^ 2) +
        ENNReal.ofReal (1 + 1 / δ) *
          ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ‖orbit (latt Λ) g p x‖ₑ ^ 2) :=
          h1.trans (tsum_le_tsum fun p => h2 p.1 p.2)
      _ = ENNReal.ofReal (1 + δ) * (((K ^ 2 : ℕ) : ℝ≥0∞) ^ d * ∑' n, dirichlet (g n : Pos d → ℂ)) +
          ENNReal.ofReal (1 + 1 / δ) *
            ∫⁻ x, ENNReal.ofReal (gradSq ζ x) * ENNReal.ofReal (ρ x) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, h4, tsum_prod', tsum_comm, h3]
      _ ≤ _ := by
          rw [mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_right (hζ.err_le hΛ hρ) _)
  exact ((le_bulk hΛ hρ ζ1).trans (hC.triv.le D).2).trans
    (add_le_add key (mul_le_mul_right DP _))

end NextOrder.Loc

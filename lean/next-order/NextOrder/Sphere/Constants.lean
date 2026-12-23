module

public import NextOrder.Sphere.Basis
public import NextOrder.Sphere.Duality

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! constants -/

open Real in
theorem integral_om_pow (hd : 1 ≤ d) : ∫ x : Pos d, om x ^ d = 2 ^ d * (π ^ (d / 2 : ℝ) * Gamma (d / 2)) / Gamma d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hG : 0 < Gamma (d : ℝ) := Gamma_pos_of_pos hd0
  -- Gamma d * (1+|x|^2)^(-d) = ∫ t^(d-1) e^{-(1+|x|²) t}
  have h1 (x : Pos d) : ENNReal.ofReal (Gamma d * (1 / (1 + ‖x‖ ^ 2)) ^ (d : ℝ)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) - 1) * rexp (-((1 + ‖x‖ ^ 2) * t))) := by
    have hr : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    have e := integral_rpow_mul_exp_neg_mul_Ioi hd0 hr
    rw [mul_comm, ← e, ofReal_integral_eq_lintegral_ofReal]
    · by_contra hn
      rw [integral_undef hn] at e
      have : 0 < (1 / (1 + ‖x‖ ^ 2)) ^ (d : ℝ) * Gamma d := by positivity
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
      simp only [Pi.zero_apply]; positivity
  have h2 (t : ℝ) (ht : 0 < t) : ∫⁻ x : Pos d, ENNReal.ofReal (t ^ ((d : ℝ) - 1) * rexp (-((1 + ‖x‖ ^ 2) * t))) =
      ENNReal.ofReal (π ^ (d / 2 : ℝ) * (t ^ ((d / 2 : ℝ) - 1) * rexp (-(1 * t)))) := by
    have e := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos d) ht
    rw [finrank_euclideanSpace_fin] at e
    have e2 : ∀ x : Pos d, t ^ ((d : ℝ) - 1) * rexp (-((1 + ‖x‖ ^ 2) * t)) = t ^ ((d : ℝ) - 1) * rexp (-t) * rexp (-t * ‖x‖ ^ 2) := fun x => by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [e2]
    rw [← ofReal_integral_eq_lintegral_ofReal ((Kinetic.Consequences.integrable_gaussian d ht).const_mul _) (.of_forall fun x => by positivity),
      integral_const_mul, e, div_rpow pi_pos.le ht.le]
    congr 1
    have e3 : t ^ ((d : ℝ) - 1) = t ^ ((d / 2 : ℝ) - 1) * t ^ (d / 2 : ℝ) := by rw [← rpow_add ht]; congr 1; ring
    have : t ^ (d / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos ht _).ne'
    rw [e3, one_mul]; field_simp
  have hm : Measurable (Function.uncurry fun (x : Pos d) (t : ℝ) => ENNReal.ofReal (t ^ ((d : ℝ) - 1) * rexp (-((1 + ‖x‖ ^ 2) * t)))) := by
    unfold Function.uncurry; fun_prop
  have h3 : ∫⁻ x : Pos d, ENNReal.ofReal (Gamma d * (1 / (1 + ‖x‖ ^ 2)) ^ (d : ℝ)) = ENNReal.ofReal (π ^ (d / 2 : ℝ) * Gamma (d / 2)) := by
    simp_rw [h1]
    rw [lintegral_lintegral_swap hm.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi h2]
    have e := integral_rpow_mul_exp_neg_mul_Ioi (a := (d / 2 : ℝ)) (r := 1) (by positivity) one_pos
    have hi : Integrable (fun t : ℝ => t ^ ((d / 2 : ℝ) - 1) * rexp (-(1 * t))) (volume.restrict (Set.Ioi 0)) := by
      by_contra hn
      rw [integral_undef hn] at e
      have : 0 < (1 / 1 : ℝ) ^ (d / 2 : ℝ) * Gamma (d / 2) := by positivity
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _), integral_const_mul, e]
    · simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
      simp only [Pi.zero_apply]; positivity
  have h4 (x : Pos d) : om x ^ d = 2 ^ d / Gamma d * (Gamma d * (1 / (1 + ‖x‖ ^ 2)) ^ (d : ℝ)) := by
    have : om x = 2 * (1 / (1 + ‖x‖ ^ 2)) := by unfold om; ring
    rw [rpow_natCast, this, mul_pow]; field_simp
  simp_rw [h4]
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
    (by fun_prop : Measurable fun x : Pos d => Gamma (d : ℝ) * (1 / (1 + ‖x‖ ^ 2)) ^ (d : ℝ)).aestronglyMeasurable, h3,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `L₀ = |B₁|/(2π)^d` -/
noncomputable def L0 (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Pos d) 1) / (2 * Real.pi) ^ d

theorem L0_pos (d : ℕ) : 0 < L0 d := div_pos (ball_pos d) (by positivity)

theorem mom_one_eq : mom (1 : Poly d) = ∫ x : Pos d, om x ^ d := by simp [mom, ev]

theorem L0_mul_mom_one (hd : 1 ≤ d) : L0 d * mom (1 : Poly d) = 2 / (d.factorial : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hv : volume.real (Metric.ball (0 : Pos d) 1) = √Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    exact ENNReal.toReal_ofReal (by positivity)
  have hp : √Real.pi ^ d = Real.pi ^ (d / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hp2 : Real.pi ^ (d / 2 : ℝ) * Real.pi ^ (d / 2 : ℝ) = Real.pi ^ d := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; congr 1; ring
  have hG : Real.Gamma (d / 2 + 1) = d / 2 * Real.Gamma (d / 2) := Real.Gamma_add_one (by positivity)
  have hf : (d.factorial : ℝ) = d * Real.Gamma d := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hd0.ne']
  have g1 : 0 < Real.Gamma (d / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have g2 : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos hd0
  rw [mom_one_eq, integral_om_pow hd, L0, hv, hp, hG, hf, mul_pow]
  field_simp
  linear_combination hp2

theorem mom_X (hd : 2 ≤ d) (i : Fin (d + 1)) : mom (X i : Poly d) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have h1 : (X i : Poly d).IsHomogeneous 1 := isHomogeneous_X ℝ i
  have h := mom_symm hd (euler_of_homogeneous h1) (euler_of_homogeneous (isHomogeneous_one (Fin (d + 1)) ℝ))
  have l1 : lap (X i : Poly d) = 0 := lap_eq_zero (by norm_num) h1
  have l2 : lap (1 : Poly d) = 0 := lap_eq_zero (by norm_num) (isHomogeneous_one _ _)
  rw [l1, l2, sub_zero, sub_zero, mul_one, mul_one, mul_comm (X i), mom_C_mul, mom_C_mul] at h
  have h2 : (lam d (1 : ℕ) - lam d (0 : ℕ)) * mom (X i : Poly d) = 0 := by linarith
  rw [lam_sub] at h2
  refine (mul_eq_zero.1 h2).resolve_left ?_
  have : (0 : ℝ) < d := by exact_mod_cast hd1
  push_cast; ring_nf; positivity

theorem lap_X_sq (i : Fin (d + 1)) : lap (X i ^ 2 : Poly d) = 2 := by
  have h (j : Fin (d + 1)) : pderiv j (pderiv j (X i ^ 2 : Poly d)) = if j = i then 2 else 0 := by
    by_cases hj : j = i
    · subst hj; simp only [pow_two, pderiv_mul, pderiv_X_self, map_add, ite_true, pderiv_one]; ring
    · simp only [pow_two, pderiv_mul, pderiv_X_of_ne (Ne.symm hj), map_add, map_zero, ite_eq_right hj]; ring
  simp only [lap, h]; simp

theorem mom_X_sq (hd : 2 ≤ d) (i : Fin (d + 1)) : (d + 1) * mom (X i ^ 2 : Poly d) = mom (1 : Poly d) := by
  have hd1 : 1 ≤ d := by omega
  have h1 : (X i ^ 2 : Poly d).IsHomogeneous 2 := by simpa using (isHomogeneous_X ℝ i).pow 2
  have h := mom_symm hd (euler_of_homogeneous h1) (euler_of_homogeneous (isHomogeneous_one (Fin (d + 1)) ℝ))
  have l2 : lap (1 : Poly d) = 0 := lap_eq_zero (by norm_num) (isHomogeneous_one _ _)
  have l3 : (2 : Poly d) = C 2 * 1 := by rw [mul_one, map_ofNat]
  rw [lap_X_sq, l2, sub_zero, mul_one, mul_one, mul_comm (X i ^ 2), mom_sub hd1, mom_C_mul, mom_C_mul, l3, mom_C_mul] at h
  unfold lam nu at h
  push_cast at h
  linear_combination (1 / 2) * h

/-- `ρ_∞ = L₀ W^{d/2}` -/
noncomputable def rhoInf (d : ℕ) (x : Pos d) : ℝ := L0 d * om x ^ d

theorem om_sq_eq (x : Pos d) : om x ^ 2 = ev (ww d) x := by
  simp only [ww, pow_two, ev_mul, ev_add, ev_X, zeta_zero]; simp [ev]

theorem mom_ww_one (hd : 2 ≤ d) : mom (ww d) = (d + 2) / (d + 1) * mom (1 : Poly d) := by
  have hd1 : 1 ≤ d := by omega
  have h : ww d = 1 + C 2 * X 0 + X 0 ^ 2 := by unfold ww; simp only [map_ofNat]; ring
  have h2 := mom_X_sq hd 0
  rw [h, mom_add hd1, mom_add hd1, mom_C_mul, mom_X hd, ← h2]
  field_simp; ring

/-- `∫ W ρ_∞` -/
theorem integral_ww_rho (hd : 2 ≤ d) : ∫ x : Pos d, om x ^ 2 * rhoInf d x = (d + 2) / (d + 1) * (2 / d.factorial) := by
  rw [← L0_mul_mom_one (by omega : 1 ≤ d)]
  have : ∀ x : Pos d, om x ^ 2 * rhoInf d x = L0 d * (om x ^ d * ev (ww d) x) := fun x => by rw [← om_sq_eq, rhoInf]; ring
  simp_rw [this]
  rw [integral_const_mul]; change L0 d * mom (ww d) = _
  rw [mom_ww_one hd]; ring

theorem integrable_ww_rho (hd : 2 ≤ d) : Integrable fun x : Pos d => om x ^ 2 * rhoInf d x := by
  have := (integrable_mom (by omega : 1 ≤ d) (ww d)).const_mul (L0 d)
  exact this.congr (.of_forall fun x => by simp only [rhoInf, om_sq_eq]; ring)

theorem rhoInf_pos (x : Pos d) : 0 < rhoInf d x := mul_pos (L0_pos d) (pow_pos (om_pos x) d)

theorem tf_L0 (hd : 1 ≤ d) : tfConst d * L0 d ^ (2 / d : ℝ) = d / (d + 2) := by
  have hv := ball_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [tfConst, L0, Real.div_rpow hv.le (by positivity), Real.rpow_neg hv.le, ← Real.rpow_natCast (2 * Real.pi) d,
    ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hd0.ne']
  have : volume.real (Metric.ball (0 : Pos d) 1) ^ (2 / d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
  norm_num
  field_simp

theorem bulk_rho (hd : 2 ≤ d) : bulk 1 (rhoInf d) = ENNReal.ofReal (d / (d + 1) * (2 / d.factorial)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 (x : Pos d) : ENNReal.ofReal (rhoInf d x) ^ (1 + 2 / d : ℝ) = ENNReal.ofReal (L0 d ^ (2 / d : ℝ) * (om x ^ 2 * rhoInf d x)) := by
    rw [ENNReal.ofReal_rpow_of_pos (rhoInf_pos x)]
    congr 1
    have h0 := om_pos x
    rw [Real.rpow_add (rhoInf_pos x), Real.rpow_one, rhoInf, Real.mul_rpow (L0_pos d).le (by positivity), ← Real.rpow_natCast (om x) d,
      ← Real.rpow_mul h0.le, mul_div_cancel₀ _ hd0.ne']
    norm_num; ring
  have ht := tfConst_pos (by omega : 1 ≤ d)
  have hL := L0_pos d
  rw [bulk]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_ww_rho hd).const_mul _)
    (.of_forall fun x => by have := rhoInf_pos x; have := om_pos x; positivity), integral_const_mul, integral_ww_rho hd,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := tf_L0 (by omega : 1 ≤ d)
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  rw [← mul_assoc, this]; field_simp

theorem sqrt_rho (x : Pos d) : √(rhoInf d x) = √(L0 d) * br (1 + X 0) x := by
  have h0 := om_pos x
  rw [rhoInf, Real.sqrt_mul (L0_pos d).le]
  congr 1
  have h1 : br (1 + X 0 : Poly d) x = om x ^ nu d * om x := by
    simp only [br, ev_add, ev_X, zeta_zero]; simp [ev]
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add_one h0.ne']
  congr 1; unfold nu; ring

theorem weak_rho (hd : 2 ≤ d) : IsWeakGradient (br (1 + X 0 : Poly d)) (pd (br (1 + X 0 : Poly d))) := by
  refine Kinetic.Consequences.isWeakGradient_of_memLp (contDiff_br _) ?_ (fun j => memLp_pd_br hd _ j)
  refine (memLp_om_br (by omega : 1 ≤ d) 1).congr_norm (continuous_br _).aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [br, ev_add, ev_X, zeta_zero]; simp [ev, mul_comm]

theorem isH1Density_rho (hd : 2 ≤ d) : IsH1Density (rhoInf d) := by
  refine ⟨.of_forall fun x => (rhoInf_pos x).le, fun j x => √(L0 d) • pd (br (1 + X 0 : Poly d)) j x, ?_⟩
  simp_rw [sqrt_rho]
  exact (weak_rho hd).const_smul (√(L0 d))

theorem energy_rho (hd : 2 ≤ d) : ∑ j, ∫ x, pd (br (1 + X 0 : Poly d)) j x ^ 2 = d ^ 3 / (4 * (d + 1)) * mom (1 : Poly d) := by
  have hd1 : 1 ≤ d := by omega
  have e0 := euler_of_homogeneous (isHomogeneous_one (Fin (d + 1)) ℝ)
  have e1 := euler_of_homogeneous (isHomogeneous_X ℝ (0 : Fin (d + 1)))
  have l1 : lap (X 0 : Poly d) = 0 := lap_eq_zero (by norm_num) (isHomogeneous_X ℝ (0 : Fin (d + 1)))
  have l2 : lap (1 : Poly d) = 0 := lap_eq_zero (by norm_num) (isHomogeneous_one _ _)
  have f0 := form_br hd e0 (1 + X 0)
  have f1 := form_br hd e1 (1 + X 0)
  have hp (x : Pos d) (j : Fin d) : pd (br (1 + X 0 : Poly d)) j x = pd (br (1 : Poly d)) j x + pd (br (X 0 : Poly d)) j x := by
    have : br (1 + X 0 : Poly d) = fun x => br (1 : Poly d) x + br (X 0 : Poly d) x := funext fun x => br_add _ _ x
    simp only [pd]
    rw [this, fderiv_fun_add ((contDiff_br _).differentiable (by simp) x) ((contDiff_br _).differentiable (by simp) x)]
    rfl
  have h : ∀ j, ∫ x, pd (br (1 + X 0 : Poly d)) j x ^ 2 = (∫ x, pd (br (1 : Poly d)) j x * pd (br (1 + X 0 : Poly d)) j x) +
      ∫ x, pd (br (X 0 : Poly d)) j x * pd (br (1 + X 0 : Poly d)) j x := fun j => by
    have i1 (q : Poly d) : Integrable fun x => pd (br q) j x * pd (br (1 + X 0 : Poly d)) j x :=
      (memLp_pd_br hd q j).integrable_mul (memLp_pd_br hd _ j)
    rw [← integral_add (i1 1) (i1 (X 0))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [pow_two]; nth_rewrite 1 [hp]; ring
  simp_rw [h, Finset.sum_add_distrib, f0, f1, l1, l2, sub_zero]
  have a1 : (C (lam d (0 : ℕ)) * 1 * (1 + X 0) : Poly d) = C (lam d (0 : ℕ)) * (1 + X 0) := by ring
  have a2 : (C (lam d (1 : ℕ)) * X 0 * (1 + X 0) : Poly d) = C (lam d (1 : ℕ)) * (X 0 + X 0 ^ 2) := by ring
  rw [a1, a2, mom_C_mul, mom_C_mul, mom_add hd1, mom_add hd1, mom_X hd, ← mom_X_sq hd 0]
  unfold lam nu; push_cast; field_simp; ring

theorem gradCost_rho (hd : 2 ≤ d) : gradCost (rhoInf d) = ENNReal.ofReal (d ^ 3 / (2 * (d + 1).factorial)) := by
  have h1 : (fun x => √(rhoInf d x)) = fun x => √(L0 d) • br (1 + X 0 : Poly d) x := funext fun x => sqrt_rho x
  have hL := (L0_pos d).le
  rw [gradCost, h1, dirichlet_const_smul, Kinetic.dirichlet_eq (weak_rho hd)]
  simp_rw [lintegral_enorm_sq_eq (memLp_pd_br hd (1 + X 0 : Poly d) _), Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _, energy_rho hd, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, Real.sq_sqrt hL, ← ENNReal.ofReal_mul hL]
  congr 1
  have h := L0_mul_mom_one (by omega : 1 ≤ d)
  have h3 : L0 d * (d ^ 3 / (4 * (d + 1)) * mom (1 : Poly d)) = d ^ 3 / (4 * (d + 1)) * (L0 d * mom (1 : Poly d)) := by ring
  rw [h3, h, Nat.factorial_succ]; push_cast; field_simp; ring

end NextOrder.Sphere

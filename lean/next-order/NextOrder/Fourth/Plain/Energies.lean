module

public import NextOrder.Fourth.Plain.Definitions
public import NextOrder.Fourth.Checks.Gaussian
public import NextOrder.Plain.Energies

/-!
# The energies of `NextOrder/Fourth/Plain/Definitions.lean` are those of the project

* `T_eq`: the kinetic energy of the project, an infimum over operators, in terms of orbitals; the
  set of energies is not empty;
* `Tcell_eq`: the energy per cell; again the set of energies is not empty;
* `one_particle`: `T(ρ) = ∫|∇√ρ|²` exactly, if `∫ρ = 1`;
* `tf_closed`, `L0_closed`, `int_gauss`, `int_gauss_two`: constants and Gaussian integrals.

The proofs were written by the reviewer of the meaning (`reviews/FOURTH-MEANING.md`, appendix).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal Real
open Kinetic (Pos OneBody IsH1Density)
open NextOrder.Plain (dirichlet_eq_ofReal toReal_eq_sInf)

namespace NextOrder.Fourth.Plain

variable {d : ℕ}

/-! ## The energies -/

theorem inner_sum {q : ℕ} (u v : EuclideanSpace ℂ (Fin q)) :
    ∑ s, (starRingEnd ℂ) (u s) * v s = inner ℂ u v := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem norm_sum {q : ℕ} (u : EuclideanSpace ℂ (Fin q)) : ∑ s, ‖u s‖ ^ 2 = ‖u‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq u).symm

theorem weakGrad_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E d → F}
    {D : Fin d → E d → F} (h : MemLp ψ 2) : Kinetic.IsWeakGradient ψ D ↔ WeakGrad ψ D :=
  ⟨fun H k => ⟨H.memLp_grad k, H.integral_eq k⟩, fun H => ⟨h, fun k => (H k).1, fun k => (H k).2⟩⟩

theorem isEnergy_of {q : ℕ} {κ : ℝ} {ρ : E d → ℝ} (γ : Kinetic.Textbook.DensityMatrix d q)
    (hγ : γ.HasDensity ρ) (hf : γ.kinetic ≠ ⊤) : IsEnergy q κ ρ (κ * γ.kinetic.toReal) := by
  classical
  have hd (i : ℕ) : Kinetic.Textbook.dirichlet (γ.ψ i) = Kinetic.dirichlet (γ.ψ i) :=
    Kinetic.Textbook.dirichlet_eq (Lp.memLp _)
  have ht : ∀ i, ENNReal.ofReal (γ.occ i) * Kinetic.Textbook.dirichlet (γ.ψ i) ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top hf (by
      unfold Kinetic.Textbook.DensityMatrix.kinetic
      exact le_tsum (f := fun i => ENNReal.ofReal (γ.occ i) *
        Kinetic.Textbook.dirichlet (γ.ψ i)) i)
  have hG : ∀ i, ∃ G, 0 < γ.occ i → Kinetic.IsWeakGradient (γ.ψ i : E d → _) G := fun i => by
    by_cases hi : 0 < γ.occ i
    · by_contra h
      push Not at h
      have h1 := ht i
      rw [hd, Kinetic.dirichlet_eq_top (fun ⟨G, hG⟩ => (h G).2 hG),
        ENNReal.mul_top (by simpa using hi)] at h1
      exact h1 rfl
    · exact ⟨0, fun h => absurd h hi⟩
  choose G hG using hG
  have hnn : ∀ i, 0 ≤ γ.occ i * ∑ k, ∫ x, ‖G i k x‖ ^ 2 := fun i =>
    mul_nonneg (γ.occ_nonneg i) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hterm : γ.kinetic = ∑' i, ENNReal.ofReal (γ.occ i * ∑ k, ∫ x, ‖G i k x‖ ^ 2) :=
    tsum_congr fun i => by
      rcases (γ.occ_nonneg i).eq_or_lt with h | h
      · simp [← h]
      · rw [hd, dirichlet_eq_ofReal (hG i h), ENNReal.ofReal_mul h.le]
  refine ⟨γ.occ, fun i => γ.ψ i, G, fun i => ⟨γ.occ_nonneg i, γ.occ_le_one i⟩,
    fun i => Lp.memLp _, fun i j => ?_, fun i hi => (weakGrad_iff (Lp.memLp _)).1 (hG i hi), ?_, ?_⟩
  · simp only [inner_sum]
    rw [← L2.inner_def, orthonormal_iff_ite.1 γ.orthonormal i j]
  · filter_upwards [hγ] with x hx
    simpa only [norm_sum] using hx
  · have h2 := ENNReal.hasSum_toReal (hterm ▸ hf)
    rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top, ← hterm] at h2
    simp only [ENNReal.toReal_ofReal (hnn _)] at h2
    simp only [norm_sum]
    refine (h2.mul_left κ).congr_fun fun i => ?_
    ring

theorem exists_of {q : ℕ} {κ : ℝ} (hκ : 0 < κ) {ρ : E d → ℝ}
    (hρ : ∫⁻ x, ENNReal.ofReal (ρ x) ≠ ⊤) {t : ℝ} (h : IsEnergy q κ ρ t) :
    0 ≤ t ∧ ∃ γ : Kinetic.Textbook.DensityMatrix d q, γ.HasDensity ρ ∧
      γ.kinetic = ENNReal.ofReal (κ⁻¹ * t) := by
  obtain ⟨n, ψ, D, hn, hψ, ho, hD, hdens, ht⟩ := h
  simp only [norm_sum] at hdens ht
  simp only [inner_sum] at ho
  have hnn : ∀ i, 0 ≤ n i * ∑ k, ∫ x, ‖D i k x‖ ^ 2 := fun i =>
    mul_nonneg (hn i).1 (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have ht' : HasSum (fun i => n i * ∑ k, ∫ x, ‖D i k x‖ ^ 2) (κ⁻¹ * t) :=
    (ht.mul_left κ⁻¹).congr_fun fun i => by field_simp
  have ht0 : 0 ≤ t := by
    have := mul_nonneg hκ.le (ht'.nonneg hnn)
    rwa [mul_inv_cancel_left₀ hκ.ne'] at this
  refine ⟨ht0, ?_⟩
  let u : ℕ → OneBody d q := fun i => (hψ i).toLp
  have hu : ∀ i, (u i : E d → _) =ᵐ[volume] ψ i := fun i => (hψ i).coeFn_toLp
  have horth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def, ← ho i j]
    refine integral_congr_ae ?_
    filter_upwards [hu i, hu j] with x h1 h2
    rw [h1, h2]
  have hsum : Summable n := by
    have h1 : ∑' i, ENNReal.ofReal (n i) = ∫⁻ x, ENNReal.ofReal (ρ x) := by
      have h2 : ∀ i, ENNReal.ofReal (n i) = ∫⁻ x, ENNReal.ofReal (n i * ‖ψ i x‖ ^ 2) := fun i => by
        have h3 : ∫ x, ‖ψ i x‖ ^ 2 = 1 := by
          have h5 : (((∫ x, ‖ψ i x‖ ^ 2 : ℝ)) : ℂ) = 1 := by
            rw [← (ho i i).trans (ite_eq_left rfl), ← integral_complex_ofReal]
            refine integral_congr_ae (.of_forall fun x => ?_)
            simp only [inner_self_eq_norm_sq_to_K]
            push_cast; rfl
          exact_mod_cast h5
        have hi : Integrable (fun x => ‖ψ i x‖ ^ 2) := (hψ i).integrable_norm_pow (by simp)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (.of_forall fun x => mul_nonneg (hn i).1 (sq_nonneg _)), integral_const_mul, h3, mul_one]
      simp_rw [h2]
      rw [← lintegral_tsum fun i =>
        (show AEMeasurable (fun x => ENNReal.ofReal (n i * ‖ψ i x‖ ^ 2)) volume from
          (((hψ i).aestronglyMeasurable.norm.pow 2).const_mul (n i)).aemeasurable.ennreal_ofReal)]
      refine lintegral_congr_ae ?_
      filter_upwards [hdens] with x hx
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hn i).1 (sq_nonneg _)) hx.summable,
        hx.tsum_eq]
    have h2 := ENNReal.summable_toReal (h1 ▸ hρ)
    simpa only [ENNReal.toReal_ofReal (hn _).1] using h2
  refine ⟨⟨u, n, horth, fun i => (hn i).1, fun i => (hn i).2, hsum⟩, ?_, ?_⟩
  · filter_upwards [hdens, ae_all_iff.2 hu] with x hx h1
    change HasSum (fun i => n i * ‖u i x‖ ^ 2) (ρ x)
    simpa only [h1] using hx
  · change ∑' i, ENNReal.ofReal (n i) * Kinetic.Textbook.dirichlet (u i) = _
    rw [← ht'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn ht'.summable]
    refine tsum_congr fun i => ?_
    rcases (hn i).1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 := (weakGrad_iff (hψ i)).2 (hD i h0)
      have h2 : Kinetic.IsWeakGradient (u i : E d → _) (D i) :=
        ⟨Lp.memLp _, h1.memLp_grad, fun j φ a b => by
          rw [← h1.integral_eq j φ a b]
          refine integral_congr_ae ?_
          filter_upwards [hu i] with x hx
          rw [hx]⟩
      rw [Kinetic.Textbook.dirichlet_eq (Lp.memLp _), dirichlet_eq_ofReal h2,
        ENNReal.ofReal_mul h0.le]

/-- **The kinetic energy of the statement file in terms of orbitals.** -/
theorem T_eq {q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 < κ) {ρ : E d → ℝ}
    (hρ : IsH1Density ρ) :
    κ * (Kinetic.kineticInf q ρ).toReal = T q κ ρ ∧ {t | IsEnergy q κ ρ t}.Nonempty := by
  have hfin : Kinetic.kineticInf q ρ ≠ ⊤ := Kinetic.kineticInf_ne_top hd hq hρ
  have hT := Kinetic.Textbook.T_eq_kineticInf hd hq hρ
  have e : (ENNReal.ofReal κ * Kinetic.kineticInf q ρ).toReal =
      κ * (Kinetic.kineticInf q ρ).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le]
  rw [← e]
  refine toReal_eq_sInf (fun t ht => ?_) fun ε hε => ?_
  · obtain ⟨h0, γ, h1, h2⟩ := exists_of hκ hρ.mass_lt_top.ne ht
    rw [e]
    have h3 : (Kinetic.kineticInf q ρ).toReal ≤ κ⁻¹ * t := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [← hT, ← h2]; exact iInf₂_le γ h1
    calc _ ≤ κ * (κ⁻¹ * t) := by gcongr
      _ = t := mul_inv_cancel_left₀ hκ.ne' t
  · have h1 : Kinetic.Textbook.T q ρ < Kinetic.kineticInf q ρ + ENNReal.ofReal (ε / κ) := by
      rw [hT]; exact ENNReal.lt_add_right hfin (by simpa using div_pos hε hκ)
    simp only [Kinetic.Textbook.T, iInf_lt_iff] at h1
    obtain ⟨γ, h2, h3⟩ := h1
    have h4 : γ.kinetic ≠ ⊤ := h3.ne_top
    refine ⟨_, isEnergy_of γ h2 h4, ?_⟩
    have h5 := (ENNReal.toReal_lt_toReal h4 (by finiteness)).2 h3
    rw [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_ofReal (by positivity)] at h5
    rw [e]
    calc _ < κ * ((Kinetic.kineticInf q ρ).toReal + ε / κ) := by gcongr
      _ = _ := by field_simp

theorem T_one (hd : 1 ≤ d) {ρ : E d → ℝ} (hρ : IsH1Density ρ) : energyT .whole ρ = T 1 1 ρ := by
  rw [← (T_eq hd le_rfl one_pos hρ).1, one_mul]; rfl

theorem T_two {ρ : E 3 → ℝ} (hρ : IsH1Density ρ) : NextOrder.Fourth.Atomic.T ρ = T 2 (1 / 2) ρ := by
  rw [← (T_eq (by norm_num) one_le_two (by norm_num) hρ).1, Checks.Atomic.T_eq,
    NextOrder.AtomicUnits.T, NextOrder.AtomicUnits.TInf, ENNReal.toReal_mul]
  norm_num

/-- **The energy per cell.** -/
theorem Tcell_eq (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) :
    energyT (.periodic Λ) ρ = Tcell Λ ρ ∧ {t | IsEnergyPerCell Λ ρ t}.Nonempty := by
  have e (t : ℝ) : NextOrder.Plain.IsEnergyPerCell Λ ρ t ↔ IsEnergyPerCell Λ ρ t := by
    simp only [NextOrder.Plain.IsEnergyPerCell, IsEnergyPerCell, WeakGrad,
      NextOrder.Plain.IsWeakGradient, Complex.real_smul]
    rfl
  obtain ⟨h1, t, h2⟩ := NextOrder.Plain.Tcell_eq hd h
  exact ⟨by rw [h1, NextOrder.Plain.Tcell, Tcell]; simp only [e], t, (e t).1 h2⟩

/-! ## The constants -/

theorem ball_vol (d : ℕ) (hd : 1 ≤ d) : volume.real (Metric.ball (0 : E d) 1) =
    √π ^ d / Real.Gamma (d / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  exact ENNReal.toReal_ofReal (by positivity)

theorem ball_rpow (d : ℕ) (hd : 1 ≤ d) : volume.real (Metric.ball (0 : E d) 1) ^ (2 / d : ℝ) =
    π / Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) := by
  have hg : 0 < Real.Gamma (1 + d / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [ball_vol d hd, add_comm (d / 2 : ℝ), Real.div_rpow (by positivity) hg.le]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (d : ℝ) * (2 / d) = (2 : ℕ) by
    field_simp; norm_num, Real.rpow_natCast, Real.sq_sqrt Real.pi_pos.le]

/-- `c_TF = 4π d/(d+2) Γ(1+d/2)^{2/d}`. -/
theorem tf_closed (d : ℕ) (hd : 1 ≤ d) : Kinetic.tfConst d =
    4 * π * d / (d + 2) * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ) := by
  have hg : 0 < Real.Gamma (1 + d / 2 : ℝ) ^ (2 / d : ℝ) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  rw [Kinetic.tfConst, Real.rpow_neg measureReal_nonneg, ball_rpow d hd]
  have := Real.pi_pos
  field_simp
  ring

/-- `L₀^{2/d} = 1/(4π Γ(1+d/2)^{2/d})`. -/
theorem L0_closed (d : ℕ) (hd : 1 ≤ d) : L0 d ^ (2 / d : ℝ) =
    1 / (4 * π * Real.Gamma (1 + d / 2) ^ (2 / d : ℝ)) := by
  have hg : 0 < Real.Gamma (1 + d / 2 : ℝ) ^ (2 / d : ℝ) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [L0, Real.div_rpow measureReal_nonneg (by positivity), ball_rpow d hd, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), show (d : ℝ) * (2 / d) = (2 : ℕ) by field_simp; norm_num,
    Real.rpow_natCast]
  have := Real.pi_pos
  field_simp
  ring

/-! ## Gaussian integrals -/

theorem int_gauss (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : E d, Real.exp (-b * ‖x‖ ^ 2) = (π / b) ^ (d / 2 : ℝ) := by
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E d) hb
  simpa using this

theorem int_gauss_two (d : ℕ) (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b) :
    ∫ x : E d, ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) = d / (2 * b) * (π / b) ^ (d / 2 : ℝ) := by
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := integral_fun_norm_addHaar (volume : Measure (E d))
    fun y : ℝ => y ^ 2 * Real.exp (-b * y ^ 2)
  have h2 := integral_fun_norm_addHaar (volume : Measure (E d)) fun y : ℝ => Real.exp (-b * y ^ 2)
  rw [int_gauss d hb] at h2
  rw [h1, h2]
  have e1 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (E d) - 1) • (y ^ 2 * Real.exp (-b * y ^ 2)) =
      ∫ y in Ioi (0 : ℝ), y ^ (d + 1 : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [Real.rpow_two, show (d + 1 : ℝ) = ((d - 1 + 2 : ℕ) : ℝ) by
      rw [show d - 1 + 2 = d + 1 by omega]; push_cast; ring, Real.rpow_natCast]
    ring
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (E d) - 1) • Real.exp (-b * y ^ 2) =
      ∫ y in Ioi (0 : ℝ), y ^ (d - 1 : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [Real.rpow_two, show (d - 1 : ℝ) = ((d - 1 : ℕ) : ℝ) by
      push_cast [Nat.cast_sub hd]; ring, Real.rpow_natCast]
  rw [e1, e2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) hb,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) hb]
  rw [show ((d : ℝ) + 1 + 1) / 2 = d / 2 + 1 by ring, show ((d : ℝ) - 1 + 1) / 2 = d / 2 by ring,
    show -((d : ℝ) + 1 + 1) / 2 = -(d / 2) - 1 by ring,
    show -((d : ℝ) - 1 + 1) / 2 = -(d / 2) by ring,
    Real.Gamma_add_one (by positivity), Real.rpow_sub_one hb.ne']
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp

/-! ## The infimum is the right one: one particle -/

/-- **One particle**: `T(ρ) = ∫|∇√ρ|²` exactly, if `∫ρ = 1`. -/
theorem one_particle {ρ : E d → ℝ} (hρ : IsH1Density ρ)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρ x) = 1) : kineticE .whole ρ = gradE .whole ρ := by
  change Kinetic.kineticInf 1 ρ = Kinetic.gradCost ρ
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ => ?_)
  · let L : ℝ →L[ℝ] EuclideanSpace ℂ (Fin 1) :=
      (NextOrder.Loc.coordOne.symm.toLinearIsometry.toContinuousLinearMap).comp Complex.ofRealCLM
    have hL (t : ℝ) : ‖L t‖ = |t| := by
      change ‖NextOrder.Loc.coordOne.symm (t : ℂ)‖ = _
      rw [LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨G, hG⟩ := hρ.sqrt_memH1
    have hm : MemLp (fun x => L √(ρ x)) 2 (volume : Measure (E d)) := L.comp_memLp' hG.memLp
    let f : OneBody d 1 := hm.toLp
    have hf : f =ᵐ[volume] fun x => L √(ρ x) := hm.coeFn_toLp
    have hw : Kinetic.IsWeakGradient f fun j x => L (G j x) := by
      refine ⟨Lp.memLp _, fun j => L.comp_memLp' (hG.memLp_grad j), fun j φ a b => ?_⟩
      have i1 : Integrable fun x => (fderiv ℝ φ x (EuclideanSpace.single j 1)) • √(ρ x) :=
        MemLp.integrable_mul (p := 2) (q := 2) (((a.continuous_fderiv (by simp)).clm_apply
          continuous_const).memLp_of_hasCompactSupport (b.fderiv_apply ℝ _)) hG.memLp
      have i2 : Integrable fun x => φ x • G j x :=
        MemLp.integrable_mul (p := 2) (q := 2) (a.continuous.memLp_of_hasCompactSupport b)
          (hG.memLp_grad j)
      have e1 := L.integral_comp_comm i1
      have e2 := L.integral_comp_comm i2
      simp only [map_smul] at e1 e2
      rw [e2, ← map_neg, ← hG.integral_eq j φ a b, ← e1]
      refine integral_congr_ae ?_
      filter_upwards [hf] with x hx
      rw [hx]
    have n1 : ‖f‖ ≤ 1 := by
      have h2 : ‖f‖ₑ ^ 2 = 1 := by
        rw [Kinetic.enorm_sq_eq_lintegral, ← h1]
        refine lintegral_congr_ae ?_
        filter_upwards [hf, hρ.nonneg] with x hx h0
        rw [hx, ← ofReal_norm, hL, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, Real.sq_sqrt h0]
      have h3 : ‖f‖ₑ = 1 := by
        rcases le_total ‖f‖ₑ 1 with h | h
        · refine le_antisymm h ?_
          rw [← h2, sq]; exact mul_le_of_le_one_right' h
        · refine le_antisymm ?_ h
          rw [← h2, sq]; exact le_mul_of_one_le_right' h
      rw [← toReal_eNorm, h3]; simp
    have hA := Kinetic.admissible_rankOne n1
    have hA' : Kinetic.Admissible (InnerProductSpace.rankOne ℂ f f) ρ :=
      ⟨hA.nonneg, hA.le_one, hA.traceClass, fun A hA0 => by
        rw [hA.density A hA0]
        refine setLIntegral_congr_fun_ae hA0 ?_
        filter_upwards [hf, hρ.nonneg] with x hx h0 _
        rw [hx, hL, sq_abs, Real.sq_sqrt h0]⟩
    refine (Kinetic.kineticInf_le hA').trans (le_of_eq ?_)
    rw [Kinetic.kinetic_rankOne, Kinetic.dirichlet_eq hw, Kinetic.gradCost, Kinetic.dirichlet_eq hG]
    refine Finset.sum_congr rfl fun j _ => lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, hL, Real.norm_eq_abs]
  · by_cases hk : Kinetic.kinetic γ = ⊤
    · rw [hk]; exact le_top
    · exact (hγ.isH1Density hρ.aemeasurable hρ.nonneg hk).2

end NextOrder.Fourth.Plain

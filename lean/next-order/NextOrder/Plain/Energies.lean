module

public import NextOrder.Plain.Definitions
public import NextOrder.Results.Main
public import Kinetic.Textbook.Main

/-!
# The energies of `NextOrder/Plain/Definitions.lean` are those of the statement file

* `T_eq`: the kinetic energy on the whole space, for every density with `√ρ ∈ H¹(ℝ^d)`;
* `Tcell_eq`: the kinetic energy per cell, for periodic densities;
* `energyB_eq`, `energyP_eq`: the other two energies, in both geometries;
* `regular_iff`, `regularPeriodic_iff`: the two classes of densities;
* `energies_eq`, `energies_cell_eq`: the three energies for the densities of the two classes;
* `expected_iff`, `expectedPeriodic_iff`, `limitPoints_eq`, `limsupExceeds_whole`,
  `limsupExceeds_periodic`: the asymptotic statements with `ε` and `N₀` follow from those of the
  statement file with `=o`, cluster points and `limsup` in the extended real numbers.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace NextOrder.Plain

open Kinetic (Pos OneBody IsH1Density)

variable {d : ℕ}

/-! ## The kinetic energy on the whole space -/

/-- The isometry `ℂ¹ ≃ ℂ`. -/
abbrev coord : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ := NextOrder.Loc.coordOne

theorem coord_apply (v : EuclideanSpace ℂ (Fin 1)) : coord v = v 0 := rfl

theorem inner_oneBody (f g : OneBody d 1) :
    inner ℂ f g = ∫ x, (starRingEnd ℂ) (f x 0) * g x 0 := by
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem memLp_coord {g : E d → EuclideanSpace ℂ (Fin 1)} :
    MemLp g 2 ↔ MemLp (fun x => g x 0) 2 :=
  ⟨fun h => coord.toLinearIsometry.toContinuousLinearMap.comp_memLp' h, fun h =>
    (coord.symm.toLinearIsometry.toContinuousLinearMap.comp_memLp' h).ae_eq
      (.of_forall fun x => coord.symm_apply_apply (g x))⟩

theorem isWeakGradient_iff {f : E d → EuclideanSpace ℂ (Fin 1)}
    {G : Fin d → E d → EuclideanSpace ℂ (Fin 1)} (hf : MemLp f 2) :
    Kinetic.IsWeakGradient f G ↔ IsWeakGradient (fun x => f x 0) fun k x => G k x 0 := by
  have key (φ : E d → ℝ) (g : E d → EuclideanSpace ℂ (Fin 1)) :
      coord (∫ x, φ x • g x) = ∫ x, ((φ x : ℝ) : ℂ) * g x 0 := by
    rw [show coord (∫ x, φ x • g x) = ∫ x, coord (φ x • g x) from
      (ContinuousLinearEquiv.integral_comp_comm coord.toContinuousLinearEquiv _).symm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_smul, Complex.real_smul]
    rfl
  constructor
  · intro h k
    refine ⟨memLp_coord.1 (h.memLp_grad k), fun φ h1 h2 => ?_⟩
    have := congrArg coord (h.integral_eq k φ h1 h2)
    rwa [map_neg, key, key] at this
  · intro h
    refine ⟨hf, fun k => memLp_coord.2 (h k).1, fun k φ h1 h2 => coord.injective ?_⟩
    rw [map_neg, key, key]
    exact (h k).2 φ h1 h2

theorem norm_coord (v : EuclideanSpace ℂ (Fin 1)) : ‖v‖ = ‖v 0‖ := (coord.norm_map v).symm

theorem dirichlet_eq_ofReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E d → F}
    {G : Fin d → E d → F} (h : Kinetic.IsWeakGradient f G) :
    Kinetic.dirichlet f = ENNReal.ofReal (∑ k, ∫ x, ‖G k x‖ ^ 2) := by
  rw [Kinetic.dirichlet_eq h, ENNReal.ofReal_sum_of_nonneg
    fun k _ => integral_nonneg fun x => sq_nonneg _]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi : Integrable (fun x => ‖G k x‖ ^ 2) := (h.memLp_grad k).integrable_norm_pow (by simp)
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem sum_integral_nonneg (D : Fin d → E d → ℂ) : 0 ≤ ∑ k, ∫ x, ‖D k x‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The energy of a density matrix of the first project, if it is finite, is an energy in the sense
of `IsEnergy`. -/
theorem isEnergy_kinetic {ρ : E d → ℝ} (γ : Kinetic.Textbook.DensityMatrix d 1)
    (hγ : γ.HasDensity ρ) (hf : γ.kinetic ≠ ⊤) : IsEnergy ρ γ.kinetic.toReal := by
  classical
  have ht : ∀ i, ENNReal.ofReal (γ.occ i) * Kinetic.Textbook.dirichlet (γ.ψ i) ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top hf (by
      unfold Kinetic.Textbook.DensityMatrix.kinetic
      exact le_tsum (fun i => ENNReal.ofReal (γ.occ i) * Kinetic.Textbook.dirichlet (γ.ψ i)) i)
  have hd (i : ℕ) : Kinetic.Textbook.dirichlet (γ.ψ i) = Kinetic.dirichlet (γ.ψ i) :=
    Kinetic.Textbook.dirichlet_eq (Lp.memLp _)
  have hG : ∀ i, 0 < γ.occ i → ∃ G, Kinetic.IsWeakGradient (γ.ψ i : E d → _) G := fun i hi => by
    by_contra h
    have h1 := ht i
    rw [hd, Kinetic.dirichlet_eq_top h, ENNReal.mul_top (by simpa using hi)] at h1
    exact h1 rfl
  let G : ℕ → Fin d → E d → EuclideanSpace ℂ (Fin 1) :=
    fun i => if h : 0 < γ.occ i then (hG i h).choose else 0
  have hG' : ∀ i, 0 < γ.occ i → Kinetic.IsWeakGradient (γ.ψ i : E d → _) (G i) := fun i hi => by
    simp only [G, hi, dite_true]; exact (hG i hi).choose_spec
  have hterm : ∀ i, ENNReal.ofReal (γ.occ i) * Kinetic.Textbook.dirichlet (γ.ψ i) =
      ENNReal.ofReal (γ.occ i * ∑ k, ∫ x, ‖G i k x 0‖ ^ 2) := fun i => by
    rcases (γ.occ_nonneg i).eq_or_lt with h | h
    · simp [← h]
    · rw [hd, dirichlet_eq_ofReal (hG' i h), ENNReal.ofReal_mul h.le]
      simp only [norm_coord]
  have hnn : ∀ i, 0 ≤ γ.occ i * ∑ k, ∫ x, ‖G i k x 0‖ ^ 2 := fun i =>
    mul_nonneg (γ.occ_nonneg i) (sum_integral_nonneg _)
  refine ⟨γ.occ, fun i x => γ.ψ i x 0, fun i k x => G i k x 0,
    fun i => ⟨γ.occ_nonneg i, γ.occ_le_one i⟩, fun i => memLp_coord.1 (Lp.memLp (γ.ψ i)),
    fun i j => ?_, fun i hi => (isWeakGradient_iff (Lp.memLp _)).1 (hG' i hi), ?_, ?_⟩
  · rw [← inner_oneBody, orthonormal_iff_ite.1 γ.orthonormal i j]
  · filter_upwards [hγ] with x hx
    simpa [norm_coord] using hx
  · have h1 : γ.kinetic = ∑' i, ENNReal.ofReal (γ.occ i * ∑ k, ∫ x, ‖G i k x 0‖ ^ 2) :=
      tsum_congr hterm
    have h2 := ENNReal.hasSum_toReal (h1 ▸ hf)
    rw [h1, ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h2

/-- The occupation numbers in `IsEnergy` are summable, because the mass of `ρ` is finite. -/
theorem summable_occ {ρ : E d → ℝ} (hρ : ∫⁻ x, ENNReal.ofReal (ρ x) ≠ ⊤) {n : ℕ → ℝ}
    {ψ : ℕ → E d → ℂ} (hn : ∀ i, 0 ≤ n i) (hψ : ∀ i, MemLp (ψ i) 2)
    (ho : ∀ i, ∫ x, (starRingEnd ℂ) (ψ i x) * ψ i x = 1)
    (hdens : ∀ᵐ x, HasSum (fun i => n i * ‖ψ i x‖ ^ 2) (ρ x)) : Summable n := by
  have h1 : ∑' i, ENNReal.ofReal (n i) = ∫⁻ x, ENNReal.ofReal (ρ x) := by
    have h2 : ∀ i, ENNReal.ofReal (n i) = ∫⁻ x, ENNReal.ofReal (n i * ‖ψ i x‖ ^ 2) := fun i => by
      have h3 : ∫ x, ‖ψ i x‖ ^ 2 = 1 := by
        have h5 : (((∫ x, ‖ψ i x‖ ^ 2 : ℝ)) : ℂ) = 1 := by
          rw [← ho i, ← integral_complex_ofReal]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact_mod_cast h5
      have hi : Integrable (fun x => ‖ψ i x‖ ^ 2) := (hψ i).integrable_norm_pow (by simp)
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (.of_forall fun x => mul_nonneg (hn i) (sq_nonneg _)), integral_const_mul, h3, mul_one]
    simp_rw [h2]
    rw [← lintegral_tsum fun i =>
      (show AEMeasurable (fun x => ENNReal.ofReal (n i * ‖ψ i x‖ ^ 2)) volume from
        (((hψ i).aestronglyMeasurable.norm.pow 2).const_mul (n i)).aemeasurable.ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [hdens] with x hx
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hn i) (sq_nonneg _)) hx.summable,
      hx.tsum_eq]
  have h2 := ENNReal.summable_toReal (h1 ▸ hρ)
  simpa only [ENNReal.toReal_ofReal (hn _)] using h2

/-- Every energy in the sense of `IsEnergy` is the energy of a density matrix of the first
project. -/
theorem exists_of_isEnergy {ρ : E d → ℝ} (hρ : ∫⁻ x, ENNReal.ofReal (ρ x) ≠ ⊤) {t : ℝ}
    (h : IsEnergy ρ t) : 0 ≤ t ∧ ∃ γ : Kinetic.Textbook.DensityMatrix d 1, γ.HasDensity ρ ∧
      γ.kinetic = ENNReal.ofReal t := by
  obtain ⟨n, ψ, D, hn, hψ, ho, hD, hdens, ht⟩ := h
  have hnn : ∀ i, 0 ≤ n i * ∑ k, ∫ x, ‖D i k x‖ ^ 2 := fun i =>
    mul_nonneg (hn i).1 (sum_integral_nonneg _)
  refine ⟨ht.nonneg hnn, ?_⟩
  let v : ℕ → E d → EuclideanSpace ℂ (Fin 1) := fun i x => coord.symm (ψ i x)
  have hv0 : ∀ i x, v i x 0 = ψ i x := fun i x => coord.apply_symm_apply (ψ i x)
  have hD0 : ∀ i k x, (coord.symm (D i k x)) 0 = D i k x := fun i k x => coord.apply_symm_apply _
  have hv : ∀ i, MemLp (v i) 2 := fun i => memLp_coord.2 (by simpa only [hv0] using hψ i)
  let u : ℕ → OneBody d 1 := fun i => (hv i).toLp
  have hu : ∀ i, (u i : E d → _) =ᵐ[volume] v i := fun i => (hv i).coeFn_toLp
  have horth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_oneBody, ← ho i j]
    refine integral_congr_ae ?_
    filter_upwards [hu i, hu j] with x h1 h2
    rw [h1, h2, hv0, hv0]
  have hsum : Summable n := summable_occ hρ (fun i => (hn i).1) hψ
    (fun i => by simpa using ho i i) hdens
  refine ⟨⟨u, n, horth, fun i => (hn i).1, fun i => (hn i).2, hsum⟩, ?_, ?_⟩
  · filter_upwards [hdens, ae_all_iff.2 hu] with x hx h1
    change HasSum (fun i => n i * ‖u i x‖ ^ 2) (ρ x)
    simpa only [h1, norm_coord, hv0] using hx
  · change ∑' i, ENNReal.ofReal (n i) * Kinetic.Textbook.dirichlet (u i) = _
    rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn ht.summable]
    refine tsum_congr fun i => ?_
    rcases (hn i).1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 : Kinetic.IsWeakGradient (v i) fun k x => coord.symm (D i k x) :=
        (isWeakGradient_iff (hv i)).2 (by simpa only [hv0, hD0] using hD i h0)
      have h2 : Kinetic.IsWeakGradient (u i : E d → _) fun k x => coord.symm (D i k x) :=
        ⟨Lp.memLp _, h1.memLp_grad, fun j φ a b => by
          rw [← h1.integral_eq j φ a b]
          refine integral_congr_ae ?_
          filter_upwards [hu i] with x hx
          rw [hx]⟩
      rw [Kinetic.Textbook.dirichlet_eq (Lp.memLp _), dirichlet_eq_ofReal h2,
        ENNReal.ofReal_mul h0.le]
      simp only [norm_coord, hD0]

/-- The infimum of a set of real numbers and an infimum in `[0,∞]`. -/
theorem toReal_eq_sInf {S : Set ℝ} {m : ℝ≥0∞} (hle : ∀ t ∈ S, m.toReal ≤ t)
    (hex : ∀ ε : ℝ, 0 < ε → ∃ t ∈ S, t < m.toReal + ε) : m.toReal = sInf S ∧ S.Nonempty := by
  obtain ⟨t₁, h₁, -⟩ := hex 1 one_pos
  refine ⟨le_antisymm (le_csInf ⟨t₁, h₁⟩ hle) (le_of_forall_pos_lt_add fun ε hε => ?_), t₁, h₁⟩
  obtain ⟨t, h1, h2⟩ := hex ε hε
  exact (csInf_le ⟨m.toReal, fun t ht => hle t ht⟩ h1).trans_lt h2

/-- `T(ρ)` of the statement file is the elementary one, and the infimum is over a non-empty set. -/
theorem T_eq (hd : 1 ≤ d) {ρ : E d → ℝ} (hρ : IsH1Density ρ) :
    energyT .whole ρ = T ρ ∧ {t | IsEnergy ρ t}.Nonempty := by
  have hfin : Kinetic.kineticInf 1 ρ ≠ ⊤ := Kinetic.kineticInf_ne_top hd le_rfl hρ
  have hT := Kinetic.Textbook.T_eq_kineticInf hd le_rfl hρ (q := 1)
  refine toReal_eq_sInf (fun t ht => ?_) fun ε hε => ?_
  · obtain ⟨h0, γ, h1, h2⟩ := exists_of_isEnergy hρ.mass_lt_top.ne ht
    refine ENNReal.toReal_le_of_le_ofReal h0 ?_
    change Kinetic.kineticInf 1 ρ ≤ _
    rw [← hT, ← h2]
    exact iInf₂_le γ h1
  · have h1 : Kinetic.Textbook.T 1 ρ < Kinetic.kineticInf 1 ρ + ENNReal.ofReal ε := by
      rw [hT]; exact ENNReal.lt_add_right hfin (by simpa using hε)
    simp only [Kinetic.Textbook.T, iInf_lt_iff] at h1
    obtain ⟨γ, h2, h3⟩ := h1
    have h4 : γ.kinetic ≠ ⊤ := h3.ne_top
    refine ⟨_, isEnergy_kinetic γ h2 h4, ?_⟩
    have h5 := (ENNReal.toReal_lt_toReal h4 (by finiteness)).2 h3
    rwa [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_ofReal hε.le] at h5

/-! ## The other two energies -/

theorem cTF_eq (d : ℕ) : Kinetic.tfConst d = cTF d := by
  rw [Kinetic.tfConst, cTF, Real.rpow_neg measureReal_nonneg, div_eq_mul_inv _ (_ ^ _), mul_assoc]

theorem energyB_eq {g : Geom} {ρ : E d → ℝ} (h : InClass g ρ) :
    energyB g ρ = B (g.cell d) ρ := by
  rw [energyB_eq_bulkR h, bulkR, cTF_eq]; rfl

theorem energyP_eq {g : Geom} {ρ : E d → ℝ} (h : InClass g ρ) :
    energyP g ρ = P (g.cell d) ρ := energyP_eq_gradR h

/-! ## The class of densities on the whole space -/

theorem regular_iff {ρ : E d → ℝ} : Regular ρ ↔ InClass .whole ρ := by
  constructor
  · rintro ⟨h1, h2, ⟨M, h3⟩, h4, h5⟩
    refine inClass_whole_of_integrable h1 h2 h3 h4 (h5.const_mul 4) fun x => le_of_eq ?_
    have := (h2 x).ne'
    field_simp
  · intro h
    refine ⟨h.smooth, h.pos, h.geom.1, h.isH1Density.integrable, ?_⟩
    have h1 : ContDiff ℝ 1 ρ := h.smooth.of_le (by simp)
    have hc : Continuous fun x => ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) :=
      ((h1.continuous_fderiv (by simp)).norm.pow 2).div (continuous_const.mul h1.continuous)
        fun x => by have := h.pos x; positivity
    have h2 := h.gradE_ne_top
    rw [gradE_eq_gradOn h, gradOn_eq_lintegral h1 h.pos] at h2
    simp_rw [gradSq_sqrt h1 h.pos] at h2
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => ?_)]
    · have h2' : ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x)) ≠ ⊤ := by
        simpa [Geom.cell] using h2
      exact h2'.lt_top
    · have := h.pos x
      exact div_nonneg (sq_nonneg _) (by positivity)

/-- `ρ_N` belongs to the class again. -/
theorem regular_slowed {ρ : E d → ℝ} (h : Regular ρ) {N : ℝ} (hN : 0 < N) :
    Regular (slowed ρ N) := by
  have ha : N ^ (-(1 / d) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  obtain ⟨h1, h2, ⟨M, h3⟩, h4, h5⟩ := h
  refine ⟨h1.comp (contDiff_const_smul _), fun x => h2 _, ⟨M, fun x => h3 _⟩,
    (integrable_comp_smul_iff volume ρ ha).2 h4, ?_⟩
  have h6 := ((integrable_comp_smul_iff volume _ ha).2 h5).const_mul ((N ^ (-(1 / d) : ℝ)) ^ 2)
  refine h6.congr (.of_forall fun x => ?_)
  have h7 : fderiv ℝ (slowed ρ N) x =
      (N ^ (-(1 / d) : ℝ)) • fderiv ℝ ρ (N ^ (-(1 / d) : ℝ) • x) :=
    fderiv_comp_smul (f := ρ) (x := x) (N ^ (-(1 / d) : ℝ))
  simp only [h7, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, slowed]
  ring

/-- The class is invariant under multiplication by positive constants. -/
theorem regular_const_mul {ρ : E d → ℝ} (h : Regular ρ) {c : ℝ} (hc : 0 < c) :
    Regular fun x => c * ρ x := by
  obtain ⟨h1, h2, ⟨M, h3⟩, h4, h5⟩ := h
  have e2 : ∀ x, fderiv ℝ (fun x => c * ρ x) x = c • fderiv ℝ ρ x :=
    fun x => fderiv_const_mul (h1.differentiable (by simp) x) _
  refine ⟨contDiff_const.mul h1, fun x => mul_pos hc (h2 x),
    ⟨c * M, fun x => mul_le_mul_of_nonneg_left (h3 x) hc.le⟩, h4.const_mul _, ?_⟩
  refine (h5.const_mul c).congr (.of_forall fun x => ?_)
  have h6 := h2 x
  simp only [e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The three energies of a density of the class. -/
theorem energies_eq (hd : 1 ≤ d) {ρ : E d → ℝ} (h : Regular ρ) :
    energyT .whole ρ = T ρ ∧ energyB .whole ρ = B univ ρ ∧ energyP .whole ρ = P univ ρ :=
  have h' := regular_iff.1 h
  ⟨(T_eq hd h'.isH1Density).1, energyB_eq h', energyP_eq h'⟩

theorem ratio_eq (hd : 1 ≤ d) {ρ : E d → ℝ} (h : Regular ρ) {N : ℝ} (hN : 0 < N) :
    ratio .whole ρ N = quotient ρ N := by
  obtain ⟨h1, h2, h3⟩ := energies_eq hd (regular_slowed h hN)
  change (energyT .whole (slowed ρ N) - energyB .whole (slowed ρ N)) /
    energyP .whole (slowed ρ N) = _
  rw [h1, h2, h3]; rfl

/-! ## The energy per cell -/

theorem regularPeriodic_iff {Λ : ℝ} (hΛ : 0 < Λ) {ρ : E d → ℝ} :
    RegularPeriodic Λ ρ ↔ InClass (.periodic Λ) ρ :=
  ⟨fun h => ⟨h.1, h.2.1, hΛ, h.2.2⟩, fun h => ⟨h.smooth, h.pos, h.geom.2⟩⟩

theorem isWeakGradient_iff_complex {f : E d → ℂ} {G : Fin d → E d → ℂ} (hf : MemLp f 2) :
    Kinetic.IsWeakGradient f G ↔ IsWeakGradient f G := by
  constructor
  · intro h k
    exact ⟨h.memLp_grad k, fun φ h1 h2 => by
      simpa [Complex.real_smul] using h.integral_eq k φ h1 h2⟩
  · intro h
    exact ⟨hf, fun k => (h k).1, fun k φ h1 h2 => by
      simpa [Complex.real_smul] using (h k).2 φ h1 h2⟩

theorem inner_Lp (f g : Lp ℂ 2 (volume : Measure (E d))) :
    inner ℂ f g = ∫ x, (starRingEnd ℂ) (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [RCLike.inner_apply, mul_comm]

theorem isBessel_iff {ι : Type*} (g : ι → Lp ℂ 2 (volume : Measure (E d))) :
    Kinetic.IsBessel g ↔ ∀ f : Lp ℂ 2 (volume : Measure (E d)), ∀ s : Finset ι,
      ∑ j ∈ s, ‖inner ℂ (g j) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  refine ⟨fun h f s => h.sum_le s f, fun h f => ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h1 := ENNReal.ofReal_le_ofReal (h f s)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h1
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h1

/-- An energy in the sense of `IsEnergyPerCell` is not smaller than the infimum of the statement
file. -/
theorem kineticE_le_of_isEnergyPerCell (hd : 1 ≤ d) {Λ : ℝ} {ρ : E d → ℝ}
    (h : InClass (.periodic Λ) ρ) {t : ℝ} (ht : IsEnergyPerCell Λ ρ t) :
    (kineticE (.periodic Λ) ρ).toReal ≤ t := by
  obtain ⟨g, D, hg, hB, hdens, ht⟩ := ht
  have hnn : ∀ n, 0 ≤ ∑ k, ∫ x, ‖D n k x‖ ^ 2 := fun n => sum_integral_nonneg _
  refine ENNReal.toReal_le_of_le_ofReal (ht.nonneg hnn) ?_
  let u : ℕ → Lp ℂ 2 (volume : Measure (E d)) := fun n => (hg n).1.toLp
  have hu : ∀ n, (u n : E d → ℂ) =ᵐ[volume] g n := fun n => (hg n).1.coeFn_toLp
  have ho : ∀ p : (Fin d → ℤ) × ℕ, (orbit (latt Λ) u p : E d → ℂ)
      =ᵐ[volume] fun x => g p.2 (x - latticeVector Λ p.1) := fun p => by
    have h1 := Kinetic.shift_ae (latt Λ p.1) (u p.2)
    have h2 := (measurePreserving_sub_right (volume : Measure (E d))
      (latticeVector Λ p.1)).quasiMeasurePreserving.ae_eq_comp (hu p.2)
    filter_upwards [h1, h2] with x h3 h4
    exact h3.trans h4
  rw [kineticE_periodic hd h, latInf]
  refine (iInf₂_le u ?_).trans ((iInf_le _ ?_).trans_eq ?_)
  · refine (isBessel_iff _).2 fun f s => ?_
    rw [Kinetic.norm_sq_eq_integral f]
    refine le_of_eq_of_le ?_ (hB f (Lp.memLp f) s)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_Lp]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [ho p] with x hx
    rw [hx]
  · filter_upwards [hdens, ae_all_iff.2 ho] with x h1 h2
    rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable]
    refine tsum_congr fun p => ?_
    rw [h2 p, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn ht.summable]
    refine tsum_congr fun n => ?_
    have h1 := (isWeakGradient_iff_complex (hg n).1).2 (hg n).2
    have h2 : Kinetic.IsWeakGradient (u n : E d → ℂ) (D n) :=
      ⟨Lp.memLp _, h1.memLp_grad, fun j φ a b => by
        rw [← h1.integral_eq j φ a b]
        refine integral_congr_ae ?_
        filter_upwards [hu n] with x hx
        rw [hx]⟩
    exact dirichlet_eq_ofReal h2

/-- An almost optimal family of orbitals gives an energy in the sense of `IsEnergyPerCell`. -/
theorem exists_isEnergyPerCell_lt (hd : 1 ≤ d) {Λ : ℝ} {ρ : E d → ℝ}
    (h : InClass (.periodic Λ) ρ) (hfin : kineticE (.periodic Λ) ρ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, IsEnergyPerCell Λ ρ t ∧ t < (kineticE (.periodic Λ) ρ).toReal + ε := by
  have h1 : latInf (latt Λ) ρ < kineticE (.periodic Λ) ρ + ENNReal.ofReal ε := by
    rw [← kineticE_periodic hd h]; exact ENNReal.lt_add_right hfin (by simpa using hε)
  simp only [latInf, iInf_lt_iff] at h1
  obtain ⟨u, hB, hdens, h3⟩ := h1
  have h4 : ∑' n, Kinetic.dirichlet (u n : E d → ℂ) ≠ ⊤ := h3.ne_top
  have hG : ∀ n, ∃ G, Kinetic.IsWeakGradient (u n : E d → ℂ) G := fun n => by
    by_contra hn
    exact ne_top_of_le_ne_top h4 (le_tsum (fun n => Kinetic.dirichlet (u n : E d → ℂ)) n)
      (Kinetic.dirichlet_eq_top hn)
  choose G hG using hG
  have hnn : ∀ n, 0 ≤ ∑ k, ∫ x, ‖G n k x‖ ^ 2 := fun n => sum_integral_nonneg _
  have ho : ∀ p : (Fin d → ℤ) × ℕ, (orbit (latt Λ) u p : E d → ℂ)
      =ᵐ[volume] fun x => u p.2 (x - latticeVector Λ p.1) := fun p =>
    Kinetic.shift_ae (latt Λ p.1) (u p.2)
  have e : ∑' n, Kinetic.dirichlet (u n : E d → ℂ) =
      ∑' n, ENNReal.ofReal (∑ k, ∫ x, ‖G n k x‖ ^ 2) :=
    tsum_congr fun n => dirichlet_eq_ofReal (hG n)
  refine ⟨(∑' n, Kinetic.dirichlet (u n : E d → ℂ)).toReal, ⟨fun n => u n, G,
    fun n => ⟨Lp.memLp _, (isWeakGradient_iff_complex (Lp.memLp _)).1 (hG n)⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf s
    have h5 := (isBessel_iff _).1 hB hf.toLp s
    rw [Kinetic.norm_sq_eq_integral, integral_congr_ae (g := fun x => ‖f x‖ ^ 2) (by
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx])] at h5
    refine le_of_eq_of_le ?_ h5
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_Lp]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [ho p, hf.coeFn_toLp] with x h6 h7
    rw [h6, h7]
  · filter_upwards [hdens, ae_all_iff.2 ho] with x h5 h6
    simp only [h6] at h5
    have h7 : ∑' p : (Fin d → ℤ) × ℕ, ENNReal.ofReal (‖u p.2 (x - latticeVector Λ p.1)‖ ^ 2) =
        ENNReal.ofReal (ρ x) := by
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h5
    have h8 := ENNReal.hasSum_toReal (h7 ▸ ENNReal.ofReal_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, h7,
      ENNReal.toReal_ofReal (h.pos x).le] at h8
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h8
  · have h5 := ENNReal.hasSum_toReal (e ▸ h4)
    rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, ← e] at h5
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h5
  · have h5 := (ENNReal.toReal_lt_toReal h4 (by finiteness)).2 h3
    rwa [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_ofReal hε.le] at h5

/-- `T(ρ)` per cell of the statement file is the elementary one, and the infimum is over a non-empty
set. -/
theorem Tcell_eq (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) :
    energyT (.periodic Λ) ρ = Tcell Λ ρ ∧ {t | IsEnergyPerCell Λ ρ t}.Nonempty :=
  toReal_eq_sInf (fun _ ht => kineticE_le_of_isEnergyPerCell (by omega) h ht) fun _ hε =>
    exists_isEnergyPerCell_lt (by omega) h ((finiteEnergies d hd).2 _ ρ h).1 hε

/-- The three energies per cell of a density of the class. -/
theorem energies_cell_eq (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) :
    energyT (.periodic Λ) ρ = Tcell Λ ρ ∧ energyB (.periodic Λ) ρ = B (cell d Λ) ρ ∧
      energyP (.periodic Λ) ρ = P (cell d Λ) ρ :=
  ⟨(Tcell_eq hd h).1, energyB_eq h, energyP_eq h⟩

theorem inClass_slowed {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) {N : ℝ} (hN : 0 < N) :
    InClass (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) := by
  have hs : 0 < N ^ (1 / d : ℝ) := Real.rpow_pos_of_pos hN _
  refine ⟨h.smooth.comp (contDiff_const_smul _), fun x => h.pos _, mul_pos hs h.geom.1,
    fun k x => ?_⟩
  have h2 : N ^ (-(1 / d) : ℝ) • latticeVec (d := d) (N ^ (1 / d : ℝ) * Λ) k = latticeVec Λ k := by
    ext i
    simp only [latticeVec, PiLp.smul_apply, smul_eq_mul]
    rw [Real.rpow_neg hN.le]
    field_simp
  change ρ (N ^ (-(1 / d) : ℝ) • (x + latticeVec (N ^ (1 / d : ℝ) * Λ) k)) = _
  rw [smul_add, h2]
  exact h.geom.2 k _

theorem ratio_periodic_eq (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) {N : ℝ}
    (hN : 0 < N) : ratio (.periodic Λ) ρ N = quotientPeriodic Λ ρ N := by
  obtain ⟨h1, h2, h3⟩ := energies_cell_eq hd (inClass_slowed h hN)
  change (energyT (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) -
    energyB (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N)) /
      energyP (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) = _
  rw [h1, h2, h3]; rfl

/-! ## The asymptotic statements -/

theorem P_nonneg (A : Set (E d)) {ρ : E d → ℝ} (h : ∀ x, 0 < ρ x) : 0 ≤ P A ρ :=
  integral_nonneg fun x => by have := h x; positivity

/-- `=o` with an explicit `ε`, for functions that are known for `N > 0` only. -/
theorem isLittleO_iff_of_pos {f p f' p' : ℝ → ℝ} (h1 : ∀ N, 0 < N → f N = f' N)
    (h2 : ∀ N, 0 < N → p N = p' N) (h3 : ∀ N, 0 < N → 0 ≤ p' N) :
    f =o[atTop] p ↔ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → |f' N| ≤ ε * p' N := by
  rw [Asymptotics.isLittleO_iff]
  refine forall_congr' fun ε => forall_congr' fun hε => ?_
  have key : ∀ N : ℝ, 0 < N → (‖f N‖ ≤ ε * ‖p N‖ ↔ |f' N| ≤ ε * p' N) := fun N hN => by
    rw [h1 N hN, h2 N hN, Real.norm_eq_abs, Real.norm_of_nonneg (h3 N hN)]
  rw [eventually_atTop]
  constructor
  · rintro ⟨N₀, H⟩
    exact ⟨max N₀ 1, fun N hN => (key N (by linarith [le_max_right N₀ 1])).1
      (H N ((le_max_left _ _).trans hN))⟩
  · rintro ⟨N₀, H⟩
    exact ⟨max N₀ 1, fun N hN => (key N (by linarith [le_max_right N₀ 1])).2
      (H N ((le_max_left _ _).trans hN))⟩

theorem expected_iff (hd : 1 ≤ d) {ρ : E d → ℝ} (h : Regular ρ) :
    ExpectedTerm .whole ρ ↔ Expected ρ := by
  refine isLittleO_iff_of_pos
    (f' := fun N => T (slowed ρ N) - B univ (slowed ρ N) - β d * P univ (slowed ρ N))
    (p' := fun N => P univ (slowed ρ N)) (fun N hN => ?_) (fun N hN => ?_) fun N hN => ?_
  · obtain ⟨h1, h2, h3⟩ := energies_eq hd (regular_slowed h hN)
    change energyT .whole (slowed ρ N) - energyB .whole (slowed ρ N) -
      expectedCoeff d * energyP .whole (slowed ρ N) = _
    rw [h1, h2, h3]; rfl
  · exact (energies_eq hd (regular_slowed h hN)).2.2
  · exact P_nonneg _ (regular_slowed h hN).2.1

theorem expectedPeriodic_iff (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ) :
    ExpectedTerm (.periodic Λ) ρ ↔ ExpectedPeriodic Λ ρ := by
  refine isLittleO_iff_of_pos
    (f' := fun N => Tcell (N ^ (1 / d : ℝ) * Λ) (slowed ρ N) -
      B (cell d (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) -
        β d * P (cell d (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N))
    (p' := fun N => P (cell d (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N))
    (fun N hN => ?_) (fun N hN => ?_) fun N hN => ?_
  · obtain ⟨h1, h2, h3⟩ := energies_cell_eq hd (inClass_slowed h hN)
    change energyT (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) -
      energyB (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) -
        expectedCoeff d * energyP (.periodic (N ^ (1 / d : ℝ) * Λ)) (slowed ρ N) = _
    rw [h1, h2, h3]; rfl
  · exact (energies_cell_eq hd (inClass_slowed h hN)).2.2
  · exact P_nonneg _ (inClass_slowed h hN).pos

/-- The limit points as limits along sequences. -/
theorem setOf_mapClusterPt_eq {f q : ℝ → ℝ} (h : ∀ N, 0 < N → f N = q N) :
    {L | MapClusterPt L atTop f} = limitPoints q := by
  ext L
  constructor
  · intro hL
    have h1 : ∀ n : ℕ, ∃ N : ℝ, (n : ℝ) + 1 ≤ N ∧ dist (f N) L < 1 / ((n : ℝ) + 1) := by
      intro n
      have h2 := (mapClusterPt_iff_frequently.1 hL) (Metric.ball L (1 / ((n : ℝ) + 1)))
        (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨N, h3, h4⟩ := (h2.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
      exact ⟨N, h4, h3⟩
    choose u hu1 hu2 using h1
    refine ⟨u, tendsto_atTop_mono (fun n => (by linarith [hu1 n] : (n : ℝ) ≤ u n))
      tendsto_natCast_atTop_atTop, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : 0 < u n := by linarith [hu1 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [← h _ h0]
    exact (hu2 n).le
  · rintro ⟨u, h1, h2⟩
    have h3 : Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
      refine h2.congr' ?_
      filter_upwards [h1.eventually_gt_atTop 0] with n hn
      exact (h _ hn).symm
    exact h3.mapClusterPt.of_comp h1

theorem limitPoints_eq (hd : 1 ≤ d) {ρ : E d → ℝ} (h : Regular ρ) :
    LimitPoints .whole ρ = limitPoints (quotient ρ) :=
  setOf_mapClusterPt_eq fun _ hN => ratio_eq hd h hN

/-- `b < limsup` in the extended real numbers, in elementary terms. -/
theorem limsupExceeds_of_lt {f q : ℝ → ℝ} (h : ∀ N, 0 < N → f N = q N) {b : ℝ}
    (hl : (b : EReal) < limsup (fun N => ((f N : ℝ) : EReal)) atTop) : LimsupExceeds q b := by
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hl
  refine ⟨c, EReal.coe_lt_coe_iff.1 h1, fun N₀ => ?_⟩
  have h3 := frequently_lt_of_lt_limsup (by isBoundedDefault) h2
  obtain ⟨N, h4, h5⟩ := (h3.and_eventually (eventually_ge_atTop (max N₀ 1))).exists
  refine ⟨N, (le_max_left _ _).trans h5, ?_⟩
  rw [← h N (by linarith [le_max_right N₀ 1])]
  exact EReal.coe_lt_coe_iff.1 h4

theorem limsupExceeds_whole (hd : 1 ≤ d) {ρ : E d → ℝ} (h : Regular ρ)
    (hl : ((expectedCoeff d : ℝ) : EReal) < limsupRatio .whole ρ) :
    LimsupExceeds (quotient ρ) (β d) :=
  limsupExceeds_of_lt (fun _ hN => ratio_eq hd h hN) hl

theorem limsupExceeds_periodic (hd : 2 ≤ d) {Λ : ℝ} {ρ : E d → ℝ} (h : InClass (.periodic Λ) ρ)
    (hl : ((expectedCoeff d : ℝ) : EReal) < limsupRatio (.periodic Λ) ρ) :
    LimsupExceeds (quotientPeriodic Λ ρ) (β d) :=
  limsupExceeds_of_lt (fun _ hN => ratio_periodic_eq hd h hN) hl

end NextOrder.Plain

/-
Kinetic energy at prescribed density: finite orthonormal families, the setting of [F].
Everything in this file is proved; nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Factorization
public import Kinetic.Sanity.Orbitals

/-!
# The Hoffmann-Ostenhof inequality and the question of [F] for orthonormal functions

1. **Hoffmann-Ostenhof inequality** (LLS (16), p. 9): if `ρ = ∑ |ψ_n|²` with finite mass and finite
   energy, then `√ρ ∈ H¹` and `∫ |∇√ρ|² ≤ ∑ ∫ |∇ψ_n|²` (`isH1Density_of_columns`).  For an admissible
   operator this is `P ≤ Tr (-Δ) γ` (`Admissible.isH1Density`).
2. `FrankBound d` is the question of [F], p. 7, in the notation of that paper: orthonormal functions
   `u_1, …, u_N` in `H¹(ℝ^d)`, no spin, no operators, and no assumption on `√ρ`.
3. **`LowerBound d` implies `FrankBound d`** (`FrankBound.of_lowerBound`).

These are implications.  No headline and no `FrankBound d` is proved here.  [F] and LLS are the papers
named in `Kinetic/Statement.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Kinetic

/-! ## The Hoffmann-Ostenhof inequality -/

section HO

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- `|‖a‖ - ‖b‖|² ≤ ∑ ‖a_n - b_n‖²` in `ℓ²`. -/
theorem sqrt_sub_sqrt_le {ι : Type*} {a b : ι → K} {A B : ℝ}
    (ha : HasSum (fun n => ‖a n‖ ^ 2) A) (hb : HasSum (fun n => ‖b n‖ ^ 2) B) :
    ‖((√A : ℝ) : ℂ) - ((√B : ℝ) : ℂ)‖ₑ ^ 2 ≤ ∑' n, ‖a n - b n‖ₑ ^ 2 := by
  have mem {c : ι → K} {C : ℝ} (hc : HasSum (fun n => ‖c n‖ ^ 2) C) :
      Memℓp c 2 := by
    refine memℓp_gen ?_
    simpa using hc.summable
  have nrm {c : ι → K} {C : ℝ} (hc : HasSum (fun n => ‖c n‖ ^ 2) C) :
      ‖(⟨c, mem hc⟩ : lp (fun _ : ι => K) 2)‖ = √C := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [Real.sqrt_eq_rpow]
    exact congrArg (fun r : ℝ => r ^ (1 / 2 : ℝ)) hc.tsum_eq
  set a' : lp (fun _ : ι => K) 2 := ⟨a, mem ha⟩ with ha'
  set b' : lp (fun _ : ι => K) 2 := ⟨b, mem hb⟩ with hb'
  have h1 := abs_norm_sub_norm_le a' b'
  rw [ha', hb', nrm ha, nrm hb, ← ha', ← hb'] at h1
  have h2 : HasSum (fun n => ‖a n - b n‖ ^ 2) (‖a' - b'‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by norm_num) (a' - b')
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at this
    exact this
  rw [← Complex.ofReal_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
    Real.norm_eq_abs]
  calc ENNReal.ofReal (|√A - √B| ^ 2) ≤ ENNReal.ofReal (‖a' - b'‖ ^ 2) := by gcongr
    _ = ∑' n, ‖a n - b n‖ₑ ^ 2 := by
      rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h2.summable]
      refine tsum_congr fun n => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Hoffmann-Ostenhof inequality** for a finite or countable family, not necessarily orthogonal:
`√ρ ∈ H¹` and `∫ |∇√ρ|² ≤ ∑ ∫ |∇ψ_n|²` for `ρ = ∑ |ψ_n|²`. -/
theorem isH1Density_of_columns {ι : Type*} [Countable ι]
    {ψ : ι → Lp K 2 (volume : Measure (Pos d))} {ρ : Pos d → ℝ}
    (hρ : ∀ᵐ x, HasSum (fun n => ‖ψ n x‖ ^ 2) (ρ x))
    (hmass : ∑' n, ‖ψ n‖ₑ ^ 2 ≠ ⊤) (hkin : ∑' n, dirichlet (ψ n : Pos d → K) ≠ ⊤) :
    IsH1Density ρ ∧ gradCost ρ ≤ ∑' n, dirichlet (ψ n : Pos d → K) := by
  have hnn : ∀ᵐ x, 0 ≤ ρ x := hρ.mono fun x hx => hx.nonneg fun _ => by positivity
  have hE : ∀ᵐ x, ENNReal.ofReal (ρ x) = ∑' n, ‖ψ n x‖ₑ ^ 2 := by
    filter_upwards [hρ] with x hx
    rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hx.summable]
    exact tsum_congr fun n => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hme (n : ι) : AEMeasurable (fun x => ‖ψ n x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable (ψ n)).eNorm.pow_const 2
  have hρm : AEMeasurable ρ := by
    have h1 : AEMeasurable (fun x => (∑' n, ‖ψ n x‖ₑ ^ 2).toReal) volume :=
      (AEMeasurable.tsum hme).ennreal_toReal
    refine h1.congr ?_
    filter_upwards [hE, hnn] with x h2 h3
    rw [← h2, ENNReal.toReal_ofReal h3]
  have hs : MemLp (fun x => ((√(ρ x) : ℝ) : ℂ)) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => ((√(ρ x) : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp_aemeasurable hρm.sqrt).aestronglyMeasurable
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.2 hmass)
    simp_rw [enorm_sq_eq_lintegral]
    rw [← lintegral_tsum hme]
    refine lintegral_congr_ae ?_
    filter_upwards [hE, hnn] with x h2 h3
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [enorm_sqrt_sq h3, h2]
  have hH (n : ι) : MemH1 (ψ n : Pos d → K) :=
    dirichlet_lt_top_iff.1 (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top hkin n))
  choose D hD using fun n => (hH n).exists_grad
  have hkin' : ∑' n, dirichlet (ψ n : Pos d → K) = ∑ j, ∑' n, ‖D n j‖ₑ ^ 2 := by
    simp_rw [fun n => dirichlet_eq (hD n), ← enorm_sq_eq_lintegral]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  have hfin (j : Fin d) : ∑' n, ‖D n j‖ₑ ^ 2 ≠ ⊤ := fun h =>
    hkin (hkin'.trans (ENNReal.sum_eq_top.2 ⟨j, Finset.mem_univ j, h⟩))
  have key (j : Fin d) : ∃ g : Lp ℂ 2 (volume : Measure (Pos d)),
      HasWeakDeriv (hs.toLp _) g (EuclideanSpace.single j 1) ∧ ‖g‖ₑ ^ 2 ≤ ∑' n, ‖D n j‖ₑ ^ 2 := by
    set c := ∑' n, ‖D n j‖ₑ ^ 2 with hc
    obtain ⟨g, h1, h2⟩ := exists_hasWeakDeriv_of_translate_le (hs.toLp _)
      (EuclideanSpace.single j 1 : Pos d) (√c.toReal) fun t ht => by
        have h3 : ‖translate (t • (EuclideanSpace.single j 1 : Pos d)) (hs.toLp _) - hs.toLp _‖ₑ ^ 2 ≤
            ENNReal.ofReal (t ^ 2) * c := by
          set e : Pos d := t • EuclideanSpace.single j 1 with he
          have hq := (measurePreserving_add_right (volume : Measure (Pos d)) e).quasiMeasurePreserving
          have h4 : ∀ᵐ x, ∀ n, (translate e (ψ n) - ψ n : Lp K 2 volume) x = ψ n (x + e) - ψ n x := by
            rw [ae_all_iff]
            intro n
            filter_upwards [Lp.coeFn_sub (translate e (ψ n)) (ψ n), translate_ae e (ψ n)] with x a1 a2
            rw [a1, Pi.sub_apply, a2]
          calc _ = ∫⁻ x, ‖(translate e (hs.toLp _) - hs.toLp _ : Lp ℂ 2 volume) x‖ₑ ^ 2 := enorm_sq_eq_lintegral _
            _ ≤ ∫⁻ x, ∑' n, ‖(translate e (ψ n) - ψ n : Lp K 2 volume) x‖ₑ ^ 2 := by
              refine lintegral_mono_ae ?_
              filter_upwards [Lp.coeFn_sub (translate e (hs.toLp _)) (hs.toLp _),
                translate_ae e (hs.toLp _), hs.coeFn_toLp, hq.ae_eq_comp hs.coeFn_toLp, hρ,
                hq.ae hρ, h4] with x a1 a2 a3 a4 a5 a6 a7
              simp only [Function.comp_apply] at a4
              rw [a1, Pi.sub_apply, a2, a3, a4]
              simp_rw [a7]
              exact sqrt_sub_sqrt_le a6 a5
            _ = ∑' n, ‖translate e (ψ n) - ψ n‖ₑ ^ 2 := by
              rw [lintegral_tsum fun n => (Lp.aestronglyMeasurable _).eNorm.pow_const 2]
              exact tsum_congr fun n => (enorm_sq_eq_lintegral _).symm
            _ ≤ ∑' n, ENNReal.ofReal (t ^ 2) * ‖D n j‖ₑ ^ 2 := by
              refine tsum_le_tsum fun n => ?_
              have hw : HasWeakDeriv (ψ n) ((t • D n j : Lp K 2 (volume : Measure (Pos d)))) e := by
                intro φ b1 b2
                rw [(isWeakGradient_iff_hasWeakDeriv.1 (hD n) j).smul_dir t φ b1 b2]
                congr 1
                exact integral_congr_ae (by
                  filter_upwards [Lp.coeFn_smul t (D n j)] with x hx
                  rw [hx]; rfl)
              have h5 := norm_translate_sub_le hw
              rw [norm_smul, Real.norm_of_nonneg ht.le] at h5
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
                ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
                ← mul_pow]
              gcongr
            _ = _ := ENNReal.tsum_mul_left
        have h6 : ‖translate (t • (EuclideanSpace.single j 1 : Pos d)) (hs.toLp _) - hs.toLp _‖ ^ 2 ≤
            t ^ 2 * c.toReal := by
          have := ENNReal.toReal_mono (by finiteness [hfin j]) h3
          rwa [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)] at this
        refine (Real.le_sqrt (norm_nonneg _) (by positivity)).2 h6 |>.trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, mul_comm]
    refine ⟨g, h1, ?_⟩
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal (show c ≠ ⊤ from hfin j)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g‖ ^ 2 ≤ √c.toReal ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt ENNReal.toReal_nonneg
  choose g hg hgn using key
  have hW : IsWeakGradient (fun x => √(ρ x)) fun j x => (g j x).re := by
    refine ⟨by simpa using hs.re, fun j => (Lp.memLp (g j)).re, fun j φ b1 b2 => ?_⟩
    have h1 := hg j φ b1 b2
    have i1 : Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) •
        (hs.toLp _ : Pos d → ℂ) x :=
      integrable_smul_of_memLp ((b1.continuous_fderiv (by simp)).clm_apply continuous_const)
        (b2.fderiv_apply ℝ _) (Lp.memLp _)
    have i2 : Integrable fun x => φ x • g j x :=
      integrable_smul_of_memLp b1.continuous b2 (Lp.memLp _)
    have h2 := congrArg Complex.reCLM h1
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ i1,
      ← ContinuousLinearMap.integral_comp_comm _ i2] at h2
    simp only [Complex.reCLM_apply, Complex.smul_re] at h2
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [hs.coeFn_toLp] with x hx
    rw [hx, Complex.ofReal_re]
  refine ⟨⟨hnn, _, hW⟩, ?_⟩
  rw [gradCost, dirichlet_eq hW, hkin']
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (hgn j)
  rw [enorm_sq_eq_lintegral]
  refine lintegral_mono fun x => ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

end HO

/-- For an admissible operator of finite energy, `√ρ ∈ H¹` is automatic and `P ≤ Tr (-Δ) γ`. -/
theorem Admissible.isH1Density {d q : ℕ} {γ : OneBody d q →L[ℂ] OneBody d q} {ρ : Pos d → ℝ}
    (h : Admissible γ ρ) (hm : AEMeasurable ρ) (h0 : ∀ᵐ x, 0 ≤ ρ x) (hk : kinetic γ ≠ ⊤) :
    IsH1Density ρ ∧ gradCost ρ ≤ kinetic γ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (OneBody d q)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (OneBody d q) := Lp.SecondCountableTopology
  have hw : Countable w := countable_basis b
  have hme (i : w) : AEMeasurable (fun x => ‖(opSqrt γ (b i)) x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  have hd : ∀ᵐ x, ENNReal.ofReal (ρ x) = ∑' i, ‖(opSqrt γ (b i)) x‖ₑ ^ 2 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hm.ennreal_ofReal
      (AEMeasurable.tsum hme) fun A hA _ => ?_
    rw [← h.density A hA, massIn_eq_tsum γ A b, lintegral_tsum fun i => (hme i).restrict]
  rw [kinetic_eq_tsum γ b] at hk ⊢
  refine isH1Density_of_columns ?_ ?_ hk
  · filter_upwards [hd, h0] with x h1 h2
    have h3 : ∑' i, ‖(opSqrt γ (b i)) x‖ₑ ^ 2 ≠ ⊤ := h1 ▸ ENNReal.ofReal_ne_top
    have h4 := (ENNReal.summable_toReal h3).hasSum
    rw [← ENNReal.tsum_toReal_eq (fun i => by finiteness), ← h1, ENNReal.toReal_ofReal h2] at h4
    simpa using h4
  · have h5 := massIn_eq_tsum γ Set.univ b
    simp_rw [Measure.restrict_univ, ← enorm_sq_eq_lintegral] at h5
    rw [← h5, massIn_univ]
    exact h.traceClass.ne

/-- The first headline contains its version without the hypothesis `√ρ ∈ H¹`. -/
theorem LowerBound.of_finite_energy {d : ℕ} (H : LowerBound d) : ∃ C : ℝ≥0, ∀ q : ℕ, 1 ≤ q →
    ∀ ρ : Pos d → ℝ, AEMeasurable ρ → (∀ᵐ x, 0 ≤ ρ x) →
      ∀ γ : OneBody d q →L[ℂ] OneBody d q, Admissible γ ρ → kinetic γ ≠ ⊤ →
        gradCost ρ ≠ ⊤ ∧ bulk q ρ ≤ kinetic γ + C * gradCost ρ := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun q hq ρ hm h0 γ h hk => ?_⟩
  have h1 := (h.isH1Density hm h0 hk).1
  exact ⟨h1.gradCost_lt_top.ne, hC q hq ρ h1 γ h⟩

/-! ## The question of [F] -/

/-- **The question of [F], p. 7, in dimension `d`**, with the gradient term squared: for some finite
`C` and all `u_1, …, u_N ∈ H¹(ℝ^d)` that are orthonormal in `L²(ℝ^d)`,

`∑ ∫ |∇u_n|² ≥ K_d^cl ∫ (∑ |u_n|²)^{1+2/d} - C ∫ |∇ (∑ |u_n|²)^{1/2}|²`.

The functions are complex valued.  That `(∑ |u_n|²)^{1/2}` is in `H¹` is part of the claim, not an
assumption. -/
def FrankBound (d : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ (N : ℕ) (u : Fin N → Pos d → ℂ), (∀ n, MemH1 (u n)) →
    (∀ m n, ∫ x, starRingEnd ℂ (u m x) * u n x = if m = n then 1 else 0) →
      IsH1Density (fun x => ∑ n, ‖u n x‖ ^ 2) ∧
      ENNReal.ofReal (tfConst d) * ∫⁻ x, ENNReal.ofReal (∑ n, ‖u n x‖ ^ 2) ^ (1 + 2 / d : ℝ) ≤
        ∑ n, dirichlet (u n) + C * gradCost fun x => ∑ n, ‖u n x‖ ^ 2

/-- **The lower bound answers the question of [F]**, with the same constant. -/
theorem FrankBound.of_lowerBound {d : ℕ} (H : LowerBound d) : FrankBound d := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun N u hu ho => ?_⟩
  let L : ℂ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
    { toLinearMap := LinearMap.toSpanSingleton ℂ _ (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) |>.restrictScalars ℝ
      norm_map' := fun r => by simp [norm_smul] }
  have hL (z : ℂ) : L z = z • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := rfl
  choose G hG using hu
  have hm (n : Fin N) : MemLp (fun x => L (u n x)) 2 volume := ((hG n).comp_isometry L).memLp
  let v (n : Fin N) : OneBody d 1 := (hm n).toLp
  have hv (n : Fin N) : v n =ᵐ[volume] fun x => L (u n x) := (hm n).coeFn_toLp
  have hvo : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [L2.inner_def, ← ho m n]
    refine integral_congr_ae ?_
    filter_upwards [hv m, hv n] with x h1 h2
    rw [h1, h2, hL, hL, inner_smul_left, inner_smul_right]
    simp
  have hdir (n : Fin N) : dirichlet (v n : Pos d → EuclideanSpace ℂ (Fin 1)) = dirichlet (u n) := by
    rw [dirichlet_congr (hv n), dirichlet_eq ((hG n).comp_isometry L), dirichlet_eq (hG n)]
    refine Finset.sum_congr rfl fun j _ => lintegral_congr fun x => ?_
    rw [← ofReal_norm, L.norm_map, ofReal_norm]
  have hae : (fun x => ∑ n, ‖v n x‖ ^ 2) =ᵐ[volume] fun x => ∑ n, ‖u n x‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 hv] with x hx
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hx n, L.norm_map]
  have hfin : ∑ n, dirichlet (u n) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun n _ => (dirichlet_lt_top_iff.2 ⟨_, hG n⟩).ne
  have hd := (isH1Density_of_columns (ψ := v) (ρ := fun x => ∑ n, ‖u n x‖ ^ 2) ?_ ?_ ?_).1
  · refine ⟨hd, ?_⟩
    obtain ⟨ha, hk⟩ := orthonormal_family hvo
    have h := hC 1 le_rfl _ hd _ (ha.congr hae)
    rw [hk] at h
    simp_rw [hdir] at h
    simpa [bulk] using h
  · filter_upwards [hae] with x hx
    rw [← hx]
    exact hasSum_fintype _
  · rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun n _ => by finiteness
  · rw [tsum_fintype]
    simp_rw [hdir]
    exact hfin

/-- The first headline answers the question of [F] in every dimension `d ≥ 2`. -/
theorem LowerHeadline.frankBound (H : LowerHeadline) : ∀ d : ℕ, 2 ≤ d → FrankBound d :=
  fun d hd => .of_lowerBound (H d hd)

end Kinetic

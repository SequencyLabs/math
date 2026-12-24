module

public import NextOrder.OneTheorem.Cell.Resolvent
public import NextOrder.OneTheorem.Stub.A1
public import NextOrder.OneTheorem.Nodes

/-!
# An eigenbasis of `-k²Δ - u` on the torus (node N3)

`n3`: for smooth, real, `ℓℤ^d`-periodic `u` there is a complete orthonormal sequence of smooth
periodic eigenfunctions, and the eigenvalues tend to infinity.  The steps:

1. the normalised plane waves are a Hilbert basis of `L²` of the cell (`pwBasis`);
2. `A2.exists_basis` for `m_n = 2‖u‖ + 1 + k²|2πn/ℓ|²` and the multiplication by `u` gives a Hilbert
   basis of vectors `f` whose Fourier coefficients satisfy
   `k²|2πn/ℓ|² f^(n) - (uf)^(n) = E f^(n)`;
3. all weighted norms of the coefficients of such an `f` are finite (`wnorm_ne_top`), because
   `(1+k²|2πn/ℓ|²) f^ = ((u+E+1)f)^` and multiplication by a smooth function is bounded;
4. so `f` is almost everywhere equal to a smooth periodic function, for which the equation holds at
   every point (`exists_smooth`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ : ℝ}

namespace A2

open A1 (cm)

/-! ## 1. The Hilbert basis of plane waves -/

/-- `L²` of the cell. -/
abbrev LC (d : ℕ) (ℓ : ℝ) := Lp ℂ 2 (cm d ℓ)

/-- The scalar product of `L²` of the cell as an integral of representatives. -/
theorem inner_eq (f g : LC d ℓ) : ⟪f, g⟫_ℂ = ∫ x in tcell d ℓ, conj (f x) * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

theorem norm_sq_eq (f : LC d ℓ) : ‖f‖ ^ 2 = ∫ x in tcell d ℓ, ‖f x‖ ^ 2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x in tcell d ℓ, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← integral_complex_ofReal]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ((inner_eq f f).trans ?_)
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [conj_mul', ofReal_pow]
  exact_mod_cast h1

theorem fco_congr {f g : Pos d → ℂ} (h : f =ᵐ[cm d ℓ] g) (n : Fin d → ℤ) :
    fco ℓ f n = fco ℓ g n := by
  rw [fco, fco]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The normalised plane wave as an element of `L²` of the cell. -/
def pwL (hℓ : 0 < ℓ) (n : Fin d → ℤ) : LC d ℓ :=
  (A1.memLp_cont hℓ (continuous_const.mul (A1.continuous_pw ℓ n)) 2).toLp
    fun x => (((√(ℓ ^ d))⁻¹ : ℝ) : ℂ) * pw ℓ n x

theorem pwL_ae (hℓ : 0 < ℓ) (n : Fin d → ℤ) :
    pwL hℓ n =ᵐ[cm d ℓ] fun x => (((√(ℓ ^ d))⁻¹ : ℝ) : ℂ) * pw ℓ n x := MemLp.coeFn_toLp _

/-- `⟨pw_n, f⟩ = ℓ^{d/2} f^(n)`. -/
theorem inner_pwL (hℓ : 0 < ℓ) (n : Fin d → ℤ) (f : LC d ℓ) :
    ⟪pwL hℓ n, f⟫_ℂ = ((√(ℓ ^ d) : ℝ) : ℂ) * fco ℓ f n := by
  have hp : 0 < ℓ ^ d := pow_pos hℓ d
  have h1 : (√(ℓ ^ d))⁻¹ = √(ℓ ^ d) * (ℓ ^ d)⁻¹ := by
    have := Real.sq_sqrt hp.le
    have h2 := (Real.sqrt_pos.2 hp).ne'
    field_simp
    exact this.symm
  rw [inner_eq, fco, ← mul_assoc, ← ofReal_mul, ← h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [pwL_ae hℓ n] with x hx
  rw [hx, map_mul, conj_ofReal, mul_assoc]

theorem orthonormal_pwL (hℓ : 0 < ℓ) : Orthonormal ℂ (pwL (d := d) hℓ) := by
  rw [orthonormal_iff_ite]
  intro n m
  have hp : 0 < ℓ ^ d := pow_pos hℓ d
  rw [inner_eq]
  have h1 : ∫ x in tcell d ℓ, conj (pwL hℓ n x) * pwL hℓ m x =
      ∫ x in tcell d ℓ, (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * (conj (pw ℓ n x) * pw ℓ m x) := by
    refine integral_congr_ae ?_
    filter_upwards [pwL_ae hℓ n, pwL_ae hℓ m] with x hx hy
    have h2 : (ℓ ^ d)⁻¹ = (√(ℓ ^ d))⁻¹ * (√(ℓ ^ d))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hp.le]
    rw [hx, hy, h2, map_mul, conj_ofReal, ofReal_mul]
    ring
  rw [h1, integral_const_mul, integral_pw_mul hℓ]
  split_ifs
  · rw [← ofReal_mul, inv_mul_cancel₀ hp.ne', ofReal_one]
  · rw [mul_zero]

/-- **The normalised plane waves are a Hilbert basis of `L²` of the cell.** -/
def pwBasis (hℓ : 0 < ℓ) : HilbertBasis (Fin d → ℤ) ℂ (LC d ℓ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_pwL hℓ) <| by
    rw [eq_bot_iff]
    intro f hf
    have h1 (n : Fin d → ℤ) : fco ℓ f n = 0 := by
      have h2 := (Submodule.mem_orthogonal _ _).1 hf (pwL hℓ n)
        (Submodule.subset_span (mem_range_self n))
      rw [inner_pwL] at h2
      exact (mul_eq_zero.1 h2).resolve_left
        (ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos hℓ d)).ne')
    have h2 := fco_hasSum_sq hℓ (Lp.memLp f)
    simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    have h3 := h2.unique hasSum_zero
    rw [← norm_sq_eq] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (pow_pos hℓ d).ne')
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

theorem pwBasis_apply (hℓ : 0 < ℓ) (n : Fin d → ℤ) : pwBasis hℓ n = pwL hℓ n := by
  rw [pwBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-! ## 2. The numbers `|2πn/ℓ|²` -/

theorem nsq_nonneg (ℓ : ℝ) (n : Fin d → ℤ) : 0 ≤ nsq ℓ n :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `1 + ∑ |n_i| ≤ K(1 + k²|2πn/ℓ|²)`. -/
theorem exists_wn_le (hℓ : 0 < ℓ) {k : ℝ} (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : Fin d → ℤ, wn n ≤ K * (1 + k ^ 2 * nsq ℓ n) := by
  set a := k ^ 2 * (2 * Real.pi / ℓ) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨1 + a⁻¹, by positivity, fun n => ?_⟩
  have h1 : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    have h2 : |n i| ≤ n i ^ 2 := by
      rw [← Int.natCast_natAbs, ← Int.natAbs_sq]
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    exact_mod_cast h2
  have h3 : k ^ 2 * nsq ℓ n = a * ∑ i, (n i : ℝ) ^ 2 := by rw [nsq, ha]; ring
  have h4 : 0 ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h3, wn]
  calc 1 + ∑ i, |(n i : ℝ)| ≤ 1 + ∑ i, (n i : ℝ) ^ 2 := by gcongr
    _ ≤ 1 + ∑ i, (n i : ℝ) ^ 2 + (a⁻¹ + a * ∑ i, (n i : ℝ) ^ 2) := by
        have : 0 ≤ a⁻¹ + a * ∑ i, (n i : ℝ) ^ 2 := by positivity
        linarith
    _ = _ := by field_simp; ring

theorem finite_wn_le (d : ℕ) (B : ℝ) : {n : Fin d → ℤ | wn n ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -⌈B⌉) (fun _ => ⌈B⌉)).subset fun n hn => ?_
  have h1 (i : Fin d) : |n i| ≤ ⌈B⌉ := by
    have h2 : |(n i : ℝ)| ≤ ∑ j, |(n j : ℝ)| :=
      Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : 1 + ∑ j, |(n j : ℝ)| ≤ B := hn
    have h4 : |(n i : ℝ)| ≤ ⌈B⌉ := by linarith [Int.le_ceil B]
    exact_mod_cast h4
  exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩

/-- `c + k²|2πn/ℓ|² → ∞`. -/
theorem tendsto_nsq (hℓ : 0 < ℓ) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    Tendsto (fun n : Fin d → ℤ => c + k ^ 2 * nsq ℓ n) cofinite atTop := by
  obtain ⟨K, hK, h1⟩ := exists_wn_le (d := d) hℓ hk
  refine tendsto_atTop.2 fun B => ?_
  refine (finite_wn_le d (K * (1 + (B - c)))).subset fun n hn => ?_
  have h2 : c + k ^ 2 * nsq ℓ n < B := not_le.1 hn
  refine (h1 n).trans ?_
  gcongr
  linarith

/-! ## 3. Eigenfunctions are smooth -/

/-- The product of a continuous function and a function in `L²` of the cell. -/
theorem memLp_mul (hℓ : 0 < ℓ) {v f : Pos d → ℂ} (hv : Continuous v) (hf : MemLp f 2 (cm d ℓ)) :
    MemLp (fun x => v x * f x) 2 (cm d ℓ) :=
  MemLp.mul (A1.memLp_cont hℓ hv ∞) hf

theorem fco_add {f g : Pos d → ℂ} (hf : MemLp f 2 (cm d ℓ)) (hg : MemLp g 2 (cm d ℓ))
    (n : Fin d → ℤ) : fco ℓ (fun x => f x + g x) n = fco ℓ f n + fco ℓ g n := by
  rw [fco, fco, fco, ← mul_add, ← integral_add (A1.intg_pw_mul hf n) (A1.intg_pw_mul hg n)]
  simp only [mul_add]

theorem fco_const_mul (a : ℂ) (f : Pos d → ℂ) (n : Fin d → ℤ) :
    fco ℓ (fun x => a * f x) n = a * fco ℓ f n := by
  have h1 : ∫ x in tcell d ℓ, conj (pw ℓ n x) * (a * f x) =
      a * ∫ x in tcell d ℓ, conj (pw ℓ n x) * f x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_left_comm (conj (pw ℓ n x)) a (f x))
  rw [fco, fco, h1, mul_left_comm]

variable {k : ℝ} {u : Pos d → ℝ} {f : Pos d → ℂ} {E : ℝ}

/-- The coefficients of an eigenfunction have finite weighted norms of all orders. -/
theorem wnorm_ne_top (hℓ : 0 < ℓ) (hk : 0 < k) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) (hf : MemLp f 2 (cm d ℓ))
    (h : ∀ n, ((k ^ 2 * nsq ℓ n : ℝ) : ℂ) * fco ℓ f n - fco ℓ (fun x => u x * f x) n =
      E * fco ℓ f n) : ∀ s, wnorm s (fco ℓ f) ≠ ⊤
  | 0 => by
    have h1 := (fco_hasSum_sq hℓ hf).summable.tsum_ofReal_ne_top
    simpa only [wnorm, mul_zero, pow_zero, one_mul] using h1
  | s + 1 => by
    have ih := wnorm_ne_top hℓ hk hu hup hf h s
    obtain ⟨K, hK, hw⟩ := exists_wn_le (d := d) hℓ hk
    have huc : ContDiff ℝ ∞ fun x => (u x : ℂ) := ofRealCLM.contDiff.comp hu
    have hv : ContDiff ℝ ∞ fun x => (u x : ℂ) + (E + 1) := huc.add contDiff_const
    obtain ⟨C, hC⟩ := wnorm_mul_le hℓ hv
      (fun a x => by rw [hup a x]) s
    have h1 (n : Fin d → ℤ) : fco ℓ (fun x => ((u x : ℂ) + (E + 1)) * f x) n =
        ((1 + k ^ 2 * nsq ℓ n : ℝ) : ℂ) * fco ℓ f n := by
      simp only [add_mul _ ((E : ℂ) + 1)]
      rw [fco_add (memLp_mul hℓ huc.continuous hf) (hf.const_mul _), fco_const_mul]
      have := h n
      rw [ofReal_add, ofReal_one]
      linear_combination -this
    have h2 : wnorm (s + 1) (fco ℓ f) ≤ ENNReal.ofReal (K ^ 2) *
        wnorm s (fco ℓ fun x => ((u x : ℂ) + (E + 1)) * f x) := by
      rw [wnorm, wnorm, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg K)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ 1 + k ^ 2 * nsq ℓ n := by
        have := nsq_nonneg ℓ n
        positivity
      have h4 := (A1.wn_pos n).le
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
      calc wn n ^ (2 * (s + 1)) * ‖fco ℓ f n‖ ^ 2
          = wn n ^ (2 * s) * (wn n ^ 2 * ‖fco ℓ f n‖ ^ 2) := by ring
        _ ≤ wn n ^ (2 * s) * ((K * (1 + k ^ 2 * nsq ℓ n)) ^ 2 * ‖fco ℓ f n‖ ^ 2) := by
            gcongr
            exact hw n
        _ = _ := by ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ih)) (h2.trans (by gcongr; exact hC f hf))

/-- **Regularity.**  If the Fourier coefficients of `f` in `L²` of the cell satisfy the equation of
an eigenfunction, then `f` is almost everywhere equal to a smooth periodic eigenfunction. -/
theorem exists_smooth (hℓ : 0 < ℓ) (hk : 0 < k) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) (hf : MemLp f 2 (cm d ℓ))
    (h : ∀ n, ((k ^ 2 * nsq ℓ n : ℝ) : ℂ) * fco ℓ f n - fco ℓ (fun x => u x * f x) n =
      E * fco ℓ f n) :
    ∃ φ : Pos d → ℂ, ContDiff ℝ ∞ φ ∧ Geom.Invariant φ (.periodic ℓ) ∧ f =ᵐ[cm d ℓ] φ ∧
      ∀ x, -(k ^ 2 : ℂ) * Δ φ x - u x * φ x = E * φ x := by
  have hc : RapidCo (fco ℓ f) := rapidCo_of_wnorm (wnorm_ne_top hℓ hk hu hup hf h)
  obtain ⟨h1, h2, -, -⟩ := contDiff_fser hℓ hc
  have h3 := ae_eq_fser hℓ hf hc
  set φ : Pos d → ℂ := fun x => ∑' n, fco ℓ f n * pw ℓ n x with hφ
  refine ⟨φ, h1, h2, h3, ?_⟩
  have h1' : ContDiff ℝ 2 φ := h1.of_le (by simp)
  have hL : Δ φ = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (eb i)) x (eb i) :=
    funext (A1.laplacian_eq h1')
  have hLs : ContDiff ℝ ∞ (Δ φ) := by
    rw [hL]
    exact ContDiff.sum fun i _ => A1.contDiff_dir_top (A1.contDiff_dir_top h1 _) _
  have hLp : Geom.Invariant (Δ φ) (.periodic ℓ) := fun a x => by
    rw [hL]
    exact Finset.sum_congr rfl fun i _ => A1.per_fderiv (A1.per_fderiv h2 (eb i)) (eb i) a x
  have huc : ContDiff ℝ ∞ fun x => (u x : ℂ) := ofRealCLM.contDiff.comp hu
  set F : Pos d → ℂ := fun x => (-(k ^ 2 : ℂ) * Δ φ x + -1 * (u x * φ x)) + -(E : ℂ) * φ x with hF
  have hFs : ContDiff ℝ ∞ F :=
    ((contDiff_const.mul hLs).add (contDiff_const.mul (huc.mul h1))).add (contDiff_const.mul h1)
  have hFp : Geom.Invariant F (.periodic ℓ) := fun a x => by
    have e1 := hLp a x
    have e2 := h2 a x
    have e3 := hup a x
    simp only [hF]
    rw [e1, e2, e3]
  have hco (n : Fin d → ℤ) : fco ℓ F n = 0 := by
    have m1 : MemLp (fun x => -(k ^ 2 : ℂ) * Δ φ x) 2 (cm d ℓ) :=
      A1.memLp_cont hℓ (continuous_const.mul hLs.continuous) 2
    have m2 : MemLp (fun x => -1 * ((u x : ℂ) * φ x)) 2 (cm d ℓ) :=
      A1.memLp_cont hℓ (continuous_const.mul (huc.continuous.mul h1.continuous)) 2
    have m3 : MemLp (fun x => -(E : ℂ) * φ x) 2 (cm d ℓ) :=
      A1.memLp_cont hℓ (continuous_const.mul h1.continuous) 2
    have e1 : fco ℓ φ n = fco ℓ f n := (fco_congr h3 n).symm
    have e2 : fco ℓ (fun x => (u x : ℂ) * φ x) n = fco ℓ (fun x => u x * f x) n := by
      refine fco_congr ?_ n
      filter_upwards [h3] with x hx
      rw [hx]
    rw [hF, fco_add (f := fun x => -(k ^ 2 : ℂ) * Δ φ x + -1 * (u x * φ x)) (m1.add m2) m3,
      fco_add m1 m2, fco_const_mul, fco_const_mul, fco_const_mul, fco_lapl hℓ h1' h2, e1, e2]
    have := h n
    rw [ofReal_mul, ofReal_pow] at this
    linear_combination this
  intro x
  have h4 := hasSum_fser hℓ hFs hFp x
  simp only [hco, zero_mul] at h4
  have h5 : F x = 0 := h4.unique hasSum_zero
  simp only [hF] at h5
  linear_combination h5

/-! ## 4. Multiplication by `u` -/

/-- Multiplication by a real continuous function is a bounded self-adjoint operator on `L²` of the
cell. -/
theorem exists_mul (hℓ : 0 < ℓ) (hu : Continuous u) : ∃ W : LC d ℓ →L[ℂ] LC d ℓ,
    IsSelfAdjoint W ∧ ∀ f : LC d ℓ, W f =ᵐ[cm d ℓ] fun x => u x * f x := by
  have h1 : MemLp (fun x => (u x : ℂ)) ∞ (cm d ℓ) :=
    A1.memLp_cont hℓ (continuous_ofReal.comp hu) ∞
  have h2 (f : LC d ℓ) : Kinetic.mulOp h1.toLp f =ᵐ[cm d ℓ] fun x => u x * f x := by
    filter_upwards [Kinetic.mulOp_ae h1.toLp f, h1.coeFn_toLp] with x hx hy
    rw [hx, hy, smul_eq_mul]
  refine ⟨Kinetic.mulOp h1.toLp, ?_, h2⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  refine (inner_eq _ _).trans (Eq.trans ?_ (inner_eq _ _).symm)
  refine integral_congr_ae ?_
  filter_upwards [h2 f, h2 g] with x hx hy
  change conj (Kinetic.mulOp h1.toLp f x) * g x = conj (f x) * Kinetic.mulOp h1.toLp g x
  rw [hx, hy, map_mul, conj_ofReal]
  ring

end A2

/-! ## 5. The theorem -/

/-- **N3.** For smooth, real, `ℓℤ^d`-periodic `u` the operator `-k²Δ - u` on the torus of side `ℓ`
has a complete orthonormal sequence of smooth periodic eigenfunctions, and the eigenvalues tend to
infinity. -/
theorem n3 : N3 := by
  intro d hd ℓ k hℓ hk u hu hup
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : IsFiniteMeasure (A1.cm d ℓ) := A1.isFiniteMeasure_cm d ℓ
  have : SecondCountableTopology (A2.LC d ℓ) := Lp.SecondCountableTopology
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Fin d → ℤ) := inferInstance
  obtain ⟨W, hW, hWa⟩ := A2.exists_mul hℓ hu.continuous
  set c := 2 * ‖W‖ + 1 with hc
  obtain ⟨b, e, he, hb⟩ := A2.exists_basis (A2.pwBasis (d := d) hℓ) (W := W)
    (m := fun n => c + k ^ 2 * nsq ℓ n) hW
    (fun n => le_add_of_nonneg_right (mul_nonneg (sq_nonneg k) (A2.nsq_nonneg ℓ n)))
    (A2.tendsto_nsq hℓ hk c)
  have hq : ((√(ℓ ^ d) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos hℓ d)).ne'
  have h1 (i : ℕ) (n : Fin d → ℤ) : ((k ^ 2 * nsq ℓ n : ℝ) : ℂ) * fco ℓ (b i) n -
      fco ℓ (fun x => u x * b i x) n = ((e i - c : ℝ) : ℂ) * fco ℓ (b i) n := by
    have h2 := hb i n
    rw [A2.pwBasis_apply, A2.inner_pwL, A2.inner_pwL, A2.fco_congr (hWa (b i))] at h2
    refine mul_left_cancel₀ hq ?_
    rw [ofReal_add] at h2
    rw [ofReal_sub]
    linear_combination h2
  choose φ h2 h3 h4 h5 using fun i => A2.exists_smooth hℓ hk hu hup (Lp.memLp (b i)) (h1 i)
  refine ⟨fun i => e i - c, φ, h2, h3, fun i j => ?_, h5, fun f hf => ?_, ?_⟩
  · refine Eq.trans ?_ (orthonormal_iff_ite.1 b.orthonormal i j)
    rw [A2.inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [h4 i, h4 j] with x hx hy
    rw [hx, hy]
  · have h6 := b.hasSum_norm_inner_sq hf.toLp
    rw [A2.norm_sq_eq] at h6
    have h7 : ∫ x in tcell d ℓ, ‖hf.toLp f x‖ ^ 2 = ∫ x in tcell d ℓ, ‖f x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    rw [h7] at h6
    refine h6.congr_fun fun i => ?_
    rw [A2.inner_eq]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h4 i, hf.coeFn_toLp] with x hx hy
    rw [hx, hy]
  · exact tendsto_atTop_add_const_right _ (-c) he

end NextOrder.OneTheorem.Upper

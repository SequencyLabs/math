module

public import NextOrder.Returns.Gaussian

/-!
# Uniform bounds of the explicit Gaussians

Node GAUB of `notes/plan/RETURNS.md`.  Let `(P,R)` be a Lagrangian pair, `r² = det P`, and let
`|r⁻¹|`, the entries of `P`, `R` and `|η|` be at most `A`.

* `gau_decay`: `|gau r P R η y| ≤ C e^{-c|y|²}`, with `c > 0` and `C` that depend on `d`, `A` only;
* `gau_bound`: `gauS r P R η` has the values `gau r P R η`, and `|y|^k |D^n gau| ≤ C(d,k,n,A)`: the
  family is bounded in the Schwartz space;
* `gau_fourier_bound`, `gau_fourier_integral_bound`: the same for the Fourier transforms, and a
  uniform bound of `∫ |κ|^k |𝓕 gau(κ)| dκ`;
* `exists_bound_of_clm`: a continuous linear map of the Schwartz space maps bounded families to
  bounded families;
* `continuous_gau_param`, `exists_bound_path`: continuity in all parameters, and the bound `A` for a
  compact piece of a path.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Matrix FourierTransform
open Kinetic (Pos)
open scoped ComplexConjugate InnerProductSpace ContDiff SchwartzMap NNReal

namespace NextOrder

variable {d : ℕ}

namespace Ret

/-! ## 1. Derivatives of a function with `dG = G · (affine)` -/

section abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All derivatives of an affine function. -/
theorem norm_iteratedFDeriv_affine_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L₀ : F) (L₁ : E →L[ℝ] F) {K : ℝ} (h0 : ‖L₀‖ ≤ K) (h1 : ‖L₁‖ ≤ K) (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (fun y => L₀ + L₁ y) y‖ ≤ K * (1 + ‖y‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h0
  have hy := norm_nonneg y
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]
    calc ‖L₀ + L₁ y‖ ≤ ‖L₀‖ + ‖L₁‖ * ‖y‖ :=
          (norm_add_le _ _).trans (by gcongr; exact L₁.le_opNorm y)
      _ ≤ K + K * ‖y‖ := by gcongr
      _ = _ := by ring
  · have hf : fderiv ℝ (fun y => L₀ + L₁ y) = fun _ => L₁ :=
      funext fun y => ((L₁.hasFDerivAt (x := y)).const_add L₀).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hf]
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      nlinarith [mul_nonneg hK hy]
    · rw [iteratedFDeriv_succ_const]
      simpa using mul_nonneg hK (by positivity : 0 ≤ 1 + ‖y‖)

/-- If `dG = G · (L₀ + L₁ y)`, then `|D^n G(y)| ≤ C (1+|y|)^n |G(y)|`, and `C` depends only on `n`
and on a bound of `L₀`, `L₁`. -/
theorem exists_iteratedFDeriv_le (n : ℕ) (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (G : E → ℂ) (L₀ : E →L[ℝ] ℂ) (L₁ : E →L[ℝ] E →L[ℝ] ℂ), ContDiff ℝ ∞ G →
      (∀ y, fderiv ℝ G y = G y • (L₀ + L₁ y)) → ‖L₀‖ ≤ K → ‖L₁‖ ≤ K →
        ∀ y, ‖iteratedFDeriv ℝ n G y‖ ≤ C * (1 + ‖y‖) ^ n * ‖G y‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨1, zero_le_one, fun G _ _ _ _ _ _ y => by simp⟩
    · choose! C hC0 hC using ih
      refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * |K|,
        Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (by positivity)
          (hC0 i (by simpa using hi))) (abs_nonneg _), fun G L₀ L₁ hG hd h0 h1 y => ?_⟩
      have hy := norm_nonneg y
      have hdf : fderiv ℝ G = fun y => G y • (L₀ + L₁ y) := funext hd
      have hK : |K| = K := abs_of_nonneg ((norm_nonneg _).trans h0)
      rw [← norm_iteratedFDeriv_fderiv, hdf]
      refine (norm_iteratedFDeriv_smul_le (N := ∞) hG (contDiff_const.add L₁.contDiff) y
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < n + 1 := by simpa using hi
      have hCi := hC0 i hi'
      calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i G y‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun y => L₀ + L₁ y) y‖
          ≤ (n.choose i : ℝ) * (C i * (1 + ‖y‖) ^ i * ‖G y‖) * (K * (1 + ‖y‖)) := by
            gcongr
            · exact hC i hi' G L₀ L₁ hG hd h0 h1 y
            · exact norm_iteratedFDeriv_affine_le L₀ L₁ h0 h1 _ y
        _ = (n.choose i : ℝ) * C i * |K| * (1 + ‖y‖) ^ (i + 1) * ‖G y‖ := by rw [hK]; ring
        _ ≤ (n.choose i : ℝ) * C i * |K| * (1 + ‖y‖) ^ (n + 1) * ‖G y‖ := by
            gcongr
            · linarith
            · omega

/-- A power times a Gaussian is bounded. -/
theorem exists_pow_mul_exp_le (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ N * Real.exp (-c * t ^ 2) ≤ C := by
  refine ⟨N.factorial * (2 / c) ^ N * Real.exp c, by positivity, fun t ht => ?_⟩
  have h1 : (c * (1 + t ^ 2)) ^ N / N.factorial ≤ Real.exp (c * (1 + t ^ 2)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) N
  have h2 : (1 + t) ^ N ≤ (2 * (1 + t ^ 2)) ^ N :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (1 - t), sq_nonneg t]) N
  have h3 : (2 * (1 + t ^ 2)) ^ N = (2 / c) ^ N * (c * (1 + t ^ 2)) ^ N := by
    rw [← mul_pow]; congr 1; field_simp
  have h4 : (c * (1 + t ^ 2)) ^ N ≤ N.factorial * Real.exp (c * (1 + t ^ 2)) := by
    rwa [div_le_iff₀' (by positivity)] at h1
  calc (1 + t) ^ N * Real.exp (-c * t ^ 2)
      ≤ (2 / c) ^ N * (N.factorial * Real.exp (c * (1 + t ^ 2))) * Real.exp (-c * t ^ 2) := by
        rw [h3] at h2
        gcongr
        exact h2.trans (by gcongr)
    _ = N.factorial * (2 / c) ^ N * (Real.exp (c * (1 + t ^ 2)) * Real.exp (-c * t ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end abstract

/-! ## 2. Bounds of matrices -/

theorem norm_cv_le (y : Pos d) : ‖cv y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => by
    rw [cv_apply, Complex.norm_real]; exact PiLp.norm_apply_le y j

theorem norm_mulVec_le {Z : CMat d} {C : ℝ} (hZ : ∀ i j, ‖Z i j‖ ≤ C) (v : Fin d → ℂ) :
    ‖Z *ᵥ v‖ ≤ d * |C| * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Matrix.mulVec, dotProduct]
  calc ‖∑ j, Z i j * v j‖ ≤ ∑ _j : Fin d, |C| * ‖v‖ := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((hZ i j).trans (le_abs_self C)) (norm_le_pi_norm v j) (norm_nonneg _)
          (abs_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem norm_dotProduct_le (u v : Fin d → ℂ) : ‖u ⬝ᵥ v‖ ≤ d * (‖u‖ * ‖v‖) := by
  rw [dotProduct]
  calc ‖∑ j, u j * v j‖ ≤ ∑ _j : Fin d, ‖u‖ * ‖v‖ := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v j) (norm_nonneg _)
          (norm_nonneg _)
    _ = _ := by simp

theorem norm_mul_apply_le {M N : CMat d} {a b : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ a)
    (hN : ∀ i j, ‖N i j‖ ≤ b) (i j : Fin d) : ‖(M * N) i j‖ ≤ d * (|a| * |b|) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, M i k * N k j‖ ≤ ∑ _k : Fin d, |a| * |b| := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((hM i k).trans (le_abs_self a)) ((hN k j).trans (le_abs_self b))
          (norm_nonneg _) (abs_nonneg _)
    _ = _ := by simp

theorem norm_det_le {M : CMat d} {a : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ a) :
    ‖M.det‖ ≤ d.factorial * a ^ d := by
  have h := Matrix.det_le (A := M) (abv := NormedField.toAbsoluteValue ℂ) hM
  simpa using h

theorem norm_adjugate_le {M : CMat d} {a : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ a) (i j : Fin d) :
    ‖M.adjugate i j‖ ≤ d.factorial * (max a 1) ^ d := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le fun k l => ?_
  by_cases hk : k = j
  · subst hk
    rw [Matrix.updateRow_self]
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  · rw [Matrix.updateRow_ne hk]
    exact (hM k l).trans (le_max_left _ _)

/-- The entries of `P⁻¹` are bounded in terms of `|r⁻¹|`, `r² = det P`, and the entries of `P`. -/
theorem norm_inv_apply_le {r : ℂ} {P : CMat d} {A : ℝ} (hr : r ^ 2 = P.det) (h1 : ‖r⁻¹‖ ≤ A)
    (h2 : ∀ i j, ‖P i j‖ ≤ A) (i j : Fin d) :
    ‖P⁻¹ i j‖ ≤ A ^ 2 * (d.factorial * (max A 1) ^ d) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', ← hr,
    ← inv_pow, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (norm_adjugate_le h2 i j) (norm_nonneg _)
    (by positivity)

theorem norm_imPart_apply_le (P : CMat d) (i j : Fin d) : ‖imPart P i j‖ ≤ ‖P i j‖ := by
  rw [imPart_apply, Complex.norm_real]; exact Complex.abs_im_le_norm _

/-! ## 3. Decay of the Gaussian -/

/-- `|y|² ≤ d²A² |P⁻¹y|²`. -/
theorem norm_sq_le_of_isLagr {P R : CMat d} {A : ℝ} (hL : IsLagr P R) (h2 : ∀ i j, ‖P i j‖ ≤ A)
    (y : Pos d) : ‖y‖ ^ 2 ≤ (d : ℝ) ^ 2 * A ^ 2 * ∑ j, ‖(P⁻¹ *ᵥ cv y) j‖ ^ 2 := by
  set v := P⁻¹ *ᵥ cv y with hv
  have hPv : P *ᵥ v = cv y := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL.isUnit, Matrix.one_mulVec]
  have h : ∀ i, ‖y i‖ ^ 2 ≤ (d : ℝ) * (A ^ 2 * ∑ j, ‖v j‖ ^ 2) := fun i => by
    have h3 : (y i : ℂ) = ∑ j, P i j * v j := by
      have := congrFun hPv i
      rw [Matrix.mulVec, dotProduct] at this
      exact this.symm
    have h4 : ‖y i‖ ≤ ∑ j, ‖P i j‖ * ‖v j‖ := by
      rw [← Complex.norm_real, h3]
      exact norm_sum_le_of_le _ fun j _ => (norm_mul _ _).le
    calc ‖y i‖ ^ 2 ≤ (∑ j, ‖P i j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ (d : ℝ) * ∑ j, (‖P i j‖ * ‖v j‖) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖P i j‖ * ‖v j‖)
      _ ≤ (d : ℝ) * ∑ j, A ^ 2 * ‖v j‖ ^ 2 := by
          gcongr with j _
          rw [mul_pow]
          gcongr
          exact h2 i j
      _ = _ := by simp only [Finset.mul_sum]
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, (d : ℝ) * (A ^ 2 * ∑ j, ‖v j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp; ring

/-- The Gaussians decay like `e^{-c|y|²}`, uniformly for bounded parameters. -/
theorem gau_decay (d : ℕ) (A : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) → ‖η‖ ≤ A →
      ∀ y, ‖gau r P R η y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
  set B := A ^ 2 * (d.factorial * (max A 1) ^ d) with hB
  set D := (d : ℝ) * (|A| * (d * |(d : ℝ) * (|B| * |A|)| * |A|)) with hD
  refine ⟨(4 * (1 + (d : ℝ) ^ 2 * A ^ 2))⁻¹, |A| * Real.exp (A ^ 2 + D), by positivity,
    by positivity, fun r P R η hL hr h1 h2 h3 h4 y => ?_⟩
  have hK := norm_inv_apply_le hr h1 h2
  set v := P⁻¹ *ᵥ cv y with hv
  set S := ∑ j, ‖v j‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hA0 : 0 ≤ A := (norm_nonneg _).trans h4
  have hy : ‖y‖ ^ 2 ≤ (1 + (d : ℝ) ^ 2 * A ^ 2) * S :=
    (norm_sq_le_of_isLagr hL h2 y).trans (by gcongr; linarith)
  -- the linear term
  have h5 : ‖cv η ⬝ᵥ v‖ ≤ S / 4 + A ^ 2 := by
    calc ‖cv η ⬝ᵥ v‖ ≤ ∑ j, ‖η j‖ * ‖v j‖ :=
          norm_sum_le_of_le _ fun j _ => by rw [norm_mul, cv_apply, Complex.norm_real]
      _ ≤ ∑ j, (‖v j‖ ^ 2 / 4 + ‖η j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (‖v j‖ / 2 - ‖η j‖)]
      _ = S / 4 + ‖η‖ ^ 2 := by
          rw [Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, hS, Finset.sum_div]
      _ ≤ _ := by gcongr
  -- the constant term
  have h6 : ‖cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η‖ ≤ D := by
    have h7 : ∀ i j, ‖(P⁻¹ * imPart P) i j‖ ≤ d * (|B| * |A|) :=
      norm_mul_apply_le hK fun i j => (norm_imPart_apply_le P i j).trans (h2 i j)
    have h8 : ‖cv η‖ ≤ |A| := ((norm_cv_le η).trans h4).trans (le_abs_self A)
    refine (norm_dotProduct_le _ _).trans ?_
    rw [hD]
    gcongr
    exact (norm_mulVec_le h7 _).trans (by gcongr)
  have h9 : (gauExp P R η y).re ≤ -(4 * (1 + (d : ℝ) ^ 2 * A ^ 2))⁻¹ * ‖y‖ ^ 2 + (A ^ 2 + D) := by
    have e1 : (I / 2 * (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y)).re = -S / 2 := by
      have : (I / 2 * (cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y)).re = -(cv y ⬝ᵥ (R * P⁻¹) *ᵥ cv y).im / 2 := by
        simp [Complex.mul_re]; ring
      rw [this, hL.im_quad]
    have e2 : (I * (cv η ⬝ᵥ v)).re ≤ S / 4 + A ^ 2 :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_I, one_mul]; exact h5)
    have e3 : -(I / 2 * (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η)).re ≤ D := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      linarith [norm_nonneg (cv η ⬝ᵥ (P⁻¹ * imPart P) *ᵥ cv η)]
    have e4 : (4 * (1 + (d : ℝ) ^ 2 * A ^ 2))⁻¹ * ‖y‖ ^ 2 ≤ S / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    rw [gauExp, Complex.sub_re, Complex.add_re, e1]
    linarith
  rw [gau_eq, norm_mul, Complex.norm_exp]
  calc ‖r⁻¹‖ * Real.exp (gauExp P R η y).re
      ≤ |A| * Real.exp (-(4 * (1 + (d : ℝ) ^ 2 * A ^ 2))⁻¹ * ‖y‖ ^ 2 + (A ^ 2 + D)) := by
        gcongr
        exact h1.trans (le_abs_self A)
    _ = _ := by rw [Real.exp_add]; ring

/-! ## 4. Bounds of all derivatives -/

/-- The vector `g` grows at most linearly, uniformly for bounded parameters. -/
theorem gvec_bound (d : ℕ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) → ‖η‖ ≤ A →
      ∀ y, ‖gvec P R η y‖ ≤ C * (1 + ‖y‖) := by
  set B := A ^ 2 * (d.factorial * (max A 1) ^ d) with hB
  refine ⟨d * |(d : ℝ) * (|A| * |B|)| + d * |B| * |A|, by positivity,
    fun r P R η hr h1 h2 h3 h4 y => ?_⟩
  have hK := norm_inv_apply_le hr h1 h2
  have h5 := norm_mulVec_le (norm_mul_apply_le h3 hK) (cv y)
  have h6 := norm_mulVec_le (Z := (P⁻¹)ᵀ) (fun i j => hK j i) (cv η)
  have hy := norm_nonneg y
  calc ‖gvec P R η y‖ ≤ d * |(d : ℝ) * (|A| * |B|)| * ‖cv y‖ + d * |B| * ‖cv η‖ :=
        (norm_add_le _ _).trans (add_le_add h5 h6)
    _ ≤ d * |(d : ℝ) * (|A| * |B|)| * ‖y‖ + d * |B| * |A| := by
        gcongr
        · exact norm_cv_le y
        · exact ((norm_cv_le η).trans h4).trans (le_abs_self A)
    _ ≤ _ := by
        have : 0 ≤ d * |(d : ℝ) * (|A| * |B|)| := by positivity
        have : 0 ≤ d * |B| * |A| * ‖y‖ := by positivity
        linarith

/-- `|D^n gau(y)| ≤ C (1+|y|)^n |gau(y)|`. -/
theorem gau_iteratedFDeriv_le (d n : ℕ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℂ) (P R : CMat d) (η : Pos d), IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A →
      (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) → ‖η‖ ≤ A →
        ∀ y, ‖iteratedFDeriv ℝ n (gau r P R η) y‖ ≤ C * (1 + ‖y‖) ^ n * ‖gau r P R η y‖ := by
  set B := A ^ 2 * (d.factorial * (max A 1) ^ d) with hB
  set K₀ := ‖(dotL (d := d))‖ * (d * |B| * |A|) with hK₀
  set K₁ := ‖(dotL (d := d))‖ * (d * |(d : ℝ) * (|A| * |B|)| * 1) with hK₁
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_le (E := Pos d) n (max K₀ K₁)
  refine ⟨C, hC0, fun r P R η hL hr h1 h2 h3 h4 => ?_⟩
  have hK := norm_inv_apply_le hr h1 h2
  let L₀ : Pos d →L[ℝ] ℂ := I • dotL ((P⁻¹)ᵀ *ᵥ cv η)
  let L₁ : Pos d →L[ℝ] Pos d →L[ℝ] ℂ := (I • dotL).comp ((mulVecR (R * P⁻¹)).comp cvL)
  refine hC (gau r P R η) L₀ L₁ (contDiff_gau r P R η) (fun y => ?_) ?_ ?_
  · rw [fderiv_gau hL]
    congr 1
    ext v
    simp only [L₀, L₁, gvec, _root_.add_apply, _root_.smul_apply, dotL_apply,
      ContinuousLinearMap.comp_apply, mulVecR_apply, cvL_apply, add_dotProduct, smul_add]
    ring
  · refine le_trans ?_ (le_max_left _ _)
    rw [norm_smul, Complex.norm_I, one_mul]
    refine ((dotL (d := d)).le_opNorm _).trans ?_
    rw [hK₀]
    gcongr
    refine (norm_mulVec_le (Z := (P⁻¹)ᵀ) (fun i j => hK j i) (cv η)).trans ?_
    gcongr
    exact ((norm_cv_le η).trans h4).trans (le_abs_self A)
  · refine le_trans ?_ (le_max_right _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have e : L₁ y = I • dotL ((R * P⁻¹) *ᵥ cv y) := rfl
    rw [e, norm_smul, Complex.norm_I, one_mul, hK₁, mul_assoc]
    refine ((dotL (d := d)).le_opNorm _).trans ?_
    gcongr
    refine (norm_mulVec_le (norm_mul_apply_le h3 hK) (cv y)).trans ?_
    rw [mul_one]
    gcongr
    exact norm_cv_le y

/-- The bounds of GAUB for the function `gau`. -/
theorem gau_bound_fun (d k n : ℕ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℂ) (P R : CMat d) (η : Pos d), IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A →
      (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) → ‖η‖ ≤ A →
        ∀ y, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (gau r P R η) y‖ ≤ C := by
  obtain ⟨c, C₁, hc, hC₁, h1⟩ := gau_decay d A
  obtain ⟨C₂, hC₂, h2⟩ := gau_iteratedFDeriv_le d n A
  obtain ⟨C₃, hC₃, h3⟩ := exists_pow_mul_exp_le (k + n) hc
  refine ⟨C₂ * C₁ * C₃, by positivity, fun r P R η hL hr e1 e2 e3 e4 y => ?_⟩
  have hy := norm_nonneg y
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (gau r P R η) y‖
      ≤ (1 + ‖y‖) ^ k * (C₂ * (1 + ‖y‖) ^ n * (C₁ * Real.exp (-c * ‖y‖ ^ 2))) := by
        gcongr
        · linarith
        · refine (h2 r P R η hL hr e1 e2 e3 e4 y).trans ?_
          gcongr
          exact h1 r P R η hL hr e1 e2 e3 e4 y
    _ = C₂ * C₁ * ((1 + ‖y‖) ^ (k + n) * Real.exp (-c * ‖y‖ ^ 2)) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact h3 _ hy

/-- For every pair there is a common bound of the parameters. -/
theorem exists_param_bound (r : ℂ) (P R : CMat d) (η : Pos d) : ∃ A : ℝ, ‖r⁻¹‖ ≤ A ∧
    (∀ i j, ‖P i j‖ ≤ A) ∧ (∀ i j, ‖R i j‖ ≤ A) ∧ ‖η‖ ≤ A := by
  have h : ∀ (M : CMat d) (i j : Fin d), ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ := fun M i j =>
    (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have h0 : ∀ M : CMat d, 0 ≤ ∑ i, ∑ j, ‖M i j‖ := fun M =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP := h0 P
  have hR := h0 R
  have h1 := norm_nonneg r⁻¹
  have h2 := norm_nonneg η
  exact ⟨‖r⁻¹‖ + ∑ i, ∑ j, ‖P i j‖ + ∑ i, ∑ j, ‖R i j‖ + ‖η‖, by linarith,
    fun i j => by linarith [h P i j], fun i j => by linarith [h R i j], by linarith⟩

/-- The Gaussian of a Lagrangian pair is a Schwartz function. -/
theorem gauS_coe {r : ℂ} {P R : CMat d} (hL : IsLagr P R) (hr : r ^ 2 = P.det) (η : Pos d) :
    (gauS r P R η : Pos d → ℂ) = gau r P R η := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_param_bound r P R η
  refine asSchwartz_coe ⟨⟨gau r P R η, contDiff_gau r P R η, fun k n => ?_⟩, rfl⟩
  obtain ⟨C, -, hC⟩ := gau_bound_fun d k n A
  exact ⟨C, hC r P R η hL hr h1 h2 h3 h4⟩

theorem gauS_apply {r : ℂ} {P R : CMat d} (hL : IsLagr P R) (hr : r ^ 2 = P.det) (η y : Pos d) :
    gauS r P R η y = gau r P R η y := congrFun (gauS_coe hL hr η) y

/-- GAUB.  The Gaussians are Schwartz functions, uniformly for bounded parameters. -/
theorem gau_bound (k n : ℕ) (A : ℝ) : ∃ C, ∀ (r : ℂ) (P R : CMat d) (η : Pos d), IsLagr P R →
    r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) → ‖η‖ ≤ A →
    (gauS r P R η : Pos d → ℂ) = gau r P R η ∧
    ∀ y, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (gauS r P R η) y‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := gau_bound_fun d k n A
  refine ⟨C, fun r P R η hL hr h1 h2 h3 h4 => ⟨gauS_coe hL hr η, fun y => ?_⟩⟩
  rw [gauS_coe hL hr η]
  exact hC r P R η hL hr h1 h2 h3 h4 y

/-- The initial Gaussian as a function. -/
theorem gau0_coe (η : Pos d) : (gau0 η : Pos d → ℂ) = gau 1 1 (I • 1) η :=
  gauS_coe isLagr_one (by simp) η

theorem gau0_apply (η y : Pos d) :
    gau0 η y = cexp (I * ((⟪η, y⟫_ℝ : ℝ) : ℂ) - ((‖y‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [gau0_coe, gau_one]

/-! ## 5. Bounded families under continuous linear maps, Fourier transforms -/

/-- A continuous linear map of the Schwartz space maps bounded families to bounded families. -/
theorem exists_bound_of_clm (L : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)) (β : ℕ → ℕ → ℝ) :
    ∃ β' : ℕ → ℕ → ℝ, ∀ v : 𝓢(Pos d, ℂ),
      (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
        ∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (L v) x‖ ≤ β' i j := by
  have key : ∀ i j, ∃ C : ℝ, ∀ v : 𝓢(Pos d, ℂ),
      (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
        ∀ x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (L v) x‖ ≤ C := fun i j => by
    let q : Seminorm ℂ 𝓢(Pos d, ℂ) := (SchwartzMap.seminorm ℂ i j).comp L.toLinearMap
    have hq : Continuous q :=
      ((schwartz_withSeminorms ℂ (Pos d) ℂ).continuous_seminorm (i, j)).comp L.continuous
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Pos d) ℂ) q hq
    refine ⟨C * ∑ m ∈ s, |β m.1 m.2|, fun v hv x => ?_⟩
    have h1 : ∀ m ∈ s, SchwartzMap.seminorm ℂ m.1 m.2 v ≤ ∑ m ∈ s, |β m.1 m.2| := fun m hm =>
      (SchwartzMap.seminorm_le_bound ℂ m.1 m.2 v (abs_nonneg _) fun x =>
        (hv m.1 m.2 x).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun m : ℕ × ℕ => |β m.1 m.2|) (fun _ _ => abs_nonneg _) hm)
    calc ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (L v) x‖ ≤ q v := SchwartzMap.le_seminorm ℂ i j (L v) x
      _ ≤ C * (s.sup (schwartzSeminormFamily ℂ (Pos d) ℂ)) v := hC v
      _ ≤ _ := by
          gcongr
          exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1
  choose β' hβ' using key
  exact ⟨β', fun v hv i j x => hβ' i j v hv x⟩

/-- The Gaussians with parameters bounded by `A` as one bounded family. -/
theorem gau_family (d : ℕ) (A : ℝ) : ∃ β : ℕ → ℕ → ℝ, ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) →
      ‖η‖ ≤ A → ∀ k n y, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (gauS r P R η) y‖ ≤ β k n := by
  choose β hβ using fun k n => gau_bound (d := d) k n A
  exact ⟨β, fun r P R η hL hr h1 h2 h3 h4 k n => (hβ k n r P R η hL hr h1 h2 h3 h4).2⟩

/-- The Fourier transforms of a bounded family are a bounded family. -/
theorem fourier_family (β : ℕ → ℕ → ℝ) : ∃ β' : ℕ → ℕ → ℝ, ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
      ∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (𝓕 v : 𝓢(Pos d, ℂ)) x‖ ≤ β' i j :=
  exists_bound_of_clm (FourierTransform.fourierCLM ℂ 𝓢(Pos d, ℂ)) β

/-- GAUB, Fourier side.  The Fourier transforms of the Gaussians are a bounded family of Schwartz
functions. -/
theorem gau_fourier_bound (k n : ℕ) (A : ℝ) : ∃ C, ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) →
      ‖η‖ ≤ A → ∀ κ, ‖κ‖ ^ k * ‖iteratedFDeriv ℝ n (𝓕 (gauS r P R η) : 𝓢(Pos d, ℂ)) κ‖ ≤ C := by
  obtain ⟨β, hβ⟩ := gau_family d A
  obtain ⟨β', hβ'⟩ := fourier_family (d := d) β
  exact ⟨β' k n, fun r P R η hL hr h1 h2 h3 h4 =>
    hβ' _ (hβ r P R η hL hr h1 h2 h3 h4) k n⟩

/-- `∫ |x|^k |v(x)| dx` is bounded on bounded families. -/
theorem integral_family (β : ℕ → ℕ → ℝ) (k : ℕ) : ∃ C : ℝ, ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) →
      Integrable (fun x => ‖x‖ ^ k * ‖v x‖) ∧ ∫ x, ‖x‖ ^ k * ‖v x‖ ≤ C := by
  set l := (volume : Measure (Pos d)).integrablePower with hl
  refine ⟨2 ^ l * (∫ x : Pos d, (1 + ‖x‖) ^ (-(l : ℝ))) * (|β 0 0| + |β (k + l) 0|), fun v hv =>
    ⟨v.integrable_pow_mul volume k, ?_⟩⟩
  have h := v.integral_pow_mul_iteratedFDeriv_le ℂ volume k 0
  simp only [norm_iteratedFDeriv_zero] at h
  refine h.trans ?_
  have h0 : 0 ≤ ∫ x : Pos d, (1 + ‖x‖) ^ (-(l : ℝ)) :=
    integral_nonneg fun x => by positivity
  have h1 : ∀ i j, SchwartzMap.seminorm ℂ i j v ≤ |β i j| := fun i j =>
    SchwartzMap.seminorm_le_bound ℂ i j v (abs_nonneg _) fun x => (hv i j x).trans (le_abs_self _)
  gcongr
  · exact h1 0 0
  · exact h1 _ 0

/-- `∫ |κ|^k |𝓕G(κ)| dκ` is bounded for the Gaussians `G` with bounded parameters. -/
theorem gau_fourier_integral_bound (k : ℕ) (A : ℝ) : ∃ C : ℝ, ∀ (r : ℂ) (P R : CMat d) (η : Pos d),
    IsLagr P R → r ^ 2 = P.det → ‖r⁻¹‖ ≤ A → (∀ i j, ‖P i j‖ ≤ A) → (∀ i j, ‖R i j‖ ≤ A) →
      ‖η‖ ≤ A → Integrable (fun κ => ‖κ‖ ^ k * ‖𝓕 (gauS r P R η : Pos d → ℂ) κ‖) ∧
        ∫ κ, ‖κ‖ ^ k * ‖𝓕 (gauS r P R η : Pos d → ℂ) κ‖ ≤ C := by
  obtain ⟨β, hβ⟩ := gau_family d A
  obtain ⟨β', hβ'⟩ := fourier_family (d := d) β
  obtain ⟨C, hC⟩ := integral_family (d := d) β' k
  refine ⟨C, fun r P R η hL hr h1 h2 h3 h4 => ?_⟩
  have h := hC _ (hβ' _ (hβ r P R η hL hr h1 h2 h3 h4))
  rwa [SchwartzMap.fourier_coe] at h

/-! ## 6. Continuity in the parameters -/

/-- `gau` depends continuously on all parameters. -/
theorem continuous_gau_param {X : Type*} [TopologicalSpace X] {r : X → ℂ} {P R : X → CMat d}
    {η y : X → Pos d} (hr : Continuous r) (hr0 : ∀ x, r x ≠ 0)
    (hP : ∀ i j, Continuous fun x => P x i j) (hR : ∀ i j, Continuous fun x => R x i j)
    (hu : ∀ x, IsUnit (P x).det) (hη : Continuous η) (hy : Continuous y) :
    Continuous fun x => gau (r x) (P x) (R x) (η x) (y x) := by
  have hK : Continuous fun x => (P x)⁻¹ := continuous_matrix (continuous_inv_apply hP hu)
  have hRc : Continuous R := continuous_matrix hR
  have hb : Continuous fun x => imPart (P x) := continuous_matrix fun i j =>
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp (hP i j))
  have hyc : Continuous fun x => cv (y x) := continuous_cv.comp hy
  have hηc : Continuous fun x => cv (η x) := continuous_cv.comp hη
  refine (hr.inv₀ hr0).mul (Complex.continuous_exp.comp (((continuous_const.mul ?_).add
    (continuous_const.mul ?_)).sub (continuous_const.mul ?_)))
  · exact hyc.dotProduct ((hRc.matrix_mul hK).matrix_mulVec hyc)
  · exact hηc.dotProduct (hK.matrix_mulVec hyc)
  · exact hηc.dotProduct ((hK.matrix_mul hb).matrix_mulVec hηc)

/-- On a compact set the parameters of a continuous family have a common bound. -/
theorem exists_bound_path {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {M : X → Phase d →L[ℝ] Phase d} {r : X → ℂ} (hM : ContinuousOn M s) (hr : ContinuousOn r s)
    (hr0 : ∀ x ∈ s, r x ≠ 0) (E : ℝ) : ∃ A : ℝ, E ≤ A ∧ ∀ x ∈ s, ‖(r x)⁻¹‖ ≤ A ∧
      (∀ i j, ‖cornerP (M x) i j‖ ≤ A) ∧ ∀ i j, ‖cornerR (M x) i j‖ ≤ A := by
  obtain ⟨A₁, h1⟩ := hs.exists_bound_of_continuousOn (hr.inv₀ hr0)
  choose A₂ h2 using fun i j => hs.exists_bound_of_continuousOn
    ((continuous_cornerP_apply (d := d) i j).comp_continuousOn hM)
  choose A₃ h3 using fun i j => hs.exists_bound_of_continuousOn
    ((continuous_cornerR_apply (d := d) i j).comp_continuousOn hM)
  have h : ∀ (B : Fin d → Fin d → ℝ) (i j : Fin d), B i j ≤ ∑ i, ∑ j, |B i j| := fun B i j =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have h0 : ∀ B : Fin d → Fin d → ℝ, 0 ≤ ∑ i, ∑ j, |B i j| := fun B =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 := h0 A₂
  have e3 := h0 A₃
  refine ⟨|E| + |A₁| + ∑ i, ∑ j, |A₂ i j| + ∑ i, ∑ j, |A₃ i j|, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · linarith [le_abs_self E, abs_nonneg A₁]
  · have := h1 x hx
    rw [Pi.inv_apply] at this
    linarith [le_abs_self A₁, abs_nonneg E]
  · intro i j
    have := h2 i j x hx
    simp only [Function.comp_apply] at this
    linarith [h A₂ i j, abs_nonneg A₁, abs_nonneg E]
  · intro i j
    have := h3 i j x hx
    simp only [Function.comp_apply] at this
    linarith [h A₃ i j, abs_nonneg A₁, abs_nonneg E]

end Ret

end NextOrder

module

public import NextOrder.OneTheorem.DefsLocal

/-!
# Kernels given by sums over orthonormal functions (for Lemma 7)

`φ_i` are bounded continuous functions, `a_i ≥ 0` numbers, `kq φ a x y = ∑ a_i φ_i(x) conj φ_i(y)`;
so `tker k e φ F = kq φ (F(e_i/k))`.  No operator is used.

* `C7.hs_identity`: `∑_{i,j} a_i a_j |∫ g φ_i conj φ_j|² = ∫∫ g(x)g(y) |kq φ a x y|² dx dy`; this is
  the square of the Hilbert-Schmidt norm of `Q g Q` for `a = Q²`.
* `C7.reduction_core`: Lemma 7 for a fixed `h`, with one cut-off (the measure `ν`).  With
  `B_ij = ∫ conj φ_i φ_j dν`, `G_ij = ∫ g φ_i conj φ_j dμ`, `y_i = z_i q_i`, `|z_i| ≤ q_i³`

      ∑ y_i ∫ g |φ_i|² dμ = ∑_i z_i ∫ g φ_i w_i dμ + ∑_{i,j} z_i q_j B_ij G_ij ,

  `w_i(y) = q_i conj φ_i(y) - ∫ conj φ_i(x) kq φ q x y dν(x)`, the part of the kernel that lies
  outside of the cut-off.  The double sum is estimated with the inequality of Cauchy and Schwarz:
  `|z_i q_j B_ij G_ij| ≤ (q_i²|B_ij|)(q_i q_j|G_ij|)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace NextOrder.OneTheorem.Upper

namespace C7

variable {d : ℕ}

/-- The kernel `∑_i a_i φ_i(x) conj φ_i(y)`. -/
def kq (φ : ℕ → Pos d → ℂ) (a : ℕ → ℝ) (x y : Pos d) : ℂ :=
  ∑' i, (a i : ℂ) * φ i x * conj (φ i y)

theorem tker_eq_kq (k : ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (F : ℝ → ℝ) :
    tker k e φ F = kq φ fun i => F (e i / k) := rfl

/-- The numbers `∫ g φ_i conj φ_j dμ`. -/
def Gm (μ : Measure (Pos d)) (φ : ℕ → Pos d → ℂ) (g : Pos d → ℝ) (i j : ℕ) : ℂ :=
  ∫ x, (g x : ℂ) * φ i x * conj (φ j x) ∂μ

variable {φ : ℕ → Pos d → ℂ} {β a : ℕ → ℝ} {μ ν : Measure (Pos d)} {g : Pos d → ℝ}

theorem norm_term_le (hβ : ∀ i x, ‖φ i x‖ ≤ β i) (ha : ∀ i, 0 ≤ a i) (i : ℕ) (x y : Pos d) :
    ‖(a i : ℂ) * φ i x * conj (φ i y)‖ ≤ a i * β i ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i), RCLike.norm_conj, sq,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hβ i x) (hβ i y) (norm_nonneg _)
    ((norm_nonneg _).trans (hβ i x))) (ha i)

theorem hasSum_kq (hβ : ∀ i x, ‖φ i x‖ ≤ β i) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable fun i => a i * β i ^ 2) (x y : Pos d) :
    HasSum (fun i => (a i : ℂ) * φ i x * conj (φ i y)) (kq φ a x y) :=
  (Summable.of_norm_bounded hs fun i => norm_term_le hβ ha i x y).hasSum

theorem norm_kq_le (hβ : ∀ i x, ‖φ i x‖ ≤ β i) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable fun i => a i * β i ^ 2) (x y : Pos d) :
    ‖kq φ a x y‖ ≤ ∑' i, a i * β i ^ 2 :=
  tsum_of_norm_bounded hs.hasSum fun i => norm_term_le hβ ha i x y

theorem continuous_kq (hφ : ∀ i, Continuous (φ i)) (hβ : ∀ i x, ‖φ i x‖ ≤ β i) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable fun i => a i * β i ^ 2) :
    Continuous fun p : Pos d × Pos d => kq φ a p.1 p.2 :=
  continuous_tsum (fun i => by have := hφ i; fun_prop) hs fun i p => norm_term_le hβ ha i p.1 p.2

theorem kq_symm (φ : ℕ → Pos d → ℂ) (a : ℕ → ℝ) (x y : Pos d) :
    kq φ a y x = conj (kq φ a x y) := by
  rw [kq, kq, Complex.conj_tsum]
  refine tsum_congr fun i => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- `∑_{i,j} a_i a_j |∫ g φ_i conj φ_j|² = ∫∫ g(x)g(y) |∑ a_i φ_i(x) conj φ_i(y)|² dx dy`. -/
theorem hs_identity [IsFiniteMeasure μ] (hφ : ∀ i, Continuous (φ i)) (hβ : ∀ i x, ‖φ i x‖ ≤ β i)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable fun i => a i * β i ^ 2) (hg : Integrable g μ) :
    HasSum (fun p : ℕ × ℕ => a p.1 * a p.2 * ‖Gm μ φ g p.1 p.2‖ ^ 2)
      (∫ x, ∫ y, g x * g y * ‖kq φ a x y‖ ^ 2 ∂μ ∂μ) := by
  have hβ0 : ∀ i, 0 ≤ β i := fun i => (norm_nonneg _).trans (hβ i 0)
  let T : ℕ → Pos d × Pos d → ℂ := fun i z => (a i : ℂ) * φ i z.1 * conj (φ i z.2)
  have hT : ∀ i z, ‖T i z‖ ≤ a i * β i ^ 2 := fun i z => norm_term_le hβ ha i z.1 z.2
  have hTc : ∀ i, Continuous (T i) := fun i => by have := hφ i; fun_prop
  have hgg : Integrable (fun z : Pos d × Pos d => (g z.1 : ℂ) * (g z.2 : ℂ)) (μ.prod μ) :=
    hg.ofReal.mul_prod hg.ofReal
  let F : ℕ × ℕ → Pos d × Pos d → ℂ := fun p z =>
    (g z.1 : ℂ) * (g z.2 : ℂ) * (T p.1 z * conj (T p.2 z))
  have hb : ∀ (p : ℕ × ℕ) (z : Pos d × Pos d), ‖T p.1 z * conj (T p.2 z)‖ ≤
      a p.1 * β p.1 ^ 2 * (a p.2 * β p.2 ^ 2) :=
    fun p z => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hT _ _) (hT _ _) (norm_nonneg _) (mul_nonneg (ha _) (sq_nonneg _))
  have hFi : ∀ p, Integrable (F p) (μ.prod μ) := fun p =>
    hgg.mul_bdd (Continuous.aestronglyMeasurable (by have := hTc p.1; have := hTc p.2; fun_prop))
      (.of_forall (hb p))
  have h0 : Summable fun p : ℕ × ℕ => a p.1 * β p.1 ^ 2 * (a p.2 * β p.2 ^ 2) :=
    hs.mul_of_nonneg hs (fun i => mul_nonneg (ha i) (sq_nonneg _))
      fun i => mul_nonneg (ha i) (sq_nonneg _)
  have h1 : Summable fun p => ∫ z, ‖F p z‖ ∂(μ.prod μ) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun z => norm_nonneg _) (fun p => ?_)
      (h0.mul_right (∫ z, ‖(g z.1 : ℂ) * (g z.2 : ℂ)‖ ∂(μ.prod μ)))
    rw [← integral_const_mul]
    refine integral_mono (hFi p).norm (hgg.norm.const_mul _) fun z => ?_
    dsimp only [F]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb p z) (norm_nonneg _)
  have h2 := hasSum_integral_of_summable_integral_norm hFi h1
  have h3 : ∀ z, ∑' p, F p z = ((g z.1 * g z.2 * ‖kq φ a z.1 z.2‖ ^ 2 : ℝ) : ℂ) := fun z => by
    have e1 := hasSum_kq hβ ha hs z.1 z.2
    have e2 : HasSum (fun i => conj (T i z)) (conj (kq φ a z.1 z.2)) := Complex.hasSum_conj'.2 e1
    have e3 := e1.mul e2 (Summable.of_norm_bounded h0 fun p => hb p z)
    rw [(e3.mul_left ((g z.1 : ℂ) * (g z.2 : ℂ))).tsum_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h4 : ∀ p, ∫ z, F p z ∂(μ.prod μ) =
      ((a p.1 * a p.2 * ‖Gm μ φ g p.1 p.2‖ ^ 2 : ℝ) : ℂ) := fun p => by
    have e1 : ∀ z, F p z = (a p.1 * a p.2 : ℂ) * (((g z.1 : ℂ) * φ p.1 z.1 * conj (φ p.2 z.1)) *
        conj ((g z.2 : ℂ) * φ p.1 z.2 * conj (φ p.2 z.2))) := fun z => by
      simp only [F, T, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
    simp_rw [e1]
    rw [integral_const_mul, integral_prod_mul (fun x => (g x : ℂ) * φ p.1 x * conj (φ p.2 x))
      fun x => conj ((g x : ℂ) * φ p.1 x * conj (φ p.2 x)), integral_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp only [Gm]
    push_cast; ring
  simp_rw [h3, h4] at h2
  rw [integral_complex_ofReal] at h2
  have h5 := Complex.hasSum_ofReal.1 h2
  have h6 : Integrable (fun z : Pos d × Pos d => g z.1 * g z.2 * ‖kq φ a z.1 z.2‖ ^ 2)
      (μ.prod μ) := by
    refine (hg.mul_prod hg).mul_bdd (c := (∑' i, a i * β i ^ 2) ^ 2)
      (((continuous_kq hφ hβ ha hs).norm.pow 2).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_kq_le hβ ha hs _ _) 2
  rwa [integral_prod _ h6] at h5

/-- `∫ conj φ_i(x) kq φ q x y dν(x) = ∑_j q_j B_ij conj φ_j(y)`, `B_ij = ∫ conj φ_i φ_j dν`. -/
theorem hasSum_cut [IsFiniteMeasure ν] (hφ : ∀ i, Continuous (φ i)) (hβ : ∀ i x, ‖φ i x‖ ≤ β i)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable fun i => a i * β i ^ 2) (i : ℕ) (y : Pos d) :
    HasSum (fun j => (a j : ℂ) * (∫ x, conj (φ i x) * φ j x ∂ν) * conj (φ j y))
      (∫ x, conj (φ i x) * kq φ a x y ∂ν) := by
  have hF : ∀ j x, ‖conj (φ i x) * ((a j : ℂ) * φ j x * conj (φ j y))‖ ≤ β i * (a j * β j ^ 2) :=
    fun j x => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hβ i x) (norm_term_le hβ ha j x y) (norm_nonneg _)
        ((norm_nonneg _).trans (hβ i 0))
  have hi : ∀ j, Integrable (fun x => conj (φ i x) * ((a j : ℂ) * φ j x * conj (φ j y))) ν :=
    fun j => .of_bound (Continuous.aestronglyMeasurable
      (by have := hφ i; have := hφ j; fun_prop)) _ (.of_forall (hF j))
  have h1 := hasSum_integral_of_summable_integral_norm hi ?_
  · have h2 : ∀ j, ∫ x, conj (φ i x) * ((a j : ℂ) * φ j x * conj (φ j y)) ∂ν =
        (a j : ℂ) * (∫ x, conj (φ i x) * φ j x ∂ν) * conj (φ j y) := fun j => by
      rw [← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
    simp_rw [h2, tsum_mul_left] at h1
    exact h1
  · refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun z => norm_nonneg _) (fun j => ?_)
      ((hs.mul_left (β i)).mul_right (ν.real univ))
    refine (integral_mono (hi j).norm (integrable_const _) (hF j)).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, mul_comm]

/-- The inequality of Cauchy and Schwarz for finite sums of complex products. -/
theorem norm_sum_le_sqrt {ι : Type*} (I : Finset ι) (f : ι → ℂ) (u v : ι → ℝ)
    (h : ∀ i ∈ I, ‖f i‖ ≤ u i * v i) :
    ‖∑ i ∈ I, f i‖ ≤ √(∑ i ∈ I, u i ^ 2) * √(∑ i ∈ I, v i ^ 2) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))

/-- **Lemma 7 for a fixed `h`.** -/
theorem reduction_core [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hφ : ∀ i, Continuous (φ i))
    (hβ : ∀ i x, ‖φ i x‖ ≤ β i) {q y : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) {M : ℝ} (hqM : ∀ i, q i ≤ M)
    (hs : Summable fun i => q i * β i ^ 2) (hy : ∀ i, |y i| ≤ q i ^ 4) (hg : Integrable g μ)
    (hbes : ∀ i (J : Finset ℕ), ∑ j ∈ J, ‖∫ x, conj (φ i x) * φ j x ∂ν‖ ^ 2 ≤
      ∫ x, ‖φ i x‖ ^ 2 ∂ν) {L G E : ℝ} (hG0 : 0 ≤ G) (hE0 : 0 ≤ E)
    (hL : ∀ I : Finset ℕ, ∑ i ∈ I, q i ^ 4 * ∫ x, ‖φ i x‖ ^ 2 ∂ν ≤ L)
    (hG : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, ∑ i ∈ I, q i ^ 6 * ‖φ i x‖ ^ 2 ≤ G)
    (hE : ∀ᵐ y ∂μ, ∀ I : Finset ℕ,
      ∑ i ∈ I, ‖q i * conj (φ i y) - ∫ x, conj (φ i x) * kq φ q x y ∂ν‖ ^ 2 ≤ E) :
    (∫ x, g x * ∑' i, y i * ‖φ i x‖ ^ 2 ∂μ) ^ 2 ≤
      2 * L * (∫ x, ∫ y, g x * g y * ‖kq φ (fun i => q i ^ 2) x y‖ ^ 2 ∂μ ∂μ) +
        2 * (G * E) * (∫ x, |g x| ∂μ) ^ 2 := by
  have hβ0 : ∀ i, 0 ≤ β i := fun i => (norm_nonneg _).trans (hβ i 0)
  have hM : 0 ≤ M := (hq 0).trans (hqM 0)
  have hqs : ∀ i, 0 ≤ q i * β i ^ 2 := fun i => mul_nonneg (hq i) (sq_nonneg _)
  have hpow : ∀ n : ℕ, Summable fun i => q i ^ (n + 1) * β i ^ 2 := fun n =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hq i) _) (sq_nonneg _)) (fun i => by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq i) (hqM i) n) (hqs i))
      (hs.mul_left (M ^ n))
  -- the Hilbert-Schmidt norm
  set H := ∫ x, ∫ y, g x * g y * ‖kq φ (fun i => q i ^ 2) x y‖ ^ 2 ∂μ ∂μ with hH
  have hHS := hs_identity hφ hβ (a := fun i => q i ^ 2) (fun i => sq_nonneg _) (hpow 1) hg
  rw [← hH] at hHS
  have hterm0 : ∀ p : ℕ × ℕ, 0 ≤ q p.1 ^ 2 * q p.2 ^ 2 * ‖Gm μ φ g p.1 p.2‖ ^ 2 := fun p => by
    positivity
  have hH0 : 0 ≤ H := hHS.nonneg hterm0
  have hL0 : 0 ≤ L := by simpa using hL ∅
  -- the factorisation of `y`
  let z : ℕ → ℝ := fun i => if q i = 0 then 0 else y i / q i
  have hz1 : ∀ i, y i = z i * q i := fun i => by
    by_cases h : q i = 0
    · have := hy i
      rw [h] at this
      simp only [z, h, ite_true, mul_zero]
      simpa using this
    · simp only [z, h, ite_false]; rw [div_mul_cancel₀ _ h]
  have hz2 : ∀ i, |z i| ≤ q i ^ 3 := fun i => by
    by_cases h : q i = 0
    · simp [z, h]
    · simp only [z, h, ite_false]
      have h1 : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm h)
      rw [abs_div, abs_of_pos h1, div_le_iff₀ h1, ← pow_succ]
      exact hy i
  let B : ℕ → ℕ → ℂ := fun i j => ∫ x, conj (φ i x) * φ j x ∂ν
  let v : ℕ → Pos d → ℂ := fun i y => ∫ x, conj (φ i x) * kq φ q x y ∂ν
  have hv : ∀ i y, HasSum (fun j => (q j : ℂ) * B i j * conj (φ j y)) (v i y) := fun i y =>
    hasSum_cut hφ hβ hq hs i y
  have hBb : ∀ i j, ‖B i j‖ ≤ β i * β j * ν.real univ := fun i j => by
    refine (norm_integral_le_of_norm_le_const (C := β i * β j) (.of_forall fun x => ?_))
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hβ _ _) (hβ _ _) (norm_nonneg _) (hβ0 i)
  have hvb : ∀ i j y, ‖(q j : ℂ) * B i j * conj (φ j y)‖ ≤ q j * β j ^ 2 * (β i * ν.real univ) :=
    fun i j y => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq j), RCLike.norm_conj]
      calc q j * ‖B i j‖ * ‖φ j y‖ ≤ q j * (β i * β j * ν.real univ) * β j :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hBb i j) (hq j)) (hβ _ _) (norm_nonneg _)
              (mul_nonneg (hq j) (mul_nonneg (mul_nonneg (hβ0 i) (hβ0 j)) measureReal_nonneg))
        _ = _ := by ring
  have hvs : ∀ i, Summable fun j => q j * β j ^ 2 * (β i * ν.real univ) := fun i => hs.mul_right _
  have hvc : ∀ i, Continuous (v i) := fun i => by
    have e1 : v i = fun y => ∑' j, (q j : ℂ) * B i j * conj (φ j y) :=
      funext fun y => (hv i y).tsum_eq.symm
    rw [e1]
    exact continuous_tsum (fun j => by have := hφ j; fun_prop) (hvs i) (hvb i)
  have hvB : ∀ i y, ‖v i y‖ ≤ ∑' j, q j * β j ^ 2 * (β i * ν.real univ) := fun i y => by
    rw [← (hv i y).tsum_eq]
    exact tsum_of_norm_bounded (hvs i).hasSum fun j => hvb i j y
  have hgC : Integrable (fun x => (g x : ℂ)) μ := hg.ofReal
  have hgi : ∀ i, Integrable (fun x => (g x : ℂ) * φ i x) μ := fun i =>
    hgC.mul_bdd (hφ i).aestronglyMeasurable (.of_forall (hβ i))
  -- the part inside of the cut-off
  have hin : ∀ i, HasSum (fun j => (q j : ℂ) * B i j * Gm μ φ g i j)
      (∫ x, (g x : ℂ) * φ i x * v i x ∂μ) := fun i => by
    have hF : ∀ j, Integrable (fun x => (g x : ℂ) * φ i x * ((q j : ℂ) * B i j * conj (φ j x))) μ :=
      fun j => (hgi i).mul_bdd (Continuous.aestronglyMeasurable (by have := hφ j; fun_prop))
        (.of_forall (hvb i j))
    have h1 := hasSum_integral_of_summable_integral_norm hF ?_
    · have h2 : ∀ j, ∫ x, (g x : ℂ) * φ i x * ((q j : ℂ) * B i j * conj (φ j x)) ∂μ =
          (q j : ℂ) * B i j * Gm μ φ g i j := fun j => by
        rw [Gm, ← integral_const_mul ((q j : ℂ) * B i j)]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
      have h3 : ∀ x, ∑' j, (g x : ℂ) * φ i x * ((q j : ℂ) * B i j * conj (φ j x)) =
          (g x : ℂ) * φ i x * v i x := fun x => by rw [tsum_mul_left, (hv i x).tsum_eq]
      rw [funext h2, funext h3] at h1
      exact h1
    · refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun z => norm_nonneg _)
        (fun j => ?_) ((hvs i).mul_right (∫ x, ‖(g x : ℂ) * φ i x‖ ∂μ))
      rw [← integral_const_mul (q j * β j ^ 2 * (β i * ν.real univ))]
      refine integral_mono (hF j).norm ((hgi i).norm.const_mul _) fun x => ?_
      dsimp only
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hvb i j x) (norm_nonneg _)
  have hT2 : ∀ I : Finset ℕ, ‖∑ i ∈ I, (z i : ℂ) * ∫ x, (g x : ℂ) * φ i x * v i x ∂μ‖ ≤
      √L * √H := fun I => by
    have h1 : Tendsto (fun J : Finset ℕ => ‖∑ i ∈ I, (z i : ℂ) *
        ∑ j ∈ J, (q j : ℂ) * B i j * Gm μ φ g i j‖) atTop
        (𝓝 ‖∑ i ∈ I, (z i : ℂ) * ∫ x, (g x : ℂ) * φ i x * v i x ∂μ‖) :=
      (tendsto_finsetSum _ fun i _ => (hin i).const_mul _).norm
    refine le_of_tendsto' h1 fun J => ?_
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (norm_sum_le_sqrt _ _ (fun p => q p.1 ^ 2 * ‖B p.1 p.2‖)
      (fun p => q p.1 * q p.2 * ‖Gm μ φ g p.1 p.2‖) fun p _ => ?_).trans ?_
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (hq _)]
      calc |z p.1| * (q p.2 * ‖B p.1 p.2‖ * ‖Gm μ φ g p.1 p.2‖)
          ≤ q p.1 ^ 3 * (q p.2 * ‖B p.1 p.2‖ * ‖Gm μ φ g p.1 p.2‖) :=
            mul_le_mul_of_nonneg_right (hz2 _) (mul_nonneg (mul_nonneg (hq _) (norm_nonneg _))
              (norm_nonneg _))
        _ = _ := by ring
    · refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      · rw [Finset.sum_product]
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hL I)
        have e1 : ∀ j, (q i ^ 2 * ‖B i j‖) ^ 2 = q i ^ 4 * ‖B i j‖ ^ 2 := fun j => by ring
        simp only [e1]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hbes i J) (pow_nonneg (hq i) _)
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          (sum_le_hasSum (I ×ˢ J) (fun p _ => hterm0 p) hHS)
        ring
  -- the part outside
  have hT1 : ∀ I : Finset ℕ, ‖∫ x, (g x : ℂ) * ∑ i ∈ I, (z i : ℂ) * φ i x *
      (q i * conj (φ i x) - v i x) ∂μ‖ ≤ √(G * E) * ∫ x, |g x| ∂μ := fun I => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg.abs.const_mul _) ?_
    filter_upwards [hG, hE] with x h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (norm_sum_le_sqrt _ _ (fun i => q i ^ 3 * ‖φ i x‖)
      (fun i => ‖q i * conj (φ i x) - v i x‖) fun i _ => ?_).trans ?_
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := hz2 i
      gcongr
    · rw [Real.sqrt_mul hG0]
      refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (h2 I)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h1 I)
      ring
  -- finite sums
  have hsq : ∀ i, Integrable (fun x => g x * (y i * ‖φ i x‖ ^ 2)) μ := fun i =>
    hg.mul_bdd (c := |y i| * β i ^ 2) (Continuous.aestronglyMeasurable (by have := hφ i; fun_prop))
      (.of_forall fun x => by
        rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
        have := hβ i x
        gcongr)
  have hsplit : ∀ I : Finset ℕ, ((∑ i ∈ I, ∫ x, g x * (y i * ‖φ i x‖ ^ 2) ∂μ : ℝ) : ℂ) =
      (∫ x, (g x : ℂ) * ∑ i ∈ I, (z i : ℂ) * φ i x * (q i * conj (φ i x) - v i x) ∂μ) +
        ∑ i ∈ I, (z i : ℂ) * ∫ x, (g x : ℂ) * φ i x * v i x ∂μ := fun I => by
    have hvi : ∀ i, Integrable (fun x => (g x : ℂ) * φ i x * v i x) μ := fun i =>
      (hgi i).mul_bdd (hvc i).aestronglyMeasurable (.of_forall (hvB i))
    have hci : ∀ i, Integrable (fun x => (g x : ℂ) * φ i x * conj (φ i x)) μ := fun i =>
      (hgi i).mul_bdd (c := β i) (Continuous.aestronglyMeasurable (by have := hφ i; fun_prop))
        (.of_forall fun x => by rw [RCLike.norm_conj]; exact hβ i x)
    have e1 : ∀ x, (g x : ℂ) * ∑ i ∈ I, (z i : ℂ) * φ i x * (q i * conj (φ i x) - v i x) =
        ∑ i ∈ I, ((z i * q i : ℂ) * ((g x : ℂ) * φ i x * conj (φ i x)) -
          z i * ((g x : ℂ) * φ i x * v i x)) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e1]
    have hi2 : ∀ i, Integrable (fun x => (z i * q i : ℂ) * ((g x : ℂ) * φ i x * conj (φ i x)) -
        z i * ((g x : ℂ) * φ i x * v i x)) μ := fun i =>
      ((hci i).const_mul _).sub ((hvi i).const_mul _)
    rw [integral_finsetSum _ fun i _ => hi2 i, ← Finset.sum_add_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub ((hci i).const_mul _) ((hvi i).const_mul _), integral_const_mul,
      integral_const_mul, sub_add_cancel, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hz1 i, mul_assoc (g x : ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hfin : ∀ I : Finset ℕ, (∑ i ∈ I, ∫ x, g x * (y i * ‖φ i x‖ ^ 2) ∂μ) ^ 2 ≤
      2 * L * H + 2 * (G * E) * (∫ x, |g x| ∂μ) ^ 2 := fun I => by
    have h1 : |∑ i ∈ I, ∫ x, g x * (y i * ‖φ i x‖ ^ 2) ∂μ| ≤
        √(G * E) * (∫ x, |g x| ∂μ) + √L * √H := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit I]
      exact (norm_add_le _ _).trans (add_le_add (hT1 I) (hT2 I))
    have h2 := Real.sq_sqrt (mul_nonneg hG0 hE0)
    have h3 := Real.sq_sqrt hL0
    have h4 := Real.sq_sqrt hH0
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (add_sq_le.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, h2, h3, h4]
    ring
  have hy2 : ∀ i x, ‖y i * ‖φ i x‖ ^ 2‖ ≤ q i ^ 4 * β i ^ 2 := fun i x => by
    rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
    exact mul_le_mul (hy i) (pow_le_pow_left₀ (norm_nonneg _) (hβ i x) 2) (by positivity)
      (pow_nonneg (hq i) _)
  have hlast := hasSum_integral_of_summable_integral_norm hsq
    (Summable.of_nonneg_of_le (fun p => integral_nonneg fun z => norm_nonneg _) (fun i => by
      rw [← integral_const_mul]
      refine integral_mono (hsq i).norm (hg.norm.const_mul _) fun x => ?_
      dsimp only
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy2 i x) (norm_nonneg _))
      ((hpow 3).mul_right (∫ x, ‖g x‖ ∂μ)))
  simp_rw [tsum_mul_left] at hlast
  exact le_of_tendsto' (hlast.pow 2) hfin

end C7

end NextOrder.OneTheorem.Upper

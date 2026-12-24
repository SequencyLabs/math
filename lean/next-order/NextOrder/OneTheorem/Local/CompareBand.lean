module

public import NextOrder.OneTheorem.Local.Duhamel
public import NextOrder.OneTheorem.Stub.B2
public import NextOrder.Locality.Trace

/-!
# The kernels near the centre (package B3, second part)

`tker k e φ F` is the kernel of `F(K/k)` on the torus, `wker k m u' χ F` the kernel on `ℝ^d`.

* `hasSum_cof`: Parseval's identity for the coefficients `⟨W_i, v⟩`, `W_i = cb(·-z)φ_i`.
* `duhamel_local`, `err_le`: `F(e_i/k)⟨W_i, pt_y⟩ = ⟨W_i, F(K'/k)pt_y⟩ + O(k^∞)` in `ℓ²(i)`.
* `smooth_diff_le`: the factor `F(e_i/k)` times the difference of `φ_i` and its smoothed value is
  `O(k^∞)(1+|e_i|)^{-(d+1)}`.  For `e_i ≤ 1/2` this is `sub_smv_le`; for `e_i > 1/2` the number
  `F(e_i/k)` is small.
* `near_of`: the comparison for a class of functions of the energy; `ker_near` (Lemma 4.1) and
  `ker_near_gSm` (Lemma 4.2, in `CompareStep`) are the cases `Q(·-E/k)` and `gSm κ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

namespace B3

/-! ## 1. The cut-off function and the vectors `W_i` -/

theorem contDiff_cbz (z : Pos d) : ContDiff ℝ ∞ fun x : Pos d => cb (x - z) :=
  contDiff_cb.comp (contDiff_id.sub contDiff_const)

theorem continuous_cbz (z : Pos d) : Continuous fun x : Pos d => (cb (x - z) : ℂ) :=
  continuous_ofReal.comp (contDiff_cbz z).continuous

theorem norm_cb_le (x : Pos d) : ‖(cb x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cb_mem x).1]; exact (cb_mem x).2

theorem cbz_eq_zero {x z : Pos d} (h : 1 ≤ ‖x - z‖) : cb (x - z) = 0 :=
  cb_eq_zero (by linarith)

theorem memLp_cbz (z : Pos d) : MemLp (fun x : Pos d => (cb (x - z) : ℂ)) ∞ volume :=
  memLp_top_of_bound (continuous_cbz z).aestronglyMeasurable 1 (.of_forall fun _ => norm_cb_le _)

/-- Multiplication by `cb(·-z)`. -/
def cutz (z : Pos d) : L2 d →L[ℂ] L2 d := opX fun x => cb (x - z)

theorem cutz_ae (z : Pos d) (v : L2 d) : ∀ᵐ x, cutz z v x = cb (x - z) * v x :=
  Kinetic.mulFn_ae (memLp_cbz z) v

theorem norm_cutz_le (z : Pos d) (v : L2 d) : ‖cutz z v‖ ≤ ‖v‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cutz_ae z v] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cb_le _)

theorem memLp_wv (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ) :
    MemLp (fun x => (cb (x - z) : ℂ) * φ x) 2 volume := by
  refine ((continuous_cbz z).mul h).memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall z 1) fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  change (cb (x - z) : ℂ) * φ x = 0
  rw [cbz_eq_zero hx.le, ofReal_zero, zero_mul]

/-- The vector `W = cb(·-z)φ` of `L²(ℝ^d)`. -/
def wv (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ) : L2 d := (memLp_wv z h).toLp

theorem wv_ae (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ) :
    ∀ᵐ x, wv z h x = cb (x - z) * φ x := (memLp_wv z h).coeFn_toLp

theorem inner_wv (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ) (v : L2 d) :
    ⟪wv z h, v⟫_ℂ = ∫ x, conj (φ x) * (cb (x - z) * v x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wv_ae z h] with x hx
  rw [hx, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

theorem inner_wv_eq (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ) (v : L2 d) :
    ⟪wv z h, v⟫_ℂ = ∫ x, conj (φ x) * cutz z v x := by
  rw [inner_wv]
  refine integral_congr_ae ?_
  filter_upwards [cutz_ae z v] with x hx
  rw [hx]

theorem smv_eq (k : ℝ) (χ : 𝓢(Pos d, ℂ)) (z : Pos d) {φ : Pos d → ℂ} (h : Continuous φ)
    (y : Pos d) : smv k χ z φ y = conj ⟪wv z h, pt k y χ⟫_ℂ := by
  rw [inner_wv, ← integral_conj, smv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, conj_conj, conj_ofReal]
  ring

theorem apply_hamh (h : ℝ) (m U : Pos d → ℝ) (w v : L2 d) :
    ⟪w, hamh h m U v⟫_ℂ = ((h⁻¹ : ℝ) : ℂ) * ⟪w, ham h m U v⟫_ℂ := by
  rw [hamh, _root_.smul_apply, inner_smul_right]

/-! ## 2. Parseval's identity -/

section Setting
variable {q : ℕ} {ℓ k : ℝ} {z : Pos d} {u u' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

theorem cont (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (i : ℕ) : Continuous (φ i) :=
  (hL.eig.smooth i).continuous

theorem side_pos (hL : LocalAt B K v₀ q ℓ k z u u' e φ) : 0 < ℓ := by linarith [hL.side]

/-- The coefficients `⟨W_i, v⟩ = ⟨φ_i, cb(·-z)v⟩`. -/
def cof (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (v : L2 d) (i : ℕ) : ℂ := ⟪wv z (cont hL i), v⟫_ℂ

variable (hL : LocalAt B K v₀ q ℓ k z u u' e φ)
include hL

theorem cof_sub (v w : L2 d) (i : ℕ) : cof hL (v - w) i = cof hL v i - cof hL w i :=
  inner_sub_right _ _ _

theorem hasSum_cof (v w : L2 d) :
    HasSum (fun i => conj (cof hL v i) * cof hL w i) ⟪cutz z v, cutz z w⟫_ℂ := by
  have h0 : ∀ v : L2 d, ∀ᵐ x, x ∉ Metric.ball z 1 → cutz z v x = 0 := fun v => by
    filter_upwards [cutz_ae z v] with x hx h1
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at h1
    rw [hx, cbz_eq_zero h1, ofReal_zero, zero_mul]
  have h1 := hL.eig.hasSum_ball (side_pos hL) (z := z) (r := 1) (by linarith [hL.side])
    (Lp.memLp (cutz z v)) (Lp.memLp (cutz z w)) (h0 v) (h0 w)
  simp only [cof, inner_wv_eq]
  convert h1 using 1
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [RCLike.inner_apply]
  ring

theorem hasSum_cof_sq (v : L2 d) : HasSum (fun i => ‖cof hL v i‖ ^ 2) (‖cutz z v‖ ^ 2) := by
  have h1 := hasSum_cof hL v v
  have h2 : ⟪cutz z v, cutz z v⟫_ℂ = ((‖cutz z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2] at h1
  simp only [conj_mul'] at h1
  exact Complex.hasSum_ofReal.1 (by exact_mod_cast h1)

/-- Bessel's inequality. -/
theorem sum_cof_sq_le (S : Finset ℕ) (v : L2 d) : ∑ i ∈ S, ‖cof hL v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  refine (sum_le_hasSum S (fun i _ => by positivity) (hasSum_cof_sq hL v)).trans ?_
  gcongr
  exact norm_cutz_le z v

theorem norm_cof_le (v : L2 d) (i : ℕ) : ‖cof hL v i‖ ≤ ‖v‖ := by
  have h1 := sum_cof_sq_le hL {i} v
  rw [Finset.sum_singleton] at h1
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-! ## 3. Duhamel's formula in the setting of Lemma 4 -/

/-- `⟨φ_i, K'ψ⟩` in terms of `e_i⟨φ_i, ψ⟩`: on the support of `cb(·-z)` the potentials agree. -/
theorem integral_Kop (i : ℕ) (v : Pos d → ℂ) :
    ∫ x, conj (Kop k u' (φ i) x) * (cb (x - z) * v x) =
      e i * ∫ x, conj (φ i x) * (cb (x - z) * v x) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rcases le_total ‖x - z‖ 1 with h | h
  · have h1 := hL.eig.eig i x
    rw [hL.eq x h] at h1
    rw [Kop, h1, map_mul, conj_ofReal]
    ring
  · rw [cbz_eq_zero h]; simp

end Setting

/-- **(B3.1).** `⟨W_i, e^{itK'/k}pt_y⟩ = e^{ite_i/k}⟨W_i, pt_y⟩`, up to `O(|t| k^∞)` in `ℓ²(i)`. -/
theorem duhamel_local (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (q : ℕ) (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k →
    k ≤ 1 → ∀ hL : LocalAt B K v₀ q ℓ k z u u' e φ, ∀ y, ‖y - z‖ ≤ 1 / 16 →
    ∀ (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ), |t| ≤ t₀ →
      ‖∑ i ∈ S, a i * (cexp (I * t * (e i / k : ℝ)) * cof hL (pt k y χ) i -
        cof hL (Ug k m u' t (pt k y χ)) i)‖ ≤ |t| * (A * k ^ n * √(∑ i ∈ S, ‖a i‖ ^ 2)) := by
  obtain ⟨A, hA, H⟩ := prop_pt_weak hF (n + 1)
  refine ⟨A, hA, fun q ℓ k z u u' e φ hk hk1 hL y hy S a t ht => ?_⟩
  have h0 := fun s (hs : |s| ≤ t₀) => H u' hL.pot k hk hk1 s hs y z hy
  choose! r hr1 hr2 hr3 using h0
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine duhamel_dual (hamh k m u') (pt k y χ) (fun i => wv z (cont hL i)) (fun i => e i / k) S
    (fun s i => ((k⁻¹ : ℝ) : ℂ) * ∫ x, conj (φ i x) * r s x) (by positivity) (fun s hs i _ => ?_)
    (fun s hs => ?_) a ht
  · have h1 := hr3 s hs (φ i) (hL.eig.smooth i)
    rw [integral_Kop hL, ← inner_wv z (cont hL i), ← inner_wv z (cont hL i)] at h1
    rw [apply_hamh]
    change _ * ⟪_, ham k m u' (Ug k m u' s _)⟫_ℂ = _ * ⟪_, Ug k m u' s _⟫_ℂ - _
    rw [eq_sub_of_add_eq h1.symm]
    push_cast
    ring
  · have h2 : ∀ᵐ x, x ∉ Metric.ball z 1 → r s x = 0 := by
      filter_upwards [hr2 s hs] with x hx h1
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at h1
      exact hx h1
    have h3 := hL.eig.hasSum_ball (side_pos hL) (z := z) (r := 1) (by linarith [hL.side])
      (Lp.memLp (r s)) (Lp.memLp (r s)) h2 h2
    simp only [conj_mul'] at h3
    have h4 : ∫ x, ((‖r s x‖ : ℂ)) ^ 2 = ((‖r s‖ ^ 2 : ℝ) : ℂ) := by
      rw [← (Kinetic.integral_norm_sq_lp (r s)).2, ← integral_complex_ofReal]
      simp
    rw [h4] at h3
    have h5 : HasSum (fun i => ‖∫ x, conj (φ i x) * r s x‖ ^ 2) (‖r s‖ ^ 2) :=
      Complex.hasSum_ofReal.1 (by exact_mod_cast h3)
    have h6 := sum_le_hasSum S (fun i _ => by positivity) h5
    simp_rw [norm_mul, mul_pow, Complex.norm_real, ← Finset.mul_sum, norm_inv,
      Real.norm_of_nonneg hk.le]
    have h7 : ‖r s‖ ≤ A * k ^ (n + 1) := hr1 s hs
    calc k⁻¹ ^ 2 * ∑ i ∈ S, ‖∫ x, conj (φ i x) * r s x‖ ^ 2 ≤ k⁻¹ ^ 2 * ‖r s‖ ^ 2 := by gcongr
      _ ≤ k⁻¹ ^ 2 * (A * k ^ (n + 1)) ^ 2 := by gcongr
      _ = A ^ 2 * (k ^ n) ^ 2 := by rw [pow_succ k n]; field_simp

/-- **`F(e_i/k)⟨W_i, pt_y⟩ = ⟨W_i, F(K'/k)pt_y⟩ + O(k^∞)` in `ℓ²(i)`.**  The constant depends on `F`
through the number `C` in `Cmp` only. -/
theorem err_le (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (q : ℕ) (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k →
    k ≤ 1 → ∀ hL : LocalAt B K v₀ q ℓ k z u u' e φ, ∀ y, ‖y - z‖ ≤ 1 / 16 →
    ∀ (C : ℝ) (F : ℝ → ℝ), 0 ≤ C → Cmp (L2 d) t₀ C F → ∀ S : Finset ℕ,
      ∑ i ∈ S, ‖(F (e i / k) : ℂ) * cof hL (pt k y χ) i -
        cof hL (fcal F (hamh k m u') (pt k y χ)) i‖ ^ 2 ≤ (C * (A * k ^ n)) ^ 2 := by
  obtain ⟨A, hA, H⟩ := duhamel_local hF n
  refine ⟨A, hA, fun q ℓ k z u u' e φ hk hk1 hL y hy C F hC hCF S => ?_⟩
  refine sum_sq_le_of_dual S (by positivity) fun a => ?_
  have hu : ∀ w : L2 d, ⟪∑ i ∈ S, conj (a i) • wv z (cont hL i), w⟫_ℂ =
      ∑ i ∈ S, a i * cof hL w i := fun w => by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, conj_conj]; rfl
  have h1 := hCF (hamh k m u') (Op.isSelfAdjoint_hamh k m u') S
    (fun i => a i * cof hL (pt k y χ) i) (fun i => e i / k)
    (∑ i ∈ S, conj (a i) • wv z (cont hL i)) (pt k y χ) (A * k ^ n * √(∑ i ∈ S, ‖a i‖ ^ 2))
    (by positivity) fun t ht => by
      refine le_of_eq_of_le ?_ (H q ℓ k z u u' e φ hk hk1 hL y hy S a t ht)
      rw [hu, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ - a i * cof hL (Ug k m u' t (pt k y χ)) i = _
      ring
  rw [hu, ← Finset.sum_sub_distrib] at h1
  refine le_of_eq_of_le ?_ (h1.trans (le_of_eq (by ring)))
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## 4. Exact and smoothed values -/

/-- What the comparison needs of a class `P k` of functions of the energy: uniform bounds, rapid
decrease of `F(s/k)` for `s > 1/2`, and the comparison `Cmp` with a uniform constant. -/
structure Adm (d : ℕ) (t₀ : ℝ) (P : ℝ → (ℝ → ℝ) → Prop) : Prop where
  bdd : ∃ C, 0 ≤ C ∧ ∀ k F, P k F → ∀ s, |F s| ≤ C
  tail : ∀ M : ℕ, ∃ C, 0 ≤ C ∧ ∀ k, 0 < k → k ≤ 1 → ∀ F, P k F → ∀ s, 1 / 2 < s →
    |F (s / k)| ≤ C * k ^ M * ((1 + s) ^ M)⁻¹
  cmp : ∃ C, 0 ≤ C ∧ ∀ k F, P k F → Cmp (L2 d) t₀ C F

theorem inv_pow_mono {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) {a b : ℕ} (h : a ≤ b) :
    (k ^ a)⁻¹ ≤ (k ^ b)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_of_le_one hk.le hk1 h)

theorem one_le_inv_pow {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (a : ℕ) : 1 ≤ (k ^ a)⁻¹ :=
  (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hk.le hk1)

/-- The norm of the point vectors is at most a power of `1/k`. -/
theorem norm_pt_le' (f : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k, 0 < k → k ≤ 1 → ∀ y : Pos d,
    ‖pt k y f‖ ≤ A * (k ^ d)⁻¹ := by
  obtain ⟨A, hA, H⟩ := norm_pt_le f
  refine ⟨√A, by positivity, fun k hk hk1 y => ?_⟩
  refine le_of_sq_le_sq ((H k hk y).trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt hA]
  gcongr
  have := one_le_inv_pow hk hk1 d
  nlinarith

theorem smv_norm_le {q : ℕ} {ℓ k : ℝ} {z : Pos d} {u u' : Pos d → ℝ} {e : ℕ → ℝ}
    {φ : ℕ → Pos d → ℂ} (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (i : ℕ) (y : Pos d) :
    ‖smv k χ z (φ i) y‖ ≤ ‖pt k y χ‖ := by
  rw [smv_eq k χ z (cont hL i), RCLike.norm_conj]
  exact norm_cof_le hL _ i

/-- **Exact and smoothed values.** -/
theorem smooth_diff_le (hF : LFrame B K v₀ t₀ m χ κ) {P : ℝ → (ℝ → ℝ) → Prop} (hP : Adm d t₀ P)
    (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ) (F : ℝ → ℝ), 0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ → P k F →
      ∀ i x y, ‖x - z‖ ≤ 1 / 16 → ‖y - z‖ ≤ 1 / 16 →
        |F (e i / k)| * (‖φ i x - smv k χ z (φ i) x‖ * (1 + ‖φ i y - smv k χ z (φ i) y‖)) ≤
          A * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ := by
  obtain ⟨A₁, hA₁, H₁⟩ := sub_smv_le hF q n
  obtain ⟨N, A₂, hA₂, H₂⟩ := deriv_crude hF q 0
  obtain ⟨A₃, hA₃, H₃⟩ := norm_pt_le' χ
  obtain ⟨C₀, hC₀, h₀⟩ := hP.bdd
  obtain ⟨C₁, hC₁, h₁⟩ := hP.tail (2 * (N + d) + (n + (d + 1)))
  refine ⟨C₀ * (A₁ * (1 + A₁)) + C₁ * ((A₂ + A₃) * (1 + (A₂ + A₃))), by positivity,
    fun ℓ k z u u' e φ F hk hk1 hL hPF i x y hx hy => ?_⟩
  have hw1 : (1 : ℝ) ≤ (1 + |e i|) ^ (d + 1) := one_le_pow₀ (by linarith [abs_nonneg (e i)])
  have hw : ((1 + |e i|) ^ (d + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hkn : k ^ n ≤ 1 := pow_le_one₀ hk.le hk1
  rcases le_or_gt (e i) (1 / 2) with he | he
  · have h2 := H₁ ℓ k z u u' e φ hk hk1 hL i he
    have h3 : ‖φ i y - smv k χ z (φ i) y‖ ≤ A₁ := (h2 y hy).trans (by
      calc A₁ * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ ≤ A₁ * 1 * 1 := by gcongr
        _ = A₁ := by ring)
    calc _ ≤ C₀ * (A₁ * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ * (1 + A₁)) := by
          gcongr
          exacts [h₀ k F hPF _, h2 x hx]
      _ = C₀ * (A₁ * (1 + A₁)) * k ^ n * ((1 + |e i|) ^ (d + 1))⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have he0 : |e i| = e i := abs_of_pos (by linarith)
    rw [he0]
    have h1e : 1 ≤ 1 + e i := by linarith
    set Z := (k ^ (N + d))⁻¹ * (1 + e i) ^ (N + d) with hZ
    have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_inv_pow hk hk1 _) (one_le_pow₀ h1e)
    have h4 : ∀ x, ‖x - z‖ ≤ 1 / 16 → ‖φ i x - smv k χ z (φ i) x‖ ≤ (A₂ + A₃) * Z := by
      intro x hx
      have h5 := H₂ ℓ k z u u' e φ hk hk1 hL i x hx
      rw [norm_iteratedFDeriv_zero, he0] at h5
      have h6 := (smv_norm_le (χ := χ) hL i x).trans (H₃ k hk hk1 x)
      calc _ ≤ A₂ * (k ^ N)⁻¹ * (1 + e i) ^ N + A₃ * (k ^ d)⁻¹ :=
            (norm_sub_le _ _).trans (add_le_add h5 h6)
        _ ≤ A₂ * (k ^ (N + d))⁻¹ * (1 + e i) ^ (N + d) + A₃ * Z := by
            gcongr ?_ * ?_ * ?_ + ?_ * ?_
            · exact inv_pow_mono hk hk1 (Nat.le_add_right _ _)
            · exact pow_le_pow_right₀ h1e (Nat.le_add_right _ _)
            · refine (inv_pow_mono hk hk1 (Nat.le_add_left d N)).trans ?_
              exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1e)
        _ = _ := by rw [hZ]; ring
    have h5 : 1 + ‖φ i y - smv k χ z (φ i) y‖ ≤ (1 + (A₂ + A₃)) * Z := by
      have := h4 y hy
      linarith
    have h6 := h₁ k hk hk1 F hPF (e i) he
    calc _ ≤ C₁ * k ^ (2 * (N + d) + (n + (d + 1))) *
          ((1 + e i) ^ (2 * (N + d) + (n + (d + 1))))⁻¹ *
          ((A₂ + A₃) * Z * ((1 + (A₂ + A₃)) * Z)) := by
          gcongr
          exact h4 x hx
      _ = C₁ * ((A₂ + A₃) * (1 + (A₂ + A₃))) * (k ^ (d + 1) * k ^ n) *
          (((1 + e i) ^ n)⁻¹ * ((1 + e i) ^ (d + 1))⁻¹) := by
          rw [hZ, pow_add _ (2 * (N + d)), pow_add _ (2 * (N + d)), pow_mul', pow_mul', pow_add k n,
            pow_add (1 + e i) n]
          have : 1 + e i ≠ 0 := by positivity
          field_simp
      _ ≤ C₁ * ((A₂ + A₃) * (1 + (A₂ + A₃))) * (1 * k ^ n) *
          (1 * ((1 + e i) ^ (d + 1))⁻¹) := by
          gcongr
          · exact pow_le_one₀ hk.le hk1
          · exact inv_le_one_of_one_le₀ (one_le_pow₀ h1e)
      _ ≤ _ := by
          rw [one_mul, one_mul]
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- The sum of the weights is at most a power of `1/k`. -/
theorem weight_le (hd : 1 ≤ d) (q : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (ℓ k : ℝ) (z : Pos d)
    (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
    LocalAt B K v₀ q ℓ k z u u' e φ → Summable (fun i => ((1 + |e i|) ^ (d + 1))⁻¹) ∧
      ∑' i, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ A * (k ^ ((q + 1) * d + q * d))⁻¹ := by
  obtain ⟨C, hC, H⟩ := eig_weight d hd
  refine ⟨C * 2 ^ d, by positivity, fun ℓ k z u u' e φ hk hk1 hL => ?_⟩
  obtain ⟨h1, h2⟩ := H ℓ k (k ^ q)⁻¹ u e φ (side_pos hL) hk (one_le_inv_pow hk hk1 q) hL.up
    hL.smooth hL.per hL.eig
  refine ⟨h1, h2.trans ?_⟩
  have h3 : 1 + ℓ / k ≤ 2 * (k ^ (q + 1))⁻¹ := by
    have h4 : ℓ / k ≤ (k ^ (q + 1))⁻¹ := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
      gcongr
      exact hL.side_le
    linarith [one_le_inv_pow hk hk1 (q + 1)]
  have h5 : 0 < ℓ := side_pos hL
  calc C * (1 + ℓ / k) ^ d * (k ^ q)⁻¹ ^ d ≤ C * (2 * (k ^ (q + 1))⁻¹) ^ d * (k ^ q)⁻¹ ^ d := by
        gcongr
    _ = _ := by
        rw [mul_pow, pow_add k ((q + 1) * d), mul_inv, pow_mul, pow_mul, inv_pow, inv_pow]; ring

/-! ## 5. The kernels near the centre -/

/-- The inequality of Cauchy and Schwarz in `ℓ²`, with bounds for the finite sums. -/
theorem tsum_mul_le {a b : ℕ → ℂ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha : ∀ S : Finset ℕ, ∑ i ∈ S, ‖a i‖ ^ 2 ≤ X ^ 2)
    (hb : ∀ S : Finset ℕ, ∑ i ∈ S, ‖b i‖ ^ 2 ≤ Y ^ 2) :
    Summable (fun i => a i * b i) ∧ ‖∑' i, a i * b i‖ ≤ X * Y := by
  have h1 : ∀ S : Finset ℕ, ∑ i ∈ S, ‖a i * b i‖ ≤ X * Y := fun S => by
    simp_rw [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖a i‖) (fun i => ‖b i‖)).trans ?_
    gcongr
    · exact Real.sqrt_le_iff.2 ⟨hX, ha S⟩
    · exact Real.sqrt_le_iff.2 ⟨hY, hb S⟩
  have h2 : Summable fun i => ‖a i * b i‖ := summable_of_sum_le (fun _ => norm_nonneg _) h1
  exact ⟨h2.of_norm, (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_of_sum_le h1)⟩

/-- The point vector lives where `cb(·-z) = 1`, up to `O(k^∞)`. -/
theorem cutz_pt (n : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k, 0 < k → k ≤ 1 → ∀ y z : Pos d,
    ‖y - z‖ ≤ 1 / 16 → ‖cutz z (cutz z (pt k y f)) - pt k y f‖ ≤ A * k ^ n := by
  obtain ⟨A, hA, H⟩ := pt_tail f (2 * n + d)
  refine ⟨√(A * 4 ^ (2 * n + d)), by positivity, fun k hk hk1 y z hy => ?_⟩
  set v := cutz z (cutz z (pt k y f)) - pt k y f with hv
  have h1 : ∀ᵐ x, ‖v x‖ ^ 2 ≤
      {x | 1 / 4 ≤ ‖x - y‖}.indicator (fun x => ‖(pt k y f : Pos d → ℂ) x‖ ^ 2) x := by
    filter_upwards [cutz_ae z (cutz z (pt k y f)), cutz_ae z (pt k y f),
      Lp.coeFn_sub (cutz z (cutz z (pt k y f))) (pt k y f)] with x h1 h2 h3
    have e : v x = ((cb (x - z) ^ 2 - 1 : ℝ) : ℂ) * (pt k y f : Pos d → ℂ) x := by
      rw [hv, h3, Pi.sub_apply, h1, h2]; push_cast; ring
    rw [e]
    rcases lt_or_ge ‖x - y‖ (1 / 4) with h | h
    · have h4 : ‖x - z‖ ≤ 1 / 2 := by
        calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
          _ ≤ 1 / 4 + 1 / 16 := (norm_add_le _ _).trans (add_le_add h.le hy)
          _ ≤ 1 / 2 := by norm_num
      rw [cb_eq_one h4]
      simpa using indicator_nonneg (fun _ _ => by positivity) x
    · rw [indicator_of_mem (by exact h), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h5 := cb_mem (x - z)
      have h6 : |cb (x - z) ^ 2 - 1| ≤ 1 :=
        abs_le.2 ⟨by nlinarith [h5.1], by nlinarith [h5.1, h5.2]⟩
      have := mul_le_of_le_one_left (norm_nonneg ((pt k y f : Pos d → ℂ) x)) h6
      gcongr
  have hm : MeasurableSet {x : Pos d | 1 / 4 ≤ ‖x - y‖} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h2 : ‖v‖ ^ 2 ≤ A * (k ^ d)⁻¹ * (k / (1 / 4)) ^ (2 * n + d) := by
    rw [← (Kinetic.integral_norm_sq_lp v).2]
    refine (integral_mono_ae (Kinetic.integral_norm_sq_lp v).1
      ((Kinetic.integral_norm_sq_lp (pt k y f)).1.indicator hm) h1).trans ?_
    rw [integral_indicator hm]
    exact H k hk hk1 y (1 / 4) (by norm_num)
  refine le_of_sq_le_sq (h2.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), show k / (1 / 4) = k * 4 by ring, mul_pow k 4,
    pow_add k, ← pow_mul, mul_comm n 2]
  field_simp

/-- The norm of `F(K'/k)pt_y`. -/
theorem norm_fcal_pt_le {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ s, |F s| ≤ C) (A : L2 d →L[ℂ] L2 d)
    (v : L2 d) : ‖fcal F A v‖ ≤ C * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact Asm.norm_fcal_le hC hF A)

/-- **The comparison near the centre, for a class of functions of the energy.** -/
theorem near_of (hF : LFrame B K v₀ t₀ m χ κ) (hd : 1 ≤ d) {P : ℝ → (ℝ → ℝ) → Prop}
    (hP : Adm d t₀ P) (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ)
      (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (F : ℝ → ℝ), 0 < k → k ≤ 1 →
      LocalAt B K v₀ q ℓ k z u u' e φ → P k F → ∀ x y, ‖x - z‖ ≤ 1 / 16 → ‖y - z‖ ≤ 1 / 16 →
        ‖tker k e φ F x y - wker k m u' χ F x y‖ ≤ A * k ^ n := by
  set D := (q + 1) * d + q * d with hD
  obtain ⟨A₁, hA₁, H₁⟩ := smooth_diff_le hF hP q (n + D + d)
  obtain ⟨A₂, hA₂, H₂⟩ := weight_le (B := B) (K := K) (v₀ := v₀) hd q
  obtain ⟨A₃, hA₃, H₃⟩ := norm_pt_le' χ
  obtain ⟨A₄, hA₄, H₄⟩ := err_le hF (n + d)
  obtain ⟨A₅, hA₅, H₅⟩ := cutz_pt (n + d) χ
  obtain ⟨C₀, hC₀, h₀⟩ := hP.bdd
  obtain ⟨C₁, hC₁, h₁⟩ := hP.cmp
  refine ⟨(1 + 2 * A₃) * A₁ * A₂ + A₃ * (C₁ * A₄) + A₅ * (C₀ * A₃), by positivity,
    fun ℓ k z u u' e φ F hk hk1 hL hPF x y hx hy => ?_⟩
  set w : ℕ → ℝ := fun i => ((1 + |e i|) ^ (d + 1))⁻¹ with hw
  obtain ⟨hws, hwt⟩ := H₂ ℓ k z u u' e φ hk hk1 hL
  set G := fcal F (hamh k m u') (pt k y χ) with hG
  have hkd : 1 ≤ (k ^ d)⁻¹ := one_le_inv_pow hk hk1 d
  -- the difference of exact and smoothed values
  set a : ℕ → ℂ := fun i => (F (e i / k) : ℂ) * φ i x * conj (φ i y) with ha
  set b : ℕ → ℂ := fun i => conj (cof hL (pt k x χ) i) * ((F (e i / k) : ℂ) * cof hL (pt k y χ) i)
    with hb
  have h1 : ∀ i, ‖a i - b i‖ ≤ (1 + 2 * A₃) * A₁ * k ^ (n + D) * w i := by
    intro i
    have e1 := H₁ ℓ k z u u' e φ F hk hk1 hL hPF i x y hx hy
    have e2 := H₁ ℓ k z u u' e φ F hk hk1 hL hPF i y x hy hx
    have sx := (smv_norm_le (χ := χ) hL i x).trans (H₃ k hk hk1 x)
    have sy := (smv_norm_le (χ := χ) hL i y).trans (H₃ k hk hk1 y)
    set Sx := smv k χ z (φ i) x with hSx
    set Sy := smv k χ z (φ i) y with hSy
    set Bd := A₃ * (k ^ d)⁻¹ with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have e3 : a i - b i = (F (e i / k) : ℂ) *
        ((φ i x - Sx) * conj (φ i y - Sy) + (φ i x - Sx) * conj Sy + Sx * conj (φ i y - Sy)) := by
      have f1 : Sx = conj (cof hL (pt k x χ) i) := smv_eq k χ z (cont hL i) x
      have f2 : conj Sy = cof hL (pt k y χ) i := by
        rw [hSy, smv_eq k χ z (cont hL i) y, conj_conj]; rfl
      simp only [ha, hb, ← f1, ← f2, map_sub]
      ring
    set Dx := ‖φ i x - Sx‖ with hDx
    set Dy := ‖φ i y - Sy‖ with hDy
    have hDx0 : 0 ≤ Dx := norm_nonneg _
    have hDy0 : 0 ≤ Dy := norm_nonneg _
    have e4 : ‖(φ i x - Sx) * conj (φ i y - Sy) + (φ i x - Sx) * conj Sy +
        Sx * conj (φ i y - Sy)‖ ≤ (1 + Bd) * (Dx * (1 + Dy)) + Bd * (Dy * (1 + Dx)) := by
      refine (norm_add₃_le).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      rw [← hDx, ← hDy]
      have f1 : Dx * ‖Sy‖ ≤ Dx * Bd := by gcongr
      have f2 : ‖Sx‖ * Dy ≤ Bd * Dy := by gcongr
      have f3 : 0 ≤ Bd * (Dx * Dy) := by positivity
      nlinarith
    rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |F (e i / k)| * ((1 + Bd) * (Dx * (1 + Dy)) + Bd * (Dy * (1 + Dx))) := by gcongr
      _ = (1 + Bd) * (|F (e i / k)| * (Dx * (1 + Dy))) +
          Bd * (|F (e i / k)| * (Dy * (1 + Dx))) := by ring
      _ ≤ (1 + Bd) * (A₁ * k ^ (n + D + d) * w i) + Bd * (A₁ * k ^ (n + D + d) * w i) := by
          gcongr
      _ = (1 + 2 * Bd) * (A₁ * k ^ (n + D + d) * w i) := by ring
      _ ≤ ((1 + 2 * A₃) * (k ^ d)⁻¹) * (A₁ * k ^ (n + D + d) * w i) := by
          have : 0 ≤ w i := by positivity
          gcongr
          rw [hBd]
          linarith
      _ = _ := by rw [pow_add k (n + D) d]; field_simp
  have h2 : Summable fun i => (1 + 2 * A₃) * A₁ * k ^ (n + D) * w i := hws.mul_left _
  have h3 : Summable fun i => a i - b i := .of_norm_bounded h2 h1
  have h4 : ‖∑' i, (a i - b i)‖ ≤ (1 + 2 * A₃) * A₁ * A₂ * k ^ n := by
    refine (tsum_of_norm_bounded h2.hasSum h1).trans ?_
    rw [tsum_mul_left]
    calc _ ≤ (1 + 2 * A₃) * A₁ * k ^ (n + D) * (A₂ * (k ^ D)⁻¹) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  -- the smoothed values
  obtain ⟨h5, h6⟩ := tsum_mul_le (a := fun i => conj (cof hL (pt k x χ) i))
    (b := fun i => (F (e i / k) : ℂ) * cof hL (pt k y χ) i - cof hL G i)
    (norm_nonneg (pt k x χ)) (by positivity : 0 ≤ C₁ * (A₄ * k ^ (n + d)))
    (fun S => by simpa using sum_cof_sq_le hL S (pt k x χ))
    (H₄ q ℓ k z u u' e φ hk hk1 hL y hy C₁ F hC₁ (h₁ k F hPF))
  have h7 : HasSum b (⟪cutz z (pt k x χ), cutz z G⟫_ℂ + ∑' i, conj (cof hL (pt k x χ) i) *
      ((F (e i / k) : ℂ) * cof hL (pt k y χ) i - cof hL G i)) := by
    refine ((hasSum_cof hL (pt k x χ) G).add h5.hasSum).congr_fun fun i => ?_
    simp only [hb]
    ring
  have h8 : tker k e φ F x y = (∑' i, (a i - b i)) + (⟪cutz z (pt k x χ), cutz z G⟫_ℂ +
      ∑' i, conj (cof hL (pt k x χ) i) *
        ((F (e i / k) : ℂ) * cof hL (pt k y χ) i - cof hL G i)) := by
    have := (h3.hasSum.add h7).tsum_eq
    simp only [sub_add_cancel] at this
    exact this
  have h9 : ⟪cutz z (pt k x χ), cutz z G⟫_ℂ - wker k m u' χ F x y =
      ⟪cutz z (cutz z (pt k x χ)) - pt k x χ, G⟫_ℂ := by
    rw [inner_sub_left, wker]
    congr 1
    exact ((Op.isSelfAdjoint_opX fun x => cb (x - z)).isSymmetric (cutz z (pt k x χ)) G).symm
  have h10 : ‖⟪cutz z (cutz z (pt k x χ)) - pt k x χ, G⟫_ℂ‖ ≤ A₅ * (C₀ * A₃) * k ^ n := by
    calc _ ≤ (A₅ * k ^ (n + d)) * (C₀ * (A₃ * (k ^ d)⁻¹)) := by
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          · exact H₅ k hk hk1 x z hx
          · refine (norm_fcal_pt_le hC₀ (h₀ k F hPF) _ _).trans ?_
            gcongr
            exact H₃ k hk hk1 y
      _ = _ := by rw [pow_add]; field_simp
  have h11 : ‖pt k x χ‖ * (C₁ * (A₄ * k ^ (n + d))) ≤ A₃ * (C₁ * A₄) * k ^ n := by
    calc _ ≤ A₃ * (k ^ d)⁻¹ * (C₁ * (A₄ * k ^ (n + d))) := by gcongr; exact H₃ k hk hk1 x
      _ = _ := by rw [pow_add]; field_simp
  rw [h8, show ∀ a b c d : ℂ, a + (b + c) - d = a + c + (b - d) from fun a b c d => by ring, h9]
  refine (norm_add₃_le).trans ?_
  calc _ ≤ (1 + 2 * A₃) * A₁ * A₂ * k ^ n + A₃ * (C₁ * A₄) * k ^ n + A₅ * (C₀ * A₃) * k ^ n :=
        add_le_add (add_le_add h4 (h6.trans h11)) h10
    _ = _ := by ring

/-! ## 6. Band-limited functions -/

/-- `Q(·-E/k)`, `E ≤ 1/4`, for a band-limited and rapidly decreasing function `Q`. -/
theorem adm_band {Q : ℝ → ℝ} (hQ : Band Q) (hR : Rapid Q) (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) :
    Adm d t₀ fun k F => ∃ E : ℝ, E ≤ 1 / 4 ∧ F = fun s => Q (s - E / k) where
  bdd := by
    obtain ⟨C, hC⟩ := hR 0
    simp only [pow_zero, one_mul] at hC
    refine ⟨C, (abs_nonneg _).trans (hC 0), ?_⟩
    rintro k F ⟨E, -, rfl⟩ s
    exact hC _
  tail M := by
    obtain ⟨C, hC⟩ := hR M
    have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
    refine ⟨C * 6 ^ M, by positivity, ?_⟩
    rintro k hk hk1 F ⟨E, hE, rfl⟩ s hs
    have h1 : (1 + s) / (6 * k) ≤ 1 + |s / k - E / k| := by
      rw [← sub_div]
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      refine le_trans ?_ (le_abs_self _)
      rw [div_le_div_iff₀ (by positivity) hk]
      nlinarith
    have h2 : (0 : ℝ) < (1 + s) / (6 * k) := by positivity
    have h3 := hC (s / k - E / k)
    calc |Q (s / k - E / k)| ≤ C * ((1 + |s / k - E / k|) ^ M)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h3
      _ ≤ C * (((1 + s) / (6 * k)) ^ M)⁻¹ := by gcongr
      _ = _ := by rw [div_pow, mul_pow, inv_div]; ring
  cmp := by
    obtain ⟨C, hC, H⟩ := cmp_band (E := L2 d) hQ hs
    refine ⟨C, hC, ?_⟩
    rintro k F ⟨E, -, rfl⟩
    exact H _

end B3

/-- **Lemma 4.1.**  Band-limited functions of the energy: near `z` the two kernels agree up to
`O(k^∞)`. -/
theorem ker_near (hF : LFrame B K v₀ t₀ m χ κ) (hd : 1 ≤ d) {Q : ℝ → ℝ} (hQ : Band Q)
    (hR : Rapid Q) (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ E : ℝ, E ≤ 1 / 4 → ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ →
      ∀ x y, ‖x - z‖ ≤ 1 / 16 → ‖y - z‖ ≤ 1 / 16 →
        ‖tker k e φ (fun s => Q (s - E / k)) x y - wker k m u' χ (fun s => Q (s - E / k)) x y‖ ≤
          A * k ^ n := by
  obtain ⟨A, hA, H⟩ := B3.near_of hF hd (B3.adm_band hQ hR hs) q n
  exact ⟨A, hA, fun E hE ℓ k z u u' e φ hk hk1 hL x y hx hy =>
    H ℓ k z u u' e φ _ hk hk1 hL ⟨E, hE, rfl⟩ x y hx hy⟩

end NextOrder.OneTheorem.Upper

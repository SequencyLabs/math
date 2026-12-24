module

public import NextOrder.OneTheorem.Cell.EigCount
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Eigenbases on the torus: smoothness

Nodes N3 and N4 of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 2, A3.

* `A3.wnorm_eig_le`: the weighted norms of `φ_i` are bounded by powers of `1+|e_i|`, because
  `k² |2πn/ℓ|² φ_i^ = ((u+e_i)φ_i)^`;
* `Eig.deriv_poly`: so are the derivatives;
* `Eig.ec_rapid`: `e_i ⟨φ_i, w⟩ = ⟨φ_i, Kw⟩`, so the coefficients of smooth functions decrease
  faster than every power of `1+|e_i|`;
* `A3.series`: series `∑ a_i g_i` with rapidly decreasing `a_i`, where the derivatives of `g_i` are
  bounded by powers of `1+|e_i|`;
* `A3.eigSeries`: `∑ c_i φ_i` is a smooth periodic function with the coefficients `c_i`;
* `A3.eq_of_ec`, `A3.hasSum_exp`: a function is given by its coefficients;
* `Eig.contDiff_dens`, `Eig.tker_facts`, `Eig.solve`: densities, kernels, the equation `Kv = F`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace A3

/-! ## 1. Weighted norms of the eigenfunctions -/

theorem one_le_wn (n : Fin d → ℤ) : 1 ≤ wn n := by
  have : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold wn; linarith

theorem nsq_nonneg (ℓ : ℝ) (n : Fin d → ℤ) : 0 ≤ nsq ℓ n := by unfold nsq; positivity

/-- The weight is bounded by the kinetic energy. -/
theorem wn_sq_le (d : ℕ) (hℓ : 0 < ℓ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : Fin d → ℤ,
    wn n ^ 2 ≤ A * (1 + nsq ℓ n) := by
  refine ⟨2 * (1 + d * (ℓ / (2 * Real.pi)) ^ 2), by positivity, fun n => ?_⟩
  have h1 : (∑ i, |(n i : ℝ)|) ^ 2 ≤ d * ∑ i, (n i : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(n i : ℝ)|)
  have h2 : ∑ i, (n i : ℝ) ^ 2 = (ℓ / (2 * Real.pi)) ^ 2 * nsq ℓ n := by
    rw [nsq]; field_simp
  have h3 := nsq_nonneg ℓ n
  rw [h2] at h1
  have h4 : 0 ≤ (d : ℝ) * (ℓ / (2 * Real.pi)) ^ 2 := by positivity
  rw [wn]
  nlinarith [sq_nonneg (1 - ∑ i, |(n i : ℝ)|)]

theorem fco_sq_le (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u) (i : ℕ)
    (n : Fin d → ℤ) : k ^ 2 * (nsq ℓ n * ‖fco ℓ (φ i) n‖) ≤
      ‖fco ℓ (fun x => (u x : ℂ) * φ i x) n‖ + |e i| * ‖fco ℓ (φ i) n‖ := by
  have hφ2 : ContDiff ℝ 2 (φ i) := (hE.smooth i).of_le (by simp)
  have c1 : Continuous fun x : Pos d => conj (pw ℓ n x) :=
    continuous_conj.comp (by unfold pw; fun_prop)
  have c2 := (hE.smooth i).continuous
  have c3 := continuous_lapl hφ2
  have c5 : Continuous fun x => ((u x : ℝ) : ℂ) := continuous_ofReal.comp hu.continuous
  have h1 : fco ℓ (fun x => (u x : ℂ) * φ i x) n =
      -(k ^ 2 : ℂ) * fco ℓ (Δ (φ i)) n - e i * fco ℓ (φ i) n := by
    have h2 : ∀ x, conj (pw ℓ n x) * ((u x : ℂ) * φ i x) =
        -(k ^ 2 : ℂ) * (conj (pw ℓ n x) * Δ (φ i) x) - e i * (conj (pw ℓ n x) * φ i x) :=
      fun x => by linear_combination -conj (pw ℓ n x) * hE.eig i x
    simp only [fco, h2]
    rw [integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ), integral_const_mul,
      integral_const_mul]
    ring
  rw [fco_lapl hℓ hφ2 (hE.per i)] at h1
  have h3 : ((k ^ 2 * nsq ℓ n : ℝ) : ℂ) * fco ℓ (φ i) n =
      fco ℓ (fun x => (u x : ℂ) * φ i x) n + e i * fco ℓ (φ i) n := by
    rw [h1]; push_cast; ring
  have h4 := congrArg norm h3
  rw [norm_mul, norm_real, Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg k) (nsq_nonneg ℓ n))] at h4
  rw [← mul_assoc, h4]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs]

/-- **Bootstrap**: the weighted norms of the eigenfunctions are bounded by powers of the
eigenvalue. -/
theorem wnorm_eig_le (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hk : 0 < k) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) (s : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i,
      wnorm s (fco ℓ (φ i)) ≤ ENNReal.ofReal (D * (1 + |e i|) ^ (2 * s)) := by
  induction s with
  | zero =>
    refine ⟨(ℓ ^ d)⁻¹, by positivity, fun i => ?_⟩
    have h1 := fco_hasSum_sq hℓ (memC (hE.smooth i).continuous ℓ)
    rw [hE.integral_sq, mul_one] at h1
    simp only [wnorm, mul_zero, pow_zero, one_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h1.summable, h1.tsum_eq]
  | succ s ih =>
    obtain ⟨D, hD, ih⟩ := ih
    obtain ⟨A, hA, hwn⟩ := wn_sq_le d hℓ
    obtain ⟨C, hC⟩ := wnorm_mul_le hℓ (u := fun x => (u x : ℂ))
      (ofRealCLM.contDiff.comp hu) (fun a x => by simp only [hup a x]) s
    set B : ℝ := 2 * A ^ 2 * (1 + 2 * (k ^ 2)⁻¹ ^ 2) with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨B * ((2 + C) * D), by positivity, fun i => ?_⟩
    have hk2 : 0 < k ^ 2 := by positivity
    have h1 : ∀ n, wn n ^ (2 * (s + 1)) * ‖fco ℓ (φ i) n‖ ^ 2 ≤
        B * (wn n ^ (2 * s) * ‖fco ℓ (φ i) n‖ ^ 2 +
          wn n ^ (2 * s) * ‖fco ℓ (fun x => (u x : ℂ) * φ i x) n‖ ^ 2 +
          e i ^ 2 * (wn n ^ (2 * s) * ‖fco ℓ (φ i) n‖ ^ 2)) := fun n => by
      have h2 := fco_sq_le hE hℓ hu i n
      set a := ‖fco ℓ (φ i) n‖
      set b := ‖fco ℓ (fun x => (u x : ℂ) * φ i x) n‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hq := nsq_nonneg ℓ n
      set q := nsq ℓ n
      have hw := one_le_wn n
      set w := wn n
      have h3 : q * a ≤ (k ^ 2)⁻¹ * (b + |e i| * a) := by
        rw [inv_mul_eq_div, le_div_iff₀ hk2]; linarith
      have h4 : (q * a) ^ 2 ≤ (k ^ 2)⁻¹ ^ 2 * (2 * (b ^ 2 + e i ^ 2 * a ^ 2)) := by
        refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs (e i)]
        nlinarith [sq_nonneg (b - |e i| * a)]
      have h5 : w ^ 2 * a ^ 2 ≤ B * (a ^ 2 + b ^ 2 + e i ^ 2 * a ^ 2) := by
        have h6 : w ^ 2 ≤ (A * (1 + q)) ^ 2 := by
          have h7 : 1 ≤ w ^ 2 := one_le_pow₀ hw
          have h8 := hwn n
          calc w ^ 2 ≤ (w ^ 2) ^ 2 := by nlinarith
            _ ≤ _ := pow_le_pow_left₀ (by positivity) h8 2
        have h9 : (A * (1 + q)) ^ 2 * a ^ 2 ≤ 2 * A ^ 2 * (a ^ 2 + (q * a) ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (a - q * a))]
        have h10 : 0 ≤ e i ^ 2 * a ^ 2 := by positivity
        calc w ^ 2 * a ^ 2 ≤ (A * (1 + q)) ^ 2 * a ^ 2 :=
              mul_le_mul_of_nonneg_right h6 (sq_nonneg a)
          _ ≤ 2 * A ^ 2 * (a ^ 2 + (q * a) ^ 2) := h9
          _ ≤ 2 * A ^ 2 * (a ^ 2 + (k ^ 2)⁻¹ ^ 2 * (2 * (b ^ 2 + e i ^ 2 * a ^ 2))) := by gcongr
          _ ≤ 2 * A ^ 2 * ((1 + 2 * (k ^ 2)⁻¹ ^ 2) * (a ^ 2 + b ^ 2 + e i ^ 2 * a ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [mul_nonneg (sq_nonneg (k ^ 2)⁻¹) (sq_nonneg a), sq_nonneg b]
          _ = _ := by rw [hB]; ring
      have h11 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ w ^ (2 * s))
      calc w ^ (2 * (s + 1)) * a ^ 2 = w ^ (2 * s) * (w ^ 2 * a ^ 2) := by ring
        _ ≤ _ := h11
        _ = _ := by ring
    set y := 1 + |e i| with hy
    have hy1 : 1 ≤ y := by rw [hy]; linarith [abs_nonneg (e i)]
    have hey : e i ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [hy]; linarith) 2
    have h2 := hC (φ i) (memC (hE.smooth i).continuous ℓ)
    have hw0 : ∀ n : Fin d → ℤ, 0 ≤ wn n := fun n => zero_le_one.trans (one_le_wn n)
    calc wnorm (s + 1) (fco ℓ (φ i))
        ≤ ∑' n, ENNReal.ofReal B * (ENNReal.ofReal (wn n ^ (2 * s) * ‖fco ℓ (φ i) n‖ ^ 2) +
          ENNReal.ofReal (wn n ^ (2 * s) * ‖fco ℓ (fun x => (u x : ℂ) * φ i x) n‖ ^ 2) +
          ENNReal.ofReal (e i ^ 2) *
            ENNReal.ofReal (wn n ^ (2 * s) * ‖fco ℓ (φ i) n‖ ^ 2)) := by
          refine tsum_le_tsum fun n => ?_
          have := hw0 n
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hB0]
          exact ENNReal.ofReal_le_ofReal (h1 n)
      _ = ENNReal.ofReal B * (wnorm s (fco ℓ (φ i)) +
          wnorm s (fco ℓ fun x => (u x : ℂ) * φ i x) +
          ENNReal.ofReal (e i ^ 2) * wnorm s (fco ℓ (φ i))) := by
          rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left]
          rfl
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (D * y ^ (2 * s)) +
          ENNReal.ofReal C * ENNReal.ofReal (D * y ^ (2 * s)) +
          ENNReal.ofReal (e i ^ 2) * ENNReal.ofReal (D * y ^ (2 * s))) := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
          · exact ih i
          · exact h2.trans (by gcongr; exact ih i)
          · exact ih i
      _ = ENNReal.ofReal (B * (D * y ^ (2 * s) + C * (D * y ^ (2 * s)) +
          e i ^ 2 * (D * y ^ (2 * s)))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul C.coe_nonneg,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB0]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC0 : (0 : ℝ) ≤ C := C.2
          have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
          calc B * (D * y ^ (2 * s) + C * (D * y ^ (2 * s)) + e i ^ 2 * (D * y ^ (2 * s)))
              = B * ((1 + C * 1 + e i ^ 2) * (D * y ^ (2 * s))) := by ring
            _ ≤ B * ((y ^ 2 + C * y ^ 2 + y ^ 2) * (D * y ^ (2 * s))) := by gcongr
            _ = _ := by ring

/-! ## 2. Series -/

/-- The derivatives of `g_i` are bounded by powers of `1+|e_i|`. -/
def PolyB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ℕ → ℝ) (g : ℕ → Pos d → F) :
    Prop :=
  ∀ n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ n (g i) x‖ ≤ C * (1 + |e i|) ^ N

/-- Rapid decrease in the eigenvalue. -/
def RapidE (e b : ℕ → ℝ) : Prop := ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * b i ≤ C

theorem summable_rapid (hs : Summable fun i => ((1 + |e i|) ^ (d + 1))⁻¹) {b : ℕ → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb : RapidE e b) (N : ℕ) : Summable fun i => b i * (1 + |e i|) ^ N := by
  obtain ⟨C, hC⟩ := hb (N + (d + 1))
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hb0 i) (by positivity)) (fun i => ?_)
    (hs.mul_left C)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ (hC i)
  rw [pow_add]; ring

/-- Series with rapidly decreasing coefficients are smooth and can be differentiated term by
term. -/
theorem series {F 𝕜 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hs : Summable fun i => ((1 + |e i|) ^ (d + 1))⁻¹) {g : ℕ → Pos d → F}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hP : PolyB e g) {a : ℕ → 𝕜} (ha : RapidE e fun i => ‖a i‖) :
    ContDiff ℝ ∞ (fun x => ∑' i, a i • g i x) ∧
    (∀ x (n : ℕ), Summable fun i => ‖a i‖ * ‖iteratedFDeriv ℝ n (g i) x‖) ∧
    ∀ x (n : ℕ), iteratedFDeriv ℝ n (fun x => ∑' i, a i • g i x) x =
      ∑' i, a i • iteratedFDeriv ℝ n (g i) x := by
  choose N C hC hP using hP
  have h1 : ∀ n, Summable fun i => ‖a i‖ * (C n * (1 + |e i|) ^ N n) := fun n => by
    refine ((summable_rapid hs (fun i => norm_nonneg _) ha (N n)).mul_left (C n)).congr fun i => ?_
    ring
  have hf : ∀ i, ContDiff ℝ ∞ fun x => a i • g i x := fun i => (hg i).const_smul (a i)
  have h2 : ∀ (n : ℕ) i x, iteratedFDeriv ℝ n (fun x => a i • g i x) x =
      a i • iteratedFDeriv ℝ n (g i) x := fun n i x =>
    iteratedFDeriv_const_smul_apply' ((hg i).of_le (by exact_mod_cast le_top)).contDiffAt
  have h3 : ∀ (n : ℕ) i x, ‖iteratedFDeriv ℝ n (fun x => a i • g i x) x‖ ≤
      ‖a i‖ * (C n * (1 + |e i|) ^ N n) := fun n i x => by
    rw [h2, norm_smul]
    exact mul_le_mul_of_nonneg_left (hP n i x) (norm_nonneg _)
  refine ⟨contDiff_tsum hf (fun n _ => h1 n) fun n i x _ => h3 n i x, fun x n => ?_,
    fun x n => ?_⟩
  · exact Summable.of_nonneg_of_le (fun i => by positivity)
      (fun i => mul_le_mul_of_nonneg_left (hP n i x) (norm_nonneg _)) (h1 n)
  · rw [iteratedFDeriv_tsum_apply hf (fun n _ => h1 n) (fun n i x _ => h3 n i x)
      (by exact_mod_cast le_top)]
    simp only [h2]

/-- The densities of `g_i`. -/
theorem PolyB.normSq {g : ℕ → Pos d → ℂ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hP : PolyB e g) :
    PolyB e fun i x => ‖g i x‖ ^ 2 := by
  choose N C hC hP using hP
  intro n
  refine ⟨∑ j ∈ Finset.range (n + 1), (N j + N (n - j)),
    ∑ j ∈ Finset.range (n + 1), n.choose j * C j * C (n - j),
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (hC _)) (hC _),
    fun i x => ?_⟩
  have h1 := (innerSL ℝ (E := ℂ)).norm_iteratedFDeriv_le_of_bilinear (hg i) (hg i) x (n := n)
    (by exact_mod_cast le_top)
  have h2 : (fun y => innerSL ℝ (g i y) (g i y)) = fun x => ‖g i x‖ ^ 2 := by
    funext y; rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [h2] at h1
  refine h1.trans ((mul_le_of_le_one_left (by positivity) (norm_innerSL_le ℝ)).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hy : 1 ≤ 1 + |e i| := by linarith [abs_nonneg (e i)]
  calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (g i) x‖ * ‖iteratedFDeriv ℝ (n - j) (g i) x‖
      ≤ n.choose j * (C j * (1 + |e i|) ^ N j) * (C (n - j) * (1 + |e i|) ^ N (n - j)) := by
        have := hC j
        have := hC (n - j)
        gcongr
        · exact hP j i x
        · exact hP (n - j) i x
    _ = n.choose j * C j * C (n - j) * (1 + |e i|) ^ (N j + N (n - j)) := by rw [pow_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy ?_)
          (mul_nonneg (mul_nonneg (by positivity) (hC _)) (hC _))
        exact Finset.single_le_sum (f := fun j => N j + N (n - j)) (fun j _ => Nat.zero_le _) hj

theorem lapl_eq_iterated (U : Pos d → ℝ) (hU : ContDiff ℝ 2 U) (x : Pos d) :
    lapl U x = ∑ a, iteratedFDeriv ℝ 2 U x ![eb a, eb a] := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x).hasFDerivAt
  have h5 : HasFDerivAt (fun x => fderiv ℝ U x (eb a))
      ((fderiv ℝ (fderiv ℝ U) x).flip (eb a)) x := by
    simpa using h2.clm_apply (hasFDerivAt_const (eb a) x)
  change fderiv ℝ (fun x => fderiv ℝ U x (eb a)) x (eb a) = _
  rw [h5.fderiv, iteratedFDeriv_two_apply]
  rfl

theorem contDiff_lapl {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (Δ w) := by
  have h1 : Δ w = fun x => ∑ a, fderiv ℝ (fderiv ℝ w) x (eb a) (eb a) := funext (lapl_apply w)
  rw [h1]
  exact ContDiff.sum fun a _ => (((hw.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).clm_apply contDiff_const).clm_apply contDiff_const

theorem per_lapl {w : Pos d → ℂ} (hwp : Geom.Invariant w (.periodic ℓ)) :
    Geom.Invariant (Δ w) (.periodic ℓ) := fun a x => by
  have h1 : (fun z => w (z + latticeVec ℓ a)) = w := funext (hwp a)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    ← iteratedFDeriv_comp_add_right, h1]

theorem contDiff_Kop (hu : ContDiff ℝ ∞ u) {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (Kop k u w) :=
  (contDiff_const.mul (contDiff_lapl hw)).sub ((ofRealCLM.contDiff.comp hu).mul hw)

theorem per_Kop (hup : Geom.Invariant u (.periodic ℓ)) {w : Pos d → ℂ}
    (hwp : Geom.Invariant w (.periodic ℓ)) : Geom.Invariant (Kop k u w) (.periodic ℓ) :=
  fun a x => by simp only [Kop, per_lapl hwp a x, hup a x, hwp a x]

end A3

open A3

/-! ## 3. The eigenfunctions -/

/-- The derivatives of the eigenfunctions are bounded by powers of the eigenvalue.  The constants
depend on everything; this is used for qualitative statements only. -/
theorem Eig.deriv_poly (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hk : 0 < k) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) (n : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ n (φ i) x‖ ≤ C * (1 + |e i|) ^ N := by
  obtain ⟨s, C, hC⟩ := deriv_le_wnorm (d := d) hℓ n
  obtain ⟨D, hD, h1⟩ := wnorm_eig_le hE hℓ hk hu hup s
  refine ⟨s, √(C * D), Real.sqrt_nonneg _, fun i x => ?_⟩
  have h2 := (hC (φ i) (hE.smooth i) (hE.per i) x).trans (mul_le_mul_right (h1 i) _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  ring

/-- One coefficient is bounded by the norm. -/
theorem A3.ec_le (hE : Eig ℓ k u e φ) {w : Pos d → ℂ}
    (hw : MemLp w 2 (volume.restrict (tcell d ℓ))) (i : ℕ) :
    ‖ec ℓ φ w i‖ ≤ √(∫ x in tcell d ℓ, ‖w x‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (le_hasSum (hE.complete w hw) i fun j _ => by positivity)

/-- The coefficients of a smooth periodic function decrease faster than every power of the
eigenvalue. -/
theorem Eig.ec_rapid (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwp : Geom.Invariant w (.periodic ℓ)) (N : ℕ) : ∃ C : ℝ, ∀ i,
      (1 + |e i|) ^ N * ‖ec ℓ φ w i‖ ≤ C := by
  induction N generalizing w with
  | zero => exact ⟨_, fun i => by simpa using A3.ec_le hE (memC hw.continuous ℓ) i⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih hw hwp
    obtain ⟨C', hC'⟩ := ih (contDiff_Kop (k := k) hu hw) (per_Kop hup hwp)
    refine ⟨C + C', fun i => ?_⟩
    have h1 := hC' i
    rw [hE.ec_Kop hℓ hu hup (hw.of_le (by simp)) hwp, norm_mul, norm_real, Real.norm_eq_abs] at h1
    calc _ = (1 + |e i|) ^ N * ‖ec ℓ φ w i‖ + (1 + |e i|) ^ N * (|e i| * ‖ec ℓ φ w i‖) := by ring
      _ ≤ _ := add_le_add (hC i) h1

/-- **Series of eigenfunctions** with rapidly decreasing coefficients: smooth periodic functions
with these coefficients. -/
theorem A3.eigSeries (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {c : ℕ → ℂ}
    (hc : ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * ‖c i‖ ≤ C) :
    ContDiff ℝ ∞ (fun x => ∑' i, c i * φ i x) ∧
    Geom.Invariant (fun x => ∑' i, c i * φ i x) (.periodic ℓ) ∧
    (∀ x, Summable fun i => ‖c i * φ i x‖) ∧
    ∀ i, ec ℓ φ (fun x => ∑' j, c j * φ j x) i = c i := by
  have hs := hE.summable_weight hd hℓ hk hu hup
  have hP : PolyB e φ := hE.deriv_poly hℓ hk hu hup
  have h1 := A3.series hs hE.smooth hP (a := c) hc
  refine ⟨h1.1, fun a x => by simp only [hE.per _ a x], fun x => ?_, fun i => ?_⟩
  · simpa [norm_iteratedFDeriv_zero] using h1.2.1 x 0
  obtain ⟨N, C, hC, h2⟩ := hP 0
  simp only [norm_iteratedFDeriv_zero] at h2
  have h3 : ∀ j x, ‖conj (φ i x) * (c j * φ j x)‖ ≤
      C * (1 + |e i|) ^ N * (C * (‖c j‖ * (1 + |e j|) ^ N)) := fun j x => by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc _ ≤ C * (1 + |e i|) ^ N * (‖c j‖ * (C * (1 + |e j|) ^ N)) := by
          gcongr
          · exact h2 i x
          · exact h2 j x
      _ = _ := by ring
  have h4 : ∀ j, Continuous fun x => conj (φ i x) * (c j * φ j x) := fun j =>
    (continuous_conj.comp (hE.smooth i).continuous).mul
      (continuous_const.mul (hE.smooth j).continuous)
  have h5 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (tcell d ℓ))
    (F := fun j x => conj (φ i x) * (c j * φ j x)) (fun j => intC (h4 j) ℓ) (by
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _)
        (fun j => integral_mono (intC (h4 j).norm ℓ) (integrable_const _) (h3 j)) ?_
      simp only [integral_const, smul_eq_mul]
      exact (((summable_rapid hs (fun i => norm_nonneg _) hc N).mul_left _).mul_left _).mul_left _)
  have h6 : ∀ j, ∫ x in tcell d ℓ, conj (φ i x) * (c j * φ j x) = c j * if i = j then 1 else 0 :=
    fun j => by simp only [mul_left_comm _ (c _), integral_const_mul, hE.orth]
  simp only [h6, tsum_mul_left] at h5
  refine h5.unique ?_
  convert hasSum_ite_eq i (c i) using 2 with j
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- A continuous periodic function is given by its coefficients. -/
theorem A3.eq_of_ec (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) {f g : Pos d → ℂ} (hf : Continuous f)
    (hfp : Geom.Invariant f (.periodic ℓ)) (hg : Continuous g)
    (hgp : Geom.Invariant g (.periodic ℓ)) (h : ∀ i, ec ℓ φ f i = ec ℓ φ g i) : f = g := by
  have c1 := hf.sub hg
  have h1 := hE.complete _ (memC c1 ℓ)
  have h2 : ∀ i, ∫ x in tcell d ℓ, conj (φ i x) * (f - g) x = 0 := fun i => by
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (A3.integrable_ec hE (memC hf ℓ) i) (A3.integrable_ec hE (memC hg ℓ) i)]
    exact sub_eq_zero.2 (h i)
  simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  have h3 := hasSum_zero.unique h1
  have h8 : IntegrableOn (fun x => ‖(f - g) x‖ ^ 2) (tcell d ℓ) := intC (c1.norm.pow 2) ℓ
  have h4 : ∫⁻ x in tcell d ℓ, ENNReal.ofReal (‖(f - g) x‖ ^ 2) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h8 (.of_forall fun x => sq_nonneg _), ← h3,
      ENNReal.ofReal_zero]
  have h5 : ∫⁻ x, ENNReal.ofReal (‖(f - g) x‖ ^ 2) = 0 := by
    rw [(isTiling_iff_loc.1 (isTiling_statementCell (d := d) hℓ)).lintegral_eq]
    refine tsum_eq_zero_iff.2 fun a => ?_
    rw [← h4]
    refine lintegral_congr fun x => ?_
    have e1 : f (x + latt ℓ a) = f x := hfp a x
    have e2 : g (x + latt ℓ a) = g x := hgp a x
    rw [Pi.sub_apply, Pi.sub_apply, e1, e2]
  rw [lintegral_eq_zero_iff (by fun_prop)] at h5
  refine (Continuous.ae_eq_iff_eq volume hf hg).1 (h5.mono fun x hx => ?_)
  have h6 : ‖(f - g) x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  have h7 : ‖(f - g) x‖ = 0 := by
    have := norm_nonneg ((f - g) x)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h7)

/-- The expansion of a smooth periodic function converges at every point. -/
theorem A3.hasSum_exp (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {w : Pos d → ℂ}
    (hw : ContDiff ℝ ∞ w) (hwp : Geom.Invariant w (.periodic ℓ)) (x : Pos d) :
    HasSum (fun i => ec ℓ φ w i * φ i x) (w x) := by
  obtain ⟨h1, h2, h3, h4⟩ := A3.eigSeries hE hd hℓ hk hu hup (hE.ec_rapid hℓ hu hup hw hwp)
  have h5 := A3.eq_of_ec hE hℓ h1.continuous h2 hw.continuous hwp h4
  rw [← congrFun h5 x]
  exact (h3 x).of_norm.hasSum

/-! ## 4. Densities and kernels -/

/-- **Densities.** If the numbers `a_i` decrease faster than every power of the eigenvalue, then
the density `∑ a_i |φ_i|²` is smooth and can be differentiated term by term. -/
theorem Eig.contDiff_dens (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {a : ℕ → ℝ}
    (ha : ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * |a i| ≤ C) :
    ContDiff ℝ ∞ (fun x => ∑' i, a i * ‖φ i x‖ ^ 2) ∧
    (∀ x, Summable fun i => |a i| * ‖φ i x‖ ^ 2) ∧
    (∀ x, Summable fun i => |a i| * ∑ b, ‖fderiv ℝ (φ i) x (eb b)‖ ^ 2) ∧
    (∀ x (n : ℕ), Summable fun i => |a i| * ‖iteratedFDeriv ℝ n (fun x => ‖φ i x‖ ^ 2) x‖) ∧
    (∀ x (n : ℕ), iteratedFDeriv ℝ n (fun x => ∑' i, a i * ‖φ i x‖ ^ 2) x =
      ∑' i, a i • iteratedFDeriv ℝ n (fun x => ‖φ i x‖ ^ 2) x) ∧
    ∀ x, lapl (fun x => ∑' i, a i * ‖φ i x‖ ^ 2) x =
      ∑' i, a i * lapl (fun x => ‖φ i x‖ ^ 2) x := by
  have hs := hE.summable_weight hd hℓ hk hu hup
  have hP : PolyB e φ := hE.deriv_poly hℓ hk hu hup
  have hg : ∀ i, ContDiff ℝ ∞ fun x => ‖φ i x‖ ^ 2 := fun i => (hE.smooth i).norm_sq ℝ
  obtain ⟨h1, h2, h3⟩ := A3.series hs hg (PolyB.normSq hE.smooth hP) (a := a) ha
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2 h3
  refine ⟨h1, fun x => ?_, fun x => ?_, h2, h3, fun x => ?_⟩
  · simpa [norm_iteratedFDeriv_zero] using h2 x 0
  · obtain ⟨N, C, hC, h4⟩ := hP 1
    simp only [norm_iteratedFDeriv_one] at h4
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_rapid hs (fun i => abs_nonneg _) ha (N * 2)).mul_left (d * C ^ 2))
    have h5 : ∑ b, ‖fderiv ℝ (φ i) x (eb b)‖ ^ 2 ≤ d * (C * (1 + |e i|) ^ N) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ ((C * (1 + |e i|) ^ N) ^ 2) fun b _ => ?_).trans_eq
        (by simp)
      refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (φ i) x).le_opNorm _).trans ?_) 2
      simpa using h4 i x
    refine (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans_eq ?_
    rw [pow_mul]; ring
  · rw [lapl_eq_iterated _ (h1.of_le (by simp)), h3 x 2]
    have h5 : Summable fun i => a i • iteratedFDeriv ℝ 2 (fun x => ‖φ i x‖ ^ 2) x :=
      .of_norm ((h2 x 2).congr fun i => by rw [norm_smul, Real.norm_eq_abs])
    have h6 : ∀ m : Fin 2 → Pos d,
        HasSum (fun i => a i * iteratedFDeriv ℝ 2 (fun x => ‖φ i x‖ ^ 2) x m)
          ((∑' i, a i • iteratedFDeriv ℝ 2 (fun x => ‖φ i x‖ ^ 2) x) m) := fun m =>
      h5.hasSum.map (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pos d) ℝ m)
        (ContinuousLinearMap.continuous _)
    have h7 := hasSum_sum (s := Finset.univ) fun b _ => h6 ![eb b, eb b]
    rw [← h7.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [lapl_eq_iterated _ ((hg i).of_le (by simp)), Finset.mul_sum]

/-- **Kernels.** If `F(e_i/k)` decreases faster than every power of the eigenvalue, then the kernel
of `F(K/k)` converges absolutely, is continuous and symmetric up to complex conjugation, and
`∫_cell |F(K/k)(x,y)|² dx = F(K/k)²(y,y)`. -/
theorem Eig.tker_facts (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {F : ℝ → ℝ}
    (ha : ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * |F (e i / k)| ≤ C) :
    (∀ x y, Summable fun i => ‖(F (e i / k) : ℂ) * φ i x * conj (φ i y)‖) ∧
    (Continuous fun p : Pos d × Pos d => tker k e φ F p.1 p.2) ∧
    (∀ x y, tker k e φ F y x = conj (tker k e φ F x y)) ∧
    ∀ y, ∫ x in tcell d ℓ, ‖tker k e φ F x y‖ ^ 2 = ∑' i, F (e i / k) ^ 2 * ‖φ i y‖ ^ 2 := by
  have hs := hE.summable_weight hd hℓ hk hu hup
  obtain ⟨N, C, hC, h2⟩ := hE.deriv_poly hℓ hk hu hup 0
  simp only [norm_iteratedFDeriv_zero] at h2
  have h3 : ∀ i x y, ‖(F (e i / k) : ℂ) * φ i x * conj (φ i y)‖ ≤
      C ^ 2 * (|F (e i / k)| * (1 + |e i|) ^ (N * 2)) := fun i x y => by
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs]
    calc _ ≤ |F (e i / k)| * (C * (1 + |e i|) ^ N) * (C * (1 + |e i|) ^ N) := by
          gcongr
          · exact h2 i x
          · exact h2 i y
      _ = _ := by rw [pow_mul]; ring
  have h4 := (summable_rapid hs (fun i => abs_nonneg _) ha (N * 2)).mul_left (C ^ 2)
  refine ⟨fun x y => Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => h3 i x y) h4,
    continuous_tsum (fun i => ?_) h4 fun i p => h3 i p.1 p.2, fun x y => ?_, fun y => ?_⟩
  · have := (hE.smooth i).continuous
    exact (continuous_const.mul (this.comp continuous_fst)).mul
      (continuous_conj.comp (this.comp continuous_snd))
  · rw [tker, tker, Complex.conj_tsum]
    refine tsum_congr fun i => ?_
    simp only [map_mul, conj_ofReal, conj_conj]
    ring
  · have hc : ∀ M : ℕ, ∃ C', ∀ i, (1 + |e i|) ^ M * ‖(F (e i / k) : ℂ) * conj (φ i y)‖ ≤ C' :=
      fun M => by
      obtain ⟨C', hC'⟩ := ha (M + N)
      refine ⟨C * C', fun i => ?_⟩
      rw [norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs]
      calc _ ≤ (1 + |e i|) ^ M * (|F (e i / k)| * (C * (1 + |e i|) ^ N)) := by
            gcongr; exact h2 i y
        _ = C * ((1 + |e i|) ^ (M + N) * |F (e i / k)|) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC' i) hC
    obtain ⟨g1, -, -, g4⟩ := A3.eigSeries hE hd hℓ hk hu hup hc
    have h5 : ∀ x, ∑' i, (F (e i / k) : ℂ) * conj (φ i y) * φ i x = tker k e φ F x y := fun x =>
      tsum_congr fun i => by ring
    have h6 := hE.complete _ (memC g1.continuous ℓ)
    simp only [h5] at h6 g4
    rw [← h6.tsum_eq]
    refine tsum_congr fun i => ?_
    have h7 := g4 i
    rw [ec] at h7
    rw [h7, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `Kv = F` has a smooth periodic solution if `F` is orthogonal to the kernel of `K`. -/
theorem Eig.solve (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {F : Pos d → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFp : Geom.Invariant F (.periodic ℓ))
    (h0 : ∀ i, e i = 0 → ec ℓ φ F i = 0) : ∃ v : Pos d → ℂ, ContDiff ℝ ∞ v ∧
      Geom.Invariant v (.periodic ℓ) ∧ ∀ x, Kop k u v x = F x := by
  -- the numbers `e_i⁻¹` are bounded, with `0⁻¹ = 0`
  obtain ⟨B, hB⟩ := (tendsto_inv_atTop_zero.comp hE.tendsto).norm.bddAbove_range
  have hB' : ∀ i, |(e i)⁻¹| ≤ B := fun i => hB ⟨i, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have hc : ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * ‖((e i)⁻¹ : ℝ) * ec ℓ φ F i‖ ≤ C := fun N => by
    obtain ⟨C, hC⟩ := hE.ec_rapid hℓ hu hup hF hFp N
    refine ⟨B * C, fun i => ?_⟩
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul (hB' i) (hC i) (by positivity) hB0
  obtain ⟨h1, h2, -, h4⟩ := A3.eigSeries hE hd hℓ hk hu hup hc
  refine ⟨_, h1, h2, congrFun (A3.eq_of_ec hE hℓ (contDiff_Kop hu h1).continuous (per_Kop hup h2)
    hF.continuous hFp fun i => ?_)⟩
  rw [hE.ec_Kop hℓ hu hup (h1.of_le (by simp)) h2, h4, ← mul_assoc, ← ofReal_mul]
  by_cases h : e i = 0
  · rw [h0 i h, mul_zero]
  · rw [mul_inv_cancel₀ h, ofReal_one, one_mul]

end NextOrder.OneTheorem.Upper

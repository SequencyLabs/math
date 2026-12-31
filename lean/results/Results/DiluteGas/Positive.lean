import Results.DiluteGas.Gaussian
import Results.DiluteGas.Taylor
import Results.DiluteGas.Positive.Matrix
import Results.DiluteGas.Positive.Move
import D69N.StatementSanity0

/-! Positivity of `σ`: `√(2π) ≤ σ` (package C18 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- (i): a matrix inequality. -/
theorem trace_sqrt_ge {N : ℕ} {Y : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ}
    (hY : Y.IsHermitian) (h1 : ∀ i j a b, Y (i, a) (j, b) = Y (i, b) (j, a))
    (h2 : ∀ i j, ∑ a, Y (i, a) (j, a) = if i = j then 1 else 0) :
    (N : ℝ) - ∑ k, max (-hY.eigenvalues k) 0 ≤ ∑ k, √(max (hY.eigenvalues k) 0) := by
  simpa only [div_one] using Positive.sqrt_sum_eigenvalues_ge hY one_ne_zero h1 h2

/-- (ii): the extended potential is at least `u_N` everywhere. -/
theorem classicalEnergy_le_ext {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    classicalEnergy N ≤ ext N x := by
  refine (Positive.classicalEnergy_le_potential hx).trans ?_
  refine le_trans (le_add_of_nonneg_right ?_) (le_ext x)
  have := Real.pi_pos
  positivity

/-- (iii): near-minimisers have few negative modes. -/
theorem negative_modes {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ {N : ℕ}, 1 ≤ N → ∀ {X : Pos N}
    (hX : X ∈ sepConf a N) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ε ^ 2 / 2 * ∑ k, max (-(hessian_isHermitian hX.1.1).eigenvalues k) 0
      ≤ potential N 1 X - classicalEnergy N + C * ε ^ 3 * N := by
  obtain ⟨C₀, hG⟩ := exists_gaussian_state ha
  refine ⟨2 * Real.pi + 72 * |C₀|, fun {N} _ {X} hX ε hε hε1 => ?_⟩
  set lam := (hessian_isHermitian hX.1.1).eigenvalues with hlam
  set v : Fin N × Fin 3 → ℝ := fun k => if lam k < 0 then ε ^ 2 + ε ^ 3 else ε ^ 3 with hvdef
  have he2 : 0 < ε ^ 2 := pow_pos hε 2
  have he3 : 0 < ε ^ 3 := pow_pos hε 3
  have h32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hv3 : ∀ k, ε ^ 3 ≤ v k := fun k => by
    simp only [hvdef]; split_ifs <;> linarith
  have hv0 : ∀ k, 0 < v k := fun k => he3.trans_le (hv3 k)
  have hvτ : ∀ k, 2 * v k ≤ 4 * ε ^ 2 := fun k => by
    simp only [hvdef]; split_ifs <;> linarith
  -- the trace
  have htr : ∑ k, lam k = 4 * Real.pi * N := by
    have h := (hessian_isHermitian hX.1.1).trace_eq_sum_eigenvalues
    rw [trace_hessian hX.1.1] at h
    simpa using h.symm
  have hsum : ∑ k, ((0 : ℝ) ^ 2 / (4 * v k) + lam k * v k / 2)
      = 2 * Real.pi * N * ε ^ 3 - ε ^ 2 / 2 * ∑ k, max (-lam k) 0 := by
    have h : ∀ k, (0 : ℝ) ^ 2 / (4 * v k) + lam k * v k / 2
        = ε ^ 3 / 2 * lam k - ε ^ 2 / 2 * max (-lam k) 0 := by
      intro k
      simp only [hvdef]
      split_ifs with h
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, htr]
    ring
  -- the error terms
  have hτ : (4 * ε ^ 2) ^ (3 / 2 : ℝ) = 8 * ε ^ 3 := by
    have e : 4 * ε ^ 2 = (2 * ε) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    rw [e, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  have hinv : ∑ k, 1 / (4 * v k) ≤ N / ε ^ 6 := by
    have h : ∀ k, 1 / (4 * v k) ≤ 1 / (4 * ε ^ 3) := fun k =>
      one_div_le_one_div_of_le (by positivity) (by linarith [hv3 k])
    refine (Finset.sum_le_sum fun k _ => h k).trans ?_
    have h6 : ε ^ 6 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h6 hN0, mul_nonneg hN0 he3.le]
  have hsqrt : √(N * ∑ k, 1 / (4 * v k)) ≤ N / ε ^ 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg N)).trans (le_of_eq ?_)
    ring
  have herr : C₀ * (N * (4 * ε ^ 2) ^ (3 / 2 : ℝ) + (4 * ε ^ 2) ^ 3 * √(N * ∑ k, 1 / (4 * v k)))
      ≤ 72 * |C₀| * ε ^ 3 * N := by
    have h0 : 0 ≤ N * (4 * ε ^ 2) ^ (3 / 2 : ℝ)
        + (4 * ε ^ 2) ^ 3 * √(N * ∑ k, 1 / (4 * v k)) := by
      have : 0 ≤ (4 * ε ^ 2) ^ (3 / 2 : ℝ) := by positivity
      positivity
    refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) h0).trans ?_
    have h : N * (4 * ε ^ 2) ^ (3 / 2 : ℝ) + (4 * ε ^ 2) ^ 3 * √(N * ∑ k, 1 / (4 * v k))
        ≤ 72 * ε ^ 3 * N := by
      have h' := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (4 * ε ^ 2) ^ 3 by positivity)
      have e : (4 * ε ^ 2) ^ 3 * ((N : ℝ) / ε ^ 3) = 64 * ε ^ 3 * N := by
        field_simp
        ring
      rw [hτ]
      linarith
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg C₀)).trans (le_of_eq ?_)
    ring
  have hmain : ∀ δ, 0 < δ → classicalEnergy N
      ≤ ext N X + (2 * Real.pi * N * ε ^ 3 - ε ^ 2 / 2 * ∑ k, max (-lam k) 0)
        + 72 * |C₀| * ε ^ 3 * N + δ := by
    intro δ hδ
    obtain ⟨ψ, hψ, hint, hen⟩ :=
      hG hX.1.1 hX.2 v (4 * ε ^ 2) 0 δ hv0 hvτ le_rfl hδ
    rw [← hlam, hsum] at hen
    have hae : ∀ᵐ x : Pos N, Function.Injective x := by
      have h : ∀ j l : Fin N, ∀ᵐ x : Pos N, x j = x l → j = l := fun j l => by
        by_cases hjl : j = l
        · exact Filter.Eventually.of_forall fun _ _ => hjl
        · filter_upwards [compl_mem_ae_iff.2 (D69N.volume_electrons_coincide N hjl)] with x hx h
          exact absurd h hx
      filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (h j)] with x hx j l using hx j l
    have hlow : classicalEnergy N ≤ en 0 (ext N) Finset.univ ψ := by
      have hi : Integrable fun x => ‖ψ x‖ ^ 2 := by
        by_contra h
        exact one_ne_zero (hψ.mass.symm.trans (integral_undef h))
      have hmono : ∫ x, classicalEnergy N * ‖ψ x‖ ^ 2 ≤ ∫ x, ext N x * ‖ψ x‖ ^ 2 := by
        refine integral_mono_ae (hi.const_mul _) hint ?_
        filter_upwards [hae] with x hx
        exact mul_le_mul_of_nonneg_right (classicalEnergy_le_ext hx) (sq_nonneg _)
      rw [integral_const_mul, hψ.mass, mul_one] at hmono
      simpa [en] using hmono
    linarith
  have hfin := le_of_forall_pos_le_add hmain
  rw [ext_eq hX.1.2] at hfin
  linarith

/-- Every limit of the zero-point energy per particle along near-minimisers is at least
`√(2π)`. -/
theorem le_of_mem_zeroPointLimits {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ∈ zeroPointLimits a) :
    √(2 * Real.pi) ≤ s := by
  obtain ⟨n, x, hx, hlim⟩ := hs
  obtain ⟨C, hC⟩ := negative_modes ha
  have hpi := Real.pi_pos
  set exc : ℕ → ℝ := fun k => (potential (n k) 1 (x k) - classicalEnergy (n k)) / n k with hexc
  have hev : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ k in atTop,
      √(2 * Real.pi) * (1 - (2 / ε ^ 2 * exc k + 2 * C * ε) / (4 * Real.pi))
        ≤ zeroPoint (n k) (x k) / n k := by
    intro ε hε hε1
    filter_upwards [hx.size.eventually_ge_atTop 1] with k hk
    have hX : x k ∈ sepConf a (n k) := ⟨hx.mem k, hx.separated k⟩
    have hinj := hX.1.1
    have hn : (0 : ℝ) < n k := by exact_mod_cast hk
    have hmodes := hC hk hX ε hε hε1
    set lam := (hessian_isHermitian hinj).eigenvalues with hlam
    have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmat := Positive.sqrt_sum_eigenvalues_ge (hessian_isHermitian hinj) h4
      (hessian_symm hinj) (sum_hessian hinj)
    rw [← hlam] at hmat
    have hneg : ∑ i, max (-(lam i / (4 * Real.pi))) 0
        = (∑ i, max (-lam i) 0) / (4 * Real.pi) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← neg_div, ← max_div_div_right (by positivity : (0 : ℝ) ≤ 4 * Real.pi), zero_div]
    have hZ : zeroPoint (n k) (x k)
        = √(2 * Real.pi) * ∑ i, √(max (lam i / (4 * Real.pi)) 0) := by
      rw [zeroPoint_eq_sum hinj, ← hlam, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have e : max (lam i / (4 * Real.pi)) 0 = max (lam i) 0 / (4 * Real.pi) := by
        rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ 4 * Real.pi), zero_div]
      rw [e]
      field_simp
      ring
    have hS : ∑ i, max (-lam i) 0 ≤ (2 / ε ^ 2 * exc k + 2 * C * ε) * n k := by
      have e : (2 / ε ^ 2 * exc k + 2 * C * ε) * n k
          = 2 / ε ^ 2 * (potential (n k) 1 (x k) - classicalEnergy (n k) + C * ε ^ 3 * n k) := by
        simp only [hexc]
        field_simp
      rw [e]
      have h := mul_le_mul_of_nonneg_left hmodes (show 0 ≤ 2 / ε ^ 2 by positivity)
      have e' : 2 / ε ^ 2 * (ε ^ 2 / 2 * ∑ i, max (-lam i) 0) = ∑ i, max (-lam i) 0 := by
        field_simp
      rwa [e'] at h
    rw [le_div_iff₀ hn, hZ, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hmat) (Real.sqrt_nonneg _)
    rw [hneg, sub_mul, one_mul, div_mul_eq_mul_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hS (by positivity)) _
  have hε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      √(2 * Real.pi) * (1 - 2 * C * ε / (4 * Real.pi)) ≤ s := by
    intro ε hε hε1
    refine le_of_tendsto_of_tendsto ?_ hlim (hev ε hε hε1)
    have h : Tendsto (fun k => √(2 * Real.pi)
        * (1 - (2 / ε ^ 2 * exc k + 2 * C * ε) / (4 * Real.pi))) atTop
        (𝓝 (√(2 * Real.pi) * (1 - (2 / ε ^ 2 * 0 + 2 * C * ε) / (4 * Real.pi)))) :=
      ((((hx.excess.const_mul _).add_const _).div_const _).const_sub _).const_mul _
    simpa using h
  have h0 : Tendsto (fun ε : ℝ => √(2 * Real.pi) * (1 - 2 * C * ε / (4 * Real.pi)))
      (𝓝[>] 0) (𝓝 (√(2 * Real.pi))) := by
    have h : Continuous fun ε : ℝ => √(2 * Real.pi) * (1 - 2 * C * ε / (4 * Real.pi)) := by
      fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h0 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h using hε ε h.1 h.2

end Results.DiluteGas

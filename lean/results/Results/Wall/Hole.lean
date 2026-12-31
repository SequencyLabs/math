import Results.Wall.Hole.Few
import Results.Wall.Hole.Windows
import Results.Wall.Hole.Trial

/-! Package A25: a place without electrons. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The Hamiltonian `Ĥ_n^μ` satisfies the hypotheses of closedness. -/
theorem Adm.ham_nice {P : Par} (A : Adm P) (n : ℕ) : (A.ham n).Nice := Hole.ham_nice' A n

/-- The Hamiltonian `A_z` satisfies the hypotheses of closedness. -/
theorem Adm.hamAt_nice {P : Par} (A : Adm P) (z : E3) (n : ℕ) : (A.hamAt z n).Nice :=
  Hole.hamAt_nice' A z n

/-- The mean over a ball, for a `C²` function. -/
theorem ball_mean {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (z₀ : E3) {R : ℝ} (hR : 0 < R) :
    ∫ z in Metric.ball z₀ R, f z = 4 / 3 * Real.pi * R ^ 3 * (f z₀ + ∫ z in Metric.ball z₀ R,
      (1 / (4 * Real.pi * ‖z - z₀‖) - (3 * R ^ 2 - ‖z - z₀‖ ^ 2) / (8 * Real.pi * R ^ 3))
        * Laplacian.laplacian f z) := Hole.ball_mean' hf z₀ hR

/-- The energy as a function of the added place `z`. -/
theorem Adm.laplacian_hamAt (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Adm P) (n : ℕ) (Φ : H1State n),
    ContDiff ℝ 2 (fun z => (A.hamAt z n).en Φ) ∧
      ∀ z, Laplacian.laplacian (fun z => (A.hamAt z n).en Φ) z
        ≤ C * Φ.normSq - 4 * Real.pi * avg (fun x => ∑ i, P.σ.s (z - x i)) Φ.ψ :=
  Hole.laplacian_hamAt' P

/-- At most `C` windows meet a unit ball. -/
theorem Wins.card_le {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℕ, ∀ (W : Wins ρ) (z : E3),
    {j | (win ρ (W.p j) ∩ Metric.ball z 1).Nonempty}.ncard ≤ C := Hole.card_le' hρ

open Hole in
/-- An almost minimizer of `A_{z₀}` can be changed at bounded cost so that a ball near `z₀` is
empty. -/
theorem exists_hole (P : Par) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 / 2 ∧
    ∀ (A : Adm P) (n : ℕ) (z₀ : E3) (J : ℝ),
      (∀ (z : E3) (Φ : H1State n), J * Φ.normSq ≤ (A.hamAt z n).en Φ) →
      ∀ w : H1State n, w.normSq = 1 →
        (∀ v : H1State n, ‖(A.hamAt z₀ n).form v w - (J : ℂ) * inner ℂ v.toL2 w.toL2‖ ≤ ‖v.toL2‖) →
          ∃ y₀ : E3, Metric.ball y₀ r ⊆ Metric.ball z₀ 1 ∧ ∃ w' : H1State n, w'.normSq = 1 ∧
            (∀ s x, (∃ i, x i ∈ Metric.ball y₀ r) → w'.ψ s x = 0) ∧
            (A.hamAt z₀ n).en w' ≤ J + C ∧ avg (cnt (Metric.ball z₀ 2)) w'.ψ ≤ C := by
  obtain ⟨B, hB, hfew⟩ := few P
  obtain ⟨r, hr, hr4, hball⟩ := find_ball B
  obtain ⟨Cw, hCw⟩ := Wins.card_le P.ρ0
  obtain ⟨c, hc, hdf⟩ := df_prodCut_sq
  set E : ℝ := 1 + (c / r) ^ 2 + 2 * Cw with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨max (2 * E) (2 * B), r, le_max_of_le_left (by positivity), hr, by linarith,
    fun A n z₀ J hJ w hw hres => ?_⟩
  -- the energy of `w` above `J`
  have hwn : (inner ℂ w.toL2 w.toL2 : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, w.norm_toL2_sq, hw, RCLike.ofReal_one]
  have hw1 : ‖w.toL2‖ = 1 := by
    have h : ‖w.toL2‖ ^ 2 = 1 := by rw [w.norm_toL2_sq, hw]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hQ0 : (A.hamAt z₀ n).en w - J ≤ 1 := by
    have h := (Complex.re_le_norm _).trans (hres w)
    rw [hwn, mul_one, Complex.sub_re, Complex.ofReal_re, hw1] at h
    exact h
  have hN2 := hfew A n z₀ J hJ w hw hQ0
  obtain ⟨y₀, hsub, hhalf⟩ := hball z₀ n w hN2
  refine ⟨y₀, hsub, ?_⟩
  have hf := mult_prodCut y₀ hr n
  set v := cutState hf w with hv
  set v₂ := cutState hf v with hv₂
  have hρ : ∀ s, Integrable fun x => ‖w.ψ s x‖ ^ 2 := fun s => w.integrable_norm_sq s
  have icnt : ∀ (U : Set E3), MeasurableSet U → ∀ s, Integrable fun x : Pos n =>
      cnt U x * ‖w.ψ s x‖ ^ 2 := by
    intro U hU s
    refine (hρ s).bdd_mul (c := n) ?_ (.of_forall fun x => ?_)
    · exact (Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hU).comp (measurable_pi_apply i)).aestronglyMeasurable
    · unfold cnt
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
      by_cases h : x i ∈ U
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  have hcnt0 : ∀ (U : Set E3) (x : Pos n), 0 ≤ cnt U x := fun U x =>
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  -- the norm of `f w`
  have ev : ∀ s x, ‖v.ψ s x‖ ^ 2 = prodCut y₀ r x ^ 2 * ‖w.ψ s x‖ ^ 2 := fun s x => by
    rw [hv, cutState_ψ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf1 : ∀ x : Pos n, prodCut y₀ r x ^ 2 ≤ 1 := fun x =>
    pow_le_one₀ (hf.nonneg x) (hf.le_one x)
  have iv : ∀ s, Integrable fun x => prodCut y₀ r x ^ 2 * ‖w.ψ s x‖ ^ 2 := fun s =>
    (v.integrable_norm_sq s).congr (.of_forall (ev s))
  have hNlow : 1 / 2 ≤ v.normSq := by
    have h1 : w.normSq - avg (cnt (ball y₀ (2 * r))) w.ψ ≤ v.normSq := by
      unfold H1State.normSq avg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [ev]
      rw [← integral_sub (hρ s) (icnt _ measurableSet_ball s)]
      refine integral_mono ((hρ s).sub (icnt _ measurableSet_ball s)) (iv s) fun x => ?_
      have := mul_le_mul_of_nonneg_right (one_sub_cnt_le y₀ hr x) (sq_nonneg ‖w.ψ s x‖)
      simp only
      linarith
    rw [hw] at h1
    linarith
  have hN0 : 0 < v.normSq := by linarith
  set k : ℂ := (((Real.sqrt v.normSq)⁻¹ : ℝ) : ℂ) with hk
  have hk2 : ‖k‖ ^ 2 = v.normSq⁻¹ := D69N.StateOps.norm_inv_sqrt_sq hN0
  have hNi : v.normSq⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hN0 two_pos]
    linarith
  refine ⟨v.smul k, ?_, ?_, ?_, ?_⟩
  · rw [D69N.H1State.normSq_smul, hk2, inv_mul_cancel₀ hN0.ne']
  · rintro s x ⟨i, hi⟩
    have h0 : prodCut y₀ r x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hole_zero hi)
    rw [D69N.H1State.smul_ψ, hv, cutState_ψ, h0, Complex.ofReal_zero, zero_mul, mul_zero]
  · -- the energy
    have hnice := Adm.hamAt_nice A z₀ n
    have himsv := ims (A.hamAt z₀ n) hnice.α_meas hnice.α_ge hnice.α_le hf w
    rw [← hv, ← hv₂] at himsv
    have hform : ((A.hamAt z₀ n).form v₂ w).re ≤ J * v.normSq + 1 := by
      have hin : (inner ℂ v₂.toL2 w.toL2 : ℂ) = (v.normSq : ℂ) := by
        rw [L2Sum v₂ w]
        unfold H1State.normSq
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        rw [ev, hv₂, cutState_ψ, hv, cutState_ψ, map_mul, map_mul, Complex.conj_ofReal]
        push_cast
        rw [← Complex.conj_mul' (w.ψ s x)]
        ring
      have hv2n : ‖v₂.toL2‖ ≤ 1 := by
        have h : ‖v₂.toL2‖ ^ 2 ≤ 1 := by
          rw [v₂.norm_toL2_sq, ← hw]
          unfold H1State.normSq
          refine Finset.sum_le_sum fun s _ => ?_
          refine integral_mono (v₂.integrable_norm_sq s) (hρ s) fun x => ?_
          have e : ‖v₂.ψ s x‖ ^ 2 = prodCut y₀ r x ^ 2 * (prodCut y₀ r x ^ 2
              * ‖w.ψ s x‖ ^ 2) := by
            rw [hv₂, cutState_ψ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              ev]
          simp only [e]
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (sq_nonneg _)
            ((mul_le_of_le_one_left (sq_nonneg _) (hf1 x)).trans (hf1 x))
        exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
      have h := (Complex.re_le_norm _).trans (hres v₂)
      rw [hin, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h
      linarith
    have hkin : (∑ s, ∑ j, ∑ a, ∫ x, (A.hamAt z₀ n).α (x j) / 2
        * (df (prodCut y₀ r) j a x ^ 2 * ‖w.ψ s x‖ ^ 2)) ≤ (c / r) ^ 2 := by
      have hterm : ∀ s (j : Fin n) (a : Fin 3), ∫ x, (A.hamAt z₀ n).α (x j) / 2
          * (df (prodCut y₀ r) j a x ^ 2 * ‖w.ψ s x‖ ^ 2)
          ≤ (c / r) ^ 2 / 2 * ∫ x : Pos n,
            (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x j) * ‖w.ψ s x‖ ^ 2 := by
        intro s j a
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun x => ?_) ?_ (.of_forall fun x => ?_)
        · have h1 := hnice.α_ge (x j)
          exact mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        · refine Integrable.const_mul ((hρ s).bdd_mul (c := 1) ?_ (.of_forall fun x => ?_)) _
          · exact ((measurable_const.indicator measurableSet_ball).comp
              (measurable_pi_apply j)).aestronglyMeasurable
          · by_cases h : x j ∈ ball y₀ (2 * r)
            · rw [indicator_of_mem h, norm_one]
            · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
        · simp only
          have h1 := hnice.α_le (x j)
          have h2 := hnice.α_ge (x j)
          have h3 := mul_le_mul_of_nonneg_right (hdf y₀ r hr n j a x) (sq_nonneg ‖w.ψ s x‖)
          have h4 : 0 ≤ df (prodCut y₀ r) j a x ^ 2 * ‖w.ψ s x‖ ^ 2 :=
            mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have h5 := mul_le_mul_of_nonneg_right
            (show (A.hamAt z₀ n).α (x j) / 2 ≤ 1 / 2 by linarith) h4
          linarith
      have hs : ∀ s, (∑ j, ∑ a, ∫ x, (A.hamAt z₀ n).α (x j) / 2
          * (df (prodCut y₀ r) j a x ^ 2 * ‖w.ψ s x‖ ^ 2))
          ≤ 3 * ((c / r) ^ 2 / 2) * ∫ x, cnt (ball y₀ (2 * r)) x * ‖w.ψ s x‖ ^ 2 := by
        intro s
        have i1 : ∀ j : Fin n, Integrable fun x : Pos n =>
            (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x j) * ‖w.ψ s x‖ ^ 2 := by
          intro j
          refine (hρ s).bdd_mul (c := 1) ?_ (.of_forall fun x => ?_)
          · exact ((measurable_const.indicator measurableSet_ball).comp
              (measurable_pi_apply j)).aestronglyMeasurable
          · by_cases h : x j ∈ ball y₀ (2 * r)
            · rw [indicator_of_mem h, norm_one]
            · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
        have e : ∫ x, cnt (ball y₀ (2 * r)) x * ‖w.ψ s x‖ ^ 2
            = ∑ j : Fin n, ∫ x : Pos n,
              (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x j) * ‖w.ψ s x‖ ^ 2 := by
          unfold cnt
          simp only [Finset.sum_mul]
          exact integral_finsetSum _ fun j _ => i1 j
        rw [e, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (Finset.sum_le_sum fun a _ => hterm s j a).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      refine (Finset.sum_le_sum fun s _ => hs s).trans ?_
      rw [← Finset.mul_sum]
      change 3 * ((c / r) ^ 2 / 2) * avg (cnt (ball y₀ (2 * r))) w.ψ ≤ (c / r) ^ 2
      have h1 := mul_le_mul_of_nonneg_left hhalf
        (show 0 ≤ 3 * ((c / r) ^ 2 / 2) by positivity)
      linarith [sq_nonneg (c / r)]
    have hwin := windows_le A hCw y₀ hr (by linarith) w hw
    rw [← hv, ← hv₂] at hwin
    have hen : (A.hamAt z₀ n).en v ≤ J * v.normSq + E := by
      rw [himsv]
      have e : (A.hamAt z₀ n).B = (A.γ : ℂ) • A.W.tot n := rfl
      rw [e]
      linarith
    rw [en_smul, hk2]
    have h1 := mul_le_mul_of_nonneg_left hen (inv_nonneg.2 hN0.le)
    have h2 : v.normSq⁻¹ * (J * v.normSq + E) = J + v.normSq⁻¹ * E := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hNi hE0
    have h4 := le_max_left (2 * E) (2 * B)
    linarith
  · -- few electrons
    have h1 : avg (cnt (ball z₀ 2)) v.ψ ≤ avg (cnt (ball z₀ 2)) w.ψ := by
      unfold avg
      refine Finset.sum_le_sum fun s _ => ?_
      refine integral_mono_of_nonneg
        (.of_forall fun x => mul_nonneg (hcnt0 _ x) (sq_nonneg _))
        (icnt _ measurableSet_ball s) (.of_forall fun x => ?_)
      simp only [ev]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hf1 x)) (hcnt0 _ x)
    have h2 : avg (cnt (ball z₀ 2)) (v.smul k).ψ
        = v.normSq⁻¹ * avg (cnt (ball z₀ 2)) v.ψ := by
      rw [← hk2]
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [D69N.H1State.smul_ψ, norm_mul]
      ring
    have h3 : 0 ≤ avg (cnt (ball z₀ 2)) v.ψ :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
        mul_nonneg (hcnt0 _ x) (sq_nonneg _)
    rw [h2]
    have h4 := mul_le_mul hNi (h1.trans hN2) h3 zero_le_two
    exact h4.trans (le_max_right _ _)

end Results.Wall

import Results.Exchange.SupBound.Energy

/-! Package B6: the Coulomb part of the potential is small against the gradient. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.SupB

variable {n : ℕ}

/-- The number of singular terms of the weight. -/
def nterm (n : ℕ) : ℝ := n * n + (allPairs n).card

/-- The number of singular terms is nonnegative. -/
theorem nterm_nonneg (n : ℕ) : 0 ≤ nterm n := by
  unfold nterm
  positivity

/-- `√a √b ≤ d b + a / (4 d)`. -/
theorem sqrt_mul_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    √a * √b ≤ d * b + a / (4 * d) := by
  have h : 0 ≤ (2 * d * √b - √a) ^ 2 / (4 * d) := by positivity
  have e : (2 * d * √b - √a) ^ 2 / (4 * d) = d * √b ^ 2 + √a ^ 2 / (4 * d) - √a * √b := by
    field_simp
    ring
  rw [e, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  linarith

/-- `∫ w |v|² ≤ ‖v‖² + N (d ‖∇v‖² + ‖v‖² / (4 d))`. -/
theorem integral_wt_le (C : Fin n → E3) (v : H1Fun n) {d : ℝ} (hd : 0 < d) :
    ∫ x, wt C x * ‖v.ψ x‖ ^ 2
      ≤ v.nSq + nterm n * (d * ScalarSpace.kin v + v.nSq / (4 * d)) := by
  set B : ℝ := d * ScalarSpace.kin v + v.nSq / (4 * d) with hB
  have hbound : ∀ j, √v.nSq * √(ScalarSpace.kinOf v j) ≤ B := by
    intro j
    have h1 : ScalarSpace.kinOf v j ≤ ScalarSpace.kin v :=
      Finset.single_le_sum (fun k _ => ScalarSpace.kinOf_nonneg v k) (Finset.mem_univ j)
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)) ?_
    exact sqrt_mul_le (ScalarSpace.nSq_nonneg v) (ScalarSpace.kin_nonneg v) hd
  have h0 := (memLp_two_iff_integrable_sq_norm v.ψ_memLp.aestronglyMeasurable).1 v.ψ_memLp
  have h1 : ∀ i j, Integrable (fun x : Pos n => 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2) ∧
      ∫ x, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2 ≤ B := fun i j =>
    ⟨(ScalarSpace.attraction_le v i (C j)).1,
      (ScalarSpace.attraction_le v i (C j)).2.trans (hbound i)⟩
  have h2 : ∀ p ∈ allPairs n,
      Integrable (fun x : Pos n => 1 / ‖x p.1 - x p.2‖ * ‖v.ψ x‖ ^ 2) ∧
        ∫ x, 1 / ‖x p.1 - x p.2‖ * ‖v.ψ x‖ ^ 2 ≤ B := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.1 hp).2
    have h := coulomb_pair_le_of_hasWeakPartial v.ψ (v.grad p.1) p.1 p.2 hne
      v.ψ_memLp (v.grad_memLp p.1) (v.weak p.1)
    simp only [one_div_mul_eq_div]
    exact ⟨h.1, h.2.trans (hbound p.1)⟩
  have s1 : Integrable fun x => ∑ i, ∑ j, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 i j).1
  have s2 : Integrable fun x => ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ * ‖v.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun p hp => (h2 p hp).1
  have e : ∀ x, wt C x * ‖v.ψ x‖ ^ 2 = ‖v.ψ x‖ ^ 2
      + (∑ i, ∑ j, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2)
      + ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ * ‖v.ψ x‖ ^ 2 := by
    intro x
    simp only [wt, add_mul, one_mul, Finset.sum_mul]
  have s01 : Integrable fun x => ‖v.ψ x‖ ^ 2 + ∑ i, ∑ j, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2 :=
    h0.add s1
  simp only [e]
  rw [integral_add s01 s2, integral_add h0 s1,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 i j).1,
    integral_finsetSum _ fun p hp => (h2 p hp).1]
  have t1 : ∑ i, ∫ x, ∑ j, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2 ≤ (n * n : ℝ) * B := by
    have h : ∀ i, ∫ x, ∑ j, 1 / ‖x i - C j‖ * ‖v.ψ x‖ ^ 2 ≤ (n : ℝ) * B := by
      intro i
      rw [integral_finsetSum _ fun j _ => (h1 i j).1]
      refine (Finset.sum_le_sum fun j _ => (h1 i j).2).trans_eq ?_
      simp
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    simp [mul_assoc]
  have t2 : ∑ p ∈ allPairs n, ∫ x, 1 / ‖x p.1 - x p.2‖ * ‖v.ψ x‖ ^ 2
      ≤ (allPairs n).card * B := by
    refine (Finset.sum_le_sum fun p hp => (h2 p hp).2).trans_eq ?_
    simp
  have e2 : nterm n * B = (n * n : ℝ) * B + (allPairs n).card * B := by
    unfold nterm
    ring
  rw [e2, show v.nSq = ∫ x, ‖v.ψ x‖ ^ 2 from rfl]
  linarith

/-- A smooth compactly supported function is a multiplier. -/
theorem isC1Mult_of {α : Pos n → ℝ} (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) :
    Flux.IsC1Mult α := by
  refine ⟨hα.of_le (by norm_cast), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hα.continuous
    exact ⟨M, hM⟩
  · have h : ∀ p : Fin n × Fin 3, ∃ M, ∀ x, ‖rd α p.1 p.2 x‖ ≤ M := fun p =>
      (hasCompactSupport_rd hc p.1 p.2).exists_bound_of_continuous
        (contDiff_rd hα p.1 p.2).continuous
    choose M hM using h
    refine ⟨∑ p, |M p|, fun j b x => ?_⟩
    exact ((hM (j, b) x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun p => |M p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (j, b)))

/-- The lower bound of the potential term for `β = α²`. -/
theorem pot_ge (C : Fin n → E3) (u : H1Fun n) (V : Pos n → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {α : Pos n → ℝ} (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hVb : ∀ z, α z ≠ 0 → |V z| ≤ K * wt C z) {d : ℝ} (hd : 0 < d) :
    -(K * ((∫ x, α x ^ 2 * ‖u.ψ x‖ ^ 2)
        + nterm n * (d * (2 * (∑ j, ∑ b, ∫ x, α x ^ 2 * ‖u.grad j b x‖ ^ 2)
            + 2 * ∫ x, (∑ j, ∑ b, rd α j b x ^ 2) * ‖u.ψ x‖ ^ 2)
          + (∫ x, α x ^ 2 * ‖u.ψ x‖ ^ 2) / (4 * d))))
      ≤ ∫ x, V x * α x ^ 2 * ‖u.ψ x‖ ^ 2 := by
  have hm := isC1Mult_of hα hc
  set v := Flux.mulC1 hm u with hv
  have hnorm : ∀ x, ‖v.ψ x‖ ^ 2 = α x ^ 2 * ‖u.ψ x‖ ^ 2 := by
    intro x
    change ‖(α x : ℂ) * u.ψ x‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnSq : v.nSq = ∫ x, α x ^ 2 * ‖u.ψ x‖ ^ 2 :=
    integral_congr_ae (.of_forall hnorm)
  -- the kinetic energy of the product
  have hsq : ∀ f : Pos n → ℂ, MemLp f 2 volume → Integrable fun x => ‖f x‖ ^ 2 := fun f hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have i1 : ∀ j b, Integrable fun x => α x ^ 2 * ‖u.grad j b x‖ ^ 2 := by
    intro j b
    have h := hsq _ (memLp_bdd_mul hm.smooth.continuous hm.bdd (u.grad_memLp j b))
    refine h.congr (.of_forall fun x => ?_)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have i2 : ∀ j b, Integrable fun x => rd α j b x ^ 2 * ‖u.ψ x‖ ^ 2 := by
    intro j b
    have h := hsq _ (memLp_bdd_mul (hm.continuous_rd j b)
      (hm.bdd'.imp fun _ h => h j b) u.ψ_memLp)
    refine h.congr (.of_forall fun x => ?_)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgrad : ∀ j b, ∫ x, ‖v.grad j b x‖ ^ 2
      ≤ 2 * (∫ x, α x ^ 2 * ‖u.grad j b x‖ ^ 2) + 2 * ∫ x, rd α j b x ^ 2 * ‖u.ψ x‖ ^ 2 := by
    intro j b
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i1 j b).const_mul 2) ((i2 j b).const_mul 2)]
    refine integral_mono (hsq _ (v.grad_memLp j b))
      (((i1 j b).const_mul 2).add ((i2 j b).const_mul 2)) fun x => ?_
    change ‖(α x : ℂ) * u.grad j b x + (rd α j b x : ℂ) * u.ψ x‖ ^ 2 ≤ _
    have h := norm_add_le ((α x : ℂ) * u.grad j b x) ((rd α j b x : ℂ) * u.ψ x)
    have h2 := mul_self_le_mul_self (norm_nonneg _) h
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2 ⊢
    rw [← sq_abs (α x), ← sq_abs (rd α j b x)]
    nlinarith [sq_nonneg (|α x| * ‖u.grad j b x‖ - |rd α j b x| * ‖u.ψ x‖)]
  have hkin : ScalarSpace.kin v
      ≤ 2 * (∑ j, ∑ b, ∫ x, α x ^ 2 * ‖u.grad j b x‖ ^ 2)
        + 2 * ∫ x, (∑ j, ∑ b, rd α j b x ^ 2) * ‖u.ψ x‖ ^ 2 := by
    have e : ∫ x, (∑ j, ∑ b, rd α j b x ^ 2) * ‖u.ψ x‖ ^ 2
        = ∑ j, ∑ b, ∫ x, rd α j b x ^ 2 * ‖u.ψ x‖ ^ 2 := by
      simp only [Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => i2 j b]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => i2 j b
    rw [e]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => hgrad j b
  have hw := (isWeight_wt C).integrable v
  have h1 := integral_wt_le C v hd
  have hle : ∀ x, ‖V x * α x ^ 2 * ‖u.ψ x‖ ^ 2‖ ≤ K * (wt C x * ‖v.ψ x‖ ^ 2) := by
    intro x
    rw [hnorm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (α x)),
      abs_of_nonneg (sq_nonneg ‖u.ψ x‖)]
    by_cases h0 : α x = 0
    · simp [h0]
    · have h := mul_le_mul_of_nonneg_right (hVb x h0)
        (mul_nonneg (sq_nonneg (α x)) (sq_nonneg ‖u.ψ x‖))
      linarith
  have h2 : ‖∫ x, V x * α x ^ 2 * ‖u.ψ x‖ ^ 2‖ ≤ K * ∫ x, wt C x * ‖v.ψ x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hw.const_mul K) (.of_forall hle)
  have h3 : ∫ x, wt C x * ‖v.ψ x‖ ^ 2 ≤ (∫ x, α x ^ 2 * ‖u.ψ x‖ ^ 2)
      + nterm n * (d * (2 * (∑ j, ∑ b, ∫ x, α x ^ 2 * ‖u.grad j b x‖ ^ 2)
          + 2 * ∫ x, (∑ j, ∑ b, rd α j b x ^ 2) * ‖u.ψ x‖ ^ 2)
        + (∫ x, α x ^ 2 * ‖u.ψ x‖ ^ 2) / (4 * d)) := by
    rw [← hnSq]
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hkin hd.le) le_rfl) (nterm_nonneg n)))
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hK)
  rw [Real.norm_eq_abs] at h4
  exact (neg_le_neg h4).trans (neg_abs_le _)

end Results.Exchange.SupB

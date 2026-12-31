import Results.Exchange.Localise.Basic
import D69N.Route.AtomProjectionsPair

/-! Package B4: two electrons, and `k` electrons, at one nucleus. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Loc

variable {n : ℕ}

/-! ## Density -/

/-- Every `f ∈ H¹` is a limit of test functions in all the quantities that enter the forms. -/
theorem approx (f : H1Fun n) : ∃ F : ℕ → H1Fun n,
    (∀ m, IsTestFunction (F m).ψ ∧ ∀ j a, (F m).grad j a = partialDeriv (F m).ψ j a) ∧
    Tendsto (fun m => (F m).nSq) atTop (𝓝 f.nSq) ∧
    (∀ j, Tendsto (fun m => ScalarSpace.kinOf (F m) j) atTop (𝓝 (ScalarSpace.kinOf f j))) ∧
    ∀ w : Pos n → ℝ, ScalarSpace.IsWeight w →
      Tendsto (fun m => ∫ x, w x * ‖(F m).ψ x‖ ^ 2) atTop (𝓝 (∫ x, w x * ‖f.ψ x‖ ^ 2)) := by
  obtain ⟨φ, hφ, h, hg⟩ := ScalarSpace.exists_testFunction_approx f
  refine ⟨fun m => H1Fun.ofTest (φ m) (hφ m), fun m => ⟨hφ m, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun m => (hφ m).memLp_two.toLp (φ m)) atTop (𝓝 (f.ψ_memLp.toLp f.ψ)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m => (hφ m).memLp_two) _ f.ψ_memLp).2 h
    have h2 := h1.norm.pow 2
    simp only [norm_toLp_sq] at h2
    exact h2
  · intro j
    refine tendsto_finsetSum _ fun a _ => ?_
    have h1 : Tendsto (fun m => ((hφ m).partialDeriv j a).memLp_two.toLp (partialDeriv (φ m) j a))
        atTop (𝓝 ((f.grad_memLp j a).toLp (f.grad j a))) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m => ((hφ m).partialDeriv j a).memLp_two) _
        (f.grad_memLp j a)).2 (hg j a)
    have h2 := h1.norm.pow 2
    simp only [norm_toLp_sq] at h2
    exact h2
  · intro w hw
    have h1 := ScalarSpace.tendsto_toS (F := fun m => H1Fun.ofTest (φ m) (hφ m)) h hg
    have h2 := (((ScalarSpace.mulSqrt hw).continuous.tendsto _).comp h1).norm.pow 2
    have e : ∀ g : H1Fun n, ‖ScalarSpace.mulSqrt hw g.toS‖ ^ 2 = ∫ x, w x * ‖g.ψ x‖ ^ 2 := by
      intro g
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ScalarSpace.inner_mulSqrt_toS]
      have h3 : ∫ x, (w x : ℂ) * (conj (g.ψ x) * g.ψ x) = ((∫ x, w x * ‖g.ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [Complex.conj_mul']
        push_cast
        rfl
      rw [h3]
      exact Complex.ofReal_re _
    simp only [Function.comp_def, e] at h2
    exact h2

/-! ## The hydrogen pair -/

/-- Two particles coincide only on a null set. -/
theorem ae_ne {j k : Fin n} (hjk : j ≠ k) : ∀ᵐ x : Pos n, x j ≠ x k := by
  let L : Pos n →ₗ[ℝ] E3 := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) j
    - LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k
  have hL : LinearMap.ker L ≠ ⊤ := fun h => by
    have h1 : (Pi.single j (EuclideanSpace.single 0 1) : Pos n) ∈ LinearMap.ker L := by
      rw [h]; trivial
    have h2 := congrArg (fun y : E3 => y 0) (LinearMap.mem_ker.1 h1)
    simp [L, Pi.single_eq_of_ne hjk.symm] at h2
  have h := Measure.addHaar_submodule (volume : Measure (Pos n)) _ hL
  refine measure_mono_null (fun x hx => ?_) h
  have h1 : x j = x k := not_not.1 hx
  exact LinearMap.mem_ker.2 (by simp [L, h1])

/-- `∫ p² |x₀|² = 3` and `∫ p² |x₁|² = 3`. -/
theorem pair_moment (i : Fin 2) : Integrable (fun x : Pos 2 => pairGs x ^ 2 * ‖x i‖ ^ 2) ∧
    ∫ x : Pos 2, pairGs x ^ 2 * ‖x i‖ ^ 2 = 3 := by
  obtain ⟨h1, h2⟩ := moment_two
  have h3 : Integrable fun y : E3 => hyd y ^ 2 := by
    have h := PairGap.pairFun
    exact (integrable_of_integral_eq_one integral_hyd_sq)
  let g : Fin 2 → E3 → ℝ := fun l y => if l = i then ‖y‖ ^ 2 * hyd y ^ 2 else hyd y ^ 2
  have hg : ∀ l, Integrable (g l) := fun l => by
    by_cases h : l = i
    · simpa only [g, ite_eq_left h] using h1
    · simpa only [g, ite_eq_right h] using h3
  have e : (fun x : Pos 2 => pairGs x ^ 2 * ‖x i‖ ^ 2) = fun x => ∏ l, g l (x l) := by
    funext x
    fin_cases i <;> simp [g, pairGs, Fin.prod_univ_two] <;> ring
  rw [e]
  refine ⟨Integrable.fintype_prod (μ := fun _ => volume) hg, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
  fin_cases i <;> simp [g, h2, integral_hyd_sq]

/-- `p` is normalised. -/
theorem pair_square : Integrable (fun x : Pos 2 => pairGs x ^ 2) ∧
    ∫ x : Pos 2, pairGs x ^ 2 = 1 := by
  have e : ∀ x : Pos 2, ‖PairGap.pairFun.ψ x‖ ^ 2 = pairGs x ^ 2 := fun x => by
    rw [PairGap.pairFun_ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_⟩
  · have h := (memLp_two_iff_integrable_sq_norm PairGap.pairFun.ψ_memLp.aestronglyMeasurable).1
      PairGap.pairFun.ψ_memLp
    simpa only [e] using h
  · have h := PairGap.pairFun_nSq
    simpa only [H1Fun.nSq, e] using h

/-- The reflection of the second particle. -/
theorem exists_flip : ∃ T : Pos 2 ≃ᵐ Pos 2, MeasurePreserving T volume volume ∧
    (∀ x, T x 0 = x 0) ∧ ∀ x, T x 1 = -x 1 := by
  let e : Fin 2 → E3 ≃ᵐ E3 := ![MeasurableEquiv.refl E3, MeasurableEquiv.neg E3]
  have he : ∀ l, MeasurePreserving (e l) volume volume := fun l => by
    fin_cases l
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg _
  exact ⟨MeasurableEquiv.piCongrRight e, volume_preserving_pi he, fun _ => rfl, fun _ => rfl⟩

/-- `⟨p, |x₀ - x₁| p⟩ ≤ 3`. -/
theorem pair_dist : Integrable (fun x : Pos 2 => pairGs x ^ 2 * ‖x 0 - x 1‖) ∧
    ∫ x : Pos 2, pairGs x ^ 2 * ‖x 0 - x 1‖ ≤ 3 := by
  obtain ⟨s1, s2⟩ := pair_square
  obtain ⟨a1, a2⟩ := pair_moment 0
  obtain ⟨b1, b2⟩ := pair_moment 1
  have hb : ∀ x : Pos 2, ‖x 0 - x 1‖ ≤ (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) / 6 + 3 := fun x => by
    have h1 := norm_sub_le (x 0) (x 1)
    nlinarith [sq_nonneg (‖x 0‖ - 3), sq_nonneg (‖x 1‖ - 3)]
  have hint : Integrable fun x : Pos 2 => pairGs x ^ 2 * ‖x 0 - x 1‖ := by
    have hdom : Integrable fun x : Pos 2 => pairGs x ^ 2 * ‖x 0‖ ^ 2 / 6
        + pairGs x ^ 2 * ‖x 1‖ ^ 2 / 6 + 3 * pairGs x ^ 2 :=
      ((a1.div_const 6).add (b1.div_const 6)).add (s1.const_mul _)
    refine hdom.mono' ?_ (.of_forall fun x => ?_)
    · exact s1.aestronglyMeasurable.mul (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (hb x) (sq_nonneg (pairGs x))
      linarith
  have hint' : Integrable (fun x : Pos 2 => pairGs x ^ 2 * ‖x 0 + x 1‖) ∧
      ∫ x : Pos 2, pairGs x ^ 2 * ‖x 0 + x 1‖ = ∫ x : Pos 2, pairGs x ^ 2 * ‖x 0 - x 1‖ := by
    obtain ⟨T, hT, t0, t1⟩ := exists_flip
    have hn : ∀ x : Pos 2, pairGs x ^ 2 * ‖x 0 + x 1‖
        = pairGs (T x) ^ 2 * ‖T x 0 - T x 1‖ := fun x => by
      have hp : pairGs (T x) = pairGs x := by simp only [pairGs, t0, t1, hyd, norm_neg]
      rw [hp, t0, t1, sub_neg_eq_add]
    simp only [hn]
    exact ⟨(hT.integrable_comp_emb T.measurableEmbedding
        (g := fun y : Pos 2 => pairGs y ^ 2 * ‖y 0 - y 1‖)).2 hint,
      hT.integral_comp' (fun y : Pos 2 => pairGs y ^ 2 * ‖y 0 - y 1‖)⟩
  obtain ⟨hint', heq⟩ := hint'
  refine ⟨hint, ?_⟩
  have hsum : ∀ x : Pos 2, pairGs x ^ 2 * ‖x 0 - x 1‖ + pairGs x ^ 2 * ‖x 0 + x 1‖
      ≤ pairGs x ^ 2 * ‖x 0‖ ^ 2 / 3 + pairGs x ^ 2 * ‖x 1‖ ^ 2 / 3 + 3 * pairGs x ^ 2 :=
    fun x => by
    have h1 := parallelogram_law_with_norm ℝ (x 0) (x 1)
    have h2 : ‖x 0 - x 1‖ + ‖x 0 + x 1‖ ≤ (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) / 3 + 3 := by
      nlinarith [sq_nonneg (‖x 0 - x 1‖ - 3), sq_nonneg (‖x 0 + x 1‖ - 3)]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (pairGs x))
    linarith
  have hr : Integrable fun x : Pos 2 => pairGs x ^ 2 * ‖x 0‖ ^ 2 / 3
      + pairGs x ^ 2 * ‖x 1‖ ^ 2 / 3 + 3 * pairGs x ^ 2 :=
    ((a1.div_const 3).add (b1.div_const 3)).add (s1.const_mul _)
  have h := integral_mono (f := fun x : Pos 2 => pairGs x ^ 2 * ‖x 0 - x 1‖
      + pairGs x ^ 2 * ‖x 0 + x 1‖) (g := fun x : Pos 2 => pairGs x ^ 2 * ‖x 0‖ ^ 2 / 3
      + pairGs x ^ 2 * ‖x 1‖ ^ 2 / 3 + 3 * pairGs x ^ 2) (hint.add hint') hr hsum
  rw [integral_add hint hint', heq, integral_add ((a1.div_const 3).fun_add (b1.div_const 3))
    (s1.const_mul _), integral_add (a1.div_const 3) (b1.div_const 3), integral_div, integral_div,
    integral_const_mul, a2, b2, s2] at h
  linarith

/-- `|⟨p, f⟩|² ≤ 3 ∫ |f|² / |x₀ - x₁|`. -/
theorem pair_overlap (f : H1Fun 2) :
    ‖ovlGs f.ψ‖ ^ 2 ≤ 3 * ∫ x : Pos 2, 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hB : Integrable fun x : Pos 2 => 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 :=
    (ScalarSpace.isWeight_repulsion (0 : Fin 2) 1).integrable f
  have hB0 : 0 ≤ ∫ x : Pos 2, 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  rcases eq_or_lt_of_le (norm_nonneg (ovlGs f.ψ)) with h0 | h0
  · rw [← h0]
    simpa using hB0
  set o := ‖ovlGs f.ψ‖ with ho
  set t : ℝ := o / 3 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨d1, d2⟩ := pair_dist
  have hb : ∀ᵐ x : Pos 2, ‖(pairGs x : ℂ) * f.ψ x‖ ≤ t / 2 * (pairGs x ^ 2 * ‖x 0 - x 1‖)
      + 1 / (2 * t) * (1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2) := by
    filter_upwards [ae_ne h01] with x hx
    have hr : 0 < ‖x 0 - x 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hp : 0 ≤ pairGs x := by
      unfold pairGs hyd
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
    set r := ‖x 0 - x 1‖
    set p := pairGs x
    set g := ‖f.ψ x‖
    have e : t / 2 * (p ^ 2 * r) + 1 / (2 * t) * (1 / r * g ^ 2) - p * g
        = (t * p * r - g) ^ 2 / (2 * t * r) := by
      field_simp
      ring
    have : 0 ≤ (t * p * r - g) ^ 2 / (2 * t * r) := by positivity
    linarith
  have h1 : o ≤ ∫ x : Pos 2, (t / 2 * (pairGs x ^ 2 * ‖x 0 - x 1‖)
      + 1 / (2 * t) * (1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2)) :=
    norm_integral_le_of_norm_le ((d1.const_mul _).add (hB.const_mul _)) hb
  rw [integral_add (d1.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul] at h1
  have h2 : t / 2 * ∫ x : Pos 2, pairGs x ^ 2 * ‖x 0 - x 1‖ ≤ t / 2 * 3 :=
    mul_le_mul_of_nonneg_left d2 (by positivity)
  have h3 : t / 2 * 3 = o / 2 := by rw [ht]; ring
  have h4 : o / 2 ≤ 1 / (2 * t) * ∫ x : Pos 2, 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 := by linarith
  have e : 1 / (2 * t) = 3 / (2 * o) := by
    rw [ht]; field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h4
  nlinarith

/-- A pair of electrons at the origin has energy at least `-2/3`. -/
theorem pair_zero (f : H1Fun 2) :
    -(2 / 3) * f.nSq ≤ sform (labPot (fun _ => {0}) (allPairs 2) 0) f := by
  have h1 := PairGap.pair_gap f
  have h2 := pair_overlap f
  have h3 : ‖ovlGs f.ψ‖ ^ 2 ≤ f.nSq := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (scalarIncl 2 PairGap.pairFun.toS) (f.ψ_memLp.toLp f.ψ)
    rw [PairGap.inner_pairFun, PairGap.norm_pairFun, one_mul] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [norm_toLp_sq] at h'
  have hB : Integrable fun x : Pos 2 => 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 :=
    (ScalarSpace.isWeight_repulsion (0 : Fin 2) 1).integrable f
  have hP : Integrable fun x : Pos 2 => pairPot x * ‖f.ψ x‖ ^ 2 := by
    rw [pairPot_eq_labPot]
    exact integrable_labPot_sq (m := 2) (n := 2) _ _ _ id f
  have hN : Integrable fun x : Pos 2 => ‖f.ψ x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  have h4 : sform (labPot (fun _ => {0}) (allPairs 2) 0) f
      = sform pairPot f - f.nSq + ∫ x : Pos 2, 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 := by
    have hR : allPairs 2 = {(0, 1)} := by decide
    have e : ∀ x : Pos 2, labPot (fun _ => {0}) (allPairs 2) 0 x * ‖f.ψ x‖ ^ 2
        = pairPot x * ‖f.ψ x‖ ^ 2 - ‖f.ψ x‖ ^ 2 + 1 / ‖x 0 - x 1‖ * ‖f.ψ x‖ ^ 2 := fun x => by
      simp only [labPot, hR, pairPot, Fin.sum_univ_two, Finset.sum_singleton, sub_zero]
      ring
    simp only [sform, H1Fun.nSq, e]
    have h5 : Integrable fun x : Pos 2 => pairPot x * ‖f.ψ x‖ ^ 2 - ‖f.ψ x‖ ^ 2 := hP.sub hN
    rw [integral_add h5 hB, integral_sub hP hN]
    ring
  rw [h4]
  linarith

/-- A pair of electrons at the point `c`. -/
theorem pair_at (c : E3) (f : H1Fun 2) :
    -(2 / 3) * f.nSq ≤ sform (labPot (fun _ => {c}) (allPairs 2) 0) f := by
  have h := pair_zero (shift f fun _ => c)
  have e : sform (labPot (fun _ => {0}) (allPairs 2) 0) (shift f fun _ => c)
      = sform (labPot (fun _ => {c}) (allPairs 2) 0) f := by
    rw [← sform_shift (labPot (fun _ => {c}) (allPairs 2) 0) f fun _ => c]
    congr 1
    funext x
    simp only [labPot, Finset.sum_singleton, sub_zero, Pi.add_apply, add_sub_cancel_right,
      add_sub_add_right_eq_sub]
  rwa [e, shift_nSq] at h

/-! ## A pair among many electrons -/

/-- The potential of the electrons `j`, `k` at the point `c`. -/
def pairW (c : E3) (j k : Fin n) (x : Pos n) : ℝ :=
  -(1 / ‖x j - c‖) - 1 / ‖x k - c‖ + 1 / ‖x j - x k‖

/-- A splitting of the electrons with `j`, `k` as the first block. -/
theorem exists_split {j k : Fin n} (hjk : j ≠ k) :
    ∃ (m : ℕ) (e : Fin 2 ⊕ Fin m ≃ Fin n), e (Sum.inl 0) = j ∧ e (Sum.inl 1) = k := by
  classical
  have hinj : Function.Injective ![j, k] := fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  refine ⟨Fintype.card ↥((Set.range ![j, k])ᶜ : Set (Fin n)),
    (Equiv.sumCongr (Equiv.ofInjective _ hinj) (Fintype.equivFin _).symm).trans
      (Equiv.Set.sumCompl (Set.range ![j, k])), ?_, ?_⟩ <;> simp

/-- The pair inequality among many electrons, for test functions. -/
theorem pairW_test {j k : Fin n} (hjk : j ≠ k) (c : E3) {φ : Pos n → ℂ} (hφ : IsTestFunction φ) :
    -(2 / 3) * (∫ x, ‖φ x‖ ^ 2) ≤
      1 / 2 * ((∑ a, ∫ x, ‖partialDeriv φ j a x‖ ^ 2) + ∑ a, ∫ x, ‖partialDeriv φ k a x‖ ^ 2)
        + ∫ x, pairW c j k x * ‖φ x‖ ^ 2 := by
  obtain ⟨m, e, e0, e1⟩ := exists_split hjk
  have hR : allPairs 2 = {(0, 1)} := by decide
  have eV : ∀ x : Pos n, labPot (fun _ => {c}) (allPairs 2) 0 (resL e x) = pairW c j k x :=
    fun x => by
      simp only [labPot, pairW, resL, hR, Fin.sum_univ_two, Finset.sum_singleton, e0, e1]
      ring
  have hV : Integrable fun x => labPot (fun _ => {c}) (allPairs 2) 0 (resL e x) * ‖φ x‖ ^ 2 :=
    integrable_labPot_sq (m := 2) (n := n) _ _ _ (fun i => e (Sum.inl i)) (H1Fun.ofTest φ hφ)
  have h := fiber_test e PairGap.pairFun_nSq (V := labPot (fun _ => {c}) (allPairs 2) 0)
    (e₁ := -(2 / 3)) (g₁ := 0)
    (fun f => by rw [zero_mul, add_zero]; exact pair_at c f) hφ hV
  simp only [eV, Fin.sum_univ_two
    (f := fun i => ∑ a, ∫ x, ‖partialDeriv φ (e (Sum.inl i)) a x‖ ^ 2),
    e0, e1, zero_mul, add_zero] at h
  exact h

/-- The pair inequality for the electrons `j`, `k` of an arbitrary `f ∈ H¹`. -/
theorem pair_fibre {j k : Fin n} (hjk : j ≠ k) (c : E3) (f : H1Fun n) :
    -(2 / 3) * f.nSq ≤ 1 / 2 * (ScalarSpace.kinOf f j + ScalarSpace.kinOf f k)
      + ((∫ x : Pos n, 1 / ‖x j - x k‖ * ‖f.ψ x‖ ^ 2)
        - (∫ x : Pos n, 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2)
        - ∫ x : Pos n, 1 / ‖x k - c‖ * ‖f.ψ x‖ ^ 2) := by
  obtain ⟨F, hF, hn, hk, hw⟩ := approx f
  have wj := ScalarSpace.isWeight_attraction (N := n) j c
  have wk := ScalarSpace.isWeight_attraction (N := n) k c
  have wr := ScalarSpace.isWeight_repulsion (N := n) j k
  refine le_of_tendsto_of_tendsto' (hn.const_mul (-(2 / 3)))
    ((((hk j).add (hk k)).const_mul (1 / 2)).add (((hw _ wr).sub (hw _ wj)).sub (hw _ wk)))
    fun m => ?_
  have h := pairW_test hjk c (hF m).1
  have i1 := wj.integrable (F m)
  have i2 := wk.integrable (F m)
  have i3 := wr.integrable (F m)
  have e : ∫ x, pairW c j k x * ‖(F m).ψ x‖ ^ 2
      = (∫ x : Pos n, 1 / ‖x j - x k‖ * ‖(F m).ψ x‖ ^ 2)
        - (∫ x : Pos n, 1 / ‖x j - c‖ * ‖(F m).ψ x‖ ^ 2)
        - ∫ x : Pos n, 1 / ‖x k - c‖ * ‖(F m).ψ x‖ ^ 2 := by
    have i4 : Integrable fun x : Pos n => 1 / ‖x j - x k‖ * ‖(F m).ψ x‖ ^ 2
        - 1 / ‖x j - c‖ * ‖(F m).ψ x‖ ^ 2 := i3.sub i1
    rw [← integral_sub i3 i1, ← integral_sub i4 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [pairW]
    ring
  rw [e] at h
  simp only [ScalarSpace.kinOf, (hF m).2]
  exact h

/-! ## A cluster -/

/-- `½ ‖∇_j f‖² - ∫ |f|² / |x_j - c|`. -/
def one (f : H1Fun n) (c : E3) (j : Fin n) : ℝ :=
  1 / 2 * ScalarSpace.kinOf f j - ∫ x : Pos n, 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2

/-- `∫ |f|² / |x_j - x_k|`. -/
def rep (f : H1Fun n) (j k : Fin n) : ℝ := ∫ x : Pos n, 1 / ‖x j - x k‖ * ‖f.ψ x‖ ^ 2

/-- The repulsion terms are nonnegative. -/
theorem rep_nonneg (f : H1Fun n) (j k : Fin n) : 0 ≤ rep f j k :=
  integral_nonneg fun x => by positivity

/-- The repulsion terms are symmetric. -/
theorem rep_comm (f : H1Fun n) (j k : Fin n) : rep f j k = rep f k j := by
  simp only [rep, norm_sub_rev]

/-- One electron at a nucleus has energy at least `-1/2`. -/
theorem one_ge (f : H1Fun n) (c : E3) (j : Fin n) : -(1 / 2) * f.nSq ≤ one f c j := by
  have h := (ScalarSpace.attraction_le f j c).2
  have h1 := Real.sq_sqrt (ScalarSpace.nSq_nonneg f)
  have h2 := Real.sq_sqrt (ScalarSpace.kinOf_nonneg f j)
  unfold one
  nlinarith [sq_nonneg (Real.sqrt f.nSq - Real.sqrt (ScalarSpace.kinOf f j))]

/-- Sum over the unordered pairs of `S`, counted as ordered pairs. -/
theorem sum_offDiag_rep (f : H1Fun n) (S : Finset (Fin n)) :
    ∑ p ∈ S.offDiag, rep f p.1 p.2 = 2 * ∑ j ∈ S, ∑ k ∈ S with j < k, rep f j k := by
  have h1 : ∑ p ∈ S.offDiag, rep f p.1 p.2
      = (∑ p ∈ S ×ˢ S with p.1 < p.2, rep f p.1 p.2)
        + ∑ p ∈ S ×ˢ S with p.2 < p.1, rep f p.1 p.2 := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨a, b, c⟩
        rcases lt_or_gt_of_ne c with h | h
        · exact .inl ⟨⟨a, b⟩, h⟩
        · exact .inr ⟨⟨a, b⟩, h⟩
      · rintro (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩)
        · exact ⟨a, b, h.ne⟩
        · exact ⟨a, b, h.ne'⟩
    · exact Finset.disjoint_filter.2 fun p _ h h' => lt_asymm h h'
  have h2 : ∑ p ∈ S ×ˢ S with p.2 < p.1, rep f p.1 p.2
      = ∑ p ∈ S ×ˢ S with p.1 < p.2, rep f p.1 p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
      (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => rep_comm f _ _
    all_goals
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  rw [h1, h2, ← two_mul]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_product]

/-- A cluster of `s ≥ 2` electrons at one nucleus has energy at least `-s/3`. -/
theorem cluster_ge (f : H1Fun n) (c : E3) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    -((S.card : ℝ) / 3) * f.nSq
      ≤ (∑ j ∈ S, one f c j) + ∑ j ∈ S, ∑ k ∈ S with j < k, rep f j k := by
  set s : ℝ := (S.card : ℝ) with hs
  have hs2 : (2 : ℝ) ≤ s := by rw [hs]; exact_mod_cast hS
  have h : ∑ _p ∈ S.offDiag, (-(2 / 3) * f.nSq)
      ≤ ∑ p ∈ S.offDiag, (one f c p.1 + one f c p.2 + rep f p.1 p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have h := pair_fibre (Finset.mem_offDiag.1 hp).2.2 c f
    unfold one rep
    linarith
  have hcard : (S.offDiag.card : ℝ) = s * s - s := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have hone : ∑ p ∈ S.offDiag, one f c p.1 = (s - 1) * ∑ j ∈ S, one f c j := by
    have h1 : ∑ p ∈ S.offDiag, one f c p.1 + ∑ j ∈ S, one f c j
        = ∑ p ∈ S ×ˢ S, one f c p.1 := by
      rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), add_comm,
        Finset.sum_diag]
    have h2 : ∑ p ∈ S ×ˢ S, one f c p.1 = s * ∑ j ∈ S, one f c j := by
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hs]
    linarith
  have hone' : ∑ p ∈ S.offDiag, one f c p.2 = (s - 1) * ∑ j ∈ S, one f c j := by
    rw [← hone]
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    all_goals
      simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_add_distrib, Finset.sum_add_distrib, hone,
    hone', sum_offDiag_rep] at h
  have hR : 0 ≤ ∑ j ∈ S, ∑ k ∈ S with j < k, rep f j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => rep_nonneg f j k
  set A := ∑ j ∈ S, one f c j
  set R := ∑ j ∈ S, ∑ k ∈ S with j < k, rep f j k
  have h1 : (s - 1) * (-(s / 3) * f.nSq) ≤ (s - 1) * A + R := by nlinarith
  have h2 : (s - 1) * A + R ≤ (s - 1) * (A + R) := by nlinarith
  exact le_of_mul_le_mul_left (h1.trans h2) (by linarith)

end Results.Exchange.Loc

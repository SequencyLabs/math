module

public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.Results.Occupation
public import NextOrder.Sphere.Main

/-!
# From a solution of (8.3) with `n` particles to a projection (Lemma 13), and small tools
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## Lemma 13: rounding -/

section Rounding

variable {h ℓ R A₁ : ℝ} {f χ₀ : Pos d → ℝ} {m : ℕ} {ψ : Fin m → Pos d → ℝ} {μ : ℝ}
  {c : Fin m → ℝ} {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}

/-- The choice of the occupation numbers in Lemma 13, applied to a solution of (8.3) with exactly
`n` particles: there are another solution `θ'` and a set `S` of `n` eigenfunctions such that the two
densities differ by at most the density of `m + 1` eigenfunctions of eigenvalue `0`. -/
theorem exists_rounding (hS : Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ) (hh : 0 < h)
    (hf : Continuous f) (hχ : Continuous χ₀) (hψ : Test R ψ) {n : ℕ}
    (hn : ∑' i, θ i = n) :
    ∃ (θ' : ℕ → ℝ) (S Z : Finset ℕ), Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ' ∧ S.card = n ∧
      (∀ i, e i < 0 → i ∈ S) ∧ (∀ i ∈ S, e i ≤ 0) ∧ Z.card ≤ m + 1 ∧ (∀ i ∈ Z, e i = 0) ∧
      ∀ x, |rP h f φ S x - rT h f φ θ' x| ≤ h ^ d * ∑ i ∈ Z, ‖φ i x‖ ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := hS.eig.exists_bound
  set Neg := (Finset.range N).filter fun i => e i < 0 with hNeg
  set K := (Finset.range N).filter fun i => e i = 0 with hK
  have memNeg : ∀ i, i ∈ Neg ↔ e i < 0 := fun i => by
    rw [hNeg, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by by_contra h'; linarith [hN i (not_lt.1 h')], h⟩⟩
  have memK : ∀ i, i ∈ K ↔ e i = 0 := fun i => by
    rw [hK, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by by_contra h'; linarith [hN i (not_lt.1 h')], h⟩⟩
  have hdis : Disjoint Neg K := Finset.disjoint_left.2 fun i h1 h2 => by
    linarith [(memNeg i).1 h1, (memK i).1 h2]
  -- sums over occupied orbitals
  have hsum : ∀ (θ : ℕ → ℝ), Occ e θ → ∀ a : ℕ → ℝ,
      ∑' i, θ i * a i = ∑ i ∈ Neg, a i + ∑ i ∈ K, θ i * a i := fun θ hθ a => by
    rw [tsum_eq_sum (s := Neg ∪ K) fun i hi => ?_, Finset.sum_union hdis]
    · congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hθ.2.1 i ((memNeg i).1 hi), one_mul]
    · rw [Finset.mem_union, not_or, memNeg, memK] at hi
      rw [hθ.2.2 i (lt_of_le_of_ne (not_lt.1 hi.1) (Ne.symm hi.2)), zero_mul]
  have hsum1 : ∀ (θ : ℕ → ℝ), Occ e θ → ∑' i, θ i = Neg.card + ∑ i ∈ K, θ i := fun θ hθ => by
    simpa using hsum θ hθ fun _ => 1
  have hle : Neg.card ≤ n := by
    have h1 := hsum1 θ hS.occ
    rw [hn] at h1
    have h2 : 0 ≤ ∑ i ∈ K, θ i := Finset.sum_nonneg fun i _ => (hS.occ.1 i).1
    exact_mod_cast (by linarith : (Neg.card : ℝ) ≤ n)
  -- the linear forms
  let L : (K → ℝ) →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun y j => ∑ i : K, y i * ∫ x in BR d R, ψ j x * ‖φ i x‖ ^ 2
      map_add' := fun y z => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t y => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨θ₁, T, t1, t2, t3, t4, t5, t6⟩ := exists_round (fun i : K => θ i) (fun i => hS.occ.1 i) L
    (n - Neg.card) (by
      rw [Finset.sum_coe_sort K θ, Nat.cast_sub hle]
      have h1 := hsum1 θ hS.occ
      rw [hn] at h1; linarith)
  let θ' : ℕ → ℝ := fun i => if hi : i ∈ K then θ₁ ⟨i, hi⟩ else θ i
  have hθK : ∀ i : K, θ' i = θ₁ i := fun i => by simp [θ']
  have hocc : Occ e θ' := by
    refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h1 : i ∈ K
      · rw [show θ' i = θ₁ ⟨i, h1⟩ by simp [θ', h1]]; exact t1 _
      · rw [show θ' i = θ i by simp [θ', h1]]; exact hS.occ.1 i
    · have h1 : i ∉ K := fun h => by linarith [(memK i).1 h]
      rw [show θ' i = θ i by simp [θ', h1]]; exact hS.occ.2.1 i hi
    · have h1 : i ∉ K := fun h => by linarith [(memK i).1 h]
      rw [show θ' i = θ i by simp [θ', h1]]; exact hS.occ.2.2 i hi
  have hsumK : ∀ a : ℕ → ℝ, ∑ i ∈ K, θ' i * a i = ∑ i : K, θ₁ i * a i := fun a => by
    rw [← Finset.sum_coe_sort K]
    exact Finset.sum_congr rfl fun i _ => by rw [hθK]
  have hsumK' : ∀ a : ℕ → ℝ, ∑ i ∈ K, θ i * a i = ∑ i : K, θ i * a i := fun a =>
    (Finset.sum_coe_sort K fun i => θ i * a i).symm
  have hψc : ∀ j, Continuous (ψ j) := fun j => (hψ.1 j).continuous
  have hsq := hS.eig.cont_sq
  -- the new solution
  have hsol : Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ' := by
    refine ⟨⟨hS.smooth, hS.per, hS.eq, hS.eig, hocc⟩, hS.norm, fun j => ?_⟩
    rw [← hS.stat j, ← sub_eq_zero, ← integral_sub]
    · have h1 : ∀ x, ψ j x * (rT h f φ θ' x / h - μ * χ₀ x) -
          ψ j x * (rT h f φ θ x / h - μ * χ₀ x) =
          h ^ d / h * ∑ i : K, (θ₁ i - θ i) * (ψ j x * ‖φ i x‖ ^ 2) := fun x => by
        have h2 : ∑ i : K, (θ₁ i - θ i) * (ψ j x * ‖φ i x‖ ^ 2) =
            ψ j x * (∑ i : K, θ₁ i * ‖φ i x‖ ^ 2 - ∑ i : K, θ i * ‖φ i x‖ ^ 2) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2, rT, rT, hsum θ' hocc, hsum θ hS.occ, hsumK fun i => ‖φ i x‖ ^ 2,
          hsumK' fun i => ‖φ i x‖ ^ 2]
        field_simp; ring
      simp_rw [h1]
      have hi : ∀ i : K, Integrable (fun x => (θ₁ i - θ i) * (ψ j x * ‖φ i x‖ ^ 2))
          (volume.restrict (BR d R)) := fun i => intB (((hψc j).mul (hsq i)).const_mul _)
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
      have h3 := congrFun t2 j
      have h4 : ∑ i : K, (θ₁ i - θ i) * ∫ x in BR d R, ψ j x * ‖φ i x‖ ^ 2 = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, sub_eq_zero]; exact h3
      simp_rw [integral_const_mul]
      rw [h4, mul_zero]
    · exact intB ((hψc j).mul (((cont_rT hS.eig hocc hf).div_const h).sub (hχ.const_mul μ)))
    · exact intB ((hψc j).mul (((cont_rT hS.eig hS.occ hf).div_const h).sub (hχ.const_mul μ)))
  let S : Finset ℕ := Neg ∪ T.map (Function.Embedding.subtype _)
  have hTK : ∀ i ∈ T.map (Function.Embedding.subtype (· ∈ K)), i ∈ K := fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.2
  have hdis' : Disjoint Neg (T.map (Function.Embedding.subtype (· ∈ K))) :=
    Finset.disjoint_left.2 fun i h1 h2 => Finset.disjoint_left.1 hdis h1 (hTK i h2)
  refine ⟨θ', S, (frac θ₁).map (Function.Embedding.subtype _), hsol, ?_, fun i hi =>
    Finset.mem_union_left _ ((memNeg i).2 hi), fun i hi => ?_, by rwa [Finset.card_map], ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis', Finset.card_map, t5]; omega
  · rcases Finset.mem_union.1 hi with h1 | h1
    · exact ((memNeg i).1 h1).le
    · exact ((memK i).1 (hTK i h1)).le
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact (memK _).1 j.2
  · intro x
    have h1 : rP h f φ S x - rT h f φ θ' x =
        h ^ d * ∑ i : K, ((if i ∈ T then 1 else 0) - θ₁ i) * ‖φ i x‖ ^ 2 := by
      rw [rP, rT, hsum θ' hocc, hsumK fun i => ‖φ i x‖ ^ 2, Finset.sum_union hdis', Finset.sum_map]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have h2 : ∑ i : K, (if i ∈ T then (1 : ℝ) else 0) * ‖φ i x‖ ^ 2 = ∑ i ∈ T, ‖φ i x‖ ^ 2 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h2]
      simp only [Function.Embedding.subtype_apply]
      ring
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < h ^ d), Finset.sum_map]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ (frac θ₁)) fun i _ hi => ?_]
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖φ i x‖ ^ 2)]
      refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ (1 : ℝ)) (by positivity)).trans_eq (one_mul _)
      have := t1 i
      rw [abs_le]
      split_ifs <;> constructor <;> linarith [this.1, this.2]
    · rw [mem_frac, not_and_or, not_lt, not_lt] at hi
      have h3 := t1 i
      rcases hi with h4 | h4
      · have h5 : θ₁ i = 0 := le_antisymm h4 h3.1
        rw [ite_eq_right ((t6 i).2 h5), h5]; simp
      · have h5 : θ₁ i = 1 := le_antisymm h3.2 h4
        rw [ite_eq_left ((t6 i).1 h5), h5]; simp

end Rounding

/-! ## Assembly of Section 8 -/

theorem nz_pos (hd : 1 ≤ d) {f : Pos d → ℝ} (hf : ∀ x, 0 < f x) (x : Pos d) : 0 < nz d f x := by
  have h1 : 0 < L0 d := Sphere.L0_pos d
  have := hf x
  unfold nz; positivity

theorem nz_cont {f : Pos d → ℝ} (hf : ∀ x, 0 < f x) (hc : Continuous f) :
    Continuous (nz d f) := by
  have h1 : 0 < L0 d := Sphere.L0_pos d
  refine continuous_const.mul ((((hc.div_const _).rpow_const fun x => .inl ?_)).rpow_const
    fun x => .inl ?_)
  · have := hf x; positivity
  · have := hf x; positivity

theorem nz_bounds (hd : 1 ≤ d) {f : Pos d → ℝ} (hf : ∀ x, 0 < f x) (hc : Continuous f) {R : ℝ}
    (hR : 0 < R) : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ x ∈ BR d R, c₁ ≤ (nz d f x)⁻¹ ∧
      (nz d f x)⁻¹ ≤ C₁ := by
  have h1 : Continuous fun x => (nz d f x)⁻¹ :=
    (nz_cont hf hc).inv₀ fun x => (nz_pos hd hf x).ne'
  have h0 : (Metric.closedBall (0 : Pos d) R).Nonempty := ⟨0, by simp [hR.le]⟩
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn h0 h1.continuousOn
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMaxOn h0 h1.continuousOn
  exact ⟨_, _, inv_pos.2 (nz_pos hd hf y), inv_pos.2 (nz_pos hd hf z), fun x hx =>
    ⟨hy (Metric.ball_subset_closedBall hx), hz (Metric.ball_subset_closedBall hx)⟩⟩

/-- Cauchy-Schwarz on `B_R`. -/
theorem abs_integral_le {R : ℝ} {F : Pos d → ℝ} (hF : Continuous F) {q : ℝ} (hq : 0 ≤ q)
    (h : ∫ x in BR d R, F x ^ 2 ≤ q ^ 2) : |∫ x in BR d R, F x| ≤ √(volume.real (BR d R)) * q := by
  set v := volume.real (BR d R) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  set I := ∫ x in BR d R, F x with hI
  have i1 : IntegrableOn F (BR d R) := intB hF
  have i2 : IntegrableOn (fun x => F x ^ 2) (BR d R) := intB (hF.pow 2)
  -- `0 ≤ ∫ (v F - I)²`
  have h1 : 0 ≤ ∫ x in BR d R, (v * F x - I) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : ∫ x in BR d R, (v * F x - I) ^ 2 = v ^ 2 * (∫ x in BR d R, F x ^ 2) - v * I ^ 2 := by
    have e : ∀ x, (v * F x - I) ^ 2 = v ^ 2 * F x ^ 2 - 2 * v * I * F x + I ^ 2 := fun x => by ring
    simp_rw [e]
    have j1 : IntegrableOn (fun x => v ^ 2 * F x ^ 2 - 2 * v * I * F x) (BR d R) :=
      intB (by fun_prop)
    have j2 : IntegrableOn (fun x => v ^ 2 * F x ^ 2) (BR d R) := intB (by fun_prop)
    have j3 : IntegrableOn (fun x => 2 * v * I * F x) (BR d R) := intB (by fun_prop)
    rw [integral_add j1 (integrable_const _), integral_sub j2 j3, integral_const_mul,
      integral_const_mul, integral_const, ← hI]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul]
    rw [← hv]; ring
  rw [h2] at h1
  have h3 : I ^ 2 ≤ v * q ^ 2 := by
    rcases hv0.eq_or_lt with h0 | h0
    · have : I = 0 := by
        rw [hI]
        refine setIntegral_measure_zero _ ?_
        rw [hv, eq_comm, measureReal_eq_zero_iff measure_ball_lt_top.ne] at h0
        exact h0
      rw [this]; nlinarith [sq_nonneg q]
    · have : v * I ^ 2 ≤ v * (v * q ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg v)]
      exact le_of_mul_le_mul_left this h0
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt hv0]

/-- The coefficients in an orthonormal system. -/
theorem abs_coeff_le {R A₁ : ℝ} {m : ℕ} {ψ : Fin m → Pos d → ℝ} (hψ : Test R ψ)
    (hon : ∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) (hA : 0 ≤ A₁)
    {c : Fin m → ℝ} {V' : Pos d → ℝ} (hV : Continuous V')
    (h1 : ∀ x ∈ BR d R, V' x = ∑ i, c i * ψ i x)
    (h2 : ∫ x in BR d R, V' x ^ 2 ≤ A₁ ^ 2) (i : Fin m) : |c i| ≤ A₁ := by
  have hc : ∀ j, Continuous (ψ j) := fun j => (hψ.1 j).continuous
  have e1 : ∫ x in BR d R, V' x * ψ i x = c i := by
    have e2 : ∫ x in BR d R, V' x * ψ i x = ∫ x in BR d R, ∑ j, c j * (ψ j x * ψ i x) :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by
        simp only [h1 x hx, Finset.sum_mul, mul_assoc]
    have hi : ∀ j, Integrable (fun x => c j * (ψ j x * ψ i x)) (volume.restrict (BR d R)) :=
      fun j => intB (((hc j).mul (hc i)).const_mul _)
    rw [e2, integral_finsetSum _ fun j _ => hi j]
    simp_rw [integral_const_mul, hon]
    simp
  have h3 : 0 ≤ ∫ x in BR d R, (V' x - c i * ψ i x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have i1 : IntegrableOn (fun x => V' x ^ 2) (BR d R) := intB (hV.pow 2)
  have i2 : IntegrableOn (fun x => V' x * ψ i x) (BR d R) := intB (hV.mul (hc i))
  have i3 : IntegrableOn (fun x => ψ i x * ψ i x) (BR d R) := intB ((hc i).mul (hc i))
  have e3 : ∫ x in BR d R, (V' x - c i * ψ i x) ^ 2 = (∫ x in BR d R, V' x ^ 2) - c i ^ 2 := by
    have e : ∀ x, (V' x - c i * ψ i x) ^ 2 =
        V' x ^ 2 - 2 * c i * (V' x * ψ i x) + c i ^ 2 * (ψ i x * ψ i x) := fun x => by ring
    simp_rw [e]
    have hci := hc i
    have j1 : IntegrableOn (fun x => V' x ^ 2 - 2 * c i * (V' x * ψ i x)) (BR d R) :=
      intB (by fun_prop)
    have j2 : IntegrableOn (fun x => 2 * c i * (V' x * ψ i x)) (BR d R) := intB (by fun_prop)
    have j3 : IntegrableOn (fun x => c i ^ 2 * (ψ i x * ψ i x)) (BR d R) := intB (by fun_prop)
    rw [integral_add j1 j3, integral_sub i1 j2, integral_const_mul, integral_const_mul, e1, hon i i]
    simp; ring
  rw [e3] at h3
  exact abs_le_of_sq_le_sq (by linarith) hA

end NextOrder.OneTheorem.Upper

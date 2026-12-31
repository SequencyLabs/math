import Results.Wall.Defs

/-! Package A19: two facts on matrices, and the numbers of Lemma 15.1. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- `|tr C|² ≤ rank C · ‖C‖²_HS`. -/
theorem trace_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) :
    ‖C.trace‖ ^ 2 ≤ C.rank * ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  set L := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm with hL
  set c : ι → EuclideanSpace ℂ ι := fun i => L (C.col i) with hc
  set R := Submodule.span ℂ (Set.range c) with hR
  have hrank : Module.finrank ℂ R = C.rank := by
    have h : R = (Submodule.span ℂ (Set.range C.col)).map L.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h, LinearEquiv.finrank_map_eq, C.finrank_span_range_col]
  set e := stdOrthonormalBasis ℂ R with he
  have hmem : ∀ i, c i ∈ R := fun i => Submodule.subset_span ⟨i, rfl⟩
  set a : ι → Fin (Module.finrank ℂ R) → ℂ := fun i k => inner ℂ (e k) ⟨c i, hmem i⟩ with ha
  set b : ι → Fin (Module.finrank ℂ R) → ℂ :=
    fun i k => (e k : EuclideanSpace ℂ ι) i with hb
  have hdiag : ∀ i, C i i = ∑ k, a i k * b i k := by
    intro i
    have h := congrArg (fun v : R => (v : EuclideanSpace ℂ ι) i)
      (e.sum_repr' ⟨c i, hmem i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hA : ∑ i, ∑ k, ‖a i k‖ ^ 2 = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
    have h1 : ∀ i, ∑ k, ‖a i k‖ ^ 2 = ∑ j, ‖C j i‖ ^ 2 := by
      intro i
      rw [ha]
      simp only
      rw [e.sum_sq_norm_inner_right, ← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
      rfl
    simp only [h1]
    exact Finset.sum_comm
  have hB : ∑ i, ∑ k, ‖b i k‖ ^ 2 = (C.rank : ℝ) := by
    have h1 : ∀ k, ∑ i, ‖b i k‖ ^ 2 = 1 := by
      intro k
      have h2 : ‖(e k : EuclideanSpace ℂ ι)‖ = 1 := by
        rw [Submodule.norm_coe]
        exact e.orthonormal.1 k
      rw [hb]
      simp only
      rw [← EuclideanSpace.norm_sq_eq, h2, one_pow]
    rw [Finset.sum_comm]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrank, nsmul_one]
  have htr : ‖C.trace‖ ≤ ∑ p : ι × Fin (Module.finrank ℂ R), ‖a p.1 p.2‖ * ‖b p.1 p.2‖ := by
    have h : C.trace = ∑ p : ι × Fin (Module.finrank ℂ R), a p.1 p.2 * b p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => hdiag i
    rw [h]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : ι × Fin (Module.finrank ℂ R) => ‖a p.1 p.2‖) (fun p => ‖b p.1 p.2‖)
  rw [Fintype.sum_prod_type (f := fun p : ι × Fin (Module.finrank ℂ R) => ‖a p.1 p.2‖ ^ 2),
    Fintype.sum_prod_type (f := fun p : ι × Fin (Module.finrank ℂ R) => ‖b p.1 p.2‖ ^ 2),
    hA, hB] at hCS
  rw [mul_comm (C.rank : ℝ)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hCS

/-- Minors of a `2q`-rowed matrix, as a matrix in the choice of the first and the last `q` rows,
have rank at most `4^q`. -/
theorem rank_minor_le {q : ℕ} (a b : Fin q → Fin 8 → Fin (q + q) → ℂ) :
    (Matrix.of fun i l : Fin q → Fin 8 =>
      (Matrix.of (Fin.append (fun j => a j (i j)) (fun j => b j (l j)))).det).rank ≤ 4 ^ q := by
  -- the determinant of the rows, as a linear functional on the exterior algebra
  let f : ∀ n, (Fin (q + q) → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ := fun n =>
    if h : q + q = n then
      (Matrix.detRowAlternating (R := ℂ) (n := Fin (q + q))).domDomCongr (finCongr h)
    else 0
  let φ := ExteriorAlgebra.liftAlternating (R := ℂ) (M := Fin (q + q) → ℂ) (N := ℂ) f
  have hφ : ∀ v : Fin (q + q) → Fin (q + q) → ℂ,
      φ (ExteriorAlgebra.ιMulti ℂ (q + q) v) = (Matrix.of v).det := by
    intro v
    simp only [φ, ExteriorAlgebra.liftAlternating_apply_ιMulti, f, dite_eq_left]
    rfl
  have hmul : ∀ u v : Fin q → Fin (q + q) → ℂ,
      ExteriorAlgebra.ιMulti ℂ (q + q) (Fin.append u v)
        = ExteriorAlgebra.ιMulti ℂ q u * ExteriorAlgebra.ιMulti ℂ q v := by
    intro u v
    have h : (fun i => ExteriorAlgebra.ι ℂ (Fin.append u v i))
        = Fin.append (fun i => ExteriorAlgebra.ι ℂ (u i))
          (fun i => ExteriorAlgebra.ι ℂ (v i)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
    simp only [ExteriorAlgebra.ιMulti_apply, h, List.ofFn_fin_append, List.prod_append]
  set β := Module.finBasis ℂ (⋀[ℂ]^q (Fin (q + q) → ℂ)) with hβ
  set x : (Fin q → Fin 8) → ⋀[ℂ]^q (Fin (q + q) → ℂ) :=
    fun i => exteriorPower.ιMulti ℂ q (fun j => a j (i j)) with hx
  let P : Matrix (Fin q → Fin 8) (Fin (Module.finrank ℂ (⋀[ℂ]^q (Fin (q + q) → ℂ)))) ℂ :=
    Matrix.of fun i k => β.repr (x i) k
  let Q : Matrix (Fin (Module.finrank ℂ (⋀[ℂ]^q (Fin (q + q) → ℂ)))) (Fin q → Fin 8) ℂ :=
    Matrix.of fun k l => φ ((β k : ExteriorAlgebra ℂ (Fin (q + q) → ℂ))
      * ExteriorAlgebra.ιMulti ℂ q (fun j => b j (l j)))
  have hPQ : (Matrix.of fun i l : Fin q → Fin 8 =>
      (Matrix.of (Fin.append (fun j => a j (i j)) (fun j => b j (l j)))).det) = P * Q := by
    ext i l
    have h1 : ExteriorAlgebra.ιMulti ℂ q (fun j => a j (i j))
        = ∑ k, β.repr (x i) k • (β k : ExteriorAlgebra ℂ (Fin (q + q) → ℂ)) := by
      have h := congrArg (Submodule.subtype (⋀[ℂ]^q (Fin (q + q) → ℂ))) (β.sum_repr (x i))
      rw [map_sum] at h
      simp only [map_smul, Submodule.subtype_apply] at h
      exact (h.trans (exteriorPower.ιMulti_apply_coe ..)).symm
    rw [Matrix.of_apply, ← hφ, hmul, h1, Finset.sum_mul, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rfl
  rw [hPQ]
  refine (Matrix.rank_mul_le_left P Q).trans ((Matrix.rank_le_card_width P).trans ?_)
  rw [Fintype.card_fin, exteriorPower.finrank_eq, Module.finrank_fin_fun]
  calc (q + q).choose q ≤ 2 ^ (q + q) := Nat.choose_le_two_pow _ _
    _ = 4 ^ q := by rw [pow_add, ← mul_pow]; norm_num

/-- The number `ℛ = (r+1)(9ex/r)^{4r}` of (15.1). -/
def rk (r : ℕ) (x : ℝ) : ℝ := ((r : ℝ) + 1) * (9 * Real.exp 1 * x / r) ^ (4 * r)

/-- `binom(n,k) y^k ≤ e^{ny}` for `y ≥ 0`. -/
private theorem choose_mul_pow_le_exp (n k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (n.choose k : ℝ) * y ^ k ≤ Real.exp (n * y) := by
  have h1 : (n.choose k : ℝ) * y ^ k ≤ (y + 1) ^ n := by
    rcases le_or_gt k n with hk | hk
    · rw [add_pow]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun m => y ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
        (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
      rw [one_pow, mul_one, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
      positivity
  refine h1.trans ?_
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp y) n

/-- One term of the count of (15.1). -/
private theorem term_le {q r l : ℕ} {x : ℝ} (hr : 1 ≤ r) (hq : (q : ℝ) ≤ x) (hx : (r : ℝ) ≤ x)
    (hlr : l ≤ r) (hlq : l ≤ 2 * q) :
    (((16 * q).choose l * (2 * q + r).choose (2 * q - l) : ℕ) : ℝ)
      ≤ (9 * Real.exp 1 * x / r) ^ (4 * r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < x := hr0.trans_le hx
  set y : ℝ := r / (5 * x) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one (by positivity)]
    linarith
  have hsymm : (2 * q + r).choose (2 * q - l) = (2 * q + r).choose (r + l) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h1 := choose_mul_pow_le_exp (16 * q) l hy0.le
  have h2 := choose_mul_pow_le_exp (2 * q + r) (r + l) hy0.le
  have h12 := mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
  rw [← Real.exp_add] at h12
  have hexp : ((16 * q : ℕ) : ℝ) * y + ((2 * q + r : ℕ) : ℝ) * y ≤ (4 * r : ℕ) := by
    have h3 : ((16 * q : ℕ) : ℝ) * y + ((2 * q + r : ℕ) : ℝ) * y
        = (18 * (q : ℝ) + r) * y := by push_cast; ring
    have h4 : (18 * (q : ℝ) + r) * y ≤ (19 * x) * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy0.le
    have h5 : (19 * x) * y = 19 / 5 * r := by
      rw [hy]; field_simp
    rw [h3]
    push_cast
    linarith
  have h6 : (((16 * q).choose l * (2 * q + r).choose (2 * q - l) : ℕ) : ℝ) * y ^ (3 * r)
      ≤ Real.exp 1 ^ (4 * r) := by
    rw [← Real.exp_natCast_mul, mul_one]
    refine le_trans ?_ (Real.exp_le_exp.2 hexp)
    refine le_trans ?_ h12
    rw [hsymm, Nat.cast_mul]
    have h7 : y ^ (3 * r) ≤ y ^ l * y ^ (r + l) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hy0.le hy1 (by omega)
    refine le_trans (mul_le_mul_of_nonneg_left h7 (by positivity)) (le_of_eq ?_)
    ring
  rw [← le_div_iff₀ (by positivity)] at h6
  refine h6.trans ?_
  have h8 : 9 * Real.exp 1 * x / r = Real.exp 1 * (9 * x / r) := by ring
  rw [h8, mul_pow, div_eq_mul_inv, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h9 : y⁻¹ = 5 * x / r := by rw [hy, inv_div]
  rw [h9]
  have h10 : 5 * x / r ≤ 9 * x / r := by gcongr; norm_num
  have h11 : 1 ≤ 9 * x / r := by
    rw [le_div_iff₀ hr0]; linarith
  exact (pow_le_pow_left₀ (by positivity) h10 _).trans (pow_le_pow_right₀ h11 (by omega))

/-- The count of the determinants in the proof of Lemma 15.1. -/
theorem count_le {q r : ℕ} {x : ℝ} (hr : 1 ≤ r) (hq : (q : ℝ) ≤ x) (hx : (r : ℝ) ≤ x) :
    ((∑ l ∈ Finset.range (min r (2 * q) + 1),
      (16 * q).choose l * (2 * q + r).choose (2 * q - l) : ℕ) : ℝ) ≤ rk r x := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < x := hr0.trans_le hx
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ ((9 * Real.exp 1 * x / r) ^ (4 * r))
    fun l hl => ?_).trans ?_
  · rw [Finset.mem_range] at hl
    exact term_le hr hq hx (by omega) (by omega)
  · rw [Finset.card_range, nsmul_eq_mul, rk]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.succ_le_succ (min_le_left r (2 * q))

/-- `ℛ ≥ 1`. -/
theorem one_le_rk {r : ℕ} {x : ℝ} (hr : 1 ≤ r) (hx : (r : ℝ) ≤ x) : 1 ≤ rk r x := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : 1 ≤ 9 * Real.exp 1 * x / r := by
    rw [le_div_iff₀ hr0, one_mul]
    have h2 : (1 : ℝ) ≤ 9 * Real.exp 1 := by
      have := Real.one_le_exp (zero_le_one' ℝ)
      linarith
    exact hx.trans (le_mul_of_one_le_left (hr0.le.trans hx) h2)
  have h3 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  exact one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ h1)

/-- For small `c` the number of functions is `e^{εN}`. -/
theorem exists_small {C₀ ε : ℝ} (hC : 1 ≤ C₀) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N →
    ∃ r : ℕ, 1 ≤ r ∧ c * N ≤ r ∧ (r : ℝ) ≤ C₀ * N ∧
      Real.exp (c * N) * rk r (C₀ * N) ≤ Real.exp (ε * N) := by
  set B : ℝ := 9 * Real.exp 1 * C₀ with hB
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC
  have hB1 : 1 ≤ B := by
    have h1 := Real.one_le_exp (zero_le_one' ℝ)
    have h2 : 1 * 1 ≤ Real.exp 1 * C₀ := mul_le_mul h1 hC zero_le_one (Real.exp_nonneg _)
    rw [hB, mul_assoc]
    linarith
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have hg : Continuous fun c : ℝ => c * (3 + 8 * Real.log B) - 8 * (c * Real.log c) :=
    (continuous_id.mul continuous_const).sub (continuous_const.mul Real.continuous_mul_log)
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), c * (3 + 8 * Real.log B) - 8 * (c * Real.log c) < ε :=
    hg.continuousAt.eventually_lt_const (by simpa using hε)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  set c := min (δ / 2) 1 with hc
  have hc0 : 0 < c := lt_min (by linarith) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : c < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : c * (3 + 8 * Real.log B) - 8 * (c * Real.log c) < ε := by
    refine hδ' ?_
    rw [Real.dist_0_eq_abs, abs_of_pos hc0]
    exact hcδ
  refine ⟨c, hc0, ⌈1 / c⌉₊, fun N hN => ?_⟩
  have hcN : 1 ≤ c * N := by
    have h : 1 / c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hc0] at h
    linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hcN
    linarith
  set r := ⌈c * N⌉₊ with hr
  have hrlo : c * N ≤ r := Nat.le_ceil _
  have hrhi : (r : ℝ) ≤ 2 * (c * N) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ c * (N : ℝ) by positivity)
    rw [← hr] at h
    linarith
  have hrN : r ≤ N := by
    rw [hr, Nat.ceil_le]
    exact mul_le_of_le_one_left hN0.le hc1
  have hr1 : 1 ≤ r := by exact_mod_cast hcN.trans hrlo
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrC : (r : ℝ) ≤ C₀ * N :=
    (show (r : ℝ) ≤ N by exact_mod_cast hrN).trans (le_mul_of_one_le_left hN0.le hC)
  refine ⟨r, hr1, hrlo, hrC, ?_⟩
  have hbase : 9 * Real.exp 1 * (C₀ * N) / r ≤ B / c := by
    rw [div_le_div_iff₀ hr0 hc0]
    have h := mul_le_mul_of_nonneg_left hrlo hB0.le
    refine le_trans (le_of_eq ?_) h
    rw [hB]; ring
  have hlog0 : 0 ≤ Real.log (B / c) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hc0, one_mul]
    exact hc1.trans hB1
  have hrk : rk r (C₀ * N) ≤ Real.exp (r + (4 * r : ℕ) * Real.log (B / c)) := by
    rw [rk, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (div_pos hB0 hc0)]
    exact mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ (by positivity) hbase _)
      (by positivity) (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_left hrk (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ((4 * r : ℕ) : ℝ) * Real.log (B / c) ≤ 8 * (c * N) * Real.log (B / c) := by
    refine mul_le_mul_of_nonneg_right ?_ hlog0
    push_cast
    linarith
  have h2 : Real.log (B / c) = Real.log B - Real.log c := Real.log_div hB0.ne' hc0.ne'
  have h3 := mul_le_mul_of_nonneg_right hsmall.le hN0.le
  rw [h2] at h1 ⊢
  nlinarith [h1, h3, hrhi]

end Results.Wall

module

public import NextOrder.OneTheorem.Cell.EigTools

/-!
# Eigenbases on the torus: counting

Node N3 of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 2, A3.

`A3.card_le`: if the number of eigenfunctions with eigenvalue `≤ E` were greater than the number of
plane waves with kinetic energy `≤ E + sup u`, then there would be a combination `w ≠ 0` of these
eigenfunctions that is orthogonal to these plane waves (linear algebra).  Its form is at most
`E‖w‖²`, and by Parseval's identity it is greater than `(E + sup u)‖w‖² - sup u ‖w‖²`.

`eig_weight`: the sum of `(1+|e_i|)^{-(d+1)}`, by summation over the shells `m ≤ |e_i| < m+1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace A3

/-- Every point has a representative in the cell. -/
theorem exists_mem_cell (hℓ : 0 < ℓ) (x : Pos d) : ∃ a : Fin d → ℤ,
    x + latticeVec ℓ a ∈ tcell d ℓ := by
  obtain ⟨a, ha, -⟩ := (isTiling_statementCell (d := d) hℓ).existsUnique x
  exact ⟨a, ha⟩

/-- A continuous periodic function is bounded. -/
theorem exists_norm_le {E : Type*} [SeminormedAddCommGroup E] (hℓ : 0 < ℓ) {f : Pos d → E}
    (hf : Continuous f) (hp : Geom.Invariant f (.periodic ℓ)) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_tcell d ℓ).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨a, ha⟩ := exists_mem_cell hℓ x
  rw [← hp a x]
  exact hC _ (subset_closure ha)

/-- The Dirichlet integral as a sum over plane waves. -/
theorem hasSum_dirichlet (hℓ : 0 < ℓ) {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w)
    (hwp : Geom.Invariant w (.periodic ℓ)) : HasSum (fun n => nsq ℓ n * ‖fco ℓ w n‖ ^ 2)
      ((ℓ ^ d)⁻¹ * ∫ x in tcell d ℓ, ∑ a, ‖fderiv ℝ w x (eb a)‖ ^ 2) := by
  have h1 := fco_hasSum hℓ (memC hw.continuous ℓ) (memC (continuous_lapl hw) ℓ)
  rw [(integral_lapl_mul hℓ hw hw hwp hwp).2] at h1
  rw [← Complex.hasSum_ofReal]
  convert h1.neg using 1
  · funext n
    rw [fco_lapl hℓ hw hwp, mul_left_comm, conj_mul_self]
    push_cast; ring
  · simp only [conj_mul_self, ← ofReal_sum, integral_complex_ofReal]
    push_cast; ring

/-- **Counting by linear algebra.** -/
theorem card_le (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {M E : ℝ} (hM : ∀ x, u x ≤ M) (I : Finset ℕ)
    (hI : ∀ i ∈ I, e i ≤ E) (P : Finset (Fin d → ℤ)) (hP : ∀ n ∉ P, E + M < k ^ 2 * nsq ℓ n) :
    I.card ≤ P.card := by
  by_contra hlt
  rw [not_le] at hlt
  have hli : ∀ i n, IntegrableOn (fun x => conj (pw ℓ n x) * φ i x) (tcell d ℓ) := fun i n =>
    intC ((continuous_conj.comp (by unfold pw; fun_prop)).mul (hE.smooth i).continuous) ℓ
  let L : (I → ℂ) →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun c p => ∑ i, c i * fco ℓ (φ i) p
      map_add' := fun c c' => by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c c' => by funext p; simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simpa using hlt))
  set w : Pos d → ℂ := fun x => ∑ i : I, c i * φ i x with hwd
  have hw : ContDiff ℝ 2 w := ContDiff.sum fun i _ =>
    contDiff_const.mul ((hE.smooth i).of_le (by simp))
  have hwp : Geom.Invariant w (.periodic ℓ) := fun a x => by simp only [hwd, hE.per _ a x]
  have hF : ∀ n, fco ℓ w n = ∑ i : I, c i * fco ℓ (φ i) n := fun n => by
    simp only [fco, hwd, Finset.mul_sum, mul_left_comm _ (c _)]
    rw [integral_finsetSum (f := fun (i : I) x => c i * (conj (pw ℓ n x) * φ i x)) _
      fun i _ => (hli i n).const_mul _]
    simp only [integral_const_mul, Finset.mul_sum, mul_left_comm _ (c _)]
  have hF0 : ∀ n ∈ P, fco ℓ w n = 0 := fun n hn => by
    rw [hF]; exact congrFun (LinearMap.mem_ker.1 hc) ⟨n, hn⟩
  have hec : ∀ j, ec ℓ φ w j = ∑ i : I, c i * if j = i then 1 else 0 := fun j => by
    simp only [ec, hwd, Finset.mul_sum, mul_left_comm _ (c _)]
    rw [integral_finsetSum (f := fun (i : I) x => c i * (conj (φ j x) * φ i x)) _ fun i _ =>
      (A3.integrable_ec hE (memC (hE.smooth i).continuous ℓ) j).const_mul _]
    simp only [integral_const_mul, hE.orth]
  have hecI : ∀ i : I, ec ℓ φ w i = c i := fun i => by
    rw [hec, Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)]
    · simp
    · rw [ite_eq_right fun h => hb (Subtype.ext h.symm), mul_zero]
  have hecN : ∀ j ∉ I, ec ℓ φ w j = 0 := fun j hj => by
    rw [hec]
    exact Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right fun h => hj (by rw [h]; exact i.2), mul_zero]
  -- the two expansions of the norm and of the form
  have hm := memC hw.continuous ℓ
  have n1 := hE.complete w hm
  have n2 := fco_hasSum_sq hℓ hm
  have f1 := hE.hasSum_form hℓ hu hup hw hwp
  have f2 := hasSum_dirichlet hℓ hw hwp
  have c4 := hw.continuous
  have c6 := hu.continuous
  have c7 : ∀ a, Continuous fun x => fderiv ℝ w x (eb a) := fun a =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ), integral_const_mul] at f1
  set N := ∫ x in tcell d ℓ, ‖w x‖ ^ 2
  set D := ∫ x in tcell d ℓ, ∑ a, ‖fderiv ℝ w x (eb a)‖ ^ 2
  have g1 : k ^ 2 * D - ∫ x in tcell d ℓ, u x * ‖w x‖ ^ 2 ≤ E * N := by
    refine hasSum_le (fun i => ?_) f1 (n1.mul_left E)
    by_cases hi : i ∈ I
    · exact mul_le_mul_of_nonneg_right (hI i hi) (sq_nonneg _)
    · have := hecN i hi
      rw [ec] at this
      simp [ec, this]
  have g2 : ∫ x in tcell d ℓ, u x * ‖w x‖ ^ 2 ≤ M * N := by
    rw [← integral_const_mul]
    exact integral_mono (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ) fun x =>
      mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)
  have hℓd : 0 < (ℓ ^ d)⁻¹ := by positivity
  have g3 := (f2.mul_left (k ^ 2)).sub (n2.mul_left (E + M))
  have g4 : ∀ n, 0 ≤ k ^ 2 * (nsq ℓ n * ‖fco ℓ w n‖ ^ 2) - (E + M) * ‖fco ℓ w n‖ ^ 2 := fun n => by
    by_cases hn : n ∈ P
    · simp [hF0 n hn]
    · have := mul_le_mul_of_nonneg_right (hP n hn).le (sq_nonneg ‖fco ℓ w n‖)
      linarith
  have g5 : k ^ 2 * ((ℓ ^ d)⁻¹ * D) - (E + M) * ((ℓ ^ d)⁻¹ * N) = 0 := by
    refine le_antisymm ?_ (g3.nonneg g4)
    have : 0 ≤ (ℓ ^ d)⁻¹ * (E * N + M * N - k ^ 2 * D) := mul_nonneg hℓd.le (by linarith)
    linarith
  rw [g5, hasSum_zero_iff_of_nonneg g4] at g3
  have g6 : ∀ n, ‖fco ℓ w n‖ ^ 2 = 0 := fun n => by
    by_cases hn : n ∈ P
    · simp [hF0 n hn]
    · have h1 := congrFun g3 n
      have h2 := hP n hn
      simp only [Pi.zero_apply] at h1
      have h3 : (k ^ 2 * nsq ℓ n - (E + M)) * ‖fco ℓ w n‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left (by linarith)
  simp only [g6] at n2
  have g7 : N = 0 := by
    have := n2.unique hasSum_zero
    exact (mul_eq_zero.1 this).resolve_left hℓd.ne'
  rw [g7, hasSum_zero_iff_of_nonneg fun i => by positivity] at n1
  refine hc0 (funext fun i => ?_)
  have := congrFun n1 i
  rw [← hecI i]
  simpa [ec] using this

/-- The number of eigenvalues `≤ E`. -/
theorem card_le_rpow (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hk : 0 < k) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {M E : ℝ} (hM : ∀ x, u x ≤ M) (hEM : 0 ≤ E + M)
    (I : Finset ℕ) (hI : ∀ i ∈ I, e i ≤ E) :
    (I.card : ℝ) ≤ (1 + ℓ / k * √(E + M) / Real.pi) ^ d := by
  have hπ := Real.pi_pos
  set R : ℝ := ℓ / k * √(E + M) / (2 * Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 := card_le hE hℓ hu hup hM I hI (Fintype.piFinset fun _ => Finset.Icc (-⌊R⌋) ⌊R⌋)
    fun n hn => by
      have h2 : ∃ i, R < |(n i : ℝ)| := by
        by_contra h3
        push Not at h3
        refine hn (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
        have h4 := abs_le.1 (h3 i)
        have h5 : -n i ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith [h4.1])
        exact ⟨by omega, Int.le_floor.2 h4.2⟩
      obtain ⟨i, hi⟩ := h2
      have h3 : R ^ 2 < ∑ i, (n i : ℝ) ^ 2 := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
        rw [← sq_abs (n i : ℝ)]
        exact pow_lt_pow_left₀ hi hR0 two_ne_zero
      have h4 : E + M = k ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * R ^ 2) := by
        rw [hR, div_pow _ (2 * Real.pi), mul_pow _ √(E + M), Real.sq_sqrt hEM]
        field_simp
      rw [h4, nsq]
      gcongr
  have h2 : (Finset.Icc (-⌊R⌋) ⌊R⌋).card = 2 * ⌊R⌋₊ + 1 := by
    rw [Int.card_Icc, ← Int.natCast_floor_eq_floor hR0]
    omega
  rw [Fintype.card_piFinset_const, h2] at h1
  calc (I.card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1) ^ d : ℕ) := by exact_mod_cast h1
    _ ≤ (2 * R + 1) ^ d := by
        push_cast
        gcongr
        exact Nat.floor_le hR0
    _ = _ := by rw [hR]; congr 1; field_simp; ring

theorem summable_shell (hd : 1 ≤ d) :
    Summable fun m : ℕ => ((m + 1 : ℝ) ^ (d + 1))⁻¹ * √(m + 1) ^ d := by
  have h1 : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(d / 2 + 1) : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith))
  refine h1.congr fun m => ?_
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm.le, ← Real.rpow_natCast, ← Real.rpow_neg hm.le,
    ← Real.rpow_add hm]
  push_cast
  congr 1
  ring

end A3

open A3

/-- **Counting.**  A crude form of Weyl's law, with a constant that depends on `d` only: the number
of eigenvalues `≤ E` is at most the number of plane waves with kinetic energy `≤ E + sup u`. -/
theorem eig_weight (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ k M : ℝ) (u : Pos d → ℝ)
    (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < ℓ → 0 < k → 1 ≤ M → (∀ x, u x ≤ M) →
    ContDiff ℝ ∞ u → Geom.Invariant u (.periodic ℓ) → Eig ℓ k u e φ →
      Summable (fun i => ((1 + |e i|) ^ (d + 1))⁻¹) ∧
      ∑' i, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ C * (1 + ℓ / k) ^ d * M ^ d := by
  have hS := summable_shell hd
  refine ⟨∑' m : ℕ, ((m + 1 : ℝ) ^ (d + 1))⁻¹ * √(m + 1) ^ d,
    tsum_nonneg fun m => by positivity, fun ℓ k M u e φ hℓ hk hM1 hM hu hup hE => ?_⟩
  set S := ∑' m : ℕ, ((m + 1 : ℝ) ^ (d + 1))⁻¹ * √(m + 1) ^ d
  have hq : 0 < ℓ / k := div_pos hℓ hk
  set K := (1 + ℓ / k) ^ d * M ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  -- the number of eigenvalues in one shell
  have h1 : ∀ (m : ℕ) (I : Finset ℕ), (∀ i ∈ I, e i ≤ m + 1) →
      (I.card : ℝ) ≤ K * √(m + 1) ^ d := fun m I hI => by
    have hm : (1 : ℝ) ≤ m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    refine (card_le_rpow hE hℓ hk hu hup hM (by linarith) I hI).trans ?_
    rw [hK, ← mul_pow, ← mul_pow]
    have h2 : √(m + 1 + M) ≤ Real.pi * (√(m + 1) * M) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      have h3 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h6 : (m + 1) * M ≤ (m + 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have h4 : (m + 1 + M : ℝ) ≤ 9 * ((m + 1) * M ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hM1)]
      exact h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have h5 : 1 ≤ √(m + 1) * M := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hm) hM1
    refine pow_le_pow_left₀ (by positivity) ?_ d
    calc 1 + ℓ / k * √(m + 1 + M) / Real.pi
        ≤ √(m + 1) * M + ℓ / k * (Real.pi * (√(m + 1) * M)) / Real.pi := by gcongr
      _ = _ := by field_simp
  have h2 : ∀ s : Finset ℕ, ∑ i ∈ s, ((1 + |e i|) ^ (d + 1))⁻¹ ≤ K * S := fun s => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => ⌊|e i|⌋₊) (t := s.image fun i => ⌊|e i|⌋₊)
      fun i hi => Finset.mem_image_of_mem _ hi]
    have h3 : ∀ m : ℕ, ∑ i ∈ s with ⌊|e i|⌋₊ = m, ((1 + |e i|) ^ (d + 1))⁻¹ ≤
        K * (((m + 1 : ℝ) ^ (d + 1))⁻¹ * √(m + 1) ^ d) := fun m => by
      have h4 : ∀ i ∈ s.filter (fun i => ⌊|e i|⌋₊ = m),
          ((1 + |e i|) ^ (d + 1))⁻¹ ≤ ((m + 1 : ℝ) ^ (d + 1))⁻¹ := fun i hi => by
        have h5 := Nat.floor_le (abs_nonneg (e i))
        rw [(Finset.mem_filter.1 hi).2] at h5
        rw [add_comm (m : ℝ) 1]
        gcongr
      refine (Finset.sum_le_card_nsmul _ _ _ h4).trans ?_
      rw [nsmul_eq_mul, mul_left_comm, mul_comm]
      refine mul_le_mul_of_nonneg_left (h1 m _ fun i hi => ?_) (by positivity)
      have h5 := Nat.lt_floor_add_one |e i|
      rw [(Finset.mem_filter.1 hi).2] at h5
      exact (le_abs_self _).trans h5.le
    refine (Finset.sum_le_sum fun m _ => h3 m).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ fun m _ => by positivity) hK0
  have h3 : Summable fun i => ((1 + |e i|) ^ (d + 1))⁻¹ :=
    summable_of_sum_le (fun i => by positivity) h2
  refine ⟨h3, (h3.tsum_le_of_sum_le h2).trans_eq ?_⟩
  rw [hK]; ring

/-- The same as a qualitative statement, without an upper bound for `u`. -/
theorem Eig.summable_weight (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) :
    Summable fun i => ((1 + |e i|) ^ (d + 1))⁻¹ := by
  obtain ⟨C, -, hC⟩ := eig_weight d hd
  obtain ⟨M, hM⟩ := exists_norm_le hℓ hu.continuous hup
  exact (hC ℓ k (max 1 M) u e φ hℓ hk (le_max_left _ _)
    (fun x => ((le_abs_self _).trans (hM x)).trans (le_max_right _ _)) hu hup hE).1

end NextOrder.OneTheorem.Upper

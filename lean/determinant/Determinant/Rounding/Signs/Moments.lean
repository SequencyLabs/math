/-
The moments of the matrix elements of a projection with random signs.
-/
module

public import Determinant.Rounding.Signs.Family

/-!
# Families of projections close to a diagonal matrix

`IsFamily t lam P` collects the properties of the projections `P e` that are needed for the
rounding: rank `t`, a mean close to `diag lam`, and moments of the matrix elements of
`P e - diag lam` which are bounded by the quadratic form of `lam (1 - lam)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Matrix Nat

namespace Determinant.Rounding.Signs

variable {n k : ℕ}

/-- The quadratic form of `diag (lam (1 - lam))`. -/
def slackQ (lam u : Fin n → ℝ) : ℝ := ∑ j, lam j * (1 - lam j) * u j ^ 2

/-- The constant in the moment bound. -/
def momConst (r : ℕ) : ℝ :=
  2 ^ r * (8 ^ r + 192 ^ r * 96 ^ r * (96 * (4 * (2 * (2 * r))! * 16 ^ r)))

/-- The constant in the moment bound is not negative. -/
theorem momConst_nonneg (r : ℕ) : 0 ≤ momConst r := by
  unfold momConst
  positivity

/-- Projections of rank `t`, indexed by signs, with mean and moments controlled by
`lam (1 - lam)`. -/
structure IsFamily (t : ℝ) (lam : Fin n → ℝ)
    (P : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : ∀ e, (P e)ᵀ = P e
  idem : ∀ e, P e * P e = P e
  trace : ∀ e, (P e).trace = t
  mean : ∃ d : Fin n → ℝ, (∀ i, |d i - lam i| ≤ 2 * (lam i * (1 - lam i))) ∧
    ∑ e, P e = (2 ^ n : ℝ) • Matrix.diagonal d
  moment : ∀ r, 1 ≤ r → ∀ u v : Fin n → ℝ,
    ∑ e, ((u ⬝ᵥ (P e - Matrix.diagonal lam) *ᵥ v) ^ 2) ^ r ≤
      2 ^ n * (momConst r * (slackQ lam u * slackQ lam v) ^ r)

/-- The quadratic form of `lam (1 - lam)` is not negative. -/
theorem slackQ_nonneg {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1)
    (u : Fin n → ℝ) : 0 ≤ slackQ lam u :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h0 j) (sub_nonneg.2 (h1 j))) (sq_nonneg _)

/-- The complementary projections form a family for `1 - lam`. -/
theorem IsFamily.compl {t : ℝ} {lam : Fin n → ℝ}
    {P : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ} (h : IsFamily t (fun i => 1 - lam i) P) :
    IsFamily (n - t) lam fun e => 1 - P e := by
  have hq : ∀ u, slackQ (fun i => 1 - lam i) u = slackQ lam u := by
    intro u
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hd : (Matrix.diagonal fun i => 1 - lam i) = 1 - Matrix.diagonal lam := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_, fun r hr u v => ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, h.symm]
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h.idem]
    simp
  · rw [Matrix.trace_sub, h.trace, Matrix.trace_one, Fintype.card_fin]
  · obtain ⟨d, hd1, hd2⟩ := h.mean
    refine ⟨fun i => 1 - d i, fun i => ?_, ?_⟩
    · have := hd1 i
      rw [abs_sub_comm] at this
      calc |1 - d i - lam i| = |1 - lam i - d i| := by congr 1; ring
        _ ≤ _ := this
        _ = _ := by ring
    · rw [Finset.sum_sub_distrib, hd2, ← Matrix.diagonal_sub, smul_sub, Matrix.diagonal_one]
      congr 1
      ext i j
      rw [Matrix.sum_apply, sum_signs_const, Matrix.smul_apply, smul_eq_mul]
  · have h1 := h.moment r hr u v
    rw [hq, hq] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_) h1
    have h2 : 1 - P e - Matrix.diagonal lam =
        -(P e - Matrix.diagonal fun i => 1 - lam i) := by
      rw [hd]; abel
    rw [h2, Matrix.neg_mulVec, dotProduct_neg, neg_sq]

/-- A power of a sum with at most `K` terms. -/
theorem sum_pow_le_of_card_le {t : Fin k → ℝ} (ht : ∀ s, 0 ≤ t s) {K : ℝ} (hK : 1 ≤ K)
    (hk : (k : ℝ) ≤ K) {r : ℕ} (hr : 1 ≤ r) : (∑ s, t s) ^ r ≤ K ^ r * ∑ s, t s ^ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  · have h1 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (fun s _ => ht s) m
    have hk0 : (0 : ℝ) < k := by exact_mod_cast h
    rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀ (pow_pos hk0 m)] at h1
    have h2 : (0 : ℝ) ≤ ∑ s, t s ^ (m + 1) :=
      Finset.sum_nonneg fun s _ => pow_nonneg (ht s) _
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h2
    exact (pow_le_pow_left₀ hk0.le hk m).trans (pow_le_pow_right₀ hK (Nat.le_succ m))

/-- The part of the matrix element that does not depend on the signs. -/
theorem diag_part_sq_le {lam b : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1)
    (hb : ∀ i, |b i| ≤ 2 * (lam i * (1 - lam i))) (u v : Fin n → ℝ) :
    (∑ j, b j * (u j * v j)) ^ 2 ≤ 4 * (slackQ lam u * slackQ lam v) := by
  have hx : ∀ i, 0 ≤ lam i * (1 - lam i) := fun i => mul_nonneg (h0 i) (sub_nonneg.2 (h1 i))
  have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => b j * (u j * v j))
    (f := fun j => 2 * (lam j * (1 - lam j) * u j ^ 2))
    (g := fun j => 2 * (lam j * (1 - lam j) * v j ^ 2))
    (fun j _ => mul_nonneg zero_le_two (mul_nonneg (hx j) (sq_nonneg _)))
    (fun j _ => mul_nonneg zero_le_two (mul_nonneg (hx j) (sq_nonneg _)))
    (fun j _ => by
      calc (b j * (u j * v j)) ^ 2 = |b j| ^ 2 * (u j ^ 2 * v j ^ 2) := by rw [sq_abs]; ring
        _ ≤ (2 * (lam j * (1 - lam j))) ^ 2 * (u j ^ 2 * v j ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb j) 2) (by positivity)
        _ = _ := by ring)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h3
  refine h3.trans (le_of_eq ?_)
  rw [slackQ, slackQ]
  ring

/-- **The projections with random signs form a family**, if at most `N` entries are heavy. -/
theorem exists_isFamily_of_card_le {N : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i ≤ 1) (hN : ∑ i, lam i = N) (hV : ∑ i, lam i * (1 - lam i) ≤ 48)
    (H : Finset (Fin n)) (hH : ∀ i ∈ H, 1 / 2 ≤ lam i) (hH' : ∀ i, i ∉ H → lam i ≤ 1 / 2)
    (hc : H.card ≤ N) : ∃ P, IsFamily (N : ℝ) lam P := by
  have hx : ∀ i, 0 ≤ lam i * (1 - lam i) := fun i => mul_nonneg (h0 i) (sub_nonneg.2 (h1 i))
  obtain ⟨k, hk⟩ : ∃ k, N = H.card + k := ⟨N - H.card, by omega⟩
  have hkr : (N : ℝ) = H.card + k := by rw [hk]; push_cast; ring
  have hsplit := Finset.sum_add_sum_compl H lam
  have hk1 : (k : ℝ) ≤ ∑ i ∈ Hᶜ, lam i := by
    have h2 : ∑ i ∈ H, lam i ≤ H.card := by
      calc ∑ i ∈ H, lam i ≤ ∑ _i ∈ H, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
        _ = _ := by simp
    linarith
  have hk2 : (k : ℝ) ≤ 96 := by
    have h2 : ∑ i ∈ Hᶜ, lam i ≤ ∑ i ∈ Hᶜ, 2 * (lam i * (1 - lam i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      nlinarith [h0 i, hH' i (Finset.mem_compl.1 hi)]
    have h3 : ∑ i ∈ Hᶜ, lam i * (1 - lam i) ≤ ∑ i, lam i * (1 - lam i) :=
      Finset.sum_le_univ_sum_of_nonneg hx
    rw [← Finset.mul_sum] at h2
    linarith
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_coeff lam h0 H hH' k hk1
  have hb : ∀ i, |ind H i - lam i| ≤ 2 * (lam i * (1 - lam i)) := by
    intro i
    rw [ind]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 (h1 i))]
      nlinarith [hH i h, h1 i]
    · rw [zero_sub, abs_neg, abs_of_nonneg (h0 i)]
      nlinarith [hH' i h, h0 i]
  refine ⟨signProj H a, fun e => signProj_transpose H a e, fun e => signProj_mul_self ha1 ha2 e,
    fun e => by rw [signProj_trace H ha1, hkr], ⟨_, fun i => ?_, sum_signProj H a⟩,
    fun r hr u v => ?_⟩
  · by_cases h : i ∈ H
    · have h2 : ∑ s, a s i ^ 2 = 0 := Finset.sum_eq_zero fun s _ => by
        rw [ha2 s i h]; norm_num
      rw [h2, add_zero]
      exact hb i
    · have h2 : 0 ≤ ∑ s, a s i ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
      have h3 := ha4 i
      have h4 := hH' i h
      have h5 := h0 i
      rw [ind, ite_eq_right h, zero_add, abs_le]
      constructor <;> nlinarith
  · have hu : ∀ (w : Fin n → ℝ) (s : Fin k), ∑ j, (a s j * w j) ^ 2 ≤ 4 * slackQ lam w := by
      intro w s
      rw [slackQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 : a s j ^ 2 ≤ 4 * (lam j * (1 - lam j)) := by
        by_cases h : j ∈ H
        · rw [ha2 s j h]; nlinarith [hx j]
        · nlinarith [ha3 s j, hH' j h, h0 j]
      calc (a s j * w j) ^ 2 = a s j ^ 2 * w j ^ 2 := by ring
        _ ≤ 4 * (lam j * (1 - lam j)) * w j ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = _ := by ring
    have hqu := slackQ_nonneg h0 h1 u
    have hqv := slackQ_nonneg h0 h1 v
    set g := slackQ lam u * slackQ lam v with hg
    have hg0 : 0 ≤ g := mul_nonneg hqu hqv
    set S : (Fin n → Bool) → Fin k → ℝ := fun e s =>
      (∑ j, sg (e j) * (a s j * u j)) * ∑ j, sg (e j) * (a s j * v j) with hS
    have hpt : ∀ e, ((u ⬝ᵥ (signProj H a e - Matrix.diagonal lam) *ᵥ v) ^ 2) ^ r ≤
        2 ^ r * (8 ^ r * g ^ r + 192 ^ r * 96 ^ r * ∑ s, (S e s ^ 2) ^ r) := by
      intro e
      rw [signProj_form]
      change ((_ + ∑ s, S e s) ^ 2) ^ r ≤ _
      have hA := diag_part_sq_le h0 h1 hb u v
      rw [← hg] at hA
      set A := ∑ j, (ind H j - lam j) * (u j * v j) with hAdef
      have hB : (∑ s, S e s) ^ 2 ≤ 96 * ∑ s, S e s ^ 2 := by
        have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := S e)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hk2 (Finset.sum_nonneg fun s _ => sq_nonneg _))
      have hT0 : 0 ≤ ∑ s, S e s ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
      have h2 : (A + ∑ s, S e s) ^ 2 ≤ 8 * g + 192 * ∑ s, S e s ^ 2 := by
        nlinarith [sq_nonneg (A - ∑ s, S e s)]
      have h3 := sum_pow_le_of_card_le (fun s => sq_nonneg (S e s)) (by norm_num) hk2 hr
      calc ((A + ∑ s, S e s) ^ 2) ^ r ≤ (8 * g + 192 * ∑ s, S e s ^ 2) ^ r :=
            pow_le_pow_left₀ (sq_nonneg _) h2 r
        _ ≤ 2 ^ (r - 1) * ((8 * g) ^ r + (192 * ∑ s, S e s ^ 2) ^ r) :=
            add_pow_le (mul_nonneg (by norm_num) hg0) (mul_nonneg (by norm_num) hT0) r
        _ ≤ 2 ^ r * ((8 * g) ^ r + (192 * ∑ s, S e s ^ 2) ^ r) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le r 1))
              (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [mul_pow 8 g, mul_pow 192, mul_assoc (192 ^ r)]
            have h4 : (0 : ℝ) ≤ 192 ^ r := by positivity
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 h4)
    have hsum : ∑ s, ∑ e, (S e s ^ 2) ^ r ≤
        96 * (2 ^ n * (4 * (2 * (2 * r))! * (16 ^ r * g ^ r))) := by
      have h2 : ∀ s, ∑ e, (S e s ^ 2) ^ r ≤
          2 ^ n * (4 * (2 * (2 * r))! * (16 ^ r * g ^ r)) := by
        intro s
        refine (sum_signs_mul_pow_le (fun j => a s j * u j) (fun j => a s j * v j) r).trans ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)) ?_ r
        calc _ ≤ 4 * slackQ lam u * (4 * slackQ lam v) :=
              mul_le_mul (hu u s) (hu v s) (Finset.sum_nonneg fun j _ => sq_nonneg _)
                (mul_nonneg (by norm_num) hqu)
          _ = 16 * g := by rw [hg]; ring
      refine (Finset.sum_le_sum fun s _ => h2 s).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hk2 (by positivity)
    refine (Finset.sum_le_sum fun e _ => hpt e).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_signs_const, ← Finset.mul_sum,
      Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity)).trans (le_of_eq ?_)
    rw [momConst]
    ring

/-- **Projections with random signs exist** for every diagonal matrix with integer trace and
few fractional entries. -/
theorem exists_isFamily {N : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i ≤ 1) (hN : ∑ i, lam i = N) (hV : ∑ i, lam i * (1 - lam i) ≤ 48) :
    ∃ P, IsFamily (N : ℝ) lam P := by
  classical
  set H : Finset (Fin n) := Finset.univ.filter fun i => 1 / 2 ≤ lam i with hHdef
  have hH : ∀ i, i ∈ H ↔ 1 / 2 ≤ lam i := by simp [hHdef]
  rcases le_total H.card N with hc | hc
  · exact exists_isFamily_of_card_le h0 h1 hN hV H (fun i hi => (hH i).1 hi)
      (fun i hi => (not_le.1 fun h => hi ((hH i).2 h)).le) hc
  · have hNn : N ≤ n := hc.trans (by simpa using Finset.card_le_univ H)
    have hcast : ((n - N : ℕ) : ℝ) = n - N := Nat.cast_sub hNn
    have hcc : Hᶜ.card = n - H.card := by rw [Finset.card_compl, Fintype.card_fin]
    obtain ⟨P, hP⟩ := exists_isFamily_of_card_le (N := n - N) (lam := fun i => 1 - lam i)
      (fun i => sub_nonneg.2 (h1 i)) (fun i => by linarith [h0 i])
      (by rw [Finset.sum_sub_distrib, hN, hcast]; simp)
      (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by ring) hV) Hᶜ
      (fun i hi => by
        have := not_le.1 fun h => Finset.mem_compl.1 hi ((hH i).2 h)
        linarith)
      (fun i hi => by
        have := (hH i).1 (by simpa using hi)
        linarith) (by omega)
    refine ⟨fun e => 1 - P e, ?_⟩
    have h2 := hP.compl
    rwa [hcast, sub_sub_cancel] at h2

end Determinant.Rounding.Signs

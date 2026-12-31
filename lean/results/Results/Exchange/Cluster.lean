import Results.Exchange.Cluster.Level

/-! Package B18, the low cluster: Lemma 6 of `notes/B/PROOF-2.md`.  The splitting of the lowest
levels of two symmetry types is given by the exchange integrals of the ground state of `H₁`.

Open inputs (imported contracts): B16 `crude_bound`, B14 `channels`, B5 `ground_close`,
B4 `form_gap`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange

namespace Cluster

variable {n : ℕ} {a : ℝ} {C : Fin n → E3}

/-- On trivial coefficients `Xs` is the squared norm. -/
theorem Xs_triv {c : Equiv.Perm (Fin n) → ℂ} (h : Ttr c) (σ : Equiv.Perm (Fin n)) :
    Xs c σ = ∑ r, ‖c r‖ ^ 2 := by
  have h1 : ∀ s, c (σ * s) = c s := fun s => by
    have h2 := h 1 (σ * s)
    have h3 := h 1 s
    rw [one_mul] at h2 h3
    rw [h2, h3]
  unfold Xs
  simp only [h1, Complex.conj_mul']
  rw [← Complex.ofReal_re (∑ r, ‖c r‖ ^ 2)]
  push_cast
  rfl

/-- On sign coefficients `Xs` is the squared norm with the sign. -/
theorem Xs_sgn {c : Equiv.Perm (Fin n) → ℂ} (h : Tsg c) (σ : Equiv.Perm (Fin n)) :
    Xs c σ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ r, ‖c r‖ ^ 2 := by
  have h1 : ∀ s, c (σ * s) = sg σ * c s := fun s => by
    have h2 := h 1 (σ * s)
    have h3 := h 1 s
    rw [one_mul] at h2 h3
    rw [h2, h3, sg_mul, mul_assoc]
  have h4 : conj (sg σ) = sg σ := by simp [sg]
  have h5 : ∀ s, conj (c (σ * s)) * c s = sg σ * ((‖c s‖ : ℂ) ^ 2) := fun s => by
    rw [h1, map_mul, h4, mul_assoc, Complex.conj_mul']
  unfold Xs
  simp only [h5, ← Finset.mul_sum]
  have e : sg σ * ∑ s, (‖c s‖ : ℂ) ^ 2
      = ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ r, ‖c r‖ ^ 2 : ℝ) : ℂ) := by
    unfold sg
    push_cast
    rfl
  rw [e, Complex.ofReal_re]

/-- `|Xs| ≤` the squared norm. -/
theorem Xs_abs (c : Equiv.Perm (Fin n) → ℂ) (σ : Equiv.Perm (Fin n)) :
    |Xs c σ| ≤ ∑ r, ‖c r‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have h : ∀ s, ‖conj (c (σ * s)) * c s‖ ≤ (‖c (σ * s)‖ ^ 2 + ‖c s‖ ^ 2) / 2 := fun s => by
    rw [norm_mul, Complex.norm_conj]
    have := two_mul_le_add_sq ‖c (σ * s)‖ ‖c s‖
    linarith
  refine (Finset.sum_le_sum fun s _ => h s).trans (le_of_eq ?_)
  have e : ∑ s, ‖c (σ * s)‖ ^ 2 = ∑ s, ‖c s‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft σ) fun s => ‖c s‖ ^ 2
  rw [← Finset.sum_div, Finset.sum_add_distrib, e]
  ring

/-- The constant coefficients are trivial and not zero. -/
theorem exists_triv : ∃ c : Equiv.Perm (Fin n) → ℂ, Ttr c ∧ c ≠ 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun h => one_ne_zero (congrFun h 1)⟩

/-- The sign gives nonzero sign coefficients. -/
theorem exists_sgn : ∃ c : Equiv.Perm (Fin n) → ℂ, Tsg c ∧ c ≠ 0 := by
  refine ⟨sg, fun r π => by rw [sg_mul, mul_comm], fun h => ?_⟩
  have := congrFun h 1
  simp [sg] at this

/-- The level of the sign type. -/
theorem level_sgn (hn : n = 2 ∨ n = 3) (hC : Equi a C) (G : Ground C a) (hG : Good G)
    (ha : 0 ≤ a) {lam κ : ℝ} (hκ : 0 ≤ κ) (hlam : |lam| ≤ 3 * Real.exp (-(3 / 2 * a)))
    (h : |(∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Tint G σ * ((Equiv.Perm.sign σ : ℤ) : ℝ)) + lam| ≤ κ) :
    |level IsSgn (pot C a) - (E1 C a + lam)| ≤ 2 * κ + 1600 * Real.exp (-(5 / 2) * a) := by
  have hsmall := hG.small
  have hN : Fintype.card (Equiv.Perm (Fin n)) * Real.exp (-a) ≤ 1 / 2 := by
    have h1 : Fintype.card (Equiv.Perm (Fin n)) ≤ 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.factorial_le (by omega : n ≤ 3)
    have h2 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 6 := by exact_mod_cast h1
    exact (mul_le_mul h2 hsmall (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  refine level_of_good hn hC G hG IsSgn Tsg hκ hlam (fun c hc => ?_)
    (fun f hf c hcf => coeff_sgn G (Real.exp_pos _).le (gram_near G hG) hN f hf c hcf)
    (fun c hc => isSgn_lin G hc) (fun c t hc r π => ?_) exists_sgn ha
  · have hS : 0 ≤ ∑ r, ‖c r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (∑ σ ∈ Finset.univ.erase 1, Tint G σ * Xs c σ) + lam * ∑ r, ‖c r‖ ^ 2
        = ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Tint G σ * ((Equiv.Perm.sign σ : ℤ) : ℝ)) + lam) * ∑ r, ‖c r‖ ^ 2 := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by rw [Xs_sgn hc, mul_assoc]
    rw [e, abs_mul, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_right h hS
  · change t * c (r * π) = sg π * (t * c r)
    rw [hc r π]
    ring

/-! ### Two electrons -/

/-- The permutations of two electrons other than the identity. -/
theorem erase_two : (Finset.univ.erase 1 : Finset (Equiv.Perm (Fin 2))) = {Equiv.swap 0 1} := by
  decide

/-- Lemma 6 for two electrons, for a good ground state. -/
theorem two_of_good {C : Fin 2 → E3} (hC : Equi a C) (G : Ground C a) (hG : Good G)
    (ha : 0 ≤ a) :
    |level IsSgn (pot C a) - level IsTriv (pot C a) - 2 * tex C a G.φ 0 1|
      ≤ 3300 * Real.exp (-(5 / 2) * a) := by
  have hn : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3 := Or.inl rfl
  have hsmall := hG.small
  set t := tex C a G.φ 0 1 with ht
  have htT : Tint G (Equiv.swap 0 1) = t := Tint_swap G 0 1
  have ht0 : 0 ≤ t := htT ▸ Tint_nonneg G _
  have htle : t ≤ Real.exp (-(3 / 2 * a)) := htT ▸ hG.two _ (by decide)
  have hlam : |t| ≤ 3 * Real.exp (-(3 / 2 * a)) := by
    rw [abs_of_nonneg ht0]
    have := Real.exp_pos (-(3 / 2 * a))
    linarith
  have hsign : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]
    norm_num
  have h1 := level_sgn hn hC G hG ha (lam := t) (κ := 0) le_rfl hlam (by
    rw [erase_two, Finset.sum_singleton, htT, hsign]
    simp)
  have hN : Fintype.card (Equiv.Perm (Fin 2)) * Real.exp (-a) ≤ 1 / 2 := by
    have h2 : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = 2 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      norm_num
    rw [h2]
    linarith
  have h2 := level_of_good hn hC G hG IsTriv Ttr (lam := -t) (κ := 0) le_rfl
    (by rwa [abs_neg]) (fun c hc => by
      rw [erase_two, Finset.sum_singleton, htT, Xs_triv hc, zero_mul, neg_mul, add_neg_cancel,
        abs_zero])
    (fun f hf c hcf => coeff_triv G (Real.exp_pos _).le (gram_near G hG) hN f hf c hcf)
    (fun c hc => isTriv_lin G hc) (fun c s hc r π => by
      change s * c (r * π) = s * c r
      rw [hc r π]) exists_triv ha
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, Real.exp_pos (-(5 / 2) * a)]

/-! ### Three electrons -/

/-- One of the two cyclic permutations. -/
def z1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
/-- The other cyclic permutation. -/
def z2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

/-- A sum over the permutations other than the identity. -/
theorem sum_erase_three {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin 3) → M) :
    ∑ σ ∈ Finset.univ.erase 1, F σ
      = F (Equiv.swap 0 1) + F (Equiv.swap 0 2) + F (Equiv.swap 1 2) + F z1 + F z2 := by
  have e : (Finset.univ.erase 1 : Finset (Equiv.Perm (Fin 3)))
      = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, z1, z2} := by
    unfold z1 z2
    decide
  rw [e, Finset.sum_insert (by unfold z1 z2; decide), Finset.sum_insert (by unfold z1 z2; decide),
    Finset.sum_insert (by unfold z1 z2; decide), Finset.sum_insert (by unfold z1 z2; decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- The signs of the three transpositions and the two cyclic permutations. -/
theorem signs_three :
    ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℝ) = -1 ∧
    ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) : ℝ) = -1 ∧
    ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) : ℝ) = -1 ∧
    ((Equiv.Perm.sign z1 : ℤ) : ℝ) = 1 ∧ ((Equiv.Perm.sign z2 : ℤ) : ℝ) = 1 := by
  have h1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have h2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have h3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have h4 : Equiv.Perm.sign z1 = 1 := by
    unfold z1
    decide
  have h5 : Equiv.Perm.sign z2 = 1 := by
    unfold z2
    decide
  rw [h1, h2, h3, h4, h5]
  norm_num

/-- For standard coefficients the three transpositions cancel. -/
theorem std_sum {c : Equiv.Perm (Fin 3) → ℂ} (h : Tst c) (s : Equiv.Perm (Fin 3)) :
    c (Equiv.swap 0 1 * s) + c (Equiv.swap 0 2 * s) + c (Equiv.swap 1 2 * s) = 0 := by
  have h1 : ∑ π, c π = 0 := by simpa only [one_mul] using (h 1).1
  have h2 : ∑ π, sg π * c π = 0 := by simpa only [one_mul] using (h 1).2
  have key : ∀ s : Equiv.Perm (Fin 3),
      ({Equiv.swap 0 1 * s, Equiv.swap 0 2 * s, Equiv.swap 1 2 * s} : Finset (Equiv.Perm (Fin 3)))
        = Finset.univ.filter fun π => Equiv.Perm.sign π = -Equiv.Perm.sign s := by
    decide
  have d : ∀ s : Equiv.Perm (Fin 3), Equiv.swap 0 1 * s ≠ Equiv.swap 0 2 * s ∧
      Equiv.swap 0 1 * s ≠ Equiv.swap 1 2 * s ∧ Equiv.swap 0 2 * s ≠ Equiv.swap 1 2 * s := by
    decide
  have e : c (Equiv.swap 0 1 * s) + c (Equiv.swap 0 2 * s) + c (Equiv.swap 1 2 * s)
      = ∑ π ∈ Finset.univ.filter (fun π => Equiv.Perm.sign π = -Equiv.Perm.sign s), c π := by
    rw [← key, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · rw [Finset.mem_singleton]
      exact (d s).2.2
    · rw [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.2 ⟨(d s).1, (d s).2.1⟩
  have e2 : ∀ π : Equiv.Perm (Fin 3),
      (if Equiv.Perm.sign π = -Equiv.Perm.sign s then c π else 0)
        = (c π - sg s * (sg π * c π)) / 2 := by
    intro π
    unfold sg
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp | hp <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
      simp [hp, hs, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]
  rw [e, Finset.sum_filter]
  simp only [e2]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  simp

/-- For standard coefficients the three `Xs` of the transpositions add to zero. -/
theorem Xs_std {c : Equiv.Perm (Fin 3) → ℂ} (h : Tst c) :
    Xs c (Equiv.swap 0 1) + Xs c (Equiv.swap 0 2) + Xs c (Equiv.swap 1 2) = 0 := by
  unfold Xs
  rw [← Complex.add_re, ← Complex.add_re, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have e : ∀ s, conj (c (Equiv.swap 0 1 * s)) * c s + conj (c (Equiv.swap 0 2 * s)) * c s
      + conj (c (Equiv.swap 1 2 * s)) * c s = 0 := fun s => by
    rw [← add_mul, ← add_mul, ← map_add, ← map_add, std_sum h s, map_zero, zero_mul]
  simp only [e, Finset.sum_const_zero, Complex.zero_re]

/-- There are nonzero standard coefficients. -/
theorem exists_std : ∃ c : Equiv.Perm (Fin 3) → ℂ, Tst c ∧ c ≠ 0 := by
  have hz : z1 ≠ 1 := by
    unfold z1
    decide
  set c : Equiv.Perm (Fin 3) → ℂ := Pi.single 1 1 - Pi.single z1 1 with hc
  have h1 : ∑ π, c π = 0 := by
    simp [hc, Finset.sum_sub_distrib, Finset.sum_pi_single']
  have h2 : ∑ π, sg π * c π = 0 := by
    have hs : sg z1 = 1 := by
      have : Equiv.Perm.sign z1 = 1 := by
        unfold z1
        decide
      simp [sg, this]
    have hs1 : sg (1 : Equiv.Perm (Fin 3)) = 1 := by simp [sg]
    simp only [hc, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs, hs1, sub_self]
  refine ⟨c, fun r => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact (Equiv.sum_comp (Equiv.mulLeft r) c).trans h1
  · have h3 : ∑ π, sg (r * π) * c (r * π) = 0 :=
      (Equiv.sum_comp (Equiv.mulLeft r) fun π => sg π * c π).trans h2
    have h4 : ∀ π, sg π * c (r * π) = sg r * (sg (r * π) * c (r * π)) := fun π => by
      rw [sg_mul]
      linear_combination (-(sg π * c (r * π))) * sg_sq r
    simp only [h4, ← Finset.mul_sum, h3, mul_zero]
  · have := congrFun h 1
    simp [hc, hz.symm] at this

/-- Lemma 6 for three electrons, for a good ground state. -/
theorem three_of_good {C : Fin 3 → E3} (hC : Equi a C) (G : Ground C a) (hG : Good G)
    (ha : 0 ≤ a) :
    |level IsSgn (pot C a) - level IsStd (pot C a)
        - (tex C a G.φ 0 1 + tex C a G.φ 0 2 + tex C a G.φ 1 2)|
      ≤ 3300 * Real.exp (-(5 / 2) * a) + 3 * (|tex C a G.φ 0 1 - tex C a G.φ 0 2|
        + |tex C a G.φ 0 2 - tex C a G.φ 1 2| + |tex C a G.φ 0 1 - tex C a G.φ 1 2|) := by
  have hn : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := Or.inr rfl
  have hsmall := hG.small
  set t01 := tex C a G.φ 0 1 with ht01
  set t02 := tex C a G.φ 0 2 with ht02
  set t12 := tex C a G.φ 1 2 with ht12
  have h01 : Tint G (Equiv.swap 0 1) = t01 := Tint_swap G 0 1
  have h02 : Tint G (Equiv.swap 0 2) = t02 := Tint_swap G 0 2
  have h12 : Tint G (Equiv.swap 1 2) = t12 := Tint_swap G 1 2
  have b01 : 0 ≤ t01 ∧ t01 ≤ Real.exp (-(3 / 2 * a)) :=
    h01 ▸ ⟨Tint_nonneg G _, hG.two _ (by decide)⟩
  have b02 : 0 ≤ t02 ∧ t02 ≤ Real.exp (-(3 / 2 * a)) :=
    h02 ▸ ⟨Tint_nonneg G _, hG.two _ (by decide)⟩
  have b12 : 0 ≤ t12 ∧ t12 ≤ Real.exp (-(3 / 2 * a)) :=
    h12 ▸ ⟨Tint_nonneg G _, hG.two _ (by decide)⟩
  have bz1 : 0 ≤ Tint G z1 ∧ Tint G z1 ≤ Real.exp (-(11 / 4 * a)) :=
    ⟨Tint_nonneg G _, hG.three _ (by unfold z1; decide)⟩
  have bz2 : 0 ≤ Tint G z2 ∧ Tint G z2 ≤ Real.exp (-(11 / 4 * a)) :=
    ⟨Tint_nonneg G _, hG.three _ (by unfold z2; decide)⟩
  obtain ⟨s01, s02, s12, s1, s2⟩ := signs_three
  set W := Real.exp (-(11 / 4 * a)) with hW
  set X := Real.exp (-(5 / 2) * a) with hX
  have hWX : W ≤ X := Real.exp_le_exp.2 (by linarith)
  have hW0 : 0 ≤ W := (Real.exp_pos _).le
  -- the sign type
  have h1 := level_sgn hn hC G hG ha (lam := t01 + t02 + t12) (κ := 2 * W) (by positivity) (by
      rw [abs_of_nonneg (by linarith [b01.1, b02.1, b12.1])]
      linarith [b01.2, b02.2, b12.2]) (by
    rw [sum_erase_three, s01, s02, s12, s1, s2, h01, h02, h12, abs_le]
    constructor <;> linarith [bz1.1, bz1.2, bz2.1, bz2.2])
  -- the standard type
  have hN : Fintype.card (Equiv.Perm (Fin 3)) * Real.exp (-a) ≤ 1 / 2 := by
    have h2 : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    rw [h2]
    linarith
  have h2 := level_of_good hn hC G hG IsStd Tst (lam := 0)
    (κ := |t02 - t01| + |t12 - t01| + 2 * W) (by positivity)
    (by
      rw [abs_zero]
      positivity)
    (fun c hc => by
      set S := ∑ r, ‖c r‖ ^ 2 with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum := Xs_std hc
      have e : (∑ σ ∈ Finset.univ.erase 1, Tint G σ * Xs c σ) + 0 * S
          = (t02 - t01) * Xs c (Equiv.swap 0 2) + (t12 - t01) * Xs c (Equiv.swap 1 2)
            + (Tint G z1 * Xs c z1 + Tint G z2 * Xs c z2) := by
        rw [sum_erase_three, h01, h02, h12]
        linear_combination t01 * hsum
      have hb : ∀ (x : ℝ) σ, |x * Xs c σ| ≤ |x| * S := fun x σ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Xs_abs c σ) (abs_nonneg _)
      have hz : ∀ σ, 0 ≤ Tint G σ → Tint G σ ≤ W → |Tint G σ * Xs c σ| ≤ W * S :=
        fun σ h0 h1 => (hb _ σ).trans
          (mul_le_mul_of_nonneg_right (by rwa [abs_of_nonneg h0]) hS0)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have i1 := (abs_add_le _ _).trans (add_le_add (hb (t02 - t01) (Equiv.swap 0 2))
        (hb (t12 - t01) (Equiv.swap 1 2)))
      have i2 := (abs_add_le _ _).trans (add_le_add (hz z1 bz1.1 bz1.2) (hz z2 bz2.1 bz2.2))
      linarith)
    (fun f hf c hcf => coeff_std G (Real.exp_pos _).le (gram_near G hG) hN f hf c hcf)
    (fun c hc => isStd_lin G hc)
    (fun c s hc r => by
      constructor
      · rw [← Finset.mul_sum, (hc r).1, mul_zero]
      · have e : ∀ π, sg π * (s * c (r * π)) = s * (sg π * c (r * π)) := fun π => by ring
        simp only [e, ← Finset.mul_sum, (hc r).2, mul_zero])
    exists_std ha
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have e1 : |t02 - t01| = |t01 - t02| := abs_sub_comm _ _
  have e2 : |t12 - t01| = |t01 - t12| := abs_sub_comm _ _
  have n1 := abs_nonneg (t01 - t02)
  have n2 := abs_nonneg (t02 - t12)
  have n3 := abs_nonneg (t01 - t12)
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, Real.exp_pos (-(5 / 2) * a)]

end Cluster

open Cluster

variable {n : ℕ}

/-- Lemma 6 for two electrons. -/
theorem cluster_two : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin 2 → E3, Equi a C → ∀ G : Ground C a,
    |level IsSgn (pot C a) - level IsTriv (pot C a) - 2 * tex C a G.φ 0 1|
      ≤ A * Real.exp (-(5 / 2) * a) := by
  refine ⟨3300, ?_⟩
  filter_upwards [eventually_good (n := 2) (Or.inl rfl), eventually_ge_atTop (0 : ℝ)]
    with a hg ha C hC G
  exact two_of_good hC G (hg C hC G) ha

/-- Lemma 6 for three electrons.  The three exchange integrals need not be equal here. -/
theorem cluster_three : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin 3 → E3, Equi a C → ∀ G : Ground C a,
    |level IsSgn (pot C a) - level IsStd (pot C a)
        - (tex C a G.φ 0 1 + tex C a G.φ 0 2 + tex C a G.φ 1 2)|
      ≤ A * Real.exp (-(5 / 2) * a) + 3 * (|tex C a G.φ 0 1 - tex C a G.φ 0 2|
        + |tex C a G.φ 0 2 - tex C a G.φ 1 2| + |tex C a G.φ 0 1 - tex C a G.φ 1 2|) := by
  refine ⟨3300, ?_⟩
  filter_upwards [eventually_good (n := 3) (Or.inr rfl), eventually_ge_atTop (0 : ℝ)]
    with a hg ha C hC G
  exact three_of_good hC G (hg C hC G) ha

end Results.Exchange

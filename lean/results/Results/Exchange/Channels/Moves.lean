import Results.Exchange.Channels.Integrals
import Results.Exchange.Channels.Tau

/-! The moves of one electron in the covering lemma (part of package B14). -/

set_option autoImplicit false

noncomputable section

open D69N

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- What "`a` large" means here. -/
structure Big (K a : ℝ) : Prop where
  a_ge : 100000 ≤ a
  log_ge : 600 ≤ Real.log a
  log_m : 5 * Real.log a ≤ mm a
  m_le : 100 * mm a ≤ a
  log_a : 1000 * Real.log a + K ≤ a

/-- The exponent of the factor of electron `i` at the nucleus `j`, without the power of `P`. -/
def base (c : Ch) (C : Fin n → E3) (a : ℝ) (i : Fin n) (v : Ver n) (j : Fin n) (y : E3) : ℝ :=
  if j = i then logO c C a 0 i v y else logQ c C a 0 j v y

/-- The factor of one electron, split. -/
theorem factor_split (c : Ch) (C : Fin n → E3) (a : ℝ) (k : ℕ) (i : Fin n) (v : Ver n)
    (j : Fin n) (y : E3) :
    (if j = i then logO c C a k i v y else logQ c C a k j v y)
      = base c C a i v j y + k * Real.log (Pch n a (tau (R0 a) ‖y - C j‖)) := by
  unfold base
  split_ifs with h
  · subst h; unfold logO; push_cast; ring
  · unfold logQ; push_cast; ring

/-- `R_0` is large and at most `a`. -/
theorem Big.R0_bounds {K a : ℝ} (h : Big K a) (hK : 0 ≤ K) :
    1800 ≤ R0 a ∧ R0 a ≤ a := by
  have h1 := h.log_ge
  have h2 := h.log_a
  unfold R0
  constructor <;> linarith

/-- The size of `τ_{R_0}` for `r ≤ 2a`. -/
theorem Big.tau0 {K a r : ℝ} (h : Big K a) (hK : 0 ≤ K) (hr : 0 ≤ r) (hr2 : r ≤ 2 * a) :
    0 ≤ tau (R0 a) r ∧ tau (R0 a) r ≤ r + Real.log a + 2 ∧ r - R0 a - 1 ≤ tau (R0 a) r := by
  have h1 := h.a_ge
  obtain ⟨u0, u1, u2⟩ :=
    tau_facts a (R0 a) r (by linarith) (by linarith [(h.R0_bounds hK).1]) hr hr2
  exact ⟨u0, u1, u2 rfl⟩

/-- The term `A_0 τ^s`. -/
theorem Big.taus {K a r : ℝ} (h : Big K a) (hr : 0 ≤ r) (hr2 : r ≤ 2 * a) :
    0 ≤ A0 a * tau (Rs a) r ∧ A0 a * tau (Rs a) r ≤ 1 := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have hRs : 10 ≤ Rs a := by unfold Rs; linarith
  obtain ⟨u0, u1, -⟩ := tau_facts a (Rs a) r (by linarith) hRs hr hr2
  have ha0 : 0 < a := by linarith
  have hA0 : 0 < A0 a := Real.rpow_pos_of_pos ha0 _
  refine ⟨mul_nonneg hA0.le u0, ?_⟩
  have ht : tau (Rs a) r ≤ 3 * a := by linarith
  have h6 : (3 : ℝ) ≤ a ^ (1 / 6 : ℝ) := by
    have : ((729 : ℝ)) ^ (1 / 6 : ℝ) = 3 := by
      rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num,
        show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have h7 : A0 a * (a * a ^ (1 / 6 : ℝ)) = 1 := by
    unfold A0
    nth_rewrite 2 [← Real.rpow_one a]
    rw [← Real.rpow_add ha0, ← Real.rpow_add ha0]
    norm_num
  have h8 : 3 * a ≤ a * a ^ (1 / 6 : ℝ) := by nlinarith
  calc A0 a * tau (Rs a) r ≤ A0 a * (a * a ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left (ht.trans h8) hA0.le
    _ = 1 := h7

/-- `β ≥ 0`. -/
theorem betaO_nonneg {K a : ℝ} (h : Big K a) (hK : 0 ≤ K)
    {C : Fin n → E3} (hC : Equi a C) (i : Fin n) (v : Ver n) (hv : v ≠ .lat i) (y : E3)
    (hr : ‖y - C i‖ ≤ 2 * a) : 0 ≤ betaO C a i v y := by
  have h1 := h.a_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have h2 := h.log_ge
  have t0 := (h.tau0 hK (norm_nonneg _) hr).1
  have hc : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
  cases v with
  | plain => exact le_refl _
  | front => exact mul_nonneg hc t0
  | lat l =>
    have hil : i ≠ l := fun e => hv (e ▸ rfl)
    refine add_nonneg (mul_nonneg (mul_nonneg hc (exc_nonneg (hC i l hil))) (sig_mem _).1) ?_
    refine intervalIntegral.integral_nonneg t0 fun t ht => ?_
    have : 0 < t + R0 a := by linarith [ht.1, (h.R0_bounds hK).1]
    unfold kl1
    exact mul_nonneg (mul_nonneg (by norm_num) hc) (add_nonneg (by positivity) (by positivity))

/-- `β' ≥ 0`. -/
theorem betaW_nonneg {K a : ℝ} (h : Big K a) (hK : 0 ≤ K)
    (C : Fin n → E3) (j : Fin n) (v : Ver n) (y : E3)
    (hr : ‖y - C j‖ ≤ 2 * a) : 0 ≤ betaW C a j v y := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have t0 := (h.tau0 hK (norm_nonneg _) hr).1
  have hR := (h.R0_bounds hK).1
  have hc : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
  cases v with
  | plain => exact le_refl _
  | front => exact mul_nonneg hc (by linarith)
  | lat l =>
    refine add_nonneg (mul_nonneg hc ?_) (mul_nonneg (mul_nonneg (by norm_num) hc) (by linarith))
    have : (0 : ℝ) ≤ if j = l then 0 else a := by split_ifs <;> linarith
    linarith

/-- `β' ≤ a / 1000`. -/
theorem betaW_le {K a : ℝ} (h : Big K a) (hK : 0 ≤ K)
    (C : Fin n → E3) (j : Fin n) (v : Ver n) (y : E3)
    (hr : ‖y - C j‖ ≤ 5 * a / 4) : betaW C a j v y ≤ a / 1000 := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have h5 := h.log_a
  obtain ⟨t0, t1, -⟩ := h.tau0 hK (norm_nonneg (y - C j)) (by linarith)
  obtain ⟨hR, hRa⟩ := h.R0_bounds hK
  have hR3 : R0 a = 3 * Real.log a := rfl
  have t2 : tau (R0 a) ‖y - C j‖ ≤ 2 * a := by linarith
  cases v with
  | plain => simp only [betaW]; linarith
  | front => simp only [betaW, c0]; linarith
  | lat l =>
    have : (if j = l then 0 else a) ≤ a := by split_ifs <;> linarith
    simp only [betaW, c0]; linarith

/-- The versions: `β ≤ β' + const` for an electron that goes to the nucleus next to it. -/
theorem beta_move {K a : ℝ} (h : Big K a) (hK : 0 ≤ K)
    {C : Fin n → E3} (hC : Equi a C) {i j : Fin n} (hij : j ≠ i) (v : Ver n) (hv : v ≠ .lat i)
    (y : E3) (hR : ‖y - C j‖ ≤ mm a) :
    betaO C a i v y ≤ betaW C a j v y + 1 := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  obtain ⟨hR0, hRa⟩ := h.R0_bounds hK
  have hR3 : R0 a = 3 * Real.log a := rfl
  have hd : ‖C j - C i‖ = a := hC j i hij
  have hr : ‖y - C i‖ ≤ a + ‖y - C j‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub y (C j) (C i)
    linarith
  have hra : ‖y - C i‖ ≤ a + mm a := by linarith
  obtain ⟨t0, t1, -⟩ := h.tau0 hK (norm_nonneg (y - C i)) (by linarith)
  obtain ⟨s0, -, s2⟩ := h.tau0 hK (norm_nonneg (y - C j)) (by linarith)
  have hT : tau (R0 a) ‖y - C i‖ ≤ 2 * a := by linarith
  cases v with
  | plain => simp only [betaO, betaW]; linarith
  | front =>
    simp only [betaO, betaW]; unfold c0; linarith
  | lat l =>
    have hil : i ≠ l := fun e => hv (e ▸ rfl)
    have hE : exc (C i) (C l) a y ≤ (if j = l then 0 else a) + 2 * ‖y - C j‖ := by
      split_ifs with hjl
      · subst hjl
        have hx : 0 ≤ xij (C i) (C j) a y := xij_nonneg (hC i j hil)
        unfold exc; unfold xij at hx; linarith
      · have hl : ‖y - C l‖ ≤ a + ‖y - C j‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub y (C j) (C l)
          have := hC j l hjl
          linarith
        unfold exc; linarith
    have hE0 : 0 ≤ exc (C i) (C l) a y := exc_nonneg (hC i l hil)
    have hb := sig_mem (‖y - C i‖ / R0 a - 1)
    have hEb : exc (C i) (C l) a y * sig (‖y - C i‖ / R0 a - 1)
        ≤ (if j = l then 0 else a) + 2 * ‖y - C j‖ :=
      (mul_le_of_le_one_right hE0 hb.2).trans hE
    have hkl := (kl_bounds (a := a) (by linarith) (by linarith) (by linarith) hRa t0 hT).2
    have hc : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
    have h5 : c0 * (exc (C i) (C l) a y * sig (‖y - C i‖ / R0 a - 1))
        ≤ c0 * ((if j = l then 0 else a) + 2 * tau (R0 a) ‖y - C j‖ + 2 * R0 a + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have h6 : 1500 * c0 * Real.log a ≤ 2000 * c0 * Real.log a := by
      unfold c0; linarith
    simp only [betaO, betaW]
    rw [mul_assoc]
    have h7 : c0 * 2 ≤ 1 := by unfold c0; norm_num
    linarith

/-- The constant of the move of an own electron. -/
def K1 (c : Ch) : ℝ := 1100 + 2 * c.C1 + 6 * c.C3

/-- Move T1: a bad own electron goes to the nucleus next to it. -/
theorem move_own (hn : n ≤ 3) {c : Ch} (h1c : 1 ≤ c.C1) (h3c : 1 ≤ c.C3) {K a : ℝ}
    (h : Big K a) (hK : 0 ≤ K)
    {C : Fin n → E3} (hC : Equi a C) {i j : Fin n} (hij : j ≠ i) (v : Ver n) (hv : v ≠ .lat i)
    (y : E3) (hR : ‖y - C j‖ ≤ mm a) (hx : xij (C i) (C j) a y ≤ 1000) :
    base c C a i v i y ≤ base c C a i v j y + Real.log (a * mm a) + K1 c := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have ha0 : 0 < a := by linarith
  have hm : 3000 ≤ mm a := by linarith
  have hm0 : 0 ≤ mm a := by linarith
  obtain ⟨hR0, hRa⟩ := h.R0_bounds hK
  have hR3 : R0 a = 3 * Real.log a := rfl
  have hd : ‖C j - C i‖ = a := hC j i hij
  have hra : ‖y - C i‖ ≤ a + mm a := by
    have := norm_sub_le_norm_sub_add_norm_sub y (C j) (C i)
    linarith
  obtain ⟨t0, t1, -⟩ := h.tau0 hK (norm_nonneg (y - C i)) (by linarith)
  have s0 := (h.tau0 hK (norm_nonneg (y - C j)) (by linarith)).1
  have hke : ke c a (tau (R0 a) ‖y - C i‖) ≤ 2 * c.C1 + 6 * c.C3 :=
    ke_le ha0 (by linarith) (by linarith) (by linarith) t0 (by linarith) (by linarith)
  have hs := (h.taus (norm_nonneg (y - C i)) (by linarith)).2
  have hb := beta_move h hK hC hij v hv y hR
  -- the interaction with the other nuclei
  set f : Fin n → ℝ := fun l =>
    -Real.log ((1 + xij (C i) (C l) a (star a (C i) y)) / (1 + 2 * a))
      + be a ‖y - C i‖ * ell a (xij (C i) (C l) a y) - cusp ‖y - C l‖ with hf
  have flog : ∀ l, l ≠ i → ∀ s : ℝ, 0 ≤ s → s ≤ xij (C i) (C l) a (star a (C i) y) →
      -Real.log ((1 + xij (C i) (C l) a (star a (C i) y)) / (1 + 2 * a))
        ≤ Real.log ((1 + 2 * a) / (1 + s)) := by
    intro l hl s hs0 hs1
    have hxs : 0 ≤ xij (C i) (C l) a (star a (C i) y) := hs0.trans hs1
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  have febe : ∀ l, l ≠ i → be a ‖y - C i‖ * ell a (xij (C i) (C l) a y)
      ≤ ell a (xij (C i) (C l) a y) := fun l hl =>
    mul_le_of_le_one_left (ell_nonneg hm0 (xij_nonneg (hC i l (Ne.symm hl)))) (sig_mem _).2
  have fj : f j ≤ Real.log a + Real.log (mm a) + 7 := by
    have hx0 : 0 ≤ xij (C i) (C j) a y := xij_nonneg (hC i j (Ne.symm hij))
    have u1 := flog j hij 0 le_rfl (xij_nonneg (hC i j (Ne.symm hij)))
    rw [add_zero, div_one] at u1
    have u2 := (febe j hij).trans (ell_le hm0 hx0)
    have u3 := (cusp_mem (norm_nonneg (y - C j))).1
    have u4 : Real.log (1 + 2 * a) + Real.log (1 + 8 * mm a)
        ≤ Real.log 27 + Real.log a + Real.log (mm a) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by norm_num) ha0.ne', ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : (1 + 2 * a) * (1 + 8 * mm a) ≤ (3 * a) * (9 * mm a) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    have u5 : Real.log 27 ≤ 7 := by
      have h32 := Real.log_le_log (show (0 : ℝ) < 27 by norm_num)
        (show (27 : ℝ) ≤ 2 ^ 5 by norm_num)
      rw [Real.log_pow] at h32
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast at h32
      linarith
    simp only [hf]
    linarith
  have fo : ∀ l ∈ (Finset.univ.erase i).erase j, f l ≤ 10 := by
    intro l hl
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    obtain ⟨hlj, hli, -⟩ := hl
    have hRl : a - mm a ≤ ‖y - C l‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (C l) y (C j)
      rw [norm_sub_rev (C l) y] at this
      have := hC l j hlj
      linarith
    have hxl : a - 2 * mm a ≤ xij (C i) (C l) a y := by unfold xij; linarith
    have hxs := hxl.trans (xij_le_star (C i) (C l) y a)
    have u1 := flog l hli (a / 2) (by linarith) (by linarith)
    have u1' : Real.log ((1 + 2 * a) / (1 + a / 2)) ≤ 3 := by
      have hp : 0 < (1 + 2 * a) / (1 + a / 2) := div_pos (by linarith) (by linarith)
      have : (1 + 2 * a) / (1 + a / 2) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith [Real.log_le_sub_one_of_pos hp]
    have u2 : ell a (xij (C i) (C l) a y) ≤ 1 := by
      have hxa : 8 * mm a ≤ 1 + xij (C i) (C l) a y := by linarith
      have hp : 0 < 1 + xij (C i) (C l) a y := by linarith
      have hq : 8 * mm a / (1 + xij (C i) (C l) a y) ≤ 1 := by
        rw [div_le_one hp]; exact hxa
      have hq0 : 0 ≤ 8 * mm a / (1 + xij (C i) (C l) a y) := div_nonneg (by linarith) hp.le
      unfold ell
      linarith [Real.log_le_sub_one_of_pos
        (show 0 < 1 + 8 * mm a / (1 + xij (C i) (C l) a y) by linarith)]
    have u3 := (cusp_mem (norm_nonneg (y - C l))).1
    have u4 := febe l hli
    simp only [hf]
    linarith
  have hsum : ∑ l ∈ Finset.univ.erase i, f l ≤ Real.log a + Real.log (mm a) + 17 := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ f hj]
    have hcard : ((Finset.univ.erase i).erase j).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    have := Finset.sum_le_card_nsmul _ f 10 fo
    rw [nsmul_eq_mul] at this
    have hc : (((Finset.univ.erase i).erase j).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  -- the other nuclei seen from the nucleus `j`
  have hcQ : ∑ l ∈ Finset.univ.erase j, cusp ‖y - C l‖ ≤ 2 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase j) (fun l => cusp ‖y - C l‖) (1 / 2)
      fun l _ => (cusp_mem (norm_nonneg _)).2
    rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin] at this
    have hc : ((n - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n - 1 ≤ 2 by omega)
    linarith
  have hC1 : 0 ≤ c.C1 * tau (R0 a) ‖y - C j‖ / a := div_nonneg (mul_nonneg (by linarith) s0) ha0.le
  unfold base
  rw [ite_eq_left rfl, ite_eq_right hij, Real.log_mul ha0.ne' (by positivity)]
  unfold logO logQ K1
  rw [← hf]
  unfold xij at hx
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  linarith

/-- The lower bound of the factor of an electron next to its own nucleus. -/
theorem own_ge {c : Ch} (h1c : 1 ≤ c.C1) (h3c : 1 ≤ c.C3) {K a : ℝ} (hn : n ≤ 3)
    (h : Big K a) (hK : 0 ≤ K)
    {C : Fin n → E3} (hC : Equi a C) (i : Fin n) (v : Ver n) (hv : v ≠ .lat i)
    (y : E3) (hr : ‖y - C i‖ < a / 4) :
    -‖y - C i‖ - 1 ≤ base c C a i v i y := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have ha0 : 0 < a := by linarith
  have hm0 : 0 ≤ mm a := mm_nonneg ha0.le
  have t0 := (h.tau0 hK (norm_nonneg (y - C i)) (by linarith)).1
  have hke : 0 ≤ ke c a (tau (R0 a) ‖y - C i‖) :=
    ke_nonneg ha0.le (by linarith) (by linarith) t0
  have hs := (h.taus (norm_nonneg (y - C i)) (by linarith)).1
  have hb := betaO_nonneg h hK hC i v hv y (by linarith)
  have hsum : ∑ _l ∈ Finset.univ.erase i, (-(1 / 2) : ℝ) ≤ ∑ l ∈ Finset.univ.erase i,
      (-Real.log ((1 + xij (C i) (C l) a (star a (C i) y)) / (1 + 2 * a))
        + be a ‖y - C i‖ * ell a (xij (C i) (C l) a y) - cusp ‖y - C l‖) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hli : l ≠ i := (Finset.mem_erase.1 hl).1
    have hd := hC i l (Ne.symm hli)
    have x0 : 0 ≤ xij (C i) (C l) a (star a (C i) y) := xij_nonneg hd
    have x2 : xij (C i) (C l) a (star a (C i) y) ≤ 2 * a := by
      have := norm_sub_le_norm_sub_add_norm_sub (star a (C i) y) (C i) (C l)
      unfold xij; linarith
    have u1 : Real.log ((1 + xij (C i) (C l) a (star a (C i) y)) / (1 + 2 * a)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (by linarith) (by linarith))
        (by rw [div_le_one (by linarith)]; linarith)
    have u2 : 0 ≤ be a ‖y - C i‖ * ell a (xij (C i) (C l) a y) :=
      mul_nonneg (sig_mem _).1 (ell_nonneg hm0 (xij_nonneg hd))
    have u3 := (cusp_mem (norm_nonneg (y - C l))).2
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] at hsum
  have hc : ((n - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n - 1 ≤ 2 by omega)
  unfold base
  rw [ite_eq_left rfl]
  unfold logO
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  linarith

/-- Upper and lower bound of the factor of an electron at a wrong nucleus. -/
theorem wrong_bounds {c : Ch} (h1c : 1 ≤ c.C1) {K a : ℝ} (hn : n ≤ 3)
    (h : Big K a) (hK : 0 ≤ K)
    (C : Fin n → E3) {i j : Fin n} (hij : j ≠ i) (v : Ver n) (y : E3)
    (hr : ‖y - C j‖ ≤ 5 * a / 4) :
    -a - ‖y - C j‖ - 1 ≤ base c C a i v j y ∧
      base c C a i v j y ≤ -a - ‖y - C j‖ + 2 * c.C1 + a / 1000 := by
  have h1 := h.a_ge
  have h2 := h.log_ge
  have h3 := h.log_m
  have h4 := h.m_le
  have h5 := h.log_a
  have ha0 : 0 < a := by linarith
  obtain ⟨hR0, hRa⟩ := h.R0_bounds hK
  obtain ⟨t0, t1, -⟩ := h.tau0 hK (norm_nonneg (y - C j)) (by linarith)
  have t2 : tau (R0 a) ‖y - C j‖ ≤ 2 * a := by
    have : max (‖y - C j‖ - R0 a) 0 ≤ 5 * a / 4 := max_le (by linarith) (by linarith)
    linarith
  have hb0 := betaW_nonneg h hK C j v y (by linarith)
  have hb1 := betaW_le h hK C j v y hr
  have u0 : 0 ≤ ∑ l ∈ Finset.univ.erase j, cusp ‖y - C l‖ :=
    Finset.sum_nonneg fun l _ => (cusp_mem (norm_nonneg _)).1
  have u1 : ∑ l ∈ Finset.univ.erase j, cusp ‖y - C l‖ ≤ 1 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase j) (fun l => cusp ‖y - C l‖) (1 / 2)
      fun l _ => (cusp_mem (norm_nonneg _)).2
    rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin] at this
    have hc : ((n - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n - 1 ≤ 2 by omega)
    linarith
  have q0 : 0 ≤ c.C1 * tau (R0 a) ‖y - C j‖ / a := div_nonneg (mul_nonneg (by linarith) t0) ha0.le
  have q1 : c.C1 * tau (R0 a) ‖y - C j‖ / a ≤ 2 * c.C1 := by
    rw [div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ c.C1 by linarith)
    linarith
  unfold base
  rw [ite_eq_right hij]
  unfold logQ
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  constructor <;> linarith

/-- Moves T2 and T3: a wrong electron near a nucleus goes there, with an exponential gain. -/
theorem move_wrong (hn : n ≤ 3) {c : Ch} (h1c : 1 ≤ c.C1) (h3c : 1 ≤ c.C3) {K a : ℝ}
    (h : Big K a) (hK : 100 * c.C1 + 100 ≤ K)
    {C : Fin n → E3} (hC : Equi a C) {i j l : Fin n} (hij : j ≠ i) (hlj : l ≠ j)
    (v : Ver n) (hv : v ≠ .lat i) (y : E3) (hr : ‖y - C l‖ < a / 4) :
    base c C a i v j y + a / 3 ≤ base c C a i v l y := by
  have h1 := h.a_ge
  have h5 := h.log_a
  have h2 := h.log_ge
  have hK0 : 0 ≤ K := by linarith
  have hd : ‖C j - C l‖ = a := hC j l (Ne.symm hlj)
  have hj1 : a - ‖y - C l‖ ≤ ‖y - C j‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (C j) y (C l)
    rw [norm_sub_rev (C j) y] at this
    linarith
  have hj2 : ‖y - C j‖ ≤ ‖y - C l‖ + a := by
    have := norm_sub_le_norm_sub_add_norm_sub y (C l) (C j)
    have := norm_sub_rev (C l) (C j)
    linarith
  have hj := (wrong_bounds h1c hn h hK0 C hij v y (by linarith)).2
  by_cases hli : l = i
  · subst hli
    have hl := own_ge h1c h3c hn h hK0 hC l v hv y hr
    linarith
  · have hl := (wrong_bounds h1c hn h hK0 C (i := i) hli v y (by linarith)).1
    linarith

end Chan
end Results.Exchange

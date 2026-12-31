import Results.Exchange.Channels.Sitting
import Results.Exchange.Channels.Covering

/-! One electron in Proposition 10: its slope and its residual (part of package B14). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- What the packages B13 and B7 say at one large `a`. -/
structure Local (c : Ch) (Cb a : ℝ) (C : Fin n → E3) : Prop where
  good : ∀ k ≤ n, ∀ i, ∀ v ≠ Ver.lat i, ∀ y : E3, (∀ l, y ≠ C l) → R0 a ≤ ‖y - C i‖ →
    goodO C a i y → 1 / 2 * slO c a k v (tau (R0 a) ‖y - C i‖) ≤ rho C (logO c C a k i v) y
  bad : ∀ k ≤ n, ∀ i, ∀ v ≠ Ver.lat i, ∀ y : E3, (∀ l, y ≠ C l) → ¬ goodO C a i y →
    -Cb ≤ rho C (logO c C a k i v) y
  wrong : ∀ k ≤ n, ∀ (j : Fin n) (v : Ver n) (y : E3), (∀ l, y ≠ C l) →
    -Cb ≤ rho C (logQ c C a k j v) y ∧
      ((∀ l, l ≠ j → 1 ≤ ‖y - C l‖) →
        -(∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖)
          + slW c a k v (tau (R0 a) ‖y - C j‖) * (3 / 4 * wR (R0 a) ‖y - C j‖ - cR (R0 a))
          ≤ rho C (logQ c C a k j v) y)
  smooth : ∀ (k : ℕ) (i : Fin n) (v : Ver n) (y : E3), (∀ l, y ≠ C l) →
    ContDiffAt ℝ 2 (logO c C a k i v) y ∧ ContDiffAt ℝ 2 (logQ c C a k i v) y
  slope : ∀ k ≤ n, ∀ (v : Ver n) (t : ℝ), 0 ≤ t →
    (c.C1 / a ≤ slO c a k v t ∧ slO c a k v t ≤ 1 / 6400 ∧
        |deriv (slO c a k v) t| ≤ slO c a k v t / 6400) ∧
      c.C1 / a ≤ slW c a k v t ∧ slW c a k v t ≤ 1 / 6400 ∧
        |deriv (slW c a k v) t| ≤ slW c a k v t / 6400

/-- The numerical conditions on `a` beyond `Big`. -/
structure Large (M a : ℝ) : Prop where
  a_ge : 500000 ≤ a
  log_ge : 1920000 ≤ Real.log a
  sixtieth : 2400 ≤ a ^ (1 / 60 : ℝ)
  A0_le : A0 a ≤ 1 / (8 * a)
  mid : 72 * Real.log a / a ^ 2 + 3 * (1 / a) ^ 3 ≤ A0 a / 10
  exp : M ≤ Real.exp (a / 4) * (A0 a / 2)

/-- `A_0 > 0`. -/
theorem A0_pos {a : ℝ} (ha : 0 < a) : 0 < A0 a := Real.rpow_pos_of_pos ha _

/-- `c_{R_s} ≤ 1/300`. -/
theorem cR_Rs {M a : ℝ} (h : Large M a) : cR (Rs a) ≤ 1 / 300 := by
  have ha0 : 0 < a := by linarith [h.a_ge]
  have h1 := (cR_mem (Rs a)).2
  have e : Real.exp (-Rs a) = (a ^ (1 / 60 : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.rpow_def_of_pos ha0]
    unfold Rs
    congr 2
    ring
  have h2 : (a ^ (1 / 60 : ℝ))⁻¹ ≤ (2400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h.sixtieth
  rw [e] at h1
  linarith

/-- `c_{R_0} ≤ 1/a`. -/
theorem cR_R0 {a : ℝ} (ha : 8 ≤ a) : cR (R0 a) ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  have h1 := (cR_mem (R0 a)).2
  have e : Real.exp (-R0 a) = (1 / a) ^ 3 := by
    unfold R0
    rw [Real.exp_neg, one_div, inv_pow]
    congr 1
    rw [show (3 : ℝ) * Real.log a = (3 : ℕ) * Real.log a by norm_num, Real.exp_natCast_mul,
      Real.exp_log ha0]
  rw [e] at h1
  have h2 : 8 * (1 / a) ^ 3 ≤ 1 / a := by
    have : 8 * (1 / a) ^ 3 = 1 / a * (8 / a ^ 2) := by ring
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

/-- The derivative of `log P` for `0 ≤ t ≤ a²`. -/
theorem deriv_logP_ge {a t : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (t0 : 0 ≤ t) (ta : t ≤ a ^ 2) :
    1 / (4 * (20000 * n + t)) ≤ deriv (fun t => Real.log (Pch n a t)) t := by
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have q0 : 0 ≤ t / a ^ 2 := by positivity
  have q1 : t / a ^ 2 ≤ 1 := (div_le_one (by positivity)).2 ta
  have h1 : HasDerivAt (fun t : ℝ => 1 + t / a ^ 2) (1 / a ^ 2) t :=
    ((hasDerivAt_id t).div_const (a ^ 2)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => t / (1 + t / a ^ 2)) (1 / (1 + t / a ^ 2) ^ 2) t := by
    refine ((hasDerivAt_id t).div h1 (by positivity : (1 : ℝ) + t / a ^ 2 ≠ 0)).congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt (Pch n a) (1 / (1 + t / a ^ 2) ^ 2 / (20000 * n)) t := by
    unfold Pch
    exact (h2.div_const _).const_add 1
  have P1 := one_le_Pch (n := n) (a := a) t0
  rw [(h3.log (by linarith : (0 : ℝ) < Pch n a t).ne').deriv]
  have T : t / (1 + t / a ^ 2) ≤ t := div_le_self t0 (le_add_of_nonneg_right q0)
  have T0 : 0 ≤ t / (1 + t / a ^ 2) := by positivity
  have e : 1 / (1 + t / a ^ 2) ^ 2 / (20000 * n) / Pch n a t
      = 1 / (1 + t / a ^ 2) ^ 2 / (20000 * n + t / (1 + t / a ^ 2)) := by
    have : (20000 : ℝ) * n ≠ 0 := by positivity
    rw [div_div]
    congr 1
    unfold Pch
    rw [mul_add, mul_one, mul_div_cancel₀ _ this]
  rw [e]
  have s : (1 : ℝ) / 4 ≤ 1 / (1 + t / a ^ 2) ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have d : (1 : ℝ) / (4 * (20000 * n + t)) = 1 / 4 / (20000 * n + t) := by rw [div_div]
  rw [d]
  exact div_le_div₀ (by positivity) s (by positivity) (by linarith)

/-- The parts of the slope `κ'` of an own electron. -/
theorem slO_parts {c : Ch} {a t : ℝ} (ha : 0 < a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3)
    (_hm : 0 ≤ mm a) (hR : 0 < R0 a) (k : ℕ) (v : Ver n) (t0 : 0 ≤ t)
    (hd : 0 ≤ deriv (fun t => Real.log (Pch n a t)) t) :
    ke1 c a t ≤ slO c a k v t ∧ k * deriv (fun t => Real.log (Pch n a t)) t ≤ slO c a k v t := by
  have ke0 : 0 ≤ ke1 c a t := by
    have := (sig_mem ((t + R0 a - a + 3 * mm a) / mm a)).1
    unfold ke1
    positivity
  have kd : 0 ≤ (k : ℝ) * deriv (fun t => Real.log (Pch n a t)) t :=
    mul_nonneg (Nat.cast_nonneg _) hd
  have hc : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
  unfold slO
  cases v with
  | plain => constructor <;> simp only <;> linarith
  | front => constructor <;> simp only <;> linarith
  | lat l =>
    have : 0 < t + R0 a := by linarith
    have : 0 ≤ kl1 a t :=
      mul_nonneg (mul_nonneg (by norm_num) hc) (add_nonneg (by positivity) (by positivity))
    constructor <;> simp only <;> linarith

/-- The part of the slope `κ'` of a wrong electron that comes from `P`. -/
theorem slW_parts {c : Ch} {a t : ℝ} (ha : 0 < a) (h1 : 0 ≤ c.C1) (k : ℕ) (v : Ver n) :
    k * deriv (fun t => Real.log (Pch n a t)) t ≤ slW c a k v t := by
  have hc : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
  have : 0 ≤ c.C1 / a := div_nonneg h1 ha.le
  unfold slW
  cases v with
  | plain => simp only; linarith
  | front => simp only; linarith
  | lat l => simp only; linarith

/-- The exponent of electron `i` in the channel `α`. -/
def gex (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n)
    (y : E3) : ℝ :=
  if α i = i then logO c C a (nw α) i (v i) y else logQ c C a (nw α) (α i) (v i) y

/-- The slope `κ'` of electron `i` in the channel `α`. -/
def kslope (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (x : Pos n)
    (α : Fin n → Fin n) (i : Fin n) : ℝ :=
  if α i = i then slO c a (nw α) (v i) (tau (R0 a) ‖x i - C (α i)‖)
  else slW c a (nw α) (v i) (tau (R0 a) ‖x i - C (α i)‖)

/-- Electron `i` is good for the channel `α`. -/
def goodE (C : Fin n → E3) (a : ℝ) (x : Pos n) (α : Fin n → Fin n) (i : Fin n) : Prop :=
  (α i = i → goodO C a i (x i)) ∧ (α i ≠ i → ∀ l, l ≠ α i → a / 4 ≤ ‖x i - C l‖)

/-- `C_1/a ≤ κ' ≤ 1/6400`. -/
theorem kslope_bounds {c : Ch} {Cb a : ℝ} {C : Fin n → E3} (L : Local c Cb a C)
    (v : Fin n → Ver n) (x : Pos n) (α : Fin n → Fin n) (i : Fin n) :
    c.C1 / a ≤ kslope c C a v x α i ∧ kslope c C a v x α i ≤ 1 / 6400 := by
  have t0 : 0 ≤ tau (R0 a) ‖x i - C (α i)‖ := tau_nonneg _ (norm_nonneg _)
  obtain ⟨⟨a1, a2, -⟩, b1, b2, -⟩ := L.slope (nw α) (nw_le α) (v i) _ t0
  unfold kslope
  split_ifs
  · exact ⟨a1, a2⟩
  · exact ⟨b1, b2⟩

/-- A sum of at most two terms `1/‖y - C l‖` with `‖y - C l‖ ≥ a/4`. -/
theorem sum_inv_le {a : ℝ} (ha : 0 < a) (hn : n ≤ 3) {C : Fin n → E3} (y : E3) (j : Fin n)
    (h : ∀ l, l ≠ j → a / 4 ≤ ‖y - C l‖) :
    ∑ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖ ≤ 8 / a := by
  have each : ∀ l ∈ Finset.univ.erase j, 1 / ‖y - C l‖ ≤ 4 / a := by
    intro l hl
    have := one_div_le_one_div_of_le (by positivity) (h l (Finset.mem_erase.1 hl).1)
    rwa [one_div_div] at this
  have := Finset.sum_le_card_nsmul _ _ _ each
  rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin] at this
  have hc : ((n - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n - 1 ≤ 2 by omega)
  have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 / a by positivity)
  have e : 2 * (4 / a) = 8 / a := by ring
  linarith

/-- The facts on the residual of one electron. -/
theorem electron {c : Ch} {Cb K M a : ℝ} {C : Fin n → E3} (hn : n ≤ 3) (L : Local c Cb a C)
    (h : Big K a) (hl : Large M a) (h1c : 1 ≤ c.C1) (hC : Equi a C)
    {v : Fin n → Ver n} (hv : Vok v) {x : Pos n} (hx : ∀ i l, x i ≠ C l)
    (α : Fin n → Fin n) (i : Fin n) :
    -max Cb 1 ≤ rho C (gex c C a v α i) (x i) ∧
    (goodE C a x α i → R0 a ≤ ‖x i - C (α i)‖ →
      kslope c C a v x α i / 2 - 9 / a ≤ rho C (gex c C a v α i) (x i)) ∧
    (goodE C a x α i → ‖x i - C (α i)‖ < R0 a → -(9 / a) ≤ rho C (gex c C a v α i) (x i)) ∧
    (α i = i → ‖x i - C i‖ < R0 a →
      -(∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖) - (1 / a) ^ 3
        + A0 a * (7 / 10 * wR (Rs a) ‖x i - C i‖ - cR (Rs a))
        ≤ rho C (gex c C a v α i) (x i)) := by
  have a1 := hl.a_ge
  have ha0 : 0 < a := by linarith
  have hk : nw α ≤ n := nw_le α
  have h9 : 9 / a ≤ 1 := (div_le_one ha0).2 (by linarith)
  have h90 : 0 ≤ 9 / a := by positivity
  have hR0 : R0 a = 3 * Real.log a := rfl
  have hRa : R0 a ≤ a / 2 := by
    have := h.log_a
    have := h.log_ge
    have k0 : 0 ≤ K ∨ K < 0 := le_or_gt 0 K
    have := Real.log_le_sub_one_of_pos (show 0 < a / 100 by positivity)
    rw [Real.log_div ha0.ne' (by norm_num)] at this
    have l100 : Real.log 100 ≤ 7 := by
      have h27 := Real.log_le_log (show (0 : ℝ) < 100 by norm_num)
        (show (100 : ℝ) ≤ 2 ^ 7 by norm_num)
      rw [Real.log_pow] at h27
      have := Real.log_two_lt_d9
      push_cast at h27
      linarith
    linarith
  have hcR : cR (R0 a) ≤ 1 / a := cR_R0 (by linarith)
  have hcR0 := (cR_mem (R0 a)).1
  have hk' := kslope_bounds L v x α i
  have k0 : 0 ≤ kslope c C a v x α i := le_trans (div_nonneg (by linarith) ha0.le) hk'.1
  -- an own electron that sits
  have sit : α i = i → ‖x i - C i‖ < R0 a →
      -(∑ j ∈ Finset.univ.erase i, 1 / ‖x i - C j‖) - (1 / a) ^ 3
        + A0 a * (7 / 10 * wR (Rs a) ‖x i - C i‖ - cR (Rs a))
        ≤ rho C (logO c C a (nw α) i (v i)) (x i) := by
    intro _ hr
    exact sitting_sharp c h hC (nw α) i (v i) (x i) (hx i) hr
      (L.smooth (nw α) i (v i) (x i) (hx i)).1 fun t t0 => by
        obtain ⟨⟨u1, u2, u3⟩, -⟩ := L.slope (nw α) hk (v i) t t0
        exact ⟨le_trans (div_nonneg (by linarith) ha0.le) u1, u2, u3⟩
  have sit9 : α i = i → ‖x i - C i‖ < R0 a →
      -(9 / a) ≤ rho C (logO c C a (nw α) i (v i)) (x i) := by
    intro hi hr
    have u := sit hi hr
    have far : ∀ l, l ≠ i → a / 4 ≤ ‖x i - C l‖ := by
      intro l hli
      have t := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C l)
      rw [norm_sub_rev (C i) (x i), hC i l (Ne.symm hli)] at t
      linarith
    have s1 := sum_inv_le ha0 hn (x i) i far
    have w0 := (wR_mem (Rs a) ‖x i - C i‖).1
    have cs := cR_Rs hl
    have cs0 := (cR_mem (Rs a)).1
    have A0p := A0_pos ha0
    have A8 := hl.A0_le
    have Aw : -(1 / (8 * a)) ≤ A0 a * (7 / 10 * wR (Rs a) ‖x i - C i‖ - cR (Rs a)) := by
      have p : 0 ≤ A0 a * (7 / 10 * wR (Rs a) ‖x i - C i‖) :=
        mul_nonneg A0p.le (mul_nonneg (by norm_num) w0)
      have q : A0 a * cR (Rs a) ≤ A0 a := mul_le_of_le_one_right A0p.le (by linarith)
      rw [mul_sub]
      linarith
    have c3 : (1 / a) ^ 3 ≤ 1 / (8 * a) := by
      have e : (1 / a) ^ 3 = 1 / (8 * a) * (8 / a ^ 2) := by field_simp
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      nlinarith
    have e : 9 / a = 8 / a + 8 * (1 / (8 * a)) := by field_simp; ring
    linarith [show 0 ≤ 1 / (8 * a) by positivity]
  by_cases hi : α i = i
  · have eg : gex c C a v α i = logO c C a (nw α) i (v i) := by
      funext y; unfold gex; rw [ite_eq_left hi]
    have ek : kslope c C a v x α i = slO c a (nw α) (v i) (tau (R0 a) ‖x i - C i‖) := by
      unfold kslope; rw [ite_eq_left hi, hi]
    rw [eg]
    refine ⟨?_, ?_, ?_, fun _ hr => sit hi hr⟩
    · rcases lt_or_ge ‖x i - C i‖ (R0 a) with hr | hr
      · have := sit9 hi hr
        linarith [le_max_right Cb 1]
      · by_cases g : goodO C a i (x i)
        · have := L.good (nw α) hk i (v i) (hv i) (x i) (hx i) hr g
          rw [← ek] at this
          linarith [le_max_right Cb 1]
        · have := L.bad (nw α) hk i (v i) (hv i) (x i) (hx i) g
          linarith [le_max_left Cb 1]
    · intro g hr
      rw [hi] at hr
      have := L.good (nw α) hk i (v i) (hv i) (x i) (hx i) hr (g.1 hi)
      rw [← ek] at this
      linarith
    · intro _ hr
      rw [hi] at hr
      exact sit9 hi hr
  · have eg : gex c C a v α i = logQ c C a (nw α) (α i) (v i) := by
      funext y; unfold gex; rw [ite_eq_right hi]
    have ek : kslope c C a v x α i
        = slW c a (nw α) (v i) (tau (R0 a) ‖x i - C (α i)‖) := by
      unfold kslope; rw [ite_eq_right hi]
    rw [eg]
    have w := L.wrong (nw α) hk (α i) (v i) (x i) (hx i)
    have main : goodE C a x α i →
        -(8 / a) + kslope c C a v x α i
            * (3 / 4 * wR (R0 a) ‖x i - C (α i)‖ - cR (R0 a))
          ≤ rho C (logQ c C a (nw α) (α i) (v i)) (x i) := by
      intro g
      have far := g.2 hi
      have u := w.2 fun l hl => le_trans (by linarith) (far l hl)
      rw [← ek] at u
      have := sum_inv_le ha0 hn (x i) (α i) far
      linarith
    have kc : kslope c C a v x α i * cR (R0 a) ≤ 1 / a :=
      (mul_le_of_le_one_left hcR0 (by linarith [hk'.2])).trans hcR
    have e : 9 / a = 8 / a + 1 / a := by ring
    refine ⟨by linarith [w.1, le_max_left Cb 1], ?_, ?_, fun q => absurd q hi⟩
    · intro g hr
      have u := main g
      have e1 : wR (R0 a) ‖x i - C (α i)‖ = 1 := by
        unfold wR
        exact min_eq_left (Real.one_le_exp (by linarith))
      rw [e1, mul_sub, mul_one] at u
      linarith
    · intro g _
      have u := main g
      have w0 := (wR_mem (R0 a) ‖x i - C (α i)‖).1
      have p : 0 ≤ kslope c C a v x α i * (3 / 4 * wR (R0 a) ‖x i - C (α i)‖) :=
        mul_nonneg k0 (mul_nonneg (by norm_num) w0)
      rw [mul_sub] at u
      linarith

end Chan
end Results.Exchange

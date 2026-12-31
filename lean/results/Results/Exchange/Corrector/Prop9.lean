import Results.Exchange.Corrector.Sum

/-! Proposition 9 for one large `a`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Cor

variable {n : ℕ} {a u A CB : ℝ}

/-- `cR (Rs a)` is small. -/
theorem cR_Rs (F : 10000 ≤ Real.log a) : cR (Rs a) ≤ 1 / 20 := by
  have hRs : 160 ≤ Rs a := by unfold Rs; linarith
  refine (cR_bounds (by linarith)).2.trans ?_
  have h1 := Real.add_one_le_exp (Rs a)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- `16 a⁻³` is much smaller than `A₀`. -/
theorem small_cube (ha : 1000 ≤ a) : 16 / a ^ 3 ≤ A0 a / 10 := by
  have ha0 : 0 < a := by linarith
  have h1 : (a ^ 2)⁻¹ ≤ A0 a := by
    unfold A0
    rw [← Real.rpow_natCast a 2, ← Real.rpow_neg ha0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 16 / a ^ 3 ≤ (a ^ 2)⁻¹ / 10 := by
    have e : (a ^ 2)⁻¹ / 10 = a / 10 / a ^ 3 := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Proposition 9 at one point. -/
theorem prop9 (hn : n = 2 ∨ n = 3) (F : Fine a u (200 * CB) A) (hCB : 1 ≤ CB) {K : ℝ}
    {C : Fin n → E3} (hC : Equi a C) {δ : ℝ} (hδ : |δ| ≤ A0 a / 1000) {p q : Fin n}
    (hpq : p ≠ q) {x : Pos n} (hx : x ∈ Df C a K p q) (hs : x ∉ sing C) (hK : x ∉ Ks C a)
    (H8 : |Wpot C a x + Lc C (hfun C a p q) x| ≤ A0 a / 50 + CB * (Bone a ‖x p - C p‖ ‖x p - C q‖
        + Bone a ‖x q - C q‖ ‖x q - C p‖ + Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖
          (‖x q - x p‖ + slab C a p q x))) :
    A0 a / 4 ≤ Wpot C a x - δ
        + Lc C (fun x => hfun C a p q x + Kcor (200 * CB) C a p q x) x ∧
    Wpot C a x - δ + Lc C (fun x => hfun C a p q x - Kcor (200 * CB) C a p q x) x
      ≤ -(A0 a / 4) := by
  obtain ⟨ha, hR0, hR, hRL, hmL, ham, hL0, hm7, hL7⟩ := F.facts
  have hlg := F.lg
  obtain ⟨_, ex1, ex2, far1, far2, _⟩ := hx
  have hxC : ∀ i j, x i ≠ C j := fun i j h => hs (Or.inl ⟨i, j, h⟩)
  have hxx : ∀ i j, i ≠ j → x i ≠ x j := fun i j h h' => hs (Or.inr ⟨i, j, h, h'⟩)
  have cpq : ‖C p - C q‖ = a := hC p q hpq
  have cqp : ‖C q - C p‖ = a := hC q p hpq.symm
  set C5 := 200 * CB with hC5
  -- the two moving electrons
  set zp := star a (C q) (x q) with hzp
  set zq := star a (C p) (x p) with hzq
  set tp := tau (R0 a) ‖x q - C q‖ with htp
  set tq := tau (R0 a) ‖x p - C p‖ with htq
  have Ep : Elec a tp (C p) (C q) zp (x p) :=
    mk_elec F cpq (hxC p p) (hxx p q hpq) ex1 ex2 far1 far2
  have Eq : Elec a tq (C q) (C p) zq (x q) :=
    mk_elec F cqp (hxC q q) (hxx q p hpq.symm) ex2 ex1 far2 far1
  obtain ⟨Kp, Hp, gainp⟩ := electron_gain Ep F
  obtain ⟨Kq, Hq, gainq⟩ := electron_gain Eq F
  -- the split
  let f : Fin n → E3 → ℝ := fun i => if i = p then Hone a (C p) (C q) zp tp
    else if i = q then Hone a (C q) (C p) zq tq else fun _ => 0
  let g : Fin n → E3 → ℝ := fun i => if i = p then Kone C5 a (C p) (C q) zp
    else if i = q then Kone C5 a (C q) (C p) zq else fun w => A0 a * tau (Rs a) ‖w - C i‖
  have hqp : q ≠ p := hpq.symm
  have fp : f p = Hone a (C p) (C q) zp tp := ite_eq_left rfl
  have fq : f q = Hone a (C q) (C p) zq tq := (ite_eq_right hqp).trans (ite_eq_left rfl)
  have gp : g p = Kone C5 a (C p) (C q) zp := ite_eq_left rfl
  have gq : g q = Kone C5 a (C q) (C p) zq := (ite_eq_right hqp).trans (ite_eq_left rfl)
  have f3 : ∀ i, i ≠ p → i ≠ q → f i = fun _ => 0 := fun i h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have g3 : ∀ i, i ≠ p → i ≠ q → g i = fun w => A0 a * tau (Rs a) ‖w - C i‖ := fun i h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have axq : ax C a p q = a⁻¹ • (C q - C p) := rfl
  have neg_ax : a⁻¹ • (C p - C q) = -(ax C a p q) := by
    rw [axq, ← smul_neg, neg_sub]
  have hf : ∀ i v, hfun C a p q (Function.update x i v)
      = f i v + (hfun C a p q x - f i (x i)) := by
    intro i v
    have logs : ∀ (y z : E3), Real.log (frep (‖z - y‖ + ⟪z - y, a⁻¹ • (C q - C p)⟫_ℝ)
        / frep (2 * a)) = Real.log (frep (‖z - y‖ + ⟪z - y, a⁻¹ • (C q - C p)⟫_ℝ))
          - Real.log (frep (2 * a)) := by
      intro y z
      have h1 := one_le_frep (X_nonneg (norm_axis ha cpq) (z - y))
      have h2 := one_le_frep (show 0 ≤ 2 * a by linarith)
      exact Real.log_div (by positivity) (by positivity)
    have xlog : ∀ (c c' y : E3), ‖c - c'‖ = a →
        Real.log ((1 + xij c c' a y) / (1 + 2 * a))
          = Real.log (1 + xij c c' a y) - Real.log (1 + 2 * a) := by
      intro c c' y hc
      have h1 : 0 ≤ xij c c' a y := by
        have h := norm_sub_le_norm_sub_add_norm_sub y c' c
        rw [norm_sub_rev c' c, hc] at h
        unfold xij; linarith
      exact Real.log_div (by positivity) (by positivity)
    by_cases hip : i = p
    · subst hip
      have key : ∀ v, hfun C a i q (Function.update x i v)
          = Hone a (C i) (C q) zp tp v + (-Real.log (frep (2 * a)) + Real.log (1 + 2 * a)
            - Real.log ((1 + xij (C q) (C i) a zp) / (1 + 2 * a))) := by
        intro v
        have eu : Function.update x i v q = x q := Function.update_of_ne hqp _ _
        have es : Function.update x i v i = v := Function.update_self _ _ _
        unfold hfun Hone xiS slab ti stars
        rw [eu, es, ← hzp, ← htp, axq, logs, xlog _ _ _ cpq]
        ring
      have e2 := key (x i)
      rw [Function.update_eq_self] at e2
      rw [fp, key v, e2]
      ring
    by_cases hiq : i = q
    · subst hiq
      have key : ∀ v, hfun C a p i (Function.update x i v)
          = Hone a (C i) (C p) zq tq v + (-Real.log (frep (2 * a)) + Real.log (1 + 2 * a)
            - Real.log ((1 + xij (C p) (C i) a zq) / (1 + 2 * a))) := by
        intro v
        have eu : Function.update x i v p = x p := Function.update_of_ne hpq _ _
        have es : Function.update x i v i = v := Function.update_self _ _ _
        have eX : ‖star a (C i) v - zq‖
              + ⟪star a (C i) v - zq, a⁻¹ • (C i - C p)⟫_ℝ
            = ‖zq - star a (C i) v‖ + ⟪zq - star a (C i) v, a⁻¹ • (C p - C i)⟫_ℝ := by
          rw [norm_sub_rev, neg_ax, inner_neg_right, ← inner_neg_left, neg_sub, ← axq]
        have h1 := logs zq (star a (C i) v)
        rw [eX] at h1
        unfold hfun Hone xiS slab ti stars
        rw [eu, es, ← hzq, ← htq, Fpq_comm, axq, eX, h1, xlog _ _ _ cqp]
        ring
      have e2 := key (x i)
      rw [Function.update_eq_self] at e2
      rw [fq, key v, e2]
      ring
    · have key : ∀ v, hfun C a p q (Function.update x i v) = hfun C a p q x := by
        intro v
        have e1 : Function.update x i v p = x p := Function.update_of_ne (Ne.symm hip) _ _
        have e2 : Function.update x i v q = x q := Function.update_of_ne (Ne.symm hiq) _ _
        unfold hfun xiS slab ti stars
        rw [e1, e2]
      rw [key, f3 i hip hiq]
      ring
  have sumA : ∀ i v, ∑ j, tau (Rs a) ‖Function.update x i v j - C j‖
      = tau (Rs a) ‖v - C i‖ + (∑ j, tau (Rs a) ‖x j - C j‖ - tau (Rs a) ‖x i - C i‖) := by
    intro i v
    have h1 : ∑ j ∈ Finset.univ.erase i, tau (Rs a) ‖Function.update x i v j - C j‖
        = ∑ j ∈ Finset.univ.erase i, tau (Rs a) ‖x j - C j‖ :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1, Function.update_self,
      ← Finset.add_sum_erase Finset.univ (fun j => tau (Rs a) ‖x j - C j‖) (Finset.mem_univ i)]
    ring
  have hg : ∀ i v, Kcor C5 C a p q (Function.update x i v)
      = g i v + (Kcor C5 C a p q x - g i (x i)) := by
    intro i v
    have shift : ∀ k : ℝ, (∀ v, Kcor C5 C a p q (Function.update x i v) = g i v + k) →
        Kcor C5 C a p q (Function.update x i v)
          = g i v + (Kcor C5 C a p q x - g i (x i)) := by
      intro k key
      have e2 := key (x i)
      rw [Function.update_eq_self] at e2
      rw [key v, e2]
      ring
    by_cases hip : i = p
    · subst hip
      refine shift (kc C5 a tp + A0 a * (∑ j, tau (Rs a) ‖x j - C j‖
        - tau (Rs a) ‖x i - C i‖)) fun v => ?_
      have eu : Function.update x i v q = x q := Function.update_of_ne hqp _ _
      have es : Function.update x i v i = v := Function.update_self _ _ _
      unfold Kcor
      rw [sumA, gp]
      unfold Kone slab ti stars
      rw [eu, es, ← hzp, ← htp, axq]
      ring
    by_cases hiq : i = q
    · subst hiq
      refine shift (kc C5 a tq + A0 a * (∑ j, tau (Rs a) ‖x j - C j‖
        - tau (Rs a) ‖x i - C i‖)) fun v => ?_
      have eu : Function.update x i v p = x p := Function.update_of_ne hpq _ _
      have es : Function.update x i v i = v := Function.update_self _ _ _
      have eS : ⟪star a (C i) v - zq, a⁻¹ • (C i - C p)⟫_ℝ
          = ⟪zq - star a (C i) v, a⁻¹ • (C p - C i)⟫_ℝ := by
        rw [neg_ax, inner_neg_right, ← inner_neg_left, neg_sub, ← axq]
      unfold Kcor
      rw [sumA, gq]
      unfold Kone slab ti stars
      rw [eu, es, ← hzq, ← htq, axq, eS]
      ring
    · refine shift (kc C5 a tq + kc C5 a tp
        + (∫ s in (slab C a p q (stars C a x))..a, ks1 C5 a s)
        + A0 a * (∑ j, tau (Rs a) ‖x j - C j‖ - tau (Rs a) ‖x i - C i‖)) fun v => ?_
      have e1 : Function.update x i v p = x p := Function.update_of_ne (Ne.symm hip) _ _
      have e2 : Function.update x i v q = x q := Function.update_of_ne (Ne.symm hiq) _ _
      have es : slab C a p q (stars C a (Function.update x i v))
          = slab C a p q (stars C a x) := by
        unfold slab stars; rw [e1, e2]
      have ep : ti C a p (Function.update x i v) = tq := by unfold ti; rw [e1]
      have eq' : ti C a q (Function.update x i v) = tp := by unfold ti; rw [e2]
      unfold Kcor
      rw [sumA, es, ep, eq', g3 i hip hiq]
      ring
  have third : ∀ i, i ≠ p → i ≠ q → _ := fun i h1 h2 => third_gain F (hxC i i)
  have cf : ∀ i, ContDiffAt ℝ 2 (f i) (x i) := by
    intro i
    by_cases hip : i = p
    · subst hip; rw [fp]; exact Hp
    by_cases hiq : i = q
    · subst hiq; rw [fq]; exact Hq
    rw [f3 i hip hiq]; exact contDiffAt_const
  have cg : ∀ i, ContDiffAt ℝ 2 (g i) (x i) := by
    intro i
    by_cases hip : i = p
    · subst hip; rw [gp]; exact Kp
    by_cases hiq : i = q
    · subst hiq; rw [gq]; exact Kq
    rw [g3 i hip hiq]; exact (third i hip hiq).1
  obtain ⟨S1, S2⟩ := Lc_split C (hfun C a p q) (Kcor C5 C a p q) x f g _ _ hf hg cf cg
  set D := fun i => ⟪‖x i - C i‖⁻¹ • (x i - C i), gradient (g i) (x i)⟫_ℝ
    - 1 / 2 * Laplacian.laplacian (g i) (x i) - ⟪gradient (f i) (x i), gradient (g i) (x i)⟫_ℝ
    with hD
  set Q := fun i => 1 / 2 * ‖gradient (g i) (x i)‖ ^ 2 with hQ
  have Q0 : ∀ i, 0 ≤ Q i := fun i => by rw [hQ]; positivity
  -- the gains
  set base := fun i => A0 a * (9 / 10 * wR (Rs a) ‖x i - C i‖ - cR (Rs a)) with hbase
  set Mp := min 1 (√(‖zp - star a (C p) (x p)‖ * (1 + (‖zp - star a (C p) (x p)‖
    + ⟪zp - star a (C p) (x p), a⁻¹ • (C q - C p)⟫_ℝ))))⁻¹ with hMp
  set Mq := min 1 (√(‖zq - star a (C q) (x q)‖ * (1 + (‖zq - star a (C q) (x q)‖
    + ⟪zq - star a (C q) (x q), a⁻¹ • (C p - C q)⟫_ℝ))))⁻¹ with hMq
  have Mp0 : 0 ≤ Mp := le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _))
  have Mq0 : 0 ≤ Mq := le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _))
  have payp := electron_pay (CB := CB) Ep F (by linarith) rfl Mp0 (min_le_left _ _)
    (min_le_right _ _)
  have payq := electron_pay (CB := CB) Eq F (by linarith) rfl Mq0 (min_le_left _ _)
    (min_le_right _ _)
  set Pp := CB * (Bone a ‖x p - C p‖ ‖x p - C q‖ + if 2 * R0 a ≤ ‖x p - C p‖ then
    (min 2 √(2 * Lam a / ‖x p - C p‖) + 1 / mm a) * Mp else 0) with hPp
  set Pq := CB * (Bone a ‖x q - C q‖ ‖x q - C p‖ + if 2 * R0 a ≤ ‖x q - C q‖ then
    (min 2 √(2 * Lam a / ‖x q - C q‖) + 1 / mm a) * Mq else 0) with hPq
  have Gp : Pp + base p - 8 / a ^ 3 ≤ D p - Q p := by
    have e : D p - Q p = ⟪‖x p - C p‖⁻¹ • (x p - C p),
          gradient (Kone C5 a (C p) (C q) zp) (x p)⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (Kone C5 a (C p) (C q) zp) (x p)
        - ⟪gradient (Hone a (C p) (C q) zp tp) (x p),
          gradient (Kone C5 a (C p) (C q) zp) (x p)⟫_ℝ
        - 1 / 2 * ‖gradient (Kone C5 a (C p) (C q) zp) (x p)‖ ^ 2 := by
      rw [← fp, ← gp]
    rw [e]
    refine le_trans ?_ gainp
    have h' : base p = A0 a * (9 / 10 * wR (Rs a) ‖x p - C p‖ - cR (Rs a)) := rfl
    rw [h']
    linarith only [payp]
  have Gq : Pq + base q - 8 / a ^ 3 ≤ D q - Q q := by
    have e : D q - Q q = ⟪‖x q - C q‖⁻¹ • (x q - C q),
          gradient (Kone C5 a (C q) (C p) zq) (x q)⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (Kone C5 a (C q) (C p) zq) (x q)
        - ⟪gradient (Hone a (C q) (C p) zq tq) (x q),
          gradient (Kone C5 a (C q) (C p) zq) (x q)⟫_ℝ
        - 1 / 2 * ‖gradient (Kone C5 a (C q) (C p) zq) (x q)‖ ^ 2 := by
      rw [← fq, ← gq]
    rw [e]
    refine le_trans ?_ gainq
    have h' : base q = A0 a * (9 / 10 * wR (Rs a) ‖x q - C q‖ - cR (Rs a)) := rfl
    rw [h']
    linarith only [payq]
  have Gr : ∀ i, i ≠ p → i ≠ q → base i ≤ D i - Q i := by
    intro i h1 h2
    have h := (third i h1 h2).2
    have gf : gradient (f i) (x i) = 0 := by
      rw [f3 i h1 h2]; exact gradient_fun_const _ _
    have e : D i - Q i = ⟪‖x i - C i‖⁻¹ • (x i - C i), gradient (g i) (x i)⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (g i) (x i) - 1 / 2 * ‖gradient (g i) (x i)‖ ^ 2 := by
      rw [hD, hQ]
      show ⟪‖x i - C i‖⁻¹ • (x i - C i), gradient (g i) (x i)⟫_ℝ
        - 1 / 2 * Laplacian.laplacian (g i) (x i) - ⟪gradient (f i) (x i), gradient (g i) (x i)⟫_ℝ
        - 1 / 2 * ‖gradient (g i) (x i)‖ ^ 2 = _
      rw [gf, inner_zero_left, sub_zero]
    rw [e, g3 i h1 h2]
    exact h
  -- the sum
  have total : Pp + Pq - 16 / a ^ 3 + ∑ i, base i ≤ ∑ i, (D i - Q i) := by
    have hqm : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hqp, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ base (Finset.mem_univ p), ← Finset.add_sum_erase _ base hqm,
      ← Finset.add_sum_erase _ (fun i => D i - Q i) (Finset.mem_univ p),
      ← Finset.add_sum_erase _ (fun i => D i - Q i) hqm]
    have rest : ∑ i ∈ (Finset.univ.erase p).erase q, base i
        ≤ ∑ i ∈ (Finset.univ.erase p).erase q, (D i - Q i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
      exact Gr i (Finset.mem_erase.1 h2).1 h1
    have e : (16 : ℝ) / a ^ 3 = 8 / a ^ 3 + 8 / a ^ 3 := by ring
    linarith
  have sum_base : A0 a * (3 / 4) ≤ ∑ i, base i := by
    have hA : 0 ≤ A0 a := (Real.rpow_pos_of_pos ha _).le
    have : ∃ i, 2 * Rs a < ‖x i - C i‖ := by
      by_contra h
      exact hK fun i => not_lt.1 fun h' => h ⟨i, h'⟩
    obtain ⟨i0, hi0⟩ := this
    have hRs : 0 ≤ Rs a := by unfold Rs; linarith
    have w1 : wR (Rs a) ‖x i0 - C i0‖ = 1 := by
      unfold wR
      exact min_eq_left (Real.one_le_exp (by linarith))
    have hw : (1 : ℝ) ≤ ∑ i, wR (Rs a) ‖x i - C i‖ := by
      rw [← w1]
      exact Finset.single_le_sum (f := fun i => wR (Rs a) ‖x i - C i‖)
        (fun i _ => le_min zero_le_one (Real.exp_pos _).le) (Finset.mem_univ i0)
    have hn3 : (n : ℝ) ≤ 3 := by
      have : n ≤ 3 := by omega
      exact_mod_cast this
    have e : ∑ i, base i
        = A0 a * (9 / 10 * ∑ i, wR (Rs a) ‖x i - C i‖ - n * cR (Rs a)) := by
      rw [hbase, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have c1 := cR_Rs hlg
    have c2 := mul_le_mul hn3 c1 (cR_bounds (R := Rs a) (by unfold Rs; linarith)).1.le
      (by norm_num)
    linarith
  -- the bound of Proposition 8
  have B_le : CB * (Bone a ‖x p - C p‖ ‖x p - C q‖ + Bone a ‖x q - C q‖ ‖x q - C p‖
      + Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖ (‖x q - x p‖ + slab C a p q x))
      ≤ Pp + Pq := by
    rw [hPp, hPq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have nonneg : ∀ (r M : ℝ), 0 ≤ M → 0 ≤ (if 2 * R0 a ≤ r then
        (min 2 √(2 * Lam a / r) + 1 / mm a) * M else 0) := by
      intro r M hM
      split_ifs
      · refine mul_nonneg (add_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _)) ?_) hM
        exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    have two : Btwo a ‖x p - C p‖ ‖x q - C q‖ ‖x q - x p‖ (‖x q - x p‖ + slab C a p q x)
        ≤ (if 2 * R0 a ≤ ‖x p - C p‖ then
            (min 2 √(2 * Lam a / ‖x p - C p‖) + 1 / mm a) * Mp else 0)
          + (if 2 * R0 a ≤ ‖x q - C q‖ then
            (min 2 √(2 * Lam a / ‖x q - C q‖) + 1 / mm a) * Mq else 0) := by
      unfold Btwo
      by_cases h : 2 * R0 a ≤ ‖x p - C p‖ ∧ 2 * R0 a ≤ ‖x q - C q‖
      · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]
        have far : ∀ (c y : E3), 2 * R0 a ≤ ‖y - c‖ → star a c y = y := by
          intro c y hy
          have h1 := (B_high (a := a) (by linarith) hy).1
          unfold B0 at h1
          unfold star
          rw [h1, one_smul, add_sub_cancel]
        have ep : zp - star a (C p) (x p) = x q - x p := by
          rw [hzp, far _ _ h.2, far _ _ h.1]
        have eq' : zq - star a (C q) (x q) = -(x q - x p) := by
          rw [hzq, far _ _ h.2, far _ _ h.1, neg_sub]
        have sl : slab C a p q x = ⟪x q - x p, a⁻¹ • (C q - C p)⟫_ℝ := rfl
        have m1 : Mp = min 1 (√(‖x q - x p‖ * (1 + (‖x q - x p‖ + slab C a p q x))))⁻¹ := by
          rw [hMp, ep, sl]
        have m2 : Mq = Mp := by
          rw [m1, hMq, eq', norm_neg, neg_ax, inner_neg_neg, sl, axq]
        rw [m2, ← m1]
        have : 0 ≤ 1 / mm a * Mp := mul_nonneg (div_nonneg zero_le_one (by linarith)) Mp0
        linear_combination this
      · rw [ite_eq_right h]
        exact add_nonneg (nonneg _ _ Mp0) (nonneg _ _ Mq0)
    linarith
  -- conclusion
  have hA : 0 ≤ A0 a := (Real.rpow_pos_of_pos ha _).le
  have cube := small_cube (a := a) (by linarith)
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨w1, w2⟩ := abs_le.1 H8
  have upper : ∑ i, (D i - Q i) ≤ ∑ i, (D i + Q i) :=
    Finset.sum_le_sum fun i _ => by linarith [Q0 i]
  constructor
  · rw [S1]; linarith
  · rw [S2]; linarith

end Results.Exchange.Cor

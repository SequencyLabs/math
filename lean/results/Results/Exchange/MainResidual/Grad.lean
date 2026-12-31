import Results.Exchange.MainResidual.Deriv

/-! Gradients of `h` and of the corrector. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The repulsion part of the gradient of `hfun`. -/
def grep (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : E3 :=
  (frep1 (‖x q - x p‖ + slab C a p q x) / frep (‖x q - x p‖ + slab C a p q x)) •
    (‖x q - x p‖⁻¹ • (x q - x p) + ax C a p q)

namespace MR

open scoped InnerProductSpace

/-- A bound for all directional derivatives bounds the gradient. -/
theorem norm_grad_le {u : E3 → ℝ} {y g : E3} {B : ℝ} (hB : 0 ≤ B) (hu : DifferentiableAt ℝ u y)
    (h : ∀ v : E3, ∃ d : ℝ, HasDerivAt (fun s : ℝ => u (y + s • v)) d 0 ∧
      |d - ⟪g, v⟫_ℝ| ≤ B * ‖v‖) : ‖gradient u y - g‖ ≤ B := by
  set w := gradient u y - g with hw
  obtain ⟨d, hd, hb⟩ := h w
  have hl : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h0 : y + (0 : ℝ) • w = y := by rw [zero_smul, add_zero]
  have h2 : HasDerivAt (fun s : ℝ => u (y + s • w)) (fderiv ℝ u y w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hu.hasFDerivAt hl h0.symm
  have e : d - ⟪g, w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [hd.unique h2, ← inner_gradient_left, ← inner_sub_left, ← hw, real_inner_self_eq_norm_sq]
  rw [e, abs_of_nonneg (sq_nonneg _), sq] at hb
  rcases eq_or_lt_of_le (norm_nonneg w) with h1 | h1
  · rwa [← h1]
  · exact le_of_mul_le_mul_right hb h1

/-- The same for the variable of one electron. -/
theorem gradi_le {G : Pos n → ℝ} {x : Pos n} {i : Fin n} {g : E3} {B : ℝ} (hB : 0 ≤ B)
    (hG : DifferentiableAt ℝ G x)
    (h : ∀ v : E3, ∃ d : ℝ, HasDerivAt (fun s : ℝ => G (x + s • (Pi.single i v : Pos n))) d 0 ∧
      |d - ⟪g, v⟫_ℝ| ≤ B * ‖v‖) : ‖gradi i G x - g‖ ≤ B := by
  have hup : ∀ (v : E3) (s : ℝ),
      Function.update x i (x i + s • v) = x + s • (Pi.single i v : Pos n) := by
    intro v s
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hu : DifferentiableAt ℝ (fun y : E3 => (Function.update x i y : Pos n)) (x i) := by
    refine differentiableAt_pi.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]; exact differentiableAt_id
    · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
  have hd : DifferentiableAt ℝ (fun y => G (Function.update x i y)) (x i) :=
    DifferentiableAt.comp (g := G) (f := fun y : E3 => (Function.update x i y : Pos n)) (x i)
      (by rwa [Function.update_eq_self]) hu
  refine norm_grad_le hB hd fun v => ?_
  obtain ⟨d, h1, h2⟩ := h v
  exact ⟨d, by simpa only [hup] using h1, h2⟩

/-- `h` does not depend on the order of the two electrons. -/
theorem hfun_swap (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    hfun C a q p x = hfun C a p q x := by
  have e : ∀ y : Pos n, slab C a q p y = slab C a p q y := by
    intro y
    have h1 : y p - y q = -(y q - y p) := (neg_sub _ _).symm
    have h2 : ax C a q p = -ax C a p q := by
      unfold ax; rw [← smul_neg, neg_sub]
    unfold slab
    rw [h1, h2, inner_neg_neg]
  unfold hfun xiS
  rw [e, norm_sub_rev (stars C a x p), Fpq_comm a (ti C a q x)]
  ring

/-- `D_f` does not depend on the order of the two electrons. -/
theorem Df_swap {C : Fin n → E3} {a K : ℝ} {p q : Fin n} {x : Pos n} (h : x ∈ Df C a K p q) :
    x ∈ Df C a K q p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by linarith, h3, h2, h5, h4, fun i hi hj => h6 i hj hi⟩

/-- `1 + ξ` of a smoothed electron is large. -/
theorem xi_big {a A : ℝ} (B : Big a A) {c c' y : E3} (hc : ‖c - c'‖ = a)
    (ex : exc c c' a y ≤ Lam a) (far : mm a / 2 ≤ ‖y - c'‖) :
    mm a / 2 ≤ 1 + (‖star a c y - c'‖ - rad a c y + a) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hra := (near_le B ex far).2
  have h1 : rad a c y ≤ ‖y - c‖ := by rw [← norm_star_sub]; exact rad_le a c y
  rcases le_or_gt (2 * R0 a) ‖y - c‖ with h | h
  · rw [star_far hR0 h]
    linarith
  · have h2 := norm_sub_le_norm_sub_add_norm_sub c (star a c y) c'
    rw [hc, norm_sub_rev c, norm_star_sub] at h2
    linarith

/-- `ξ*` is large when one of the two electrons sits near its nucleus. -/
theorem X_big {a A : ℝ} (B : Big a A) {C : Fin n → E3} {p q : Fin n}
    (hc : ‖C p - C q‖ = a) {x : Pos n}
    (ex2 : exc (C q) (C p) a (x q) ≤ Lam a) (far2 : mm a / 2 ≤ ‖x q - C p‖)
    (h : ‖x p - C p‖ < 2 * R0 a) :
    mm a / 2 ≤ ‖star a (C q) (x q) - star a (C p) (x p)‖
      + ⟪star a (C q) (x q) - star a (C p) (x p), ax C a p q⟫_ℝ := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  have hp : ‖star a (C p) (x p) - C p‖ < 2 * R0 a := (rad_le _ _ _).trans_lt h
  have hq : mm a / 2 ≤ ‖star a (C q) (x q) - C p‖ ∧
      ‖star a (C q) (x q) - C q‖ ≤ a - mm a / 2 + Lam a := by
    refine ⟨?_, (rad_le _ _ _).trans (near_le B ex2 far2).1⟩
    rcases le_or_gt (2 * R0 a) ‖x q - C q‖ with h1 | h1
    · rwa [star_far hR0 h1]
    · have h2 := norm_sub_le_norm_sub_add_norm_sub (C q) (star a (C q) (x q)) (C p)
      rw [hcqp, norm_sub_rev (C q)] at h2
      have h3 := (rad_le a (C q) (x q)).trans_lt h1
      linarith
  have s := slab_ge ha hc (stars C a x)
  unfold slab stars at s
  have t := norm_sub_le_norm_sub_add_norm_sub (star a (C q) (x q)) (star a (C p) (x p)) (C p)
  linarith [hq.1, hq.2]

/-- `0 ≤ (log f)' ≤ 1/(1+ξ)`. -/
theorem L1_le {x : ℝ} (hx : 0 ≤ x) : 0 ≤ L1 x ∧ L1 x ≤ 1 / (1 + x) := by
  refine ⟨(div_pos (frep_bounds hx).1 (frep_pos hx)).le, (frep_bounds hx).2.1.trans ?_⟩
  exact div_le_div_of_nonneg_right (by norm_num) (by linarith)

/-- The derivative of `h` when one electron moves. -/
theorem dh_bound {a A : ℝ} (B : Big a A) (T : TauSize A) {C : Fin n → E3} {p q : Fin n}
    (hpq : p ≠ q) (hc : ‖C p - C q‖ = a) {x : Pos n} (ne1 : x p ≠ C p) (ne2 : x q ≠ C q)
    (ex1 : exc (C p) (C q) a (x p) ≤ Lam a) (ex2 : exc (C q) (C p) a (x q) ≤ Lam a)
    (far1 : mm a / 2 ≤ ‖x p - C q‖) (far2 : mm a / 2 ≤ ‖x q - C p‖) (v : E3) :
    (2 * R0 a ≤ ‖x p - C p‖ → 2 * R0 a ≤ ‖x q - C q‖ →
      |dh C a p q x (Pi.single p v) + ⟪grep C a p q x, v⟫_ℝ| ≤ 200 / mm a * ‖v‖) ∧
    (‖x p - C p‖ < 2 * R0 a ∨ ‖x q - C q‖ < 2 * R0 a →
      |dh C a p q x (Pi.single p v)| ≤ 200 / mm a * ‖v‖) := by
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hm0 : 0 < mm a := by linarith
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  have E₁ : Elec a (C p) (C q) (x p) := ⟨hc, ne1, ex1, far1⟩
  have E₂ : Elec a (C q) (C p) (x q) := ⟨hcqp, ne2, ex2, far2⟩
  obtain ⟨_, _, _, _, t10, t1, _, _⟩ := E₁.facts B T
  obtain ⟨_, _, _, _, t20, t2, _, _⟩ := E₂.facts B T
  set t₁ := tau (R0 a) ‖x p - C p‖ with ht₁
  set t₂ := tau (R0 a) ‖x q - C q‖ with ht₂
  set w := star a (C q) (x q) - star a (C p) (x p) with hw
  set D := dstar a (C p) (x p) v with hD
  have eV : (Pi.single p v : Pos n) p = v := Pi.single_eq_same _ _
  have eW : (Pi.single p v : Pos n) q = 0 := Pi.single_eq_of_ne hpq.symm _
  have z1 : dstar a (C q) (x q) 0 = 0 := by unfold dstar; simp
  have z2 : dxi a (C q) (C p) (x q) 0 = 0 := by unfold dxi drad; rw [z1]; simp
  have z3 : dtau (R0 a) (C q) (x q) 0 = 0 := by unfold dtau; simp
  have edh : dh C a p q x (Pi.single p v)
      = -(L1 (‖w‖ + ⟪w, ax C a p q⟫_ℝ) * ⟪‖w‖⁻¹ • w + ax C a p q, D⟫_ℝ)
        - dxi a (C p) (C q) (x p) v + k1 a t₂ t₁ * dtau (R0 a) (C p) (x p) v := by
    unfold dh
    simp only [eV, eW]
    rw [z1, z2, z3, zero_sub, inner_neg_right, ← hD, ← hw, ← ht₁, ← ht₂]
    ring
  have Q : |t₁ - t₂| ≤ a - mm a / 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hk : |k1 a t₂ t₁ * dtau (R0 a) (C p) (x p) v| ≤ 120 / mm a * ‖v‖ := by
    have b1 := (k_bounds ha (by positivity : 0 < mm a / 6) Q).1
    have b2 := dtau_le (R := R0 a) (by linarith) ne1 v
    rw [abs_mul]
    refine (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hx : |dxi a (C p) (C q) (x p) v| ≤ 20 / mm a * ‖v‖ := by
    have h1 := xi_big B hc ex1 far1
    obtain ⟨d1, d2⟩ := dstar_le hR0 (C p) (x p) v
    have h2 := inner_le_of_unit (v := dstar a (C p) (x p) v)
      (norm_unit_le (star a (C p) (x p) - C q))
    unfold dxi
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
    have h3 := (abs_sub _ _).trans (add_le_add (h2.trans d1) d2)
    refine (div_le_div₀ (by positivity) h3 (by positivity) h1).trans (le_of_eq ?_)
    field_simp
    ring
  have m0 : 0 ≤ ‖v‖ / mm a := by positivity
  have e1 : 120 / mm a * ‖v‖ = 120 * (‖v‖ / mm a) := by ring
  have e2 : 20 / mm a * ‖v‖ = 20 * (‖v‖ / mm a) := by ring
  have e3 : 200 / mm a * ‖v‖ = 200 * (‖v‖ / mm a) := by ring
  constructor
  · intro h1 h2
    have s1 : star a (C p) (x p) = x p := star_far hR0 h1
    have s2 : star a (C q) (x q) = x q := star_far hR0 h2
    have hD' : D = v := dstar_far hR0 h1 v
    have hg : ⟪grep C a p q x, v⟫_ℝ
        = L1 (‖w‖ + ⟪w, ax C a p q⟫_ℝ) * ⟪‖w‖⁻¹ • w + ax C a p q, D⟫_ℝ := by
      unfold grep
      rw [real_inner_smul_left, hD', hw, s1, s2]
      rfl
    have e : dh C a p q x (Pi.single p v) + ⟪grep C a p q x, v⟫_ℝ
        = -dxi a (C p) (C q) (x p) v + k1 a t₂ t₁ * dtau (R0 a) (C p) (x p) v := by
      rw [edh, hg]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  · intro h
    have hX : mm a / 2 ≤ ‖w‖ + ⟪w, ax C a p q⟫_ℝ := by
      rcases h with h | h
      · exact X_big B hc ex2 far2 h
      · have := X_big B hcqp (p := q) (q := p) ex1 far1 h
        have h2 : ax C a q p = -ax C a p q := by
          unfold ax; rw [← smul_neg, neg_sub]
        have h3 : star a (C p) (x p) - star a (C q) (x q) = -w := by rw [hw, neg_sub]
        rwa [h2, h3, norm_neg, inner_neg_neg] at this
    have hL1 : |L1 (‖w‖ + ⟪w, ax C a p q⟫_ℝ) * ⟪‖w‖⁻¹ • w + ax C a p q, D⟫_ℝ|
        ≤ 20 / mm a * ‖v‖ := by
      obtain ⟨l0, l1⟩ := L1_le (X_nonneg he w)
      have l2 : L1 (‖w‖ + ⟪w, ax C a p q⟫_ℝ) ≤ 2 / mm a := by
        refine l1.trans ?_
        rw [div_le_div_iff₀ (by linarith) hm0]
        linarith
      have u : ‖‖w‖⁻¹ • w + ax C a p q‖ ≤ 2 :=
        (norm_add_le _ _).trans (by linarith [norm_unit_le w])
      have i : |⟪‖w‖⁻¹ • w + ax C a p q, D⟫_ℝ| ≤ 2 * (5 * ‖v‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul u (dstar_le hR0 (C p) (x p) v).1 (norm_nonneg _) zero_le_two)
      rw [abs_mul, abs_of_nonneg l0]
      refine (mul_le_mul l2 i (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    rw [edh]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_neg]
    linarith

/-! ### The corrector -/

/-- The size of `k'`. -/
theorem kc1_abs {a τ : ℝ} (ha : 0 < a) (hR : 0 ≤ R0 a) (hLm : Lam a ≤ mm a) (C5 : ℝ)
    (hτ : 0 ≤ τ) : |kc1 C5 a τ| ≤ |C5| * (3 / mm a + Lam a ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨hL, hm⟩ := param_pos ha
  have hD : mm a ≤ Dm a (τ + R0 a) := by
    unfold Dm
    refine Real.le_sqrt_of_sq_le ?_
    linarith [sq_nonneg (a - (τ + R0 a))]
  have hD0 := Dm_pos ha (τ + R0 a)
  have t1 : Lam a / ((Lam a + (τ + R0 a)) * Dm a (τ + R0 a)) ≤ 1 / mm a := by
    refine (div_le_div_of_nonneg_left hL.le (mul_pos hL hm)
      (mul_le_mul (by linarith) hD hm.le (by linarith))).trans (le_of_eq ?_)
    field_simp
  have t2 : Lam a / Dm a (τ + R0 a) ^ 2 ≤ 1 / mm a := by
    refine (div_le_div₀ hm.le hLm (pow_pos hm 2) (pow_le_pow_left₀ hm.le hD 2)).trans
      (le_of_eq ?_)
    field_simp
  have p4 : 0 ≤ ((τ + R0 a) / (8 * Lam a)) ^ 4 := by positivity
  have t3 : 1 / mm a / (1 + ((τ + R0 a) / (8 * Lam a)) ^ 4) ≤ 1 / mm a :=
    div_le_self (by positivity) (by linarith)
  have t4 : (1 + (τ + R0 a)) ^ (-(5 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hLp : 0 ≤ Lam a ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL.le _
  have hT := mul_le_of_le_one_right hLp t4
  have n1 : 0 ≤ Lam a / ((Lam a + (τ + R0 a)) * Dm a (τ + R0 a)) :=
    div_nonneg hL.le (mul_nonneg (by linarith) hD0.le)
  have n2 : 0 ≤ Lam a / Dm a (τ + R0 a) ^ 2 := div_nonneg hL.le (sq_nonneg _)
  have n3 : 0 ≤ 1 / mm a / (1 + ((τ + R0 a) / (8 * Lam a)) ^ 4) :=
    div_nonneg (by positivity) (by linarith)
  have n4 : 0 ≤ Lam a ^ (-(1 / 2) : ℝ) * (1 + (τ + R0 a)) ^ (-(5 / 4) : ℝ) :=
    mul_nonneg hLp (Real.rpow_nonneg (by linarith) _)
  have e : (3 : ℝ) / mm a = 1 / mm a + 1 / mm a + 1 / mm a := by ring
  unfold kc1
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4), e]
  exact add_le_add (add_le_add (add_le_add t1 t2) t3) hT

/-- The size of `k_s'`. -/
theorem ks1_abs {a : ℝ} (ha : 0 < a) (hm1 : 1 ≤ mm a) (C5 s : ℝ) : |ks1 C5 a s|
    ≤ |C5| * (Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a + Lam a ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨hL, hm⟩ := param_pos ha
  have hs := spl_pos s
  have r10 : (0 : ℝ) < √10 := Real.sqrt_pos.2 (by norm_num)
  have h1 : √10 ≤ √(10 + √(1 + s ^ 2)) := Real.sqrt_le_sqrt (by
    have := Real.sqrt_nonneg (1 + s ^ 2)
    linarith)
  have h2 : √10 ≤ √(10 + spl s) := Real.sqrt_le_sqrt (by linarith)
  have h3 : √10 ≤ √(10 + √(1 + s ^ 2)) * √(10 + spl s) := by
    refine le_trans ?_ (mul_le_mul h1 h2 r10.le (Real.sqrt_nonneg _))
    rw [Real.mul_self_sqrt (by norm_num)]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have f1 : √10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s)) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le r10 h3)).2 h3
  have f0 : 0 ≤ √10 / (√(10 + √(1 + s ^ 2)) * √(10 + spl s)) :=
    div_nonneg r10.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have g1 : (mm a + spl s) ^ (-(5 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have g0 : 0 ≤ (mm a + spl s) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  have l1 : 0 ≤ Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a :=
    add_nonneg (Real.rpow_nonneg hL.le _) (by positivity)
  have l2 : 0 ≤ Lam a ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL.le _
  unfold ks1
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (mul_nonneg l1 f0) (mul_nonneg l2 g0))]
  exact add_le_add (mul_le_of_le_one_right l1 f1) (mul_le_of_le_one_right l2 g1)

/-- The corrector has a small gradient for large `a`. -/
theorem ev_small (C5 : ℝ) : ∀ᶠ a in atTop,
    80 * (|C5| * (3 / mm a + Lam a ^ (-(1 / 2) : ℝ)))
      + 10 * (|C5| * (Lam a ^ (-(3 / 2) : ℝ) + 1 / mm a + Lam a ^ (-(1 / 2) : ℝ)))
      + 40 * A0 a ≤ 1 := by
  have hm : Tendsto mm atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hL : Tendsto Lam atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h1 : Tendsto (fun a => 1 / mm a) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hm
  have h3 : Tendsto (fun a => 3 / mm a) atTop (𝓝 0) := by
    have := h1.const_mul 3
    rw [mul_zero] at this
    exact this.congr fun a => by ring
  have h2 : Tendsto (fun a => Lam a ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL
  have h4 : Tendsto (fun a => Lam a ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hL
  have h5 : Tendsto A0 atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 6)
  have h := ((((h3.add h2).const_mul |C5|).const_mul 80).add
    ((((h4.add h1).add h2).const_mul |C5|).const_mul 10)).add (h5.const_mul 40)
  simp only [mul_zero, add_zero] at h
  exact h.eventually_le_const zero_lt_one

/-- The derivative of the corrector when one electron moves. -/
theorem dK_bound {a κ σ : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) (hRs : 5 ≤ Rs a) (C5 : ℝ)
    {C : Fin n → E3} {p q : Fin n} (hc : ‖C p - C q‖ = a) {x : Pos n} (ne : ∀ i, x i ≠ C i)
    (k1 : |kc1 C5 a (tau (R0 a) ‖x p - C p‖)| ≤ κ)
    (k2 : |kc1 C5 a (tau (R0 a) ‖x q - C q‖)| ≤ κ)
    (k3 : |ks1 C5 a (slab C a p q (stars C a x))| ≤ σ)
    (h : 80 * κ + 10 * σ + 40 * A0 a ≤ 1) (i : Fin n) (v : E3) :
    |dK C5 C a p q x (Pi.single i v)| ≤ 1 * ‖v‖ := by
  have hR0 : 0 < R0 a := by linarith
  have κ0 : 0 ≤ κ := (abs_nonneg _).trans k1
  have σ0 : 0 ≤ σ := (abs_nonneg _).trans k3
  have A00 : 0 ≤ A0 a := Real.rpow_nonneg ha.le _
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  set V : Pos n := Pi.single i v with hV
  have hVn : ∀ j, ‖V j‖ ≤ ‖v‖ := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [hV, Pi.single_eq_same]
    · rw [hV, Pi.single_eq_of_ne hj, norm_zero]; exact norm_nonneg _
  have m1 : ∀ j, |kc1 C5 a (tau (R0 a) ‖x j - C j‖)| ≤ κ →
      |kc1 C5 a (tau (R0 a) ‖x j - C j‖) * dtau (R0 a) (C j) (x j) (V j)| ≤ κ * (40 * ‖v‖) := by
    intro j hj
    rw [abs_mul]
    exact mul_le_mul hj ((dtau_le hR (ne j) _).trans
      (mul_le_mul_of_nonneg_left (hVn j) (by norm_num))) (abs_nonneg _) κ0
  have m2 : |-ks1 C5 a (slab C a p q (stars C a x))
      * inner ℝ (dstar a (C q) (x q) (V q) - dstar a (C p) (x p) (V p)) (ax C a p q)|
        ≤ σ * (10 * ‖v‖) := by
    rw [abs_mul, abs_neg]
    refine mul_le_mul k3 ?_ (abs_nonneg _) σ0
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    refine (norm_sub_le _ _).trans ?_
    have d1 := (dstar_le hR0 (C q) (x q) (V q)).1
    have d2 := (dstar_le hR0 (C p) (x p) (V p)).1
    have := hVn p
    have := hVn q
    linarith
  have m3 : |A0 a * ∑ j, dtau (Rs a) (C j) (x j) (V j)| ≤ A0 a * (40 * ‖v‖) := by
    have e : ∑ j, dtau (Rs a) (C j) (x j) (V j) = dtau (Rs a) (C i) (x i) v := by
      rw [Finset.sum_eq_single i]
      · rw [hV, Pi.single_eq_same]
      · intro j _ hj
        rw [hV, Pi.single_eq_of_ne hj]
        unfold dtau; simp
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [e, abs_mul, abs_of_nonneg A00]
    exact mul_le_mul_of_nonneg_left (dtau_le hRs (ne i) v) A00
  unfold dK
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (m1 p k1) (m1 q k2))) m2)) m3).trans ?_
  have := mul_le_mul_of_nonneg_right h (norm_nonneg v)
  linarith

end MR

open MR

/-- Gradients of `h` and of the corrector. -/
theorem main_grad (hn : n = 2 ∨ n = 3) : ∃ CG : ℝ, ∀ K : ℝ, 1 ≤ K → ∀ C5 : ℝ,
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
    ∀ x ∈ Df C a K p q, x ∉ sing C →
      (2 * R0 a ≤ ‖x p - C p‖ → 2 * R0 a ≤ ‖x q - C q‖ →
        ‖gradi p (hfun C a p q) x + grep C a p q x‖ ≤ CG / mm a ∧
        ‖gradi q (hfun C a p q) x - grep C a p q x‖ ≤ CG / mm a) ∧
      (‖x p - C p‖ < 2 * R0 a ∨ ‖x q - C q‖ < 2 * R0 a →
        ‖gradi p (hfun C a p q) x‖ ≤ CG / mm a ∧ ‖gradi q (hfun C a p q) x‖ ≤ CG / mm a) ∧
      (∀ i, i ≠ p → i ≠ q → gradi i (hfun C a p q) x = 0) ∧
      ∀ i, ‖gradi i (Kcor C5 C a p q) x‖ ≤ 1 := by
  obtain ⟨A, hA⟩ := tau_size
  have T : TauSize A := hA
  refine ⟨200, fun K hK C5 => ?_⟩
  filter_upwards [ev_big A, main_smooth hn hK C5, geometry hn hK, ev_Rs, ev_small C5]
    with a B hsm hgeo hRs hsmall C hC p q hpq x hx hsing
  obtain ⟨ha, hR, hL, hm, ham⟩ := B.facts
  have hR0 : 0 < R0 a := by linarith
  have hm0 : 0 < mm a := by linarith
  have hc := hC p q hpq
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  obtain ⟨_, _, _, ra1, ra2, _, _, _, _⟩ := hgeo C hC p q hpq x hx hsing
  have far1 := hx.2.2.2.1
  have far2 := hx.2.2.2.2.1
  have ne : ∀ i, x i ≠ C i := fun i h => hsing (Or.inl ⟨i, i, h⟩)
  obtain ⟨hdh, hdK⟩ := hsm C hC p q hpq x hx hsing
  have dh1 := hdh.differentiableAt (by simp)
  have dK1 := hdK.differentiableAt (by simp)
  obtain ⟨t10, t1⟩ := tau_lt B T (norm_nonneg _) ra1
  obtain ⟨t20, t2⟩ := tau_lt B T (norm_nonneg _) ra2
  have ht : |tau (R0 a) ‖x p - C p‖ - tau (R0 a) ‖x q - C q‖| < a :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  have hB : 0 ≤ 200 / mm a := by positivity
  have one : ∀ i j : Fin n, i ≠ j → ‖C i - C j‖ = a → x ∈ Df C a K i j →
      |tau (R0 a) ‖x i - C i‖ - tau (R0 a) ‖x j - C j‖| < a →
      (2 * R0 a ≤ ‖x i - C i‖ → 2 * R0 a ≤ ‖x j - C j‖ →
        ‖gradi i (hfun C a i j) x + grep C a i j x‖ ≤ 200 / mm a) ∧
      (‖x i - C i‖ < 2 * R0 a ∨ ‖x j - C j‖ < 2 * R0 a →
        ‖gradi i (hfun C a i j) x‖ ≤ 200 / mm a) := by
    intro i j hij hcij hxij htij
    have hdiff : DifferentiableAt ℝ (hfun C a i j) x := by
      rcases eq_or_ne i p with rfl | h
      · rcases eq_or_ne j q with rfl | h'
        · exact dh1
        · have := (hsm C hC i j hij x hxij hsing).1
          exact this.differentiableAt (by simp)
      · exact (hsm C hC i j hij x hxij hsing).1.differentiableAt (by simp)
    have i1 := hxij.2.2.2.1
    have i2 := hxij.2.2.2.2.1
    obtain ⟨s12, s1, s2⟩ := stars_sep B hij hcij hsing hxij.2.1 hxij.2.2.1 i1 i2
    have hd : ∀ v : E3, HasDerivAt (fun s : ℝ => hfun C a i j (x + s • (Pi.single i v : Pos n)))
        (dh C a i j x (Pi.single i v)) 0 := fun v =>
      hasDerivAt_hfun ha (by linarith) hcij _ (ne i) (ne j) s12 s1 s2 htij
    have bd := fun v => dh_bound B T hij hcij (ne i) (ne j) hxij.2.1 hxij.2.2.1 i1 i2 v
    constructor
    · intro h1 h2
      have := gradi_le (i := i) (g := -grep C a i j x) hB hdiff fun v =>
        ⟨_, hd v, by rw [inner_neg_left, sub_neg_eq_add]; exact (bd v).1 h1 h2⟩
      rwa [sub_neg_eq_add] at this
    · intro h
      have := gradi_le (i := i) (g := 0) hB hdiff fun v =>
        ⟨_, hd v, by rw [inner_zero_left, sub_zero]; exact (bd v).2 h⟩
      rwa [sub_zero] at this
  have eswap : hfun C a q p = hfun C a p q := funext fun y => hfun_swap C a p q y
  have P := one p q hpq hc hx ht
  have Q := one q p hpq.symm hcqp (Df_swap hx) (by rwa [abs_sub_comm])
  rw [eswap] at Q
  have gswap : grep C a q p x = -grep C a p q x := by
    have h2 : ax C a q p = -ax C a p q := by
      unfold ax; rw [← smul_neg, neg_sub]
    have h3 : x p - x q = -(x q - x p) := (neg_sub _ _).symm
    have h4 : slab C a q p x = slab C a p q x := by
      unfold slab
      rw [h3, h2, inner_neg_neg]
    unfold grep
    rw [h4, norm_sub_rev (x p), h3, h2, smul_neg, ← neg_add, smul_neg]
  refine ⟨fun h1 h2 => ⟨P.1 h1 h2, ?_⟩, fun h => ⟨P.2 h, Q.2 h.symm⟩, ?_, ?_⟩
  · have := Q.1 h2 h1
    rwa [gswap, ← sub_eq_add_neg] at this
  · intro i hip hiq
    have e : (fun y => hfun C a p q (Function.update x i y)) = fun _ => hfun C a p q x := by
      funext y
      unfold hfun xiS slab stars ti
      simp only [Function.update_of_ne hip.symm, Function.update_of_ne hiq.symm]
    unfold gradi
    rw [e]
    exact (hasGradientAt_const (𝕜 := ℝ) (x i) _).gradient
  · intro i
    have hLm : Lam a ≤ mm a := by
      have := B.hm
      have := B.hL
      have := B.lg
      linarith
    have hm1 : 1 ≤ mm a := by linarith
    have := gradi_le (i := i) (g := 0) zero_le_one dK1 fun v =>
      ⟨_, hasDerivAt_Kcor ha (by linarith) hRs C5 _ ne t10 t20,
        by
          rw [inner_zero_left, sub_zero]
          exact dK_bound ha (by linarith) hRs C5 hc ne
            (kc1_abs ha hR0.le hLm C5 t10) (kc1_abs ha hR0.le hLm C5 t20)
            (ks1_abs ha hm1 C5 _) hsmall i v⟩
    rwa [sub_zero] at this

end Results.Exchange

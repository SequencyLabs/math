import Results.Exchange.SlabSize.MainPoint
import Results.Exchange.SlabSize.MainInt

/-! Section 9.2, item 1: the main term (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal ContDiff

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The weight of an electron which does not move. -/
def gw (C : Fin n → E3) (i : Fin n) (y : E3) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖y - C i‖))

/-- The weight of another electron is measurable. -/
theorem measurable_gw (C : Fin n → E3) (i : Fin n) : Measurable (gw C i) :=
  (by fun_prop : Continuous fun y : E3 => Real.exp (-‖y - C i‖)).measurable.ennreal_ofReal

/-- The product of the weights is measurable. -/
theorem measurable_gprod (C : Fin n → E3) (p q : Fin n) :
    Measurable (fun x : Pos n => ∏ i ∈ others p q, gw C i (x i)) :=
  Finset.measurable_prod _ fun i _ => (measurable_gw C i).comp (measurable_pi_apply i)

/-- A kernel times the weights is measurable. -/
theorem measurable_kg {G : E3 → E3 → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (C : Fin n → E3) (p q : Fin n) :
    Measurable (fun x : Pos n => G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i)) := by
  have h : Measurable (fun x : Pos n => G (x p) (x q)) :=
    Measurable.comp hG (Measurable.prodMk (measurable_pi_apply p) (measurable_pi_apply q))
  exact h.mul (measurable_gprod C p q)

/-- The constant bounding the integrals of the electrons which do not move. -/
def Wb : ℝ≥0∞ := (1 + Wint 1) ^ 3

/-- The bound of the other electrons is finite. -/
theorem Wb_ne_top : Wb ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Wint_ne_top one_pos⟩)

/-- The integrals of the weights of the other electrons. -/
theorem others_le (hn : n = 2 ∨ n = 3) (C : Fin n → E3) (p q : Fin n) :
    ∏ i ∈ others p q, ∫⁻ y, gw C i y ≤ Wb := by
  have e : ∀ i, ∫⁻ y, gw C i y = Wint 1 := fun i => by
    rw [← lintegral_expc 1 (C i)]
    simp only [gw, one_mul]
  simp only [e, Finset.prod_const]
  have c : (others p q).card ≤ 3 := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fin]; omega
  exact (pow_le_pow_left₀ zero_le le_add_self _).trans (pow_le_pow_right₀ le_self_add c)

/-- The product of the two longitudinal excess factors and the rest, against a kernel. -/
theorem point_le {a b c₁ c₂ H H' P P' U V : ℝ} (hH : 0 < H) (hP : 0 ≤ P) (hP' : 0 ≤ P')
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {Ep Eq' : ℝ}
    (hE : Real.exp (-Ep) * Real.exp (-Eq') ≤ c₁ * Tr b H P * Tr b H' P')
    (hUV : U ≤ c₂ * V) (hU : 0 ≤ U) :
    a * H⁻¹ * (1 + P + P') * Real.exp (-Ep) * Real.exp (-Eq') * U
      ≤ |a| * (c₁ * c₂) * (H⁻¹ * (1 + P + P') * Tr b H P * Tr b H' P') * V := by
  have i0 : 0 ≤ H⁻¹ * (1 + P + P') := mul_nonneg (inv_nonneg.2 hH.le) (by positivity)
  have t0 : 0 ≤ c₁ * Tr b H P * Tr b H' P' :=
    mul_nonneg (mul_nonneg hc₁ (Tr_pos _ _ _).le) (Tr_pos _ _ _).le
  have m := mul_le_mul hE hUV hU t0
  have m' := mul_le_mul_of_nonneg_left m (mul_nonneg (abs_nonneg a) i0)
  have le : a * H⁻¹ * (1 + P + P') * Real.exp (-Ep) * Real.exp (-Eq') * U
      ≤ |a| * (H⁻¹ * (1 + P + P')) * (Real.exp (-Ep) * Real.exp (-Eq') * U) := by
    have z : 0 ≤ (H⁻¹ * (1 + P + P')) * (Real.exp (-Ep) * Real.exp (-Eq') * U) :=
      mul_nonneg i0 (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hU)
    have := mul_le_mul_of_nonneg_right (le_abs_self a) z
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring
  refine le.trans (m'.trans_eq ?_)
  ring

end Slab

open Slab

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
-- the pieces of the complement of `M_δ` are treated in one proof
/-- Section 9.2, item 1: the main term. -/
theorem slab_main (hn : n = 2 ∨ n = 3) {C5 : ℝ} (h5 : 1 ≤ C5) :
    (∃ A : ℝ, ∀ K, 4 ≤ K → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
      Nsl C a p q (fun x => Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x)
        * eta C a K p q x) Set.univ ≤ ENNReal.ofReal (A * exchangeScale a)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ K, 4 ≤ K → ∀ᶠ a in atTop,
      ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q →
      Nsl C a p q (fun x => Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x)
        * eta C a K p q x) (Mdel C a p q d)ᶜ ≤ ENNReal.ofReal (ε * exchangeScale a) := by
  obtain ⟨C0, C00, hpt⟩ := main_point hn h5
  obtain ⟨A1, T1⟩ := exists_TrOK one_pos
  obtain ⟨A2, T2⟩ := exists_TrOK (show (0 : ℝ) < 1 / 2 by norm_num)
  have A10 := T1.1
  have A20 := T2.1
  set w := Wb.toReal with hw
  have w0 : 0 ≤ w := ENNReal.toReal_nonneg
  have wW : ENNReal.ofReal w = Wb := ENNReal.ofReal_toReal Wb_ne_top
  have scale : ∀ a : ℝ, 0 < a → exchangeScale a = Real.exp (-2 * a) * (a * √a * a) := by
    intro a a0
    unfold exchangeScale
    rw [← rpow32_eq a0, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add a0,
      Real.rpow_one]
    ring
  -- the integral of one kernel
  have piece : ∀ (C : Fin n → E3) (a : ℝ) (p q : Fin n) (G : E3 → E3 → ℝ≥0∞) (c B : ℝ),
      0 ≤ c → 0 ≤ B →
      (∫⁻ x : Pos n, G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i)
        ≤ ENNReal.ofReal B * ∏ i ∈ others p q, ∫⁻ y, gw C i y) →
      ENNReal.ofReal c * (∫⁻ x : Pos n, G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i))
        ≤ ENNReal.ofReal (c * B * w) := by
    intro C a p q G c B c0 B0 h
    rw [ENNReal.ofReal_mul (mul_nonneg c0 B0), ENNReal.ofReal_mul c0, wW, mul_assoc]
    exact mul_le_mul_right (h.trans (mul_le_mul_right (others_le hn C p q) _)) _
  constructor
  · refine ⟨C0 * (112 * A1 ^ 2) * w, fun K hK => ?_⟩
    filter_upwards [hpt K hK] with a ha C hC p q hpq
    obtain ⟨a8, ha⟩ := ha
    have a0 : 0 < a := by linarith
    obtain ⟨F⟩ := exists_Frame a0 hC hpq
    set c := C0 * Real.exp (-2 * a) with hc
    have c0 : 0 ≤ c := by positivity
    have mK := measurable_kg (measurable_GM 1 a C a p q) C p q
    refine (Nsl_le (M := fun x => ENNReal.ofReal c * (GM 1 a C a p q (x p) (x q)
      * ∏ i ∈ others p q, gw C i (x i))) (mK.const_mul _) fun x _ hs => ?_).trans ?_
    swap
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h := main_int T1 a0.le (M := a) F hpq (gw C) (measurable_gw C)
      refine (piece C a p q _ c _ c0 (by
        have := Real.rpow_nonneg a0.le (3 / 2 : ℝ)
        positivity) h).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [scale a a0, rpow32_eq a0, hc]; ring
    by_cases hg : gmain C5 C a K p q x = 0
    · change ENNReal.ofReal (gmain C5 C a K p q x ^ 2 * omg C p q x) ≤ _
      rw [hg]; simp
    obtain ⟨lI, H1, hb⟩ := ha C hC p q hpq x hs hg
    set lp := lon C a p q (x p) with hlp
    set lq := lon C a p q (x q) with hlq
    set P := rad C a p q (x p) with hP
    set P' := rad C a p q (x q) with hP'
    have P0 : 0 ≤ P := norm_nonneg _
    have P'0 : 0 ≤ P' := norm_nonneg _
    set H := Hl a lp with hH
    set H' := Hl a lq with hH'
    have H0 : 0 < H := by linarith
    have Ha : H ≤ a := max_le a0.le ((min_le_left _ _).trans lI.2)
    have win : |lq - lp| ≤ 2 := by
      rw [← slab_eq]; exact hs
    have mem : (lp, P, lq, P') ∈ Sm a a := ⟨win, lI, H1, Ha⟩
    have GMe : GM 1 a C a p q (x p) (x q) = ENNReal.ofReal (wm 1 a (lp, P, lq, P')) := by
      simp only [GM, kM, ← hlp, ← hlq, ← hP, ← hP']
      exact indicator_of_mem mem _
    have Ee : Real.exp (-excl a lp P) * Real.exp (-excl a lq P') ≤ 1 * Tr 1 H P * Tr 1 H' P' := by
      rw [one_mul]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (Tr_pos _ _ _).le
      · rw [one_mul]; exact neg_le_neg (chi_le_excl P0)
      · rw [one_mul]; exact neg_le_neg (chi_le_excl P'0)
    have UV : ∏ i ∈ others p q, Real.exp (-(2 * ‖x i - C i‖))
        ≤ 1 * ∏ i ∈ others p q, Real.exp (-‖x i - C i‖) := by
      rw [one_mul]
      refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
      exact Real.exp_le_exp.2 (by linarith [norm_nonneg (x i - C i)])
    have key := point_le (a := c) (b := 1) H0 P0 P'0 zero_le_one zero_le_one Ee UV
      (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    rw [abs_of_nonneg c0, mul_one, mul_one] at key
    have gp : ∏ i ∈ others p q, gw C i (x i)
        = ENNReal.ofReal (∏ i ∈ others p q, Real.exp (-‖x i - C i‖)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]; rfl
    have w0' : 0 ≤ wm 1 a (lp, P, lq, P') := by
      unfold wm
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (Hl_nonneg _ _))
        (show 0 ≤ 1 + P + P' by positivity)) (Tr_pos _ _ _).le) (Tr_pos _ _ _).le
    rw [GMe, gp, ← ENNReal.ofReal_mul w0', ← ENNReal.ofReal_mul c0]
    refine ENNReal.ofReal_le_ofReal (hb.trans (key.trans (le_of_eq ?_)))
    unfold wm
    simp only [← hH, ← hH']
    ring
  · intro ε ε0
    set B := 336 * A1 ^ 2 + 672 * A2 ^ 2 + 32 * Real.pi * A1 + 112 * A1 ^ 2 with hB
    have B0 : 0 ≤ B := by
      have := Real.pi_pos
      positivity
    set D := C0 * B * w with hD
    have D0 : 0 ≤ D := mul_nonneg (mul_nonneg C00.le B0) w0
    refine ⟨min 1 (ε / (D + 1)), lt_min one_pos (div_pos ε0 (by linarith)),
      fun d d0 dd K hK => ?_⟩
    have d1 : d ≤ 1 := dd.trans (min_le_left _ _)
    have dD : D * d ≤ ε := by
      have h := (le_div_iff₀ (by linarith : 0 < D + 1)).1 (dd.trans (min_le_right _ _))
      nlinarith
    filter_upwards [hpt K hK, eventually_ge_atTop (1 / d)] with a ha ad C hC p q hpq
    obtain ⟨a8, ha⟩ := ha
    have a0 : 0 < a := by linarith
    have a1 : 1 ≤ a := by linarith
    have da : 1 ≤ d * a := by
      have := (div_le_iff₀ d0).1 ad
      linarith
    obtain ⟨F⟩ := exists_Frame a0 hC hpq
    set c := C0 * Real.exp (-2 * a) with hc
    have c0 : 0 ≤ c := by positivity
    -- the four kernels
    set G1 := GM 1 (2 * d * a) C a p q with hG1
    set G2 := GM (1 / 2) a C a p q with hG2
    set G3 : E3 → E3 → ℝ≥0∞ := fun y y' =>
      if ‖perp (C p) (ax C a p q) y - perp (C p) (ax C a p q) y'‖ < d * √a
      then GM 1 a C a p q y y' else 0 with hG3
    set G4 := GM 1 a C a p q with hG4
    set e2 := Real.exp (-(1 / (6 * d))) with he2
    set e4 := Real.exp (-(1 / d)) with he4
    set k : (E3 → E3 → ℝ≥0∞) → Pos n → ℝ≥0∞ := fun G x =>
      G (x p) (x q) * ∏ i ∈ others p q, gw C i (x i) with hk
    have mk : ∀ G : E3 → E3 → ℝ≥0∞, Measurable (Function.uncurry G) → Measurable (k G) :=
      fun G mG => measurable_kg mG C p q
    have m1 : Measurable (k G1) := mk _ (measurable_GM _ _ _ _ _ _)
    have m2 : Measurable (k G2) := mk _ (measurable_GM _ _ _ _ _ _)
    have m3 : Measurable (k G3) := by
      refine mk _ ?_
      have pm : Measurable (perp (C p) (ax C a p q)) := by
        refine Continuous.measurable ?_
        unfold perp; fun_prop
      have m : Measurable (fun w : E3 × E3 =>
          ‖perp (C p) (ax C a p q) w.1 - perp (C p) (ax C a p q) w.2‖) :=
        ((pm.comp measurable_fst).sub (pm.comp measurable_snd)).norm
      exact Measurable.ite (measurableSet_lt m measurable_const) (measurable_GM _ _ _ _ _ _)
        measurable_const
    have m4 : Measurable (k G4) := mk _ (measurable_GM _ _ _ _ _ _)
    set M : Pos n → ℝ≥0∞ := fun x => ENNReal.ofReal c * k G1 x
      + ENNReal.ofReal (c * e2) * k G2 x + ENNReal.ofReal c * k G3 x
      + ENNReal.ofReal (c * e4) * k G4 x with hM
    have mM : Measurable M :=
      (((m1.const_mul _).add (m2.const_mul _)).add (m3.const_mul _)).add (m4.const_mul _)
    refine (Nsl_le (M := M) mM fun x hx hs => ?_).trans ?_
    swap
    · have n12 : Measurable (fun x => ENNReal.ofReal c * k G1 x
          + ENNReal.ofReal (c * e2) * k G2 x) := (m1.const_mul _).add (m2.const_mul _)
      have n123 : Measurable (fun x => ENNReal.ofReal c * k G1 x
          + ENNReal.ofReal (c * e2) * k G2 x + ENNReal.ofReal c * k G3 x) :=
        n12.add (m3.const_mul _)
      have s3 := Real.rpow_nonneg a0.le (3 / 2 : ℝ)
      have s5 := Real.rpow_nonneg a0.le (5 / 2 : ℝ)
      have s2da := Real.rpow_nonneg (show 0 ≤ 2 * d * a by positivity) (3 / 2 : ℝ)
      have P0 := Real.pi_pos.le
      have I1 := piece C a p q G1 c (112 * A1 ^ 2 * (2 * d * a) ^ (3 / 2 : ℝ) * a) c0
        (by positivity) (main_int T1 a0.le (M := 2 * d * a) F hpq (gw C) (measurable_gw C))
      have I2 := piece C a p q G2 (c * e2) (112 * A2 ^ 2 * a ^ (3 / 2 : ℝ) * a)
        (by positivity) (by positivity)
        (main_int T2 a0.le (M := a) F hpq (gw C) (measurable_gw C))
      have I3 := piece C a p q G3 c (32 * Real.pi * A1 * d ^ 2 * a ^ (5 / 2 : ℝ)) c0
        (by positivity) (near_int T1 a1 d0 d1 F hpq (gw C) (measurable_gw C))
      have I4 := piece C a p q G4 (c * e4) (112 * A1 ^ 2 * a ^ (3 / 2 : ℝ) * a)
        (by positivity) (by positivity)
        (main_int T1 a0.le (M := a) F hpq (gw C) (measurable_gw C))
      rw [hM]
      rw [lintegral_add_left n123, lintegral_add_left n12, lintegral_add_left (m1.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (add_le_add (add_le_add (add_le_add I1 I2) I3) I4).trans ?_
      have q1 : 0 ≤ c * (112 * A1 ^ 2 * (2 * d * a) ^ (3 / 2 : ℝ) * a) * w :=
        mul_nonneg (mul_nonneg c0 (by positivity)) w0
      have q2 : 0 ≤ c * e2 * (112 * A2 ^ 2 * a ^ (3 / 2 : ℝ) * a) * w :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity)) w0
      have q3 : 0 ≤ c * (32 * Real.pi * A1 * d ^ 2 * a ^ (5 / 2 : ℝ)) * w :=
        mul_nonneg (mul_nonneg c0 (by positivity)) w0
      have q4 : 0 ≤ c * e4 * (112 * A1 ^ 2 * a ^ (3 / 2 : ℝ) * a) * w :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity)) w0
      rw [← ENNReal.ofReal_add q1 q2, ← ENNReal.ofReal_add (add_nonneg q1 q2) q3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg q1 q2) q3) q4]
      refine ENNReal.ofReal_le_ofReal ?_
      set S := a * √a * a with hS
      have S0 : 0 ≤ S := by positivity
      have S5 : a ^ (5 / 2 : ℝ) = S := by
        rw [hS, ← rpow32_eq a0, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add a0,
          Real.rpow_one]
      have f1 : (2 * d * a) ^ (3 / 2 : ℝ) * a ≤ 3 * d * S := by
        have h1 : (2 * d * a) ^ (3 / 2 : ℝ) ≤ 3 * d * a ^ (3 / 2 : ℝ) := by
          refine rpow32 a0.le (by positivity) (by positivity) ?_
          have h2 : d ^ 3 ≤ d ^ 2 := pow_le_pow_of_le_one d0.le d1 (by norm_num)
          have h3 := sq_nonneg d
          nlinarith
        refine (mul_le_mul_of_nonneg_right h1 a0.le).trans_eq ?_
        rw [rpow32_eq a0, hS]; ring
      have f3 : a ^ (3 / 2 : ℝ) * a = S := by rw [rpow32_eq a0, hS]
      have g2 : e2 ≤ 6 * d := by
        rw [he2, Real.exp_neg]
        refine inv_le_of_inv_le₀ (by positivity) ?_
        rw [← one_div]
        linarith [Real.add_one_le_exp (1 / (6 * d))]
      have g4 : e4 ≤ d := by
        rw [he4, Real.exp_neg]
        refine inv_le_of_inv_le₀ d0 ?_
        rw [← one_div]
        linarith [Real.add_one_le_exp (1 / d)]
      have g3 : d ^ 2 ≤ d := by
        rw [sq]; exact mul_le_of_le_one_left d0.le d1
      have cw : 0 ≤ c * w := mul_nonneg c0 w0
      have t1 : c * (112 * A1 ^ 2 * (2 * d * a) ^ (3 / 2 : ℝ) * a) * w
          ≤ c * w * (336 * A1 ^ 2 * d * S) := by
        have := mul_le_mul_of_nonneg_left f1 (show 0 ≤ c * w * (112 * A1 ^ 2) by positivity)
        refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
      have t2 : c * e2 * (112 * A2 ^ 2 * a ^ (3 / 2 : ℝ) * a) * w
          ≤ c * w * (672 * A2 ^ 2 * d * S) := by
        have := mul_le_mul_of_nonneg_left g2
          (show 0 ≤ c * w * (112 * A2 ^ 2 * S) by positivity)
        refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
        rw [← f3]; ring
      have t3 : c * (32 * Real.pi * A1 * d ^ 2 * a ^ (5 / 2 : ℝ)) * w
          ≤ c * w * (32 * Real.pi * A1 * d * S) := by
        have := mul_le_mul_of_nonneg_left g3
          (show 0 ≤ c * w * (32 * Real.pi * A1 * S) by positivity)
        rw [S5]
        refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
      have t4 : c * e4 * (112 * A1 ^ 2 * a ^ (3 / 2 : ℝ) * a) * w
          ≤ c * w * (112 * A1 ^ 2 * d * S) := by
        have := mul_le_mul_of_nonneg_left g4
          (show 0 ≤ c * w * (112 * A1 ^ 2 * S) by positivity)
        refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
        rw [← f3]; ring
      refine (add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans ?_
      have e : c * w * (336 * A1 ^ 2 * d * S) + c * w * (672 * A2 ^ 2 * d * S)
          + c * w * (32 * Real.pi * A1 * d * S) + c * w * (112 * A1 ^ 2 * d * S)
          = (D * d) * (Real.exp (-2 * a) * S) := by
        rw [hD, hB, hc]; ring
      rw [e, scale a a0, ← hS]
      exact mul_le_mul_of_nonneg_right dD (mul_nonneg (Real.exp_pos _).le S0)
    -- the pointwise bound
    by_cases hg : gmain C5 C a K p q x = 0
    · change ENNReal.ofReal (gmain C5 C a K p q x ^ 2 * omg C p q x) ≤ _
      rw [hg]; simp
    obtain ⟨lI, H1, hb⟩ := ha C hC p q hpq x hs hg
    set lp := lon C a p q (x p) with hlp
    set lq := lon C a p q (x q) with hlq
    set P := rad C a p q (x p) with hP
    set P' := rad C a p q (x q) with hP'
    have P0 : 0 ≤ P := norm_nonneg _
    have P'0 : 0 ≤ P' := norm_nonneg _
    set H := Hl a lp with hH
    set H' := Hl a lq with hH'
    have H0 : 0 < H := by linarith
    have Ha : H ≤ a := max_le a0.le ((min_le_left _ _).trans lI.2)
    have win : |lq - lp| ≤ 2 := by
      rw [← slab_eq]; exact hs
    have GMe : ∀ b M : ℝ, H ≤ M →
        GM b M C a p q (x p) (x q) = ENNReal.ofReal (wm b a (lp, P, lq, P')) := by
      intro b M hHM
      have mem : (lp, P, lq, P') ∈ Sm a M := ⟨win, lI, H1, hHM⟩
      simp only [GM, kM, ← hlp, ← hlq, ← hP, ← hP']
      exact indicator_of_mem mem _
    have w0' : ∀ b, 0 ≤ wm b a (lp, P, lq, P') := by
      intro b
      unfold wm
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (Hl_nonneg _ _))
        (show 0 ≤ 1 + P + P' by positivity)) (Tr_pos _ _ _).le) (Tr_pos _ _ _).le
    set U := ∏ i ∈ others p q, Real.exp (-(2 * ‖x i - C i‖)) with hU
    set V := ∏ i ∈ others p q, Real.exp (-‖x i - C i‖) with hV
    have U0 : 0 ≤ U := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have V0 : 0 ≤ V := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have UV : U ≤ 1 * V := by
      rw [one_mul]
      refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
      exact Real.exp_le_exp.2 (by linarith [norm_nonneg (x i - C i)])
    have gp : ∏ i ∈ others p q, gw C i (x i) = ENNReal.ofReal V := by
      rw [hV, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]; rfl
    have Eχ : ∀ l r : ℝ, 0 ≤ r → Real.exp (-excl a l r) ≤ Tr 1 (Hl a l) r := by
      intro l r r0
      refine Real.exp_le_exp.2 ?_
      rw [one_mul]; exact neg_le_neg (chi_le_excl r0)
    have Ee : Real.exp (-excl a lp P) * Real.exp (-excl a lq P') ≤ 1 * Tr 1 H P * Tr 1 H' P' := by
      rw [one_mul]
      exact mul_le_mul (Eχ lp P P0) (Eχ lq P' P'0) (Real.exp_pos _).le (Tr_pos _ _ _).le
    -- a bound by one of the kernels gives the bound by `M`
    have use : ∀ (b c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
        Real.exp (-excl a lp P) * Real.exp (-excl a lq P') ≤ c₁ * Tr b H P * Tr b H' P' →
        U ≤ c₂ * V →
        ENNReal.ofReal (gmain C5 C a K p q x ^ 2 * omg C p q x)
          ≤ ENNReal.ofReal (c * (c₁ * c₂)) * (ENNReal.ofReal (wm b a (lp, P, lq, P'))
            * ∏ i ∈ others p q, gw C i (x i)) := by
      intro b c₁ c₂ h1 h2 hE hUV
      have key := point_le (a := c) (b := b) H0 P0 P'0 h1 h2 hE hUV U0
      rw [abs_of_nonneg c0] at key
      rw [gp, ← ENNReal.ofReal_mul (w0' b),
        ← ENNReal.ofReal_mul (mul_nonneg c0 (mul_nonneg h1 h2))]
      refine ENNReal.ofReal_le_ofReal (hb.trans (key.trans (le_of_eq ?_)))
      unfold wm
      simp only [← hH, ← hH']
      ring
    have far : ∀ (l r : ℝ), Hl a l ≤ a → √a / d < r →
        Real.exp (-excl a l r) ≤ e2 * Tr (1 / 2) (Hl a l) r := by
      intro l r hHa hr
      have sa0 : 0 ≤ √a := Real.sqrt_nonneg a
      have r0 : 0 ≤ r := le_trans (div_nonneg sa0 d0.le) hr.le
      set h := Hl a l with hh
      have h0 : 0 ≤ h := Hl_nonneg a l
      have χ := chi_le_excl (a := a) (l := l) r0
      rw [← hh] at χ
      have big : 1 / (3 * d) ≤ chi h r := by
        have rd : √a < r * d := (div_lt_iff₀ d0).1 hr
        have rd2 : a < (r * d) ^ 2 := by
          have := pow_lt_pow_left₀ rd sa0 two_ne_zero
          rwa [Real.sq_sqrt a0.le] at this
        unfold chi
        have s0 := Real.sqrt_nonneg (h ^ 2 + r ^ 2)
        have s1 : √(h ^ 2 + r ^ 2) ^ 2 = h ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
        set s := √(h ^ 2 + r ^ 2) with hs'
        rw [div_le_iff₀ (by positivity)]
        have s2 : s ≤ h + r := by
          rw [hs', Real.sqrt_le_iff]
          exact ⟨add_nonneg h0 r0, by nlinarith [mul_nonneg h0 r0]⟩
        have sh : h ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
        have key : (s - h) * (s + h) = r ^ 2 := by nlinarith
        have t0 : 0 ≤ s - h := by linarith
        rcases le_or_gt a r with har | har
        · have : r * r ≤ (s - h) * (3 * r) := by
            rw [← sq, ← key]
            exact mul_le_mul_of_nonneg_left (by linarith) t0
          have r1 : 0 < r := lt_of_lt_of_le a0 har
          have t3 : r ≤ (s - h) * 3 := by nlinarith
          have t4 : 1 ≤ r * d := by
            have h6 : 1 ≤ a * d := by rwa [mul_comm] at da
            exact h6.trans (mul_le_mul_of_nonneg_right har d0.le)
          have := mul_le_mul_of_nonneg_right t3 d0.le
          nlinarith
        · have : r ^ 2 ≤ (s - h) * (3 * a) := by
            rw [← key]
            exact mul_le_mul_of_nonneg_left (by linarith) t0
          have t3 := mul_le_mul_of_nonneg_right this (sq_nonneg d)
          have t4 : a * 1 ≤ a * ((s - h) * (3 * d ^ 2)) := by
            rw [mul_one]
            refine rd2.le.trans (le_of_eq_of_le (by ring) (t3.trans_eq (by ring)))
          have t5 := le_of_mul_le_mul_left t4 a0
          have t6 : (s - h) * (3 * d ^ 2) ≤ (s - h) * (3 * d) := by
            refine mul_le_mul_of_nonneg_left ?_ t0
            have : d ^ 2 ≤ d := by
              rw [sq]; exact mul_le_of_le_one_left d0.le d1
            linarith
          linarith
      rw [he2]
      unfold Tr
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : 1 / (6 * d) = 1 / (3 * d) / 2 := by ring
      linarith
    have half : ∀ (l r : ℝ), 0 ≤ r → Real.exp (-excl a l r) ≤ Tr (1 / 2) (Hl a l) r := by
      intro l r r0
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := chi_le_excl (a := a) (l := l) r0
      have := chi_nonneg (h := Hl a l) (r := r)
      linarith
    have H'a : H' ≤ a := by
      refine max_le a0.le ?_
      rcases le_total lq (a - lq) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have e20 : 0 ≤ e2 := (Real.exp_pos _).le
    by_cases hA : d * a ≤ mid C a p q x ∧ mid C a p q x ≤ (1 - d) * a
    swap
    · -- near a nucleus
      have mide : mid C a p q x = (lp + lq) / 2 := rfl
      have small : H ≤ 2 * d * a := by
        obtain ⟨w1, w2⟩ := abs_le.1 win
        rcases not_and_or.1 hA with h | h
        · rw [mide] at h
          refine max_le (by positivity) ((min_le_left _ _).trans ?_)
          linarith [lt_of_not_ge h]
        · rw [mide] at h
          refine max_le (by positivity) ((min_le_right _ _).trans ?_)
          linarith [lt_of_not_ge h]
      have := use 1 1 1 zero_le_one zero_le_one Ee UV
      rw [mul_one, mul_one, ← GMe 1 (2 * d * a) small] at this
      exact this.trans (le_add_right (le_add_right (le_add_right le_rfl)))
    by_cases hBp : √a / d < P
    · have Ee2 : Real.exp (-excl a lp P) * Real.exp (-excl a lq P')
          ≤ e2 * Tr (1 / 2) H P * Tr (1 / 2) H' P' :=
        mul_le_mul (far lp P Ha hBp) (half lq P' P'0) (Real.exp_pos _).le
          (mul_nonneg e20 (Tr_pos _ _ _).le)
      have := use (1 / 2) e2 1 e20 zero_le_one Ee2 UV
      rw [mul_one, ← GMe (1 / 2) a Ha] at this
      exact this.trans (le_add_right (le_add_right (le_add_left le_rfl)))
    by_cases hBq : √a / d < P'
    · have Ee2 : Real.exp (-excl a lp P) * Real.exp (-excl a lq P')
          ≤ e2 * Tr (1 / 2) H P * Tr (1 / 2) H' P' := by
        have := mul_le_mul (half lp P P0) (far lq P' H'a hBq) (Real.exp_pos _).le
          (Tr_pos _ _ _).le
        rw [← hH, ← hH'] at this
        exact this.trans_eq (by ring)
      have := use (1 / 2) e2 1 e20 zero_le_one Ee2 UV
      rw [mul_one, ← GMe (1 / 2) a Ha] at this
      exact this.trans (le_add_right (le_add_right (le_add_left le_rfl)))
    by_cases hD' : ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖ < d * √a
    · have := use 1 1 1 zero_le_one zero_le_one Ee UV
      rw [mul_one, mul_one, ← GMe 1 a Ha] at this
      have e3 : G3 (x p) (x q) = GM 1 a C a p q (x p) (x q) := by
        simp only [hG3]; exact ite_eq_left hD'
      rw [← e3] at this
      exact this.trans (le_add_right (le_add_left le_rfl))
    · have hE : ∃ i ∈ others p q, 1 / d < ‖x i - C i‖ := by
        by_contra hne
        push Not at hne
        refine hx ⟨hs, hA.1, hA.2, not_lt.1 hBp, not_lt.1 hBq, not_lt.1 hD', fun i ip iq => ?_⟩
        exact hne i (by simp [others, ip, iq])
      obtain ⟨o, ho, hfar⟩ := hE
      have UV4 : U ≤ e4 * V := by
        have e : U = V * V := by
          rw [hU, hV, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.exp_add]; congr 1; ring
        have Ve : V ≤ e4 := by
          rw [hV, ← Finset.mul_prod_erase _ _ ho, he4]
          have r1 : ∏ i ∈ (others p q).erase o, Real.exp (-‖x i - C i‖) ≤ 1 :=
            Finset.prod_le_one₀ (fun i _ => (Real.exp_pos _).le) fun i _ =>
              Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))
          refine (mul_le_mul_of_nonneg_left r1 (Real.exp_pos _).le).trans ?_
          rw [mul_one]
          exact Real.exp_le_exp.2 (neg_le_neg hfar.le)
        rw [e]
        exact mul_le_mul_of_nonneg_right Ve V0
      have := use 1 1 e4 zero_le_one (Real.exp_pos _).le Ee UV4
      rw [one_mul, ← GMe 1 a Ha] at this
      exact this.trans (le_add_left le_rfl)

end Results.Exchange

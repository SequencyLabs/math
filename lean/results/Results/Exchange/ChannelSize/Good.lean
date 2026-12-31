import Results.Exchange.Channels.Basic
import Results.Exchange.ChannelSize.Tau
import Results.Exchange.Imports

/-! Functions of one electron that are Lipschitz and `C²` away from the nuclei (package B15). -/

set_option autoImplicit false

noncomputable section

open D69N MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Results.Exchange
namespace ChanSize

variable {n : ℕ}

/-- What "`a` is large" means in this package. -/
structure Large (a : ℝ) : Prop where
  a_ge : 100000 ≤ a
  log_ge : 600 ≤ Real.log a
  log_m : 5 * Real.log a ≤ mm a
  m_le : 100 * mm a ≤ a

/-- `a` is large for all large `a`. -/
theorem eventually_large : ∀ᶠ a in atTop, Large a := by
  have h1 := Real.tendsto_log_atTop.eventually_ge_atTop (600 : ℝ)
  have h2 := (isLittleO_log_rpow_atTop (r := 1 / 25) (by norm_num)).def
    (c := 1 / 5) (by norm_num)
  have h3 := (tendsto_rpow_atTop (y := 24 / 25) (by norm_num)).eventually_ge_atTop (100 : ℝ)
  filter_upwards [h1, h2, h3, eventually_ge_atTop (100000 : ℝ)] with a h1 h2 h3 h4
  have a0 : 0 < a := by linarith
  refine ⟨h4, h1, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg a0.le _)] at h2
    unfold mm; linarith
  · have e : a ^ (1 / 25 : ℝ) * a ^ (24 / 25 : ℝ) = a := by
      rw [← Real.rpow_add a0]; norm_num
    have := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg a0.le (1 / 25))
    rw [e] at this
    unfold mm; linarith

namespace Large

variable {a : ℝ} (h : Large a)
include h

/-- `0 < a`. -/
theorem pos : 0 < a := lt_of_lt_of_le (by norm_num) h.a_ge
/-- `R₀ ≥ 1800`. -/
theorem R0_ge : 1800 ≤ R0 a := by unfold R0; linarith [h.log_ge]
/-- `R_s ≥ 10`. -/
theorem Rs_ge : 10 ≤ Rs a := by unfold Rs; linarith [h.log_ge]
/-- `m ≥ 3000`. -/
theorem m_ge : 3000 ≤ mm a := by linarith [h.log_m, h.log_ge]
/-- `2 R₀ < a`. -/
theorem two_R0 : 2 * R0 a < a := by
  unfold R0; linarith [h.log_m, h.m_le, h.log_ge]

end Large

/-! ### Closure rules -/

/-- Globally Lipschitz, for real functions. -/
def Lip {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, |f x - f y| ≤ M * dist x y

/-- Lipschitz, and `C²` away from the nuclei. -/
structure Good (C : Fin n → E3) (f : E3 → ℝ) : Prop where
  lip : Lip f
  smooth : ∀ y, (∀ l, y ≠ C l) → ContDiffAt ℝ 2 f y

variable {C : Fin n → E3} {f g : E3 → ℝ}

/-- Constants. -/
theorem good_const (b : ℝ) : Good C (fun _ => b) :=
  ⟨⟨0, le_rfl, fun x y => by simp⟩, fun _ _ => contDiffAt_const⟩

/-- Sums. -/
theorem Good.add (hf : Good C f) (hg : Good C g) : Good C (fun y => f y + g y) := by
  obtain ⟨M, M0, hM⟩ := hf.lip
  obtain ⟨N, N0, hN⟩ := hg.lip
  refine ⟨⟨M + N, add_nonneg M0 N0, fun x y => ?_⟩, fun y hy =>
    (hf.smooth y hy).add (hg.smooth y hy)⟩
  have h := abs_add_le (f x - f y) (g x - g y)
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  linarith [hM x y, hN x y]

/-- Multiples. -/
theorem Good.const_mul (b : ℝ) (hf : Good C f) : Good C (fun y => b * f y) := by
  obtain ⟨M, M0, hM⟩ := hf.lip
  refine ⟨⟨|b| * M, mul_nonneg (abs_nonneg _) M0, fun x y => ?_⟩, fun y hy =>
    contDiffAt_const.mul (hf.smooth y hy)⟩
  rw [show b * f x - b * f y = b * (f x - f y) by ring, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg _)

/-- Negatives. -/
theorem Good.neg (hf : Good C f) : Good C (fun y => -f y) := by
  simpa using hf.const_mul (-1)

/-- Differences. -/
theorem Good.sub (hf : Good C f) (hg : Good C g) : Good C (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Division by a constant. -/
theorem Good.div_const (hf : Good C f) (b : ℝ) : Good C (fun y => f y / b) := by
  simpa only [div_eq_inv_mul] using hf.const_mul b⁻¹

/-- Finite sums. -/
theorem good_sum {ι : Type*} (s : Finset ι) {F : ι → E3 → ℝ} (hF : ∀ i ∈ s, Good C (F i)) :
    Good C (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const (C := C) 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- Products of bounded functions. -/
theorem Good.mul_bdd (hf : Good C f) (hg : Good C g) {A B : ℝ} (hA : ∀ y, |f y| ≤ A)
    (hB : ∀ y, |g y| ≤ B) : Good C (fun y => f y * g y) := by
  obtain ⟨M, M0, hM⟩ := hf.lip
  obtain ⟨N, N0, hN⟩ := hg.lip
  have A0' : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have B0' : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨⟨A * N + M * B, by positivity, fun x y => ?_⟩, fun y hy =>
    (hf.smooth y hy).mul (hg.smooth y hy)⟩
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hA x) (hN x y) (abs_nonneg _) A0'
  have h2 := mul_le_mul (hM x y) (hB y) (abs_nonneg _) (mul_nonneg M0 dist_nonneg)
  linarith [show (A * N + M * B) * dist x y = A * (N * dist x y) + M * dist x y * B by ring]

/-- Composition with a function of one variable, Lipschitz on a set that holds the values. -/
theorem Good.comp (hf : Good C f) {φ : ℝ → ℝ} (s : Set ℝ) (hs : ∀ y, f y ∈ s) {K : ℝ}
    (K0 : 0 ≤ K) (hφ : ∀ u ∈ s, ∀ v ∈ s, |φ u - φ v| ≤ K * |u - v|)
    (hd : ∀ y, (∀ l, y ≠ C l) → ContDiffAt ℝ 2 φ (f y)) : Good C (fun y => φ (f y)) := by
  obtain ⟨M, M0, hM⟩ := hf.lip
  refine ⟨⟨K * M, mul_nonneg K0 M0, fun x y => ?_⟩, fun y hy =>
    (hd y hy).comp y (hf.smooth y hy)⟩
  rw [mul_assoc]
  exact (hφ _ (hs x) _ (hs y)).trans (mul_le_mul_of_nonneg_left (hM x y) K0)

/-- A bound on the derivative gives the Lipschitz bound on a convex set. -/
theorem lip_of_deriv {φ φ' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {K : ℝ}
    (hd : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (hb : ∀ x ∈ s, |φ' x| ≤ K) :
    ∀ u ∈ s, ∀ v ∈ s, |φ u - φ v| ≤ K * |u - v| := by
  intro u hu v hv
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := K)
    (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => by simpa using hb x hx) hv hu
  simpa using this

/-- `|‖y - c‖ - ‖y' - c‖| ≤ dist y y'`. -/
theorem abs_r_sub (c y y' : E3) : |‖y - c‖ - ‖y' - c‖| ≤ dist y y' := by
  rw [← dist_eq_norm, ← dist_eq_norm]; exact abs_dist_sub_le _ _ _

/-- The distance to a nucleus. -/
theorem good_r (C : Fin n → E3) (l : Fin n) : Good C (fun y => ‖y - C l‖) := by
  refine ⟨⟨1, zero_le_one, fun x y => ?_⟩, fun y hy => ?_⟩
  · rw [one_mul]; exact abs_r_sub _ _ _
  · exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (hy l))

/-! ### The cut-off `σ(r/R₀ - 1)` -/

/-- `b(r/R₀)`. -/
def cut (a : ℝ) (c y : E3) : ℝ := sig (‖y - c‖ / R0 a - 1)

/-- The cut-off is in `[0, 1]`. -/
theorem cut_mem (a : ℝ) (c y : E3) : 0 ≤ cut a c y ∧ cut a c y ≤ 1 := Chan.sig_mem _

/-- The cut-off is `1` beyond `2 R₀`. -/
theorem cut_one {a : ℝ} (hR : 0 < R0 a) {c y : E3} (h : 2 * R0 a ≤ ‖y - c‖) : cut a c y = 1 := by
  have h2 : 1 ≤ ‖y - c‖ / R0 a - 1 := by
    have : 2 ≤ ‖y - c‖ / R0 a := by rw [le_div_iff₀ hR]; exact h
    linarith
  unfold cut sig
  rw [ite_eq_right (by linarith), ite_eq_left h2]

/-- `σ` is `30`-Lipschitz. -/
theorem sig_lip (u v : ℝ) : |sig u - sig v| ≤ 30 * |u - v| :=
  lip_of_deriv convex_univ (fun x _ => hasDerivAt_sig x) (fun x _ => abs_s1_le x)
    u trivial v trivial

/-- The cut-off is Lipschitz with constant `30 / R₀`. -/
theorem cut_lip {a : ℝ} (hR : 0 < R0 a) (c y y' : E3) :
    |cut a c y - cut a c y'| ≤ 30 / R0 a * dist y y' := by
  refine (sig_lip _ _).trans ?_
  have e : ‖y - c‖ / R0 a - 1 - (‖y' - c‖ / R0 a - 1) = (‖y - c‖ - ‖y' - c‖) / R0 a := by ring
  rw [e, abs_div, abs_of_pos hR, div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_r_sub _ _ _) (by norm_num)) hR.le

/-- The cut-off is `C²` away from the centre. -/
theorem contDiffAt_cut (a : ℝ) {c y : E3} (hy : y ≠ c) : ContDiffAt ℝ 2 (cut a c) y :=
  contDiff_sig.contDiffAt.comp y
    ((((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)).div_const _).sub
      contDiffAt_const)

/-- The cut-off times a Lipschitz function that is `O(R₀)` near the centre is Lipschitz. -/
theorem cut_smul_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (hR : 0 < R0 a)
    (c : E3) (h : E3 → E) {L K : ℝ} (K0 : 0 ≤ K)
    (hL : ∀ y y', ‖h y - h y'‖ ≤ L * dist y y')
    (hK : ∀ y, ‖y - c‖ ≤ 2 * R0 a → ‖h y‖ ≤ K * R0 a) (y y' : E3) :
    ‖cut a c y • h y - cut a c y' • h y'‖ ≤ (L + 30 * K) * dist y y' := by
  have key : ∀ u v : E3, ‖v - c‖ ≤ 2 * R0 a →
      ‖cut a c u • h u - cut a c v • h v‖ ≤ (L + 30 * K) * dist u v := by
    intro u v hv
    have e : cut a c u • h u - cut a c v • h v
        = cut a c u • (h u - h v) + (cut a c u - cut a c v) • h v := by module
    have h1 : ‖cut a c u • (h u - h v)‖ ≤ L * dist u v := by
      rw [norm_smul, Real.norm_of_nonneg (cut_mem a c u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem a c u).2).trans (hL u v)
    have h2 : ‖(cut a c u - cut a c v) • h v‖ ≤ 30 / R0 a * dist u v * (K * R0 a) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (cut_lip hR c u v) (hK v hv) (norm_nonneg _)
        (mul_nonneg (div_nonneg (by norm_num) hR.le) dist_nonneg)
    have h3 : 30 / R0 a * dist u v * (K * R0 a) = 30 * K * dist u v := by field_simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 (h2.trans_eq h3)
  rcases le_total ‖y' - c‖ (2 * R0 a) with hy' | hy'
  · exact key y y' hy'
  rcases le_total ‖y - c‖ (2 * R0 a) with hy | hy
  · rw [norm_sub_rev, dist_comm]; exact key y' y hy
  · rw [cut_one hR hy, cut_one hR hy', one_smul, one_smul]
    exact (hL y y').trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-! ### The smoothed position -/

/-- `star` moves at most `61` times as far as the point. -/
theorem star_lip {a : ℝ} (hR : 0 < R0 a) (c y y' : E3) :
    ‖star a c y - star a c y'‖ ≤ 61 * dist y y' := by
  have h := cut_smul_lip hR c (fun y => y - c) (L := 1) (by norm_num : (0 : ℝ) ≤ 2)
    (fun u v => by rw [one_mul, dist_eq_norm, sub_sub_sub_cancel_right])
    (fun u hu => hu) y y'
  have e : star a c y - star a c y' = cut a c y • (y - c) - cut a c y' • (y' - c) := by
    unfold star cut; module
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

/-- `star` is `C²` away from the centre. -/
theorem contDiffAt_star (a : ℝ) {c y : E3} (hy : y ≠ c) : ContDiffAt ℝ 2 (star a c) y :=
  contDiffAt_const.add ((contDiffAt_cut a hy).smul (contDiffAt_id.sub contDiffAt_const))

/-- `ξ*` is Lipschitz and `C²` away from the nuclei. -/
theorem good_xistar {a : ℝ} (h : Large a) (hC : Equi a C) {i j : Fin n} (hij : j ≠ i) :
    Good C (fun y => xij (C i) (C j) a (star a (C i) y)) := by
  have hR : 0 < R0 a := lt_of_lt_of_le (by norm_num) h.R0_ge
  refine ⟨⟨122, by norm_num, fun x y => ?_⟩, fun y hy => ?_⟩
  · have key : ∀ c : E3, |‖star a (C i) x - c‖ - ‖star a (C i) y - c‖| ≤ 61 * dist x y := by
      intro c
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact star_lip hR _ _ _
    have h1 := abs_le.1 (key (C i))
    have h2 := abs_le.1 (key (C j))
    unfold xij
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e : (fun y => xij (C i) (C j) a (star a (C i) y))
        = fun y => ‖star a (C i) y - C j‖ - cut a (C i) y * ‖y - C i‖ + a := by
      funext z
      have : ‖star a (C i) z - C i‖ = cut a (C i) z * ‖z - C i‖ := by
        have e : star a (C i) z - C i = cut a (C i) z • (z - C i) := by
          unfold star cut; module
        rw [e, norm_smul, Real.norm_of_nonneg (cut_mem _ _ _).1]
      unfold xij; rw [this]
    have ne : star a (C i) y - C j ≠ 0 := by
      intro h0
      have e : star a (C i) y - C j = cut a (C i) y • (y - C i) - (C j - C i) := by
        unfold star cut; module
      rw [e, sub_eq_zero] at h0
      have h1 : cut a (C i) y * ‖y - C i‖ = a := by
        have := congrArg norm h0
        rwa [norm_smul, Real.norm_of_nonneg (cut_mem _ _ _).1, hC j i hij] at this
      have h2 : a ≤ ‖y - C i‖ := by
        rw [← h1]; exact mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _ _).2
      have h3 : cut a (C i) y = 1 := cut_one hR (h.two_R0.le.trans h2)
      rw [h3, one_smul, sub_left_inj] at h0
      exact hy j h0
    rw [e]
    exact ((((contDiffAt_star a (hy i)).sub contDiffAt_const).norm ℝ ne).sub
      ((contDiffAt_cut a (hy i)).mul ((good_r C i).smooth y hy))).add contDiffAt_const

/-- `ξ` is Lipschitz and `C²` away from the nuclei. -/
theorem good_xi (a : ℝ) (i j : Fin n) : Good C (fun y => xij (C i) (C j) a y) :=
  ((good_r C j).sub (good_r C i)).add (good_const a)

/-- `log (1 + ·)` composed with a nonnegative function. -/
theorem Good.log_one_add (hf : Good C f) (h0 : ∀ y, 0 ≤ f y) :
    Good C (fun y => Real.log (1 + f y)) := by
  refine hf.comp (φ := fun x => Real.log (1 + x)) (Ici 0) h0 zero_le_one
    (lip_of_deriv (φ' := fun x => 1 / (1 + x)) (convex_Ici 0)
      (fun x (hx : 0 ≤ x) => ?_) fun x (hx : 0 ≤ x) => ?_) fun y _ => ?_
  · exact ((hasDerivAt_id x).const_add 1).log (show 1 + x ≠ 0 by linarith)
  · rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_one (by linarith)]
    linarith
  · exact (contDiffAt_const.add contDiffAt_id).log
      (show 1 + f y ≠ 0 by have := h0 y; linarith)

/-! ### The residence function and the integrals -/

/-- `τ_R(|y - c|)`. -/
theorem good_tau {R : ℝ} (hR : 10 ≤ R) (l : Fin n) : Good C (fun y => tau R ‖y - C l‖) := by
  refine (good_r C l).comp (φ := tau R) (Ici 0) (fun y => norm_nonneg _) (K := 3) (by norm_num)
    (fun u hu v hv => tau_lip hR hu hv) fun y hy => ?_
  exact contDiffAt_tau hR (norm_pos_iff.2 (sub_ne_zero.2 (hy l)))

/-- `k_e(τ)`. -/
theorem Good.ke (c : Ch) {a : ℝ} (ha : 0 < a) (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) (hf : Good C f)
    (h0 : ∀ y, 0 ≤ f y) : Good C (fun y => ke c a (f y)) := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  refine hf.comp (φ := Results.Exchange.ke c a) (Ici 0) h0
    (K := c.C1 / a + c.C3 / mm a ^ 2 + c.C3 / mm a) (by positivity)
    (lip_of_deriv (convex_Ici 0) (fun x _ => hasDerivAt_ke c ha x) fun x _ => ?_)
    fun y _ => (contDiff_ke c ha).contDiffAt
  obtain ⟨u0, u1⟩ := ke1_bounds c ha h1 h3 x
  rw [abs_of_nonneg u0]; exact u1

/-- `κ_l(τ)`. -/
theorem Good.kl {a : ℝ} (ha : 0 < a) (hR : 0 < R0 a) (hf : Good C f) (h0 : ∀ y, 0 ≤ f y) :
    Good C (fun y => ∫ t in (0 : ℝ)..f y, kl1 a t) := by
  have hm : 0 < mm a := Real.rpow_pos_of_pos ha _
  have c0' : (0 : ℝ) ≤ 500 * c0 := by norm_num [c0]
  have e : (fun y => ∫ t in (0 : ℝ)..f y, kl1 a t) = fun y => klc a (f y) :=
    funext fun y => kl_eq ha hR (by linarith [h0 y])
  rw [e]
  refine hf.comp (φ := klc a) (Ici 0) h0 (K := 500 * c0 * (1 / R0 a + 1 / mm a))
    (mul_nonneg c0' (by positivity))
    (lip_of_deriv (convex_Ici 0) (fun x (hx : 0 ≤ x) => hasDerivAt_klc ha (by linarith))
      fun x (hx : 0 ≤ x) => ?_)
    fun y _ => contDiffAt_klc a (by linarith [h0 y])
  obtain ⟨u0, u1⟩ := kl1_bounds ha hR hx
  rw [abs_of_nonneg u0]; exact u1

/-- `log P(t)`. -/
theorem Good.logP (a : ℝ) (hf : Good C f) (h0 : ∀ y, 0 ≤ f y) :
    Good C (fun y => Real.log (Pch n a (f y))) := by
  have P1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Pch n a x := fun x hx => Chan.one_le_Pch hx
  have den : ∀ x : ℝ, 0 ≤ x → 0 < 1 + x / a ^ 2 := fun x hx => by
    have : 0 ≤ x / a ^ 2 := div_nonneg hx (sq_nonneg _)
    linarith
  have dP : ∀ x : ℝ, 0 ≤ x → HasDerivAt (Pch n a)
      ((1 * (1 + x / a ^ 2) - x * (1 / a ^ 2)) / (1 + x / a ^ 2) ^ 2 / (20000 * n)) x := by
    intro x hx
    exact (((hasDerivAt_id x).div (((hasDerivAt_id x).div_const (a ^ 2)).const_add 1)
      (den x hx).ne').div_const (20000 * (n : ℝ))).const_add 1
  refine hf.comp (φ := fun t => Real.log (Pch n a t)) (Ici 0) h0 zero_le_one
    (lip_of_deriv (convex_Ici 0) (fun x hx => (dP x hx).log (by linarith [P1 x hx]))
      fun x (hx : 0 ≤ x) => ?_) fun y _ => ?_
  · have e : 1 * (1 + x / a ^ 2) - x * (1 / a ^ 2) = 1 := by ring
    rw [e]
    have q1 : 1 ≤ (1 + x / a ^ 2) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hx (sq_nonneg _)))
    have h1 : 1 / (1 + x / a ^ 2) ^ 2 ≤ 1 := by rwa [div_le_one (by positivity)]
    have h2 : 1 / (1 + x / a ^ 2) ^ 2 / (20000 * n) ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [div_le_one (by positivity)]; linarith
    have h3 : 0 ≤ 1 / (1 + x / a ^ 2) ^ 2 / (20000 * (n : ℝ)) := by positivity
    have := P1 x hx
    rw [abs_of_nonneg (div_nonneg h3 (by linarith)), div_le_one (by linarith)]
    linarith
  · have hx := h0 y
    have d0 : ContDiffAt ℝ 2 (fun x : ℝ => x / (1 + x / a ^ 2)) (f y) :=
      contDiffAt_id.div (contDiffAt_const.add (contDiffAt_id.div_const _)) (den _ hx).ne'
    have d : ContDiffAt ℝ 2 (Pch n a) (f y) := contDiffAt_const.add (d0.div_const _)
    exact d.log (by linarith [P1 _ hx])

end ChanSize
end Results.Exchange

import Results.Exchange.Defs
import Results.Exchange.Corrector
import Results.Exchange.ChannelSize
import Results.Exchange.Upper
import Results.Exchange.Lower
import Results.Exchange.SlabSize
import Results.Exchange.Uniform.Sum
import Results.Exchange.Uniform.Limits

/-! Uniform approximation of the ground state on `M_δ` (package B21 of `notes/B/PLAN.md`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

set_option maxHeartbeats 800000 in
-- one long argument with a large context
/-- Section 9.3: both comparison functions are close to `Φ` on `M_δ`. -/
theorem close_on_M (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) (C4 : ℝ) {C5 : ℝ}
    (h5 : 1 ≤ C5) : ∃ T : ℝ, ∀ K, T ≤ K → ∀ d, 0 < d → d < 1 / 4 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Mdel C a p q d,
      x ∈ Om C a K p q ∧ |supF c C4 C5 K C a p q x - Phi C a p q x| ≤ ε * Phi C a p q x ∧
      |lowF c C5 K C a p q x - Phi C a p q x| ≤ ε * Phi C a p q x := by
  obtain ⟨h1, h3, h8, -⟩ := hc
  have hn3 : n ≤ 3 := by omega
  obtain ⟨A, hA⟩ := factor_le hn c h1 h3
  obtain ⟨A', hA'⟩ := factor_le_sharp hn c h1 h3
  obtain ⟨Af, hAf0, hAf⟩ := frep_size
  obtain ⟨B, hB0⟩ := tau_size
  have hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)) := fun R r hR hr =>
    ⟨(hB0 R r hR hr).1, (hB0 R r hR hr).2.2.1⟩
  obtain ⟨Am, hms⟩ := main_size (n := n) hn C5 h5
  set L : ℝ := 18 + 3 * |A| with hL
  have c00 : (0 : ℝ) < c0 := by norm_num [c0]
  refine ⟨max 2 ((L + 1) / c0), fun K hK d hd hd1 ε hε => ?_⟩
  have K2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have KL : L + 1 ≤ c0 * K := by
    have := le_trans (le_max_right _ _) hK
    rwa [div_le_iff₀' c00] at this
  set κ : ℝ := (Af⁻¹) ^ 2 * √(d / 6) * (Real.exp (-1) * (d / 4)) with hκ
  have κ0 : 0 < κ := by
    have : 0 < √(d / 6) := Real.sqrt_pos.2 (by positivity)
    positivity
  set P : ℝ := √Real.pi ^ n / κ with hP
  have pi1 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have P0 : 0 < P := div_pos (pow_pos (lt_of_lt_of_le one_pos pi1) _) κ0
  set K1 : ℝ := 6 * Real.log (3 / d) + 6 * |A'| with hK1
  set E1' : ℝ := Real.exp (c0 * (2 + 2 / d ^ 3)) + Real.exp (c0 / d) with hE1
  have ε3 : 0 < ε / 3 := by positivity
  have lim1 := (Unif.lim_plain (|C4| * Real.exp K1 * P)
    (|C4| * 27 * Real.exp (12 * |A|) * P) L hd).eventually_le_const ε3
  have lim2 := (Unif.lim_barr (27 * Real.exp (12 * |A|) * P * E1')
    (54 * Real.exp (12 * |A|) * P) (s := L + 1 / 4 - c0 * K) (t := L + 1 / 4) (b := c0 / 4)
    (by linarith) (by positivity)).eventually_le_const ε3
  have lim3 := ((Unif.lim_exp (1 / 4) (show 0 < d / 200 by positivity)).const_mul
    (2 * P)).eventually_le_const (show 2 * P * 0 < ε / 3 by rwa [mul_zero])
  filter_upwards [Unif.eventually_big hd B c.C8, hA, hA', hms K (by linarith) (min (ε / 6) 1)
    (lt_min (by positivity) one_pos), lim1, lim2, lim3] with a big hAa hA'a hKc l1 l2 l3
  intro C hC p q hpq x hxM
  have hx := big.pt hd hd1 hC hpq hxM
  obtain ⟨ha, l4, ld, -, eR, m1, ma, la⟩ := big.facts hd hd1
  have a1 : 1 ≤ a := by linarith [big.base]
  have l0 : 0 ≤ Real.log a := by linarith
  set rp := ‖x p - C p‖ with hrp
  set rq := ‖x q - C q‖ with hrq
  have hr : ∀ i, ‖x i - C i‖ ≤ a := fun i =>
    (hx.r_le i).trans (mul_le_of_le_one_left ha.le (by linarith))
  have tau3 : ∀ i, 0 ≤ ti C a i x ∧ ti C a i x ≤ ‖x i - C i‖ + 3 * Real.log a := fun i =>
    Unif.tau_up big hd hd1 hB (norm_nonneg _) (by linarith [hr i])
  obtain ⟨tp0, tp1⟩ := tau3 p
  obtain ⟨tq0, tq1⟩ := tau3 q
  rw [← hrp] at tp1
  rw [← hrq] at tq1
  have tsum : ti C a p x + ti C a q x ≤ a + 7 * Real.log a := by
    have := hx.sum
    have := big.dlog
    rw [← hrp, ← hrq] at *
    linarith
  have Klog : 2 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right K2 l0
  have trest : ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 4 * K * Real.log a := by
    intro i hip hiq
    have h1' := (tau3 i).2
    have h2' := hx.rest i hip hiq
    linarith
  have mRp : mm a ≤ ‖x p - C q‖ := by
    have := hx.Rp
    have := big.mmle
    have : 0 ≤ d * a := by positivity
    linarith
  have mRq : mm a ≤ ‖x q - C p‖ := by
    have := hx.Rq
    have := big.mmle
    have : 0 ≤ d * a := by positivity
    linarith
  have d3 : (0 : ℝ) ≤ 1 / d ^ 3 := by positivity
  have lam2 : 2 / d ^ 3 ≤ Lam a / 2 := by
    have e1 : (2 : ℝ) / d ^ 3 = (4 / d ^ 3) / 2 := by ring
    rw [e1]; exact div_le_div_of_nonneg_right big.lam (by norm_num)
  have d30 : (0 : ℝ) ≤ 2 / d ^ 3 := by positivity
  have lam0 : 0 < Lam a := Real.rpow_pos_of_pos ha _
  have Ep : exc (C p) (C q) a (x p) ≤ Lam a / 2 := hx.Ep.trans lam2
  have Eq' : exc (C q) (C p) a (x q) ≤ Lam a / 2 := hx.Eq.trans lam2
  have hOm : x ∈ Om C a K p q := by
    refine ⟨mRp, mRq, by linarith, by linarith, by linarith, fun i hip hiq => ?_⟩
    have := trest i hip hiq
    have : 0 ≤ K * Real.log a := by linarith
    linarith
  have heta : eta C a K p q x = 1 := by
    have m0 : 0 < mm a / 2 := by linarith
    have KL0 : 0 < 4 * K * Real.log a :=
      mul_pos (by linarith) (by linarith)
    have s1 : ∀ R : ℝ, mm a ≤ R → sig ((R - mm a / 2) / (mm a / 2)) = 1 := fun R hR =>
      Unif.sig_one (by rw [le_div_iff₀ m0]; linarith)
    have s2 : ∀ E : ℝ, E ≤ Lam a / 2 → sig ((Lam a - E) / (Lam a / 2)) = 1 := fun E hE =>
      Unif.sig_one (by rw [le_div_iff₀ (half_pos lam0)]; linarith)
    have s3 : sig ((a + 8 * K * Real.log a - ti C a p x - ti C a q x) / (4 * K * Real.log a))
        = 1 := Unif.sig_one (by rw [le_div_iff₀ KL0]; linarith)
    have s4 : (∏ i ∈ (Finset.univ.erase p).erase q,
        sig ((8 * K * Real.log a - ti C a i x) / (4 * K * Real.log a))) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      obtain ⟨hiq, hi⟩ := Finset.mem_erase.1 hi
      have := trest i (Finset.mem_erase.1 hi).1 hiq
      exact Unif.sig_one (by rw [le_div_iff₀ KL0]; linarith)
    unfold eta
    rw [s1 _ mRp, s1 _ mRq, s2 _ Ep, s2 _ Eq', s3, s4]
    norm_num
  have hDf : x ∈ Df C a K p q := by
    have := hx.sum
    have := big.dlog
    refine ⟨?_, by linarith, by linarith, by linarith, by linarith, fun i hip hiq => ?_⟩
    · rw [← hrp, ← hrq] at *
      linarith
    · have h2' := hx.rest i hip hiq
      linarith
  -- the lower bound of `Φ`
  set M0 := Real.exp (∑ i, -‖x i - C i‖) with hM0
  set Wp := (1 + 2 * a) / (1 + xij (C p) (C q) a (x p)) with hWp
  set Wq := (1 + 2 * a) / (1 + xij (C q) (C p) a (x q)) with hWq
  have xi_mem : ∀ i j : Fin n, i ≠ j → ∀ y : E3,
      0 ≤ xij (C i) (C j) a y ∧ xij (C i) (C j) a y ≤ 2 * a := by
    intro i j hij y
    refine ⟨Chan.xij_nonneg (hC i j hij), ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub y (C i) (C j)
    rw [hC i j hij] at this
    unfold xij; linarith
  have W1 : ∀ i j : Fin n, i ≠ j → ∀ y : E3, 1 ≤ (1 + 2 * a) / (1 + xij (C i) (C j) a y) := by
    intro i j hij y
    obtain ⟨u, v⟩ := xi_mem i j hij y
    rw [one_le_div (by linarith)]; linarith
  have Wp1 : 1 ≤ Wp := W1 p q hpq _
  have Wq1 : 1 ≤ Wq := W1 q p hpq.symm _
  have eU : Uprod C x = M0 / √Real.pi ^ n := by
    unfold Uprod hyd
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have U0 : 0 ≤ Uprod C x := by rw [eU]; positivity
  have Phi0 : 0 ≤ Phi C a p q x := mul_nonneg U0 (Real.exp_pos _).le
  obtain ⟨S1, -⟩ := Unif.stars_M big hd hd1 hx
  have Sp : stars C a x p = x p := S1 p (Or.inl rfl)
  have Sq : stars C a x q = x q := S1 q (Or.inr rfl)
  set ξ := xiS C a p q x with hξ
  have ξlow : d * √a / 2 ≤ ξ := by
    have e : ξ = ‖x q - x p‖ + slab C a p q x := by
      rw [hξ]; unfold xiS slab; rw [Sp, Sq]
    have s := (abs_le.1 hx.slab_le).1
    have := hx.sep
    have := big.sq
    rw [e]; linarith
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) ξlow
  have fξ := hAf ξ ξ0
  have f2 := hAf (2 * a) (by linarith)
  have f20 : 0 < frep (2 * a) :=
    lt_of_lt_of_le (mul_pos (inv_pos.2 hAf0) (Real.sqrt_pos.2 (by linarith))) f2.1
  have fξ0 : 0 < frep ξ :=
    lt_of_lt_of_le (mul_pos (inv_pos.2 hAf0) (Real.sqrt_pos.2 (by linarith))) fξ.1
  have ratio : (Af⁻¹) ^ 2 * √(d / 6) * a ^ (-(1 / 4) : ℝ) ≤ frep ξ / frep (2 * a) := by
    rw [le_div_iff₀ f20]
    have e : √(d / 6) * a ^ (-(1 / 4) : ℝ) * √(3 * a) = √(d * √a / 2) := by
      have e1 : a ^ (-(1 / 4) : ℝ) = √(a ^ (-(1 / 2) : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; norm_num
      have e2 : a ^ (-(1 / 2) : ℝ) * a = √a := by
        rw [Real.sqrt_eq_rpow]
        nth_rewrite 2 [show a = a ^ (1 : ℝ) from (Real.rpow_one a).symm]
        rw [← Real.rpow_add ha]; norm_num
      rw [e1, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← e2]
      congr 1; ring
    have u1 : frep (2 * a) ≤ Af * √(3 * a) :=
      f2.2.1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hAf0.le)
    have u2 : Af⁻¹ * √(d * √a / 2) ≤ frep ξ :=
      le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (inv_pos.2 hAf0).le) fξ.1
    refine le_trans (mul_le_mul_of_nonneg_left u1 (by positivity)) (le_trans (le_of_eq ?_) u2)
    rw [← e]; field_simp
  have eF : Real.exp (-1) * (d / 4)
      ≤ Real.exp (Fpq a (ti C a p x) (ti C a q x)) := by
    set t1 := ti C a p x
    set t2 := ti C a q x
    have hmax : |t1 - t2| ≤ (1 - d / 4) * a := by
      have up : ∀ i, i = p ∨ i = q → ti C a i x ≤ (1 - d / 4) * a := by
        intro i _
        have h1' := (tau3 i).2
        have h2' := hx.r_le i
        have := big.loga
        linarith
      have u1 := up p (Or.inl rfl)
      have u2 := up q (Or.inr rfl)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have h1' : d / 4 ≤ 1 - |t1 - t2| / a := by
      have : |t1 - t2| / a ≤ 1 - d / 4 := by rwa [div_le_iff₀ ha]
      linarith
    have h2' : Real.log (d / 4) ≤ Real.log (1 - |t1 - t2| / a) :=
      Real.log_le_log (by positivity) h1'
    have h3' : Real.log (d / 4) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    have h4' : (t1 + t2) / (2 * a) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h5' : 0 ≤ |t1 - t2| / (2 * a) := by positivity
    have e : Real.exp (-1) * (d / 4) = Real.exp (-1 + Real.log (d / 4)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    rw [e, Real.exp_le_exp]
    unfold Fpq
    rw [neg_div]
    linarith
  have ePhi : Phi C a p q x = Uprod C x
      * (frep ξ / frep (2 * a) * Real.exp (Fpq a (ti C a p x) (ti C a q x))) * (Wp * Wq) := by
    have q1 : 0 < frep ξ / frep (2 * a) := div_pos fξ0 f20
    have inv : ∀ z : ℝ, 0 < z → Real.exp (-Real.log (z / (1 + 2 * a))) = (1 + 2 * a) / z := by
      intro z hz
      rw [Real.exp_neg, Real.exp_log (div_pos hz (by linarith)), inv_div]
    have pp := (xi_mem p q hpq (x p)).1
    have qq := (xi_mem q p hpq.symm (x q)).1
    unfold Phi hfun
    rw [← hξ, Sp, Sq, Real.exp_add, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
      Real.exp_log q1, inv _ (by linarith), inv _ (by linarith), ← hWp, ← hWq]
    ring
  have star : M0 * (Wp * Wq) ≤ P * a ^ (1 / 4 : ℝ) * Phi C a p q x := by
    have low : κ * a ^ (-(1 / 4) : ℝ)
        ≤ frep ξ / frep (2 * a) * Real.exp (Fpq a (ti C a p x) (ti C a q x)) := by
      have := mul_le_mul ratio eF (by positivity) (div_pos fξ0 f20).le
      refine le_trans (le_of_eq ?_) this
      rw [hκ]; ring
    have h1' : Uprod C x * (κ * a ^ (-(1 / 4) : ℝ)) * (Wp * Wq) ≤ Phi C a p q x := by
      rw [ePhi]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low U0)
        (mul_nonneg (by linarith) (by linarith))
    have e : M0 * (Wp * Wq) = P * a ^ (1 / 4 : ℝ)
        * (Uprod C x * (κ * a ^ (-(1 / 4) : ℝ)) * (Wp * Wq)) := by
      have h4 : a ^ (1 / 4 : ℝ) * a ^ (-(1 / 4) : ℝ) = 1 := by
        rw [← Real.rpow_add ha]; norm_num
      have pn : √Real.pi ^ n ≠ 0 := (pow_pos (lt_of_lt_of_le one_pos pi1) _).ne'
      rw [eU, hP]
      field_simp
      linear_combination (-M0) * h4
    rw [e]
    exact mul_le_mul_of_nonneg_left h1' (mul_nonneg P0.le (Real.rpow_nonneg ha.le _))
  set Q := P * a ^ (1 / 4 : ℝ) * Phi C a p q x with hQ
  have Q0 : 0 ≤ Q := mul_nonneg (mul_nonneg P0.le (Real.rpow_nonneg ha.le _)) Phi0
  have M00 : 0 < M0 := Real.exp_pos _
  have M0Q : M0 ≤ Q :=
    le_trans (le_mul_of_one_le_right M00.le (one_le_mul_of_one_le_of_one_le Wp1 Wq1)) star
  -- the channels
  have eL : Real.exp (L * Real.log a) = a ^ L := by
    rw [Real.rpow_def_of_pos ha, mul_comm]
  set Yb := 27 * Real.exp (12 * |A|) * a ^ L * M0 with hYb
  have Yb0 : 0 ≤ Yb := by
    have := Real.rpow_nonneg ha.le L
    positivity
  have gen : ∀ v : Fin n → Ver n, Unif.Vpq p q v → ∀ s : ℝ,
      ∑ i, Unif.Bfr C x v i ≤ s → 0 ≤ Yfun c C a v x ∧ Yfun c C a v x ≤ Yb * Real.exp s := by
    intro v hv s hs
    obtain ⟨y0, y1⟩ := Unif.Y_M hn3 big hd hd1 h8 hB hC hx (hAa C hC) hv
    refine ⟨y0, y1.trans ?_⟩
    rw [hYb, hM0, ← eL, ← hL, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    linarith
  have Bzero : ∀ v : Fin n → Ver n, ∀ i, v i ≠ .front → Unif.Bfr C x v i = 0 := by
    intro v i hv
    unfold Unif.Bfr
    split
    · rename_i h; exact absurd h hv
    · rfl
  have Bone : ∀ v : Fin n → Ver n, ∀ i, v i = .front → Unif.Bfr C x v i = c0 * ‖x i - C i‖ := by
    intro v i hv
    unfold Unif.Bfr; rw [hv]
  have Yfr : 0 ≤ Yfun c C a (vfr p q) x
      ∧ Yfun c C a (vfr p q) x ≤ Yb * Real.exp (c0 * (a + 2 + 2 / d ^ 3)) := by
    refine gen _ (fun i l h => ?_) _ ?_
    · unfold vfr at h; split_ifs at h
    have e : ∀ i, Unif.Bfr C x (vfr p q) i
        = (if i = p then c0 * rp else 0) + (if i = q then c0 * rq else 0) := by
      intro i
      by_cases hip : i = p
      · have hiq : i ≠ q := hip ▸ hpq
        rw [Bone _ _ (by simp [vfr, hip]), ite_eq_left hip, ite_eq_right hiq, add_zero, hrp, hip]
      by_cases hiq : i = q
      · rw [Bone _ _ (by simp [vfr, hiq]), ite_eq_right hip, ite_eq_left hiq, zero_add, hrq, hiq]
      rw [Bzero _ _ (by simp [vfr, hip, hiq]), ite_eq_right hip, ite_eq_right hiq, add_zero]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ p (fun _ => c0 * rp),
      Finset.sum_ite_eq' Finset.univ q (fun _ => c0 * rq), ite_eq_left (Finset.mem_univ p),
      ite_eq_left (Finset.mem_univ q), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ c00.le
    have := hx.sum
    rwa [← hrp, ← hrq] at this
  have Yone : ∀ j, j ≠ p → j ≠ q → 0 ≤ Yfun c C a (vone j) x
      ∧ Yfun c C a (vone j) x ≤ Yb * Real.exp (c0 / d) := by
    intro j hjp hjq
    refine gen _ (fun i l h => ?_) _ ?_
    · unfold vone at h; split_ifs at h
    rw [Finset.sum_eq_single j]
    · rw [Bone _ _ (by simp [vone])]
      have := mul_le_mul_of_nonneg_left (hx.rest j hjp hjq) c00.le
      rwa [mul_one_div] at this
    · intro i _ hij
      exact Bzero _ _ (by simp [vone, hij])
    · simp
  have Ylat : ∀ u w : Fin n, (u = p ∧ w = q) ∨ (u = q ∧ w = p) →
      0 ≤ Yfun c C a (vlat u w) x ∧ Yfun c C a (vlat u w) x ≤ Yb := by
    intro u w huw
    have := gen (vlat u w) (fun i l h => by
      unfold vlat at h
      split_ifs at h with hi
      obtain rfl := Ver.lat.inj h
      rw [hi]; exact huw) 0 (le_of_eq (Finset.sum_eq_zero fun i _ => Bzero _ _ (by
        unfold vlat; split_ifs <;> simp)))
    rwa [Real.exp_zero, mul_one] at this
  have Ypl : 0 ≤ Yfun c C a (fun _ => .plain) x ∧ Yfun c C a (fun _ => .plain) x
      ≤ (Real.exp K1 + 27 * Real.exp (12 * |A|) * a ^ L * Real.exp (-(d / 2) * a)) * Q := by
    have hv : Unif.Vpq p q (fun _ : Fin n => Ver.plain) := fun i l h => by cases h
    refine ⟨(Unif.Y_M hn3 big hd hd1 h8 hB hC hx (hAa C hC) hv).1, ?_⟩
    unfold Yfun
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (id : Fin n → Fin n)), add_mul]
    refine add_le_add ?_ ?_
    · have := Unif.Yid_M hn3 big hd hd1 hC hpq hx (hA'a C hC)
      rw [Real.exp_add, ← hM0, ← hK1, ← hWp, ← hWq] at this
      refine this.trans ?_
      have e : M0 * Real.exp K1 * Wp * Wq = Real.exp K1 * (M0 * (Wp * Wq)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left star (Real.exp_pos _).le
    · have zb : ∀ i, Unif.Bfr C x (fun _ : Fin n => Ver.plain) i = 0 := fun i =>
        Bzero _ _ (by simp)
      set W := Real.exp (12 * |A|) * a ^ L * Real.exp (-(d / 2) * a) * M0 with hW
      have W0 : 0 ≤ W := by
        have := Real.rpow_nonneg ha.le L
        positivity
      have each : ∀ α ∈ Finset.univ.erase (id : Fin n → Fin n),
          Ychan c C a (fun _ => .plain) α x ≤ W := by
        intro α hα
        refine (Unif.Ychan_M hn3 big hd hd1 h8 hB hC hx (hAa C hC) hv α).trans (le_of_eq ?_)
        rw [ite_eq_right (Finset.mem_erase.1 hα).1, ← hL, hW, hM0, ← eL]
        simp only [zb, add_zero]
        rw [← Real.exp_add (12 * |A|), ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      refine (Finset.sum_le_sum each).trans ?_
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => W0) ((Unif.sum_const_le hn3 W0).trans ?_)
      have e : 27 * W = 27 * Real.exp (12 * |A|) * a ^ L * Real.exp (-(d / 2) * a) * M0 := by
        rw [hW]; ring
      rw [e]
      have := Real.rpow_nonneg ha.le L
      exact mul_le_mul_of_nonneg_left M0Q (by positivity)
  -- the three small quantities
  have small1 : |C4| * √(mm a / a) * Yfun c C a (fun _ => .plain) x
      ≤ ε / 3 * Phi C a p q x := by
    rw [Unif.sqrt_mm_div ha]
    have am := Real.rpow_nonneg ha.le (-(12 / 25) : ℝ)
    refine (mul_le_mul_of_nonneg_left Ypl.2 (mul_nonneg (abs_nonneg _) am)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right l1 Phi0)
    rw [hQ, Real.rpow_add ha (-(12 / 25) + L), Real.rpow_add ha (-(12 / 25)) L,
      Real.rpow_add ha (-(12 / 25)) (1 / 4)]
    ring
  have barr0 : 0 ≤ barr c K C a p q x ∧ barr c K C a p q x ≤ ε / 3 * Phi C a p q x := by
    have ak := Real.rpow_nonneg ha.le (-c0 * K)
    have third : ∀ i ∈ (Finset.univ.erase p).erase q, 0 ≤ Yfun c C a (vone i) x
        ∧ Yfun c C a (vone i) x ≤ Yb * Real.exp (c0 / d) := by
      intro i hi
      obtain ⟨hiq, hi⟩ := Finset.mem_erase.1 hi
      exact Yone i (Finset.mem_erase.1 hi).1 hiq
    have L1 := Ylat p q (Or.inl ⟨rfl, rfl⟩)
    have L2 := Ylat q p (Or.inr ⟨rfl, rfl⟩)
    refine ⟨?_, ?_⟩
    · unfold barr
      refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ak (Real.exp_pos _).le) Yfr.1)
        (mul_nonneg (Real.exp_pos _).le (add_nonneg L1.1 L2.1)))
        (Finset.sum_nonneg fun i hi => mul_nonneg ak (third i hi).1)
    have t1 : a ^ (-c0 * K) * Real.exp (-c0 * a) * Yfun c C a (vfr p q) x
        ≤ a ^ (-c0 * K) * (Yb * Real.exp (c0 * (2 + 2 / d ^ 3))) := by
      have e : a ^ (-c0 * K) * (Yb * Real.exp (c0 * (2 + 2 / d ^ 3)))
          = a ^ (-c0 * K) * Real.exp (-c0 * a)
            * (Yb * Real.exp (c0 * (a + 2 + 2 / d ^ 3))) := by
        have : Real.exp (c0 * (2 + 2 / d ^ 3))
            = Real.exp (-c0 * a) * Real.exp (c0 * (a + 2 + 2 / d ^ 3)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left Yfr.2 (mul_nonneg ak (Real.exp_pos _).le)
    have t2 : Real.exp (-c0 * Lam a / 4) * (Yfun c C a (vlat p q) x + Yfun c C a (vlat q p) x)
        ≤ Real.exp (-c0 * Lam a / 4) * (2 * Yb) :=
      mul_le_mul_of_nonneg_left (by linarith [L1.2, L2.2]) (Real.exp_pos _).le
    have t3 : ∑ i ∈ (Finset.univ.erase p).erase q, a ^ (-c0 * K) * Yfun c C a (vone i) x
        ≤ a ^ (-c0 * K) * (Yb * Real.exp (c0 / d)) := by
      have card : ((Finset.univ.erase p).erase q).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
        omega
      have M : 0 ≤ a ^ (-c0 * K) * (Yb * Real.exp (c0 / d)) :=
        mul_nonneg ak (mul_nonneg Yb0 (Real.exp_pos _).le)
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        mul_le_mul_of_nonneg_left (third i hi).2 ak).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left M (by exact_mod_cast card)
    have total : barr c K C a p q x
        ≤ Yb * (a ^ (-c0 * K) * E1' + 2 * Real.exp (-c0 * Lam a / 4)) := by
      unfold barr
      refine (add_le_add (add_le_add t1 t2) t3).trans_eq ?_
      rw [hE1]; ring
    refine total.trans ?_
    have h1' : Yb ≤ 27 * Real.exp (12 * |A|) * a ^ L * Q := by
      have := Real.rpow_nonneg ha.le L
      exact mul_le_mul_of_nonneg_left M0Q (by positivity)
    have h2' : 0 ≤ a ^ (-c0 * K) * E1' + 2 * Real.exp (-c0 * Lam a / 4) := by
      rw [hE1]; positivity
    refine (mul_le_mul_of_nonneg_right h1' h2').trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right l2 Phi0)
    have e1 : a ^ (L + 1 / 4 - c0 * K) = a ^ L * a ^ (1 / 4 : ℝ) * a ^ (-c0 * K) := by
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]; congr 1; ring
    have e2 : Real.exp (-(c0 / 4) * Lam a) = Real.exp (-c0 * Lam a / 4) := by
      congr 1; ring
    rw [hQ, e1, e2, Real.rpow_add ha L (1 / 4)]
    ring
  have small3 : Uprod C x * (Real.exp (-(‖x p - C q‖ - 2 * mm a) / 50)
      + Real.exp (-(‖x q - C p‖ - 2 * mm a) / 50)) ≤ ε / 3 * Phi C a p q x := by
    have each : ∀ R : ℝ, d * a / 2 ≤ R →
        Real.exp (-(R - 2 * mm a) / 50) ≤ Real.exp (-(d / 200) * a) := by
      intro R hR
      rw [Real.exp_le_exp]
      have := big.mmle
      have : 0 ≤ d * a := by positivity
      linarith
    have UQ : Uprod C x ≤ Q := by
      rw [eU]
      exact le_trans (div_le_self M00.le (one_le_pow₀ pi1)) M0Q
    refine (mul_le_mul UQ (add_le_add (each _ hx.Rp) (each _ hx.Rq))
      (by positivity) Q0).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right l3 Phi0)
    rw [hQ]; ring
  have expKc : ∀ t : ℝ, |t| ≤ |Kcor C5 C a p q x| → |Real.exp t - 1| ≤ ε / 3 := by
    intro t ht
    have h1' := ht.trans (hKc C hC p q hpq x |>.1 hDf)
    have h2' := Real.abs_exp_sub_one_le (h1'.trans (min_le_right _ _))
    have := h1'.trans (min_le_left _ _)
    linarith
  have main : ∀ t : ℝ, |t| ≤ |Kcor C5 C a p q x| →
      |Uprod C x * Real.exp (hfun C a p q x + t) - Phi C a p q x|
        ≤ ε / 3 * Phi C a p q x := by
    intro t ht
    have e : Uprod C x * Real.exp (hfun C a p q x + t) - Phi C a p q x
        = Phi C a p q x * (Real.exp t - 1) := by
      unfold Phi; rw [Real.exp_add]; ring
    rw [e, abs_mul, abs_of_nonneg Phi0, mul_comm (ε / 3)]
    exact mul_le_mul_of_nonneg_left (expKc t ht) Phi0
  refine ⟨hOm, ?_, ?_⟩
  · have h1' := abs_le.1 (main (Kcor C5 C a p q x) le_rfl)
    have e : C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x
        = C4 * (√(mm a / a) * Yfun c C a (fun _ => .plain) x) := by ring
    have s : |C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x| ≤ ε / 3 * Phi C a p q x := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg Ypl.1]
      exact small1
    have h2' := abs_le.1 s
    unfold supF
    rw [heta, mul_one, abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, barr0.1, barr0.2]
  · have h1' := abs_le.1 (main (-Kcor C5 C a p q x) (by rw [abs_neg]))
    rw [← sub_eq_add_neg] at h1'
    have u0 : 0 ≤ Uprod C x * (Real.exp (-(‖x p - C q‖ - 2 * mm a) / 50)
        + Real.exp (-(‖x q - C p‖ - 2 * mm a) / 50)) := mul_nonneg U0 (by positivity)
    unfold lowF
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, barr0.1, barr0.2]

/-- The weighted slab integral of a function that is below the upper function. -/
theorem Unif.Nsl_le {C : Fin n → E3} {a : ℝ} {p q : Fin n} {φ M E B : Pos n → ℝ}
    (T : Set (Pos n)) (hE : AEMeasurable E) (hB : AEMeasurable B)
    (h : ∀ᵐ x, 0 ≤ φ x ∧ φ x ≤ 3 * (M x + E x + B x)) :
    Nsl C a p q φ T ≤ 27 * (Nsl C a p q M T + Nsl C a p q E T + Nsl C a p q B T) := by
  unfold Nsl
  set S := T ∩ {x | |slab C a p q x| ≤ 2}
  have w : Measurable (omg C p q) := by
    unfold omg
    exact Continuous.measurable (by fun_prop)
  have w0 : ∀ x, 0 ≤ omg C p q x := fun x => (Real.exp_pos _).le
  have meas : ∀ g : Pos n → ℝ, AEMeasurable g →
      AEMeasurable (fun x => ENNReal.ofReal (g x ^ 2 * omg C p q x)) (volume.restrict S) :=
    fun g hg => ((hg.restrict.pow_const 2).mul w.aemeasurable).ennreal_ofReal
  have step : ∫⁻ x in S, ENNReal.ofReal (φ x ^ 2 * omg C p q x)
      ≤ ∫⁻ x in S, 27 * (ENNReal.ofReal (M x ^ 2 * omg C p q x)
        + (ENNReal.ofReal (E x ^ 2 * omg C p q x)
          + ENNReal.ofReal (B x ^ 2 * omg C p q x))) := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with x hx
    have e : (27 : ENNReal) = ENNReal.ofReal 27 := by norm_num
    have m0 : ∀ g : ℝ, 0 ≤ g ^ 2 * omg C p q x := fun g => mul_nonneg (sq_nonneg _) (w0 x)
    rw [e, ← ENNReal.ofReal_add (m0 _) (m0 _), ← ENNReal.ofReal_add (m0 _)
      (add_nonneg (m0 _) (m0 _)), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_le_pow_left₀ hx.1 hx.2 2
    have h2 : (3 * (M x + E x + B x)) ^ 2 ≤ 27 * (M x ^ 2 + E x ^ 2 + B x ^ 2) := by
      nlinarith [sq_nonneg (M x - E x), sq_nonneg (M x - B x), sq_nonneg (E x - B x)]
    have := mul_le_mul_of_nonneg_right (h1.trans h2) (w0 x)
    linarith
  refine step.trans_eq ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right' _
    ((meas E hE).fun_add (meas B hB)), lintegral_add_right' _ (meas B hB), add_assoc]

/-- (9.5) and the uniform approximation, for the ground state. -/
theorem ground_slab (hn : n = 2 ∨ n = 3) :
    (∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      Nsl C a p q G.φ Set.univ ≤ ENNReal.ofReal (A * exchangeScale a)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ᶠ a in atTop,
      ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      Nsl C a p q G.φ (Mdel C a p q d)ᶜ ≤ ENNReal.ofReal (ε * exchangeScale a)) ∧
    ∀ d, 0 < d → d < 1 / 4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
      ∀ G : Ground C a, ∀ p q, p ≠ q → ∀ᵐ x, x ∈ Mdel C a p q d →
      |G.φ x - Phi C a p q x| ≤ ε * Phi C a p q x := by
  obtain ⟨c, hc⟩ := channels (n := n) hn
  obtain ⟨C5, h5⟩ := main_residual (n := n) hn
  obtain ⟨C4, T1, C40, hup⟩ := upper_bound hn hc h5
  obtain ⟨T2, hbarr⟩ := slab_barr hn hc
  obtain ⟨⟨Am, hmain⟩, hmaind⟩ := slab_main (n := n) hn h5.1
  obtain ⟨T3, hclose⟩ := close_on_M hn hc C4 h5.1
  obtain ⟨T4, hlow⟩ := lower_bound hn hc h5
  obtain ⟨h1, h3, h8, -⟩ := id hc
  set K : ℝ := max (max 4 T1) (max T2 (max T3 T4)) with hK
  have K4 : 4 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have K1 : T1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have K2 : T2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have K3 : T3 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have K4' : T4 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have scale0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ exchangeScale a := fun a ha =>
    mul_nonneg (Real.rpow_nonneg ha _) (Real.exp_pos _).le
  -- the splitting of the slab integral
  have split : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      ∀ T : Set (Pos n), Nsl C a p q G.φ T ≤ 27 * (Nsl C a p q (fun x => Uprod C x
          * Real.exp (hfun C a p q x + Kcor C5 C a p q x) * eta C a K p q x) T
        + Nsl C a p q (fun x => C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x) Set.univ
        + Nsl C a p q (barr c K C a p q) Set.univ) := by
    filter_upwards [hup K K1, chan_nice hn c h1 h3 h8, eventually_ge_atTop (1 : ℝ)]
      with a hu hnice ha1
    intro C hC G p q hpq T
    have Ym : ∀ v : Fin n → Ver n, Vok v → AEMeasurable (Yfun c C a v) := fun v hv =>
      (hnice C hC v hv).2.2.1.aestronglyMeasurable.aemeasurable
    have Y0 : ∀ v : Fin n → Ver n, Vok v → ∀ x, 0 ≤ Yfun c C a v x := fun v hv x =>
      ((hnice C hC v hv).1 x).le
    have vpl : Vok (fun _ : Fin n => Ver.plain) := fun i => by simp
    have vf : Vok (vfr p q) := fun i h => by unfold vfr at h; split_ifs at h
    have vo : ∀ j : Fin n, Vok (vone j) := fun j i h => by unfold vone at h; split_ifs at h
    have vl : ∀ u w : Fin n, u ≠ w → Vok (vlat u w) := fun u w huw i h => by
      unfold vlat at h
      split_ifs at h with hi
      exact huw (hi.symm.trans (Ver.lat.inj h).symm)
    have hE : AEMeasurable (fun x => C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x) :=
      (Ym _ vpl).const_mul _
    have hBm : AEMeasurable (barr c K C a p q) := by
      unfold barr
      refine AEMeasurable.fun_add (AEMeasurable.fun_add ((Ym _ vf).const_mul _)
        (((Ym _ (vl p q hpq)).fun_add (Ym _ (vl q p hpq.symm))).const_mul _)) ?_
      exact Finset.aemeasurable_fun_sum _ fun i _ => (Ym _ (vo i)).const_mul _
    have hE0 : ∀ x, 0 ≤ C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x := fun x =>
      mul_nonneg (mul_nonneg C40 (Real.sqrt_nonneg _)) (Y0 _ vpl x)
    have hB0 : ∀ x, 0 ≤ barr c K C a p q x := by
      intro x
      have ak : 0 ≤ a ^ (-c0 * K) := Real.rpow_nonneg (by linarith) _
      unfold barr
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ak (Real.exp_pos _).le) (Y0 _ vf x))
        (mul_nonneg (Real.exp_pos _).le (add_nonneg (Y0 _ (vl p q hpq) x)
          (Y0 _ (vl q p hpq.symm) x))))
        (Finset.sum_nonneg fun i _ => mul_nonneg ak (Y0 _ (vo i) x))
    have hM0 : ∀ x, 0 ≤ Uprod C x * Real.exp (hfun C a p q x + Kcor C5 C a p q x)
        * eta C a K p q x := by
      intro x
      have U0 : 0 ≤ Uprod C x := Finset.prod_nonneg fun i _ => by unfold hyd; positivity
      have s0 : ∀ t : ℝ, 0 ≤ sig t := fun t => (Chan.sig_mem t).1
      have e0 : 0 ≤ eta C a K p q x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (s0 _) (s0 _)) (s0 _)) (s0 _))
          (s0 _)) (Finset.prod_nonneg fun _ _ => s0 _)
      exact mul_nonneg (mul_nonneg U0 (Real.exp_pos _).le) e0
    have s1 : 1 ≤ √a := Real.one_le_sqrt.2 ha1
    have two : 2 / √a ≤ 2 := div_le_self (by norm_num) s1
    have key : ∀ᵐ x, 0 ≤ G.φ x ∧ G.φ x ≤ 3 * (Uprod C x
          * Real.exp (hfun C a p q x + Kcor C5 C a p q x) * eta C a K p q x
        + C4 * √(mm a / a) * Yfun c C a (fun _ => .plain) x + barr c K C a p q x) := by
      filter_upwards [hu C hC G p q hpq] with x hx
      refine ⟨G.nonneg x, hx.trans ?_⟩
      unfold supF
      exact mul_le_mul_of_nonneg_right (by linarith)
        (add_nonneg (add_nonneg (hM0 x) (hE0 x)) (hB0 x))
    refine (Unif.Nsl_le T hE hBm key).trans ?_
    have mono : ∀ g : Pos n → ℝ, Nsl C a p q g T ≤ Nsl C a p q g Set.univ := fun g =>
      lintegral_mono_set (Set.inter_subset_inter_left _ (Set.subset_univ _))
    exact mul_le_mul_right (add_le_add (add_le_add le_rfl (mono _)) (mono _)) _
  have sum3 : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ X Y Z : ENNReal, X ≤ ENNReal.ofReal s →
      Y ≤ ENNReal.ofReal t → Z ≤ ENNReal.ofReal t →
      27 * (X + Y + Z) ≤ ENNReal.ofReal (27 * (s + t + t)) := by
    intro s t hs ht X Y Z hX hY hZ
    have e : (27 : ENNReal) = ENNReal.ofReal 27 := by norm_num
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (add_nonneg hs ht) ht,
      ENNReal.ofReal_add hs ht, ← e]
    exact mul_le_mul_right (add_le_add (add_le_add hX hY) hZ) _
  refine ⟨⟨27 * (|Am| + 1 + 1), ?_⟩, fun ε hε => ?_, fun d hd hd1 ε hε => ?_⟩
  · filter_upwards [split, hmain K K4, slab_end hn hc C4 1 one_pos, hbarr K K2 1 one_pos,
      eventually_ge_atTop (0 : ℝ)] with a hs hm he hb ha0
    intro C hC G p q hpq
    have S0 := scale0 a ha0
    refine (hs C hC G p q hpq _).trans ?_
    refine (sum3 (|Am| * exchangeScale a) (1 * exchangeScale a)
      (mul_nonneg (abs_nonneg _) S0) (mul_nonneg zero_le_one S0) _ _ _
      ((hm C hC p q hpq).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) S0)))
      (he C hC p q hpq) (hb C hC p q hpq)).trans_eq ?_
    congr 1; ring
  · have ε0 : 0 < ε / 81 := by positivity
    obtain ⟨d₀, hd₀, hm⟩ := hmaind (ε / 81) ε0
    refine ⟨d₀, hd₀, fun d hd hdd => ?_⟩
    filter_upwards [split, hm d hd hdd K K4, slab_end hn hc C4 _ ε0, hbarr K K2 _ ε0,
      eventually_ge_atTop (0 : ℝ)] with a hs hm he hb ha0
    intro C hC G p q hpq
    have S0 := scale0 a ha0
    refine (hs C hC G p q hpq _).trans ?_
    refine (sum3 _ _ (mul_nonneg ε0.le S0) (mul_nonneg ε0.le S0) _ _ _ (hm C hC p q hpq)
      (he C hC p q hpq) (hb C hC p q hpq)).trans_eq ?_
    congr 1; ring
  · set δ := min (ε / 3) 1 with hδ
    have δ0 : 0 < δ := lt_min (by positivity) one_pos
    have δ1 : δ ≤ 1 := min_le_right _ _
    have δε : δ ≤ ε / 3 := min_le_left _ _
    have hsq : ∀ᶠ a : ℝ in atTop, 2 / δ ≤ √a :=
      Real.tendsto_sqrt_atTop.eventually_ge_atTop _
    filter_upwards [hup K K1, hlow K K4', hclose K K3 d hd hd1 δ δ0, hsq]
      with a hu hl hc' hs
    intro C hC G p q hpq
    have s0 : 0 < √a := lt_of_lt_of_le (div_pos two_pos δ0) hs
    have two : 2 / √a ≤ δ := by
      rw [div_le_iff₀ s0]
      rw [div_le_iff₀ δ0] at hs
      linarith
    have t0 : 0 ≤ 2 / √a := by positivity
    filter_upwards [hu C hC G p q hpq, hl C hC G p q hpq] with x h1' h2' hx
    obtain ⟨hOm, hS, hz⟩ := hc' C hC p q hpq x hx
    have Phi0 : 0 ≤ Phi C a p q x :=
      mul_nonneg (Finset.prod_nonneg fun i _ => by unfold hyd; positivity) (Real.exp_pos _).le
    have hS' := (abs_le.1 hS).2
    have hz' := (abs_le.1 hz).1
    have up : G.φ x ≤ (1 + 2 / √a) * ((1 + δ) * Phi C a p q x) :=
      h1'.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have lo : (1 - 2 / √a) * ((1 - δ) * Phi C a p q x) ≤ G.φ x :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans (h2' hOm)
    have k1 : (1 + 2 / √a) * (1 + δ) ≤ 1 + ε := by
      have := mul_le_mul two δ1 δ0.le δ0.le
      nlinarith
    have k2 : 1 - ε ≤ (1 - 2 / √a) * (1 - δ) := by
      have := mul_nonneg t0 δ0.le
      nlinarith
    have u := mul_le_mul_of_nonneg_right k1 Phi0
    have l := mul_le_mul_of_nonneg_right k2 Phi0
    rw [abs_le]
    constructor <;> linarith

end Results.Exchange

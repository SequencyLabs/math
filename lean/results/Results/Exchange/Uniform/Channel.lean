import Results.Exchange.Uniform.Geometry
import Results.Exchange.Channels.Integrals
import Results.Exchange.ChannelSize

/-! Sizes of the channels on `M_δ` (part of package B21). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Unif

variable {n : ℕ}

/-- The largeness conditions on `a` (`B` is the constant of `tau_size`, `c8` that of the
channels). -/
structure Big (d B c8 a : ℝ) : Prop where
  base : 100 ≤ a
  size : B ≤ Real.log a
  dlog : 2 + 2 / d ^ 3 ≤ Real.log a
  mmle : mm a ≤ d * a / 16
  mmge : 8 ≤ mm a
  lam : 4 / d ^ 3 ≤ Lam a
  sq : 4 ≤ d * √a
  c8le : c8 ≤ a
  loga : 12 * Real.log a ≤ d * a

/-- Every large `a` satisfies the conditions. -/
theorem eventually_big {d : ℝ} (hd : 0 < d) (B c8 : ℝ) : ∀ᶠ a in atTop, Big d B c8 a := by
  have hlog := Real.tendsto_log_atTop
  have hsqrt : Tendsto (fun a : ℝ => √a) atTop atTop := Real.tendsto_sqrt_atTop
  have hmm : Tendsto mm atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hlam : Tendsto Lam atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hsmall : ∀ᶠ a : ℝ in atTop, a ^ (-(24 / 25) : ℝ) ≤ d / 16 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 24 / 25)).eventually_le_const
      (by positivity)
  have hll : ∀ᶠ a : ℝ in atTop, ‖Real.log a‖ ≤ d / 12 * ‖id a‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  filter_upwards [eventually_ge_atTop (100 : ℝ), hlog.eventually_ge_atTop B,
    hlog.eventually_ge_atTop (2 + 2 / d ^ 3), hsmall, hmm.eventually_ge_atTop 8,
    hlam.eventually_ge_atTop (4 / d ^ 3), hsqrt.eventually_ge_atTop (4 / d),
    eventually_ge_atTop c8, hll] with a h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ha : (0 : ℝ) < a := by linarith
  refine ⟨h1, h2, h3, ?_, h5, h6, ?_, h8, ?_⟩
  · have e : mm a = a ^ (-(24 / 25) : ℝ) * a := by
      unfold mm
      rw [show (1 / 25 : ℝ) = -(24 / 25) + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 ha.le
    linarith
  · have := mul_le_mul_of_nonneg_left h7 hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  · rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), id,
      Real.norm_of_nonneg ha.le] at h9
    linarith

section
variable {d B c8 a : ℝ}

/-- The elementary consequences of `Big`. -/
theorem Big.facts (h : Big d B c8 a) (hd : 0 < d) (hd1 : d < 1 / 4) :
    0 < a ∧ 4 ≤ Real.log a ∧ 1 / d ≤ Real.log a ∧ 1 / d ^ 3 ≤ Real.log a / 2 ∧
    R0 a = 3 * Real.log a ∧ 1 ≤ mm a ∧ mm a ≤ a ∧ Real.log a ≤ a / 12 := by
  have ha : (0 : ℝ) < a := by linarith [h.base]
  have h3 : (1 : ℝ) / d ≤ 1 / d ^ 3 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_of_le_one hd.le (by linarith) three_ne_zero
  have h4 : (4 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have hda : d * a ≤ a := mul_le_of_le_one_left ha.le (by linarith)
  have e : (2 : ℝ) / d ^ 3 = 2 * (1 / d ^ 3) := by ring
  have k := h.dlog
  rw [e] at k
  refine ⟨ha, by linarith, by linarith, by linarith, rfl, by linarith [h.mmge], ?_, ?_⟩
  · linarith [h.mmle]
  · linarith [h.loga]

/-- `M_δ` for large `a`. -/
theorem Big.pt (h : Big d B c8 a) (hd : 0 < d) (hd1 : d < 1 / 4) {C : Fin n → E3}
    (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) {x : Pos n} (hx : x ∈ Mdel C a p q d) :
    Pt C a d p q x := by
  obtain ⟨ha, l4, ld, lk, -, -, -, la⟩ := h.facts hd hd1
  have h12 := h.loga
  refine pt_of_mem ha hd hC hpq h.sq (by linarith) ?_ hx
  have : 7 / 8 * a ≤ (1 - d / 2) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
  linarith

end

/-- The share of a front version in the exponent. -/
def Bfr (C : Fin n → E3) (x : Pos n) (v : Fin n → Ver n) (i : Fin n) : ℝ :=
  match v i with
  | .front => c0 * ‖x i - C i‖
  | _ => 0

/-- The lateral versions used here belong to `p` or `q`, with the other one as partner. -/
def Vpq (p q : Fin n) (v : Fin n → Ver n) : Prop :=
  ∀ i l, v i = .lat l → (i = p ∧ l = q) ∨ (i = q ∧ l = p)

section
variable {d B c8 a : ℝ} {C : Fin n → E3} {p q : Fin n} {x : Pos n}

/-- `τ` is at most `r + 3 log a`. -/
theorem tau_up (h : Big d B c8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)))
    {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 4 * a) :
    0 ≤ tau (R0 a) r ∧ tau (R0 a) r ≤ r + 3 * Real.log a := by
  obtain ⟨ha, l4, ld, lk, eR, -, -, -⟩ := h.facts hd hd1
  have hR : 12 ≤ R0 a := by rw [eR]; linarith
  obtain ⟨t0, t1⟩ := hB (R0 a) r (by linarith) hr
  refine ⟨t0, ?_⟩
  have m1 : max (r - R0 a) 0 ≤ r := max_le (by linarith) hr
  have m2 : Real.log (max 1 (r / R0 a)) ≤ 2 * Real.log a := by
    have : max 1 (r / R0 a) ≤ a * a := by
      have hb := h.base
      refine max_le (by nlinarith) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) this
    rw [Real.log_mul ha.ne' ha.ne'] at this
    linarith
  linarith [h.size]

/-- The own factor of a channel on `M_δ`. -/
theorem betaO_M (h : Big d B c8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)))
    (hC : Equi a C) (hx : Pt C a d p q x) {v : Fin n → Ver n} (hv : Vpq p q v) (i : Fin n) :
    betaO C a i (v i) (x i) ≤ Bfr C x v i + Real.log a := by
  obtain ⟨ha, l4, ld, lk, eR, -, -, la⟩ := h.facts hd hd1
  have hr := norm_nonneg (x i - C i)
  have hra : ‖x i - C i‖ ≤ a :=
    (hx.r_le i).trans (mul_le_of_le_one_left ha.le (by linarith))
  obtain ⟨t0, t1⟩ := tau_up h hd hd1 hB hr (by linarith)
  unfold Bfr
  cases hvi : v i with
  | plain => simp only [betaO]; linarith
  | front =>
    simp only [betaO]
    have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ c0 by norm_num [c0])
    simp only [c0] at this ⊢; linarith
  | lat l =>
    simp only [betaO, zero_add]
    have hil : i ≠ l ∧ exc (C i) (C l) a (x i) ≤ 2 / d ^ 3 ∧ 0 ≤ exc (C i) (C l) a (x i) := by
      have hpq : p ≠ q → Equi a C → ‖C p - C q‖ = a := fun k e => e p q k
      rcases hv i l hvi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ne : i ≠ l := by
          intro e
          subst e
          have h1 := hx.Rp
          have h2 := hx.r_le i
          have h3 := hx.sum
          have h4 := hx.sep
          have h5 := hx.slab_le
          have h6 : slab C a i i x = 0 := by
            unfold slab; rw [sub_self, inner_zero_left]
          have : (0 : ℝ) < d * √a := by
            have := h.sq; linarith
          rw [sub_self, norm_zero] at h4
          linarith
        exact ⟨ne, hx.Ep, Chan.exc_nonneg (hC i l ne)⟩
      · have ne : i ≠ l := by
          intro e
          subst e
          have h4 := hx.sep
          have : (0 : ℝ) < d * √a := by
            have := h.sq; linarith
          rw [sub_self, norm_zero] at h4
          linarith
        exact ⟨ne, hx.Eq, Chan.exc_nonneg (hC i l ne)⟩
    obtain ⟨-, E1, E0⟩ := hil
    have s := Chan.sig_mem (‖x i - C i‖ / R0 a - 1)
    have P : exc (C i) (C l) a (x i) * sig (‖x i - C i‖ / R0 a - 1) ≤ Real.log a := by
      refine (mul_le_of_le_one_right E0 s.2).trans (E1.trans ?_)
      have e : (2 : ℝ) / d ^ 3 = 2 * (1 / d ^ 3) := by ring
      rw [e]; linarith
    have T2 : tau (R0 a) ‖x i - C i‖ ≤ 2 * a := by linarith
    have K := (Chan.kl_bounds (by linarith [h.base]) h.mmge (by rw [eR]; linarith)
      (by rw [eR]; linarith) t0 T2).2
    have h2 := mul_le_mul_of_nonneg_left P (show 0 ≤ c0 by norm_num [c0])
    simp only [c0] at h2 K ⊢; linarith

/-- The factor of an electron at a wrong nucleus, on `M_δ`. -/
theorem betaW_M (h : Big d B c8 a) (hd : 0 < d) (hd1 : d < 1 / 4)
    (hB : ∀ R r : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ tau R r ∧ tau R r - max (r - R) 0
      ≤ B + Real.log (max 1 (r / R)))
    (hC : Equi a C) (hx : Pt C a d p q x) {v : Fin n → Ver n} (hv : Vpq p q v)
    {i j : Fin n} (hij : j ≠ i) :
    -a - ‖x i - C j‖ + betaW C a j (v i) (x i)
      ≤ -‖x i - C i‖ + Bfr C x v i + Real.log a - d / 2 * a := by
  obtain ⟨ha, l4, ld, lk, eR, -, -, la⟩ := h.facts hd hd1
  have hr := norm_nonneg (x i - C i)
  have hD := norm_nonneg (x i - C j)
  have hr1 := hx.r_le i
  have hda : d * a ≤ a / 4 := by
    have := mul_le_mul_of_nonneg_right hd1.le ha.le; linarith
  have hda0 : 0 ≤ d * a := by positivity
  have hra : ‖x i - C i‖ ≤ a := by linarith
  have tri : a ≤ ‖x i - C j‖ + ‖x i - C i‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (C i) (x i) (C j)
    rw [hC i j hij.symm, norm_sub_rev (C i)] at this
    linarith
  have hDa : ‖x i - C j‖ ≤ 4 * a := by
    have := norm_sub_le_norm_sub_add_norm_sub (x i) (C i) (C j)
    rw [hC i j hij.symm] at this
    linarith
  obtain ⟨t0, t1⟩ := tau_up h hd hd1 hB hD hDa
  unfold Bfr
  cases hvi : v i with
  | plain => simp only [betaW]; linarith
  | front =>
    simp only [betaW]
    have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ c0 by norm_num [c0])
    rw [eR] at this ⊢
    simp only [c0] at this ⊢; linarith
  | lat l =>
    simp only [betaW]
    have T := mul_le_mul_of_nonneg_left t1 (show 0 ≤ c0 by norm_num [c0])
    rw [eR] at T ⊢
    split_ifs with hjl
    · simp only [c0] at T ⊢; linarith
    · have hfar : a / 2 ≤ ‖x i - C j‖ := by
        rcases hv i l hvi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx.nuc i j (Or.inl rfl) hij hjl
        · exact hx.nuc i j (Or.inr rfl) hjl hij
      simp only [c0] at T ⊢; linarith

end

end Unif
end Results.Exchange

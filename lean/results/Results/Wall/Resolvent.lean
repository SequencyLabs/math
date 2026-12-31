import Results.Wall.Resolvent.XInt

/-! Package A57: the resolvent of the base operator. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Res

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The potential term of the form converges. -/
theorem int_pot (A : PairSys ρ R C₁ K₀ ε u) (w : ZState r n) (l : Lab r n) :
    Integrable fun z => (zpot A.mol A.E 0 (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
  refine (int_vpot A.mol A.E C₁ w l).mono'
    (((meas_vpot A.mol A.E C₁).aestronglyMeasurable).mul
      ((w.w_memLp l).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖w.w l z‖), Real.norm_eq_abs]
  exact le_rfl

/-- The form with the norm of the function controls the norm of the space. -/
theorem coercive (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hK : 0 < K₀) {lam : ℝ} (hl : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Sp ρ r n) (w : ZState r n),
      (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) → Rep X w →
        c * ‖X‖ ^ 2 ≤ lam * A.q (fun _ => 0) w + ‖iota ρ r n X‖ ^ 2 := by
  obtain ⟨K₁, K₂, h1, h2, h⟩ := good_vpot (n := n) A.mol A.E C₁
  set s : ℝ := 1 / (32 * (K₁ + 1)) with hs
  have s0 : 0 < s := by positivity
  have sK : 4 * s * K₁ ≤ 1 / 8 := by
    rw [hs, show 4 * (1 / (32 * (K₁ + 1))) * K₁ = K₁ / (8 * (K₁ + 1)) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    linarith
  set D : ℝ := K₁ / (4 * s) + K₂ + ‖A.𝔇‖ with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨min (lam / 8) 1 / (1 + lam * D), div_pos (lt_min (by positivity) one_pos)
    (by positivity), fun X w hsupp hX => ?_⟩
  set F : ℝ := ∑ l, ∫ z, ‖w.w l z‖ ^ 2 with hF
  set G : ℝ := ∑ l, ∑ j, ∑ a, ∫ z, ‖w.g j a l z‖ ^ 2 with hG
  have G0 : 0 ≤ G := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun a _ => integral_nonneg fun z => by positivity
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => integral_nonneg fun z => by positivity
  have sq : ∀ {f : Pos (n + 2) → ℂ} {g : L2 n}, f =ᵐ[volume] g → ‖g‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
    intro f g e
    have hf : MemLp f 2 volume := (memLp_congr_ae e).2 (Lp.memLp g)
    have : hf.toLp f = g := Lp.ext (hf.coeFn_toLp.trans e)
    rw [← this, D69N.norm_toLp_sq]
  have nF : ‖iota ρ r n X‖ ^ 2 = F := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun l _ => sq (hX.1 l)
  have nX : ‖X‖ ^ 2 = F + G := by
    have e : ‖X‖ = ‖(X : Amb r n)‖ := rfl
    rw [e, PiLp.norm_sq_eq_of_L2, Fintype.sum_option, ← iota_apply, nF, Fintype.sum_prod_type]
    congr 1
    have e2 : ∀ (j : Fin (n + 1)) (a : Fin 3), ‖(X : Amb r n) (some (j, a))‖ ^ 2
        = ∑ l, ∫ z, ‖w.g j a l z‖ ^ 2 := by
      intro j a
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun l _ => sq (hX.2 j a l)
    simp only [e2, hG]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have kin : G / 4 ≤ w.kin := by
    unfold ZState.kin
    rw [hG, Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Fin.sum_univ_succ, add_div, Finset.sum_div]
    refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun j _ => ?_)
    have : 0 ≤ ∫ z, ‖w.g j.succ a l z‖ ^ 2 := integral_nonneg fun z => by positivity
    linarith
  have pot : -(K₁ / (4 * s) + K₂) * F - 4 * s * K₁ * G
      ≤ ∑ l, ∫ z, (zpot A.mol A.E 0 (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
    have e : -(K₁ / (4 * s) + K₂) * F - 4 * s * K₁ * G
        = ∑ l, -(K₁ * ((∫ z, ‖w.w l z‖ ^ 2) / (4 * s)
            + s * (4 * ∑ j, ∑ a, ∫ z, ‖w.g j a l z‖ ^ 2)) + K₂ * ∫ z, ‖w.w l z‖ ^ 2) := by
      rw [hF, hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun l _ => ?_
    obtain ⟨i, b⟩ := h (w.w l) (fun j a => w.g j a l) (w.w_memLp l) (fun j a => w.g_memLp j a l)
      (fun j a => w.weak j a l) s s0
    refine (neg_le_neg b).trans ?_
    rw [← integral_neg]
    refine integral_mono i.neg (int_pot A w l) fun z => ?_
    change -(|vpot A.mol A.E C₁ z| * ‖w.w l z‖ ^ 2) ≤ vpot A.mol A.E C₁ z * ‖w.w l z‖ ^ 2
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _)
  have rem : -(‖A.𝔇‖ * F) ≤ (inner ℂ w.toZL (A.𝔇 w.toZL)).re := by
    refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    refine (mul_le_mul_of_nonneg_left (A.𝔇.le_opNorm _) (norm_nonneg _)).trans_eq ?_
    rw [← nF, ← hX.toZL]
    ring
  have q0 := q_nonneg A hρ hK w hsupp
  have low : G / 8 - D * F ≤ A.q (fun _ => 0) w := by
    have hG8 : 4 * s * K₁ * G ≤ 1 / 8 * G := mul_le_mul_of_nonneg_right sK G0
    unfold PairSys.q ZState.q
    rw [hD]
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), nF, nX]
  set q := A.q (fun _ => 0) w with hq
  have m1 : min (lam / 8) 1 * F ≤ 1 * F := mul_le_mul_of_nonneg_right (min_le_right _ _) F0
  have m2 : min (lam / 8) 1 * G ≤ lam / 8 * G := mul_le_mul_of_nonneg_right (min_le_left _ _) G0
  have m3 := mul_le_mul_of_nonneg_left low hl.le
  have m4 : 0 ≤ lam * D * (lam * q) := mul_nonneg (mul_nonneg hl.le D0) (mul_nonneg hl.le q0)
  nlinarith

end Res

open Res in
/-- The resolvent `(1 + lam 𝓑₀)⁻¹` of the base operator as the solution of a variational problem,
with the energy bounds and the product structure in `x`. -/
theorem exists_resolvent {ρ R C₁ K₀ ε : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) {r n : ℕ}
    {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u) {lam : ℝ} (hl : 0 < lam)
    (v : ZL r n) (hv : TailAnti fun l => (v l : Pos (n + 2) → ℂ))
    (hs : ∀ l, ∀ᵐ z, 3 * ρ < ‖z 1‖ → v l z = 0) :
    ∃ Ξ : ZState r n, (∀ l z, Ξ.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) ∧
      (∀ w : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
        (inner ℂ w.toZL v : ℂ) = inner ℂ w.toZL Ξ.toZL + (lam : ℂ) * A.qf w Ξ) ∧
      ‖Ξ.toZL‖ ≤ ‖v‖ ∧ lam * A.q (fun _ => 0) Ξ ≤ ‖v‖ ^ 2 ∧
      (∀ v₀ : ZState r n, (∀ l z, v₀.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) → v₀.toZL = v →
        ‖v - Ξ.toZL‖ ^ 2 ≤ lam * A.q (fun _ => 0) v₀) ∧
      ∀ θ θ' : E3 → ℂ, MemLp θ 2 volume → MemLp θ' 2 volume →
        (∀ l, (v l : Pos (n + 2) → ℂ) =ᵐ[volume]
          fun z => θ (z 0) * ∫ x', θ' x' * v l (Function.update z 0 x')) →
        ∀ l, ∀ᵐ z, Ξ.w l z = θ (z 0) * ∫ x', θ' x' * Ξ.w l (Function.update z 0 x') := by
  obtain ⟨a, ha⟩ := exists_form (ρ := ρ) A lam
  have herm : ∀ X Y : Sp ρ r n, conj (a X Y) = a Y X := by
    intro X Y
    obtain ⟨w, -, hw⟩ := exists_state X
    obtain ⟨w', -, hw'⟩ := exists_state Y
    rw [ha X Y w w' hw hw', ha Y X w' w hw' hw, map_mul, Complex.conj_ofReal, conj_qf]
  have self : ∀ (X : Sp ρ r n) (w : ZState r n), Rep X w →
      (a X X).re = lam * A.q (fun _ => 0) w := by
    intro X w hw
    rw [ha X X w w hw hw, qf_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  have pos : ∀ X : Sp ρ r n, 0 ≤ (a X X).re := by
    intro X
    obtain ⟨w, hsupp, hw⟩ := exists_state X
    rw [self X w hw]
    exact mul_nonneg hl.le (q_nonneg A hρ hK w hsupp)
  obtain ⟨c, hc, hco⟩ := coercive A hρ hK hl
  have hco' : ∀ X : Sp ρ r n, c * ‖X‖ ^ 2 ≤ (a X X).re + 1 * ‖(iota ρ r n) X‖ ^ 2 := by
    intro X
    obtain ⟨w, hsupp, hw⟩ := exists_state X
    rw [self X w hw, one_mul]
    exact hco X w hsupp hw
  have key := D69N.exists_forall_form_add_eq_inner (V := Sp ρ r n) (H := ZL r n) (iota ρ r n) a
    (c := c) (s := 1) hc
  obtain ⟨p, hp⟩ := key hco' v
  have sol : ∀ Y : Sp ρ r n,
      (inner ℂ (iota ρ r n Y) v : ℂ) = inner ℂ (iota ρ r n Y) (iota ρ r n p) + a Y p := by
    intro Y
    have h := congrArg (starRingEnd ℂ) (hp Y)
    rw [map_add, map_mul, herm, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal,
      Complex.ofReal_one, one_mul] at h
    rw [← h, add_comm]
  obtain ⟨Ξ, hsΞ, hΞ⟩ := exists_state p
  have eqn : ∀ w : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
      (inner ℂ w.toZL v : ℂ) = inner ℂ w.toZL Ξ.toZL + (lam : ℂ) * A.qf w Ξ := by
    intro w hw
    obtain ⟨Y, hY⟩ := exists_rep w hw
    rw [hY.toZL, hΞ.toZL, ← ha Y p w Ξ hY hΞ]
    exact sol Y
  have uniq : ∀ Φ : ZState r n, (∀ l z, Φ.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
      (∀ w : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
        (inner ℂ w.toZL v : ℂ) = inner ℂ w.toZL Φ.toZL + (lam : ℂ) * A.qf w Φ) →
      Φ.toZL = Ξ.toZL := by
    intro Φ hΦ heq
    obtain ⟨X, hX⟩ := exists_rep Φ hΦ
    have solX : ∀ Y : Sp ρ r n,
        (inner ℂ (iota ρ r n Y) v : ℂ) = inner ℂ (iota ρ r n Y) (iota ρ r n X) + a Y X := by
      intro Y
      obtain ⟨w, hw, hY⟩ := exists_state Y
      rw [ha Y X w Φ hY hX, ← hY.toZL, ← hX.toZL]
      exact heq w hw
    have zero : (inner ℂ (iota ρ r n (X - p)) (iota ρ r n (X - p)) : ℂ)
        + a (X - p) (X - p) = 0 := by
      have e : a (X - p) (X - p) = a (X - p) X - a (X - p) p := map_sub _ _ _
      have e' : (inner ℂ (iota ρ r n (X - p)) (iota ρ r n (X - p)) : ℂ)
          = inner ℂ (iota ρ r n (X - p)) (iota ρ r n X)
            - inner ℂ (iota ρ r n (X - p)) (iota ρ r n p) := by
        rw [← inner_sub_right, ← map_sub]
      rw [e, e']
      linear_combination sol (X - p) - solX (X - p)
    have h := congrArg Complex.re zero
    have n2 : (inner ℂ (iota ρ r n (X - p)) (iota ρ r n (X - p)) : ℂ).re
        = ‖iota ρ r n (X - p)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.add_re, Complex.zero_re, n2] at h
    have h0 : ‖(iota ρ r n) (X - p)‖ = 0 := by
      have := pos (X - p)
      have := sq_nonneg ‖(iota ρ r n) (X - p)‖
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [norm_eq_zero, map_sub, sub_eq_zero] at h0
    rw [hX.toZL, hΞ.toZL]
    exact h0
  have energy : ‖Ξ.toZL‖ ^ 2 + lam * A.q (fun _ => 0) Ξ ≤ ‖Ξ.toZL‖ * ‖v‖ := by
    have h := congrArg Complex.re (eqn Ξ hsΞ)
    have n2 : (inner ℂ Ξ.toZL Ξ.toZL : ℂ).re = ‖Ξ.toZL‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.add_re, n2, qf_self, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    rw [← h]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have q0 := mul_nonneg hl.le (q_nonneg A hρ hK Ξ hsΞ)
  have bound : ‖Ξ.toZL‖ ≤ ‖v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg Ξ.toZL) with h | h
    · rw [← h]
      exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by nlinarith) h
  refine ⟨Ξ, hsΞ, eqn, bound, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right bound (norm_nonneg v)
    have := sq_nonneg ‖Ξ.toZL‖
    nlinarith
  · intro v₀ hv₀ hv₀v
    obtain ⟨Y, hY⟩ := exists_rep v₀ hv₀
    have eY : (iota ρ r n) Y = v := by rw [← hY.toZL, hv₀v]
    have diff : v - Ξ.toZL = (iota ρ r n) (Y - p) := by rw [map_sub, eY, hΞ.toZL]
    have h1 : ‖(iota ρ r n) (Y - p)‖ ^ 2 = (a Y p).re - (a p p).re := by
      have h := sol (Y - p)
      have e : (inner ℂ ((iota ρ r n) (Y - p)) ((iota ρ r n) (Y - p)) : ℂ) = a (Y - p) p := by
        have e' : (inner ℂ ((iota ρ r n) (Y - p)) ((iota ρ r n) (Y - p)) : ℂ)
            = inner ℂ (iota ρ r n (Y - p)) v
              - inner ℂ (iota ρ r n (Y - p)) (iota ρ r n p) := by
          rw [← inner_sub_right, map_sub (iota ρ r n), eY]
        rw [e', h]
        ring
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), e, map_sub a, sub_apply]
      exact Complex.sub_re _ _
    have h2 := pos (Y - p)
    have e : a (Y - p) (Y - p) = a Y Y - a Y p - (a p Y - a p p) := by
      rw [map_sub a, sub_apply, map_sub, map_sub]
    have e' : (a p Y).re = (a Y p).re := by rw [← herm Y p, Complex.conj_re]
    rw [e, Complex.sub_re, Complex.sub_re, Complex.sub_re, e'] at h2
    rw [diff, h1, ← self Y v₀ hY]
    have := pos p
    have := pos Y
    linarith
  · intro θ θ' hθ hθ' hfix l
    have key : (tenS hθ hθ' Ξ).toZL = Ξ.toZL := by
      refine uniq _ (supp_tenS hθ hθ' hsΞ) fun w hw => ?_
      have h := eqn _ (supp_tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) hw)
      have e1 : (inner ℂ (tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) w).toZL v : ℂ)
          = inner ℂ w.toZL v := inner_tenS hθ hθ' w v v hfix
      have e2 : (inner ℂ (tenS (SS.memLp_conj hθ') (SS.memLp_conj hθ) w).toZL Ξ.toZL : ℂ)
          = inner ℂ w.toZL (tenS hθ hθ' Ξ).toZL :=
        inner_tenS hθ hθ' w _ _ (toZL_tenS hθ hθ' Ξ)
      rwa [e1, e2, qf_tenS A hθ hθ'] at h
    have e : (tenS hθ hθ' Ξ).w l =ᵐ[volume] Ξ.w l := by
      have h1 := MemLp.coeFn_toLp ((tenS hθ hθ' Ξ).w_memLp l)
      have h2 := MemLp.coeFn_toLp (Ξ.w_memLp l)
      have h3 : ((tenS hθ hθ' Ξ).w_memLp l).toLp _ = (Ξ.w_memLp l).toLp _ :=
        congrArg (fun b : ZL r n => b l) key
      rw [h3] at h1
      exact h1.symm.trans h2
    filter_upwards [e] with z hz
    exact hz.symm

end Results.Wall

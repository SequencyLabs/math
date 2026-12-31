import Results.Exchange.Lower.Sub
import Results.Exchange.MainResidual
import Results.Exchange.Corrector
import Results.Exchange.Channels
import Results.Exchange.ChannelSize
import Results.Exchange.Comparison
import Results.Exchange.GroundState

/-! Package B17, "Lower": the lower bound of section 8 of `notes/B/PROOF-2.md`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- Section 8. -/
theorem lower_bound (hn : n = 2 ∨ n = 3) {c : Ch} (hc : ChanOK n c) {C5 : ℝ}
    (h5 : MainOK n C5) : ∃ T : ℝ, ∀ K, T ≤ K → ∀ᶠ a in atTop, ∀ C : Fin n → E3,
    Equi a C → ∀ G : Ground C a, ∀ p q, p ≠ q →
      ∀ᵐ x, x ∈ Om C a K p q → (1 - 2 / √a) * lowF c C5 K C a p q x ≤ G.φ x := by
  obtain ⟨c1, c3, c8, hchan⟩ := hc
  obtain ⟨c5, hres⟩ := h5
  have hn3 : n ≤ 3 := by omega
  obtain ⟨Asz, hsize⟩ := main_size hn C5 c5
  obtain ⟨Ag, hgap⟩ := form_gap hn
  obtain ⟨_, hsup⟩ := ground_sup hn
  obtain ⟨b, b0, hid⟩ := chan_id_ge hn c c1 c3 c8
  obtain ⟨At, hAt⟩ := Low.exists_tauOK
  set A : ℝ := max 10 (max At (max Asz (max Ag (-Real.log b)))) with hAdef
  have hA10 : 10 ≤ A := le_max_left _ _
  have hAt' : At ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAsz : Asz ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAg : Ag ≤ A := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hAb : -Real.log b ≤ A := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have T : Low.TauOK A := hAt A hAt'
  refine ⟨40000, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by linarith
  filter_upwards [Low.eventually_Lg hA10 hK, hsize K hK1 1 one_pos, hgap, hsup, form_pos hn,
    hid, chan_nice hn c c1 c3 c8, main_smooth hn hK1 C5, hres K hK1, hchan]
    with a L msz mgap msup mpos mid mnice msmooth mres mchan
  intro C hC G p q hpq
  have ha := L.a0
  set s : ℝ := (√a)⁻¹ with hs
  have s0 : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  have s1 : s ≤ 1 / 30 := L.sqrt_inv
  have hk : 0 < 1 - 2 * s := by linarith
  have h2s : 1 - 2 / √a = 1 - 2 * s := by rw [hs, div_eq_mul_inv]
  rw [h2s]
  -- constants of the other packages at this `a`
  have hY : Low.IdGe c C a b := mid C hC
  have hLam1 : 1 ≤ Lam a := by have := L.Lam_ge; linarith
  have hmm : 0 < mm a := by have := L.mm_ge; linarith
  set δ : ℝ := E1 C a + n / 2 with hδdef
  have hE : E1 C a = δ - n / 2 := by rw [hδdef]; ring
  have hδ : |δ| ≤ A0 a / 1000 := by
    have h1 := (mgap C hC).1
    have h2 : Ag * a ^ (-(4 / 3) : ℝ) ≤ A * a ^ (-(4 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right hAg (Real.rpow_nonneg ha.le _)
    have h3 := L.hd
    linarith
  -- the open set, and the function
  set W : Set (Pos n) := {x | mm a < ‖x p - C q‖ ∧ mm a < ‖x q - C p‖ ∧
    exc (C p) (C q) a (x p) < Lam a ∧ exc (C q) (C p) a (x q) < Lam a ∧
    ti C a p x + ti C a q x < a + 8 * K * Real.log a ∧
    ∀ i, i ≠ p → i ≠ q → ti C a i x < 8 * K * Real.log a} with hWdef
  have WIn : ∀ x ∈ W, Low.InOm C a K p q x := fun x h =>
    ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le,
      fun i h1 h2 => (h.2.2.2.2.2 i h1 h2).le⟩
  have cti : ∀ i : Fin n, Continuous (ti C a i) := fun i =>
    continuous_iff_continuousAt.2 fun x => (Low.lipAt_ti L.R0_ge C i x).continuousAt
  have cn : ∀ (i : Fin n) (d : E3), Continuous fun x : Pos n => ‖x i - d‖ := fun i d =>
    ((continuous_apply i).sub continuous_const).norm
  have cex : ∀ (u v : Fin n), Continuous fun x : Pos n => exc (C u) (C v) a (x u) := fun u v =>
    ((cn u (C u)).add (cn u (C v))).sub continuous_const
  have hWo : IsOpen W := by
    rw [hWdef]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const (cn p (C q))).inter
      ((isOpen_lt continuous_const (cn q (C p))).inter
      ((isOpen_lt (cex p q) continuous_const).inter
      ((isOpen_lt (cex q p) continuous_const).inter
      ((isOpen_lt ((cti p).add (cti q)) continuous_const).inter ?_))))
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (cti i) continuous_const
  have nice := mnice C hC
  have lip : ∀ x, Low.InOm C a K p q x → Low.LipAt (lowF c C5 K C a p q) x := by
    intro x hx
    have lY : ∀ v : Fin n → Ver n, Vok v → Low.LipAt (Yfun c C a v) x := fun v hv =>
      Low.lipAt_of_locallyLipschitz (nice v hv).2.1.lip x
    have lB : Low.LipAt (barr c K C a p q) x := by
      rw [Low.barr_fun]
      exact (((Low.LipAt.const _ x).mul (lY _ Low.vfr_ok)).add
        ((Low.LipAt.const _ x).mul ((lY _ (Low.vlat_ok hpq)).add
          (lY _ (Low.vlat_ok hpq.symm))))).add
        (Low.LipAt.sum _ fun i _ => (Low.LipAt.const _ x).mul (lY _ (Low.vone_ok i)))
    have lM : Low.LipAt (Low.Mt C5 C a p q) x :=
      (Low.lipAt_Uprod C x).mul (((Low.lipAt_hfun ha hC hpq L.R0_ge (Low.ti_diff L T hx)).sub
        (Low.lipAt_Kcor C5 C hLam1 hmm L.R0_ge L.Rs_ge p q x)).exp)
    have lS : ∀ u w : Fin n, Low.LipAt (Low.Sb C a u w) x := fun u w =>
      (Low.lipAt_Uprod C x).mul (Low.lipAt_Gb (C w) a u x).exp
    have eF : lowF c C5 K C a p q = fun y => Low.Mt C5 C a p q y - barr c K C a p q y
        - (Low.Sb C a p q y + Low.Sb C a q p y) :=
      funext fun y => Low.lowF_eq c C5 K C a p q y
    rw [eF]
    exact (lM.sub lB).sub ((lS p q).add (lS q p))
  have smooth : ∀ x, Low.InOm C a K p q x → x ∉ sing C →
      ContDiffAt ℝ 2 (hfun C a p q) x ∧ ContDiffAt ℝ 2 (Kcor C5 C a p q) x ∧
      (∀ v : Fin n → Ver n, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x) ∧
      ContDiffAt ℝ 2 (lowF c C5 K C a p q) x := by
    intro x hx hs'
    obtain ⟨hh, hkc⟩ := msmooth C hC p q hpq x (Low.mem_Df L T hx) hs'
    have hYc : ∀ v : Fin n → Ver n, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x := fun v hv =>
      (nice v hv).2.1.smooth x (Set.mem_univ _) hs'
    have hne : ∀ i j, x i ≠ C j := fun i j h => hs' (Or.inl ⟨i, j, h⟩)
    refine ⟨hh, hkc, hYc, ?_⟩
    have cM : ContDiffAt ℝ 2 (Low.Mt C5 C a p q) x :=
      (Low.contDiffAt_Uprod fun i => hne i i).mul (hh.sub hkc).exp
    have cS : ∀ u w : Fin n, ContDiffAt ℝ 2 (Low.Sb C a u w) x := fun u w =>
      (Low.contDiffAt_Uprod fun i => hne i i).mul (Low.contDiffAt_Gb (hne u w)).exp
    have eF : lowF c C5 K C a p q = fun y => Low.Mt C5 C a p q y - barr c K C a p q y
        - (Low.Sb C a p q y + Low.Sb C a q p y) :=
      funext fun y => Low.lowF_eq c C5 K C a p q y
    rw [eF]
    exact (cM.sub (Low.contDiffAt_barr hpq hYc)).sub ((cS p q).add (cS q p))
  -- the main term is bounded above and below
  have hM : ∀ x, Low.InOm C a K p q x →
      Low.Mt C5 C a p q x ≤ Uprod C x * Real.exp (2 * Real.log a + A + 1) ∧
      Uprod C x * Real.exp (-(Real.log a + A) - 1) ≤ Low.Mt C5 C a p q x := by
    intro x hx
    have hD := Low.mem_Df L T hx
    have h1 := abs_le.1 ((msz C hC p q hpq x).1 hD)
    have h2 := (msz C hC p q hpq x).2.2 hD
    have hU := (Low.Uprod_pos C x).le
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h1.1, h2.1])) hU,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h1.2, h2.2])) hU⟩
  have deep : ∀ x, Low.InOm C a K p q x → 0 ≤ lowF c C5 K C a p q x →
      Low.Deep C a K p q x := fun x hx h0 =>
    Low.deep L hC hpq b0 hAb hY (hM x hx).1 h0
  have hlog : 0 < K * Real.log a := mul_pos (by linarith) (by have := L.hlog; linarith)
  have deepW : ∀ x, Low.Deep C a K p q x → x ∈ W := by
    intro x h
    have hLg := L.Lam_ge
    exact ⟨by linarith [h.mp], by linarith [h.mq], by linarith [h.ep], by linarith [h.eq],
      by linarith [h.t], fun i h1 h2 => by linarith [h.third i h1 h2]⟩
  have hcomp : IsCompact {x | x ∈ W ∧ 0 ≤ (1 - 2 * s) * lowF c C5 K C a p q x} := by
    set D : Set (Pos n) := {x | Low.Deep C a K p q x} with hD
    have e : {x | x ∈ W ∧ 0 ≤ (1 - 2 * s) * lowF c C5 K C a p q x}
        = D ∩ lowF c C5 K C a p q ⁻¹' Set.Ici 0 := by
      ext x
      constructor
      · rintro ⟨hx, h0⟩
        have h1 : 0 ≤ lowF c C5 K C a p q x := nonneg_of_mul_nonneg_right h0 hk
        exact ⟨deep x (WIn x hx) h1, h1⟩
      · rintro ⟨hx, h0⟩
        exact ⟨deepW x hx, mul_nonneg hk.le h0⟩
    rw [e]
    have Dc : IsClosed D := by
      have e' : D = {x | 3 * mm a / 2 ≤ ‖x p - C q‖} ∩ ({x | 3 * mm a / 2 ≤ ‖x q - C p‖} ∩
          ({x | exc (C p) (C q) a (x p) ≤ 3 * Lam a / 4} ∩
          ({x | exc (C q) (C p) a (x q) ≤ 3 * Lam a / 4} ∩
          ({x | ti C a p x + ti C a q x ≤ a + 4 * K * Real.log a} ∩
          {x | ∀ i, i ≠ p → i ≠ q → ti C a i x ≤ 4 * K * Real.log a})))) := by
        ext x
        exact ⟨fun h => ⟨h.mp, h.mq, h.ep, h.eq, h.t, h.third⟩,
          fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
      rw [e']
      refine (isClosed_le continuous_const (cn p (C q))).inter
        ((isClosed_le continuous_const (cn q (C p))).inter
        ((isClosed_le (cex p q) continuous_const).inter
        ((isClosed_le (cex q p) continuous_const).inter
        ((isClosed_le ((cti p).add (cti q)) continuous_const).inter ?_))))
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (cti i) continuous_const
    have Dcont : ContinuousOn (lowF c C5 K C a p q) D := fun x hx =>
      (lip x (WIn x (deepW x hx))).continuousAt.continuousWithinAt
    refine Metric.isCompact_of_isClosed_isBounded
      (Dcont.preimage_isClosed_of_isClosed Dc isClosed_Ici) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Pos n)) (r := a + ‖C‖)).subset fun x hx => ?_
    have hx' := WIn x (deepW x hx.1)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (add_nonneg ha.le (norm_nonneg _))]
    intro i
    have hr : ‖x i - C i‖ ≤ a := by
      have h1 := L.Lam_mm
      have h2 := L.Lam_ge
      by_cases hp : i = p
      · subst hp; linarith [(Low.r_le hx').1]
      by_cases hq : i = q
      · subst hq; linarith [(Low.r_le hx').2]
      have h3 := Low.r_third L T hx' hp hq
      have h4 := Low.third_room L
      linarith
    have h5 := norm_le_norm_sub_add (x i) (C i)
    have h6 := norm_le_pi_norm C i
    linarith
  have hnice : Nice C W (fun x => (1 - 2 * s) * lowF c C5 K C a p q x) :=
    { lip := Low.locallyLipschitzOn_of_lipAt fun x hx =>
        (Low.LipAt.const _ x).mul (lip x (WIn x hx))
      smooth := fun x hx hs' => contDiffAt_const.mul (smooth x (WIn x hx) hs').2.2.2 }
  have hsub : ∀ x ∈ W, x ∉ sing C → x ∉ Ks C a → 0 < (1 - 2 * s) * lowF c C5 K C a p q x →
      Hcl (pot1 C a) (fun x => (1 - 2 * s) * lowF c C5 K C a p q x) x
        ≤ E1 C a * ((1 - 2 * s) * lowF c C5 K C a p q x) := by
    intro x hx hs' hKs _
    have hin := WIn x hx
    obtain ⟨hh, hkc, hYc, cF⟩ := smooth x hin hs'
    rw [Low.Hcl_const_mul _ _ cF, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    refine Low.sub_sol L hC hpq T hn3 hs' hin hh hkc hYc (fun v hv => ?_)
      (mres C hC δ hδ p q hpq x (Low.mem_Df L T hin) hs' hKs).2 (hM x hin).2 hδ hE
    have h1 := (mchan C hC δ hδ v hv x hs' hKs).1
    have h2 : 0 ≤ A0 a / 4 * Yfun c C a v x :=
      mul_nonneg (by have := L.A0_pos; linarith) ((nice v hv).1 x).le
    exact h2.trans h1
  have hKs : ∀ᵐ x, x ∈ Ks C a → x ∈ W → (1 - 2 * s) * lowF c C5 K C a p q x ≤ G.φ x := by
    filter_upwards [(msup C hC G).2] with x hx hks _
    have hU := Low.Uprod_pos C x
    have h1 := (msz C hC p q hpq x).2.1 hks
    have h2 := (abs_le.1 (hx hks)).1
    have hF : lowF c C5 K C a p q x ≤ Low.Mt C5 C a p q x := by
      have n1 : 0 ≤ barr c K C a p q x := by
        have hw : ∀ v : Fin n → Ver n, 0 ≤ Yfun c C a v x := fun v =>
          Low.Y_nonneg L hC hpq b0 hY v x
        unfold barr
        exact add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le) (hw _))
          (mul_nonneg (Real.exp_pos _).le (add_nonneg (hw _) (hw _))))
          (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg ha.le _) (hw _))
      have n2 : ∀ u w : Fin n, 0 ≤ Low.Sb C a u w x := fun u w =>
        mul_nonneg hU.le (Real.exp_pos _).le
      rw [Low.lowF_eq]
      linarith [n2 p q, n2 q p]
    -- `e^h ≤ (1 - s) / (1 - 2 s)`
    set t : ℝ := A * a ^ (-3 : ℝ) with ht
    have t0 : 0 ≤ t := mul_nonneg (by linarith) (Real.rpow_nonneg ha.le _)
    have ts : t ≤ s := by
      have h3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
        rw [Real.rpow_neg ha.le]; norm_num
      have hAa : A ≤ a := by
        have h4 := L.hAl
        have h5 := Real.log_le_self ha.le
        linarith
      have hsa : a⁻¹ ≤ s := by
        rw [hs]
        refine inv_anti₀ (Real.sqrt_pos.2 ha) ?_
        have := L.ha
        exact (Real.sqrt_le_left ha.le).2 (by nlinarith)
      have ha1 : 1 ≤ a := by have := L.ha; linarith
      refine le_trans ?_ hsa
      rw [ht, h3, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) ha]
      have h6 := mul_le_mul_of_nonneg_right hAa ha.le
      have h7 : a * a ≤ a * a * a := le_mul_of_one_le_right (by positivity) ha1
      nlinarith
    have hh : hfun C a p q x - Kcor C5 C a p q x ≤ t := by
      have h3 := (abs_le.1 h1.2).2
      have h4 : Asz * a ^ (-3 : ℝ) ≤ t :=
        mul_le_mul_of_nonneg_right hAsz (Real.rpow_nonneg ha.le _)
      linarith [h1.1]
    have hexp : (1 - 2 * s) * Real.exp t ≤ 1 - s := by
      have t1 : t < 1 := by linarith
      have h3 : Real.exp t ≤ 1 / (1 - t) := Real.exp_bound_div_one_sub_of_interval t0 t1
      have h4 : (1 - 2 * s) * (1 / (1 - t)) ≤ 1 - s := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        have : (1 - s) * (1 - s) ≤ (1 - s) * (1 - t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith [sq_nonneg s]
      exact (mul_le_mul_of_nonneg_left h3 hk.le).trans h4
    have h5 : (1 - 2 * s) * Low.Mt C5 C a p q x ≤ (1 - s) * Uprod C x := by
      have h6 : Low.Mt C5 C a p q x ≤ Uprod C x * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hh) hU.le
      refine (mul_le_mul_of_nonneg_left h6 hk.le).trans ?_
      have := mul_le_mul_of_nonneg_right hexp hU.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left hF hk.le
    linarith
  have main := ge_of_sub G (g := 1 / 10) (by norm_num) (mpos C hC) hWo hnice hcomp hsub hKs
  filter_upwards [main] with x hx hOm
  by_cases h0 : 0 ≤ lowF c C5 K C a p q x
  · exact hx (deepW x (deep x (Low.inOm_of_mem hOm) h0))
  · exact (mul_nonpos_of_nonneg_of_nonpos hk.le (not_le.1 h0).le).trans (G.nonneg x)

end Results.Exchange

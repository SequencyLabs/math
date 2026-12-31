import Results.Exchange.Defs
import Results.Exchange.Comparison
import Results.Exchange.ChannelSize.Bounds
import Results.Exchange.ChannelSize.Exp
import Results.Exchange.Channels.Integrals

/-! Size of the channels (package B15 of `notes/B/PLAN.md`): `Y` is positive, locally Lipschitz,
`C²` away from the singularities and in `H¹`; bounds for its factors; the identity channel from
below.  Only the structure `Nice` is taken from the contract of the comparison package. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

namespace ChanSize

/-- The attraction and repulsion terms of electron `i` with the partner `j`. -/
theorem good_partner {a : ℝ} (h : Large a) {C : Fin n → E3} (hC : Equi a C) {i j : Fin n}
    (hij : j ≠ i) : Good C (fun y =>
      -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
        + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y) - cusp ‖y - C j‖) := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hc : ‖C i - C j‖ = a := hC i j hij.symm
  have G1 : Good C (fun y =>
      -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))) := by
    have e : (fun y => -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a)))
        = fun y => Real.log (1 + 2 * a)
          - Real.log (1 + xij (C i) (C j) a (star a (C i) y)) := by
      funext y
      have ξ0 : 0 ≤ xij (C i) (C j) a (star a (C i) y) := Chan.xij_nonneg hc
      rw [Real.log_div (by linarith) (by linarith)]; ring
    rw [e]
    exact (good_const _).sub ((good_xistar h hC hij).log_one_add fun _ => Chan.xij_nonneg hc)
  have G2 : Good C (fun y => be a ‖y - C i‖) := by
    refine Good.comp ((((good_r C i).sub (good_const a)).add (good_const (2 * mm a))).div_const
      (mm a)) (φ := sig) Set.univ (fun _ => trivial) (by norm_num : (0 : ℝ) ≤ 30)
      (fun u _ v _ => sig_lip u v) fun _ _ => contDiff_sig.contDiffAt
  have G3 : Good C (fun y => ell a (xij (C i) (C j) a y)) := by
    have den : ∀ x : ℝ, 0 ≤ x → 0 < 1 + 8 * mm a / (1 + x) := by
      intro x hx
      have : 0 ≤ 8 * mm a / (1 + x) := div_nonneg (by linarith) (by linarith)
      linarith
    refine (good_xi a i j).comp (φ := ell a) (Set.Ici 0) (fun _ => Chan.xij_nonneg hc) zero_le_one
      (lip_of_deriv (convex_Ici 0) (φ' := fun x => (0 * (1 + x) - 8 * mm a * 1) / (1 + x) ^ 2
        / (1 + 8 * mm a / (1 + x))) (fun x (hx : 0 ≤ x) => ?_) fun x (hx : 0 ≤ x) => ?_)
      fun y _ => ?_
    · have x1 : 1 + x ≠ 0 := by linarith
      exact (((hasDerivAt_const x (8 * mm a)).div ((hasDerivAt_id x).const_add 1) x1).const_add
        1).log (den x hx).ne'
    · have x1 : 0 < 1 + x := by linarith
      have e : (0 * (1 + x) - 8 * mm a * 1) / (1 + x) ^ 2 / (1 + 8 * mm a / (1 + x))
          = -(8 * mm a / ((1 + x) * (1 + x + 8 * mm a))) := by
        have : 1 + x + 8 * mm a ≠ 0 := by linarith
        have : x + 1 ≠ 0 := by linarith
        field_simp
        ring
      have p : 0 < (1 + x) * (1 + x + 8 * mm a) := mul_pos x1 (by linarith)
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) p.le), div_le_one p]
      have := le_mul_of_one_le_left (show 0 ≤ 1 + x + 8 * mm a by linarith)
        (show 1 ≤ 1 + x by linarith)
      linarith
    · have ξ0 : 0 ≤ xij (C i) (C j) a y := Chan.xij_nonneg hc
      have x1 : 1 + xij (C i) (C j) a y ≠ 0 := by linarith
      exact (contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.add contDiffAt_id)
        x1)).log (den _ ξ0).ne'
  have G4 : Good C (fun y => cusp ‖y - C j‖) := by
    refine (good_r C j).comp (φ := cusp) (Set.Ici 0) (fun _ => norm_nonneg _) zero_le_one
      (lip_of_deriv (convex_Ici 0) (fun x _ => hasDerivAt_cusp x) fun x hx => abs_c1_le hx)
      fun _ _ => contDiff_cusp.contDiffAt
  have G23 : Good C (fun y => be a ‖y - C i‖ * ell a (xij (C i) (C j) a y)) := by
    refine G2.mul_bdd G3 (A := 1) (B := Real.log (1 + 8 * mm a)) (fun y => ?_) fun y => ?_
    · have s := Chan.sig_mem ((‖y - C i‖ - a + 2 * mm a) / mm a)
      unfold be
      rw [abs_of_nonneg s.1]; exact s.2
    · have ξ0 : 0 ≤ xij (C i) (C j) a y := Chan.xij_nonneg hc
      rw [abs_of_nonneg (Chan.ell_nonneg hm.le ξ0)]
      exact Chan.ell_le hm.le ξ0
  exact (G1.add G23).sub G4

/-- The exponent `β` of an own electron. -/
theorem good_betaO {a : ℝ} (h : Large a) {C : Fin n → E3} (hC : Equi a C) (i : Fin n) (v : Ver n)
    (hv : v ≠ .lat i) : Good C (betaO C a i v) := by
  have ha := h.pos
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have hR0 : 0 < R0 a := by linarith
  have T := good_tau (C := C) hR i
  cases v with
  | plain => exact good_const 0
  | front => exact T.const_mul c0
  | lat j =>
    have ij : i ≠ j := fun e => hv (by rw [e])
    have P : Good C (fun y => exc (C i) (C j) a y * cut a (C i) y) := by
      refine ⟨⟨2 + 30 * 4, by norm_num, fun x y => ?_⟩, fun y hy => ?_⟩
      · have key := cut_smul_lip hR0 (C i) (fun y => exc (C i) (C j) a y) (L := 2) (K := 4)
          (by norm_num) (fun u v => ?_) (fun u hu => ?_) x y
        · rw [Real.norm_eq_abs] at key
          simp only [smul_eq_mul] at key
          have e : ∀ z, exc (C i) (C j) a z * cut a (C i) z
              = cut a (C i) z * exc (C i) (C j) a z := fun z => mul_comm _ _
          simp only [e]
          exact key
        · have h1 := abs_le.1 (abs_r_sub (C i) u v)
          have h2 := abs_le.1 (abs_r_sub (C j) u v)
          rw [Real.norm_eq_abs, abs_le]
          unfold exc
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        · have h1 := norm_sub_le_norm_sub_add_norm_sub u (C i) (C j)
          rw [hC i j ij] at h1
          have E0 : 0 ≤ exc (C i) (C j) a u := Chan.exc_nonneg (hC i j ij)
          rw [Real.norm_of_nonneg E0]
          unfold exc; linarith
      · have E : ContDiffAt ℝ 2 (fun y => exc (C i) (C j) a y) y :=
          (((good_r C i).smooth y hy).add ((good_r C j).smooth y hy)).sub contDiffAt_const
        exact E.mul (contDiffAt_cut a (hy i))
    have K : Good C (fun y => ∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t) :=
      T.kl ha hR0 fun _ => Chan.tau_nonneg _ (norm_nonneg _)
    have e : betaO C a i (.lat j) = fun y => c0 * (exc (C i) (C j) a y * cut a (C i) y)
        + ∫ t in (0 : ℝ)..tau (R0 a) ‖y - C i‖, kl1 a t := by
      funext y; simp only [betaO, cut, mul_assoc]
    rw [e]
    exact (P.const_mul c0).add K

/-- The exponent `β'` of an electron at a wrong nucleus. -/
theorem good_betaW {a : ℝ} (h : Large a) (C : Fin n → E3) (j : Fin n) (v : Ver n) :
    Good C (betaW C a j v) := by
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have T := good_tau (C := C) hR j
  cases v with
  | plain => exact good_const 0
  | front =>
    exact (((T.add (good_const a)).add (good_const (R0 a))).add
      (good_const (2 * Real.log a))).const_mul c0
  | lat l =>
    exact ((((good_const (if j = l then 0 else a)).add (T.const_mul 2)).add
      (good_const (2 * R0 a))).const_mul c0).add (good_const (2000 * c0 * Real.log a))

/-- `log O` is Lipschitz and `C²` away from the nuclei. -/
theorem good_logO {a : ℝ} (h : Large a) {c : Ch} (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3)
    {C : Fin n → E3} (hC : Equi a C) (k : ℕ) (i : Fin n) (v : Ver n) (hv : v ≠ .lat i) :
    Good C (logO c C a k i v) := by
  have ha := h.pos
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have T := good_tau (C := C) hR i
  have T0 : ∀ y : E3, 0 ≤ tau (R0 a) ‖y - C i‖ := fun _ => Chan.tau_nonneg _ (norm_nonneg _)
  have S := good_sum (C := C) (Finset.univ.erase i) (F := fun j y =>
    -Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
      + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y) - cusp ‖y - C j‖)
    fun j hj => good_partner h hC (Finset.ne_of_mem_erase hj)
  exact (((((good_r C i).neg.add S).add (T.ke c ha h1 h3 T0)).add
    ((good_tau h.Rs_ge i).const_mul (A0 a))).add (good_betaO h hC i v hv)).add
    ((T.logP (n := n) a T0).const_mul k)

/-- `log Q` is Lipschitz and `C²` away from the nuclei. -/
theorem good_logQ {a : ℝ} (h : Large a) (c : Ch) (C : Fin n → E3) (k : ℕ) (j : Fin n)
    (v : Ver n) : Good C (logQ c C a k j v) := by
  have hR : 10 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have T := good_tau (C := C) hR j
  have T0 : ∀ y : E3, 0 ≤ tau (R0 a) ‖y - C j‖ := fun _ => Chan.tau_nonneg _ (norm_nonneg _)
  have S := good_sum (C := C) (Finset.univ.erase j) (F := fun l y => cusp ‖y - C l‖)
    fun l _ => (good_r C l).comp (φ := cusp) (Set.Ici 0) (fun _ => norm_nonneg _) zero_le_one
      (lip_of_deriv (convex_Ici 0) (fun x _ => hasDerivAt_cusp x) fun x hx => abs_c1_le hx)
      fun _ _ => contDiff_cusp.contDiffAt
  exact (((((good_const (-a)).sub (good_r C j)).sub S).add
    ((T.const_mul c.C1).div_const a)).add (good_betaW h C j v)).add
    ((T.logP (n := n) a T0).const_mul k)

/-- The exponent of the factor of electron `i` in the channel `α`. -/
def lF (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n) (i : Fin n)
    (y : E3) : ℝ :=
  if α i = i then logO c C a (nw α) i (v i) y else logQ c C a (nw α) (α i) (v i) y

/-- The constant in front of the channel `α`. -/
def kF (c : Ch) (a : ℝ) (α : Fin n → Fin n) : ℝ :=
  (c.C8 * a * mm a * Real.log a) ^ nw α * a ^ (nw α * (nw α - 1) / 2)

/-- The channel as a constant times one exponential. -/
theorem ychan_eq (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) (α : Fin n → Fin n)
    (x : Pos n) : Ychan c C a v α x = kF c a α * Real.exp (∑ i, lF c C a v α i (x i)) := by
  rw [Real.exp_sum]; rfl

/-- `Y` as a sum of exponentials. -/
theorem yfun_eq (c : Ch) (C : Fin n → E3) (a : ℝ) (v : Fin n → Ver n) :
    Yfun c C a v = esum (kF c a) (lF c C a v) :=
  funext fun x => Finset.sum_congr rfl fun α _ => ychan_eq c C a v α x

/-- The constants of the channels are positive. -/
theorem kF_pos {c : Ch} (h8 : 0 < c.C8) {a : ℝ} (h : Large a) (α : Fin n → Fin n) :
    0 < kF c a α := by
  have ha := h.pos
  have hm : 0 < mm a := lt_of_lt_of_le (by norm_num) h.m_ge
  have hl : 0 < Real.log a := lt_of_lt_of_le (by norm_num) h.log_ge
  unfold kF
  exact mul_pos (pow_pos (mul_pos (mul_pos (mul_pos h8 ha) hm) hl) _) (pow_pos ha _)

/-- All exponents of the channels decay. -/
theorem lF_le (hn : n ≤ 3) {c : Ch} (h1 : 0 ≤ c.C1) (h3 : 0 ≤ c.C3) {a : ℝ} (h : Large a)
    (hA : 4 * Afac c ≤ a) {C : Fin n → E3} (hC : Equi a C) {v : Fin n → Ver n} (hv : Vok v)
    (α : Fin n → Fin n) (i : Fin n) (y : E3) :
    lF c C a v α i y ≤ (Afac c * Real.log a + c0 * (a + 2 * R0 a + 2000 * Real.log a + 2) + 1
      + ∑ l, ‖C l‖) - ‖y‖ / 2 := by
  have ha := h.pos
  have k3 : nw α ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have far : ∀ m : Fin n, ‖y‖ ≤ ‖y - C m‖ + ∑ l, ‖C l‖ := by
    intro m
    have h1' := norm_le_norm_sub_add y (C m)
    have h2 := Finset.single_le_sum (f := fun l => ‖C l‖) (fun l _ => norm_nonneg _)
      (Finset.mem_univ m)
    linarith
  have S0 : 0 ≤ ∑ l, ‖C l‖ := Finset.sum_nonneg fun l _ => norm_nonneg _
  have Av : ∀ r : ℝ, 0 ≤ r → Afac c * r / a ≤ r / 4 := by
    intro r hr
    rw [div_le_iff₀ ha]
    have := mul_le_mul_of_nonneg_right hA hr
    linarith
  have c00 : 0 ≤ c0 := by norm_num [c0]
  have la : 600 ≤ Real.log a := h.log_ge
  have R00 : 0 ≤ R0 a := le_trans (by norm_num) h.R0_ge
  have B0 : 0 ≤ c0 * (a + 2 * R0 a + 2000 * Real.log a + 2) := mul_nonneg c00 (by linarith)
  unfold lF
  split_ifs
  · have p := logO_le hn h h1 h3 hC k3 i (v i) y
    have q := betaO_le h hC i (v i) (hv i) y
    have r0 := norm_nonneg (y - C i)
    have := Av _ r0
    have := far i
    linarith
  · have p := logQ_le hn h h1 h3 C k3 (α i) (v i) y
    have q := betaW_le h C (α i) (v i) y
    have r0 := norm_nonneg (y - C (α i))
    have := Av _ r0
    have := far (α i)
    linarith

end ChanSize

open ChanSize

/-- `Y` is regular enough for the comparison theorems. -/
theorem chan_nice (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3)
    (h8 : 1 ≤ c.C8) : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ v : Fin n → Ver n,
    Vok v → (∀ x, 0 < Yfun c C a v x) ∧ Nice C Set.univ (Yfun c C a v) ∧
      MemLp (Yfun c C a v) 2 volume ∧
      MemLp (fun x => ‖fderiv ℝ (Yfun c C a v) x‖) 2 volume := by
  have hn3 : n ≤ 3 := by omega
  have c1 : 0 ≤ c.C1 := by linarith
  have c3 : 0 ≤ c.C3 := by linarith
  have c8 : 0 < c.C8 := by linarith
  filter_upwards [eventually_large, eventually_ge_atTop (4 * Afac c)] with a h hA C hC v hv
  have K0 : ∀ α : Fin n → Fin n, 0 ≤ kF c a α := fun α => (kF_pos c8 h α).le
  have G : ∀ (α : Fin n → Fin n) (i : Fin n), Good C (lF c C a v α i) := by
    intro α i
    unfold lF
    split_ifs
    · exact good_logO h c1 c3 hC _ i (v i) (hv i)
    · exact good_logQ h c C _ (α i) (v i)
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [yfun_eq]
    exact Finset.sum_pos (fun α _ => mul_pos (kF_pos c8 h α) (Real.exp_pos _))
      ⟨id, Finset.mem_univ _⟩
  · rw [yfun_eq]
    refine ⟨(esum_locallyLipschitz K0 G).locallyLipschitzOn, fun x _ hx => ?_⟩
    exact esum_contDiffAt G fun i l e => hx (Or.inl ⟨i, l, e⟩)
  · rw [yfun_eq]
    exact esum_memLp K0 G fun α i y => lF_le hn3 c1 c3 h hA hC hv α i y

/-- (6.11) with a loss `a^A`. -/
theorem factor_le (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ k ≤ n, ∀ (i : Fin n) (v : Ver n)
    (y : E3), logO c C a k i v y
        ≤ -‖y - C i‖ + betaO C a i v y + A * Real.log a + A * ‖y - C i‖ / a ∧
      logQ c C a k i v y
        ≤ -a - ‖y - C i‖ + betaW C a i v y + A * Real.log a + A * ‖y - C i‖ / a := by
  have hn3 : n ≤ 3 := by omega
  have c1 : 0 ≤ c.C1 := by linarith
  have c3 : 0 ≤ c.C3 := by linarith
  refine ⟨Afac c, ?_⟩
  filter_upwards [eventually_large] with a h C hC k hk i v y
  exact ⟨logO_le hn3 h c1 c3 hC hk i v y, logQ_le hn3 h c1 c3 C hk i v y⟩

/-- (6.11) without a loss, for an own electron. -/
theorem factor_le_sharp (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ (k : ℕ) (i : Fin n) (y : E3),
      logO c C a k i .plain y ≤ -‖y - C i‖ + (∑ j ∈ Finset.univ.erase i,
          (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
            + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y)))
        + A + A * ‖y - C i‖ / a + A * Real.log (1 + max (‖y - C i‖ - a) 0 / mm a)
        + k * Real.log (Pch n a (tau (R0 a) ‖y - C i‖)) := by
  have _ := hn
  have c1 : 0 ≤ c.C1 := by linarith
  have c3 : 0 ≤ c.C3 := by linarith
  refine ⟨Aown c, ?_⟩
  filter_upwards [eventually_large] with a h C _ k i y
  have O := own_bound (c := c) h c1 c3 (norm_nonneg (y - C i))
  have S : (∑ j ∈ Finset.univ.erase i,
        (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
          + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y) - cusp ‖y - C j‖))
      ≤ ∑ j ∈ Finset.univ.erase i,
        (-Real.log ((1 + xij (C i) (C j) a (star a (C i) y)) / (1 + 2 * a))
          + be a ‖y - C i‖ * ell a (xij (C i) (C j) a y)) :=
    Finset.sum_le_sum fun j _ => by
      have := (Chan.cusp_mem (norm_nonneg (y - C j))).1
      linarith
  unfold logO
  simp only [betaO]
  rw [mul_div_assoc (Aown c)]
  linarith

/-- (6.11) without a loss, for a wrong electron. -/
theorem factorQ_le_sharp (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3) :
    ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ (k : ℕ) (j : Fin n) (y : E3),
      logQ c C a k j .plain y ≤ -a - ‖y - C j‖ + A + A * ‖y - C j‖ / a
        + k * Real.log (Pch n a (tau (R0 a) ‖y - C j‖)) := by
  have _ := hn
  have _ := h3
  have c1 : 0 ≤ c.C1 := by linarith
  refine ⟨2 * c.C1, ?_⟩
  filter_upwards [eventually_large] with a h C _ k j y
  have ha := h.pos
  have hr := norm_nonneg (y - C j)
  have T : c.C1 * tau (R0 a) ‖y - C j‖ / a ≤ 2 * c.C1 + 2 * c.C1 * ‖y - C j‖ / a := by
    have t1 := Chan.tau_le (le_trans (by norm_num) h.R0_ge : (10 : ℝ) ≤ R0 a) hr
    have m1 : 0 < max 1 ‖y - C j‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have lr : Real.log (max 1 ‖y - C j‖) ≤ ‖y - C j‖ := by
      have := Real.log_le_sub_one_of_pos m1
      have : max 1 ‖y - C j‖ ≤ 1 + ‖y - C j‖ := max_le (by linarith) (by linarith)
      linarith
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
    have t2 := mul_le_mul_of_nonneg_left
      (show tau (R0 a) ‖y - C j‖ ≤ 2 * ‖y - C j‖ + a by linarith [h.a_ge]) c1
    have := mul_nonneg c1 ha.le
    linarith
  have S : 0 ≤ ∑ l ∈ Finset.univ.erase j, cusp ‖y - C l‖ :=
    Finset.sum_nonneg fun l _ => (Chan.cusp_mem (norm_nonneg _)).1
  unfold logQ
  simp only [betaW]
  linarith

/-- The identity channel from below. -/
theorem chan_id_ge (hn : n = 2 ∨ n = 3) (c : Ch) (h1 : 1 ≤ c.C1) (h3 : 1 ≤ c.C3)
    (h8 : 1 ≤ c.C8) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ (v : Fin n → Ver n) (p q : Fin n), p ≠ q → ∀ x,
      b * Uprod C x * Real.exp (∑ i, betaO C a i (v i) (x i)
          - Real.log ((1 + xij (C p) (C q) a (stars C a x p)) / (1 + 2 * a))
          - Real.log ((1 + xij (C q) (C p) a (stars C a x q)) / (1 + 2 * a)))
        ≤ Ychan c C a v id x ∧ Ychan c C a v id x ≤ Yfun c C a v x := by
  have hn3 : n ≤ 3 := by omega
  have c1 : 0 ≤ c.C1 := by linarith
  have c3 : 0 ≤ c.C3 := by linarith
  have c8 : 0 < c.C8 := by linarith
  refine ⟨Real.exp (-3), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_large] with a h C hC v p q hpq x
  have ha := h.pos
  refine ⟨?_, ?_⟩
  swap
  · refine Finset.single_le_sum (f := fun α => Ychan c C a v α x) (fun α _ => ?_)
      (Finset.mem_univ id)
    rw [ychan_eq]
    exact mul_nonneg (kF_pos c8 h α).le (Real.exp_pos _).le
  -- the attraction terms `F i j ≥ 0`
  set F : Fin n → Fin n → ℝ := fun i j =>
    -Real.log ((1 + xij (C i) (C j) a (star a (C i) (x i))) / (1 + 2 * a)) with hF
  have F0 : ∀ i j, j ≠ i → 0 ≤ F i j := by
    intro i j hij
    have hc : ‖C i - C j‖ = a := hC i j hij.symm
    have ξ0 : 0 ≤ xij (C i) (C j) a (star a (C i) (x i)) := Chan.xij_nonneg hc
    have ξ1 : xij (C i) (C j) a (star a (C i) (x i)) ≤ 2 * a := by
      have h1' := norm_sub_le_norm_sub_add_norm_sub (star a (C i) (x i)) (C i) (C j)
      rw [hc] at h1'
      unfold xij; linarith
    simp only [hF]
    refine neg_nonneg.2 (Real.log_nonpos (div_nonneg (by linarith) (by linarith)) ?_)
    rw [div_le_one (by linarith)]; linarith
  have one : ∀ i, -‖x i - C i‖ + betaO C a i (v i) (x i) + (∑ j ∈ Finset.univ.erase i, F i j) - 1
      ≤ logO c C a 0 i (v i) (x i) := by
    intro i
    have S : (∑ j ∈ Finset.univ.erase i, F i j) - 1 ≤ ∑ j ∈ Finset.univ.erase i,
        (-Real.log ((1 + xij (C i) (C j) a (star a (C i) (x i))) / (1 + 2 * a))
          + be a ‖x i - C i‖ * ell a (xij (C i) (C j) a (x i)) - cusp ‖x i - C j‖) := by
      have le : ∑ j ∈ Finset.univ.erase i, (F i j - 1 / 2) ≤ ∑ j ∈ Finset.univ.erase i,
          (-Real.log ((1 + xij (C i) (C j) a (star a (C i) (x i))) / (1 + 2 * a))
            + be a ‖x i - C i‖ * ell a (xij (C i) (C j) a (x i)) - cusp ‖x i - C j‖) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : ‖C i - C j‖ = a := hC i j (Finset.ne_of_mem_erase hj).symm
        have m0 : 0 ≤ mm a := le_trans (by norm_num) h.m_ge
        have p1 : 0 ≤ be a ‖x i - C i‖ * ell a (xij (C i) (C j) a (x i)) :=
          mul_nonneg (Chan.sig_mem _).1 (Chan.ell_nonneg m0 (Chan.xij_nonneg hc))
        have p2 := (Chan.cusp_mem (norm_nonneg (x i - C j))).2
        simp only [hF]
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at le
      have := card_erase_le hn3 i
      linarith
    have T0 := Chan.tau_nonneg (R0 a) (norm_nonneg (x i - C i))
    have K0 : 0 ≤ ke c a (tau (R0 a) ‖x i - C i‖) := Chan.ke_nonneg ha.le c1 c3 T0
    have A00 : 0 ≤ A0 a * tau (Rs a) ‖x i - C i‖ :=
      mul_nonneg (Real.rpow_nonneg ha.le _) (Chan.tau_nonneg _ (norm_nonneg _))
    unfold logO
    rw [Nat.cast_zero, zero_mul, add_zero]
    linarith
  have G0 : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, F i j := fun i =>
    Finset.sum_nonneg fun j hj => F0 i j (Finset.ne_of_mem_erase hj)
  have two : F p q + F q p ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
    have pick : ∀ i j, j ≠ i → F i j ≤ ∑ k ∈ Finset.univ.erase i, F i k := fun i j hij =>
      Finset.single_le_sum (f := F i) (fun k hk => F0 i k (Finset.ne_of_mem_erase hk))
        (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
    have := Finset.add_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i, F i j)
      (fun i _ => G0 i) (Finset.mem_univ p) (Finset.mem_univ q) hpq
    linarith [pick p q hpq.symm, pick q p hpq]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at total
  have U : Uprod C x ≤ Real.exp (∑ i, -‖x i - C i‖) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · refine div_le_self (Real.exp_pos _).le (Real.le_sqrt_of_sq_le ?_)
      have := Real.two_le_pi
      linarith
  have k1 : kF c a (id : Fin n → Fin n) = 1 := by
    have : nw (id : Fin n → Fin n) = 0 := by simp [nw]
    simp [kF, this]
  have l1 : ∀ i, lF c C a v id i (x i) = logO c C a 0 i (v i) (x i) := by
    intro i
    have : nw (id : Fin n → Fin n) = 0 := by simp [nw]
    simp [lF, this]
  rw [ychan_eq, k1, one_mul]
  simp only [l1]
  have e1 : Real.log ((1 + xij (C p) (C q) a (stars C a x p)) / (1 + 2 * a)) = -F p q := by
    simp only [hF, stars, neg_neg]
  have e2 : Real.log ((1 + xij (C q) (C p) a (stars C a x q)) / (1 + 2 * a)) = -F q p := by
    simp only [hF, stars, neg_neg]
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left U (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have n3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  linarith

end Results.Exchange

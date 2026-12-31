import Results.Wall.PairDeriv.Dell

/-! The bound for the derivative along `A∇ℓ`, assembled. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

/-- Lemma 9.1 (ii), with the field written as `eF`. -/
theorem dell_bound {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hR : 6 * ρ ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u)
      (w : ZState r n), (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ 0 < ell ρ z) →
        |∑ l, ∫ z, deriv (fun t : ℝ => zpot A.mol A.E ((z + t • eF ρ z) 0)
            ((z + t • eF ρ z) 1) (spec (z + t • eF ρ z))) 0 * ‖w.w l z‖ ^ 2|
          ≤ C * A.q id w := by
  obtain ⟨C₀, hC₀, h₀⟩ := sum_bound
  obtain ⟨K, hKp, hK0, hK1⟩ := exists_K hρ
  set s : ℝ := min (ρ / (2 * K)) (1 / (2 * K)) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hKs : K * s ≤ ρ / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (ρ / (2 * K)) (1 / (2 * K))) hKp.le
    rw [← hsdef] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hKs' : K * s ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ρ / (2 * K)) (1 / (2 * K))) hKp.le
    rw [← hsdef] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  refine ⟨3 * C₀ * (1 + 40 * K₀) / s, by positivity, fun ε r n u A w hsupp => ?_⟩
  have h0v : ∀ i, (∀ x, |F0 ρ i x| ≤ K) ∧ ∀ x y, |F0 ρ i x - F0 ρ i y| ≤ K * ‖x - y‖ :=
    fun i => val_lip (smooth_F0 ρ i) (hK0 i)
  have h1v : ∀ i, (∀ x, |F1 ρ i x| ≤ K) ∧ ∀ x y, |F1 ρ i x - F1 ρ i y| ≤ K * ‖x - y‖ :=
    fun i => val_lip (smooth_F1 ρ i) (hK1 i)
  have hnuc : ∀ m, 10 * ρ ≤ ‖A.mol.pos m‖ := A.free
  have hsup : ∀ z, wsq w z ≠ 0 → ‖z 0‖ ≤ ρ ∧ ‖z 1‖ < 2 * ρ ∧ ∀ a, 5 * ρ < ‖spec z a‖ := by
    intro z hz
    obtain ⟨l, hl⟩ := of_wsq hz
    obtain ⟨h1, h2⟩ := hsupp l z hl
    exact ⟨h1, of_ell hρ h2⟩
  set lam : Fin 3 → Tm A.mol n → Pos (n + 2) → ℝ :=
    fun c i z => lin (mol := A.mol) (bl ρ c z) i with hlam
  -- the shifts are small compared with the distance to the poles
  have hfar : ∀ z, wsq w z ≠ 0 → ∀ (i : Tm A.mol n) c, lam c i z ≠ 0 →
      |lam c i z| * s ≤ 3 / 4 * ‖arg A.mol i z‖ ∧ 0 < ‖arg A.mol i z‖ ∧
        ((∃ p, i = .inr (.inr (.inr p))) ∨ 2 * ρ ≤ ‖arg A.mol i z‖) := by
    intro z hz i c hne
    obtain ⟨g1, g2, g3⟩ := hsup z hz
    rcases i with p | p | p | p
    · have hd : 2 * ρ ≤ ‖arg A.mol (.inl p) z‖ :=
        dist_pair_spec p (Y := 5 * ρ) (g3 p.1).le (by linarith)
      refine ⟨?_, lt_of_lt_of_le (by positivity) hd, Or.inr hd⟩
      have e : lam c (.inl p) z = F0 ρ c (z 1) - F1 ρ c (spec z p.1) := by
        simp [hlam, lin, bl_zero, bl_one, bl_succ, spec]
      have hb : |lam c (.inl p) z| ≤ 2 * K := by
        rw [e]
        exact (abs_sub _ _).trans (by linarith [(h0v c).1 (z 1), (h1v c).1 (spec z p.1)])
      have := mul_le_mul_of_nonneg_right hb hs.le
      linarith
    · have hd : 2 * ρ ≤ ‖arg A.mol (n := n) (.inr (.inl p)) z‖ :=
        dist_pair_nuc p (hnuc p.1) (by linarith)
      refine ⟨?_, lt_of_lt_of_le (by positivity) hd, Or.inr hd⟩
      have e : lam c (.inr (.inl p)) z = F0 ρ c (z 1) := by
        simp [hlam, lin, bl_zero, bl_one]
      have hb : |lam c (.inr (.inl p)) z| ≤ K := by rw [e]; exact (h0v c).1 _
      have := mul_le_mul_of_nonneg_right hb hs.le
      linarith
    · have e : lam c (.inr (.inr (.inl p))) z = F1 ρ c (spec z p.1) := by
        simp [hlam, lin, bl_succ, spec]
      have hy : ‖spec z p.1‖ < 6 * ρ := by
        by_contra hc
        exact hne (e.trans (F1_zero hρ c (not_lt.1 hc)))
      have hd : 2 * ρ ≤ ‖arg A.mol (.inr (.inr (.inl p))) z‖ := by
        have e2 : arg A.mol (.inr (.inr (.inl p))) z = spec z p.1 - A.mol.pos p.2 := by
          simp [arg, lin, off, spec, sub_eq_add_neg]
        have h2 := norm_sub_norm_le (A.mol.pos p.2) (spec z p.1)
        rw [norm_sub_rev] at h2
        rw [e2]
        linarith [hnuc p.2]
      refine ⟨?_, lt_of_lt_of_le (by positivity) hd, Or.inr hd⟩
      have hb : |lam c (.inr (.inr (.inl p))) z| ≤ K := by rw [e]; exact (h1v c).1 _
      have := mul_le_mul_of_nonneg_right hb hs.le
      linarith
    · have e : lam c (.inr (.inr (.inr p))) z
          = F1 ρ c (spec z p.1.1) - F1 ρ c (spec z p.1.2) := by
        simp [hlam, lin, bl_succ, spec]
      have ea : arg A.mol (.inr (.inr (.inr p))) z = spec z p.1.1 - spec z p.1.2 := by
        simp [arg, lin, off, spec]
      have hb : |lam c (.inr (.inr (.inr p))) z|
          ≤ K * ‖arg A.mol (.inr (.inr (.inr p))) z‖ := by
        rw [e, ea]; exact (h1v c).2 _ _
      have hpos : 0 < ‖arg A.mol (.inr (.inr (.inr p))) z‖ := by
        have h2 : 0 < |lam c (.inr (.inr (.inr p))) z| := abs_pos.2 hne
        exact pos_of_mul_pos_right (lt_of_lt_of_le h2 hb) hKp.le
      refine ⟨?_, hpos, Or.inl ⟨p, rfl⟩⟩
      have h3 := mul_le_mul_of_nonneg_right hb hs.le
      have h4 := mul_le_mul_of_nonneg_right hKs' hpos.le
      linarith [norm_nonneg (arg A.mol (.inr (.inr (.inr p))) z)]
  have hlm : ∀ c i, Measurable (lam c i) := by
    intro c i
    have h0 : Measurable fun z : Pos (n + 2) => F0 ρ c (z 1) :=
      (smooth_F0 ρ c).continuous.measurable.comp (measurable_pi_apply 1)
    have h1 : ∀ a : Fin n, Measurable fun z : Pos (n + 2) => F1 ρ c (z a.succ.succ) := fun a =>
      (smooth_F1 ρ c).continuous.measurable.comp (measurable_pi_apply _)
    rcases i with p | p | p | p <;>
      simp only [hlam, lin, bl_zero, bl_one, bl_succ, spec, smul_zero, add_zero]
    · exact h0.sub (h1 _)
    · exact h0
    · exact h1 _
    · exact (h1 _).sub (h1 _)
  have hgood : ∀ c, Good volume (arg A.mol) (lam c) (wsq w) s := by
    intro c
    refine ⟨measurable_arg A.mol, hlm c, int_wsq w, wsq_nonneg w, fun z hz i => ?_,
      fun i => ?_⟩
    · rcases eq_or_ne (lam c i z) 0 with h0 | h0
      · rw [h0, abs_zero, zero_mul]; positivity
      exact (hfar z hz i c h0).1
    rcases i with p | p | p | p
    iterate 3
      exact int_cou_bdd w (measurable_arg A.mol _) (hlm c _) (δ := 2 * ρ) (by positivity)
        fun z hz h0 => (hfar z hz _ c h0).2.2.resolve_left (by simp)
    have e : arg A.mol (.inr (.inr (.inr p)))
        = fun z : Pos (n + 2) => z p.1.1.succ.succ - z p.1.2.succ.succ := by
      funext z; simp [arg, lin, off]
    have hm : Measurable fun z => if lam c (.inr (.inr (.inr p))) z = 0 then (0 : ℝ)
        else cou (arg A.mol (.inr (.inr (.inr p))) z) :=
      Measurable.ite (hlm c _ (measurableSet_singleton 0)) measurable_const
        (measurable_cou.comp (measurable_arg A.mol _))
    refine (int_rep' w p.1.1 p.1.2 p.2).mono'
      (hm.aestronglyMeasurable.mul (int_wsq w).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wsq_nonneg w z), e]
    refine mul_le_mul_of_nonneg_right ?_ (wsq_nonneg w z)
    split_ifs
    · rw [abs_zero]; exact cou_nonneg _
    · rw [abs_of_nonneg (cou_nonneg _)]
  -- positivity of the shifted forms
  have hq0 : 0 ≤ A.q id w ∧ w.nrm R ≤ K₀ * A.q id w := by
    have hsp : ∀ l z, w.w l z ≠ 0 → ‖id (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ := by
      intro l z hl
      obtain ⟨g1, g2, _⟩ := hsup z (wsq_ne hl)
      exact ⟨by rw [id_eq]; linarith, by linarith⟩
    exact ⟨q_nonneg A hK measurable_id w hsp, A.pos id measurable_id w hsp⟩
  have hH : ∀ c, ∀ τ ∈ Metric.ball (0 : E3) s,
      0 ≤ (1 + 40 * K₀) * A.q id w
        + ∫ z, Fc (kT A.mol n) (arg A.mol) (lam c) z τ * wsq w z := by
    intro c τ hτ
    have hτs : ‖τ‖ ≤ s := le_of_lt (by simpa using hτ)
    have hKτ : K * ‖τ‖ ≤ ρ / 2 := (mul_le_mul_of_nonneg_left hτs hKp.le).trans hKs
    have hKτ' : K * ‖τ‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hτs hKp.le).trans hKs'
    set p := par3 K hKp τ hKτ' with hp
    set b0 : Bmp ρ := bmp (F0 ρ c) (smooth_F0 ρ c) (fun x hx => F0_zero hρ c hx) hKp (hK0 c)
      with hb0
    set b1 : Bmp ρ := bmp (F1 ρ c) (smooth_F1 ρ c) (fun x hx => F1_zero hρ c hx) hKp (hK1 c)
      with hb1
    set s0 := stp b0 p hρ with hs0
    set s1 := stp b1 p hρ with hs1
    set v := mv s0 s1 w with hv
    have hM : ∀ y : Pos (n + 2), Step.M (fam s0 s1) y = y + fun j => bl ρ c y j • τ := by
      intro y
      funext j
      induction j using Fin.cases with
      | zero =>
        change y 0 = y 0 + (0 : ℝ) • τ
        rw [zero_smul, add_zero]
      | succ j =>
        induction j using Fin.cases with
        | zero => exact push_par3 (F0 ρ c) K hKp τ hKτ' (y 1)
        | succ a => exact push_par3 (F1 ρ c) K hKp τ hKτ' (y a.succ.succ)
    have hsv : ∀ l z, v.w l z ≠ 0 → ‖id (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ := by
      intro l z hz
      have h1 : w.w l (Step.G (fam s0 s1) z) ≠ 0 := fun h => hz (by
        change Step.T (fam s0 s1) (w.w l) z = 0
        rw [Step.T, h, mul_zero])
      obtain ⟨g1, g2, _⟩ := hsup _ (wsq_ne h1)
      set y := Step.G (fam s0 s1) z with hy
      have hz' : z = y + fun j => bl ρ c y j • τ := by
        rw [← hM, hy, Step.M_G]
      have e0 : z 0 = y 0 := by rw [hz']; simp [bl_zero]
      have e1 : z 1 = y 1 + F0 ρ c (y 1) • τ := by rw [hz']; simp [bl_one]
      rw [id_eq, e0, e1]
      refine ⟨by linarith, (norm_add_le _ _).trans ?_⟩
      rw [norm_smul, Real.norm_eq_abs]
      have h2 := mul_le_mul_of_nonneg_right ((h0v c).1 (y 1)) (norm_nonneg τ)
      linarith
    have h2 : 0 ≤ A.q id v := q_nonneg A hK measurable_id v hsv
    have hD : inner ℂ v.toZL (A.𝔇 v.toZL) = inner ℂ w.toZL (A.𝔇 w.toZL) :=
      D_mv s0 s1 A.remote w
        (isMotion_stp b0 p hρ Set.univ fun x hx => absurd (Set.mem_univ x) hx)
        (isMotion_stp b1 p hρ (Metric.ball 0 (6 * ρ)) fun x hx => Or.inl (by simpa using hx))
        (fun x hx => jac_inv_off b1 p hρ hx)
    have hkin : v.kin ≤ w.kin + 40 * w.nrm R := kin_mv hR hρ b0 b1 p w
    have hpot : ∑ l, ∫ z, (zpot A.mol A.E (id (z 0)) (z 1) (spec z) + C₁) * ‖v.w l z‖ ^ 2
        = (∑ l, ∫ z, (zpot A.mol A.E (id (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2)
          + ∫ z, Fc (kT A.mol n) (arg A.mol) (lam c) z τ * wsq w z := by
      have h3 : ∀ l, ∫ z, (zpot A.mol A.E (id (z 0)) (z 1) (spec z) + C₁) * ‖v.w l z‖ ^ 2
          = (∫ z, (zpot A.mol A.E (id (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2)
            + ∫ z, Fc (kT A.mol n) (arg A.mol) (lam c) z τ * ‖w.w l z‖ ^ 2 := by
        intro l
        rw [hv, int_mv s0 s1 w (fun z => zpot A.mol A.E (id (z 0)) (z 1) (spec z) + C₁) l,
          ← integral_add (int_pot A measurable_id w l) (int_Fc_wl (hgood c) hs hτ l)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have h4 := zp_shift A.mol A.E y (bl ρ c y) τ
        rw [← hM] at h4
        have h5 : zpot A.mol A.E (id (Step.M (fam s0 s1) y 0)) (Step.M (fam s0 s1) y 1)
              (spec (Step.M (fam s0 s1) y))
            = zpot A.mol A.E (id (y 0)) (y 1) (spec y)
              + Fc (kT A.mol n) (arg A.mol) (lam c) y τ := h4
        simp only [h5]
        ring
      rw [Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_add_distrib,
        sum_int_wl w _ (fun l => int_Fc_wl (hgood c) hs hτ l)]
    have h6 : A.q id v = A.q id w + (v.kin - w.kin)
        + ∫ z, Fc (kT A.mol n) (arg A.mol) (lam c) z τ * wsq w z := by
      unfold PairSys.q ZState.q
      rw [hpot, hD]
      ring
    have h7 : w.nrm R ≤ K₀ * A.q id w := hq0.2
    rw [h6] at h2
    linarith
  set f : Pos (n + 2) → ℝ :=
    fun z => ∑ c, Dc (kT A.mol n) (arg A.mol) (lam c) (EuclideanSpace.single c 1) z with hf
  have hfm : Measurable f := by
    refine Finset.measurable_fun_sum _ fun c _ => ?_
    unfold Dc dcou
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul
      (Measurable.mul (hlm c i) (Measurable.div ?_ ?_)) _
    · exact ((measurable_arg A.mol i).inner_const
        (c := EuclideanSpace.single c (1 : ℝ))).neg
    · exact (measurable_arg A.mol i).norm.pow_const 3
  have h1 := h₀ r n (Tm A.mol n) (kT A.mol n) (arg A.mol) lam w s ((1 + 40 * K₀) * A.q id w) f
    hs hfm hgood hH (fun _ _ => rfl)
  have h2 : ∀ l, ∫ z, deriv (fun t : ℝ => zpot A.mol A.E ((z + t • eF ρ z) 0)
          ((z + t • eF ρ z) 1) (spec (z + t • eF ρ z))) 0 * ‖w.w l z‖ ^ 2
      = ∫ z, f z * ‖w.w l z‖ ^ 2 := by
    intro l
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (w.w l z) 0 with h0 | h0
    · simp [h0]
    congr 1
    have hder := zp_deriv A.mol A.E z (eF ρ z) (fun i hi => by
      have hi' : ∃ c, lam c i z ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hi ?_
        rw [lin_coord (eF ρ z) i]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [eF_coord]
        exact (congrArg (fun t : ℝ => t • EuclideanSpace.single c (1 : ℝ)) (hc c)).trans
          (zero_smul _ _)
      obtain ⟨c, hc⟩ := hi'
      exact norm_pos_iff.1 (hfar z (wsq_ne h0) i c hc).2.1)
    change deriv (fun t : ℝ => zp A.mol A.E (z + t • eF ρ z)) 0 = f z
    rw [hder.deriv]
    simp only [hf, Dc, hlam, eF_coord]
  rw [Finset.sum_congr rfl fun l _ => h2 l]
  refine h1.trans (le_of_eq ?_)
  field_simp

end Results.Wall.PD

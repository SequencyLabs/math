import Results.Wall.PairDeriv.Dx

/-! The second order bound of `W(x) - W(0)` (Lemma 9.1 (iii)). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-! ### A reflection that takes the first axis to the direction of `x` -/

/-- The first axis. -/
def e1 : E3 := EuclideanSpace.single 0 1

/-- The normal of the mirror. -/
def nv (x : E3) : E3 := e1 - ‖x‖⁻¹ • x

/-- The reflection. -/
def refl (x v : E3) : E3 := v - (2 * ⟪nv x, v⟫ / ‖nv x‖ ^ 2) • nv x

/-- The first axis is a unit vector. -/
theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

/-- The reflection is an isometry. -/
theorem norm_refl (x v : E3) : ‖refl x v‖ = ‖v‖ := by
  have h : ‖refl x v‖ ^ 2 = ‖v‖ ^ 2 := by
    unfold refl
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm v]
    rcases eq_or_ne (nv x) 0 with h0 | h0
    · simp [h0]
    have : ‖nv x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The reflection is linear. -/
theorem refl_add_smul (x a b : E3) (t : ℝ) : refl x (a + t • b) = refl x a + t • refl x b := by
  have h : ∀ c d : E3, refl x (c + d) = refl x c + refl x d := by
    intro c d
    unfold refl
    rw [inner_add_right, mul_add, add_div, add_smul]
    abel
  have h2 : refl x (t • b) = t • refl x b := by
    unfold refl
    rw [inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring
  rw [h, h2]

/-- The reflection is an involution. -/
theorem refl_refl (x v : E3) : refl x (refl x v) = v := by
  rcases eq_or_ne (nv x) 0 with h0 | h0
  · simp [refl, h0]
  have hn : ‖nv x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 : ⟪nv x, refl x v⟫ = -⟪nv x, v⟫ := by
    unfold refl
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  conv_lhs => rw [refl, h1]
  rw [refl, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The kernel commutes with the reflection. -/
theorem cou_refl (x a τ : E3) (t : ℝ) : cou (refl x a + t • τ) = cou (a + t • refl x τ) := by
  unfold cou
  rw [← norm_refl x (a + t • refl x τ), refl_add_smul, refl_refl]

/-- The reflection takes `|x| e₁` to `x`. -/
theorem refl_e1 {x : E3} (hx : x ≠ 0) : ‖x‖ • refl x e1 = x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : refl x e1 = ‖x‖⁻¹ • x := by
    rcases eq_or_ne (nv x) 0 with h0 | h0
    · have h2 : e1 = ‖x‖⁻¹ • x := sub_eq_zero.1 h0
      simp [refl, h0, ← h2]
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h3 : ‖nv x‖ ^ 2 = 2 * ⟪nv x, e1⟫ := by
      unfold nv
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, norm_e1, hu,
        real_inner_comm e1]
      ring
    have h4 : ‖nv x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
    unfold refl
    rw [← h3, div_self h4, one_smul, nv, sub_sub_cancel]
  rw [h1, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The reflection is measurable. -/
theorem measurable_refl {X : Type*} [MeasurableSpace X] {f g : X → E3} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun z => refl (f z) (g z) := by
  have h : Measurable fun z => nv (f z) := by
    unfold nv
    exact measurable_const.sub (hf.norm.inv.smul hf)
  unfold refl
  exact hg.sub ((((h.inner hg).const_mul 2).div (h.norm.pow_const 2)).smul h)

/-! ### The family -/

/-- The configuration with `x = 0`. -/
def z0 (z : Pos (n + 2)) : Pos (n + 2) := Function.update z 0 0

/-- The arguments, reflected. -/
def Ae (mol : Molecule) (i : Tm mol n) (z : Pos (n + 2)) : E3 := refl (z 0) (arg mol i (z0 z))

/-- The shifts. -/
def lame (mol : Molecule) (s : ℝ) (i : Tm mol n) (z : Pos (n + 2)) : ℝ :=
  lin (mol := mol) (bx n (‖z 0‖ / s)) i

/-- `x = 0` in `z0`. -/
theorem z0_zero (z : Pos (n + 2)) : z0 z 0 = 0 := by simp [z0]

/-- `c` is kept in `z0`. -/
theorem z0_one (z : Pos (n + 2)) : z0 z 1 = z 1 := by simp [z0]

/-- The spectators are kept in `z0`. -/
theorem z0_spec (z : Pos (n + 2)) : spec (z0 z) = spec z := by
  funext a; simp [spec, z0, Fin.succ_ne_zero]

/-- The reflection keeps the distance to the pole. -/
theorem norm_Ae (mol : Molecule) (i : Tm mol n) (z : Pos (n + 2)) :
    ‖Ae mol i z‖ = ‖arg mol i (z0 z)‖ := norm_refl _ _

/-- The reflected arguments are measurable. -/
theorem measurable_Ae (mol : Molecule) (i : Tm mol n) : Measurable (Ae mol i) := by
  refine measurable_refl (measurable_pi_apply 0) ((measurable_arg mol i).comp ?_)
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : j = 0
  · subst hj; simp [z0]
  · simp only [z0, Function.update_of_ne hj]; exact measurable_pi_apply j

/-- The potential with `x` replaced by `(‖x‖/s) H_x τ`. -/
theorem zp_even (mol : Molecule) (E s : ℝ) (z : Pos (n + 2)) (τ : E3) :
    zpot mol E ((‖z 0‖ / s) • refl (z 0) τ) (z 1) (spec z)
      = zpot mol E 0 (z 1) (spec z) + Fc (kT mol n) (Ae mol) (lame mol s) z τ := by
  have h := zp_shift mol E (z0 z) (bx n (‖z 0‖ / s)) (refl (z 0) τ)
  have hd1 : (z0 z + fun j => bx n (‖z 0‖ / s) j • refl (z 0) τ) 0
      = (‖z 0‖ / s) • refl (z 0) τ := by simp [bx, z0_zero]
  have hd2 : (z0 z + fun j => bx n (‖z 0‖ / s) j • refl (z 0) τ) 1 = z 1 := by
    simp [bx, z0_one]
  have hd3 : spec (z0 z + fun j => bx n (‖z 0‖ / s) j • refl (z 0) τ) = spec z := by
    rw [← z0_spec z]; funext a; simp [spec, bx, Fin.succ_ne_zero]
  unfold zp at h
  rw [hd1, hd2, hd3, z0_zero, z0_one, z0_spec] at h
  rw [h]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hc : cou (refl (z 0) (arg mol i (z0 z))) = cou (arg mol i (z0 z)) := by
    unfold cou; rw [norm_refl]
  simp only [Ae, lame]
  rw [cou_refl, hc]

/-- Exchange of the two electrons of the pair in the labels. -/
def swp (mol : Molecule) (n : ℕ) : Tm mol n ≃ Tm mol n :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot) (Equiv.refl _))

/-- The family is even in `τ`. -/
theorem Fc_even (mol : Molecule) (s : ℝ) (z : Pos (n + 2)) (τ : E3) :
    Fc (kT mol n) (Ae mol) (lame mol s) z (-τ) = Fc (kT mol n) (Ae mol) (lame mol s) z τ := by
  unfold Fc
  refine Fintype.sum_equiv (swp mol n) _ _ fun i => ?_
  have hsg : ∀ b : Bool, sg (!b) = -sg b := by intro b; cases b <;> simp [sg]
  have h1 : kT mol n (swp mol n i) = kT mol n i := by rcases i with p | p | p | p <;> rfl
  have h2 : Ae mol (swp mol n i) z = Ae mol i z := by
    rcases i with p | p | p | p
    · simp [swp, Ae, arg, lin, off, z0_zero]
    · simp [swp, Ae, arg, lin, off, z0_zero]
    · rfl
    · rfl
  have h3 : lame mol s (swp mol n i) z • τ = lame mol s i z • (-τ) := by
    rw [smul_neg, ← neg_smul]
    congr 1
    rcases i with p | p | p | p
    · simp [swp, lame, lin_bx_inl, hsg, neg_div]
    · simp [swp, lame, lin_bx_nuc, hsg, neg_div]
    · simp [swp, lame, lin_bx_sn]
    · simp [swp, lame, lin_bx_ss]
  rw [h1, h2, h3]

/-! ### The diagonal bound -/

/-- `W(x) - W(0)`. -/
def Dw (mol : Molecule) (z : Pos (n + 2)) : ℝ :=
  wpot mol (z 0) (z 1) (spec z) - wpot mol 0 (z 1) (spec z)

/-- `W(x) - W(0)` is measurable. -/
theorem measurable_Dw (mol : Molecule) : Measurable (Dw (n := n) mol) := by
  unfold Dw wpot npot cou spec
  fun_prop

/-- The diagonal bound, and integrability of `(W(x) - W(0)) |w|²`. -/
theorem diag_bound {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u) (r₀ : ℝ),
      0 < r₀ → r₀ ≤ ρ → ∀ w : ZState r n, Supp ρ r₀ w →
        0 ≤ A.q (fun _ => 0) w ∧ (∀ l, Integrable fun z => Dw A.mol z * ‖w.w l z‖ ^ 2) ∧
          |∑ l, ∫ z, Dw A.mol z * ‖w.w l z‖ ^ 2| ≤ C * r₀ ^ 2 * A.q (fun _ => 0) w := by
  obtain ⟨C₀, hC₀, h₀⟩ := harnack_even
  refine ⟨C₀ / (4 * ρ ^ 2), by positivity, fun ε r n u A r₀ hr₀ hr₀ρ w hS => ?_⟩
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  have hnuc : ∀ m, 10 * ρ ≤ ‖A.mol.pos m‖ := A.free
  set lam := lame (n := n) A.mol r₀ with hlam
  have hfar : ∀ z, wsq w z ≠ 0 → ∀ i : Tm A.mol n, lam i z ≠ 0 →
      |lam i z| ≤ 1 / 2 ∧ 7 / 5 * ρ ≤ ‖Ae A.mol i z‖ := by
    intro z hz i h0
    obtain ⟨h1, h2, h3⟩ := hS.at hz
    have hq : |‖z 0‖ / r₀| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hr₀]; exact h1
    have hhalf : ∀ b : Bool, |sg b / 2 * (‖z 0‖ / r₀)| ≤ 1 / 2 := by
      intro b
      rw [abs_mul, abs_div, abs_sg, abs_two]
      nlinarith
    have hx0 : ‖z0 z 0‖ = 0 := by rw [z0_zero, norm_zero]
    rw [norm_Ae]
    rcases i with p | p | p | p
    · refine ⟨?_, dist_pair_spec p (Y := 4 * ρ) (by rw [z0_spec]; exact h3 p.1) (by
        rw [hx0, z0_one]; linarith)⟩
      simp only [hlam, lame, lin_bx_inl]; exact hhalf _
    · refine ⟨?_, dist_pair_nuc p (hnuc p.1) (by rw [hx0, z0_one]; linarith)⟩
      simp only [hlam, lame, lin_bx_nuc]; exact hhalf _
    · exact absurd (by simp only [hlam, lame, lin_bx_sn]) h0
    · exact absurd (by simp only [hlam, lame, lin_bx_ss]) h0
  have hgood : Good volume (Ae A.mol) lam (wsq w) (2 * ρ) := by
    have hm : ∀ i, Measurable (lam i) := fun i =>
      measurable_lin_bx ((measurable_pi_apply 0).norm.div_const r₀) i
    refine ⟨measurable_Ae A.mol, hm, int_wsq w, wsq_nonneg w, fun z hz i => ?_, fun i => ?_⟩
    · rcases eq_or_ne (lam i z) 0 with h0 | h0
      · rw [h0, abs_zero, zero_mul]; positivity
      obtain ⟨h1, h2⟩ := hfar z hz i h0
      nlinarith [abs_nonneg (lam i z)]
    · exact int_cou_bdd w (measurable_Ae A.mol i) (hm i) (δ := 7 / 5 * ρ) (by positivity)
        fun z hz h0 => (hfar z hz i h0).2
  have hq0 : 0 ≤ A.q (fun _ => 0) w := by
    refine q_nonneg A hK measurable_const w fun l z hl => ?_
    obtain ⟨_, h2, _⟩ := hS l z hl
    rw [norm_zero]
    exact ⟨by positivity, by linarith⟩
  have hpos : ∀ τ ∈ Metric.ball (0 : E3) (2 * ρ),
      0 ≤ A.q (fun _ => 0) w + ∫ z, Fc (kT A.mol n) (Ae A.mol) lam z τ * wsq w z := by
    intro τ hτ
    have hT : Measurable fun x : E3 => (‖x‖ / r₀) • refl x τ :=
      (measurable_norm.div_const r₀).smul (measurable_refl measurable_id measurable_const)
    refine pos_of_shift A hK (T := fun _ => 0) (T' := fun x => (‖x‖ / r₀) • refl x τ)
      measurable_const hT hgood hs hτ (fun z _ => zp_even A.mol A.E r₀ z τ) (fun l z hl => ?_)
    obtain ⟨h1, h2, _⟩ := hS l z hl
    refine ⟨?_, by linarith⟩
    rw [norm_smul, norm_refl, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖z 0‖ / r₀ ≤ 1 := (div_le_one hr₀).2 h1
    have h4 : ‖τ‖ ≤ 2 * ρ := le_of_lt (by simpa using hτ)
    calc ‖z 0‖ / r₀ * ‖τ‖ ≤ 1 * (2 * ρ) := mul_le_mul h3 h4 (norm_nonneg _) zero_le_one
      _ = 2 * ρ := one_mul _
  set τ₀ : E3 := r₀ • e1 with hτ₀
  have hnτ : ‖τ₀‖ = r₀ := by rw [hτ₀, norm_smul, norm_e1, mul_one, Real.norm_of_nonneg hr₀.le]
  have hmem : τ₀ ∈ Metric.ball (0 : E3) (2 * ρ) := by
    rw [mem_ball_zero_iff, hnτ]; linarith
  have hF : ∀ z, wsq w z ≠ 0 → Fc (kT A.mol n) (Ae A.mol) lam z τ₀ = Dw A.mol z := by
    intro z _
    have h := zp_even A.mol A.E r₀ z τ₀
    have e : (‖z 0‖ / r₀) • refl (z 0) τ₀ = z 0 := by
      have e2 : refl (z 0) τ₀ = r₀ • refl (z 0) e1 := by
        have := refl_add_smul (z 0) 0 e1 r₀
        rw [zero_add] at this
        rw [hτ₀, this]
        simp [refl]
      rw [e2, smul_smul, div_mul_cancel₀ _ hr₀.ne']
      rcases eq_or_ne (z 0) 0 with h0 | h0
      · rw [h0, norm_zero, zero_smul]
      exact refl_e1 h0
    rw [e] at h
    unfold Dw
    unfold zpot at h
    rw [hlam]
    linarith
  have hint : ∀ l, Integrable fun z => Dw A.mol z * ‖w.w l z‖ ^ 2 := by
    intro l
    refine (int_Fc_wl (k := kT A.mol n) hgood hs hmem l).congr (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (w.w l z) 0 with h0 | h0
    · simp [h0]
    rw [hF z (wsq_ne h0)]
  refine ⟨hq0, hint, ?_⟩
  have h1 := h₀ (2 * ρ) _ hs (hgood.harmonic (kT A.mol n) hs (A.q (fun _ => 0) w))
    (fun τ hτ => hpos τ hτ) (fun τ => by simp only [Fc_even, hlam]) τ₀ (by rw [hnτ]; linarith)
  have e0 : (fun z => Fc (kT A.mol n) (Ae A.mol) lam z 0 * wsq w z) = fun _ => (0 : ℝ) := by
    funext z; rw [Fc_zero, zero_mul]
  rw [e0, integral_zero, add_zero, add_sub_cancel_left, hnτ] at h1
  have e3 : ∑ l, ∫ z, Dw A.mol z * ‖w.w l z‖ ^ 2
      = ∫ z, Fc (kT A.mol n) (Ae A.mol) lam z τ₀ * wsq w z := by
    rw [sum_int_wl w (Dw A.mol) hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (wsq w z) 0 with h0 | h0
    · simp [h0]
    rw [hF z h0]
  rw [e3]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

end Results.Wall.PD

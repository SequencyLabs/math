import Results.Exchange.Integral.Smooth
import Results.Exchange.Imports

/-! Package B22, first part: `D Φ = (2 + O(a^(-1/2))) Φ` on `M_δ`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Integral

variable {n : ℕ}

/-- Eventual facts on the parameters. -/
theorem params (d A : ℝ) (hd : 0 < d) : ∀ᶠ a in atTop, 0 < a ∧ 5 ≤ R0 a ∧ 4 * R0 a < d * a / 2 ∧
    A ≤ Real.log a ∧ A ≤ Lam a ∧ mm a ≤ d * a ∧ A ≤ a := by
  have h1 : ∀ᶠ a : ℝ in atTop, Real.log a ≤ d / 48 * a := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < d / 48 by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with a ha h1
    rwa [Real.norm_of_nonneg (Real.log_nonneg h1), id_eq,
      Real.norm_of_nonneg (by linarith)] at ha
  have h2 : ∀ᶠ a : ℝ in atTop, A ≤ Lam a :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop A
  have h3 : ∀ᶠ a : ℝ in atTop, d⁻¹ ≤ a ^ (24 / 25 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 24 / 25 by norm_num)).eventually_ge_atTop _
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop A,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop A] with
    a h1 h2 h3 h4 h5 h6 h7
  refine ⟨h4, ?_, ?_, h5, h2, ?_, h7⟩
  · rw [R0]; linarith
  · have : 0 < d * a := by positivity
    rw [R0]; linarith
  · have h8 : a = mm a * a ^ (24 / 25 : ℝ) := by
      rw [mm, ← Real.rpow_add h4]; norm_num
    have h9 : 0 ≤ mm a := Real.rpow_nonneg h4.le _
    have h10 : 1 ≤ d * a ^ (24 / 25 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 hd.le
      rwa [mul_inv_cancel₀ hd.ne'] at this
    calc mm a = mm a * 1 := (mul_one _).symm
      _ ≤ mm a * (d * a ^ (24 / 25 : ℝ)) := mul_le_mul_of_nonneg_left h10 h9
      _ = d * a := by
          conv_rhs => rw [h8]
          ring

/-- The unit vector between two nuclei. -/
theorem ax_facts {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 ∧ C q = C p + a • ax C a p q := by
  constructor
  · rw [ax, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, hC q p hpq.symm,
      inv_mul_cancel₀ ha.ne']
  · rw [ax, smul_inv_smul₀ ha.ne', add_sub_cancel]

/-- Geometry of one electron near the segment, `y = x - C_p`, `l = y·e`. -/
theorem one_geom {e y : E3} (he : ‖e‖ = 1) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hl : d * a / 2 ≤ inner ℝ y e) (hl' : inner ℝ y e ≤ a - d * a / 2)
    (hp : ‖y - inner ℝ y e • e‖ ≤ √a / d) :
    d * a / 2 ≤ ‖y‖ ∧ d * a / 2 ≤ ‖y - a • e‖ ∧
      inner ℝ y e ≤ ‖y‖ ∧ ‖y‖ - inner ℝ y e ≤ 1 / d ^ 3 ∧
      a - inner ℝ y e ≤ ‖y - a • e‖ ∧ ‖y - a • e‖ - (a - inner ℝ y e) ≤ 1 / d ^ 3 := by
  have hl0 : 0 < inner ℝ y e := lt_of_lt_of_le (by positivity) hl
  have h1 := norm_sub_inner_le he ha hd (by rwa [abs_of_pos hl0]) hp
  have h2 : inner ℝ (y - a • e) e = inner ℝ y e - a := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have h3 : (y - a • e) - inner ℝ (y - a • e) e • e = y - inner ℝ y e • e := by
    rw [h2, sub_smul]; abel
  have h4 : |inner ℝ (y - a • e) e| = a - inner ℝ y e := by
    rw [h2, abs_sub_comm, abs_of_nonneg]
    have : 0 < d * a / 2 := by positivity
    linarith
  have h5 := norm_sub_inner_le (y := y - a • e) he ha hd (by rw [h4]; linarith) (by rwa [h3])
  rw [abs_of_pos hl0] at h1
  rw [h4] at h5
  exact ⟨by linarith [h1.1], by linarith [h5.1], h1.1, h1.2, h5.1, h5.2⟩

/-- Upper bound for `|τ(r₁) - τ(r₂)|`. -/
theorem abs_tau_sub_le : ∃ A : ℝ, ∀ R r s B : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ s → r ≤ B → s ≤ B →
    R ≤ B → |tau R r - tau R s| ≤ B - R + A + Real.log (B / R) := by
  obtain ⟨A, hA⟩ := tau_size
  refine ⟨A, fun R r s B hR hr hs hrB hsB hRB => ?_⟩
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ B → 0 ≤ tau R t ∧ tau R t ≤ B - R + A + Real.log (B / R) := by
    intro t ht htB
    obtain ⟨h1, -, h3, -⟩ := hA R t hR ht
    refine ⟨h1, ?_⟩
    have h4 : max (t - R) 0 ≤ B - R := max_le (by linarith) (by linarith)
    have h5 : Real.log (max 1 (t / R)) ≤ Real.log (B / R) := by
      refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
      · rwa [le_div_iff₀ (by linarith), one_mul]
      · exact div_le_div_of_nonneg_right htB (by linarith)
    linarith
  have h1 := key r hr hrB
  have h2 := key s hs hsB
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The two values of `τ` differ by clearly less than `a`. -/
theorem tau_gap {Aτ : ℝ} (hAτ : ∀ R r s B : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ s → r ≤ B → s ≤ B →
      R ≤ B → |tau R r - tau R s| ≤ B - R + Aτ + Real.log (B / R))
    {a d r s : ℝ} (ha1 : 1 ≤ a) (hR5 : 5 ≤ R0 a) (hlA : 1 / d ^ 3 + Aτ ≤ Real.log a)
    (hEda : 1 / d ^ 3 ≤ d * a / 2) (hda : 0 ≤ d * a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrB : r ≤ a - d * a / 2 + 1 / d ^ 3) (hsB : s ≤ a - d * a / 2 + 1 / d ^ 3)
    (hRB : R0 a ≤ a - d * a / 2 + 1 / d ^ 3) :
    |tau (R0 a) r - tau (R0 a) s| ≤ a - d * a / 4 := by
  have ha : 0 < a := by linarith
  have hR0 : 0 < R0 a := by linarith
  have h1 := hAτ (R0 a) r s (a - d * a / 2 + 1 / d ^ 3) hR5 hr hs hrB hsB hRB
  have h2 : Real.log ((a - d * a / 2 + 1 / d ^ 3) / R0 a) ≤ Real.log a := by
    refine Real.log_le_log (div_pos (lt_of_lt_of_le hR0 hRB) hR0) ?_
    rw [div_le_iff₀ hR0]
    have : a * 1 ≤ a * R0 a := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith
  have h5 : R0 a = 3 * Real.log a := rfl
  have h6 : 0 ≤ Real.log a := Real.log_nonneg ha1
  linarith

/-- The derivative of the product of hydrogen functions and `e^h` along a line. -/
theorem fderiv_apply_eq {G : Pos n → ℝ} {x v : Pos n} {D : ℝ} (hG : DifferentiableAt ℝ G x)
    (h : HasDerivAt (fun t : ℝ => G (x + t • v)) D 0) : fderiv ℝ G x v = D := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
    simpa using hG.hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).unique h

/-- `e · ∇_i G` as a directional derivative. -/
theorem inner_gradi {G : Pos n → ℝ} {x : Pos n} (hG : DifferentiableAt ℝ G x) (i : Fin n)
    (e : E3) : inner ℝ e (gradi i G x) = fderiv ℝ G x (Pi.single i e) := by
  have h1 := hasFDerivAt_update (𝕜 := ℝ) (E := fun _ : Fin n => E3) x (i := i) (x i)
  have h2 : HasFDerivAt G (fderiv ℝ G x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hG.hasFDerivAt
  have h3 := h2.comp (x i) h1
  have h4 : fderiv ℝ (fun y => G (Function.update x i y)) (x i)
      = (fderiv ℝ G x).comp
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ E3))) := h3.fderiv
  rw [gradi, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, h4]
  change fderiv ℝ G x _ = _
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- `U` along the line. -/
theorem uprod_line {C : Fin n → E3} {x y : Pos n} {p q : Fin n} (hpq : p ≠ q)
    (h : ∀ i, i ≠ p → i ≠ q → y i = x i) :
    Uprod C y = Uprod C x * Real.exp (-(‖y p - C p‖ - ‖x p - C p‖)
      - (‖y q - C q‖ - ‖x q - C q‖)) := by
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
  have key : ∀ z : Pos n, Uprod C z = hyd (z p - C p) * (hyd (z q - C q) *
      ∏ i ∈ (Finset.univ.erase p).erase q, hyd (z i - C i)) := by
    intro z
    rw [Uprod, Finset.mul_prod_erase _ (fun i => hyd (z i - C i)) hq,
      Finset.mul_prod_erase _ (fun i => hyd (z i - C i)) (Finset.mem_univ p)]
  have hr : ∏ i ∈ (Finset.univ.erase p).erase q, hyd (y i - C i)
      = ∏ i ∈ (Finset.univ.erase p).erase q, hyd (x i - C i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [h i hi.2.1 hi.1]
  have hh : ∀ w w' : E3, hyd w' = hyd w * Real.exp (-(‖w'‖ - ‖w‖)) := by
    intro w w'
    rw [hyd, hyd, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  rw [key y, key x, hr, hh (x p - C p) (y p - C p), hh (x q - C q) (y q - C q),
    sub_eq_add_neg (-(‖y p - C p‖ - ‖x p - C p‖)), Real.exp_add]
  ring

/-! ### The terms of `h` along the line -/

/-- The term `log f(ξ)` along the line. -/
theorem deriv_frep_term {e δ : E3} (he : ‖e‖ = 1) (hδ : δ ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ D, HasDerivAt (fun t : ℝ => Real.log (frep (‖δ + t • (2 : ℝ) • e‖
        + inner ℝ (δ + t • (2 : ℝ) • e) e) / frep (2 * a))) D 0 ∧ |D| ≤ 2 / ‖δ‖ := by
  have hδpos : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ‖δ‖ + inner ℝ δ e := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by
    have h1 := abs_real_inner_le_norm δ e
    rw [he, mul_one] at h1
    have := (abs_le.1 h1).1
    linarith
  have Hξ : HasDerivAt (fun t : ℝ => ‖δ + t • (2 : ℝ) • e‖ + inner ℝ (δ + t • (2 : ℝ) • e) e)
      (2 * ξ / ‖δ‖) 0 := by
    have h1 := hasDerivAt_norm_line hδ ((2 : ℝ) • e)
    have h2 : HasDerivAt (fun t : ℝ => inner ℝ (δ + t • (2 : ℝ) • e) e) 2 0 := by
      have h3 : (fun t : ℝ => inner ℝ (δ + t • (2 : ℝ) • e) e)
          = fun t : ℝ => inner ℝ δ e + t * 2 := by
        funext t
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he]
        ring
      rw [h3]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const 2).const_add (inner ℝ δ e)
    refine (h1.add h2).congr_deriv ?_
    rw [inner_smul_right, hξ]
    field_simp
    ring
  have h0 : ξ = ‖δ + (0 : ℝ) • (2 : ℝ) • e‖ + inner ℝ (δ + (0 : ℝ) • (2 : ℝ) • e) e := by
    simp [hξ]
  have h1 : HasDerivAt frep (frep1 ξ) ξ := by
    have := (contDiff_frep.differentiable (by simp) ξ).hasDerivAt
    rwa [(frep_ode ξ).1] at this
  have h2 := (h1.comp_of_eq 0 Hξ h0).div_const (frep (2 * a))
  have h4 : frep (2 * a) ≠ 0 := (frep_pos (by linarith)).ne'
  have h5 : frep ξ ≠ 0 := (frep_pos hξ0).ne'
  refine ⟨frep1 ξ / frep ξ * (2 * ξ / ‖δ‖), ?_, ?_⟩
  · refine (h2.log ?_).congr_deriv ?_
    · simp only [Function.comp, ← h0]
      exact div_ne_zero h5 h4
    · simp only [Function.comp, ← h0]
      field_simp
  · obtain ⟨f0, f1, -⟩ := frep_bounds hξ0
    have h1 : 0 ≤ frep1 ξ / frep ξ := (div_pos f0 (frep_pos hξ0)).le
    have h2 : 0 ≤ 2 * ξ / ‖δ‖ := div_nonneg (by linarith) (norm_nonneg _)
    rw [abs_of_nonneg (mul_nonneg h1 h2)]
    refine le_trans (mul_le_mul_of_nonneg_right f1 h2) ?_
    have h4 : (0 : ℝ) < 1 + ξ := by linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h4 hδpos) hδpos]
    nlinarith [mul_nonneg hξ0 hδpos.le]

/-- The terms `log (1 + ξ_i)` along the line. -/
theorem deriv_log_term {g : ℝ → ℝ} {g' a L : ℝ} (hg : HasDerivAt g g' 0) (hg' : |g'| ≤ 2)
    (ha : 0 < a) (hL : 0 < L) (hlow : L ≤ 1 + g 0) :
    ∃ D, HasDerivAt (fun t => Real.log ((1 + g t) / (1 + 2 * a))) D 0 ∧ |D| ≤ 2 / L := by
  have hpos : 0 < 1 + g 0 := lt_of_lt_of_le hL hlow
  have h2a : (0 : ℝ) < 1 + 2 * a := by linarith
  refine ⟨g' / (1 + g 0), ?_, ?_⟩
  · refine (((hg.const_add 1).div_const (1 + 2 * a)).log (div_pos hpos h2a).ne').congr_deriv ?_
    field_simp
  · rw [abs_div, abs_of_pos hpos]
    exact div_le_div₀ (by norm_num) hg' hL hlow

/-- The function `F` along the line. -/
theorem deriv_F_term {r₁ r₂ : ℝ → ℝ} {d₁ d₂ R a c : ℝ} (h₁ : HasDerivAt r₁ d₁ 0)
    (h₂ : HasDerivAt r₂ d₂ 0) (b₁ : |d₁| ≤ 1) (b₂ : |d₂| ≤ 1) (p₁ : 0 < r₁ 0) (p₂ : 0 < r₂ 0)
    (hR : 5 ≤ R) (ha : 0 < a) (hc : 0 < c) (hq : |tau R (r₁ 0) - tau R (r₂ 0)| ≤ a - c) :
    ∃ D, HasDerivAt (fun t => Fpq a (tau R (r₁ t)) (tau R (r₂ t))) D 0 ∧
      |D| ≤ 40 / a + 40 / c := by
  have htau : ∀ (g : ℝ → ℝ) (g' : ℝ), HasDerivAt g g' 0 → |g'| ≤ 1 → 0 < g 0 →
      ∃ D, HasDerivAt (fun t => tau R (g t)) D 0 ∧ |D| ≤ 40 := by
    intro g g' hg hg' hv0
    refine ⟨tau1 R (g 0) * g', (tau_deriv hR hv0).1.comp_of_eq 0 hg rfl, ?_⟩
    obtain ⟨t0, t1⟩ := tau1_bounds hR hv0
    rw [abs_mul, abs_of_nonneg t0]
    have : wR R (g 0) ≤ 1 := min_le_left _ _
    calc tau1 R (g 0) * |g'| ≤ 40 * 1 :=
          mul_le_mul (by linarith) hg' (abs_nonneg _) (by norm_num)
      _ = 40 := mul_one _
  obtain ⟨T1, HT1, bT1⟩ := htau r₁ d₁ h₁ b₁ p₁
  obtain ⟨T2, HT2, bT2⟩ := htau r₂ d₂ h₂ b₂ p₂
  obtain ⟨q, hqd⟩ : ∃ q, q = tau R (r₁ 0) - tau R (r₂ 0) := ⟨_, rfl⟩
  rw [← hqd] at hq
  have hq' : |q| < a := by linarith
  have HG : HasDerivAt (fun t => Gf a (tau R (r₁ t) - tau R (r₂ t)))
      (-q / (2 * a * (a - |q|)) * (T1 - T2)) 0 :=
    (hasDerivAt_Gf ha hq').comp_of_eq 0 (HT1.sub HT2) hqd
  refine ⟨-(T1 + T2) / (2 * a) + -q / (2 * a * (a - |q|)) * (T1 - T2), ?_, ?_⟩
  · have e : (fun t => Fpq a (tau R (r₁ t)) (tau R (r₂ t)))
        = fun t => -(tau R (r₁ t) + tau R (r₂ t)) / (2 * a)
          + Gf a (tau R (r₁ t) - tau R (r₂ t)) := funext fun t => Fpq_eq _ _ _
    rw [e]
    exact ((HT1.add HT2).neg.div_const (2 * a)).add HG
  · have i1 : |-(T1 + T2) / (2 * a)| ≤ 40 / a := by
      rw [abs_div, abs_neg, abs_of_pos (show 0 < 2 * a by linarith), div_le_iff₀ (by linarith)]
      have h2 : 40 / a * (2 * a) = 80 := by field_simp; ring
      linarith [abs_add_le T1 T2]
    have i2 : |-q / (2 * a * (a - |q|))| ≤ 1 / (2 * c) := by
      have h3 : 0 < a - |q| := by linarith
      have h4 : 0 < 2 * a * (a - |q|) := mul_pos (by linarith) h3
      rw [abs_div, abs_neg, abs_of_pos h4, div_le_div_iff₀ h4 (by linarith), one_mul]
      have := mul_le_mul hq'.le (show c ≤ a - |q| by linarith) hc.le ha.le
      linarith
    have i3 : |T1 - T2| ≤ 80 := le_trans (abs_sub _ _) (by linarith)
    calc _ ≤ |-(T1 + T2) / (2 * a)| + |-q / (2 * a * (a - |q|))| * |T1 - T2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 40 / a + 1 / (2 * c) * 80 :=
          add_le_add i1 (mul_le_mul i2 i3 (abs_nonneg _) (by positivity))
      _ = 40 / a + 40 / c := by ring

/-- The constant of the drift estimate. -/
def Adr (d : ℝ) : ℝ := 2 / d ^ 4 * 2 + 4 / d + 4 / d + 40 + 160 / d + 2 / d

/-- The derivative of `Φ / Φ(x)` along the line, in the coordinates `y = x - C_p`. -/
theorem line_deriv {Aτ : ℝ} (hAτ : ∀ R r s B : ℝ, 5 ≤ R → 0 ≤ r → 0 ≤ s → r ≤ B → s ≤ B →
      R ≤ B → |tau R r - tau R s| ≤ B - R + Aτ + Real.log (B / R))
    {e yp yq : E3} (he : ‖e‖ = 1) {a d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (ha1 : 1 ≤ a)
    (hR5 : 5 ≤ R0 a) (hR4 : 4 * R0 a < d * a / 2) (hlA : 1 / d ^ 3 + Aτ ≤ Real.log a)
    (hEda : 1 / d ^ 3 ≤ d * a / 2)
    (hlp : d * a / 2 ≤ inner ℝ yp e ∧ inner ℝ yp e ≤ a - d * a / 2)
    (hlq : d * a / 2 ≤ inner ℝ yq e ∧ inner ℝ yq e ≤ a - d * a / 2)
    (hpp : ‖yp - inner ℝ yp e • e‖ ≤ √a / d) (hpq : ‖yq - inner ℝ yq e • e‖ ≤ √a / d)
    (hsep : d * √a ≤ ‖yq - yp‖) :
    ∃ D, HasDerivAt (fun t : ℝ =>
        Real.exp (-(‖yp + t • (-e)‖ - ‖yp‖) - (‖yq - a • e + t • e‖ - ‖yq - a • e‖))
        * Real.exp (hex a ‖yp + t • (-e)‖ ‖yq - a • e + t • e‖ ‖yp - a • e + t • (-e)‖
          ‖yq + t • e‖
          (‖yq - yp + t • (2 : ℝ) • e‖ + inner ℝ (yq - yp + t • (2 : ℝ) • e) e))) D 0 ∧
      |D - 2 * Real.exp (hex a ‖yp‖ ‖yq - a • e‖ ‖yp - a • e‖ ‖yq‖
          (‖yq - yp‖ + inner ℝ (yq - yp) e))|
        ≤ Adr d / √a * Real.exp (hex a ‖yp‖ ‖yq - a • e‖ ‖yp - a • e‖ ‖yq‖
          (‖yq - yp‖ + inner ℝ (yq - yp) e)) := by
  have ha : 0 < a := by linarith
  have hpos : (0 : ℝ) < d * a / 2 := by positivity
  obtain ⟨gp1, gp2, gp3, gp4, gp5, gp6⟩ := one_geom he ha hd hlp.1 hlp.2 hpp
  obtain ⟨gq1, gq2, gq3, gq4, gq5, gq6⟩ := one_geom he ha hd hlq.1 hlq.2 hpq
  have nz : ∀ w : E3, d * a / 2 ≤ ‖w‖ → w ≠ 0 := by
    intro w hw h
    rw [h, norm_zero] at hw
    linarith
  have Hrp : HasDerivAt (fun t : ℝ => ‖yp + t • (-e)‖) (-inner ℝ yp e / ‖yp‖) 0 := by
    have := hasDerivAt_norm_line (nz _ gp1) (-e)
    rwa [inner_neg_right] at this
  have Hrq : HasDerivAt (fun t : ℝ => ‖yq - a • e + t • e‖)
      ((inner ℝ yq e - a) / ‖yq - a • e‖) 0 := by
    have := hasDerivAt_norm_line (nz _ gq2) e
    rwa [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one] at this
  have HRp : HasDerivAt (fun t : ℝ => ‖yp - a • e + t • (-e)‖)
      ((a - inner ℝ yp e) / ‖yp - a • e‖) 0 := by
    have := hasDerivAt_norm_line (nz _ gp2) (-e)
    rwa [inner_neg_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, neg_sub] at this
  have HRq : HasDerivAt (fun t : ℝ => ‖yq + t • e‖) (inner ℝ yq e / ‖yq‖) 0 :=
    hasDerivAt_norm_line (nz _ gq1) e
  have habs : ∀ w l : ℝ, 0 < w → |l| ≤ w → |l / w| ≤ 1 := by
    intro w l hw h
    rw [abs_div, abs_of_pos hw, div_le_one hw]
    exact h
  have brp : |-inner ℝ yp e / ‖yp‖| ≤ 1 :=
    habs _ _ (lt_of_lt_of_le hpos gp1) (by
      rw [abs_neg, abs_of_nonneg (le_trans hpos.le hlp.1)]; exact gp3)
  have brq : |(inner ℝ yq e - a) / ‖yq - a • e‖| ≤ 1 :=
    habs _ _ (lt_of_lt_of_le hpos gq2) (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hlq.2])]; exact gq5)
  have bRp : |(a - inner ℝ yp e) / ‖yp - a • e‖| ≤ 1 :=
    habs _ _ (lt_of_lt_of_le hpos gp2) (by
      rw [abs_of_nonneg (by linarith [hlp.2])]; exact gp5)
  have bRq : |inner ℝ yq e / ‖yq‖| ≤ 1 :=
    habs _ _ (lt_of_lt_of_le hpos gq1) (by
      rw [abs_of_nonneg (le_trans hpos.le hlq.1)]; exact gq3)
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hδpos : 0 < ‖yq - yp‖ := lt_of_lt_of_le (by positivity) hsep
  obtain ⟨Df, HDf, bDf⟩ := deriv_frep_term he (norm_pos_iff.1 hδpos) ha
  have h1p : ‖yp - a • e‖ ≤ 1 + (‖yp + (0 : ℝ) • (-e) - a • e‖ - ‖yp‖ + a) := by
    have : ‖yp‖ ≤ a := by linarith [hlp.2]
    simp only [zero_smul, add_zero]; linarith
  obtain ⟨D1, HD1, bD1⟩ := deriv_log_term (a := a) (L := d * a / 2)
    ((HRp.sub Hrp).add_const a)
    (le_trans (abs_sub _ _) (by linarith)) ha hpos (by
      have : ‖yp‖ ≤ a := by linarith [hlp.2]
      simp only [Pi.sub_apply, zero_smul, add_zero]; linarith)
  obtain ⟨D2, HD2, bD2⟩ := deriv_log_term (a := a) (L := d * a / 2)
    ((HRq.sub Hrq).add_const a)
    (le_trans (abs_sub _ _) (by linarith)) ha hpos (by
      have : ‖yq - a • e‖ ≤ a := by linarith [hlq.1]
      simp only [Pi.sub_apply, zero_smul, add_zero]; linarith)
  have hR0 : 0 < R0 a := by linarith
  have hq : |tau (R0 a) ‖yp + (0 : ℝ) • (-e)‖ - tau (R0 a) ‖yq - a • e + (0 : ℝ) • e‖|
      ≤ a - d * a / 4 := by
    simp only [zero_smul, add_zero]
    exact tau_gap hAτ ha1 hR5 hlA hEda (by linarith) (norm_nonneg _) (norm_nonneg _)
      (by linarith [hlp.2]) (by linarith [hlq.1]) (by linarith [hlp.1, hlp.2])
  obtain ⟨DF, HF, bF⟩ := deriv_F_term (c := d * a / 4) Hrp Hrq brp brq
    (by simpa using lt_of_lt_of_le hpos gp1) (by simpa using lt_of_lt_of_le hpos gq2)
    hR5 ha (by positivity) hq
  have Hh := ((HDf.sub HD1).sub HD2).add HF
  have HU := ((Hrp.sub_const ‖yp‖).neg.sub (Hrq.sub_const ‖yq - a • e‖))
  have Htot := HU.exp.mul Hh.exp
  refine ⟨_, Htot, ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, zero_smul, add_zero, sub_self, neg_zero,
    Real.exp_zero, one_mul]
  set G := -(-inner ℝ yp e / ‖yp‖) - (inner ℝ yq e - a) / ‖yq - a • e‖ with hG
  set W := Df - D1 - D2 + DF with hW
  have eh : Real.log (frep (‖yq - yp‖ + inner ℝ (yq - yp) e) / frep (2 * a))
      - Real.log ((1 + (‖yp - a • e‖ - ‖yp‖ + a)) / (1 + 2 * a))
      - Real.log ((1 + (‖yq‖ - ‖yq - a • e‖ + a)) / (1 + 2 * a))
      + Fpq a (tau (R0 a) ‖yp‖) (tau (R0 a) ‖yq - a • e‖)
      = hex a ‖yp‖ ‖yq - a • e‖ ‖yp - a • e‖ ‖yq‖ (‖yq - yp‖ + inner ℝ (yq - yp) e) := rfl
  rw [eh]
  have hE0 := Real.exp_pos (hex a ‖yp‖ ‖yq - a • e‖ ‖yp - a • e‖ ‖yq‖
    (‖yq - yp‖ + inner ℝ (yq - yp) e))
  have key : |G + W - 2| ≤ Adr d / √a := by
    have hsqa : √a ≤ a := by
      rw [Real.sqrt_le_left ha.le]
      nlinarith
    have hG1 : ∀ w l : ℝ, d * a / 2 ≤ w → l ≤ w → w - l ≤ 1 / d ^ 3 →
        |l / w - 1| ≤ 2 / d ^ 4 / a := by
      intro w l h1 h2 h3
      have hw : 0 < w := lt_of_lt_of_le hpos h1
      have h4 : l / w - 1 = -((w - l) / w) := by field_simp; ring
      rw [h4, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hw.le), div_le_iff₀ hw]
      have h5 : 2 / d ^ 4 / a * (d * a / 2) = 1 / d ^ 3 := by field_simp
      have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / d ^ 4 / a by positivity)
      linarith
    have g1 := hG1 ‖yp‖ _ gp1 gp3 gp4
    have g2 := hG1 ‖yq - a • e‖ _ gq2 gq5 gq6
    have gG : |G - 2| ≤ 2 / d ^ 4 * 2 / a := by
      have h1 : G - 2 = (inner ℝ yp e / ‖yp‖ - 1)
          + ((a - inner ℝ yq e) / ‖yq - a • e‖ - 1) := by
        rw [hG]; ring
      rw [h1]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add g1 g2) (le_of_eq (by ring)))
    have gf : |Df| ≤ 2 / d / √a := by
      refine bDf.trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsep
    have e4 : 2 / (d * a / 2) = 4 / d / a := by field_simp; ring
    have e5 : 40 / a + 40 / (d * a / 4) = (40 + 160 / d) / a := by field_simp; ring
    rw [e4] at bD1 bD2
    rw [e5] at bF
    have hrest : |G + W - 2| ≤ (2 / d ^ 4 * 2 + 4 / d + 4 / d + 40 + 160 / d) / a
        + 2 / d / √a := by
      have h1 : G + W - 2 = (G - 2) + Df - D1 - D2 + DF := by rw [hW]; ring
      rw [h1, abs_le]
      have i1 := abs_le.1 gG
      have i2 := abs_le.1 gf
      have i3 := abs_le.1 bD1
      have i4 := abs_le.1 bD2
      have i5 := abs_le.1 bF
      have h2 : (2 / d ^ 4 * 2 + 4 / d + 4 / d + 40 + 160 / d) / a
          = 2 / d ^ 4 * 2 / a + 4 / d / a + 4 / d / a + (40 + 160 / d) / a := by ring
      rw [h2]
      constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, i4.1, i4.2, i5.1, i5.2]
    refine hrest.trans ?_
    have h3 : (2 / d ^ 4 * 2 + 4 / d + 4 / d + 40 + 160 / d) / a
        ≤ (2 / d ^ 4 * 2 + 4 / d + 4 / d + 40 + 160 / d) / √a :=
      div_le_div_of_nonneg_left (by positivity) hsa hsqa
    refine (add_le_add h3 le_rfl).trans (le_of_eq ?_)
    rw [Adr]; ring
  have h9 : ∀ u w E : ℝ, u * E + E * w - 2 * E = E * (u + w - 2) := by intros; ring
  rw [h9, abs_mul, abs_of_pos hE0, mul_comm (Adr d / √a)]
  exact mul_le_mul_of_nonneg_left key hE0.le

/-- `D Φ` differs from `2 Φ` by `O(a^(-1/2)) Φ`. -/
theorem drift_main {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) : ∃ A : ℝ,
    ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C → ∀ p q, p ≠ q → ∀ x ∈ Mdel C a p q d,
      x ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) x ∧
      |inner ℝ (ax C a p q) (gradi q (Phi C a p q) x - gradi p (Phi C a p q) x)
        - 2 * Phi C a p q x| ≤ A / √a * Phi C a p q x := by
  obtain ⟨Aτ, hAτ⟩ := abs_tau_sub_le
  refine ⟨Adr d, ?_⟩
  filter_upwards [params d (max (2 / d ^ 3 + 2) (max (1 / d) (1 / d ^ 3 + Aτ)))
      hd, eventually_ge_atTop (1 : ℝ)] with a hpar ha1 C hC p q hpq x hx hsx
  obtain ⟨ha, hR5, hR4, hlA, hLA, hmm, -⟩ := hpar
  obtain ⟨he, hCq⟩ := ax_facts ha hC hpq
  obtain ⟨e, hedef⟩ : ∃ e, e = ax C a p q := ⟨_, rfl⟩
  rw [← hedef] at he hCq ⊢
  obtain ⟨hs, hmid1, hmid2, hpp, hpq', hdd, hthird⟩ := hx
  unfold mid at hmid1 hmid2
  unfold perp at hpp hpq' hdd
  unfold slab at hs
  rw [← hedef] at hmid1 hmid2 hpp hpq' hdd hs
  obtain ⟨yp, hyp⟩ : ∃ y, y = x p - C p := ⟨_, rfl⟩
  obtain ⟨yq, hyq⟩ : ∃ y, y = x q - C p := ⟨_, rfl⟩
  rw [← hyp, ← hyq] at hmid1 hmid2 hdd
  rw [← hyp] at hpp
  rw [← hyq] at hpq'
  have hs' : inner ℝ (x q - x p) e = inner ℝ yq e - inner ℝ yp e := by
    rw [← inner_sub_left, hyq, hyp, sub_sub_sub_cancel_right]
  have hsabs := abs_le.1 (hs' ▸ hs)
  have hd3 : (0 : ℝ) < 1 / d ^ 3 := by positivity
  have hda : 4 ≤ d * a := by
    have h1 : 1 / d ≤ a := by
      refine le_trans ?_ (Real.log_le_self ha.le)
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlA
    have h3 : 20 ≤ d * a / 2 := by linarith
    linarith
  have hlp : d * a / 2 ≤ inner ℝ yp e ∧ inner ℝ yp e ≤ a - d * a / 2 := by
    constructor <;> linarith [hsabs.1, hsabs.2]
  have hlq : d * a / 2 ≤ inner ℝ yq e ∧ inner ℝ yq e ≤ a - d * a / 2 := by
    constructor <;> linarith [hsabs.1, hsabs.2]
  obtain ⟨gp1, gp2, gp3, gp4, gp5, gp6⟩ := one_geom he ha hd hlp.1 hlp.2 hpp
  obtain ⟨gq1, gq2, gq3, gq4, gq5, gq6⟩ := one_geom he ha hd hlq.1 hlq.2 hpq'
  have hxpq : x p - C q = yp - a • e := by rw [hyp, hCq]; abel
  have hxqq : x q - C q = yq - a • e := by rw [hyq, hCq]; abel
  have hR2 : 2 * R0 a < d * a / 2 := by linarith
  have h2d : 2 / d ^ 3 = 1 / d ^ 3 + 1 / d ^ 3 := by ring
  have hE : 2 / d ^ 3 ≤ Lam a := by
    have := le_trans (le_max_left _ _) hLA
    linarith
  have hEda : 1 / d ^ 3 ≤ d * a / 2 := by
    have h4 : Lam a ≤ mm a := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have h5 : 0 ≤ Lam a := Real.rpow_nonneg ha.le _
    linarith [hmm]
  have hne : ∀ i, x i - C i ≠ 0 := by
    intro i h
    exact hsx (Or.inl ⟨i, i, sub_eq_zero.1 h⟩)
  have hU : ContDiffAt ℝ 2 (fun z : Pos n => Uprod C z) x := by
    unfold Uprod hyd
    refine contDiffAt_prod fun i _ => ?_
    refine ContDiffAt.div_const (ContDiffAt.exp (ContDiffAt.neg ?_)) _
    have h3 : ContDiffAt ℝ 2 (fun z : Pos n => z i) x := contDiffAt_pi.1 contDiffAt_id i
    have h2 : ContDiffAt ℝ 2 (fun z : Pos n => z i - C i) x := h3.sub contDiffAt_const
    exact h2.norm ℝ (hne i)
  have hh : ContDiffAt ℝ 2 (hfun C a p q) x := by
    have pos : (0 : ℝ) < d * a / 2 := by positivity
    have nz : ∀ w : E3, d * a / 2 ≤ ‖w‖ → w ≠ 0 := by
      intro w hw h
      rw [h, norm_zero] at hw
      linarith
    have hlA' : 1 / d ^ 3 + Aτ ≤ Real.log a :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlA
    have hxqp : x q - C p = yq := hyq.symm
    have hxpp : x p - C p = yp := hyp.symm
    refine hfun_smooth ha hR5 (by rw [← hedef]; exact he) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hxpp]; linarith
    · rw [hxqq]; linarith
    · rw [hxpq]; exact nz _ gp2
    · rw [hxqp]; exact nz _ gq1
    · have h1 : x q - x p = yq - yp := by rw [hyq, hyp, sub_sub_sub_cancel_right]
      rw [h1]
      intro h
      have h2 : yp = yq := (sub_eq_zero.1 h).symm
      rw [h2, sub_self, norm_zero] at hdd
      have : 0 < d * √a := mul_pos hd (Real.sqrt_pos.2 ha)
      linarith
    · rw [hxpq, hxpp]; linarith [hlp.2]
    · rw [hxqp, hxqq]; linarith [hlq.1]
    · rw [hxpp, hxqq]
      have h1 := tau_gap (d := d) (r := ‖yp‖) (s := ‖yq - a • e‖) hAτ ha1 hR5 hlA' hEda
        (by positivity) (norm_nonneg _) (norm_nonneg _) (by linarith [hlp.2])
        (by linarith [hlq.1]) (by linarith [hlp.1, hlp.2])
      linarith
  have hPhi : ContDiffAt ℝ 2 (Phi C a p q) x := hU.mul hh.exp
  refine ⟨hPhi, ?_⟩
  have hdiff : DifferentiableAt ℝ (Phi C a p q) x := hPhi.differentiableAt (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v : Pos n, v = Pi.single q e - Pi.single p e := ⟨_, rfl⟩
  have hD : inner ℝ e (gradi q (Phi C a p q) x - gradi p (Phi C a p q) x)
      = fderiv ℝ (Phi C a p q) x v := by
    rw [inner_sub_right, inner_gradi hdiff, inner_gradi hdiff, hv, map_sub]
  rw [hD]
  have hxp : ∀ t : ℝ, (x + t • v) p = x p + t • (-e) := by
    intro t
    simp [hv, Pi.single_eq_of_ne hpq, sub_eq_add_neg]
  have hxq : ∀ t : ℝ, (x + t • v) q = x q + t • e := by
    intro t
    simp [hv, Pi.single_eq_of_ne hpq.symm]
  have hxo : ∀ t : ℝ, ∀ i, i ≠ p → i ≠ q → (x + t • v) i = x i := by
    intro t i hip hiq
    simp [hv, hip, hiq]
  have hsep : d * √a ≤ ‖yq - yp‖ := by
    refine hdd.trans ?_
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = yq - yp := ⟨_, rfl⟩
    have h1 : (yp - inner ℝ yp e • e) - (yq - inner ℝ yq e • e)
        = -(δ - inner ℝ δ e • e) := by
      rw [hδ, inner_sub_left, sub_smul]; abel
    rw [← hδ, h1, norm_neg]
    have h2 : ‖δ - inner ℝ δ e • e‖ ^ 2 = ‖δ‖ ^ 2 - (inner ℝ δ e) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg δ, norm_nonneg (δ - inner ℝ δ e • e), sq_nonneg (inner ℝ δ e)]
  obtain ⟨D, HD, bD⟩ := line_deriv hAτ he hd hd' ha1 hR5 hR4
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlA) hEda hlp hlq
    hpp hpq' hsep
  have nz : ∀ w : E3, d * a / 2 ≤ ‖w‖ → w ≠ 0 := by
    intro w hw h
    rw [h, norm_zero] at hw
    have : 0 < d * a / 2 := by positivity
    linarith
  have hR0 : 0 < R0 a := by linarith
  have c1 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * R0 a < ‖yp + t • (-e)‖ := by
    have h1 : ContinuousAt (fun t : ℝ => ‖yp + t • (-e)‖) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
    exact h1.eventually (eventually_gt_nhds (by simpa using lt_of_lt_of_le hR2 gp1))
  have c2 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * R0 a < ‖yq - a • e + t • e‖ := by
    have h1 : ContinuousAt (fun t : ℝ => ‖yq - a • e + t • e‖) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
    exact h1.eventually (eventually_gt_nhds (by simpa using lt_of_lt_of_le hR2 gq2))
  have hev : (fun t : ℝ => Phi C a p q (x + t • v)) =ᶠ[𝓝 0] fun t : ℝ =>
      Uprod C x * (Real.exp (-(‖yp + t • (-e)‖ - ‖yp‖) - (‖yq - a • e + t • e‖ - ‖yq - a • e‖))
        * Real.exp (hex a ‖yp + t • (-e)‖ ‖yq - a • e + t • e‖ ‖yp - a • e + t • (-e)‖
          ‖yq + t • e‖
          (‖yq - yp + t • (2 : ℝ) • e‖ + inner ℝ (yq - yp + t • (2 : ℝ) • e) e))) := by
    filter_upwards [c1, c2] with t t1 t2
    have f1 : (x + t • v) p - C p = yp + t • (-e) := by
      rw [hxp, hyp, add_sub_right_comm]
    have f2 : (x + t • v) q - C q = yq - a • e + t • e := by
      rw [hxq, ← hxqq, add_sub_right_comm]
    have f3 : (x + t • v) p - C q = yp - a • e + t • (-e) := by
      rw [hxp, ← hxpq, add_sub_right_comm]
    have f4 : (x + t • v) q - C p = yq + t • e := by
      rw [hxq, hyq, add_sub_right_comm]
    have f5 : (x + t • v) q - (x + t • v) p = yq - yp + t • (2 : ℝ) • e := by
      rw [hxp, hxq, hyq, hyp, two_smul, smul_add, smul_neg]; abel
    rw [Phi, hfun_eq hR0 (by rw [f1]; exact t1.le) (by rw [f2]; exact t2.le),
      uprod_line hpq (hxo t), f1, f2, f3, f4, f5, ← hedef, ← hyp, hxqq, mul_assoc]
  have H0 := fderiv_apply_eq hdiff ((HD.const_mul (Uprod C x)).congr_of_eventuallyEq hev)
  have e0 : Phi C a p q x = Uprod C x * Real.exp (hex a ‖yp‖ ‖yq - a • e‖ ‖yp - a • e‖ ‖yq‖
      (‖yq - yp‖ + inner ℝ (yq - yp) e)) := by
    have := hev.eq_of_nhds
    simpa only [zero_smul, add_zero, sub_self, neg_zero, Real.exp_zero, one_mul] using this
  have hU0 : 0 ≤ Uprod C x := Finset.prod_nonneg fun i _ =>
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [H0, e0]
  have h9 : ∀ U D E : ℝ, U * D - 2 * (U * E) = U * (D - 2 * E) := by intros; ring
  rw [h9, abs_mul, abs_of_nonneg hU0, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bD hU0

end Results.Exchange.Integral

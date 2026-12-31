import Results.Exchange.MainResidual.Smooth

/-! First derivatives of `h` and of the corrector along lines of configurations. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

variable {n : ℕ}

/-- The derivative of a norm, away from zero. -/
theorem hasDerivAt_nrm {f : ℝ → E3} {f' : E3} {s : ℝ} (h : HasDerivAt f f' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) ⟪‖f s‖⁻¹ • f s, f'⟫_ℝ s := by
  have hN : ‖f s‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := h.norm_sq.sqrt (pow_ne_zero 2 hN)
  have e : (fun s => √(‖f s‖ ^ 2)) = fun s => ‖f s‖ :=
    funext fun t => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_deriv ?_
  rw [real_inner_smul_left]
  field_simp

/-- The derivative of `y ↦ |y - c|` along a line. -/
theorem hasDerivAt_dist {c y v : E3} (hy : y ≠ c) :
    HasDerivAt (fun s : ℝ => ‖y + s • v - c‖) ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ 0 := by
  have hl : HasDerivAt (fun s : ℝ => y + s • v - c) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).sub_const c
  have h0 : y + (0 : ℝ) • v - c = y - c := by rw [zero_smul, add_zero]
  have := hasDerivAt_nrm hl (by rw [h0]; exact sub_ne_zero.2 hy)
  rwa [h0] at this

/-- The derivative of the smoothed position. -/
def dstar (a : ℝ) (c y v : E3) : E3 :=
  sig (‖y - c‖ / R0 a - 1) • v
    + (sig1 (‖y - c‖ / R0 a - 1) * ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ / R0 a) • (y - c)

/-- The derivative of the smoothed radius. -/
def drad (a : ℝ) (c y v : E3) : ℝ :=
  sig1 (‖y - c‖ / R0 a - 1) * ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ / R0 a * ‖y - c‖
    + sig (‖y - c‖ / R0 a - 1) * ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ

/-- Derivatives of the smoothed position and radius along a line. -/
theorem hasDerivAt_star {a : ℝ} {c y v : E3} (hy : y ≠ c) :
    HasDerivAt (fun s : ℝ => star a c (y + s • v)) (dstar a c y v) 0 ∧
    HasDerivAt (fun s : ℝ => rad a c (y + s • v)) (drad a c y v) 0 := by
  have h0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  have hr := hasDerivAt_dist (v := v) hy
  have hβ : HasDerivAt (fun s : ℝ => sig (‖y + s • v - c‖ / R0 a - 1))
      (sig1 (‖y - c‖ / R0 a - 1) * (⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ / R0 a)) 0 := by
    have h1 := (hr.div_const (R0 a)).sub_const 1
    have h2 := HasDerivAt.comp (h₂ := sig) (h := fun s : ℝ => ‖y + s • v - c‖ / R0 a - 1) 0
      (hasDerivAt_sig _) h1
    rw [h0] at h2
    exact h2
  have hl : HasDerivAt (fun s : ℝ => y + s • v - c) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).sub_const c
  constructor
  · have := (hβ.smul hl).const_add c
    rw [h0] at this
    refine this.congr_deriv ?_
    unfold dstar
    rw [mul_div_assoc]
  · have := hβ.mul hr
    rw [h0] at this
    refine this.congr_deriv ?_
    unfold drad
    rw [mul_div_assoc]

/-- The unit vector `(y - c)/|y - c|`. -/
theorem norm_unit_le (w : E3) : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
  rcases eq_or_ne w 0 with h | h
  · simp [h]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- `|⟨u, v⟩| ≤ |v|` for `|u| ≤ 1`. -/
theorem inner_le_of_unit {u v : E3} (h : ‖u‖ ≤ 1) : |⟪u, v⟫_ℝ| ≤ ‖v‖ :=
  (abs_real_inner_le_norm u v).trans (mul_le_of_le_one_left (norm_nonneg _) h)

/-- `σ'(r/R₀ - 1) r/R₀` is bounded. -/
theorem sig1_mul_le {a r : ℝ} (hR : 0 < R0 a) (hr : 0 ≤ r) :
    |sig1 (r / R0 a - 1)| * r / R0 a ≤ 4 := by
  rcases le_or_gt (r / R0 a - 1) 1 with h | h
  · have h2 : r / R0 a ≤ 2 := by linarith
    have := (sig_bounds (r / R0 a - 1)).2.2.1
    rw [mul_div_assoc]
    exact (mul_le_mul this h2 (div_nonneg hr hR.le) zero_le_two).trans (by norm_num)
  · have : sig1 (r / R0 a - 1) = 0 := by
      have h' : ¬ r / R0 a - 1 ≤ 0 := by linarith
      simp [sig1, h', not_le.2 h]
    rw [this]; norm_num

/-- The two derivatives of the smoothing are at most `5|v|`. -/
theorem dstar_le {a : ℝ} (hR : 0 < R0 a) (c y v : E3) :
    ‖dstar a c y v‖ ≤ 5 * ‖v‖ ∧ |drad a c y v| ≤ 5 * ‖v‖ := by
  obtain ⟨b0, b1, _, _⟩ := sig_bounds (‖y - c‖ / R0 a - 1)
  have hn := inner_le_of_unit (v := v) (norm_unit_le (y - c))
  have hm := sig1_mul_le (r := ‖y - c‖) hR (norm_nonneg _)
  set β := sig (‖y - c‖ / R0 a - 1)
  set γ := sig1 (‖y - c‖ / R0 a - 1)
  set t := ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ
  have key : |γ * t / R0 a| * ‖y - c‖ ≤ 4 * ‖v‖ := by
    have e : |γ * t / R0 a| * ‖y - c‖ = (|γ| * ‖y - c‖ / R0 a) * |t| := by
      rw [abs_div, abs_mul, abs_of_pos hR]; ring
    rw [e]
    exact mul_le_mul hm hn (abs_nonneg _) (by norm_num)
  constructor
  · unfold dstar
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg b0, Real.norm_eq_abs]
    have := mul_le_of_le_one_left (norm_nonneg v) b1
    linarith
  · unfold drad
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul β, abs_norm, abs_of_nonneg b0]
    have : β * |t| ≤ 1 * ‖v‖ := mul_le_mul b1 hn (abs_nonneg _) zero_le_one
    linarith

/-- Beyond `2R₀` the derivative of the smoothing is the identity. -/
theorem dstar_far {a : ℝ} (hR : 0 < R0 a) {c y : E3} (h : 2 * R0 a ≤ ‖y - c‖) (v : E3) :
    dstar a c y v = v := by
  have h1 : 1 ≤ ‖y - c‖ / R0 a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith
  have h3 : ¬ ‖y - c‖ / R0 a - 1 ≤ 0 := by linarith
  have h2 : sig (‖y - c‖ / R0 a - 1) = 1 := by simp [sig, h3, h1]
  have h4 : sig1 (‖y - c‖ / R0 a - 1) = 0 := by
    unfold sig1
    rw [ite_eq_right h3]
    split_ifs with h5
    · rw [le_antisymm h5 h1]; norm_num
    · rfl
  unfold dstar
  rw [h2, h4]
  simp

/-- The derivative of `τ_i` along a line. -/
def dtau (R : ℝ) (c y v : E3) : ℝ := tau1 R ‖y - c‖ * ⟪‖y - c‖⁻¹ • (y - c), v⟫_ℝ

/-- `τ(|y - c|)` along a line. -/
theorem hasDerivAt_taur {R : ℝ} (hR : 5 ≤ R) {c y v : E3} (hy : y ≠ c) :
    HasDerivAt (fun s : ℝ => tau R ‖y + s • v - c‖) (dtau R c y v) 0 := by
  have h0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  have h := HasDerivAt.comp (h₂ := tau R) (h := fun s : ℝ => ‖y + s • v - c‖) 0
    (by rw [h0]; exact (tau_deriv hR (norm_pos_iff.2 (sub_ne_zero.2 hy))).1)
    (hasDerivAt_dist (v := v) hy)
  exact h

/-- `|dτ| ≤ 40 |v|`. -/
theorem dtau_le {R : ℝ} (hR : 5 ≤ R) {c y : E3} (hy : y ≠ c) (v : E3) :
    |dtau R c y v| ≤ 40 * ‖v‖ := by
  obtain ⟨t0, t1⟩ := tau1_bounds hR (norm_pos_iff.2 (sub_ne_zero.2 hy))
  have := (wR_bounds R ‖y - c‖).2.1
  unfold dtau
  rw [abs_mul, abs_of_nonneg t0]
  exact mul_le_mul (by linarith) (inner_le_of_unit (norm_unit_le _)) (abs_nonneg _) (by norm_num)

/-- The derivative of the attraction logarithm of one smoothed electron. -/
def dxi (a : ℝ) (c c' y v : E3) : ℝ :=
  (⟪‖star a c y - c'‖⁻¹ • (star a c y - c'), dstar a c y v⟫_ℝ - drad a c y v)
    / (1 + (‖star a c y - c'‖ - rad a c y + a))

/-- The attraction logarithm along a line. -/
theorem hasDerivAt_xi {a : ℝ} (ha : 0 < a) {c c' y v : E3} (hc : ‖c - c'‖ = a) (hy : y ≠ c)
    (hs : star a c y ≠ c') :
    HasDerivAt (fun s : ℝ => Real.log ((1 + (‖star a c (y + s • v) - c'‖
      - rad a c (y + s • v) + a)) / (1 + 2 * a))) (dxi a c c' y v) 0 := by
  have h0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  obtain ⟨d1, d2⟩ := hasDerivAt_star (a := a) (v := v) hy
  have h1 := hasDerivAt_nrm (d1.sub_const c') (by rw [h0]; exact sub_ne_zero.2 hs)
  rw [h0] at h1
  have h2 := (((h1.sub d2).add_const a).const_add 1).div_const (1 + 2 * a)
  have h2a : (0 : ℝ) < 1 + 2 * a := by positivity
  have hp : 0 < 1 + (‖star a c y - c'‖ - rad a c y + a) := by
    have := xiS_pos (y := y) hc
    linarith
  have h3 := h2.log (by simp only [Pi.sub_apply, h0]; exact (div_pos hp h2a).ne')
  simp only [Pi.sub_apply, h0] at h3
  refine h3.congr_deriv ?_
  unfold dxi
  have := h2a.ne'
  have := hp.ne'
  field_simp

/-- The derivative of `h` along the direction `V`. -/
def dh (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x V : Pos n) : ℝ :=
  let w := star a (C q) (x q) - star a (C p) (x p)
  let t₁ := tau (R0 a) ‖x p - C p‖
  let t₂ := tau (R0 a) ‖x q - C q‖
  L1 (‖w‖ + ⟪w, ax C a p q⟫_ℝ)
      * ⟪‖w‖⁻¹ • w + ax C a p q, dstar a (C q) (x q) (V q) - dstar a (C p) (x p) (V p)⟫_ℝ
    - dxi a (C p) (C q) (x p) (V p) - dxi a (C q) (C p) (x q) (V q)
    + k1 a t₂ t₁ * dtau (R0 a) (C p) (x p) (V p)
    + k1 a t₁ t₂ * dtau (R0 a) (C q) (x q) (V q)

/-- `F` along a curve. -/
theorem hasDerivAt_Fpq2 {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (h : |f 0 - g 0| < a) :
    HasDerivAt (fun s => Fpq a (f s) (g s))
      (k1 a (g 0) (f 0) * f' + k1 a (f 0) (g 0) * g') 0 := by
  have e : (fun s => Fpq a (f s) (g s))
      = fun s => -(f s + g s) / (2 * a) + Gq a (f s - g s) :=
    funext fun s => Fpq_eq a (g s) (f s)
  have h1 := ((hf.add hg).neg).div_const (2 * a)
  have h2 := HasDerivAt.comp (h₂ := Gq a) (h := fun s => f s - g s) 0
    (hasDerivAt_Gq ha h) (hf.sub hg)
  rw [e]
  refine (h1.add h2).congr_deriv ?_
  have odd : Gq1 a (g 0 - f 0) = -Gq1 a (f 0 - g 0) := by
    unfold Gq1
    rw [abs_sub_comm (g 0)]
    ring
  unfold k1
  rw [odd]
  ring

/-- The derivative of `h` along a line of configurations. -/
theorem hasDerivAt_hfun {a : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) {C : Fin n → E3} {p q : Fin n}
    (hc : ‖C p - C q‖ = a) {x : Pos n} (V : Pos n) (ne1 : x p ≠ C p) (ne2 : x q ≠ C q)
    (s12 : star a (C p) (x p) ≠ star a (C q) (x q)) (s1 : star a (C p) (x p) ≠ C q)
    (s2 : star a (C q) (x q) ≠ C p)
    (ht : |tau (R0 a) ‖x p - C p‖ - tau (R0 a) ‖x q - C q‖| < a) :
    HasDerivAt (fun s : ℝ => hfun C a p q (x + s • V)) (dh C a p q x V) 0 := by
  have hcqp : ‖C q - C p‖ = a := by rw [norm_sub_rev, hc]
  have he : ‖ax C a p q‖ = 1 := norm_axis ha hc
  have h0 : ∀ i, x i + (0 : ℝ) • V i = x i := fun i => by rw [zero_smul, add_zero]
  have e : (fun s : ℝ => hfun C a p q (x + s • V)) = fun s : ℝ =>
      Real.log (frep (‖star a (C q) (x q + s • V q) - star a (C p) (x p + s • V p)‖
          + ⟪star a (C q) (x q + s • V q) - star a (C p) (x p + s • V p), ax C a p q⟫_ℝ)
            / frep (2 * a))
      - Real.log ((1 + (‖star a (C p) (x p + s • V p) - C q‖
          - rad a (C p) (x p + s • V p) + a)) / (1 + 2 * a))
      - Real.log ((1 + (‖star a (C q) (x q + s • V q) - C p‖
          - rad a (C q) (x q + s • V q) + a)) / (1 + 2 * a))
      + Fpq a (tau (R0 a) ‖x p + s • V p - C p‖) (tau (R0 a) ‖x q + s • V q - C q‖) := by
    funext s
    rw [hfun_eq]
    rfl
  have dS := (hasDerivAt_star (a := a) (v := V q) ne2).1.sub
    (hasDerivAt_star (a := a) (v := V p) ne1).1
  have dN := hasDerivAt_nrm dS (by simpa only [Pi.sub_apply, h0] using sub_ne_zero.2 s12.symm)
  have dX := dN.add (dS.inner ℝ (hasDerivAt_const (0 : ℝ) (ax C a p q)))
  simp only [Pi.sub_apply, h0, inner_zero_right, zero_add] at dX
  have hX := X_nonneg he (star a (C q) (x q) - star a (C p) (x p))
  have hf2 : (0 : ℝ) < frep (2 * a) := frep_pos (by positivity)
  have hfX := frep_pos hX
  have dlog : HasDerivAt (fun t => Real.log (frep t / frep (2 * a)))
      (L1 (‖star a (C q) (x q) - star a (C p) (x p)‖
        + ⟪star a (C q) (x q) - star a (C p) (x p), ax C a p q⟫_ℝ))
      (‖star a (C q) (x q) - star a (C p) (x p)‖
        + ⟪star a (C q) (x q) - star a (C p) (x p), ax C a p q⟫_ℝ) := by
    refine (((hasDerivAt_frep _).div_const (frep (2 * a))).log
      (div_pos hfX hf2).ne').congr_deriv ?_
    unfold L1
    field_simp
  have d1 := HasDerivAt.comp_of_eq (h₂ := fun t => Real.log (frep t / frep (2 * a)))
    (x := (0 : ℝ)) dlog dX (by simp only [Pi.add_apply, Pi.sub_apply, h0])
  have d2 := hasDerivAt_xi (v := V p) ha hc ne1 s1
  have d3 := hasDerivAt_xi (v := V q) ha hcqp ne2 s2
  have d4 := hasDerivAt_Fpq2 ha (hasDerivAt_taur (v := V p) hR ne1)
    (hasDerivAt_taur (v := V q) hR ne2) (by simpa only [h0] using ht)
  simp only [h0] at d4
  rw [e]
  refine (((d1.sub d2).sub d3).add d4).congr_deriv ?_
  unfold dh
  simp only [inner_add_left]
  rw [real_inner_comm (ax C a p q)
    (dstar a (C q) (x q) (V q) - dstar a (C p) (x p) (V p))]
  ring

/-- The derivative of the corrector along the direction `V`. -/
def dK (C5 : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x V : Pos n) : ℝ :=
  kc1 C5 a (tau (R0 a) ‖x p - C p‖) * dtau (R0 a) (C p) (x p) (V p)
    + kc1 C5 a (tau (R0 a) ‖x q - C q‖) * dtau (R0 a) (C q) (x q) (V q)
    + -ks1 C5 a (slab C a p q (stars C a x))
        * ⟪dstar a (C q) (x q) (V q) - dstar a (C p) (x p) (V p), ax C a p q⟫_ℝ
    + A0 a * ∑ i, dtau (Rs a) (C i) (x i) (V i)

/-- The derivative of the corrector along a line of configurations. -/
theorem hasDerivAt_Kcor {a : ℝ} (ha : 0 < a) (hR : 5 ≤ R0 a) (hRs : 5 ≤ Rs a) (C5 : ℝ)
    {C : Fin n → E3} {p q : Fin n} {x : Pos n} (V : Pos n) (ne : ∀ i, x i ≠ C i)
    (t1 : 0 ≤ tau (R0 a) ‖x p - C p‖) (t2 : 0 ≤ tau (R0 a) ‖x q - C q‖) :
    HasDerivAt (fun s : ℝ => Kcor C5 C a p q (x + s • V)) (dK C5 C a p q x V) 0 := by
  have h0 : ∀ i, x i + (0 : ℝ) • V i = x i := fun i => by rw [zero_smul, add_zero]
  have hk : ∀ i, 0 ≤ tau (R0 a) ‖x i - C i‖ → HasDerivAt
      (fun s : ℝ => kc C5 a (tau (R0 a) ‖x i + s • V i - C i‖))
      (kc1 C5 a (tau (R0 a) ‖x i - C i‖) * dtau (R0 a) (C i) (x i) (V i)) 0 := by
    intro i hi
    exact HasDerivAt.comp_of_eq (h₂ := kc C5 a) (x := (0 : ℝ))
      (hasDerivAt_kc ha (by linarith) C5 (by linarith))
      (hasDerivAt_taur (v := V i) hR (ne i)) (by simp only [h0])
  have dS := (hasDerivAt_star (a := a) (v := V q) (ne q)).1.sub
    (hasDerivAt_star (a := a) (v := V p) (ne p)).1
  have dsl := dS.inner ℝ (hasDerivAt_const (0 : ℝ) (ax C a p q))
  simp only [Pi.sub_apply, h0, inner_zero_right, zero_add] at dsl
  have dI := HasDerivAt.comp_of_eq (h₂ := fun s => ∫ t in s..a, ks1 C5 a t) (x := (0 : ℝ))
    (hasDerivAt_Ks ha C5 (slab C a p q (stars C a x))) dsl
    (by simp only [Pi.sub_apply, h0]; rfl)
  have dsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_taur (v := V i) hRs (ne i)).const_mul (A0 a)
  refine (((hk p t1).add (hk q t2)).add dI |>.add dsum).congr_deriv ?_
  unfold dK
  rfl

end Results.Exchange.MR

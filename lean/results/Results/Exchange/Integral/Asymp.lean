import Results.Exchange.Integral.Drift
import Results.Exchange.Integral.Gauss

/-! The asymptotics of the two-electron integrand in the coordinates `(s, w, ν₁, ν₂)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N

namespace Results.Exchange.Integral

/-- The first axis. -/
def e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The first axis has length one. -/
theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- The product with the first axis is the first coordinate. -/
theorem inner_e0 (y : E3) : inner ℝ y e0 = y 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

/-- The product of the four hydrogen functions. -/
def hyd4 (a : ℝ) (u : Uc) : ℝ :=
  hyd (y1 a u) * hyd (y2 a u - a • e0) * hyd (y2 a u) * hyd (y1 a u - a • e0)

/-- `h` at the configuration. -/
def hA (a : ℝ) (u : Uc) : ℝ :=
  hex a ‖y1 a u‖ ‖y2 a u - a • e0‖ ‖y1 a u - a • e0‖ ‖y2 a u‖ (‖y2 a u - y1 a u‖ + u.1.1)

/-- `h` at the exchanged configuration. -/
def hB (a : ℝ) (u : Uc) : ℝ :=
  hex a ‖y2 a u‖ ‖y1 a u - a • e0‖ ‖y2 a u - a • e0‖ ‖y1 a u‖ (‖y2 a u - y1 a u‖ - u.1.1)

/-- The integrand in the new coordinates. -/
def pairK (ζ' : ℝ → ℝ) (a : ℝ) (u : Uc) : ℝ :=
  ζ' u.1.1 * hyd4 a u * Real.exp (hA a u) * Real.exp (hB a u)

/-- The domain, which does not depend on `a`. -/
def box (d : ℝ) : Set Uc :=
  {u | |u.1.1| ≤ 2 ∧ u.1.2 ∈ Set.Icc d (1 - d) ∧ ‖u.2.1‖ ≤ 1 / d ∧ ‖u.2.2‖ ≤ 1 / d ∧
    d ≤ ‖u.2.1 - u.2.2‖}

/-- The limit of the rescaled integrand. -/
def Llim (ζ' : ℝ → ℝ) (u : Uc) : ℝ := ζ' u.1.1 * (Real.pi ^ 2)⁻¹ * gl (u.1.2, u.2)

/-- The domain is compact. -/
theorem isCompact_box {d : ℝ} : IsCompact (box d) := by
  have c : IsCompact ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc d (1 - d)) ×ˢ
      (Metric.closedBall (0 : V2) (1 / d) ×ˢ Metric.closedBall (0 : V2) (1 / d))) :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have e : box d = ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc d (1 - d)) ×ˢ
      (Metric.closedBall (0 : V2) (1 / d) ×ˢ Metric.closedBall (0 : V2) (1 / d)))
      ∩ {u : Uc | d ≤ ‖u.2.1 - u.2.2‖} := by
    ext u
    simp only [box, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, mem_closedBall_zero_iff,
      Set.mem_Icc, abs_le]
    tauto
  rw [e]
  exact c.inter_right (isClosed_le continuous_const
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).norm)

/-! ### Geometry on the domain -/

/-- One of the four distances: `l` is its axial part. -/
def Near (a d l r : ℝ) : Prop := d * a / 2 ≤ l ∧ l ≤ a - d * a / 2 ∧ l ≤ r ∧ r ≤ l + 1 / d ^ 3

/-- The facts used for large `a`. -/
structure Good (a d : ℝ) (u : Uc) : Prop where
  rp : Near a d (a * u.1.2 - u.1.1 / 2) ‖y1 a u‖
  Rp : Near a d (a - (a * u.1.2 - u.1.1 / 2)) ‖y1 a u - a • e0‖
  Rq : Near a d (a * u.1.2 + u.1.1 / 2) ‖y2 a u‖
  rq : Near a d (a - (a * u.1.2 + u.1.1 / 2)) ‖y2 a u - a • e0‖

/-- The difference of the two positions. -/
theorem y_sub (a : ℝ) (u : Uc) : y2 a u - y1 a u = emb u.1.1 (√a • (u.2.2 - u.2.1)) := by
  rw [y2, y1, emb_sub, smul_sub]
  congr 1; ring

/-- The distance of the two positions. -/
theorem norm_y_sub {a : ℝ} (ha : 0 ≤ a) (u : Uc) :
    ‖y2 a u - y1 a u‖ = √(u.1.1 ^ 2 + a * ‖u.2.1 - u.2.2‖ ^ 2) := by
  rw [y_sub, norm_emb, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ha, norm_sub_rev]

/-- The distance to the origin of a point with scaled transverse part. -/
theorem norm_emb_axis (l : ℝ) (ν : V2) {a : ℝ} (ha : 0 ≤ a) :
    ‖emb l (√a • ν)‖ = √(l ^ 2 + a * ‖ν‖ ^ 2) := by
  rw [norm_emb, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha]

/-- Moving the origin along the axis. -/
theorem emb_sub_axis (l a : ℝ) (ρ : V2) : emb l ρ - a • e0 = emb (l - a) ρ := by
  rw [e0, smul_axis, emb_sub, sub_zero]

/-- The transverse part of `emb`. -/
theorem perp_emb (l : ℝ) (ρ : V2) : emb l ρ - inner ℝ (emb l ρ) e0 • e0 = emb 0 ρ := by
  rw [inner_e0, emb_fst, emb_sub_axis, sub_self]

/-- The distances to both nuclei for a point of the domain. -/
theorem good_of {d a l : ℝ} {ν : V2} (hd : 0 < d) (ha : 0 < a) (hl1 : d * a / 2 ≤ l)
    (hl2 : l ≤ a - d * a / 2) (hν : ‖ν‖ ≤ 1 / d) :
    Near a d l ‖emb l (√a • ν)‖ ∧ Near a d (a - l) ‖emb l (√a • ν) - a • e0‖ := by
  have h1 : inner ℝ (emb l (√a • ν)) e0 = l := by rw [inner_e0, emb_fst]
  have hp : ‖emb l (√a • ν) - inner ℝ (emb l (√a • ν)) e0 • e0‖ ≤ √a / d := by
    rw [perp_emb, norm_emb, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), zero_pow
      two_ne_zero, zero_add, Real.sqrt_sq (by positivity), div_eq_mul_one_div (√a)]
    exact mul_le_mul_of_nonneg_left hν (Real.sqrt_nonneg _)
  have h := one_geom norm_e0 ha hd (y := emb l (√a • ν)) (by rw [h1]; exact hl1)
    (by rw [h1]; exact hl2) hp
  rw [h1] at h
  obtain ⟨-, -, g3, g4, g5, g6⟩ := h
  exact ⟨⟨hl1, hl2, g3, by linarith⟩, ⟨by linarith, by linarith, g5, by linarith⟩⟩

/-- For large `a` the whole domain is good. -/
theorem eventually_good {d : ℝ} (hd : 0 < d) : ∀ᶠ a in atTop, ∀ u ∈ box d, Good a d u := by
  filter_upwards [params d (2 / d) hd] with a ha u hu
  obtain ⟨ha0, -, -, -, -, -, hA⟩ := ha
  obtain ⟨hs, ⟨hw1, hw2⟩, h1, h2, -⟩ := hu
  have hs' := abs_le.1 hs
  have hda : 2 ≤ d * a := by
    have := mul_le_mul_of_nonneg_left hA hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  have k1 := mul_le_mul_of_nonneg_left hw1 ha0.le
  have k2 := mul_le_mul_of_nonneg_left hw2 ha0.le
  have g1 := good_of (ν := u.2.1) (l := a * u.1.2 - u.1.1 / 2) hd ha0 (by linarith [hs'.2])
    (by linarith [hs'.1]) h1
  have g2 := good_of (ν := u.2.2) (l := a * u.1.2 + u.1.1 / 2) hd ha0 (by linarith [hs'.1])
    (by linarith [hs'.2]) h2
  exact ⟨g1.1, g1.2, g2.1, g2.2⟩

/-- The two differences of `τ` stay away from `a`. -/
theorem eventually_tau {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) : ∀ᶠ a in atTop,
    ∀ l m r s : ℝ, Near a d l r → Near a d m s →
      |tau (R0 a) r - tau (R0 a) s| ≤ a - d * a / 4 := by
  obtain ⟨Aτ, hAτ⟩ := abs_tau_sub_le
  filter_upwards [params d (max (1 / d ^ 3 + Aτ) (2 / d ^ 3)) hd, eventually_ge_atTop (1 : ℝ),
    Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < d / 4 by positivity)]
    with a hp ha1 hlog l m r s hr hs
  obtain ⟨ha, hR5, hR4, hlA, hLA, hmm, -⟩ := hp
  obtain ⟨r1, r2, r3, r4⟩ := hr
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have hlog' : Real.log a ≤ d / 4 * a := by
    rwa [Real.norm_of_nonneg (Real.log_nonneg ha1), id_eq, Real.norm_of_nonneg ha.le] at hlog
  have h3 : (0 : ℝ) ≤ 1 / d ^ 3 := by positivity
  have h4 : 0 ≤ d * a / 2 := by positivity
  have hR0 : 0 < R0 a := by linarith
  have hRB : R0 a ≤ a - d * a / 2 + 1 / d ^ 3 := by linarith
  have h1 := hAτ (R0 a) r s (a - d * a / 2 + 1 / d ^ 3) hR5 (by linarith) (by linarith)
    (by linarith) (by linarith) hRB
  have h2 : Real.log ((a - d * a / 2 + 1 / d ^ 3) / R0 a) ≤ Real.log a := by
    refine Real.log_le_log (div_pos (lt_of_lt_of_le hR0 hRB) hR0) ?_
    rw [div_le_iff₀ hR0]
    have h5 : a * 1 ≤ a * R0 a := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h6 : 1 / d ^ 3 ≤ d * a / 2 := by
      have h7 : 2 / d ^ 3 ≤ Lam a := le_trans (le_max_right _ _) hLA
      have h8 : Lam a ≤ mm a := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      have h9 : 2 / d ^ 3 = 2 * (1 / d ^ 3) := by ring
      linarith
    linarith
  have h5 : R0 a = 3 * Real.log a := rfl
  have h6 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have h7 : 1 / d ^ 3 + Aτ ≤ Real.log a := le_trans (le_max_left _ _) hlA
  linarith

/-! ### Limits -/

/-- `τ(r)/a` and `r/a` have the same limit. -/
theorem tendsto_tau {r : ℝ → ℝ} {c : ℝ} (hr : ∀ᶠ a in atTop, R0 a ≤ r a ∧ r a ≤ a)
    (h : Tendsto (fun a => r a / a) atTop (𝓝 c)) :
    Tendsto (fun a => tau (R0 a) (r a) / a) atTop (𝓝 c) := by
  obtain ⟨A, hA⟩ := tau_size
  have hlog : Tendsto (fun a : ℝ => Real.log a / a) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have herr : Tendsto (fun a : ℝ => A * a⁻¹ + 3 * (Real.log a / a) + 8 * a⁻¹
      + Real.log a / a) atTop (𝓝 0) := by
    have := (((hinv.const_mul A).add (hlog.const_mul 3)).add (hinv.const_mul 8)).add hlog
    simpa using this
  have hdiff : Tendsto (fun a => tau (R0 a) (r a) / a - r a / a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hr, params 1 1 one_pos] with a har hp
    obtain ⟨ha, hR5, -, hl1, -, -, ha1⟩ := hp
    obtain ⟨h1, h2⟩ := har
    have hR0 : 0 < R0 a := by linarith
    obtain ⟨-, k1, k2, -⟩ := hA (R0 a) (r a) hR5 (by linarith)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ r a - R0 a)] at k1 k2
    obtain ⟨c0', c1⟩ := cR_bounds hR5
    have hR : R0 a = 3 * Real.log a := rfl
    have hexp : Real.exp (-R0 a) * a ≤ 1 := by
      have e : Real.exp (-R0 a) = (a ^ 3)⁻¹ := by
        rw [hR, Real.exp_neg, show (3 : ℝ) * Real.log a = ((3 : ℕ) : ℝ) * Real.log a by norm_num,
          Real.exp_natCast_mul, Real.exp_log ha]
      rw [e, inv_mul_le_iff₀ (by positivity), mul_one]
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
    have hc : cR (R0 a) * (r a - R0 a) ≤ 8 := by
      calc cR (R0 a) * (r a - R0 a) ≤ 8 * Real.exp (-R0 a) * a :=
            mul_le_mul c1 (by linarith) (by linarith) (by positivity)
        _ ≤ 8 := by linarith
    have hm : Real.log (max 1 (r a / R0 a)) ≤ Real.log a := by
      refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ha1 ?_)
      rw [div_le_iff₀ hR0]
      have : a * 1 ≤ a * R0 a := mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith
    have hm0 : 0 ≤ Real.log (max 1 (r a / R0 a)) := Real.log_nonneg (le_max_left _ _)
    have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha1
    have key : |tau (R0 a) (r a) - r a| ≤ A + 3 * Real.log a + 8 + Real.log a := by
      have hcp : 0 ≤ cR (R0 a) * (r a - R0 a) := mul_nonneg c0'.le (by linarith)
      have hA0 : 0 ≤ A := by
        have := (hA 5 0 le_rfl le_rfl).2.2.1
        have h0 : tau 5 0 = 0 := by simp [tau]
        rw [h0] at this
        simpa using this
      rw [abs_le]
      constructor <;> linarith
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ha]
    have e : A * a⁻¹ + 3 * (Real.log a / a) + 8 * a⁻¹ + Real.log a / a
        = (A + 3 * Real.log a + 8 + Real.log a) / a := by ring
    rw [e]
    exact div_le_div_of_nonneg_right key ha.le
  have := hdiff.add h
  simpa using this

/-- A distance divided by `a`. -/
theorem tendsto_near {d : ℝ} {l r : ℝ → ℝ} {c : ℝ} (h : ∀ᶠ a in atTop, Near a d (l a) (r a))
    (hl : Tendsto (fun a => l a / a) atTop (𝓝 c)) :
    Tendsto (fun a => r a / a) atTop (𝓝 c) := by
  have h0 : Tendsto (fun a => r a / a - l a / a) atTop (𝓝 0) := by
    have herr : Tendsto (fun a : ℝ => 1 / d ^ 3 * a⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / d ^ 3)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [h, eventually_gt_atTop 0] with a ha ha0
    rw [← sub_div, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [ha.2.2.1]) ha0.le),
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [ha.2.2.2]) ha0.le
  have := h0.add hl
  simpa using this

/-- The transverse excess `r - l` tends to `|ν|²/(2c)`. -/
theorem tendsto_excess {d : ℝ} {l r : ℝ → ℝ} {c q : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ᶠ a in atTop, Near a d (l a) (r a) ∧ r a ^ 2 = l a ^ 2 + a * q)
    (hl : Tendsto (fun a => l a / a) atTop (𝓝 c)) :
    Tendsto (fun a => r a - l a) atTop (𝓝 (q / (2 * c))) := by
  have hr := tendsto_near (h.mono fun a ha => ha.1) hl
  have h1 := (tendsto_const_nhds (x := q)).div (hr.add hl) (by linarith : c + c ≠ 0)
  rw [two_mul]
  refine h1.congr' ?_
  filter_upwards [h, eventually_gt_atTop 0] with a ha ha0
  obtain ⟨⟨n1, -, n3, -⟩, e⟩ := ha
  have h2 : 0 < l a := lt_of_lt_of_le (by positivity) n1
  have h3 : 0 < r a + l a := by linarith
  have h4 : (r a - l a) * (r a + l a) = a * q := by linear_combination e
  rw [Pi.div_apply, ← add_div]
  field_simp
  linear_combination (-1 : ℝ) * h4

/-- `√a f(ξ) f(ξ') / f(2a)²` tends to `ρ/2`. -/
theorem tendsto_frep_pair {x y : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : Tendsto (fun a => x a / √a) atTop (𝓝 ρ))
    (hy : Tendsto (fun a => y a / √a) atTop (𝓝 ρ)) :
    Tendsto (fun a => √a * (frep (x a) / frep (2 * a)) * (frep (y a) / frep (2 * a))) atTop
      (𝓝 (ρ / 2)) := by
  have big : ∀ z : ℝ → ℝ, Tendsto (fun a => z a / √a) atTop (𝓝 ρ) → Tendsto z atTop atTop := by
    intro z hz
    refine (hz.pos_mul_atTop hρ Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 ha).ne'
  have hL : (2 : ℝ) / √Real.pi ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have f1 := tendsto_frep.comp (big x hx)
  have f2 := tendsto_frep.comp (big y hy)
  have f3 := tendsto_frep.comp (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
  have s1 := (Real.continuous_sqrt.tendsto _).comp hx
  have s2 := (Real.continuous_sqrt.tendsto _).comp hy
  have h := ((f1.mul f2).div (f3.mul f3) (mul_ne_zero hL hL)).mul
    ((s1.mul s2).div_const 2)
  have e : (2 / √Real.pi * (2 / √Real.pi) / (2 / √Real.pi * (2 / √Real.pi)))
      * (√ρ * √ρ / 2) = ρ / 2 := by
    rw [div_self (mul_ne_zero hL hL), one_mul, Real.mul_self_sqrt hρ.le]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (big x hx).eventually_gt_atTop 0,
    (big y hy).eventually_gt_atTop 0] with a ha hxa hya
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hxa
  have h3 := Real.sqrt_pos.2 hya
  have h4 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 * a by linarith)
  have h5 : frep (2 * a) ≠ 0 := (frep_pos (by linarith)).ne'
  have h6 : √(2 * a) * √(2 * a) = 2 * a := Real.mul_self_sqrt (by linarith)
  have h7 : √a * √a = a := Real.mul_self_sqrt ha.le
  simp only [Function.comp, id, Pi.div_apply]
  rw [Real.sqrt_div hxa.le, Real.sqrt_div hya.le]
  have h8 : √(√a) * √(√a) = √a := Real.mul_self_sqrt h1.le
  have h9 := Real.sqrt_pos.2 h1
  field_simp
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * a by linarith), Real.sq_sqrt h1.le]
  linear_combination (-(frep (x a) * frep (y a) * 2)) * h7

/-- `e^h` as a product. -/
theorem exp_hex {a rp rq Rp Rq ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 ≤ ξ) (h1 : 0 < 1 + (Rp - rp + a))
    (h2 : 0 < 1 + (Rq - rq + a)) :
    Real.exp (hex a rp rq Rp Rq ξ) = frep ξ / frep (2 * a)
      * ((1 + 2 * a) / (1 + (Rp - rp + a))) * ((1 + 2 * a) / (1 + (Rq - rq + a)))
      * Real.exp (Fpq a (tau (R0 a) rp) (tau (R0 a) rq)) := by
  have h3 : (0 : ℝ) < 1 + 2 * a := by linarith
  have h4 : 0 < frep ξ / frep (2 * a) := div_pos (frep_pos hξ) (frep_pos (by linarith))
  rw [hex, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log h4,
    Real.exp_log (div_pos h1 h3), Real.exp_log (div_pos h2 h3)]
  field_simp

/-- The four hydrogen functions as one exponential. -/
theorem hyd4_eq (a : ℝ) (u : Uc) : hyd4 a u = (Real.pi ^ 2)⁻¹ * Real.exp (-(‖y1 a u‖
    + ‖y2 a u - a • e0‖ + ‖y2 a u‖ + ‖y1 a u - a • e0‖)) := by
  have h : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h0 := Real.sqrt_pos.2 Real.pi_pos
  have e : (Real.pi ^ 2)⁻¹ = (√Real.pi)⁻¹ * (√Real.pi)⁻¹ * (√Real.pi)⁻¹ * (√Real.pi)⁻¹ := by
    rw [sq]
    conv_lhs => rw [← h]
    simp only [mul_inv, mul_assoc]
  simp only [hyd4, hyd, neg_add, Real.exp_add, e, div_eq_mul_inv]
  ring

end Results.Exchange.Integral

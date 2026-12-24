module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.B5
public import NextOrder.OneTheorem.Stub.F1
public import NextOrder.OneTheorem.Moser.Pointwise
public import NextOrder.OneTheorem.Results.CellTools

/-!
# The field `Z` with `div(fZ) = r` (Lemma 14, node N17_18)

Package F3; `notes/onetheorem/PROOF.md`, Section 9, (9.3).

`Z = f⁻¹a∇z`, where `div(a∇z) = r` (`exists_solution`).  The norm `|Z|₂` is estimated in
`weighted_bounds`.  At a point `x` the estimate `F3.C2_ball` on the ball `B(x,l(x))` gives

`|Z|/l + |DZ| ≤ C(G₀ + l^{1/2}G₁ + a^{1/2}f⁻¹l^{-1-d/2} I^{1/2})`,  `I = ∫ a|∇z|² ≤ A' NN(r)²`.

* `F3.weight_eq`: `a^{1/2}f⁻¹l^{-1-d/2} = c₀^{-1-d/2} M^{-e}` with `e = 1/d + 1/8 + δ(1+d/2)`;
* `F3.weight_le`: this is `≤ C h^{-7/8}`, because `M ≥ h^{δ+2d/(d+1)}/A` and
  `(2d/(d+1))(1/d+1/8) = (d+8)/(4(d+1)) ≤ 5/6`;
* `F3.ball_le_cell`: an integral over a small ball is at most the integral over the cell.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F3

/-! ## The power of `h` -/

/-- `a^{1/2}f⁻¹l^{-1-d/2} = c₀^{-1-d/2} M^{-e}`, `e = 1/d + 1/8 + δ(1+d/2)`. -/
theorem weight_eq (hd : 1 ≤ d) {f j : Pos d → ℝ} {x : Pos d} (hf : 0 < f x) (hj : 0 < j x)
    {c₀ : ℝ} (hc : 0 < c₀) (δ : ℝ) :
    √(aC d f j x) / f x * ((len c₀ δ f j x)⁻¹ * √((len c₀ δ f j x ^ d)⁻¹)) =
      c₀ ^ (-(1 + d / 2) : ℝ) * Mt f j x ^ (-(1 / d + 1 / 8 + δ * (1 + d / 2)) : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  have hMd : 0 < Mt f j x ^ δ := Real.rpow_pos_of_pos hM _
  have hl : 0 < len c₀ δ f j x := mul_pos (mul_pos hc hj) hMd
  have hf1 : 0 < f x ^ (2 - 2 / d : ℝ) := Real.rpow_pos_of_pos hf _
  have hM1 : 0 < Mt f j x ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hM _
  have ha : 0 < aC d f j x := mul_pos (mul_pos hf1 (pow_pos hj d)) hM1
  have hc1 : 0 < c₀ ^ (-(1 + d / 2) : ℝ) := Real.rpow_pos_of_pos hc _
  have hM2 : 0 < Mt f j x ^ (-(1 / d + 1 / 8 + δ * (1 + d / 2)) : ℝ) := Real.rpow_pos_of_pos hM _
  have hld : 0 < (len c₀ δ f j x ^ d)⁻¹ := inv_pos.2 (pow_pos hl d)
  have e1 : Real.log (Mt f j x) = d * Real.log (j x) + Real.log (f x) := by
    rw [Mt, Real.log_mul (pow_pos hj d).ne' hf.ne', Real.log_pow]
  have e2 : Real.log (len c₀ δ f j x) =
      Real.log c₀ + Real.log (j x) + δ * Real.log (Mt f j x) := by
    rw [len, Real.log_mul (mul_pos hc hj).ne' hMd.ne', Real.log_mul hc.ne' hj.ne',
      Real.log_rpow hM]
  have e3 : Real.log (aC d f j x) = (2 - 2 / d) * Real.log (f x) + d * Real.log (j x) +
      -(1 / 4) * Real.log (Mt f j x) := by
    rw [aC, Real.log_mul (mul_pos hf1 (pow_pos hj d)).ne' hM1.ne',
      Real.log_mul hf1.ne' (pow_pos hj d).ne', Real.log_rpow hf, Real.log_rpow hM, Real.log_pow]
  refine Real.log_injOn_pos (mem_Ioi.2 ?_) (mem_Ioi.2 (mul_pos hc1 hM2)) ?_
  · have := Real.sqrt_pos.2 ha
    have := Real.sqrt_pos.2 hld
    positivity
  rw [Real.log_mul (div_pos (Real.sqrt_pos.2 ha) hf).ne'
      (mul_pos (inv_pos.2 hl) (Real.sqrt_pos.2 hld)).ne',
    Real.log_div (Real.sqrt_pos.2 ha).ne' hf.ne',
    Real.log_mul (inv_pos.2 hl).ne' (Real.sqrt_pos.2 hld).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hld.le, Real.log_inv, Real.log_inv, Real.log_pow,
    Real.log_mul hc1.ne' hM2.ne', Real.log_rpow hc, Real.log_rpow hM, e3, e2, e1]
  field_simp
  ring

/-- The exponent: `(δ + 2d/(d+1))(1/d + 1/8 + δ(1+d/2)) ≤ 7/8` for small `δ`. -/
theorem exponent_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1 / (100 * (1 + d / 2))) :
    (δ + 2 * d / (d + 1)) * (1 / d + 1 / 8 + δ * (1 + d / 2) : ℝ) ≤ 7 / 8 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : δ * (1 + d / 2) ≤ 1 / 100 := by
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have h2 : δ ≤ 1 / 200 := by nlinarith
  have h3 : (2 * d / (d + 1) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : (2 * d / (d + 1) : ℝ) * (1 / d + 1 / 8) ≤ 5 / 6 := by
    have : (2 * d / (d + 1) : ℝ) * (1 / d + 1 / 8) = (d + 8) / (4 * (d + 1)) := by
      field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h5 : (1 / d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have h6 : (0 : ℝ) ≤ 2 * d / (d + 1) := by positivity
  have h7 : 0 ≤ δ * (1 + d / 2) := by positivity
  have h8 : (2 * d / (d + 1) : ℝ) * (δ * (1 + d / 2)) ≤ 2 * (1 / 100) := by gcongr
  have h9 : δ * (1 / d + 1 / 8 + δ * (1 + d / 2)) ≤ 1 / 200 * (1 / 2 + 1 / 8 + 1 / 100) := by
    gcongr
  rw [add_mul, mul_add (2 * d / (d + 1) : ℝ)]
  linarith

/-- **The power of `h` in (9.3)**: `a^{1/2}f⁻¹l^{-1-d/2} ≤ C h^{-7/8}`. -/
theorem weight_le (hd : 2 ≤ d) {ρ : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ} {f j : Pos d → ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / (100 * (1 + d / 2))) (hh : 0 < h) (hh1 : h ≤ 1)
    (T : TorusD ρ ε r₀ δ A h ℓ f j) {c₀ : ℝ} (hc : 0 < c₀) (x : Pos d) :
    √(aC d f j x) / f x * ((len c₀ δ f j x)⁻¹ * √((len c₀ δ f j x ^ d)⁻¹)) ≤
      c₀ ^ (-(1 + d / 2) : ℝ) * |A 0| ^ (1 / d + 1 / 8 + δ * (1 + d / 2) : ℝ) *
        h ^ (-(7 / 8) : ℝ) := by
  obtain ⟨hf, hj⟩ := T.pos x
  rw [weight_eq (by omega) hf hj hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc.le _)
  have hM : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  set e : ℝ := 1 / d + 1 / 8 + δ * (1 + d / 2) with he
  have he0 : 0 ≤ e := by positivity
  have h1 := T.lower x
  rw [M0, ← Real.rpow_add hh] at h1
  have h2 := exponent_le hd hδ hδ'
  rw [← he] at h2
  set κ : ℝ := δ + 2 * d / (d + 1) with hκ
  have h3 : 0 < h ^ κ := Real.rpow_pos_of_pos hh _
  have h4 : h ^ κ ≤ |A 0| * Mt f j x :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hM.le)
  have h5 : (h ^ κ) ^ e ≤ |A 0| ^ e * Mt f j x ^ e := by
    rw [← Real.mul_rpow (abs_nonneg _) hM.le]
    exact Real.rpow_le_rpow h3.le h4 he0
  have h6 : h ^ (7 / 8 : ℝ) ≤ (h ^ κ) ^ e := by
    rw [← Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 h2
  rw [Real.rpow_neg hM.le, Real.rpow_neg hh.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hh _), one_mul]
  exact h6.trans h5

/-! ## Balls and cells -/

/-- The integral over a ball of radius `l ≤ ℓ/2` is at most the integral over the cell. -/
theorem ball_le_cell {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 2 * l ≤ ℓ) {G : Pos d → ℝ} (hG : Continuous G)
    (h0 : ∀ x, 0 ≤ G x) (hp : Geom.Invariant G (.periodic ℓ)) (x : Pos d) :
    ∫ y in Metric.ball x l, G y ≤ ∫ y in tcell d ℓ, G y := by
  have hG' : Continuous fun u => G (u + x) := by fun_prop
  have hp' : Geom.Invariant (fun u => G (u + x)) (.periodic ℓ) := fun k u => by
    have h1 : u + latticeVec ℓ k + x = u + x + latticeVec ℓ k := by abel
    simp only [h1, hp k (u + x)]
  have h1 := (measurePreserving_add_right (volume : Measure (Pos d)) x).setIntegral_preimage_emb
    (measurableEmbedding_addRight x) G (Metric.ball x l)
  have h2 : (fun u => u + x) ⁻¹' Metric.ball x l = Metric.ball (0 : Pos d) l := by
    ext u; simp
  rw [← h1, h2, ← Op.Cell.setIntegral_translate (isTiling_statementCell (d := d) hℓ)
    (Loc.isBounded_geomCell ℓ) (fun a x => hp a x) hG x, integral_two_cells hℓ hG' hp']
  refine setIntegral_mono_set (intCell hG') (.of_forall fun u => h0 _)
    (Filter.Eventually.of_forall fun u hu i => ?_)
  have h3 : |u i| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u i
  rw [mem_ball_zero_iff] at hu
  rw [abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

/-! ## Slowly varying functions on `B(x,l(x))` -/

/-- The derivatives of a slowly varying function on a ball of radius `c₀ s(x)`, `c₀ ≤ 1`. -/
theorem sv_ball {s g : Pos d → ℝ} {C : ℕ → ℝ} (hg : SV s C g) {x y : Pos d} {c₀ : ℝ}
    (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hsx : 0 < s x) (hs : s x ≤ 2 * s y) (hgy : g y ≤ 2 * g x)
    (n : ℕ) : ‖iteratedFDeriv ℝ n g y‖ ≤ 2 ^ (n + 1) * |C n| * (c₀ * s x)⁻¹ ^ n * g x := by
  have hsy : 0 < s y := by linarith
  have h1 : (s y)⁻¹ ≤ 2 * (c₀ * s x)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hsy (by positivity)]
    nlinarith
  calc _ ≤ C n * (s y)⁻¹ ^ n * g y := hg.deriv n y
    _ ≤ |C n| * (2 * (c₀ * s x)⁻¹) ^ n * (2 * g x) := by
      have := (hg.pos y).le
      gcongr
      exact le_abs_self _
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- The energy on a ball where `a` changes at most by the factor `2`. -/
theorem energy_ball {ℓ l E : ℝ} (hℓ : 0 < ℓ) (hl : 2 * l ≤ ℓ) {a z : Pos d → ℝ}
    (ha : ContDiff ℝ ∞ a) (hz : ContDiff ℝ ∞ z) (ha0 : ∀ y, 0 < a y)
    (hap : Geom.Invariant a (.periodic ℓ)) (hzp : Geom.Invariant z (.periodic ℓ)) {x : Pos d}
    (h2 : ∀ y ∈ Metric.ball x l, a x ≤ 2 * a y)
    (hE : ∫ y in tcell d ℓ, a y * ‖gradient z y‖ ^ 2 ≤ E) :
    ∫ y in Metric.ball x l, ‖fderiv ℝ z y‖ ^ 2 ≤ 2 * (a x)⁻¹ * E := by
  have hgr : ContDiff ℝ ∞ (gradient z) := Dyn.contDiff_gradient hz
  have hgp : Geom.Invariant (gradient z) (.periodic ℓ) := fun k x =>
    Dyn.gradient_add_of_periodic (fun y => hzp k y) x
  have hax := ha0 x
  have c1 : Continuous fun y => a y * ‖gradient z y‖ ^ 2 :=
    ha.continuous.mul (hgr.continuous.norm.pow 2)
  have c2 : Continuous fun y => ‖fderiv ℝ z y‖ ^ 2 := ((hz.continuous_fderiv (by simp)).norm).pow 2
  have h3 := ball_le_cell hℓ hl c1 (fun y => mul_nonneg (ha0 y).le (sq_nonneg _))
    (fun k y => by simp only [hap k y, hgp k y]) x
  have i1 : ∀ {G : Pos d → ℝ}, Continuous G → IntegrableOn G (Metric.ball x l) := fun hc =>
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x l)).mono_set
      Metric.ball_subset_closedBall
  calc _ ≤ ∫ y in Metric.ball x l, 2 * (a x)⁻¹ * (a y * ‖gradient z y‖ ^ 2) := by
        refine setIntegral_mono_on (i1 c2) (i1 (c1.const_mul _)) measurableSet_ball fun y hy => ?_
        rw [Op.norm_gradient, ← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hax, one_mul]
        exact h2 y hy
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h3.trans hE) (by positivity)

/-- The powers of `l`, `a`, `f` in the last step of (9.3). -/
theorem assemble {a f₀ l A' N K Kw H G Y : ℝ} (ha : 0 < a) (hf : 0 < f₀) (hl : 0 < l)
    (hA' : 0 ≤ A') (hN : 0 ≤ N) (hK : 0 ≤ K) (hKw : 0 ≤ Kw) (hH : 0 < H) (hG : 0 ≤ G)
    (hw : √a / f₀ * (l⁻¹ * √((l ^ d)⁻¹)) ≤ Kw * H)
    (key : Y ≤ K * (l⁻¹ * √((l ^ d)⁻¹ * (2 * a⁻¹ * (A' * N ^ 2))) + f₀ / a * G)) :
    a / f₀ * Y ≤ K * (1 + √(2 * A') * Kw) * (G + H * N) := by
  have hq : 0 < a / f₀ := div_pos ha hf
  have h1 := Real.sqrt_pos.2 ha
  have hsq : √((l ^ d)⁻¹ * (2 * a⁻¹ * (A' * N ^ 2))) =
      √((l ^ d)⁻¹) * (√(2 * A') * N * (√a)⁻¹) := by
    rw [show (l ^ d)⁻¹ * (2 * a⁻¹ * (A' * N ^ 2)) = (l ^ d)⁻¹ * (2 * A' * N ^ 2 * a⁻¹) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hN, Real.sqrt_inv a]
  have h3 : a / f₀ * (f₀ / a) = 1 := by field_simp
  have h4 : a * (√a)⁻¹ = √a := by
    rw [← div_eq_mul_inv, div_eq_iff h1.ne', Real.mul_self_sqrt ha.le]
  have e1 : a / f₀ * (l⁻¹ * √((l ^ d)⁻¹ * (2 * a⁻¹ * (A' * N ^ 2))) + f₀ / a * G) =
      √a / f₀ * (l⁻¹ * √((l ^ d)⁻¹)) * (√(2 * A') * N) + G := by
    rw [hsq, mul_add, ← mul_assoc (a / f₀) (f₀ / a), h3, one_mul]
    congr 1
    calc _ = a * (√a)⁻¹ / f₀ * (l⁻¹ * √((l ^ d)⁻¹)) * (√(2 * A') * N) := by ring
      _ = _ := by rw [h4]
  have e2 : √a / f₀ * (l⁻¹ * √((l ^ d)⁻¹)) * (√(2 * A') * N) ≤ Kw * H * (√(2 * A') * N) :=
    mul_le_mul_of_nonneg_right hw (by positivity)
  have e3 : 0 ≤ √(2 * A') * Kw * G := by positivity
  have e4 : 0 ≤ H * N := by positivity
  calc a / f₀ * Y ≤ a / f₀ * (K * (l⁻¹ * √((l ^ d)⁻¹ * (2 * a⁻¹ * (A' * N ^ 2))) + f₀ / a * G)) :=
        mul_le_mul_of_nonneg_left key hq.le
    _ = K * (√a / f₀ * (l⁻¹ * √((l ^ d)⁻¹)) * (√(2 * A') * N) + G) := by
        rw [mul_left_comm, e1]
    _ ≤ K * ((1 + √(2 * A') * Kw) * (G + H * N)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

theorem per_aC {ℓ : ℝ} {f j : Pos d → ℝ} (hf : Geom.Invariant f (.periodic ℓ))
    (hj : Geom.Invariant j (.periodic ℓ)) : Geom.Invariant (aC d f j) (.periodic ℓ) := fun k x => by
  simp only [aC, Mt, hf k x, hj k x]

end F3

/-! ## The node -/

/-- **N17, N18 (Lemma 14).** -/
theorem n17_18 : N17_18 := by
  intro d hd ρ hρ ε r₀ hε hr₀
  obtain ⟨δ₁, hδ₁, W⟩ := weighted_bounds hd hρ hε hr₀
  obtain ⟨δ₂, hδ₂, S⟩ := TorusD.scales hd ρ ε r₀
  refine ⟨min (min δ₁ δ₂) (1 / (100 * (1 + d / 2))), by positivity, fun δ hδ hδ' A => ?_⟩
  rw [le_min_iff, le_min_iff] at hδ'
  obtain ⟨⟨hδ1, hδ2⟩, hδ3⟩ := hδ'
  obtain ⟨c₁, hc₁, W⟩ := W δ hδ hδ1 A
  obtain ⟨C₂, hC₂, S⟩ := S δ hδ hδ2 A
  obtain ⟨C, sv⟩ := TorusD.sv' (d := d) (by omega) ρ ε r₀ hδ A
  obtain ⟨c₃, hc₃, hb⟩ := SV.exists_ball (d := d) C C
  refine ⟨min (min c₁ c₃) (min 1 (1 / (2 * C₂ ^ 2))), by positivity, fun c₀ hc₀ hc₀' => ?_⟩
  rw [le_min_iff, le_min_iff, le_min_iff] at hc₀'
  obtain ⟨⟨hc1, hc3⟩, hc4, hc5⟩ := hc₀'
  obtain ⟨A', hA', W⟩ := W c₀ hc₀ hc1
  obtain ⟨K, hK, P⟩ := F3.C2_ball (d := d) (by omega) fun n => 2 ^ (n + 1) * |C n|
  set Kw : ℝ := c₀ ^ (-(1 + d / 2) : ℝ) * |A 0| ^ (1 / d + 1 / 8 + δ * (1 + d / 2) : ℝ) with hKw
  have hKw0 : 0 ≤ Kw := by positivity
  set C₁ : ℝ := 2 ^ (1 + 1) * |C 1| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set A₂ : ℝ := (1 + 2 * C₁) * (K * (1 + √(2 * A') * Kw))
  refine ⟨max A' A₂, ?_⟩
  filter_upwards [W, S c₀ hc₀, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h W S hh ℓ f j F T r hr hrp hr0
  obtain ⟨hh0, hh1⟩ := hh
  have hℓ : 0 < ℓ := zero_lt_one.trans_le T.side
  obtain ⟨sv1, sv2, -, -, -, sv6⟩ := sv h ℓ f j T.toTorusD
  have hap := F3.per_aC T.f_per T.j_per
  obtain ⟨z, hz, hzp, hzr⟩ := exists_solution (by omega) hℓ sv6.smooth sv6.pos hap hr hrp hr0
  obtain ⟨W1, W2⟩ := W ℓ f j F T r z hr hrp hz hzp hzr
  have hgr : ContDiff ℝ ∞ (gradient z) := Dyn.contDiff_gradient hz
  have hgp : Geom.Invariant (gradient z) (.periodic ℓ) := fun k x =>
    Dyn.gradient_add_of_periodic (fun y => hzp k y) x
  refine ⟨fun x => (aC d f j x / f x) • gradient z x,
    (sv6.smooth.div sv2.smooth fun x => (sv2.pos x).ne').smul hgr, fun k x => ?_, fun x => ?_,
    W2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _), ?_⟩
  · simp only [hap k x, T.f_per k x, hgp k x]
  · rw [← hzr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext y
    have h1 := (sv2.pos y).ne'
    rw [PiLp.smul_apply, Op.gradient_coord, smul_eq_mul]
    field_simp
  intro x G₀ G₁ N hN hG hH hNN
  set s : Pos d → ℝ := fun x => j x * Mt f j x ^ δ with hs
  set l := len c₀ δ f j x with hl
  have hls : l = c₀ * s x := by rw [hl, len, hs, mul_assoc]
  have hsx : 0 < s x := sv1.pos x
  have hl0 : 0 < l := by rw [hls]; positivity
  have hx0 : x ∈ Metric.ball x l := Metric.mem_ball_self hl0
  have hnear : ∀ y ∈ Metric.ball x l, ‖y - x‖ ≤ c₃ * s x := fun y hy => by
    rw [mem_ball_iff_norm, hls] at hy
    exact hy.le.trans (by gcongr)
  have hfx := sv2.pos x
  have hax := sv6.pos x
  have ha2 : ∀ n, ∀ y ∈ Metric.ball x l, ‖iteratedFDeriv ℝ n (aC d f j) y‖ ≤
      2 ^ (n + 1) * |C n| * l⁻¹ ^ n * aC d f j x := fun n y hy => by
    rw [hls]
    exact F3.sv_ball sv6 hc₀ hc4 hsx (hb s s sv1 sv1 x y (hnear y hy)).2
      (hb s _ sv1 sv6 x y (hnear y hy)).1 n
  have hf2 : ∀ y ∈ Metric.ball x l, ‖fderiv ℝ f y‖ ≤ C₁ * l⁻¹ * f x := fun y hy => by
    have h1 := F3.sv_ball sv2 hc₀ hc4 hsx (hb s s sv1 sv1 x y (hnear y hy)).2
      (hb s _ sv1 sv2 x y (hnear y hy)).1 1
    rwa [norm_iteratedFDeriv_one, ← hls, pow_one] at h1
  have ha3 : ‖fderiv ℝ (aC d f j) x‖ ≤ C₁ * l⁻¹ * aC d f j x := by
    have h1 := ha2 1 x hx0
    rwa [norm_iteratedFDeriv_one, pow_one] at h1
  -- the energy on the ball
  have hIN : ∫ y in tcell d ℓ, aC d f j y * ‖gradient z y‖ ^ 2 ≤ A' * N ^ 2 := by
    have h1 := W1.trans (mul_le_mul_right hNN _)
    rw [← ENNReal.ofReal_mul hA'] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hlℓ : 2 * l ≤ ℓ := by
    obtain ⟨-, s2, s3, -⟩ := S ℓ f j T.toTorusD x
    have h2 : c₀ * (2 * C₂ ^ 2) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hc5
    have h3 : C₂ * c₀ * j x ≤ C₂ * c₀ * (C₂ * ℓ) := by gcongr
    linarith [mul_le_mul_of_nonneg_right h2 hℓ.le]
  have hball := F3.energy_ball hℓ hlℓ sv6.smooth hz sv6.pos hap hzp
    (fun y hy => (hb s _ sv1 sv6 x y (hnear y hy)).2) hIN
  have key := P (aC d f j) f r z x l _ hl0 sv6.smooth sv2.smooth hr hz hax
    (fun y hy => (hb s _ sv1 sv6 x y (hnear y hy)).2) ha2
    (fun y hy => ⟨sv2.pos y, (hb s _ sv1 sv2 x y (hnear y hy)).1, hf2 y hy⟩)
    (fun y _ => hzr y) hball G₀ G₁ hG hH
  have hfield := F3.norm_field_le sv6.smooth sv2.smooth hz hC₁0 hl0 hax sv2.pos ha3 (hf2 x hx0)
  have hw := F3.weight_le hd hδ hδ3 hh0 hh1.le T.toTorusD hc₀ x
  rw [← hl, ← hKw] at hw
  have hG0 : 0 ≤ G₀ := by
    by_contra h0
    have h1 := (abs_nonneg _).trans (hG x hx0)
    linarith [mul_neg_of_neg_of_pos (not_le.1 h0) hfx]
  have hh2 : 0 < h ^ (-(7 / 8) : ℝ) := Real.rpow_pos_of_pos hh0 _
  have hG2 : 0 ≤ G₀ + √l * G₁ := by positivity
  have hend := F3.assemble hax hfx hl0 hA' hN hK hKw0 hh2 hG2 hw key
  rw [← Real.sqrt_eq_rpow]
  refine hfield.trans ((mul_le_mul_of_nonneg_left hend (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end NextOrder.OneTheorem.Upper

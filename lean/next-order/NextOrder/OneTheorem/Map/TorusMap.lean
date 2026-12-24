module

public import NextOrder.OneTheorem.Map.RayMapDeriv
public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.E2
public import NextOrder.OneTheorem.Stub.E6

/-!
# The map from `ℝ^d` to the torus: Lemma 1.5 (package E3, third part)

`n5_6 : N5_6`.  The map is `Fmap ρ h ℓ x = θ(x)x`, `ℓ = h^{-C₃}`.

* `exists_out`: for small `h` the facts `Out` hold (from the packages E1 and E2);
* `integral_unfold`: `∫_{ℝ^d} φ = ∫_cell ∑_a φ(x + ℓa)`;
* `norm_le_j`: `|y| ≤ C j(y)` for `f₁(y) > 0`; `torusD_mono`: all constants can be enlarged.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

namespace E3

variable {d : ℕ}

/-! ## The facts for small `h` -/

/-- `Ω = {M_ρ ≥ M₀}` is star-shaped as soon as it contains the ball `|x| < r₀`. -/
theorem star_Omega {ρ : Pos d → ℝ} {ε r₀ : ℝ} (hρ : ClassD ρ) (hε : 0 < ε) (hr : 1 ≤ r₀)
    (hdec : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {m : ℝ}
    (hb : ∀ x ∈ BR d r₀, m ≤ Mr ρ x) {x : Pos d} (hx : m ≤ Mr ρ x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : m ≤ Mr ρ (t • x) := by
  by_cases h1 : ‖t • x‖ < r₀
  · exact hb _ (mem_ball_zero_iff.2 h1)
  rw [not_lt] at h1
  have ht0 : 0 < t := ht.1.lt_of_ne fun h2 => by
    rw [← h2, zero_smul, norm_zero] at h1; linarith
  have h3 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht.2
  have h2 := Mr_ray hρ hε hr hdec h1 h3
  rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at h2
  have h4 : t⁻¹ ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by linarith)
  have h5 := E1.Mr_pos hρ (t • x)
  nlinarith

theorem exists_out (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε)
    (hr : 1 ≤ r₀) (hdec : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃ : ℝ, C₀ ≤ C₃ → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Out ρ h (h ^ (-C₃)) r₀ δ (δ / C₃) K := by
  obtain ⟨c1, c1p, H1⟩ := vpi_bounds hd hρ
  obtain ⟨c2, c2p, H2⟩ := f1_facts hd hρ
  obtain ⟨c3, c3p, H3⟩ := f1_bounds hd hρ
  refine ⟨max c1 (max c2 c3), by positivity, fun C₃ hC₃ δ hδ hδ1 => ?_⟩
  have hc1 : c1 ≤ C₃ := (le_max_left _ _).trans hC₃
  have hc2 : c2 ≤ C₃ := ((le_max_left _ _).trans (le_max_right _ _)).trans hC₃
  have hc3 : c3 ≤ C₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hC₃
  have hC₃0 : 0 < C₃ := c1p.trans_le hc1
  obtain ⟨c, C, c0, C0, H1⟩ := H1 C₃ hc1 δ hδ
  replace H2 := H2 C₃ hc2
  obtain ⟨B, B0, H3⟩ := H3 C₃ hc3 δ hδ
  obtain ⟨K₁, hK₁, R1⟩ := rho_dtail_le hρ hε hr hdec hδ hδ1
  obtain ⟨K₂, hK₂, R2⟩ := rho_tail_ge hd hρ hε hr hdec hδ
  set K : ℝ := 1 + c⁻¹ + C + B 0 + |B 1| + K₁ + K₂ with hK
  have hc0 : 0 < c⁻¹ := by positivity
  have hB1 := abs_nonneg (B 1)
  have l1 : 1 ≤ K := by linarith
  have l2 : c⁻¹ ≤ K := by linarith
  have l3 : C ≤ K := by linarith
  have l4 : B 0 ≤ K := by linarith
  have l5 : B 1 ≤ K := by linarith [le_abs_self (B 1)]
  have l6 : K₁ ≤ K := by linarith
  have l7 : K₂ ≤ K := by linarith
  refine ⟨K, ?_⟩
  have hM := M0_tendsto hd
  filter_upwards [H1, H2, H3, ball_in_Omega hd hρ r₀, self_mem_nhdsWithin,
    hM.eventually (ge_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)] with h V F G hball hh hM1 hh1
  have hh0 : 0 < h := hh
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  have hm : 0 < M0 d h := Real.rpow_pos_of_pos hh0 _
  have hℓ : 0 < h ^ (-C₃) := Real.rpow_pos_of_pos hh0 _
  set ℓ := h ^ (-C₃) with hℓd
  refine
    { hδ := hδ, hδ1 := hδ1.le, ha := by positivity, hr := hr, hK := by linarith, m0 := hm,
      m1 := hM1, hℓ := hℓ
      far := fun x hx => ?_
      inside := F5
      pair := ?_
      vlow := fun x hx => ?_
      vup := fun x hx => (V x hx).2.1.trans (by gcongr)
      vdiff := fun x hx => (V x hx).2.2.1.differentiableAt (by simp)
      vder := fun x hx => (V x hx).2.2.2.1.trans (by gcongr)
      vhom := fun x hx => (V x hx).2.2.2.2
      fder := fun x hx => ?_
      flow := fun x hx hz => ((G x hx).2.2 hz).trans ?_
      side := ?_
      rder := fun x hx => (R1 x hx).trans ?_
      rlow := fun x hx => (R2 x hx).trans ?_ }
  · by_contra h1
    exact absurd hx (not_lt.2 (hball x (mem_ball_zero_iff.2 (not_le.1 h1))))
  · exact
      { hd := hd
        dρ := dec_rho hρ
        df := dec_of_cube (F1.of_le (by simp)) F2 fun x hx => (F3 x).1 hx
        pos := hρ.pos
        nonneg := F2
        cube := F3
        ray := F6
        star := fun x hx t ht => star_Omega hρ hε hr hdec hball hx ht
        eq := F4
        near := mem_of_superset (Metric.ball_mem_nhds 0 (by linarith)) hball }
  · have h1 := (V x hx).1
    have h2 := (Real.rpow_pos_of_pos hm (1 + δ)).le
    have h3 : 0 ≤ vpi ρ h ℓ x := (by positivity : 0 ≤ c * M0 d h ^ (1 + δ)).trans h1
    calc M0 d h ^ (1 + δ) ≤ c⁻¹ * vpi ρ h ℓ x := by
          rw [← div_eq_inv_mul, le_div_iff₀ c0, mul_comm]; exact h1
      _ ≤ _ := by gcongr
  · have h1 := (G x hx).2.1 1
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans (by gcongr)
  · have := jb_pos x
    have := F2 x
    gcongr
  · have e1 : ℓ ^ (δ / C₃) = h ^ (-δ) := by
      rw [hℓd, ← Real.rpow_mul hh0.le]; congr 1; field_simp
    have e2 : M0 d h ^ (-δ) = h ^ (2 * d / (d + 1) * -δ : ℝ) := by
      rw [M0, ← Real.rpow_mul hh0.le]
    have h1 : h ^ (-δ) ≤ M0 d h ^ (-δ) := by
      rw [e2]
      refine Real.rpow_le_rpow_of_exponent_ge hh0 hh1 ?_
      have h2 : (1 : ℝ) ≤ 2 * d / (d + 1) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [one_le_div (by positivity)]; linarith
      nlinarith
    rw [e1]
    have := Real.rpow_pos_of_pos hm (-δ)
    nlinarith
  · have := Real.rpow_pos_of_pos (E1.Mr_pos hρ x) (1 - δ)
    gcongr
  · have : 0 ≤ tail ρ x 1 := tail_nonneg (fun x => (hρ.pos x).le) zero_le_one
    gcongr

/-! ## From `ℝ^d` to the cell -/

/-- `∫_{ℝ^d} φ = ∫_Q ∑_a φ(x + v a)` for continuous `φ` of compact support. -/
theorem integral_unfold {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : Loc.IsTiling v Q) (hQb : Bornology.IsBounded Q) {φ : Pos d → ℂ} (hφ : Continuous φ)
    {R : ℝ} (hR : ∀ x, φ x ≠ 0 → ‖x‖ ≤ R) :
    ∫ x, φ x = ∫ x in Q, ∑' a, φ (x + v a) := by
  have := hQ.countable
  obtain ⟨R', hR'⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hQb
  have hcs : HasCompactSupport φ := .intro (isCompact_closedBall 0 R) fun x hx => by
    by_contra h1
    exact hx (mem_closedBall_zero_iff.2 (hR x h1))
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hcs
  -- the tiles
  have hm : ∀ a, MeasurableSet ((fun x => x + v a) ⁻¹' Q) := fun a =>
    (measurable_add_const (v a)) hQ.measurableSet
  have hU : (⋃ a, (fun x => x + v a) ⁻¹' Q) = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha, -⟩ := hQ.existsUnique x
    exact mem_iUnion.2 ⟨a, ha⟩
  have hD : Pairwise (Function.onFun Disjoint fun a => (fun x => x + v a) ⁻¹' Q) :=
    fun a b hab => Set.disjoint_left.2 fun x hx hy => hab ((hQ.existsUnique x).unique hx hy)
  have h1 : ∫ x, φ x = ∑' a, ∫ x in Q, φ (x + v a) := by
    rw [← setIntegral_univ, ← hU, integral_iUnion hm hD (by rw [hU]; exact hi.integrableOn),
      ← (Equiv.neg A).tsum_eq]
    refine tsum_congr fun a => ?_
    have h2 := (measurePreserving_add_right (volume : Measure (Pos d))
      (-v a)).setIntegral_preimage_emb (measurableEmbedding_addRight (-v a))
        (fun x => φ (x + v a)) Q
    simp only [neg_add_cancel_right, Equiv.neg_apply, map_neg] at h2 ⊢
    exact h2
  -- only finitely many translates matter
  have hfin := hQ.finite (R + R')
  have h3 : ∀ x ∈ Q, ∀ a ∉ hfin.toFinset, φ (x + v a) = 0 := fun x hx a ha => by
    by_contra h4
    refine ha (hfin.mem_toFinset.2 ?_)
    have h5 := hR _ h4
    have h6 := mem_closedBall_zero_iff.1 (hR' hx)
    calc ‖v a‖ = ‖x + v a - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + v a‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h5 h6
  rw [h1, tsum_eq_sum fun a ha => setIntegral_eq_zero_of_forall_eq_zero fun x hx => h3 x hx a ha,
    ← integral_finsetSum]
  · exact setIntegral_congr_fun hQ.measurableSet fun x hx => (tsum_eq_sum (h3 x hx)).symm
  · intro a _
    exact (hi.comp_add_right (v a)).integrableOn

/-! ## The distance function at the image -/

theorem A0_pos {ρ f j : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ}
    (T : TorusD ρ ε r₀ δ A h ℓ f j) : 0 < A 0 := by
  have h1 : (0 : Pos d) ∈ centredCell d ℓ := fun i => by
    have := T.side
    simp only [PiLp.zero_apply]
    constructor <;> linarith
  exact pos_of_mul_pos_left ((jb_pos _).trans_le (T.j_comp 0 h1).1) (T.pos 0).2.le

/-- A point of the cube `|y_i| < 5ℓ/8` that is not in the centred cell has a representative there
with `|y'| ≥ 3ℓ/8`. -/
theorem exists_rep {ℓ : ℝ} (hℓ : 0 < ℓ) {y : Pos d} (hy : ∀ i, |y i| < 5 / 8 * ℓ)
    (hn : y ∉ centredCell d ℓ) :
    ∃ a : Fin d → ℤ, y + latticeVec ℓ a ∈ centredCell d ℓ ∧ 3 / 8 * ℓ ≤ ‖y + latticeVec ℓ a‖ := by
  obtain ⟨a, ha, -⟩ := (Loc.isTiling_latt (d := d) hℓ).existsUnique y
  have ha' : y + latticeVec ℓ a ∈ centredCell d ℓ := ha
  refine ⟨a, ha', ?_⟩
  have h1 : ∃ i, y i ∉ Ico (-ℓ / 2) (ℓ / 2) := by
    by_contra h2
    push Not at h2
    exact hn h2
  obtain ⟨i, hi⟩ := h1
  have h2 := ha' i
  have e : (y + latticeVec ℓ a) i = y i + ℓ * a i := by simp [latticeVec]
  have h3 : a i ≠ 0 := fun h4 => by
    rw [e, h4] at h2
    simp only [Int.cast_zero, mul_zero, add_zero] at h2
    exact hi h2
  have h4 : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs h3
  have h5 : 3 / 8 * ℓ ≤ |(y + latticeVec ℓ a) i| := by
    have h6 : ℓ * |(a i : ℝ)| ≤ |(y + latticeVec ℓ a) i| + |y i| := by
      calc ℓ * |(a i : ℝ)| = |(y + latticeVec ℓ a) i - y i| := by
            rw [e, add_sub_cancel_left, abs_mul, abs_of_pos hℓ]
        _ ≤ _ := abs_sub _ _
    nlinarith [hy i]
  exact h5.trans (by simpa using PiLp.norm_apply_le (y + latticeVec ℓ a) i)

theorem norm_le_j {ρ f j : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ}
    (T : TorusD ρ ε r₀ δ A h ℓ f j) {y : Pos d} (hy : ∀ i, |y i| < 5 / 8 * ℓ) :
    ‖y‖ ≤ A 0 * (1 + 8 / 3 * d) * j y := by
  have hℓ : 0 < ℓ := one_pos.trans_le T.side
  have hA := A0_pos T
  have hj := (T.pos y).2
  by_cases h1 : y ∈ centredCell d ℓ
  · calc ‖y‖ ≤ jb y := E1.norm_le_jb y
      _ ≤ A 0 * j y := (T.j_comp y h1).1
      _ = A 0 * 1 * j y := by ring
      _ ≤ _ := by gcongr; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · obtain ⟨a, h2, h3⟩ := exists_rep hℓ hy h1
    have h4 : ‖y‖ ≤ d * ℓ := by
      refine (norm_le_sum y).trans ((Finset.sum_le_card_nsmul _ _ ℓ fun i _ => ?_).trans (by simp))
      linarith [hy i]
    have h5 : ℓ ≤ 8 / 3 * (A 0 * j y) := by
      have h6 := (E1.norm_le_jb _).trans (T.j_comp _ h2).1
      rw [T.j_per a y] at h6
      linarith
    calc ‖y‖ ≤ d * (8 / 3 * (A 0 * j y)) := h4.trans (by gcongr)
      _ = A 0 * (8 / 3 * d) * j y := by ring
      _ ≤ _ := by gcongr; linarith

/-- The constants of `TorusD` can be enlarged. -/
theorem torusD_mono {ρ f j : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A A' : ℕ → ℝ}
    (T : TorusD ρ ε r₀ δ A h ℓ f j) (hh : 0 < h) (hh1 : h ≤ 1) (hA : ∀ n, A n ≤ A' n) :
    TorusD ρ ε r₀ δ A' h ℓ f j := by
  have hm : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have hMt : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
  exact
    { T with
      side_le := T.side_le.trans
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 (neg_le_neg (hA 0)))
      j_comp := fun x hx => ⟨(T.j_comp x hx).1.trans
          (mul_le_mul_of_nonneg_right (hA 0) (T.pos x).2.le),
        (T.j_comp x hx).2.trans (mul_le_mul_of_nonneg_right (hA 0) (jb_pos x).le)⟩
      j_deriv := fun n x => (T.j_deriv n x).trans (by
        have := (T.pos x).2
        gcongr
        exact hA n)
      lower := fun x => (T.lower x).trans (mul_le_mul_of_nonneg_right (hA 0) (hMt x).le)
      upper := fun x => (T.upper x).trans (hA 0)
      outside := fun x hx hx' => (T.outside x hx hx').trans
        (mul_le_mul_of_nonneg_right (hA 0) hm.le)
      deriv := fun n x => (T.deriv n x).trans (by
        have h1 := (T.pos x).2
        have h2 := (T.pos x).1
        have h3 := hMt x
        gcongr
        exact hA n)
      ray := fun x t hx ht hc => (T.ray x t hx ht hc).trans (by
        have := hMt x
        gcongr
        exact hA 0) }

/-- **The map**: Lemma 1.5 for one `h`. -/
theorem torus_of_out {ρ j : Pos d → ℝ} {ε r₀ δ δ' a K C h ℓ : ℝ} {A A' : ℕ → ℝ} (hρ : ClassD ρ)
    (T : TorusD ρ ε r₀ δ A h ℓ (ftor ρ h ℓ) j) (O : Out ρ h ℓ r₀ δ' a K) (hδ : 3 * δ' = δ)
    (hC : ∀ x, Mr ρ x < M0 d h →
      ‖x‖ * ‖fderiv ℝ (thF ρ h ℓ) x‖ ≤ C * Mr ρ x ^ (-3 * δ') * thF ρ h ℓ x)
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : ∀ n, A n ≤ A' n)
    (hA' : 2 * (1 + |C|) * (A 0 * (1 + 8 / 3 * d)) ≤ A' 0) :
    Torus ρ ε r₀ δ A' h ℓ (ftor ρ h ℓ) j (Fmap ρ h ℓ) := by
  have P := O.pair
  have hℓ := O.hℓ
  have hm := O.m0
  have hA0 := A0_pos T
  refine { torusD_mono T hh hh1 hA with
    F_in := fun x hx => P.map_of_mem hx
    map := fun G hG hGp => ?_
    F_diff := P.contDiff_map
    F_out := fun x hx => ?_
    F_deriv := fun x hx => ?_ }
  · -- the image of the measure
    obtain ⟨_, _, hf⟩ := P.df
    have h1 : ∫ x, G (Fmap ρ h ℓ x) * ρ x = ∫ y, G y * f1 ρ h ℓ y := P.integral_map G
    have h2 := hf.smooth.continuous
    have h3 := integral_unfold (Loc.isTiling_geomCell (d := d) hℓ) (Loc.isBounded_geomCell ℓ)
      (φ := fun y => G y * f1 ρ h ℓ y) (by fun_prop) (R := d * ℓ) fun x hx => by
        refine O.norm_le ((P.nonneg x).lt_of_ne' fun h4 => hx ?_)
        simp only [h4, Complex.ofReal_zero, mul_zero]
    rw [h1, h3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [ftor, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have h5 : G (x + Loc.latt ℓ b) = G x := hGp b x
    rw [h5]; rfl
  · -- the image of a point outside `Ω`
    have hy := O.image hx
    have hc := (P.cube _).1 (P.f_map_pos x)
    change Mt (ftor ρ h ℓ) j (thF ρ h ℓ x • x) ≤ _
    change ∀ i, |(thF ρ h ℓ x • x) i| < _ at hc
    set y := thF ρ h ℓ x • x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA 0) hm.le)
    by_cases h1 : y ∈ centredCell d ℓ
    · exact T.outside y h1 hy
    · obtain ⟨b, h2, h3⟩ := exists_rep hℓ hc h1
      have h4 : Mr ρ (y + latticeVec ℓ b) < M0 d h := by
        by_contra h5
        have h6 := T.inside (y + latticeVec ℓ b) (by linarith [not_lt.1 h5])
        linarith
      have h5 := T.outside _ h2 h4
      rw [Mt, T.j_per b y, T.f_per b y] at h5
      exact h5
  · have hx1 : 1 ≤ ‖x‖ := O.hr.trans (O.far x hx)
    have hθ : 0 < thF ρ h ℓ x := P.thG_pos x
    have hc := (P.cube _).1 (P.f_map_pos x)
    have hy := norm_le_j T (y := thF ρ h ℓ x • x) hc
    have hMx := E1.Mr_pos hρ x
    have hder : fderiv ℝ (Fmap ρ h ℓ) x = thF ρ h ℓ x • ContinuousLinearMap.id ℝ (Pos d) +
        (fderiv ℝ (thF ρ h ℓ) x).smulRight x := (P.hasFDerivAt_map x).fderiv
    have hj := (T.pos (Fmap ρ h ℓ x)).2
    have h1 := hC x hx
    rw [norm_smul, Real.norm_of_nonneg hθ.le] at hy
    change _ ≤ _ * j (Fmap ρ h ℓ x) at hy
    set θ := thF ρ h ℓ x
    set p := Mr ρ x ^ (-δ) with hp
    have hp1 : 1 ≤ p :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hMx (hx.le.trans O.m1) (by linarith [O.hδ])
    have e : -3 * δ' = -δ := by rw [← hδ]; ring
    rw [e, ← hp] at h1
    have h2 : ‖fderiv ℝ (Fmap ρ h ℓ) x‖ ≤ (1 + |C|) * p * θ := by
      rw [hder]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖θ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ p * θ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.le]
        calc θ * _ ≤ θ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
          _ ≤ p * θ := by nlinarith
      have h4 : ‖(fderiv ℝ (thF ρ h ℓ) x).smulRight x‖ ≤ |C| * p * θ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
        exact h1.trans (by gcongr; exact le_abs_self C)
      linarith
    have h3 : jb x ≤ 2 * ‖x‖ := by
      rw [jb, Real.sqrt_le_left (by positivity)]; nlinarith
    calc _ ≤ (1 + |C|) * p * θ * (2 * ‖x‖) := by gcongr; exact (jb_pos x).le
      _ = 2 * (1 + |C|) * p * (θ * ‖x‖) := by ring
      _ ≤ 2 * (1 + |C|) * p * (A 0 * (1 + 8 / 3 * d) * j (Fmap ρ h ℓ x)) := by gcongr
      _ = 2 * (1 + |C|) * (A 0 * (1 + 8 / 3 * d)) * p * j (Fmap ρ h ℓ x) := by ring
      _ ≤ _ := by gcongr

end E3

/-- **N5, N6 (Lemma 1).** -/
theorem n5_6 : N5_6 := by
  intro d hd ρ hρ
  obtain ⟨ε, r₀, hε, -, hr, hdec⟩ := hρ.decay
  refine ⟨ε, r₀, hε, hr, fun δ hδ hδ1 => ?_⟩
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c1, c1p, H1⟩ := E3.exists_out hd1 hρ hε hr hdec
  obtain ⟨c2, c2p, H2⟩ := exists_torusD hd hρ hε hr hdec
  set C₃ := max c1 c2
  obtain ⟨K, HK⟩ := H1 C₃ (le_max_left _ _) (δ / 3) (by positivity) (by linarith)
  obtain ⟨A, HA⟩ := H2 C₃ (le_max_right _ _) δ hδ hδ1
  obtain ⟨C, HC⟩ := E3.Out.deriv d (δ / 3) (δ / 3 / C₃) K
  set B : ℝ := 2 * (1 + |C|) * (A 0 * (1 + 8 / 3 * d))
  refine ⟨fun n => max (A n) B, ?_⟩
  filter_upwards [HK, HA, self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)]
    with h O ⟨j, T⟩ hh hh1
  exact ⟨h ^ (-C₃), ftor ρ h (h ^ (-C₃)), j, Fmap ρ h (h ^ (-C₃)),
    E3.torus_of_out hρ T O (by ring) (HC ρ h _ r₀ O) hh hh1 (fun n => le_max_left _ _)
      (le_max_right _ _)⟩

end NextOrder.OneTheorem.Upper

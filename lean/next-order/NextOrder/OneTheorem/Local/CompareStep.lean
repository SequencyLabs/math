module

public import NextOrder.OneTheorem.Local.CompareBand
public import NextOrder.Locality.StatementLink

/-!
# The smoothed step function; the kernels far from the diagonal (package B3, third part)

* `ker_near_gSm` (Lemma 4.2): the class with the only element `gSm κ`, in `near_of`.
* `far_small`: `Q(K'/k - c)pt_y` is `O(k^∞)` at the distance `1/32` from `y`, by `prop_pt_near`.
* `wker_far` (Lemma 4.4 on `ℝ^d`): if `|x-y| ≥ 1/16`, every point is at a distance `≥ 1/32` from
  `x` or from `y`.
* `far_sum`, `ker_far` (Lemma 4.4 on the torus).  Let `T = tker(·,y)`, with the coefficients `T_i =
  F(e_i/k) conj φ_i(y)`, and let `g ∈ L²(ℝ^d)` vanish outside the ball `b = B(y,1/16)`, with the
  coefficients `β_i = ⟨φ_i, g⟩`.  Then

      ∫_{cell, far} |T|² ≤ ∫_cell |T|² - ∫_b |T|² ≤ ∫_cell |T|² - 2 Re ∫_b conj(g) T + ∫_b |g|²
                        = ∑_i |T_i - β_i|²,

  and this is `O(k^∞)` for `g = 1_b F(K'/k)pt_y`.  So no function on `ℝ^d` has to be extended
  periodically.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

namespace B3

/-! ## 1. The smoothed step function -/

theorem adm_gSm (hκ : IsSmoother t₀ κ) : Adm d t₀ fun _ F => F = gSm κ where
  bdd := by
    obtain ⟨C, hC, H⟩ := Op.gSm_bdd hκ
    exact ⟨C, hC, fun k F hF s => by rw [hF]; exact H s⟩
  tail M := by
    obtain ⟨C, hC, H⟩ := Op.gSm_decay_pos hκ M
    refine ⟨C * 3 ^ M, by positivity, ?_⟩
    rintro k hk hk1 F rfl s hs
    have h1 : (1 + s) / (3 * k) ≤ 1 + s / k := by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      rw [div_le_div_iff₀ (by positivity) hk]
      nlinarith
    have h2 : (0 : ℝ) < (1 + s) / (3 * k) := by positivity
    calc |gSm κ (s / k)| ≤ C * ((1 + s / k) ^ M)⁻¹ := H _ (by positivity)
      _ ≤ C * (((1 + s) / (3 * k)) ^ M)⁻¹ := by gcongr
      _ = _ := by rw [div_pow, mul_pow, inv_div]; ring
  cmp := by
    obtain ⟨C, hC, H⟩ := cmp_gSm (E := L2 d) hκ
    exact ⟨C, hC, fun k F hF => by rw [hF]; exact H⟩

end B3

/-- **Lemma 4.2.**  The same for the smoothed step function `gSm κ`. -/
theorem ker_near_gSm (hF : LFrame B K v₀ t₀ m χ κ) (hd : 1 ≤ d) (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 →
      LocalAt B K v₀ q ℓ k z u u' e φ → ∀ x y, ‖x - z‖ ≤ 1 / 16 → ‖y - z‖ ≤ 1 / 16 →
        ‖tker k e φ (gSm κ) x y - wker k m u' χ (gSm κ) x y‖ ≤ A * k ^ n := by
  obtain ⟨A, hA, H⟩ := B3.near_of hF hd (B3.adm_gSm hF.frame.hk) q n
  exact ⟨A, hA, fun ℓ k z u u' e φ hk hk1 hL x y hx hy =>
    H ℓ k z u u' e φ _ hk hk1 hL rfl x y hx hy⟩

namespace B3

/-! ## 2. Sharp cut-off functions -/

/-- The points at a distance `≥ r` from `y`. -/
def away (r : ℝ) (y : Pos d) : Set (Pos d) := {x | r ≤ ‖x - y‖}

theorem measurableSet_away (r : ℝ) (y : Pos d) : MeasurableSet (away r y) :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

theorem cut_ae {Q : Set (Pos d)} (hQ : MeasurableSet Q) (f : L2 d) :
    ∀ᵐ x, cut Q f x = Q.indicator f x := by
  filter_upwards [Kinetic.mulFn_ae (Loc.memLp_cut hQ) f] with x hx
  rw [cut, hx]
  by_cases h : x ∈ Q <;> simp [h]

theorem norm_cut_sq {Q : Set (Pos d)} (hQ : MeasurableSet Q) (f : L2 d) :
    ‖cut Q f‖ ^ 2 = ∫ x in Q, ‖f x‖ ^ 2 := by
  rw [← (Kinetic.integral_norm_sq_lp _).2, ← integral_indicator hQ]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae hQ f] with x hx
  rw [hx]
  by_cases h : x ∈ Q <;> simp [h]

theorem norm_cut_mono {Q Q' : Set (Pos d)} (hQ : MeasurableSet Q) (hQ' : MeasurableSet Q')
    (h : Q ⊆ Q') (f : L2 d) : ‖cut Q f‖ ≤ ‖cut Q' f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_cut_sq hQ, norm_cut_sq hQ']
  exact setIntegral_mono_set (Kinetic.integral_norm_sq_lp f).1.integrableOn
    (.of_forall fun _ => by positivity) (.of_forall fun _ hx => h hx)

theorem norm_cut_le {Q : Set (Pos d)} (hQ : MeasurableSet Q) (f : L2 d) : ‖cut Q f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cut_ae hQ f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

/-- `ψ(t)` is `O(h^∞)` at the distance `1/32` from `y`: `prop_pt_near` for the norms. -/
theorem prop_small (hF : LFrame B K v₀ t₀ m χ κ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ (y : Pos d) (t : ℝ), |t| ≤ t₀ →
      ‖cut (away (1 / 32) y) (Ug h m U t (pt h y χ))‖ ≤ A * h ^ n := by
  obtain ⟨A, hA, H⟩ := prop_pt_near hF (2 * n)
  refine ⟨√A, by positivity, fun U hU h hh hh1 y t ht => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_cut_sq (measurableSet_away _ _), mul_pow, Real.sq_sqrt hA, ← pow_mul, mul_comm n 2]
  exact H U hU h hh hh1 t ht y

/-- `Q(H/h - c)pt_y` is `O(h^∞)` at the distance `1/32` from `y`, uniformly in `c`. -/
theorem far_small (hF : LFrame B K v₀ t₀ m χ κ) {Q : ℝ → ℝ} (hQ : Band Q)
    (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ (y : Pos d) (c : ℝ),
      ‖cut (away (1 / 32) y) (fcal (fun s => Q (s - c)) (hamh h m U) (pt h y χ))‖ ≤ A * h ^ n := by
  obtain ⟨A, hA, H⟩ := prop_small hF n
  obtain ⟨C, hC, H'⟩ := norm_comp_band (E := L2 d) hQ hs
  refine ⟨C * A, by positivity, fun U hU h hh hh1 y c => ?_⟩
  rw [mul_assoc]
  exact H' c (hamh h m U) (cut (away (1 / 32) y)) (Op.isSelfAdjoint_hamh h m U) _ _ (by positivity)
    fun t ht => H U hU h hh hh1 y t ht

end B3

/-! ## 3. Far from the diagonal on `ℝ^d` -/

/-- **Lemma 4.4 on `ℝ^d`.** -/
theorem wker_far (hF : LFrame B K v₀ t₀ m χ κ) {Q : ℝ → ℝ} (hQ : Band Q) (hR : Rapid Q)
    (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (E : ℝ) (U : Pos d → ℝ),
    IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x y, 1 / 16 ≤ ‖x - y‖ →
      ‖wker h m U χ (fun s => Q (s - E / h)) x y‖ ≤ A * h ^ n := by
  obtain ⟨A₁, hA₁, H₁⟩ := B3.prop_small hF (n + d)
  obtain ⟨A₂, hA₂, H₂⟩ := B3.far_small hF hQ hs (n + d)
  obtain ⟨A₃, hA₃, H₃⟩ := B3.norm_pt_le' χ
  obtain ⟨C, hC⟩ := hR 0
  simp only [pow_zero, one_mul] at hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨A₃ * A₂ + A₁ * (C * A₃), by positivity, fun E U hU h hh hh1 x y hxy => ?_⟩
  set G := fcal (fun s => Q (s - E / h)) (hamh h m U) (pt h y χ) with hG
  set Fy := B3.away (1 / 32) y with hFy
  set Fx := B3.away (1 / 32) x with hFx
  have mx : MeasurableSet Fx := B3.measurableSet_away _ _
  have my : MeasurableSet Fy := B3.measurableSet_away _ _
  have h1 : cut Fx (G - cut Fy G) = G - cut Fy G := by
    refine Lp.ext ?_
    filter_upwards [B3.cut_ae mx (G - cut Fy G), Lp.coeFn_sub G (cut Fy G), B3.cut_ae my G]
      with p h1 h2 h3
    rw [h1]
    by_cases hp : p ∈ Fx
    · rw [indicator_of_mem hp]
    · have hp' : p ∈ Fy := by
        simp only [hFx, hFy, B3.away, mem_ofPred_eq, not_le] at hp ⊢
        have : ‖x - y‖ ≤ ‖p - x‖ + ‖p - y‖ := by
          rw [norm_sub_rev p x]
          calc ‖x - y‖ = ‖(x - p) + (p - y)‖ := by rw [sub_add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
      rw [indicator_of_notMem hp, h2, Pi.sub_apply, h3, indicator_of_mem hp', sub_self]
  have h2 : wker h m U χ (fun s => Q (s - E / h)) x y =
      ⟪pt h x χ, cut Fy G⟫_ℂ + ⟪cut Fx (pt h x χ), G - cut Fy G⟫_ℂ := by
    have h0 : ⟪cut Fx (pt h x χ), G - cut Fy G⟫_ℂ = ⟪pt h x χ, cut Fx (G - cut Fy G)⟫_ℂ :=
      Loc.inner_cut_left _ _
    rw [h0, h1, ← inner_add_right, add_sub_cancel]
    rfl
  have h3 : ‖G‖ ≤ C * (A₃ * (h ^ d)⁻¹) :=
    (B3.norm_fcal_pt_le hC0 (fun s => hC _) _ _).trans (by gcongr; exact H₃ h hh hh1 y)
  have h4 : ‖G - cut Fy G‖ ≤ ‖G‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub G (cut Fy G), B3.cut_ae my G] with p h2 h3
    rw [h2, Pi.sub_apply, h3]
    by_cases hp : p ∈ Fy <;> simp [hp]
  have h5 : ‖cut Fx (pt h x χ)‖ ≤ A₁ * h ^ (n + d) := by
    have := H₁ U hU h hh hh1 x 0 (by simpa using hF.frame.ht₀.le)
    rwa [Op.Ug_zero] at this
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ A₃ * (h ^ d)⁻¹ * (A₂ * h ^ (n + d)) + A₁ * h ^ (n + d) * (C * (A₃ * (h ^ d)⁻¹)) := by
        refine add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_)
        · gcongr
          · exact H₃ h hh hh1 x
          · exact H₂ U hU h hh hh1 y (E / h)
        · gcongr
          exact h4.trans h3
    _ = _ := by rw [pow_add]; field_simp

/-! ## 4. Far from the diagonal on the torus -/

namespace B3

section Setting
variable {q : ℕ} {ℓ k : ℝ} {z : Pos d} {u u' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

theorem integrableOn_of_isBounded {F : Pos d → ℝ} {Q : Set (Pos d)} (hF : Continuous F)
    (hQ : Bornology.IsBounded Q) : IntegrableOn F Q :=
  (hF.continuousOn.integrableOn_compact hQ.isCompact_closure).mono_set subset_closure

/-- The points whose distance on the torus from `y` is at least `1/16`. -/
def awayT (ℓ : ℝ) (y : Pos d) : Set (Pos d) :=
  {x | ∀ a : Fin d → ℤ, 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖}

theorem measurableSet_awayT (ℓ : ℝ) (y : Pos d) : MeasurableSet (awayT ℓ y) := by
  have : awayT ℓ y = ⋂ a : Fin d → ℤ, {x | 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖} := by
    ext x; simp [awayT]
  rw [this]
  exact MeasurableSet.iInter fun a => (isClosed_le continuous_const (by fun_prop)).measurableSet

theorem latticeVec_add (ℓ : ℝ) (a b : Fin d → ℤ) :
    latticeVec ℓ (a + b) = latticeVec ℓ a + latticeVec ℓ b := (latt (d := d) ℓ).map_add a b

theorem mem_awayT_add (ℓ : ℝ) (y x : Pos d) (b : Fin d → ℤ) :
    x + latticeVec ℓ b ∈ awayT ℓ y ↔ x ∈ awayT ℓ y := by
  have h1 : ∀ a : Fin d → ℤ, x + latticeVec ℓ b - y - latticeVec ℓ (a + b) =
      x - y - latticeVec ℓ a := fun a => by rw [latticeVec_add]; abel
  constructor
  · intro h a
    have := h (a + b)
    rwa [h1] at this
  · intro h a
    have := h (a - b)
    rwa [← h1, sub_add_cancel] at this

theorem not_mem_awayT {ℓ : ℝ} {y x : Pos d} (h : ‖x - y‖ < 1 / 16) : x ∉ awayT ℓ y := fun h1 => by
  have h2 := h1 0
  have h3 : latticeVec ℓ (0 : Fin d → ℤ) = 0 := (latt (d := d) ℓ).map_zero
  rw [h3, sub_zero] at h2
  linarith

theorem tker_per (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (F : ℝ → ℝ) (y : Pos d) (a : Fin d → ℤ)
    (x : Pos d) : tker k e φ F (x + latticeVec ℓ a) y = tker k e φ F x y := by
  have : ∀ i, φ i (x + latticeVec ℓ a) = φ i x := fun i => hL.eig.per i a x
  simp only [tker, this]

/-- The integral over the far part of the cell and the integral over the ball `B(y,1/16)`. -/
theorem far_add_ball_le (hL : LocalAt B K v₀ q ℓ k z u u' e φ) {T : Pos d → ℂ} (hT : Continuous T)
    (hp : Geom.Invariant T (.periodic ℓ)) (y : Pos d) :
    (∫ x in tcell d ℓ ∩ awayT ℓ y, ‖T x‖ ^ 2) + ∫ x in Metric.ball y (1 / 16), ‖T x‖ ^ 2 ≤
      ∫ x in tcell d ℓ, ‖T x‖ ^ 2 := by
  have hc : Continuous fun x => ‖T x‖ ^ 2 := by fun_prop
  have hi : IntegrableOn (fun x => ‖T x‖ ^ 2) (tcell d ℓ) :=
    integrableOn_of_isBounded hc (Loc.isBounded_geomCell ℓ)
  have hm := measurableSet_awayT (d := d) ℓ y
  have h1 := integral_inter_add_sdiff hm hi
  have hib : IntegrableOn (fun x => ‖T x‖ ^ 2) (Metric.ball y (1 / 16)) :=
    integrableOn_of_isBounded hc Metric.isBounded_ball
  have hid : IntegrableOn (fun x => ‖T x‖ ^ 2) (tcell d ℓ \ awayT ℓ y) := hi.mono_set sdiff_subset
  have h2 : ∫ x in Metric.ball y (1 / 16), ‖T x‖ ^ 2 ≤ ∫ x in tcell d ℓ \ awayT ℓ y, ‖T x‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      hib.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ => by positivity) hid.aestronglyMeasurable]
    refine ENNReal.toReal_mono hid.lintegral_lt_top.ne ?_
    set g : Pos d → ℝ≥0∞ := (awayT ℓ y)ᶜ.indicator fun x => ENNReal.ofReal (‖T x‖ ^ 2) with hg
    have hgm : Measurable g := (ENNReal.measurable_ofReal.comp hc.measurable).indicator hm.compl
    have hgp : Geom.Invariant g (.periodic ℓ) := fun a x => by
      have e1 : T (x + latticeVec ℓ a) = T x := hp a x
      by_cases hx : x ∈ awayT ℓ y
      · have hx' := (mem_awayT_add ℓ y x a).2 hx
        simp [hg, hx, hx']
      · have hx' : x + latticeVec ℓ a ∉ awayT ℓ y := fun h => hx ((mem_awayT_add ℓ y x a).1 h)
        simp [hg, hx, hx', e1]
    calc ∫⁻ x in Metric.ball y (1 / 16), ENNReal.ofReal (‖T x‖ ^ 2)
        = ∫⁻ x in Metric.ball y (1 / 16), g x := by
          refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
          rw [Metric.mem_ball, dist_eq_norm] at hx
          simp [hg, not_mem_awayT hx]
      _ ≤ ∫⁻ x in tcell d ℓ, g x :=
          lintegral_ball_le (side_pos hL) hgm hgp y (by linarith [hL.side])
      _ = _ := by
          rw [hg, setLIntegral_indicator hm.compl, inter_comm, ← sdiff_eq]
  linarith

/-- **The far part of a kernel in terms of coefficients.** -/
theorem far_sum (hL : LocalAt B K v₀ q ℓ k z u u' e φ) (hd : 1 ≤ d) (hk : 0 < k) {F : ℝ → ℝ}
    (ha : ∀ N : ℕ, ∃ C, ∀ i, (1 + |e i|) ^ N * |F (e i / k)| ≤ C) {y : Pos d} {g : L2 d}
    (hg : ∀ᵐ x, x ∉ Metric.ball y (1 / 16) → cutz z g x = 0) {R : ℝ}
    (hR : ∀ S : Finset ℕ, ∑ i ∈ S, ‖(F (e i / k) : ℂ) * conj (φ i y) - cof hL g i‖ ^ 2 ≤ R) :
    ∫ x in tcell d ℓ ∩ awayT ℓ y, ‖tker k e φ F x y‖ ^ 2 ≤ R := by
  obtain ⟨t1, t2, -, t4⟩ := hL.eig.tker_facts hd (side_pos hL) hk hL.smooth hL.per ha
  set T : Pos d → ℂ := fun x => tker k e φ F x y with hT
  have hTc : Continuous T := t2.comp (continuous_id.prodMk continuous_const)
  have hTp : Geom.Invariant T (.periodic ℓ) := fun a x => tker_per hL F y a x
  set b := Metric.ball y (1 / 16 : ℝ) with hb
  set c : ℕ → ℂ := fun i => (F (e i / k) : ℂ) * conj (φ i y) with hc
  set β : ℕ → ℂ := cof hL g with hβ
  set g' := cutz z g with hg'
  -- summability
  have s1 : Summable fun i => |F (e i / k)| := by
    obtain ⟨C, hC⟩ := ha (d + 1)
    have h1 := (hL.eig.summable_weight hd (side_pos hL) hk hL.smooth hL.per).mul_left C
    refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) h1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hC i
  have s2 : Summable fun i => ‖c i‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (s1.add (t1 y y))
    simp only [hc, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_nonneg (F (e i / k))
    have h2 := norm_nonneg (φ i y)
    nlinarith [mul_nonneg h1 (sq_nonneg (‖φ i y‖ - 1)), mul_nonneg h1 (sq_nonneg (‖φ i y‖))]
  have s3 : HasSum (fun i => ‖c i‖ ^ 2) (∫ x in tcell d ℓ, ‖T x‖ ^ 2) := by
    have h1 : (fun i => ‖c i‖ ^ 2) = fun i => F (e i / k) ^ 2 * ‖φ i y‖ ^ 2 := by
      funext i
      simp only [hc, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have h2 : Summable fun i => ‖c i‖ ^ 2 := by
      have h3 := s2.tendsto_cofinite_zero.eventually_lt_const one_pos
      refine s2.of_norm_bounded_eventually ?_
      filter_upwards [h3] with i hi
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (c i)]
    rw [hT, t4 y, ← h1]
    exact h2.hasSum
  have s4 : HasSum (fun i => ‖β i‖ ^ 2) (‖g'‖ ^ 2) := hasSum_cof_sq hL g
  -- the scalar product on the ball
  have g1 : Integrable (fun x => ‖g' x‖ ^ 2) := (Kinetic.integral_norm_sq_lp g').1
  have p1 : ∀ i, IntegrableOn (fun x => ‖φ i x‖ ^ 2) b := fun i =>
    integrableOn_of_isBounded ((cont hL i).norm.pow 2) Metric.isBounded_ball
  have bnd : ∀ f : Pos d → ℂ, Continuous f → MemLp f 2 (volume.restrict b) := fun f hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      (integrableOn_of_isBounded (hf.norm.pow 2) Metric.isBounded_ball)
  have p2 : ∀ f : Pos d → ℂ, Continuous f → IntegrableOn (fun x => conj (g' x) * f x) b :=
    fun f hf => ((Lp.memLp g').restrict b).star.integrable_mul (bnd f hf)
  have p3 : ∀ i, ∫ x in b, conj (g' x) * φ i x = conj (β i) := fun i => by
    rw [hβ, cof, inner_wv_eq, ← integral_conj, ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (s := b) (μ := volume)]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_mul, conj_conj]
      ring
    · filter_upwards [hg] with x hx h1
      rw [hx h1]; simp
  have s5 : HasSum (fun i => c i * conj (β i)) (∫ x in b, conj (g' x) * T x) := by
    have h1 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict b)
      (F := fun i x => c i * (conj (g' x) * φ i x)) (fun i => (p2 _ (cont hL i)).const_mul _) (by
        refine .of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (s2.mul_right (‖g'‖ ^ 2 + 1))
        simp only [norm_mul, RCLike.norm_conj]
        rw [integral_const_mul]
        gcongr
        have h2 := hL.eig.ball_le (side_pos hL) i y (r := 1 / 16) (by linarith [hL.side])
        have h3 : ∫ x in b, ‖g' x‖ ^ 2 ≤ ‖g'‖ ^ 2 := by
          rw [← (Kinetic.integral_norm_sq_lp g').2]
          exact setIntegral_le_integral g1 (.of_forall fun _ => by positivity)
        have h4 : ∫ x in b, ‖g' x‖ * ‖φ i x‖ ≤ ∫ x in b, (‖g' x‖ ^ 2 + ‖φ i x‖ ^ 2) := by
          refine integral_mono (by simpa using (p2 _ (cont hL i)).norm)
            (g1.integrableOn.add (p1 i)) fun x => ?_
          dsimp only
          nlinarith [sq_nonneg (‖g' x‖ - ‖φ i x‖), norm_nonneg (g' x), norm_nonneg (φ i x),
            mul_nonneg (norm_nonneg (g' x)) (norm_nonneg (φ i x))]
        rw [integral_add g1.integrableOn (p1 i)] at h4
        linarith)
    simp only [integral_const_mul, p3] at h1
    convert h1 using 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hT, tker]
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [hc]
    ring
  -- the square
  have sq : ∀ v w : ℂ, ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (v * conj w).re + ‖w‖ ^ 2 := fun v w => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have s6 : HasSum (fun i => ‖c i - β i‖ ^ 2) ((∫ x in tcell d ℓ, ‖T x‖ ^ 2) -
      2 * (∫ x in b, conj (g' x) * T x).re + ‖g'‖ ^ 2) := by
    refine ((s3.sub ((Complex.hasSum_re s5).mul_left 2)).add s4).congr_fun fun i => ?_
    rw [sq]
  have h1 := far_add_ball_le hL hTc hTp y
  have h2 : 2 * (∫ x in b, conj (g' x) * T x).re - ‖g'‖ ^ 2 ≤ ∫ x in b, ‖T x‖ ^ 2 := by
    have e1 : ∫ x in b, ‖g' x‖ ^ 2 ≤ ‖g'‖ ^ 2 := by
      rw [← (Kinetic.integral_norm_sq_lp g').2]
      exact setIntegral_le_integral g1 (.of_forall fun _ => by positivity)
    have e2 : (∫ x in b, conj (g' x) * T x).re = ∫ x in b, (conj (g' x) * T x).re :=
      (integral_re (p2 T hTc)).symm
    have i1 : IntegrableOn (fun x => 2 * (conj (g' x) * T x).re) b := (p2 T hTc).re.const_mul 2
    have e3 : ∫ x in b, (2 * (conj (g' x) * T x).re - ‖g' x‖ ^ 2) ≤ ∫ x in b, ‖T x‖ ^ 2 := by
      refine integral_mono (i1.sub g1.integrableOn)
        (integrableOn_of_isBounded (hTc.norm.pow 2) Metric.isBounded_ball) fun x => ?_
      have := sq (T x) (g' x)
      rw [mul_comm (T x)] at this
      dsimp only
      nlinarith [sq_nonneg ‖T x - g' x‖]
    rw [integral_sub i1 g1.integrableOn, integral_const_mul, ← e2] at e3
    linarith
  have h3 := hasSum_le_of_sum_le s6 hR
  linarith

end Setting

/-- `Q((e_i-E)/k)` decreases faster than every power of the eigenvalue. -/
theorem rapid_shift {Q : ℝ → ℝ} (hR : Rapid Q) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (E : ℝ)
    (e : ℕ → ℝ) (N : ℕ) : ∃ C, ∀ i, (1 + |e i|) ^ N * |Q (e i / k - E / k)| ≤ C := by
  obtain ⟨C, hC⟩ := hR N
  refine ⟨(1 + |E|) ^ N * C, fun i => ?_⟩
  set s := e i / k - E / k with hs
  have h1 : e i = k * s + E := by rw [hs]; field_simp; ring
  have h2 : 1 + |e i| ≤ (1 + |E|) * (1 + |s|) := by
    have h3 : |e i| ≤ |s| + |E| := by
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_pos hk]
      exact mul_le_of_le_one_left (abs_nonneg _) hk1
    nlinarith [mul_nonneg (abs_nonneg E) (abs_nonneg s)]
  calc (1 + |e i|) ^ N * |Q s| ≤ ((1 + |E|) * (1 + |s|)) ^ N * |Q s| := by gcongr
    _ = (1 + |E|) ^ N * ((1 + |s|) ^ N * |Q s|) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hC s

theorem norm_add₃_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr; exact norm_add₃_le
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

end B3

/-- **Lemma 4.4 on the torus.** At points whose distance on the torus from `y` is `≥ 1/16` the
kernel is `O(k^∞)`, in `L²`. -/
theorem ker_far (hF : LFrame B K v₀ t₀ m χ κ) (hd : 1 ≤ d) {Q : ℝ → ℝ} (hQ : Band Q)
    (hR : Rapid Q) (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (q n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ E : ℝ, E ≤ 1 / 4 → ∀ (ℓ k : ℝ) (z : Pos d) (u u' : Pos d → ℝ) (e : ℕ → ℝ)
      (φ : ℕ → Pos d → ℂ), 0 < k → k ≤ 1 → LocalAt B K v₀ q ℓ k z u u' e φ →
      ∀ y, ‖y - z‖ ≤ 1 / 16 →
        ∫ x in tcell d ℓ ∩ {x | ∀ a : Fin d → ℤ, 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖},
          ‖tker k e φ (fun s => Q (s - E / k)) x y‖ ^ 2 ≤ A * k ^ n := by
  have hP := B3.adm_band (d := d) hQ hR hs
  set D := (q + 1) * d + q * d with hD
  obtain ⟨A₁, hA₁, H₁⟩ := B3.smooth_diff_le hF hP q (n + D)
  obtain ⟨A₂, hA₂, H₂⟩ := B3.weight_le (B := B) (K := K) (v₀ := v₀) hd q
  obtain ⟨A₄, hA₄, H₄⟩ := B3.err_le hF n
  obtain ⟨A₆, hA₆, H₆⟩ := B3.far_small hF hQ hs n
  obtain ⟨C₁, hC₁, h₁⟩ := hP.cmp
  refine ⟨3 * (A₁ ^ 2 * A₂ + (C₁ * A₄) ^ 2 + A₆ ^ 2), by positivity,
    fun E hE ℓ k z u u' e φ hk hk1 hL y hy => ?_⟩
  set F : ℝ → ℝ := fun s => Q (s - E / k) with hFd
  have hPF : ∃ E : ℝ, E ≤ 1 / 4 ∧ F = fun s => Q (s - E / k) := ⟨E, hE, rfl⟩
  obtain ⟨hws, hwt⟩ := H₂ ℓ k z u u' e φ hk hk1 hL
  set w : ℕ → ℝ := fun i => ((1 + |e i|) ^ (d + 1))⁻¹ with hw
  set G := fcal F (hamh k m u') (pt k y χ) with hG
  set G' := cut (B3.away (1 / 16) y) G with hG'
  have hm : MeasurableSet (B3.away (1 / 16) y) := B3.measurableSet_away _ _
  have hkn : k ^ n ≤ 1 := pow_le_one₀ hk.le hk1
  have hkn0 : 0 ≤ k ^ n := by positivity
  have hg : ∀ᵐ x, x ∉ Metric.ball y (1 / 16) → B3.cutz z (G - G') x = 0 := by
    filter_upwards [B3.cutz_ae z (G - G'), Lp.coeFn_sub G G', B3.cut_ae hm G] with x h1 h2 h3 h4
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at h4
    rw [h1, h2, Pi.sub_apply, h3, indicator_of_mem (by exact h4), sub_self, mul_zero]
  refine B3.far_sum hL hd hk (F := F) (B3.rapid_shift hR hk hk1 E e) hg fun S => ?_
  have h2 : ∀ i, (F (e i / k) : ℂ) * conj (φ i y) - B3.cof hL (G - G') i =
      (F (e i / k) : ℂ) * (conj (φ i y) - B3.cof hL (pt k y χ) i) +
        ((F (e i / k) : ℂ) * B3.cof hL (pt k y χ) i - B3.cof hL G i) + B3.cof hL G' i := fun i => by
    rw [B3.cof_sub]; ring
  have h3 : ∑ i ∈ S, ‖(F (e i / k) : ℂ) * (conj (φ i y) - B3.cof hL (pt k y χ) i)‖ ^ 2 ≤
      A₁ ^ 2 * A₂ * k ^ n := by
    have e1 : ∀ i, ‖(F (e i / k) : ℂ) * (conj (φ i y) - B3.cof hL (pt k y χ) i)‖ ^ 2 ≤
        (A₁ * k ^ (n + D)) ^ 2 * w i := fun i => by
      have f1 := H₁ ℓ k z u u' e φ F hk hk1 hL hPF i y y hy hy
      have f2 : conj (φ i y) - B3.cof hL (pt k y χ) i = conj (φ i y - smv k χ z (φ i) y) := by
        rw [B3.smv_eq k χ z (B3.cont hL i) y, map_sub, conj_conj]; rfl
      have f3 : ‖(F (e i / k) : ℂ) * (conj (φ i y) - B3.cof hL (pt k y χ) i)‖ ≤
          A₁ * k ^ (n + D) * w i := by
        rw [f2, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans ?_ f1
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
      have f4 : 0 ≤ w i := by positivity
      have f5 : w i ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      calc _ ≤ (A₁ * k ^ (n + D) * w i) ^ 2 := by gcongr
        _ = (A₁ * k ^ (n + D)) ^ 2 * (w i * w i) := by ring
        _ ≤ (A₁ * k ^ (n + D)) ^ 2 * (1 * w i) := by gcongr
        _ = _ := by rw [one_mul]
    refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
    rw [← Finset.mul_sum]
    have e2 : ∑ i ∈ S, w i ≤ A₂ * (k ^ D)⁻¹ :=
      (hws.sum_le_tsum S fun i _ => by positivity).trans hwt
    calc _ ≤ (A₁ * k ^ (n + D)) ^ 2 * (A₂ * (k ^ D)⁻¹) := by gcongr
      _ = A₁ ^ 2 * A₂ * k ^ n * (k ^ n * k ^ D) := by rw [pow_add]; field_simp
      _ ≤ A₁ ^ 2 * A₂ * k ^ n * (1 * 1) := by gcongr; exact pow_le_one₀ hk.le hk1
      _ = _ := by ring
  have h4 : ∑ i ∈ S, ‖(F (e i / k) : ℂ) * B3.cof hL (pt k y χ) i - B3.cof hL G i‖ ^ 2 ≤
      (C₁ * A₄) ^ 2 * k ^ n := by
    refine (H₄ q ℓ k z u u' e φ hk hk1 hL y hy C₁ F hC₁ (h₁ k F hPF) S).trans ?_
    calc _ = (C₁ * A₄) ^ 2 * k ^ n * k ^ n := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hkn
  have h5 : ∑ i ∈ S, ‖B3.cof hL G' i‖ ^ 2 ≤ A₆ ^ 2 * k ^ n := by
    have e1 : ‖G'‖ ≤ A₆ * k ^ n := by
      refine (B3.norm_cut_mono hm (B3.measurableSet_away (1 / 32) y) (fun x hx => ?_) G).trans
        (H₆ u' hL.pot k hk hk1 y (E / k))
      exact le_trans (by norm_num) (show 1 / 16 ≤ ‖x - y‖ from hx)
    calc _ ≤ ‖G'‖ ^ 2 := B3.sum_cof_sq_le hL S G'
      _ ≤ (A₆ * k ^ n) ^ 2 := by gcongr
      _ = A₆ ^ 2 * k ^ n * k ^ n := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hkn
  calc _ ≤ ∑ i ∈ S, 3 * (‖(F (e i / k) : ℂ) * (conj (φ i y) - B3.cof hL (pt k y χ) i)‖ ^ 2 +
        ‖(F (e i / k) : ℂ) * B3.cof hL (pt k y χ) i - B3.cof hL G i‖ ^ 2 +
        ‖B3.cof hL G' i‖ ^ 2) := Finset.sum_le_sum fun i _ => by
          rw [h2]; exact B3.norm_add₃_sq_le _ _ _
    _ ≤ 3 * (A₁ ^ 2 * A₂ * k ^ n + (C₁ * A₄) ^ 2 * k ^ n + A₆ ^ 2 * k ^ n) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr
    _ = _ := by ring

end NextOrder.OneTheorem.Upper

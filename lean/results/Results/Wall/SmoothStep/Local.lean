import Results.Wall.SmoothStep.Form

/-! Positivity and localisation of the form of a pair system. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- `1 ≤ nn ≤ 1 + n`. -/
theorem nn_bounds (R : ℝ) (z : Pos (n + 2)) : 1 ≤ nn R z ∧ nn R z ≤ 1 + n := by
  unfold nn cnt
  refine ⟨le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _), ?_⟩
  refine add_le_add_right ?_ 1
  refine (Finset.sum_le_sum fun i _ => (show (Metric.ball (0 : E3) R).indicator
    (fun _ => (1 : ℝ)) (spec z i) ≤ 1 from
      Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one)).trans ?_
  simp

/-- `nn` is measurable. -/
theorem measurable_nn (R : ℝ) : Measurable (nn R : Pos (n + 2) → ℝ) := by
  unfold nn cnt
  have h : ∀ i : Fin n, Measurable fun z : Pos (n + 2) =>
      (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i) := fun i =>
    (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp (measurable_pi_apply _)
  fun_prop

/-- `nn² |f|²` is integrable. -/
theorem int_nn (R : ℝ) {f : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun z => nn R z ^ 2 * ‖f z‖ ^ 2 := by
  refine (sq_int hf).bdd_mul (c := (1 + n) ^ 2)
    ((measurable_nn R).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h := nn_bounds R z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 2

/-- The kinetic part of `nrm`. -/
def nkin (R : ℝ) (w : ZState r n) : ℝ :=
  ∑ l, ∑ a, ((∫ z, ‖w.g 0 a l z‖ ^ 2) + ∑ j : Fin n,
    ∫ z, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j)
      * ‖w.g j.succ a l z‖ ^ 2)

/-- The kinetic part of `nrm` is nonnegative. -/
theorem nkin_nonneg (R : ℝ) (w : ZState r n) : 0 ≤ nkin R w := by
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => add_nonneg
    (integral_nonneg fun z => by positivity)
    (Finset.sum_nonneg fun j _ => integral_nonneg fun z => ?_)
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)

/-- `nrm` is its kinetic part plus the weighted mass. -/
theorem nrm_eq (R : ℝ) (w : ZState r n) :
    w.nrm R = nkin R w + ∑ l, ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2 :=
  Finset.sum_add_distrib

/-- The weighted mass is at most `nrm`. -/
theorem nn_le_nrm (R : ℝ) (w : ZState r n) :
    ∑ l, ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2 ≤ w.nrm R := by
  rw [nrm_eq]
  exact le_add_of_nonneg_left (nkin_nonneg R w)

/-- The kinetic part is at most `nrm`. -/
theorem nkin_le_nrm (R : ℝ) (w : ZState r n) : nkin R w ≤ w.nrm R := by
  rw [nrm_eq]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun l _ => integral_nonneg fun z => by positivity)

/-- The mass is at most `nrm`. -/
theorem sq_le_nrm (R : ℝ) (w : ZState r n) : ∑ l, ∫ z, ‖w.w l z‖ ^ 2 ≤ w.nrm R := by
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (nn_le_nrm R w)
  refine integral_mono (sq_int (w.w_memLp l)) (int_nn R (w.w_memLp l)) fun z => ?_
  have h := pow_le_pow_left₀ zero_le_one (nn_bounds R z).1 2
  rw [one_pow] at h
  exact le_mul_of_one_le_left (sq_nonneg _) h

/-- `nrm` is nonnegative. -/
theorem nrm_nonneg (R : ℝ) (w : ZState r n) : 0 ≤ w.nrm R :=
  le_trans (Finset.sum_nonneg fun l _ => integral_nonneg fun z => by positivity) (sq_le_nrm R w)

/-- The form is nonnegative on the window. -/
theorem q_nonneg (A : PairSys ρ R C₁ K₀ ε u) (hK : 0 < K₀) {T : E3 → E3} (hT : Measurable T)
    {w : ZState r n} (h : ∀ l z, w.w l z ≠ 0 → ‖T (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) :
    0 ≤ A.q T w :=
  nonneg_of_mul_nonneg_right ((nrm_nonneg R w).trans (A.pos T hT w h)) hK

/-- Positivity of the form at `x = 0`. -/
theorem q0_pos (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 ≤ ρ) {w : ZState r n}
    (h : ∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) : w.nrm R ≤ K₀ * A.q (fun _ => 0) w :=
  A.pos _ measurable_const w fun l z hz => ⟨by rw [norm_zero]; linarith, h l z hz⟩

/-- `‖w‖² ≤ K₀ q(w)`. -/
theorem toZL_sq (w : ZState r n) : ‖w.toZL‖ ^ 2 = ∑ l, ∫ z, ‖w.w l z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun l _ => norm_toLp_sq (w.w_memLp l)

/-- `𝔇` commutes with a blind multiplier, inside the pairing. -/
theorem D_bdd (A : PairSys ρ R C₁ K₀ ε u) {g : Pos (n + 2) → ℝ} {w v : ZState r n}
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (hbl : Blind ρ g)
    (h : ∀ l z, v.w l z = (g z : ℂ) * w.w l z) :
    (inner ℂ v.toZL (A.𝔇 v.toZL) : ℂ)
      = ∑ l, ∫ z, ((g z ^ 2 : ℝ) : ℂ) * (conj (w.w l z) * (A.𝔇 w.toZL l : Pos (n + 2) → ℂ) z) := by
  have hD := A.remote.comm_mul (fun z => (g z : ℂ)) (Complex.measurable_ofReal.comp hg)
    ⟨1, fun z => by simpa using hb z⟩
    ⟨fun π z => by simp only [hbl.1 π z], fun z z' hz => by simp only [hbl.2 z z' hz]⟩
    w.toZL v.toZL (tailAnti_toZL w) (fun l => by
      filter_upwards [toZL_ae w l, toZL_ae v l] with z h1 h2
      rw [h1, h2, h])
  rw [inner_toZL]
  refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
  filter_upwards [hD l] with z hz
  rw [hz, h, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The localisation formula for the remote operators. -/
theorem D_loc (A : PairSys ρ R C₁ K₀ ε u) {g g' : Pos (n + 2) → ℝ} {w v v' : ZState r n}
    (hg : Measurable g) (hg' : Measurable g') (h2 : ∀ z, g z ^ 2 + g' z ^ 2 = 1)
    (hbl : Blind ρ g) (hbl' : Blind ρ g') (h : ∀ l z, v.w l z = (g z : ℂ) * w.w l z)
    (h' : ∀ l z, v'.w l z = (g' z : ℂ) * w.w l z) :
    (inner ℂ v.toZL (A.𝔇 v.toZL) : ℂ) + inner ℂ v'.toZL (A.𝔇 v'.toZL)
      = inner ℂ w.toZL (A.𝔇 w.toZL) := by
  have hb : ∀ z, |g z| ≤ 1 := fun z =>
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [h2 z, sq_nonneg (g' z)])
  have hb' : ∀ z, |g' z| ≤ 1 := fun z =>
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [h2 z, sq_nonneg (g z)])
  rw [D_bdd A hg hb hbl h, D_bdd A hg' hb' hbl' h', inner_toZL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hi : ∀ (k : Pos (n + 2) → ℝ), Measurable k → (∀ z, |k z| ≤ 1) →
      Integrable fun z => ((k z ^ 2 : ℝ) : ℂ)
        * (conj (w.w l z) * (A.𝔇 w.toZL l : Pos (n + 2) → ℂ) z) := by
    intro k hk hk1
    refine (int_conj_mul (w.w_memLp l) (Lp.memLp _)).bdd_mul (c := 1)
      (Complex.measurable_ofReal.comp (hk.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hk1 z)
  rw [← integral_add (hi g hg hb) (hi g' hg' hb')]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← add_mul, ← Complex.ofReal_add, h2, Complex.ofReal_one, one_mul]

/-- The potential energy converges. -/
theorem int_zpot (A : PairSys ρ R C₁ K₀ ε u) {T : E3 → E3} (hT : Measurable T) (w : ZState r n)
    (l : Lab r n) : Integrable fun z =>
      (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
  have h := (zpot_integrable A.mol A.E hT w l).add ((sq_int (w.w_memLp l)).const_mul C₁)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

/-- The localisation formula. -/
theorem q_loc (A : PairSys ρ R C₁ K₀ ε u) {T : E3 → E3} (hT : Measurable T)
    {g g' : Pos (n + 2) → ℝ} {dg dg' : Fin (n + 1) → Fin 3 → Pos (n + 2) → ℝ} {w v v' : ZState r n}
    (hg : Measurable g) (hg' : Measurable g') (h2 : ∀ z, g z ^ 2 + g' z ^ 2 = 1)
    (hbl : Blind ρ g) (hbl' : Blind ρ g')
    (hd : ∀ j a z, g z * dg j a z + g' z * dg' j a z = 0)
    (hm : ∀ j a, Measurable (dg j a)) (hm' : ∀ j a, Measurable (dg' j a))
    {M : ℝ} (hM : ∀ j a z, |dg j a z| ≤ M) (hM' : ∀ j a z, |dg' j a z| ≤ M)
    (h : ∀ l z, v.w l z = (g z : ℂ) * w.w l z) (h' : ∀ l z, v'.w l z = (g' z : ℂ) * w.w l z)
    (e : ∀ j a l z, v.g j a l z = (g z : ℂ) * w.g j a l z + (dg j a z : ℂ) * w.w l z)
    (e' : ∀ j a l z, v'.g j a l z = (g' z : ℂ) * w.g j a l z + (dg' j a z : ℂ) * w.w l z) :
    A.q T v + A.q T v' = A.q T w
      + ∑ l, ∫ z, (∑ j : Fin (n + 1), wt j.succ * ∑ a, (dg j a z ^ 2 + dg' j a z ^ 2))
          * ‖w.w l z‖ ^ 2 := by
  have hD := congrArg Complex.re (D_loc A hg hg' h2 hbl hbl' h h')
  rw [Complex.add_re] at hD
  have hdg : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      Integrable fun z => (dg j a z ^ 2 + dg' j a z ^ 2) * ‖w.w l z‖ ^ 2 := by
    intro j a l
    refine (sq_int (w.w_memLp l)).bdd_mul (c := M ^ 2 + M ^ 2)
      (((hm j a).pow_const 2).add ((hm' j a).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine add_le_add ?_ ?_
    · exact sq_le_sq' (abs_le.1 (hM j a z)).1 (abs_le.1 (hM j a z)).2
    · exact sq_le_sq' (abs_le.1 (hM' j a z)).1 (abs_le.1 (hM' j a z)).2
  have hkin : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      (∫ z, ‖v.g j a l z‖ ^ 2) + ∫ z, ‖v'.g j a l z‖ ^ 2
        = (∫ z, ‖w.g j a l z‖ ^ 2)
          + ∫ z, (dg j a z ^ 2 + dg' j a z ^ 2) * ‖w.w l z‖ ^ 2 := by
    intro j a l
    rw [← integral_add (sq_int (v.g_memLp j a l)) (sq_int (v'.g_memLp j a l)),
      ← integral_add (sq_int (w.g_memLp j a l)) (hdg j a l)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have E : ∀ x y : ℂ, ∀ s t : ℝ, ‖(s : ℂ) * x + (t : ℂ) * y‖ ^ 2
        = s ^ 2 * ‖x‖ ^ 2 + t ^ 2 * ‖y‖ ^ 2 + 2 * (s * t) * (x * conj y).re := by
      intro x y s t
      simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
        map_mul, Complex.conj_ofReal]
      have : ((s : ℂ) * x * ((t : ℂ) * conj y)) = ((s * t : ℝ) : ℂ) * (x * conj y) := by
        push_cast
        ring
      rw [this, Complex.re_ofReal_mul]
      ring
    dsimp only
    rw [e, e', E, E]
    linear_combination ‖w.g j a l z‖ ^ 2 * h2 z
      + 2 * (w.g j a l z * conj (w.w l z)).re * hd j a z
  have hpot : ∀ l : Lab r n,
      (∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖v.w l z‖ ^ 2)
        + ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖v'.w l z‖ ^ 2
      = ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
    intro l
    rw [← integral_add (int_zpot A hT v l) (int_zpot A hT v' l)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [h, h', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 * h2 z
  have hk : v.kin + v'.kin = w.kin + ∑ l, ∫ z,
      (∑ j : Fin (n + 1), wt j.succ * ∑ a, (dg j a z ^ 2 + dg' j a z ^ 2)) * ‖w.w l z‖ ^ 2 := by
    have ex : ∀ l : Lab r n, (∫ z, (∑ j : Fin (n + 1), wt j.succ
          * ∑ a, (dg j a z ^ 2 + dg' j a z ^ 2)) * ‖w.w l z‖ ^ 2)
        = ∑ a, ∑ j : Fin (n + 1), wt j.succ
            * ∫ z, (dg j a z ^ 2 + dg' j a z ^ 2) * ‖w.w l z‖ ^ 2 := by
      intro l
      have e1 : ∀ z, (∑ j : Fin (n + 1), wt j.succ * ∑ a, (dg j a z ^ 2 + dg' j a z ^ 2))
          * ‖w.w l z‖ ^ 2 = ∑ a, ∑ j : Fin (n + 1),
            wt j.succ * ((dg j a z ^ 2 + dg' j a z ^ 2) * ‖w.w l z‖ ^ 2) := by
        intro z
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [e1]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ =>
        (hdg j a l).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun j _ => (hdg j a l).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp only [kin_eq, ex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← mul_add, hkin]
  have hp : (∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖v.w l z‖ ^ 2)
        + ∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖v'.w l z‖ ^ 2
      = ∑ l, ∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hpot l
  unfold PairSys.q ZState.q
  linear_combination hk + hp + hD

/-- The form is quadratic. -/
theorem q_smul (A : PairSys ρ R C₁ K₀ ε u) (T : E3 → E3) {w v : ZState r n} (c : ℝ)
    (h : ∀ l z, v.w l z = (c : ℂ) * w.w l z) (e : ∀ j a l z, v.g j a l z = (c : ℂ) * w.g j a l z) :
    A.q T v = c ^ 2 * A.q T w := by
  have hz : v.toZL = (c : ℂ) • w.toZL := by
    refine PiLp.ext fun l => Lp.ext ?_
    rw [PiLp.smul_apply]
    filter_upwards [toZL_ae v l, toZL_ae w l, Lp.coeFn_smul (c : ℂ) (w.toZL l)] with z h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, h, smul_eq_mul]
  have hs : ∀ x : ℂ, ‖(c : ℂ) * x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold PairSys.q ZState.q
  rw [kin_eq, kin_eq, hz, _root_.map_smul, inner_smul_left, inner_smul_right, mul_add, mul_add]
  congr 1
  congr 1
  · simp only [e, hs, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [h, hs]
      ring)
  · rw [← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

end Results.Wall.SS

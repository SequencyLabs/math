import Results.Wall.SmoothStep.Local
import Results.Wall.Caccioppoli
import Results.Wall.PairDeriv

/-! The form of `ζ w`, and the local energy (13.3). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- A bound on `gradSq` bounds each derivative. -/
theorem pd_le {F : Pos (n + 2) → ℝ} {z : Pos (n + 2)} {G : ℝ} (h0 : ∀ a, pd F 0 a z = 0)
    (h : gradSq F z ≤ G) (k : Fin (n + 1)) (a : Fin 3) : |pd F k.succ a z| ≤ 4 * G + 1 := by
  rw [gradSq_split z h0] at h
  have h1 : wt k.succ * ∑ a, pd F k.succ a z ^ 2 ≤ G :=
    le_trans (Finset.single_le_sum
      (f := fun k : Fin (n + 1) => wt k.succ * ∑ a, pd F k.succ a z ^ 2)
      (fun k _ => mul_nonneg (wt_succ_pos k).1.le (Finset.sum_nonneg fun a _ => sq_nonneg _))
      (Finset.mem_univ k)) h
  have h2 : pd F k.succ a z ^ 2 ≤ ∑ a, pd F k.succ a z ^ 2 :=
    Finset.single_le_sum (f := fun a => pd F k.succ a z ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a)
  have h3 : 1 / 4 ≤ wt k.succ := by
    induction k using Fin.cases with
    | zero => exact le_of_eq rfl
    | succ k =>
      have e : wt (k.succ.succ : Fin (n + 2)) = 1 / 2 := rfl
      rw [e]
      norm_num
  have h4 := mul_le_mul h3 h2 (sq_nonneg _) (wt_succ_pos k).1.le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (pd F k.succ a z - 1), sq_nonneg (pd F k.succ a z + 1)]

/-- `smoothTransition / 2` is flat. -/
theorem flat_half : Flat fun t => Real.smoothTransition t / 2 :=
  flat_st.comp (g := fun x => x / 2) (flat_st.smooth.div_const 2)

/-- `1 - (smoothTransition / 2)²` is positive. -/
theorem half_sq_lt (t : ℝ) : 0 < 1 - (Real.smoothTransition t / 2) ^ 2 := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  nlinarith

/-- The complementary cut-off is flat. -/
theorem flat_co : Flat fun t => Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2) := by
  refine flat_st.comp (g := fun x => Real.sqrt (1 - (x / 2) ^ 2)) ?_
  exact (contDiff_const.sub (flat_half.smooth.pow 2)).sqrt fun t => (half_sq_lt t).ne'

/-- The squares of the two cut-offs add to 1. -/
theorem half_co (t : ℝ) : (Real.smoothTransition t / 2) ^ 2
    + Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (half_sq_lt t).le]
  ring

/-- The derivative of the partition identity. -/
theorem half_co_deriv (t : ℝ) :
    Real.smoothTransition t / 2 * deriv (fun t => Real.smoothTransition t / 2) t
      + Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2)
        * deriv (fun t => Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2)) t = 0 := by
  have a := ((flat_half.smooth.differentiable (by simp)) t).hasDerivAt
  have b := ((flat_co.smooth.differentiable (by simp)) t).hasDerivAt
  have c := (a.pow 2).add (b.pow 2)
  have e : ((fun t => Real.smoothTransition t / 2) ^ 2
      + (fun t => Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2)) ^ 2) = fun _ => (1 : ℝ) := by
    funext s
    exact half_co s
  rw [e] at c
  have d := c.unique (hasDerivAt_const t (1 : ℝ))
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at d
  linarith

/-- The constant 1 is smooth and bounded. -/
theorem smoothBdd_one {m : ℕ} : SmoothBdd (fun _ : Pos m => (1 : ℝ)) :=
  flat_st.comp (g := fun _ => (1 : ℝ)) contDiff_const |>.smoothBdd
    (f := fun _ : Pos m => (0 : ℝ)) ⟨contDiff_const, fun k hk _ => ⟨0, fun z => by
      rw [iteratedFDeriv_const_of_ne (by omega)]
      simp⟩⟩

/-- Constants have zero derivative. -/
theorem pd_const {m : ℕ} (c : ℝ) (j : Fin m) (a : Fin 3) (z : Pos m) :
    pd (fun _ => c) j a z = 0 := by
  simp [pd]

/-- `q(ζ w) ≤ L q(w)`. -/
theorem cut_loc (hρ : 0 < ρ) (hK : 0 < K₀) (I : ℕ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u)
      (i : ℕ) (w v : ZState r n), i ≤ I → (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
      (∀ l z, v.w l z = (zet ρ I i z : ℂ) * w.w l z) →
      (∀ j a l z, v.g j a l z = (zet ρ I i z : ℂ) * w.g j a l z
        + (pd (zet ρ I i) j.succ a z : ℂ) * w.w l z) →
      A.q (fun _ => 0) v ≤ L * A.q (fun _ => 0) w := by
  have hc : (0 : ℝ) ≤ (I : ℝ) + 2 := by positivity
  obtain ⟨G₁, _, hG₁, _, b₁⟩ := cut_bounds hρ flat_half hc
  obtain ⟨G₂, _, hG₂, _, b₂⟩ := cut_bounds hρ flat_co hc
  refine ⟨4 * (1 + (G₁ + G₂) * K₀), by positivity, fun ε r n u A i w v hi hw hv hg => ?_⟩
  set c₀ : ℝ := (i : ℝ) + 1 with hc₀
  have hcc : c₀ ≤ (I : ℝ) + 2 := by
    have : (i : ℝ) ≤ I := by exact_mod_cast hi
    linarith
  set g : Pos (n + 2) → ℝ := cut ρ (fun t => Real.smoothTransition t / 2) c₀ ((I : ℝ) + 2) with hgd
  set g' : Pos (n + 2) → ℝ := cut ρ (fun t => Real.sqrt (1 - (Real.smoothTransition t / 2) ^ 2))
    c₀ ((I : ℝ) + 2) with hgd'
  have sg : SmoothBdd g := cut_smoothBdd hρ flat_half _ _ n
  have sg' : SmoothBdd g' := cut_smoothBdd hρ flat_co _ _ n
  have bg : Blind ρ g := cut_blind hρ _ _ _ n
  have bg' : Blind ρ g' := cut_blind hρ _ _ _ n
  obtain ⟨v₁, v1, e1⟩ := ZState.exists_mul w (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sg bg.1
  obtain ⟨v₂, v2, e2⟩ := ZState.exists_mul w (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sg' bg'.1
  simp only [one_mul] at v1 e1 v2 e2
  set T : ℝ := 6 * ρ with hT
  have hb : ∀ z : Pos (n + 2), gradSq g z ≤ G₁ ∧ gradSq g' z ≤ G₂ := fun z =>
    ⟨(b₁ n T c₀ le_rfl hcc z).1, (b₂ n T c₀ le_rfl hcc z).1⟩
  have p0 : ∀ a z, pd g 0 a z = 0 := fun a z => pd_cut_zero hρ flat_half z a
  have p0' : ∀ a z, pd g' 0 a z = 0 := fun a z => pd_cut_zero hρ flat_co z a
  have hloc := q_loc A (T := fun _ => (0 : E3)) measurable_const (g := g) (g' := g')
    (dg := fun j a z => pd g j.succ a z) (dg' := fun j a z => pd g' j.succ a z)
    (w := w) (v := v₁) (v' := v₂) sg.1.continuous.measurable sg'.1.continuous.measurable
    (fun z => half_co _) bg bg'
    (fun j a z => by
      show g z * pd g j.succ a z + g' z * pd g' j.succ a z = 0
      rw [hgd, hgd', pd_cut_succ hρ flat_half, pd_cut_succ hρ flat_co]
      unfold cut
      linear_combination (-((I : ℝ) + 2) * d1 (gf ρ j) a (z j.succ))
        * half_co_deriv (c₀ - ((I : ℝ) + 2) * lam2 ρ z))
    (fun j a => (cont_pd_cut hρ flat_half _ _).measurable)
    (fun j a => (cont_pd_cut hρ flat_co _ _).measurable)
    (M := 4 * (G₁ + G₂) + 1)
    (fun j a z => (pd_le (fun a => p0 a z) ((hb z).1.trans (le_add_of_nonneg_right hG₂)) j a))
    (fun j a z => (pd_le (fun a => p0' a z) ((hb z).2.trans (le_add_of_nonneg_left hG₁)) j a))
    v1 v2 e1 e2
  have h2 : 0 ≤ A.q (fun _ => 0) v₂ := by
    refine q_nonneg A hK measurable_const fun l z hz => ⟨by rw [norm_zero]; linarith, ?_⟩
    rw [v2] at hz
    exact hw l z (right_ne_zero_of_mul hz)
  have h3 : ∑ l, ∫ z, (∑ j : Fin (n + 1), wt j.succ
        * ∑ a, (pd g j.succ a z ^ 2 + pd g' j.succ a z ^ 2)) * ‖w.w l z‖ ^ 2
      ≤ (G₁ + G₂) * ∑ l, ∫ z, ‖w.w l z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      ((sq_int (w.w_memLp l)).const_mul _) (Eventually.of_forall fun z => ?_)
    · exact mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (wt_succ_pos j).1.le
        (Finset.sum_nonneg fun a _ => by positivity)) (sq_nonneg _)
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : ∑ j : Fin (n + 1), wt j.succ * ∑ a, (pd g j.succ a z ^ 2 + pd g' j.succ a z ^ 2)
          = gradSq g z + gradSq g' z := by
        rw [gradSq_split z (fun a => p0 a z), gradSq_split z (fun a => p0' a z),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_add_distrib, mul_add]
      rw [e]
      exact add_le_add (hb z).1 (hb z).2
  have h4 : ∑ l, ∫ z, ‖w.w l z‖ ^ 2 ≤ K₀ * A.q (fun _ => 0) w :=
    (sq_le_nrm R w).trans (q0_pos A hρ.le hw)
  have h5 : A.q (fun _ => 0) v₁ ≤ (1 + (G₁ + G₂) * K₀) * A.q (fun _ => 0) w := by
    have := mul_le_mul_of_nonneg_left h4 (add_nonneg hG₁ hG₂)
    nlinarith
  have h6 : A.q (fun _ => 0) v = 2 ^ 2 * A.q (fun _ => 0) v₁ := by
    have ez : ∀ z : Pos (n + 2), zet ρ I i z = 2 * g z := by
      intro z
      show Real.smoothTransition (c₀ - ((I : ℝ) + 2) * lam2 ρ z)
        = 2 * (Real.smoothTransition (c₀ - ((I : ℝ) + 2) * lam2 ρ z) / 2)
      ring
    have ep : ∀ (j : Fin (n + 1)) a (z : Pos (n + 2)),
        pd (zet ρ I i) j.succ a z = 2 * pd g j.succ a z := by
      intro j a z
      rw [zet_eq, hgd, pd_cut_succ hρ flat_st, pd_cut_succ hρ flat_half, deriv_div_const]
      ring
    refine q_smul A _ 2 (fun l z => ?_) (fun j a l z => ?_)
    · rw [hv, v1, ez]
      push_cast
      ring
    · rw [hg, e1, ez, ep]
      push_cast
      ring
  rw [h6]
  linarith

/-- The form only sees the parameter `T x` where `w` does not vanish. -/
theorem q_congr_T (A : PairSys ρ R C₁ K₀ ε u) {T T' : E3 → E3} (w : ZState r n)
    (h : ∀ l z, w.w l z ≠ 0 → T (z 0) = T' (z 0)) : A.q T w = A.q T' w := by
  have e : ∀ l, (∫ z, (zpot A.mol A.E (T (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2)
      = ∫ z, (zpot A.mol A.E (T' (z 0)) (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 := by
    intro l
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : w.w l z = 0
    · simp [hz]
    · dsimp only
      rw [h l z hz]
  have e' := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ => e l
  exact congrArg (fun t : ℝ => w.kin + t + (inner ℂ w.toZL (A.𝔇 w.toZL)).re) e'

/-- The pair amplitude as a `ZState`. -/
def uz (A : PairSys ρ R C₁ K₀ ε u) : ZState r n where
  w := u
  g j a l := (A.h2 l).d j.succ a
  w_memLp l := A.h2u l ▸ (A.h2 l).u_memLp
  g_memLp j a l := (A.h2 l).d_memLp j.succ a
  weak j a l := A.h2u l ▸ (A.h2 l).weak j.succ a
  anti := A.anti

/-- The cut-off `η₂` in `x`: 1 for `|x| ≤ 1`, 0 for `|x| ≥ 2`. -/
def eta1 (t : E3) : ℝ := Real.smoothTransition ((4 - ‖t‖ ^ 2) / 3)

/-- `η₂(x/h)`. -/
def eta (h : ℝ) (x : E3) : ℝ := eta1 (h⁻¹ • x)

/-- The cut-off in `x` is smooth. -/
theorem eta1_smooth : ContDiff ℝ ∞ eta1 :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The cut-off in `x` vanishes for `|x| ≥ 2`. -/
theorem eta1_zero {t : E3} (h : 2 ≤ ‖t‖) : eta1 t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have := pow_le_pow_left₀ zero_le_two h 2
  linarith

/-- The cut-off in `x` has compact support. -/
theorem eta1_compact : HasCompactSupport eta1 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 2)
    fun t ht => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact ht (eta1_zero (le_of_lt (not_le.1 h)))

/-- The derivative of the cut-off in `x` vanishes for `|x| ≥ 2`. -/
theorem eta1_d_zero {t : E3} (h : 2 ≤ ‖t‖) (a : Fin 3) : d1 eta1 a t = 0 := by
  have hm : IsLocalMin eta1 t := Eventually.of_forall fun s => by
    rw [eta1_zero h]
    exact Real.smoothTransition.nonneg _
  simp [d1, hm.fderiv_eq_zero]

/-- The rescaled cut-off is 1 for `|x| < h`. -/
theorem eta_one {h : ℝ} (h0 : 0 < h) {x : E3} (hx : ‖x‖ < h) : eta h x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖h⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
    exact hx.le
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- Rescaling the bound `2h ≤ |x|`. -/
theorem norm_inv_smul_ge {h : ℝ} (h0 : 0 < h) {x : E3} (hx : 2 * h ≤ ‖x‖) : 2 ≤ ‖h⁻¹ • x‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, le_inv_mul_iff₀ h0, mul_comm]
  exact hx

/-- The derivative of the rescaled cut-off. -/
theorem d1_eta (h : ℝ) (a : Fin 3) (x : E3) : d1 (eta h) a x = h⁻¹ * d1 eta1 a (h⁻¹ • x) := by
  have h1 : HasFDerivAt (fun x : E3 => h⁻¹ • x) (h⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul h⁻¹
  have h2 := ((eta1_smooth.differentiable (by simp)) (h⁻¹ • x)).hasFDerivAt.comp x h1
  have e : fderiv ℝ (eta h) x
      = (fderiv ℝ eta1 (h⁻¹ • x)).comp (h⁻¹ • ContinuousLinearMap.id ℝ E3) := h2.fderiv
  simp only [d1, e, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    _root_.map_smul, smul_eq_mul]

/-- The rescaled cut-off is smooth. -/
theorem eta_smooth (h : ℝ) : ContDiff ℝ ∞ (eta h) :=
  eta1_smooth.comp (contDiff_const_smul h⁻¹)

/-- The rescaled cut-off, as a function of `z`, is smooth and bounded. -/
theorem eta_smoothBdd (h : ℝ) (m : ℕ) :
    SmoothBdd fun z : Pos (m + 2) => eta h (z 0) := by
  have hb : BddDer fun z : Pos (m + 2) => eta h (z 0) :=
    (bddDer_of_compact eta1_smooth 0 (by simpa only [sub_zero] using eta1_compact)).comp_clm
      (h⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => E3) 0)
  refine ⟨hb.smooth, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨1, fun z => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (show 0 ≤ eta h (z 0) from
      Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact hb.bdd k hk0 hk

/-- Monotonicity of the integral, the smaller function not assumed integrable. -/
theorem int_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hg : Integrable g μ) (h0 : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg h
  · rw [integral_undef hf]
    exact integral_nonneg h0

/-- The indicator of `|x| < h`. -/
def ix (h : ℝ) (x : E3) : ℝ := (Metric.ball (0 : E3) h).indicator (fun _ => (1 : ℝ)) x

/-- The indicator of `|x| < h` is measurable. -/
theorem measurable_ix (h : ℝ) : Measurable (ix h) :=
  measurable_const.indicator Metric.isOpen_ball.measurableSet

/-- The two values of the indicator of `|x| < h`. -/
theorem ix_cases (h : ℝ) (x : E3) : (‖x‖ < h ∧ ix h x = 1) ∨ (¬‖x‖ < h ∧ ix h x = 0) := by
  by_cases hx : ‖x‖ < h
  · exact Or.inl ⟨hx, Set.indicator_of_mem (by simpa using hx) _⟩
  · exact Or.inr ⟨hx, Set.indicator_of_notMem (by simpa using hx) _⟩

set_option maxHeartbeats 1000000 in
/-- (13.3): the local energy of `ζ_i u` near `x = 0`. -/
theorem local_energy (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (I : ℕ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ h₀ ≤ ρ / 2 ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u),
      ∀ i < I, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ wh : ZState r n,
        (∀ l z, wh.w l z = ((ix h (z 0) * zet ρ I i z : ℝ) : ℂ) * u l z) ∧
        A.q (fun _ => 0) wh ≤ C * (h⁻¹ ^ 2
          * mass (fun l z => (zet ρ I (i + 1) z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h} + ε ^ 2) := by
  obtain ⟨Ce, hCe, pe⟩ := pair_even (R := R) (C₁ := C₁) hρ hK
  obtain ⟨G, _, hG, _, hb⟩ := cut_bounds hρ flat_st (c₁ := (I : ℝ) + 2) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ (a : Fin 3) (t : E3), |d1 eta1 a t| ≤ B := by
    have : ∀ a : Fin 3, ∃ C, ∀ t, ‖d1 eta1 a t‖ ≤ C := fun a =>
      (d1_compact 0 (by simpa only [sub_zero] using eta1_compact) a).exists_bound_of_continuous
        (d1_smooth eta1_smooth a).continuous
    choose c hc using this
    refine ⟨∑ a, |c a|, fun a t => ?_⟩
    refine (show |d1 eta1 a t| ≤ c a by simpa using hc a t).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  set K1 : ℝ := 3 * B ^ 2 + G + C₁ + 1 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set h₀ : ℝ := min (min (ρ / 2) 1) (1 / (2 * Ce + 2)) with hh₀
  have hh₀0 : 0 < h₀ := lt_min (lt_min (by linarith) one_pos) (by positivity)
  refine ⟨2 * K1 + 1, h₀, by positivity, hh₀0, (min_le_left _ _).trans (min_le_right _ _),
    (min_le_left _ _).trans (min_le_left _ _), fun ε r n u A i hi h h0 hh => ?_⟩
  have hhρ : h ≤ ρ / 2 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh1 : h ≤ 1 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhC : Ce * h ^ 2 ≤ 1 / 2 := by
    have h1 : h ≤ 1 / (2 * Ce + 2) := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : h ^ 2 ≤ h := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hCe
    nlinarith
  set Z : Pos (n + 2) → ℝ := zet ρ I i with hZ
  set Z' : Pos (n + 2) → ℝ := zet ρ I (i + 1) with hZ'
  obtain ⟨sZ, bZ, pZ⟩ := zet_props hρ (le_of_lt hi) n
  obtain ⟨sZ', _, pZ'⟩ := zet_props hρ (Nat.succ_le_of_lt hi) n
  set v : Pos (n + 2) → ℝ := fun z => eta h (z 0) * Z z with hv
  have sv : SmoothBdd v := SmoothBdd.mul (eta_smoothBdd h n) sZ
  have bv : Blind ρ v :=
    ⟨fun π z => congrArg (eta h (z 0) * ·) (bZ.1 π z), fun z z' hz => by
      show eta h (z 0) * Z z = eta h (z' 0) * Z z'
      rw [hz.1]
      exact congrArg (eta h (z' 0) * ·) (bZ.2 z z' hz)⟩
  have hsupp : ∀ z, v z ≠ 0 → ‖z 0‖ < 2 * h ∧ ‖z 1‖ < 5 / 2 * ρ ∧ z ∈ pairJ ρ n := by
    intro z hz
    have h1 : eta h (z 0) ≠ 0 := left_ne_zero_of_mul hz
    have h2 : Z z ≠ 0 := right_ne_zero_of_mul hz
    have h3 : ‖z 0‖ < 2 * h := by
      by_contra h4
      exact h1 (eta1_zero (norm_inv_smul_ge h0 (not_lt.1 h4)))
    have h5 := ((pZ z).2.2.2 h2).2.1
    refine ⟨h3, h5, ?_⟩
    have h6 : ‖(1 / 2 : ℝ) • z 0‖ < ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    constructor
    · exact (norm_add_le _ _).trans_lt (by linarith)
    · exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨w, hw, hcac⟩ := caccioppoli A sv bv fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hsupp z hz
    exact ⟨h3, by linarith, by linarith⟩
  set χ : E3 → ℂ := fun x => ((ix h x : ℝ) : ℂ) with hχ
  have hχm : Measurable χ := Complex.measurable_ofReal.comp (measurable_ix h)
  have hχb : ∀ x, ‖χ x‖ ≤ 1 := by
    intro x
    rcases ix_cases h x with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [hχ, e]
  obtain ⟨wh, wh1, wh2⟩ := ZState.exists_mul w hχm hχb (F := fun _ => 1) smoothBdd_one
    (fun _ _ => rfl)
  have hco : ∀ x, ‖1 - χ x‖ ≤ 1 := by
    intro x
    rcases ix_cases h x with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [hχ, e]
  obtain ⟨wo, wo1, wo2⟩ := ZState.exists_mul w (θ := fun x => 1 - χ x)
    (measurable_const.sub hχm) hco (F := fun _ => 1) smoothBdd_one (fun _ _ => rfl)
  simp only [pd_const, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one,
    one_mul] at wh1 wh2 wo1 wo2
  have hwh : ∀ l z, wh.w l z = ((ix h (z 0) * Z z : ℝ) : ℂ) * u l z := by
    intro l z
    rw [wh1, hw, hχ]
    rcases ix_cases h (z 0) with ⟨hx, e⟩ | ⟨_, e⟩
    · simp only [hv, e, eta_one h0 hx]
      simp
    · simp [e]
  refine ⟨wh, hwh, ?_⟩
  -- splitting `w` in `x`
  have hsplit : A.q id wh ≤ A.q id w := by
    set g : Pos (n + 2) → ℝ := fun z => ix h (z 0) with hg
    set g' : Pos (n + 2) → ℝ := fun z => 1 - ix h (z 0) with hg'
    have gm : Measurable g := (measurable_ix h).comp (measurable_pi_apply 0)
    have h2 : ∀ z, g z ^ 2 + g' z ^ 2 = 1 := by
      intro z
      rcases ix_cases h (z 0) with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [hg, hg', e]
    have bl : ∀ k : ℝ → ℝ, Blind ρ (fun z : Pos (n + 2) => k (ix h (z 0))) := fun k =>
      ⟨fun π z => rfl, fun z z' hz => by simp only [hz.1]⟩
    have hloc := q_loc A (T := id) measurable_id (g := g) (g' := g')
      (dg := fun _ _ _ => 0) (dg' := fun _ _ _ => 0) (w := w) (v := wh) (v' := wo) gm
      (measurable_const.sub gm) h2 (bl fun t => t) (bl fun t => 1 - t) (fun _ _ _ => by simp)
      (fun _ _ => measurable_const) (fun _ _ => measurable_const) (M := 0)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun l z => wh1 l z) (fun l z => by rw [wo1, hg', hχ]; push_cast; ring)
      (fun j a l z => by
        rw [wh2, Complex.ofReal_zero, zero_mul, add_zero])
      (fun j a l z => by
        rw [wo2, hg', hχ, Complex.ofReal_zero, zero_mul, add_zero]
        push_cast
        ring)
    norm_num at hloc
    set T : E3 → E3 := fun x => if ‖x‖ ≤ 2 * ρ then x else 0 with hT
    have hTm : Measurable T := Measurable.ite
      (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
    have hwo : ∀ l z, wo.w l z ≠ 0 → ‖z 0‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ := by
      intro l z hz
      rw [wo1, hw] at hz
      have h1 : v z ≠ 0 := fun e => hz (by rw [e]; simp)
      obtain ⟨a, b, _⟩ := hsupp z h1
      exact ⟨by linarith, by linarith⟩
    have h3 : 0 ≤ A.q T wo := by
      refine q_nonneg A hK hTm fun l z hz => ?_
      obtain ⟨a, b⟩ := hwo l z hz
      simp only [hT, ite_eq_left a]
      exact ⟨a, b⟩
    have h4 : A.q id wo = A.q T wo :=
      q_congr_T A wo fun l z hz => by simp only [hT, ite_eq_left (hwo l z hz).1, id_eq]
    linarith
  -- from `𝓠_x` to `𝓠_0`
  have hsw : ∀ l z, wh.w l z ≠ 0 → ‖z 0‖ ≤ h ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖ := by
    intro l z hz
    rw [hwh] at hz
    have h1 : ix h (z 0) * Z z ≠ 0 := fun e => hz (by rw [e]; simp)
    have h2 := right_ne_zero_of_mul h1
    have h3 := left_ne_zero_of_mul h1
    have h4 := (pZ z).2.2.2 h2
    refine ⟨?_, by linarith [h4.2.1], fun a => (h4.2.2 a).le⟩
    rcases ix_cases h (z 0) with ⟨hx, _⟩ | ⟨_, e⟩
    · exact hx.le
    · exact absurd e h3
  have q0 : 0 ≤ A.q (fun _ => 0) wh := by
    refine q_nonneg A hK measurable_const fun l z hz => ⟨by rw [norm_zero]; linarith, ?_⟩
    linarith [(hsw l z hz).2.1]
  have h20 : A.q (fun _ => 0) wh ≤ 2 * A.q id wh := by
    have h1 := pe ε r n u A h h0 (by linarith) wh wh hsw hsw
    rw [mul_assoc, Real.mul_self_sqrt q0] at h1
    have h2 : ∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
          * (conj (wh.w l z) * wh.w l z)
        = ((A.q id wh - A.q (fun _ => 0) wh : ℝ) : ℂ) := by
      have e : A.q id wh - A.q (fun _ => 0) wh = ∑ l, ∫ z,
          (wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z)) * ‖wh.w l z‖ ^ 2 := by
        have e1 : A.q id wh - A.q (fun _ => 0) wh
            = (∑ l, ∫ z, (zpot A.mol A.E (z 0) (z 1) (spec z) + C₁) * ‖wh.w l z‖ ^ 2)
              - ∑ l, ∫ z, (zpot A.mol A.E 0 (z 1) (spec z) + C₁) * ‖wh.w l z‖ ^ 2 := by
          unfold PairSys.q ZState.q
          simp only [id_eq]
          ring
        rw [e1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := integral_sub (int_zpot A (T := id) measurable_id wh l)
          (int_zpot A (T := fun _ => 0) measurable_const wh l)
        simp only [id_eq] at h1
        rw [← h1]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [zpot]
        ring
      rw [e, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Complex.conj_mul']
      push_cast
      rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    have h3 := (abs_le.1 h1).1
    have h4 := mul_le_mul_of_nonneg_right hhC q0
    linarith
  -- the right side of the Caccioppoli identity
  set M := mass (fun l z => (Z' z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h} with hM
  have hrhs : A.q id w ≤ K1 * h⁻¹ ^ 2 * M + ε ^ 2 := by
    have hS : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ < 2 * h} :=
      measurableSet_lt (measurable_pi_apply 0).norm measurable_const
    have hJ : MeasurableSet (pairJ ρ n) := by
      have m1 : Measurable fun z : Pos (n + 2) => z 1 + (1 / 2 : ℝ) • z 0 := by fun_prop
      have m2 : Measurable fun z : Pos (n + 2) => z 1 - (1 / 2 : ℝ) • z 0 := by fun_prop
      exact (measurableSet_lt m1.norm measurable_const).inter
        (measurableSet_lt m2.norm measurable_const)
    have hZu : ∀ l, MemLp (fun z => (Z' z : ℂ) * u l z) 2 volume := by
      intro l
      have hm : Measurable fun z => (Z' z : ℂ) :=
        Complex.measurable_ofReal.comp sZ'.1.continuous.measurable
      refine (show MemLp (u l) 2 volume from (uz A).w_memLp l).of_le_mul (c := 1)
        (hm.aestronglyMeasurable.mul ((uz A).w_memLp l).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pZ' z).1]
      exact mul_le_mul_of_nonneg_right (pZ' z).2.1 (norm_nonneg _)
    set F1 : Lab r n → Pos (n + 2) → ℝ := fun l =>
      {z : Pos (n + 2) | ‖z 0‖ < 2 * h}.indicator fun z => ‖(Z' z : ℂ) * u l z‖ ^ 2 with hF1
    set F2 : Lab r n → Pos (n + 2) → ℝ := fun l =>
      (pairJ ρ n).indicator fun z => ‖A.f l z‖ ^ 2 with hF2
    have i1 : ∀ l, Integrable (F1 l) := fun l => (sq_int (hZu l)).indicator hS
    have i2 : ∀ l, Integrable (F2 l) := fun l => (sq_int (A.f_memLp l)).indicator hJ
    have n1 : ∀ l z, 0 ≤ F1 l z := fun l z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have n2 : ∀ l z, 0 ≤ F2 l z := fun l z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hpt : ∀ l z, (gradSq v z + C₁ * v z ^ 2) * ‖u l z‖ ^ 2
        + v z ^ 2 * (conj (u l z) * A.f l z).re
        ≤ K1 * h⁻¹ ^ 2 * F1 l z + F2 l z := by
      intro l z
      have hr : 0 ≤ K1 * h⁻¹ ^ 2 * F1 l z + F2 l z :=
        add_nonneg (mul_nonneg (mul_nonneg hK10 (sq_nonneg _)) (n1 l z)) (n2 l z)
      have p0 : ∀ a, pd Z 0 a z = 0 := fun a => pd_cut_zero hρ flat_st z a
      have gs : gradSq v z = (∑ a, (Z z * d1 (eta h) a (z 0)) ^ 2)
          + eta h (z 0) ^ 2 * gradSq Z z := by
        have e : ∀ (j : Fin (n + 2)) a, pd v j a z = eta h (z 0) * pd Z j a z
            + Z z * (if j = 0 then d1 (eta h) a (z 0) else 0) := fun j a =>
          pd_mul_x (sZ.1.differentiable (by simp)) ((eta_smooth h).differentiable (by simp)) z j a
        rw [gradSq_split z p0]
        unfold gradSq
        rw [Fin.sum_univ_succ]
        congr 1
        · have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
          simp only [w0, one_mul, e, p0, mul_zero, zero_add, ite_true]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [e, Fin.succ_ne_zero, ite_false, mul_zero, add_zero, mul_pow]
          rw [← Finset.mul_sum]
          ring
      by_cases hcase : ‖z 0‖ < 2 * h ∧ Z z ≠ 0
      swap
      · have h1 : v z = 0 ∧ gradSq v z = 0 := by
          by_cases hx : ‖z 0‖ < 2 * h
          · have hz : Z z = 0 := not_not.1 fun hz => hcase ⟨hx, hz⟩
            have pz : ∀ (j : Fin (n + 2)) a, pd Z j a z = 0 := by
              have hm : IsLocalMin Z z := Eventually.of_forall fun y => by
                rw [hz]
                exact (pZ y).1
              intro j a
              unfold pd
              rw [hm.fderiv_eq_zero]
              rfl
            have g0 : gradSq Z z = 0 := by simp [gradSq, pz]
            exact ⟨by simp [hv, hz], by simp [gs, hz, g0]⟩
          · have h2 := norm_inv_smul_ge h0 (not_lt.1 hx)
            have e0 : eta h (z 0) = 0 := eta1_zero h2
            have d0 : ∀ a, d1 (eta h) a (z 0) = 0 := fun a => by
              rw [d1_eta, eta1_d_zero h2, mul_zero]
            exact ⟨by simp [hv, e0], by simp [gs, e0, d0]⟩
        rw [h1.1, h1.2]
        simpa using hr
      obtain ⟨hx, hz⟩ := hcase
      have hz' : Z' z = 1 := ((pZ z).2.2.2 hz).1
      have e1 : F1 l z = ‖u l z‖ ^ 2 := by
        rw [hF1]
        dsimp only
        rw [Set.indicator_of_mem (by exact hx), hz', Complex.ofReal_one, one_mul]
      have hZ1 : Z z ^ 2 ≤ 1 := pow_le_one₀ (pZ z).1 (pZ z).2.1
      have he1 : eta h (z 0) ^ 2 ≤ 1 :=
        pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      have hv1 : v z ^ 2 ≤ 1 := by
        rw [hv]
        dsimp only
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) he1).trans hZ1
      have hgs : gradSq v z ≤ 3 * B ^ 2 * h⁻¹ ^ 2 + G := by
        have h1 : ∑ a, (Z z * d1 (eta h) a (z 0)) ^ 2 ≤ ∑ _a : Fin 3, B ^ 2 * h⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [mul_pow, d1_eta, mul_pow]
          have h2 : d1 eta1 a (h⁻¹ • z 0) ^ 2 ≤ B ^ 2 :=
            sq_le_sq' (abs_le.1 (hB a _)).1 (abs_le.1 (hB a _)).2
          calc Z z ^ 2 * (h⁻¹ ^ 2 * d1 eta1 a (h⁻¹ • z 0) ^ 2)
              ≤ 1 * (h⁻¹ ^ 2 * B ^ 2) :=
                mul_le_mul hZ1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
                  (by positivity) zero_le_one
            _ = B ^ 2 * h⁻¹ ^ 2 := by ring
        have h3 : eta h (z 0) ^ 2 * gradSq Z z ≤ G := by
          have h4 : gradSq Z z ≤ G := by
            have hi' : (i : ℝ) ≤ I := by exact_mod_cast le_of_lt hi
            exact (hb n (6 * ρ) ((i : ℝ) + 1) le_rfl (by linarith) z).1
          have h5 : 0 ≤ gradSq Z z := by
            rw [gradSq_split z p0]
            exact Finset.sum_nonneg fun j _ => mul_nonneg (wt_succ_pos j).1.le
              (Finset.sum_nonneg fun a _ => sq_nonneg _)
          exact (mul_le_of_le_one_left h5 he1).trans h4
        rw [gs]
        refine (add_le_add h1 h3).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have hJz : z ∈ pairJ ρ n := (hsupp z (mul_ne_zero
        (by rw [eta, eta1]; exact fun e => by
              have h2 : (0 : ℝ) < (4 - ‖h⁻¹ • z 0‖ ^ 2) / 3 := by
                have h3 : ‖h⁻¹ • z 0‖ < 2 := by
                  rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_lt_iff₀ h0, mul_comm]
                  exact hx
                have h4 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
                exact div_pos (by linarith) (by norm_num)
              exact (Real.smoothTransition.pos_of_pos h2).ne' e) hz)).2.2
      have e2 : F2 l z = ‖A.f l z‖ ^ 2 := Set.indicator_of_mem hJz _
      have hre : (conj (u l z) * A.f l z).re ≤ (‖u l z‖ ^ 2 + ‖A.f l z‖ ^ 2) / 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        linarith [two_mul_le_add_sq ‖u l z‖ ‖A.f l z‖]
      have hre' : v z ^ 2 * (conj (u l z) * A.f l z).re ≤ (‖u l z‖ ^ 2 + ‖A.f l z‖ ^ 2) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hre (sq_nonneg (v z))
        refine h1.trans (mul_le_of_le_one_left (by positivity) hv1)
      have h1 : 1 ≤ h⁻¹ ^ 2 := one_le_pow₀ (one_le_inv_iff₀.2 ⟨h0, hh1⟩)
      have hco : gradSq v z + C₁ * v z ^ 2 + 1 / 2 ≤ K1 * h⁻¹ ^ 2 := by
        have h2 : C₁ * v z ^ 2 ≤ C₁ * h⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (hv1.trans h1) hC
        have h3 : G ≤ G * h⁻¹ ^ 2 := le_mul_of_one_le_right hG h1
        rw [hK1]
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right hco (sq_nonneg ‖u l z‖)
      rw [e1, e2]
      linarith [sq_nonneg ‖A.f l z‖]
    have h1 : ∑ l, ∫ z, ((gradSq v z + C₁ * v z ^ 2) * ‖u l z‖ ^ 2
          + v z ^ 2 * (conj (u l z) * A.f l z).re)
        ≤ ∑ l, (K1 * h⁻¹ ^ 2 * (∫ z, F1 l z) + ∫ z, F2 l z) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← integral_const_mul, ← integral_add ((i1 l).const_mul _) (i2 l)]
      exact int_le_of_le (((i1 l).const_mul _).add (i2 l))
        (fun z => add_nonneg (mul_nonneg (mul_nonneg hK10 (sq_nonneg _)) (n1 l z)) (n2 l z))
        (hpt l)
    have e1 : ∑ l, ∫ z, F1 l z = M := by
      rw [hM]
      exact Finset.sum_congr rfl fun l _ => integral_indicator hS
    have e2 : ∑ l, ∫ z, F2 l z = mass A.f (pairJ ρ n) :=
      Finset.sum_congr rfl fun l _ => integral_indicator hJ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2] at h1
    have hn1 : 0 ≤ ∑ l, ∑ i, ∫ z, ‖(pd v 0 i z : ℂ) * u l z + (v z : ℂ) * (A.h2 l).d 0 i z‖ ^ 2 :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => integral_nonneg fun z => sq_nonneg _
    have hn2 : 0 ≤ ∑ l, ∫ z, cou (z 0) * ‖w.w l z‖ ^ 2 :=
      Finset.sum_nonneg fun l _ => integral_nonneg fun z => by
        unfold cou
        positivity
    have := A.mass_f
    linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ => integral_nonneg fun z => sq_nonneg _
  have h5 := hsplit.trans hrhs
  have h6 : 0 ≤ h⁻¹ ^ 2 * M := mul_nonneg (sq_nonneg _) hM0
  nlinarith [sq_nonneg ε]

end Results.Wall.SS

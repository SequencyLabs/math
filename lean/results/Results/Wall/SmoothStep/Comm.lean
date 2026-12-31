import Results.Wall.SmoothStep.Fact

/-! The commutator terms of (13.4). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- Where `zet i` vanishes, so do its first and second derivatives. -/
theorem zet_zero_d (hρ : 0 < ρ) {I i : ℕ} (z : Pos (n + 2)) (hz : zet ρ I i z = 0)
    (k : Fin (n + 1)) (a : Fin 3) :
    pd (zet ρ I i) k.succ a z = 0 ∧ pd (pd (zet ρ I i) k.succ a) k.succ a z = 0 := by
  rw [zet_eq] at hz ⊢
  have ha : (i : ℝ) + 1 - ((I : ℝ) + 2) * lam2 ρ z ≤ 0 := Real.smoothTransition.zero_iff_nonpos.1 hz
  have d1 := flat_st.deriv_zero (Or.inl ha)
  have d2 := flat_st.deriv.deriv_zero (Or.inl ha)
  rw [pd_pd_cut hρ flat_st, pd_cut_succ hρ flat_st, d1, d2]
  simp

/-- Moving a factor `G` that does not see `x`, and lives where `Z' = 1`, through the pairing. -/
theorem move_cut {a : E3 → ℂ} (ha : MemLp a 2 volume) {h : ℝ} {G Z' : Pos (n + 2) → ℝ}
    (mG : Measurable G) {B : ℝ} (hB : ∀ z, |G z| ≤ B) (hGx : ∀ z x, G (Function.update z 0 x) = G z)
    (h1 : ∀ z, G z ≠ 0 → Z' z = 1) {X v U : Pos (n + 2) → ℂ} (hX : MemLp X 2 volume)
    (hv : MemLp v 2 volume) (mZ' : Measurable Z') (hZ' : ∀ z, |Z' z| ≤ 1)
    (hU : ten (bb h) (fun x => conj (a x)) (fun z => (Z' z : ℂ) * v z) =ᵐ[volume] U) :
    ∫ z, conj ((G z : ℂ) * ten a (bb h) X z) * v z = ∫ z, conj (X z) * ((G z : ℂ) * U z) := by
  have hZv : MemLp (fun z => (Z' z : ℂ) * v z) 2 volume := memLp_rmul mZ' hZ' hv
  have hGv : MemLp (fun z => (G z : ℂ) * ((Z' z : ℂ) * v z)) 2 volume := memLp_rmul mG hB hZv
  have e1 : ∫ z, conj ((G z : ℂ) * ten a (bb h) X z) * v z
      = ∫ z, conj (ten a (bb h) X z) * ((G z : ℂ) * ((Z' z : ℂ) * v z)) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : G z = 0
    · simp [hz]
    · simp only [h1 z hz, Complex.ofReal_one, one_mul, map_mul, Complex.conj_ofReal]
      ring
  rw [e1, pair_move ha (memLp_bb h) (conj_bb h) hX hGv]
  refine integral_congr_ae ?_
  filter_upwards [hU] with z hz
  rw [ten_mul (F := fun y => (G y : ℂ))
    (fun z x => by simp only [hGx]) (fun y => (Z' y : ℂ) * v y), hz]

/-- The commutator terms are small. -/
theorem comm_bound (hρ : 0 < ρ) (hR : 6 * ρ ≤ R) {I i : ℕ} (hi : i ≤ I)
    {G L N κ T : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hgr : ∀ z : Pos (n + 2), gradSq (zet ρ I i) z ≤ G)
    (hlap : ∀ z : Pos (n + 2), |lap (zet ρ I i) z| ≤ L * nn R z)
    (Ξ : ZState r n) (hΞ : Ξ.nrm R ≤ N ^ 2) {U : Lab r n → Pos (n + 2) → ℂ}
    (hU : ∀ l, MemLp (U l) 2 volume) (hUn : ∑ l, ∫ z, ‖U l z‖ ^ 2 ≤ (T * κ) ^ 2) :
    ‖(∑ l, ∫ z, conj (Ξ.w l z) * ((lap (zet ρ I i) z : ℂ) * U l z))
      + 2 * ∑ p : Lab r n × Fin 3 × Fin (n + 1), ((wt p.2.2.succ : ℝ) : ℂ)
          * ∫ z, conj (Ξ.g p.2.2 p.2.1 p.1 z) * ((pd (zet ρ I i) p.2.2.succ p.2.1 z : ℂ) * U p.1 z)‖
      ≤ (L + 2 * Real.sqrt G) * T * κ * N := by
  obtain ⟨sZ, _, _⟩ := zet_props hρ hi n
  obtain ⟨C, c1, c2, c3⟩ := pd_bounds sZ
  have p0 : ∀ (z : Pos (n + 2)) a, pd (zet ρ I i) 0 a z = 0 := fun z a => by
    rw [zet_eq]
    exact pd_cut_zero hρ flat_st z a
  set F : Lab r n → Pos (n + 2) → ℂ := fun l z => (nn R z : ℂ) * Ξ.w l z with hF
  set H : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((lap (zet ρ I i) z / nn R z : ℝ) : ℂ) * U l z with hH
  have nn0 : ∀ z : Pos (n + 2), 0 < nn R z := fun z => one_pos.trans_le (nn_bounds R z).1
  have mF : ∀ l, MemLp (F l) 2 volume := fun l =>
    memLp_rmul (measurable_nn R) (B := 1 + n) (fun z => by
      rw [abs_of_pos (nn0 z)]
      exact (nn_bounds R z).2) (Ξ.w_memLp l)
  have hq : ∀ z : Pos (n + 2), |lap (zet ρ I i) z / nn R z| ≤ L := by
    intro z
    rw [abs_div, abs_of_pos (nn0 z), div_le_iff₀ (nn0 z)]
    exact hlap z
  have mlap : Measurable (lap (zet ρ I i) : Pos (n + 2) → ℝ) := by
    have m : ∀ (k : Fin (n + 1)) (a : Fin 3),
        Measurable (pd (pd (zet ρ I i) k.succ a) k.succ a : Pos (n + 2) → ℝ) := fun k a =>
      (((c2 k.succ a).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have m' : ∀ k : Fin (n + 1), Measurable fun z : Pos (n + 2) =>
        ∑ a, pd (pd (zet ρ I i) k.succ a) k.succ a z := fun k =>
      Finset.measurable_sum _ fun a _ => m k a
    exact Finset.measurable_sum _ fun k _ => (m' k).const_mul _
  have mH : ∀ l, MemLp (H l) 2 volume := fun l =>
    memLp_rmul (mlap.div (measurable_nn R)) hq (hU l)
  -- the Laplacian term
  have A : ‖∑ l, ∫ z, conj (Ξ.w l z) * ((lap (zet ρ I i) z : ℂ) * U l z)‖ ≤ N * (L * (T * κ)) := by
    have e : ∀ l, ∫ z, conj (Ξ.w l z) * ((lap (zet ρ I i) z : ℂ) * U l z)
        = ∫ z, conj (F l z) * H l z := by
      intro l
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have : (nn R z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nn0 z).ne'
      simp only [hF, hH, map_mul, Complex.conj_ofReal, Complex.ofReal_div]
      field_simp
    simp only [e]
    have h1 : ∑ l, ∫ z, ‖F l z‖ ^ 2 ≤ N ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => integral_congr_ae
        (Eventually.of_forall fun z => ?_))) ((nn_le_nrm R Ξ).trans hΞ)
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nn0 z).le, mul_pow]
    have h2 : ∑ l, ∫ z, ‖H l z‖ ^ 2 ≤ (L * (T * κ)) ^ 2 := by
      have h3 : ∀ l, ∫ z, ‖H l z‖ ^ 2 ≤ L ^ 2 * ∫ z, ‖U l z‖ ^ 2 := by
        intro l
        rw [← integral_const_mul]
        refine integral_mono (sq_int (mH l)) ((sq_int (hU l)).const_mul _) fun z => ?_
        simp only [hH, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hq z) 2) (sq_nonneg _)
      refine (Finset.sum_le_sum fun l _ => h3 l).trans ?_
      rw [← Finset.mul_sum, mul_pow L]
      exact mul_le_mul_of_nonneg_left hUn (sq_nonneg _)
    have h4 := sum_cs1 F H mF mH h1 h2
    rwa [Real.sqrt_sq hN, Real.sqrt_sq (mul_nonneg hL (mul_nonneg hT hκ))] at h4
  -- the gradient term
  have B : ‖∑ p : Lab r n × Fin 3 × Fin (n + 1), ((wt p.2.2.succ : ℝ) : ℂ)
        * ∫ z, conj (Ξ.g p.2.2 p.2.1 p.1 z)
          * ((pd (zet ρ I i) p.2.2.succ p.2.1 z : ℂ) * U p.1 z)‖
      ≤ N * (Real.sqrt G * (T * κ)) := by
    set S : Fin (n + 1) → Fin 3 → Set (Pos (n + 2)) := fun j a =>
      {z | pd (zet ρ I i) j.succ a z ≠ 0} with hS
    have mpd : ∀ (j : Fin (n + 1)) (a : Fin 3), Measurable (pd (zet ρ I i) j.succ a :
        Pos (n + 2) → ℝ) := fun j a => (c2 j.succ a).continuous.measurable
    have mS : ∀ j a, MeasurableSet (S j a) := fun j a =>
      (mpd j a (measurableSet_singleton 0)).compl
    set F' : Lab r n × Fin 3 × Fin (n + 1) → Pos (n + 2) → ℂ := fun p =>
      (S p.2.2 p.2.1).indicator (Ξ.g p.2.2 p.2.1 p.1) with hF'
    set H' : Lab r n × Fin 3 × Fin (n + 1) → Pos (n + 2) → ℂ := fun p z =>
      (pd (zet ρ I i) p.2.2.succ p.2.1 z : ℂ) * U p.1 z with hH'
    have mF' : ∀ p, MemLp (F' p) 2 volume := fun p =>
      (Ξ.g_memLp _ _ _).indicator (mS p.2.2 p.2.1).nullMeasurableSet
    have mH' : ∀ p, MemLp (H' p) 2 volume := fun p =>
      memLp_rmul (mpd _ _) (c1 _ _) (hU _)
    have e : ∀ p : Lab r n × Fin 3 × Fin (n + 1), ∫ z, conj (Ξ.g p.2.2 p.2.1 p.1 z)
          * ((pd (zet ρ I i) p.2.2.succ p.2.1 z : ℂ) * U p.1 z)
        = ∫ z, conj (F' p z) * H' p z := by
      intro p
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ S p.2.2 p.2.1
      · simp only [hF', hH', Set.indicator_of_mem hz]
      · have h0 : pd (zet ρ I i) p.2.2.succ p.2.1 z = 0 := not_not.1 hz
        simp [hH', h0]
    simp only [e]
    have split : ∀ f : Lab r n × Fin 3 × Fin (n + 1) → ℝ,
        ∑ p, f p = ∑ l, ∑ a, ∑ j, f (l, a, j) := fun f => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun l _ => by rw [Fintype.sum_prod_type]
    have h1 : ∑ p : Lab r n × Fin 3 × Fin (n + 1), wt p.2.2.succ * ∫ z, ‖F' p z‖ ^ 2 ≤ N ^ 2 := by
      refine le_trans ?_ ((nkin_le_nrm R Ξ).trans hΞ)
      rw [split]
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => ?_
      rw [Fin.sum_univ_succ]
      have w1 : ∀ j : Fin (n + 1), wt j.succ ≤ 1 := fun j =>
        (wt_succ_pos j).2.trans (by norm_num)
      refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
      · refine (mul_le_of_le_one_left (integral_nonneg fun z => sq_nonneg _) (w1 0)).trans ?_
        refine integral_mono (sq_int (mF' _)) (sq_int (Ξ.g_memLp _ _ _)) fun z => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
      · refine (mul_le_of_le_one_left (integral_nonneg fun z => sq_nonneg _) (w1 _)).trans ?_
        have mB : MeasurableSet {z : Pos (n + 2) | spec z k ∈ Metric.ball (0 : E3) R} :=
          (show Measurable fun z : Pos (n + 2) => spec z k from
            measurable_pi_apply k.succ.succ) Metric.isOpen_ball.measurableSet
        have i2 : Integrable fun z : Pos (n + 2) =>
            (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z k)
              * ‖Ξ.g k.succ a l z‖ ^ 2 := by
          refine ((sq_int (Ξ.g_memLp k.succ a l)).indicator mB).congr
            (Eventually.of_forall fun z => ?_)
          dsimp only
          by_cases hz : spec z k ∈ Metric.ball (0 : E3) R
          · rw [Set.indicator_of_mem (show z ∈ {z : Pos (n + 2) | spec z k ∈ Metric.ball 0 R}
              from hz), Set.indicator_of_mem hz, one_mul]
          · rw [Set.indicator_of_notMem (show z ∉ {z : Pos (n + 2) | spec z k ∈ Metric.ball 0 R}
              from hz), Set.indicator_of_notMem hz, zero_mul]
        refine integral_mono (sq_int (mF' _)) i2 fun z => ?_
        by_cases hz : z ∈ S k.succ a
        · have hz' : pd (zet ρ I i) k.succ.succ a z ≠ 0 := hz
          rw [zet_eq] at hz'
          have h5 := pd_cut_near hρ flat_st hR z k a hz'
          have h6 : spec z k ∈ Metric.ball (0 : E3) R := by simpa using h5
          simp only [hF', Set.indicator_of_mem hz, Set.indicator_of_mem h6, one_mul, le_refl]
        · simp only [hF', Set.indicator_of_notMem hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    have h2 : ∑ p : Lab r n × Fin 3 × Fin (n + 1), wt p.2.2.succ * ∫ z, ‖H' p z‖ ^ 2
        ≤ (Real.sqrt G * (T * κ)) ^ 2 := by
      have h3 : ∀ l, ∑ a, ∑ j : Fin (n + 1), wt j.succ * ∫ z, ‖H' (l, a, j) z‖ ^ 2
          ≤ G * ∫ z, ‖U l z‖ ^ 2 := by
        intro l
        have i1 : ∀ (a : Fin 3) (j : Fin (n + 1)),
            Integrable fun z => wt j.succ * ‖H' (l, a, j) z‖ ^ 2 := fun a j =>
          (sq_int (mH' _)).const_mul _
        have e2 : ∑ a, ∑ j : Fin (n + 1), wt j.succ * ∫ z, ‖H' (l, a, j) z‖ ^ 2
            = ∫ z, ∑ a, ∑ j : Fin (n + 1), wt j.succ * ‖H' (l, a, j) z‖ ^ 2 := by
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => i1 a j]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun j _ => i1 a j]
          exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        rw [e2, ← integral_const_mul]
        refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _
          fun j _ => i1 a j) ((sq_int (hU l)).const_mul _) fun z => ?_
        have e3 : ∑ a, ∑ j : Fin (n + 1), wt j.succ * ‖H' (l, a, j) z‖ ^ 2
            = gradSq (zet ρ I i) z * ‖U l z‖ ^ 2 := by
          rw [gradSq_split z (p0 z), Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hH', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        dsimp only
        rw [e3]
        exact mul_le_mul_of_nonneg_right (hgr z) (sq_nonneg _)
      rw [split]
      refine (Finset.sum_le_sum fun l _ => h3 l).trans ?_
      rw [← Finset.mul_sum, mul_pow (Real.sqrt G), Real.sq_sqrt hG]
      exact mul_le_mul_of_nonneg_left hUn hG
    have h4 := sum_cs Finset.univ (fun p : Lab r n × Fin 3 × Fin (n + 1) => wt p.2.2.succ) F' H'
      (fun p _ => (wt_succ_pos _).1.le) (fun p _ => mF' p) (fun p _ => mH' p) h1 h2
    rwa [Real.sqrt_sq hN, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hT hκ))] at h4
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, h2]
  nlinarith

end Results.Wall.SS

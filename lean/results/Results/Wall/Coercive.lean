import Results.Wall.Coercive.Prep

/-! Package A29: Lemma 7.1 (ii) and (7.1). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Coercive

/-! ### The comparison Hamiltonian -/

/-- The coefficient of the comparison Hamiltonian: `1/2` in `D`, `1` outside `2D`. -/
def coef (P : Par) (x : E3) : ℝ := (1 + chi0 P.R x) / 2

/-- The coefficient is smooth. -/
theorem coef_smooth (P : Par) : ContDiff ℝ ∞ (coef P) := by
  unfold coef chi0
  exact (contDiff_const.add (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))).div_const _

/-- The coefficient is at least one half. -/
theorem coef_ge (P : Par) (x : E3) : 1 / 2 ≤ coef P x := by
  have : 0 ≤ chi0 P.R x := Real.smoothTransition.nonneg _
  unfold coef
  linarith

/-- The coefficient is at most one. -/
theorem coef_le (P : Par) (x : E3) : coef P x ≤ 1 := by
  have : chi0 P.R x ≤ 1 := Real.smoothTransition.le_one _
  unfold coef
  linarith

/-- The radius of `D` is positive. -/
theorem R_pos (P : Par) : 0 < P.R := by
  have := P.s1
  unfold Par.R
  linarith

/-- The coefficient is one half in `D`. -/
theorem coef_in (P : Par) {x : E3} (hx : ‖x‖ < P.R) : coef P x = 1 / 2 := by
  have : chi0 P.R x = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
    linarith
  rw [coef, this, add_zero]

/-- The coefficient is one outside `2D`. -/
theorem coef_out (P : Par) {x : E3} (hx : 2 * P.R ≤ ‖x‖) : coef P x = 1 := by
  have hR := R_pos P
  have : chi0 P.R x = 1 := by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * P.R) hx 2
    nlinarith
  rw [coef, this]
  norm_num

/-- The interaction with the repulsion of close pairs in `D` lowered by `κ`. -/
def inter (P : Par) (κ : ℝ) (x y : E3) : ℝ := cou (x - y) - κ * close P x y

/-- The comparison Hamiltonian of a situation. -/
def adm (P : Par) {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : ∀ x : E3, x ≠ 0 → ‖x‖ ≤ P.σ.η / 2 → P.σ.g x + 2 * κ ≤ cou x) (S : Sit P) : Adm P where
  mol := S.mol
  charge := S.mem.charge_le
  sepa := S.mem.separated
  α := coef P
  α_smooth := coef_smooth P
  α_ge := coef_ge P
  α_le := coef_le P
  G := inter P κ
  G_meas := by
    have hc : Measurable fun u : E3 × E3 => cou (u.1 - u.2) :=
      measurable_const.div (measurable_fst.sub measurable_snd).norm
    exact hc.sub (measurable_const.mul (measurable_close P measurable_fst measurable_snd))
  G_symm x y := by
    unfold inter cou
    rw [norm_sub_rev, close_symm]
  G_ge x y hxy := by
    have h0 : x - y ≠ 0 := sub_ne_zero.2 hxy
    unfold inter
    by_cases h : (x, y) ∈ closeSet P
    · have e : close P x y = 1 := Set.indicator_of_mem h _
      have := hg _ h0 h.2.2
      rw [e]
      linarith
    · have e : close P x y = 0 := Set.indicator_of_notMem h _
      rw [e, mul_zero, sub_zero]
      exact P.σ.g_le h0
  G_le x y _ := sub_le_self _ (mul_nonneg hκ (close_nonneg P x y))
  γ := S.γ
  γ0 := S.γ0
  γ1 := S.γ1.trans (by norm_num)
  W := S.W
  extra := none

/-- The potential of the comparison Hamiltonian. -/
theorem adm_V (P : Par) {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : ∀ x : E3, x ≠ 0 → ‖x‖ ≤ P.σ.η / 2 → P.σ.g x + 2 * κ ≤ cou x) (S : Sit P) (m : ℕ)
    (x : Pos m) : ((adm P hκ hg S).ham m).V x = coulomb S.mol m x - κ / 2 * pairs P x := by
  have e : ((adm P hκ hg S).ham m).V x = -(∑ i, npot cou S.mol (x i))
      + (∑ i, ∑ j with i < j, inter P κ (x i) (x j)) + nuclearRepulsion S.mol + 0 := rfl
  have e1 : ∑ i, npot cou S.mol (x i)
      = ∑ j : Fin m, ∑ l : Fin S.mol.M, (S.mol.charge l : ℝ) / ‖x j - S.mol.pos l‖ := by
    simp only [npot, cou, mul_one_div]
  have e2 : ∑ i, ∑ j with i < j, inter P κ (x i) (x j)
      = (∑ i, ∑ j with i < j, 1 / ‖x i - x j‖) - κ * ∑ i, ∑ j with i < j, close P (x i) (x j) := by
    simp only [inter, cou, Finset.sum_sub_distrib, Finset.mul_sum]
  have e3 : pairs P x = 2 * ∑ i, ∑ j with i < j, close P (x i) (x j) :=
    sum_ne_eq_two_mul _ fun i j => close_symm P _ _
  rw [e, e1, e2, e3]
  unfold D69N.coulomb
  ring

/-! ### The difference of the energies -/

/-- The kinetic energy which the comparison Hamiltonian gives away. -/
def excess (α : E3 → ℝ) {n : ℕ} (Φ : H1State n) : ℝ :=
  ∑ s, ∑ j, ∑ a, ∫ x, (1 - α (x j)) / 2 * ‖Φ.grad j a s x‖ ^ 2

/-- The energy as three real terms. -/
theorem en_eq {n : ℕ} (h : Ham n) (Φ : H1State n) :
    h.en Φ = (∑ s, ∑ j, ∑ a, ∫ x, h.α (x j) / 2 * ‖Φ.grad j a s x‖ ^ 2) + avg h.V Φ.ψ
      + (inner ℂ Φ.toL2 (h.B Φ.toL2) : ℂ).re := by
  have key : ∀ (c : ℝ) (z : ℂ), (c : ℂ) * (conj z * z) = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro c z
    rw [Complex.conj_mul']
    push_cast
    ring
  unfold Ham.en Ham.form avg
  simp only [key, integral_complex_ofReal, Complex.add_re, Complex.re_sum, Complex.ofReal_re]

/-- `H'` is the comparison Hamiltonian plus two nonnegative terms. -/
theorem en_diff (P : Par) {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : ∀ x : E3, x ≠ 0 → ‖x‖ ≤ P.σ.η / 2 → P.σ.g x + 2 * κ ≤ cou x) (S : Sit P) (m : ℕ)
    (Φ : H1State m) : (S.ham m).en Φ
      = ((adm P hκ hg S).ham m).en Φ + excess (coef P) Φ + κ / 2 * avg (pairs P) Φ.ψ := by
  have hkin : (∑ s, ∑ j, ∑ a, ∫ x : Pos m, (1 : ℝ) / 2 * ‖Φ.grad j a s x‖ ^ 2)
      = (∑ s, ∑ j, ∑ a, ∫ x : Pos m, coef P (x j) / 2 * ‖Φ.grad j a s x‖ ^ 2)
        + excess (coef P) Φ := by
    unfold excess
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    have hm : Measurable fun x : Pos m => coef P (x j) :=
      (coef_smooth P).continuous.measurable.comp (measurable_pi_apply j)
    have i1 : Integrable fun x : Pos m => coef P (x j) / 2 * ‖Φ.grad j a s x‖ ^ 2 :=
      integrable_weight (Φ.grad_memLp j a s) (hm.div_const 2) (C := 1) fun x => by
        have h1 := coef_ge P (x j)
        have h2 := coef_le P (x j)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have i2 : Integrable fun x : Pos m => (1 - coef P (x j)) / 2 * ‖Φ.grad j a s x‖ ^ 2 :=
      integrable_weight (Φ.grad_memLp j a s) ((hm.const_sub 1).div_const 2) (C := 1)
        fun x => by
          have h1 := coef_ge P (x j)
          have h2 := coef_le P (x j)
          rw [abs_of_nonneg (by linarith)]
          linarith
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      ring)
  have hpot : avg (coulomb S.mol m) Φ.ψ
      = avg ((adm P hκ hg S).ham m).V Φ.ψ + κ / 2 * avg (pairs P) Φ.ψ := by
    unfold avg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have i1 : Integrable fun x : Pos m => coulomb S.mol m x * ‖Φ.ψ s x‖ ^ 2 :=
      Φ.integrable_coulomb_mul S.mol s
    have i2 : Integrable fun x : Pos m => pairs P x * ‖Φ.ψ s x‖ ^ 2 :=
      integrable_bdd Φ (measurable_pairs P) (C := (m : ℝ) * m) (fun x => by
        rw [abs_of_nonneg (pairs_nonneg P x)]
        exact pairs_le P x) s
    have e : ∀ x : Pos m, ((adm P hκ hg S).ham m).V x * ‖Φ.ψ s x‖ ^ 2
        = coulomb S.mol m x * ‖Φ.ψ s x‖ ^ 2 - κ / 2 * (pairs P x * ‖Φ.ψ s x‖ ^ 2) := by
      intro x
      rw [adm_V]
      ring
    simp only [e]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
    ring
  have hS : (S.ham m).en Φ = (∑ s, ∑ j, ∑ a, ∫ x : Pos m, (1 : ℝ) / 2 * ‖Φ.grad j a s x‖ ^ 2)
      + avg (coulomb S.mol m) Φ.ψ
      + (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.tot m) Φ.toL2) : ℂ).re := en_eq (S.ham m) Φ
  have hA : ((adm P hκ hg S).ham m).en Φ
      = (∑ s, ∑ j, ∑ a, ∫ x : Pos m, coef P (x j) / 2 * ‖Φ.grad j a s x‖ ^ 2)
      + avg ((adm P hκ hg S).ham m).V Φ.ψ
      + (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.tot m) Φ.toL2) : ℂ).re :=
    en_eq ((adm P hκ hg S).ham m) Φ
  rw [hS, hA, hkin, hpot]
  ring

/-- The excess is at least a quarter of the kinetic energy in `D`. -/
theorem kinOn_le_excess (P : Par) {m : ℕ} (Φ : H1State m) :
    1 / 4 * kinOn P.D Φ ≤ excess (coef P) Φ := by
  unfold kinOn excess
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← integral_const_mul]
  have hm : Measurable fun x : Pos m => coef P (x j) :=
    (coef_smooth P).continuous.measurable.comp (measurable_pi_apply j)
  refine integral_mono ((integrable_kinOn Φ (U := P.D) measurableSet_ball s j a).const_mul _)
    (integrable_weight (Φ.grad_memLp j a s) ((hm.const_sub 1).div_const 2) (C := 1)
      fun x => by
        have h1 := coef_ge P (x j)
        have h2 := coef_le P (x j)
        rw [abs_of_nonneg (by linarith)]
        linarith) fun x => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hx : x j ∈ P.D
  · rw [Set.indicator_of_mem hx, coef_in P (mem_ball_zero_iff.1 hx)]
    norm_num
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have := coef_le P (x j)
    linarith

/-- The excess is at most a quarter of the kinetic energy in `2D`. -/
theorem excess_le_kinOn (P : Par) {m : ℕ} (Φ : H1State m) :
    excess (coef P) Φ ≤ 1 / 4 * kinOn (Metric.ball 0 (2 * P.R)) Φ := by
  unfold kinOn excess
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← integral_const_mul]
  have hm : Measurable fun x : Pos m => coef P (x j) :=
    (coef_smooth P).continuous.measurable.comp (measurable_pi_apply j)
  refine integral_mono
    (integrable_weight (Φ.grad_memLp j a s) ((hm.const_sub 1).div_const 2) (C := 1)
      fun x => by
        have h1 := coef_ge P (x j)
        have h2 := coef_le P (x j)
        rw [abs_of_nonneg (by linarith)]
        linarith)
    ((integrable_kinOn Φ (U := Metric.ball 0 (2 * P.R)) measurableSet_ball s j a).const_mul _)
    fun x => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hx : x j ∈ Metric.ball (0 : E3) (2 * P.R)
  · rw [Set.indicator_of_mem hx]
    have := coef_ge P (x j)
    linarith
  · rw [Set.indicator_of_notMem hx, mul_zero,
      coef_out P (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h))]
    norm_num

/-- `H'` is nice. -/
theorem sit_ham_nice (P : Par) (S : Sit P) (m : ℕ) : (S.ham m).Nice :=
  molHam_nice S.mol (IsSelfAdjoint.smul (Complex.conj_ofReal _)
    (isSelfAdjoint_sum _ fun j _ => S.W.sa j m))

/-- A vector paired with itself gives its norm. -/
theorem inner_self_toL2 {n : ℕ} (Φ : H1State n) :
    (inner ℂ Φ.toL2 Φ.toL2 : ℂ) = (Φ.normSq : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ← Φ.norm_toL2_sq]
  norm_cast

/-- The norm of a state is nonnegative. -/
theorem normSq_nonneg {n : ℕ} (Φ : H1State n) : 0 ≤ Φ.normSq := by
  rw [← Φ.norm_toL2_sq]
  exact sq_nonneg _

end Coercive

open Coercive

/-- The comparison Hamiltonian of Lemma 7.1 (ii). -/
theorem exists_adm (P : Par) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ S : Sit P, ∃ A : Adm P,
    A.extra = none ∧ A.mol = S.mol ∧ S.E ≤ (A.ham (S.n + 2)).inf + C ∧
      ∀ (m : ℕ) (Φ : H1State m),
        (A.ham m).en Φ + c * (kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ)
          ≤ (S.ham m).en Φ + C * Φ.normSq := by
  obtain ⟨κ, hκ, hg⟩ := P.σ.exists_kappa
  obtain ⟨CL, hCL, hlb⟩ := local_bounds P hκ
  obtain ⟨M, hM, hpig⟩ := exists_cnt_sq_le P
  obtain ⟨t, ht⟩ := exists_unit_cover (2 * P.R)
  set c := min (1 / 4) (κ / (4 * M)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  set CE := 1 + 1 / 4 * (t.card * CL) + κ / 2 * CL with hCE
  have hCE0 : 0 ≤ CE := by positivity
  refine ⟨c, CE + c * M ^ 2, hc0, by positivity, fun S => ?_⟩
  set A := adm P hκ.le hg S with hA
  have hcM : 0 ≤ c * M ^ 2 := by positivity
  refine ⟨A, rfl, rfl, ?_, fun m Φ => ?_⟩
  · -- the ground state energy, tested on an almost-eigenvector of `A`
    have hN := A.ham_nice (S.n + 2)
    have hξ : (0 : ℝ) < 1 / (((S.n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hξ1 : 1 / (((S.n + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ((S.n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨ε, hε, hpur⟩ := hN.purify hξ
    obtain ⟨Φ₀, hΦ₀, hΦ₀e⟩ := hN.exists_near hε
    obtain ⟨ψ, ζ, hψ, heq, hζ, -, -⟩ := hpur 1 (fun _ => Φ₀)
      (by simpa only [Fin.sum_univ_one] using hΦ₀) (by simpa only [Fin.sum_univ_one] using hΦ₀e)
    rw [Fin.sum_univ_one] at hψ hζ
    set φ := ψ 0 with hφ
    set ξ := 1 / (((S.n + 1 : ℕ) : ℝ) + 1) with hξdef
    have hφL : ‖φ.toL2‖ = 1 := by
      have h := φ.norm_toL2_sq
      rw [hψ] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    have hζL : ‖(ζ 0).toL2‖ ≤ ξ := by
      refine le_of_sq_le_sq ?_ hξ.le
      rw [(ζ 0).norm_toL2_sq]
      exact hζ
    have hal : ∀ v : H1State (S.n + 1 + 1), ‖(A.ham (S.n + 1 + 1)).form v φ
        - ((A.ham (S.n + 1 + 1)).inf : ℂ) * inner ℂ v.toL2 φ.toL2‖ ≤ ξ * ‖v.toL2‖ := by
      intro v
      have h := heq 0 v
      refine (congrArg norm h).le.trans ((norm_inner_le_norm _ _).trans ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hζL (norm_nonneg _)
    obtain ⟨hloc, hpairs⟩ := hlb A rfl (fun x y hxy hx hy hxy' => by
      have e : close P x y = 1 := Set.indicator_of_mem (show (x, y) ∈ closeSet P from
        ⟨hx, hy, hxy'⟩) _
      have h2 := hg _ (sub_ne_zero.2 hxy) hxy'
      change P.σ.g (x - y) + κ ≤ cou (x - y) - κ * close P x y
      rw [e]
      linarith) (S.n + 1) φ hψ hal
    have hen : (A.ham (S.n + 2)).en φ ≤ (A.ham (S.n + 2)).inf + 1 := by
      have h := heq 0 φ
      rw [inner_self_toL2, hψ, Complex.ofReal_one, mul_one] at h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, Complex.ofReal_re] at h'
      have h1 : (inner ℂ φ.toL2 (ζ 0).toL2 : ℂ).re ≤ 1 := by
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        rw [hφL, one_mul]
        exact hζL.trans hξ1
      unfold Ham.en
      linarith
    have hkin : kinOn (Metric.ball 0 (2 * P.R)) φ ≤ t.card * CL := by
      refine (kinOn_le_sum φ measurableSet_ball t ht).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 := hloc z
      have h2 : 0 ≤ avg (cnt (Metric.ball z 1)) φ.ψ :=
        avg_nonneg _ fun x => (cnt_bounds _ (n := S.n + 1 + 1) x).1
      linarith
    have hP : avg (pairs P) φ.ψ ≤ CL := hpairs
    have hS : S.E ≤ (S.ham (S.n + 2)).en φ := by
      have h := (sit_ham_nice P S (S.n + 2)).inf_le φ
      rw [show φ.normSq = 1 from hψ, mul_one] at h
      exact h
    have hd : (S.ham (S.n + 2)).en φ = (A.ham (S.n + 2)).en φ + excess (coef P) φ
        + κ / 2 * avg (pairs P) φ.ψ := en_diff P hκ.le hg S (S.n + 2) φ
    have hex : excess (coef P) φ ≤ 1 / 4 * kinOn (Metric.ball 0 (2 * P.R)) φ :=
      excess_le_kinOn P φ
    have hP' := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ κ / 2)
    have hfin : S.E ≤ (A.ham (S.n + 2)).inf + CE := by
      rw [hCE]
      linarith
    linarith
  · -- the form inequality
    have hd := en_diff P hκ.le hg S m Φ
    rw [← hA] at hd
    have h1 := kinOn_le_excess P Φ
    have h2 := avg_cnt_sq_le P (hpig m) Φ
    have h3 : 0 ≤ avg (pairs P) Φ.ψ := avg_nonneg _ fun x => pairs_nonneg P x
    have h4 := kinOn_nonneg P.D Φ
    have h5 : c * kinOn P.D Φ ≤ 1 / 4 * kinOn P.D Φ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h4
    have h6 : c * (2 * M) ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4) (κ / (4 * M)))
        (by positivity : (0 : ℝ) ≤ 2 * M)
      rw [← hc] at this
      refine this.trans_eq ?_
      field_simp
      ring
    have h7 := mul_le_mul_of_nonneg_left h2 hc0.le
    have h8 := mul_le_mul_of_nonneg_right h6 h3
    have h9 := mul_nonneg hCE0 (normSq_nonneg Φ)
    nlinarith

/-- (7.1). -/
theorem coercive (P : Par) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : Sit P) (Φ : H1State (S.n + 2)),
    c * (kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ)
      ≤ (S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + C * Φ.normSq := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_adm P
  refine ⟨c, 2 * C, hc, by positivity, fun S Φ => ?_⟩
  obtain ⟨A, -, -, hE, hA⟩ := h S
  have h1 := hA _ Φ
  have h2 := (A.ham_nice (S.n + 2)).inf_le Φ
  have h3 := mul_le_mul_of_nonneg_right hE (normSq_nonneg Φ)
  linarith

/-- `⟨H' - E'⟩_ψ ≤ ξ`, so the state of the situation has bounded local quantities. -/
theorem sit_bounds (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Sit P,
    ∑ a, (kinOn P.D (S.ψ a) + avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ) ≤ C ∧
      ∑ a, avg (fun x => cnt P.D x ^ 2) (S.ζ a).ψ ≤ C * S.ξ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := coercive P
  refine ⟨(1 + C) / c, by positivity, fun S => ?_⟩
  have hψζ : ∑ a, (S.ζ a).normSq ≤ 1 := S.ζ1.trans (pow_le_one₀ S.ξ0 S.ξ1)
  have hψ : ∀ a, (S.ham (S.n + 2)).en (S.ψ a) - S.E * (S.ψ a).normSq
      ≤ ((S.ψ a).normSq + (S.ζ a).normSq) / 2 := by
    intro a
    have e : (S.ham (S.n + 2)).form (S.ψ a) (S.ψ a)
        - (S.E : ℂ) * inner ℂ (S.ψ a).toL2 (S.ψ a).toL2
        = inner ℂ (S.ψ a).toL2 (S.ζ a).toL2 := S.eq a (S.ψ a)
    rw [inner_self_toL2] at e
    have e' := congrArg Complex.re e
    rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at e'
    have h1 : (inner ℂ (S.ψ a).toL2 (S.ζ a).toL2 : ℂ).re
        ≤ ((S.ψ a).normSq + (S.ζ a).normSq) / 2 := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [← (S.ψ a).norm_toL2_sq, ← (S.ζ a).norm_toL2_sq]
      nlinarith [sq_nonneg (‖(S.ψ a).toL2‖ - ‖(S.ζ a).toL2‖)]
    unfold Ham.en
    linarith
  constructor
  · rw [le_div_iff₀ hc, mul_comm, Finset.mul_sum]
    calc ∑ a, c * (kinOn P.D (S.ψ a) + avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ)
        ≤ ∑ a, (((S.ψ a).normSq + (S.ζ a).normSq) / 2 + C * (S.ψ a).normSq) :=
          Finset.sum_le_sum fun a _ =>
            (h S (S.ψ a)).trans (add_le_add (hψ a) le_rfl)
      _ = (∑ a, (S.ψ a).normSq + ∑ a, (S.ζ a).normSq) / 2 + C * ∑ a, (S.ψ a).normSq := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 1 + C := by
          rw [S.unit]
          linarith
  · have hz : ∀ a, c * avg (fun x => cnt P.D x ^ 2) (S.ζ a).ψ
        ≤ ((S.ham (S.n + 2)).en (S.ζ a) - S.E * (S.ζ a).normSq) + C * (S.ζ a).normSq := by
      intro a
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (h S (S.ζ a))
      exact le_add_of_nonneg_left (kinOn_nonneg _ _)
    have h2 : ∑ a, ((S.ham (S.n + 2)).en (S.ζ a) - S.E * (S.ζ a).normSq) ≤ S.ξ ^ 2 := S.ζ2
    have h3 : c * ∑ a, avg (fun x => cnt P.D x ^ 2) (S.ζ a).ψ ≤ (1 + C) * S.ξ ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun a _ => hz a).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left S.ζ1 hC
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact h3

end Results.Wall

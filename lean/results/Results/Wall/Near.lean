import Results.Wall.Stability
import Results.Wall.Near.Cutoff
import D69N.Route.BranchInequalityAuxMean

/-! Package A11: electrons stay near the nuclei. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace NearAux

/-- A bounded measurable function times `|ψ|²` is integrable. -/
theorem integrable_weight {n : ℕ} (Φ : H1State n) (s : Spin n) {F : Pos n → ℝ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) :
    Integrable fun x => F x * ‖Φ.ψ s x‖ ^ 2 :=
  ((Φ.ψ_memLp s).integrable_norm_pow two_ne_zero).bdd_mul (c := B) hF.aestronglyMeasurable
    (Eventually.of_forall fun x => hB x)

/-- The number of electrons in a measurable set is measurable. -/
theorem measurable_cnt' {U : Set E3} (hU : MeasurableSet U) (n : ℕ) :
    Measurable fun x : Pos n => cnt U x := by
  unfold cnt
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_pi_apply i)

/-- The number of electrons in `U` is at most the number of electrons. -/
theorem abs_cnt_le (U : Set E3) {n : ℕ} (x : Pos n) : |cnt U x| ≤ n := by
  unfold cnt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_) (by simp)
  by_cases h : x i ∈ U <;> simp [h]

/-- `𝔻` is continuous. -/
theorem continuous_dd (σ : Smear) (mol : Molecule) (n : ℕ) :
    Continuous fun x : Pos n => dd σ mol x := by
  have hg : Continuous σ.g := σ.g_smooth.continuous
  unfold dd npot
  fun_prop

/-- `𝔻` is bounded. -/
theorem exists_dd_bound (σ : Smear) (mol : Molecule) (n : ℕ) :
    ∃ B : ℝ, ∀ x : Pos n, |dd σ mol x| ≤ B := by
  have hg : ∀ y, |σ.g y| ≤ σ.g 0 := fun y => by
    rw [abs_of_nonneg (σ.g_bounds y).1]
    exact (σ.g_bounds y).2
  have hn : ∀ z, |npot σ.g mol z| ≤ ∑ m, (mol.charge m : ℝ) * σ.g 0 := fun z => by
    unfold npot
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hg _) (Nat.cast_nonneg _)
  set P := ∑ m, (mol.charge m : ℝ) * σ.g 0 with hP
  refine ⟨(∑ _i : Fin n, ∑ _j : Fin n, σ.g 0) + 2 * (∑ _i : Fin n, P)
    + |∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l)|, fun x => ?_⟩
  unfold dd
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hg _)
  · rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hn _)

/-- The short repulsion has a nonnegative mean. -/
theorem avg_vshort_nonneg (σ : Smear) {n : ℕ} (ψ : Wavefn n) : 0 ≤ avg (vshort σ) ψ := by
  refine Finset.sum_nonneg fun s _ => integral_nonneg_of_ae ?_
  filter_upwards [D69N.M5.ae_injective n] with x hx
  refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_) (sq_nonneg _)
  have hij : i < j := (Finset.mem_filter.1 hj).2
  have h : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij.ne)
  have h' := σ.g_le h
  unfold cou at h'
  unfold Smear.g0
  linarith

/-- The kinetic energy is nonnegative. -/
theorem kinetic_nonneg' {n : ℕ} (Φ : H1State n) : 0 ≤ Φ.kinetic :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

/-- `𝔻` is the Coulomb form of the electrons and the negative nuclear charges together. -/
theorem sum_eq_dd (σ : Smear) (mol : Molecule) {n : ℕ} (x : Pos n) :
    ∑ i : Fin (n + mol.M), ∑ j : Fin (n + mol.M),
      Fin.append (fun _ : Fin n => (1 : ℝ)) (fun m => -(mol.charge m : ℝ)) i
        * Fin.append (fun _ : Fin n => (1 : ℝ)) (fun m => -(mol.charge m : ℝ)) j
        * σ.g (Fin.append x mol.pos i - Fin.append x mol.pos j) = dd σ mol x := by
  have hcross : (∑ m, ∑ j, -(mol.charge m : ℝ) * σ.g (mol.pos m - x j))
      = -∑ i, npot σ.g mol (x i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold npot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← σ.g_neg, neg_sub, neg_mul]
  have hcross' : (∑ i, ∑ m, -(mol.charge m : ℝ) * σ.g (x i - mol.pos m))
      = -∑ i, npot σ.g mol (x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold npot
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => neg_mul _ _
  have hnuc : (∑ l, ∑ m, -(mol.charge l : ℝ) * -(mol.charge m : ℝ) * σ.g (mol.pos l - mol.pos m))
      = ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold npot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul, mul_one,
    Finset.sum_add_distrib]
  rw [hcross, hcross', hnuc]
  unfold dd
  ring

/-- The electrons beyond the support of the cut-off are controlled by `𝔻`. -/
theorem cnt_le (σ : Smear) (hη : σ.η ≤ 1) {Cd : ℝ}
    (hCd : ∀ (f : E3 → ℝ) (c : NNReal), LipschitzWith c f →
      HasCompactSupport f → ∀ (m : ℕ) (w : Fin m → ℝ) (x : Fin m → E3),
        (∑ i, w i * ∫ y, σ.ς y * f (x i - y)) ^ 2
          ≤ Cd * (∫ y, ‖fderiv ℝ f y‖ ^ 2) * ∑ i, ∑ j, w i * w j * σ.g (x i - x j))
    {mol : Molecule} {D : Set E3} (hnode : ∀ m, mol.pos m ∈ D)
    {f : E3 → ℝ} {c : NNReal} (hf : LipschitzWith c f) (hsupp : HasCompactSupport f)
    (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hone : ∀ x, Metric.infDist x D ≤ 1 → f x = 1)
    {R : ℝ} (hzero : ∀ x, R ≤ Metric.infDist x D → f x = 0)
    {Q I t : ℝ} {N : ℕ} (hQ : (N : ℝ) - Q ≤ ∑ m, (mol.charge m : ℝ))
    (hCd0 : 0 ≤ Cd) (hI : ∫ y, ‖fderiv ℝ f y‖ ^ 2 ≤ I) (ht : 0 < t) (x : Pos N) :
    cnt {y | R + 1 < Metric.infDist y D} x ≤ Q + Cd * I / (2 * t) + t / 2 * dd σ mol x := by
  set φ : E3 → ℝ := fun z => ∫ y, σ.ς y * f (z - y) with hφ
  have hς0 : ∀ y, 0 ≤ σ.ς y := by
    intro y
    rcases lt_or_ge ‖y‖ (σ.η / 2) with h | h
    · exact (σ.pos y h).le
    · exact (σ.zero y h).ge
  have hςi : Integrable σ.ς := by
    refine σ.smooth.continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) (σ.η / 2)) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hy (σ.zero y (not_le.1 h).le)
  have hint : ∀ z, Integrable fun y => σ.ς y * f (z - y) := by
    intro z
    refine hςi.mul_bdd (c := 1)
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
    exact (h01 _).2
  have hdist : ∀ z y : E3, ‖y‖ < σ.η / 2 →
      Metric.infDist (z - y) D ≤ Metric.infDist z D + 1 / 2 ∧
      Metric.infDist z D ≤ Metric.infDist (z - y) D + 1 / 2 := by
    intro z y hy
    have h1 := Metric.infDist_le_infDist_add_dist (s := D) (x := z - y) (y := z)
    have h2 := Metric.infDist_le_infDist_add_dist (s := D) (x := z) (y := z - y)
    have h3 : dist (z - y) z = ‖y‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have h4 : dist z (z - y) = ‖y‖ := by rw [dist_comm, h3]
    constructor <;> linarith
  -- the smeared cut-off
  have hφ1 : ∀ z, φ z ≤ 1 := by
    intro z
    rw [← σ.int]
    refine integral_mono (hint z) hςi fun y => ?_
    exact mul_le_of_le_one_right (hς0 y) (h01 _).2
  have hφnuc : ∀ m, φ (mol.pos m) = 1 := by
    intro m
    rw [← σ.int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rcases lt_or_ge ‖y‖ (σ.η / 2) with h | h
    · have h1 := (hdist (mol.pos m) y h).1
      rw [Metric.infDist_zero_of_mem (hnode m)] at h1
      simp only [hone (mol.pos m - y) (by linarith), mul_one]
    · simp only [σ.zero y h, zero_mul]
  have hφfar : ∀ z, R + 1 < Metric.infDist z D → φ z = 0 := by
    intro z hz
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    rcases lt_or_ge ‖y‖ (σ.η / 2) with h | h
    · have h1 := (hdist z y h).2
      simp only [hzero (z - y) (by linarith), mul_zero, Pi.zero_apply]
    · simp only [σ.zero y h, zero_mul, Pi.zero_apply]
  have hel : ∑ i, φ (x i) ≤ N - cnt {y | R + 1 < Metric.infDist y D} x := by
    have h : ∀ i, φ (x i) ≤ 1 - {y | R + 1 < Metric.infDist y D}.indicator
        (fun _ => (1 : ℝ)) (x i) := by
      intro i
      by_cases hi : x i ∈ {y | R + 1 < Metric.infDist y D}
      · rw [Set.indicator_of_mem hi, hφfar _ hi, sub_self]
      · rw [Set.indicator_of_notMem hi, sub_zero]
        exact hφ1 _
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    simp [cnt, Finset.sum_sub_distrib]
  -- duality
  have hdual := hCd f c hf hsupp (N + mol.M)
    (Fin.append (fun _ => 1) (fun m => -(mol.charge m : ℝ))) (Fin.append x mol.pos)
  rw [sum_eq_dd] at hdual
  have hlhs : (∑ i : Fin (N + mol.M),
      Fin.append (fun _ : Fin N => (1 : ℝ)) (fun m => -(mol.charge m : ℝ)) i
        * ∫ y, σ.ς y * f (Fin.append x mol.pos i - y))
      = (∑ i, φ (x i)) - ∑ m, (mol.charge m : ℝ) := by
    change (∑ i : Fin (N + mol.M),
      Fin.append (fun _ : Fin N => (1 : ℝ)) (fun m => -(mol.charge m : ℝ)) i
        * φ (Fin.append x mol.pos i)) = _
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul, hφnuc, mul_one,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [hlhs] at hdual
  set X := (∑ i, φ (x i)) - ∑ m, (mol.charge m : ℝ) with hX
  have hI0 : 0 ≤ I := le_trans (integral_nonneg fun _ => sq_nonneg _) hI
  have hdd : 0 ≤ dd σ mol x := dd_nonneg σ mol x
  have hX2 : X ^ 2 ≤ Cd * I * dd σ mol x :=
    hdual.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hCd0) hdd)
  have habs : |X| ≤ Cd * I / (2 * t) + t / 2 * dd σ mol x := by
    refine abs_le_of_sq_le_sq (hX2.trans ?_) (by positivity)
    have h : (Cd * I / (2 * t) + t / 2 * dd σ mol x) ^ 2
        = (Cd * I / (2 * t) - t / 2 * dd σ mol x) ^ 2 + Cd * I * dd σ mol x := by
      field_simp
      ring
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have := neg_le_abs X
  linarith

/-- The mean of the bound of `cnt_le`. -/
theorem avg_cnt_le {N : ℕ} (σ : Smear) (mol : Molecule) {U : Set E3} (hU : MeasurableSet U)
    {a b : ℝ} (h : ∀ x : Pos N, cnt U x ≤ a + b * dd σ mol x) (Φ : H1State N) :
    avg (cnt U) Φ.ψ ≤ a * Φ.normSq + b * avg (dd σ mol) Φ.ψ := by
  obtain ⟨B, hB⟩ := exists_dd_bound σ mol N
  have hsq : ∀ s, Integrable fun x => ‖Φ.ψ s x‖ ^ 2 := fun s =>
    (Φ.ψ_memLp s).integrable_norm_pow two_ne_zero
  have hdd : ∀ s, Integrable fun x => dd σ mol x * ‖Φ.ψ s x‖ ^ 2 := fun s =>
    integrable_weight Φ s (continuous_dd σ mol N).measurable hB
  unfold avg H1State.normSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hsq s).const_mul a) ((hdd s).const_mul b)]
  refine integral_mono (integrable_weight Φ s (measurable_cnt' hU N) (abs_cnt_le U))
    (((hsq s).const_mul a).add ((hdd s).const_mul b)) fun x => ?_
  refine (mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖Φ.ψ s x‖)).trans (le_of_eq ?_)
  ring

end NearAux

/-- (2.1), with the covering of the graph that is used to count cells. -/
theorem near (c : Cls) : ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (mol : Molecule), N₀ ≤ N →
    c.Mem N mol → ∃ D : Set E3, IsClosed D ∧ D.Nonempty ∧
      (∀ s : ℝ, 1 ≤ s → ∃ F : Finset E3, (F.card : ℝ) ≤ 2 * c.L * N / s + 1 ∧
        D ⊆ ⋃ z ∈ F, Metric.closedBall z s) ∧
      ∀ (r : ℕ) (ψ : Fin r → H1State N), ∑ a, (ψ a).normSq = 1 →
        ∑ a, (energy (1 / 2) 1 mol (ψ a) - E_hartree N mol * (ψ a).normSq) ≤ N →
          ∑ a, avg (cnt {x | R < Metric.infDist x D}) (ψ a).ψ ≤ ε * N := by
  intro ε hε
  have hδ0 := c.δ0
  have hδ1 := c.δ1
  have hL0 : 0 < c.L := one_pos.trans_le c.L1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨σ, hσ⟩ := exists_smear (η := c.δ / 16) (by positivity) (by linarith)
  have hη : σ.η ≤ 1 := σ.η1
  obtain ⟨Cs, hCs, hstab⟩ := stability c σ hσ.le
  obtain ⟨Cd', hdual⟩ := σ.duality
  set Cd := max Cd' 0 with hCddef
  have hCd0 : 0 ≤ Cd := le_max_right _ _
  have hCd : ∀ (f : E3 → ℝ) (c : NNReal), LipschitzWith c f →
      HasCompactSupport f → ∀ (m : ℕ) (w : Fin m → ℝ) (x : Fin m → E3),
        (∑ i, w i * ∫ y, σ.ς y * f (x i - y)) ^ 2
          ≤ Cd * (∫ y, ‖fderiv ℝ f y‖ ^ 2) * ∑ i, ∑ j, w i * w j * σ.g (x i - x j) := by
    intro f k hf hs m w x
    refine (hdual f k hf hs m w x).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _)) (σ.g_posDef w x)
  set A : ℝ := 128 * Real.pi / Real.log 2 ^ 2 * c.L with hA
  have hA0 : 0 ≤ A := by positivity
  set t : ℝ := ε / (3 * (Cs + 1)) with ht
  have ht0 : 0 < t := by positivity
  set K : ℕ := ⌈3 * Cd * A / (2 * t * ε)⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKbig : 3 * Cd * A / (2 * t * ε) ≤ K := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_succ _
  refine ⟨2 ^ K + 1, le_add_of_nonneg_left (by positivity),
    max (max (⌈3 * c.Q / ε⌉₊) (2 ^ K)) (⌊c.Q⌋₊ + 1), fun N mol hN hmem => ?_⟩
  have hNa : ⌈3 * c.Q / ε⌉₊ ≤ N := by omega
  have hNQ : 3 * c.Q / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNa)
  have hNK : 2 ^ K ≤ N := by omega
  have hNfl : ⌊c.Q⌋₊ + 1 ≤ N := by omega
  have hN1 : 1 ≤ N := le_trans (Nat.le_add_left _ _) hNfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hQN : c.Q < N :=
    (Nat.lt_floor_add_one c.Q).trans_le (by exact_mod_cast hNfl)
  have hnet : |(mol.totalCharge : ℝ) - N| ≤ c.Q := hmem.net_charge
  have htot : (mol.totalCharge : ℝ) = ∑ m, (mol.charge m : ℝ) := by
    simp [D69N.Molecule.totalCharge]
  have hQ : (N : ℝ) - c.Q ≤ ∑ m, (mol.charge m : ℝ) := by
    rw [← htot]
    have := (abs_le.1 hnet).1
    linarith
  obtain ⟨D, hDc, hnode, hpre, hlen⟩ := NearAux.exists_graph_set hmem
  have hne : D.Nonempty := by
    by_contra hcon
    have hM : IsEmpty (Fin mol.M) :=
      ⟨fun m => hcon ⟨_, hnode m⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hQ
    linarith
  have hLN : 0 ≤ c.L * N := by positivity
  refine ⟨D, hDc.isClosed, hne, ?_, ?_⟩
  · intro s hs
    obtain ⟨F, hF, hcov⟩ := NearAux.exists_cover hDc.isClosed hpre hLN
      (one_pos.trans_le hs) hlen
    exact ⟨F, by rwa [mul_assoc], hcov⟩
  intro r ψ hψ hE
  have hKLN : (2 : ℝ) ^ K ≤ c.L * N := by
    have h : (2 : ℝ) ^ K ≤ N := by exact_mod_cast hNK
    exact h.trans (le_mul_of_one_le_left hN0.le c.L1)
  obtain ⟨f, k, hf, hsupp, h01, hone, hzero, hI⟩ :=
    NearAux.exists_cutoff hDc hne hpre hlen hK1 hKLN
  set I : ℝ := A * N / K with hIdef
  have hI' : ∫ y, ‖fderiv ℝ f y‖ ^ 2 ≤ I := by
    refine hI.trans (le_of_eq ?_)
    rw [hIdef, hA]
    ring
  have hU : MeasurableSet {x : E3 | 2 ^ K + 1 < Metric.infDist x D} :=
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt D)).measurableSet
  have hpt : ∀ x : Pos N, cnt {y | 2 ^ K + 1 < Metric.infDist y D} x
      ≤ (c.Q + Cd * I / (2 * t)) + t / 2 * dd σ mol x :=
    fun x => NearAux.cnt_le σ hη hCd hnode hf hsupp h01 hone hzero hQ hCd0 hI' ht0 x
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun a (_ : a ∈ Finset.univ) => NearAux.avg_cnt_le σ mol hU hpt (ψ a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hψ, mul_one] at hsum
  -- the energy bound
  have hstab' := (hstab N mol hN1 hmem).2
  have hdd : ∑ a, avg (dd σ mol) (ψ a).ψ ≤ Cs * (N + N) := by
    have h : ∀ a, avg (dd σ mol) (ψ a).ψ ≤ Cs * ((energy (1 / 2) 1 mol (ψ a)
        - E_hartree N mol * (ψ a).normSq) + N * (ψ a).normSq) := by
      intro a
      have h1 := (hstab' (ψ a)).1
      have h2 := NearAux.kinetic_nonneg' (ψ a)
      have h3 := NearAux.avg_vshort_nonneg σ (ψ a).ψ
      linarith
    refine (Finset.sum_le_sum fun a _ => h a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hψ, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hCs
  refine hsum.trans ?_
  have h1 : c.Q ≤ ε * N / 3 := by
    rw [div_le_iff₀ hε] at hNQ
    linarith
  have h2 : Cd * I / (2 * t) ≤ ε * N / 3 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * t * ε)] at hKbig
    have h : Cd * I / (2 * t) = (3 * Cd * A) * N / (6 * t * K) := by
      rw [hIdef]
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hKbig hN0.le).trans (le_of_eq ?_)
    ring
  have h3 : t / 2 * ∑ a, avg (dd σ mol) (ψ a).ψ ≤ ε * N / 3 := by
    refine (mul_le_mul_of_nonneg_left hdd (by positivity)).trans ?_
    have h : t / 2 * (Cs * (N + N)) = ε * N / 3 * (Cs / (Cs + 1)) := by
      rw [ht]
      field_simp
      ring
    rw [h]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  linarith

end Results.Wall
